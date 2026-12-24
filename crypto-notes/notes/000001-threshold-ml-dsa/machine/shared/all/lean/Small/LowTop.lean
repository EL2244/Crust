import Small.LowA
import Small.LowCopy
import Small.LowOut
import Small.LowCall
import Small.Cut
import Small.LowStart
/-! The lowering is sound. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

theorem claim (hG : G.Ok) (c : Stmt) : Claim G c := by
  induction c with
  | skip => exact claim_skip
  | stop => exact claim_stop
  | seq a b ha hb => exact claim_seq ha hb
  | set => exact claim_set hG _ _
  | put => exact claim_put hG _ _ _
  | ite c a b ha hb => exact claim_ite hG c ha hb
  | «for» i lo hi b hb => exact claim_for hG i lo hi hb
  | call g b res x args arrs hb => exact claim_call hG g hb _ _ _ _
  | xof => exact claim_xof hG _ _ _
  | reveal => exact claim_reveal hG _ _
  | reveals => exact claim_reveals hG _ _
  | commit => exact claim_commit hG _ _ _
  | reply => exact claim_reply hG _ _
/-- **One callee.** -/
theorem fnOk (hG : G.Ok) {p : Proc} (hp : p ∈ G.L) {q : Fn} (hq : fnOf G.C p = some q) : FnOk G p q (fnFlow G.C p) :=
  fnOk_of_claim hG hp (claim hG _) hq

/-- The fixed data of a call. -/
def Call.globe (c : Call) (C : Cfg) (O : Oracle) (P : Nat → Option Callee) (tbl : Nat → Option Info) (L : List Proc) (m : State) : Globe :=
  ⟨C, c.env O P, tbl, L, c.rights.read, m.mem, c.P.work, c.P.work + c.work⟩
theorem globe_ok {C : Cfg} (h : C.Sound) {P tbl L} {c : Call} (O : Oracle) {m : State} {ins} (hL : Linked C P tbl c.I L)
    (hr : c.Ready m ins) : (c.globe C O P tbl L m).Ok := by
  have tab : ∀ p ∈ L, ∀ T ∈ p.tables, (c.globe C O P tbl L m).tab T := fun p hp T hT =>
    tabAt_of hr (hL.tables p hp T hT)
  have w := hr.ranges.2.2 (c.P.work, c.work) (by simp [Call.rights])
  have io := hr.ranges.2.2 (c.P.io, 32) (by simp [Call.rights])
  refine ⟨h, fun p hp => ⟨⟨hL.calls p hp, hL.hooks p hp, fun e he T hT => tab p hp T ?_, fun _ => hL.outs⟩, fun T hT => tab p hp T ?_⟩,
    ⟨w.2, w.1, show c.P.io < 2 ^ 64 by have := io.1; have := io.2; omega⟩, fun q hq => ⟨(hr.ranges.2.2 q ?_).1, ?_⟩⟩
  · exact List.mem_flatMap.2 ⟨e, List.mem_cons_of_mem _ he, hT⟩
  · exact List.mem_flatMap.2 ⟨_, List.mem_cons_self, hT⟩
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
  · show apart q (c.P.work, c.P.work + c.work - c.P.work)
    rw [Nat.add_sub_cancel_left]
    exact apart_symm (hr.ranges.2.1 _ (by simp [Call.rights]) q hq)
/-- The six inputs as blocks. -/
theorem entry_mem {C : Cfg} {P tbl L} {c : Call} (O : Oracle) {m : State} {ins} (hr : c.Ready m ins) (q : Fn) (hs : c.head.nargs = 0)
    (hw : ∀ a ∈ c.head.params, a.w = .u8) (ho : c.head.params.map (·.out) = [true, true, false, false, false, false])
    (hf : c.head.fits 0 (ins.map (·.length)) = true) :
    ∃ bl, Mem (c.globe C O P tbl L m) bl ⟨#[], (ins.map (·.toArray)).toArray⟩ (c.first q m.mem) c.P.work ∧
      Args c.head bl [] (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) c.P.arr ⟨#[], (ins.map (·.toArray)).toArray⟩ ∧
      (ins.zipIdx.map fun (b, k) => (⟨k, 0, b.length⟩ : Region)).map (·.len) = c.lens ∧
      ∀ a < c.head.params.length, c.lens.getD a 0 = (Places.at (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) a).len := by
  have np : c.head.params.length = 6 := by simpa using congrArg List.length ho
  have ni : ins.length = 6 := by
    simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.length_map] at hf
    omega
  have al := entry_apart c.head ins
  obtain ⟨p0, p1, p2, p3, p4, p5, hp⟩ := six np
  obtain ⟨a0, a1, a2, a3, a4, a5, ha⟩ := six hr.lens.2.1
  obtain ⟨i0, i1, i2, i3, i4, i5, rfl⟩ := six ni
  have hl : c.lens = [i0.length, i1.length, i2.length, i3.length, i4.length, i5.length] := hr.lens.1
  have rw' : c.rights.write = [(c.P.work, c.work), (a0, i0.length), (a1, i1.length)] := by simp [Call.rights, ha, hl]
  have rr : ∀ r ∈ [(a2, i2.length), (a3, i3.length), (a4, i4.length), (a5, i5.length)], r ∈ c.rights.read := fun r hr => by
    simp only [Call.rights, ha, hl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have ar := hr.arrays
  simp only [ha, hl, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ar
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := ar
  obtain ⟨pw, wr, sz⟩ := hr.ranges
  rw [rw'] at pw wr sz
  simp only [List.pairwise_cons, List.forall_mem_cons] at pw wr
  have sw : (c.first q m.mem).write = [(a0, i0.length), (a1, i1.length)] := congrArg (List.drop 1) rw'
  have i01 : ∀ r ∈ [(a0, i0.length), (a1, i1.length)], inside (c.first q m.mem).write r.1 r.2 = true := fun r h => inside_self (sw ▸ h)
  have i25 : ∀ r ∈ [(a2, i2.length), (a3, i3.length), (a4, i4.length), (a5, i5.length)],
      inside ((c.first q m.mem).read ++ (c.first q m.mem).write) r.1 r.2 = true := fun r h => inside_left (inside_self (rr r h))
  simp only [List.forall_mem_cons] at i01 i25 rr
  simp only [hp, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.forall_mem_cons] at ho hw
  have one : ∀ n, n * nb .u8 = n := Nat.mul_one
  refine ⟨[⟨a0, .u8, i0.length, true⟩, ⟨a1, .u8, i1.length, true⟩, ⟨a2, .u8, i2.length, false⟩, ⟨a3, .u8, i3.length, false⟩,
    ⟨a4, .u8, i4.length, false⟩, ⟨a5, .u8, i5.length, false⟩], ⟨rfl, rfl, ⟨Nat.le_refl _, Nat.le_add_right ..⟩, fun r h => ?_, fun _ _ => rfl, rfl,
      fun j b h => ?_, fun i j b b' h h' n w => ?_⟩, ⟨⟨hs.symm, by omega, by rw [np]; rfl, by rw [ha]; rfl⟩, nofun, fun j r h => ?_, hf, al⟩,
    hl.symm, fun a h => ?_⟩
  · show (∀ u ∈ c.rights.read, apart r u) ∧ apart r (c.P.work, c.P.work + c.work - c.P.work) ∧ r.1 + r.2 ≤ m.mem.size
    rw [Nat.add_sub_cancel_left]
    rw [sw] at h
    refine ⟨?_, ?_, (sz r (List.mem_append_right _ (List.mem_cons_of_mem _ h))).1⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact wr.2.2.1
      · obtain rfl := List.mem_singleton.1 h; exact wr.2.2.2.1
    · rcases List.mem_cons.1 h with rfl | h
      · exact apart_symm pw.2.1.1
      · obtain rfl := List.mem_singleton.1 h; exact apart_symm pw.2.1.2.1
  · match j, h with
    | 0, h => cases h; exact ⟨rfl, holds_bytes (inside_right i01.1) b0, fun _ => by rw [one]; exact i01.1⟩
    | 1, h => cases h; exact ⟨rfl, holds_bytes (inside_right i01.2.1) b1, fun _ => by rw [one]; exact i01.2.1⟩
    | 2, h => cases h; exact ⟨rfl, holds_bytes i25.1 b2, nofun⟩
    | 3, h => cases h; exact ⟨rfl, holds_bytes i25.2.1 b3, nofun⟩
    | 4, h => cases h; exact ⟨rfl, holds_bytes i25.2.2.1 b4, nofun⟩
    | 5, h => cases h; exact ⟨rfl, holds_bytes i25.2.2.2.1 b5, nofun⟩
    | _ + 6, h => cases h
  · have far : ∀ {x : Nat × Nat}, (∀ u ∈ c.rights.read, apart x u) → ∀ (j : Nat) (b' : Blk),
        [(⟨a2, .u8, i2.length, false⟩ : Blk), ⟨a3, .u8, i3.length, false⟩, ⟨a4, .u8, i4.length, false⟩, ⟨a5, .u8, i5.length, false⟩][j]? = some b' →
        apart x b'.range := fun k j b' e => by
      match j, e with
      | 0, e => cases e; simp only [Blk.range, one]; exact k _ rr.1
      | 1, e => cases e; simp only [Blk.range, one]; exact k _ rr.2.1
      | 2, e => cases e; simp only [Blk.range, one]; exact k _ rr.2.2.1
      | 3, e => cases e; simp only [Blk.range, one]; exact k _ rr.2.2.2.1
      | _ + 4, e => cases e
    match i, j, h, h' with
    | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl n
    | 0, 1, h, h' => cases h; cases h'; simp only [Blk.range, one]; exact pw.2.2.1.1
    | 1, 0, h, h' => cases h; cases h'; simp only [Blk.range, one]; exact apart_symm pw.2.2.1.1
    | 0, j + 2, h, h' => cases h; have := far wr.2.2.1 j b' h'; simpa only [Blk.range, one] using this
    | 1, j + 2, h, h' => cases h; have := far wr.2.2.2.1 j b' h'; simpa only [Blk.range, one] using this
    | 2, _, h, _ | 3, _, h, _ | 4, _, h, _ | 5, _, h, _ => cases h; cases w
    | _ + 6, _, h, _ => cases h
  · simp only [Head.arr, hp, ha]
    match j, h with
    | 0, h => cases h; exact ⟨_, rfl, hw.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun _ => rfl⟩
    | 1, h => cases h; exact ⟨_, rfl, hw.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun _ => rfl⟩
    | 2, h => cases h; exact ⟨_, rfl, hw.2.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.2.2.1.symm.trans p) nofun⟩
    | 3, h => cases h; exact ⟨_, rfl, hw.2.2.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.2.2.2.1.symm.trans p) nofun⟩
    | 4, h => cases h; exact ⟨_, rfl, hw.2.2.2.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.2.2.2.2.1.symm.trans p) nofun⟩
    | 5, h => cases h; exact ⟨_, rfl, hw.2.2.2.2.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.2.2.2.2.2.symm.trans p) nofun⟩
    | _ + 6, h => cases h
  · rw [hl]
    match a, np ▸ h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    | _ + 6, h => omega
end Small
