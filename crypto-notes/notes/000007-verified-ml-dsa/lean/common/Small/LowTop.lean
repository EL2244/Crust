import Small.LowSimple
import Small.LowCopy
import Small.LowOut
import Small.LowCall
import Small.BigOf
import Small.LowStart
/-! The lowering is sound. -/
open MlDsa MlDsa.Processor
namespace Small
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
  have io := hr.ranges.2.2 (c.P.io, 24) (by simp [Call.rights])
  refine ⟨h, fun p hp => ⟨⟨hL.calls p hp, hL.hooks p hp, fun e he T hT => tab p hp T ?_, fun _ => hL.outs⟩, fun T hT => tab p hp T ?_⟩,
    ⟨w.2, w.1, show c.P.io < 2 ^ 64 by have := io.1; have := io.2; omega⟩, fun q hq => ⟨(hr.ranges.2.2 q ?_).1, ?_⟩⟩
  · exact List.mem_flatMap.2 ⟨e, List.mem_cons_of_mem _ he, hT⟩
  · exact List.mem_flatMap.2 ⟨_, List.mem_cons_self, hT⟩
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
  · show apart q (c.P.work, c.P.work + c.work - c.P.work)
    rw [Nat.add_sub_cancel_left]
    exact apart_symm (hr.ranges.2.1 _ (by simp [Call.rights]) q hq)
/-- The four inputs as blocks. -/
theorem entry_mem {C : Cfg} {P tbl L} {c : Call} (O : Oracle) {m : State} {ins} (hr : c.Ready m ins) (q : Fn) (hs : c.head.nargs = 0)
    (hw : ∀ a ∈ c.head.params, a.w = .u8) (ho : c.head.params.map (·.out) = [false, false, false, false])
    (hf : c.head.fits 0 (ins.map (·.length)) = true) :
    ∃ bl, Mem (c.globe C O P tbl L m) bl ⟨#[], (ins.map (·.toArray)).toArray⟩ (c.first q m.mem) c.P.work ∧
      Args c.head bl [] (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) c.P.arr ⟨#[], (ins.map (·.toArray)).toArray⟩ ∧
      (ins.zipIdx.map fun (b, k) => (⟨k, 0, b.length⟩ : Region)).map (·.len) = c.lens := by
  have np : c.head.params.length = 4 := by simpa using congrArg List.length ho
  have ni : ins.length = 4 := by
    simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.length_map] at hf
    omega
  have al := entry_apart c.head ins
  obtain ⟨p0, p1, p2, p3, hp⟩ := four np
  obtain ⟨a0, a1, a2, a3, ha⟩ := four hr.lens.2.1
  obtain ⟨i0, i1, i2, i3, rfl⟩ := four ni
  have hl : c.lens = [i0.length, i1.length, i2.length, i3.length] := hr.lens.1
  have rr : ∀ r ∈ [(a0, i0.length), (a1, i1.length), (a2, i2.length), (a3, i3.length)],
      inside ((c.first q m.mem).read ++ (c.first q m.mem).write) r.1 r.2 = true := fun r hr => inside_left (inside_self (by
    simp only [Call.first, Call.rights, ha, hl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  have ar := hr.arrays
  simp only [ha, hl, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ar
  obtain ⟨b0, b1, b2, b3⟩ := ar
  simp only [List.forall_mem_cons] at rr
  simp only [hp, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.forall_mem_cons] at ho hw
  refine ⟨[⟨a0, .u8, i0.length, false⟩, ⟨a1, .u8, i1.length, false⟩, ⟨a2, .u8, i2.length, false⟩, ⟨a3, .u8, i3.length, false⟩],
    ⟨rfl, rfl, ⟨Nat.le_refl _, Nat.le_add_right ..⟩, nofun, fun _ _ => rfl, rfl, fun j b h => ?_, fun i j b b' h _ _ w => ?_⟩,
    ⟨⟨hs.symm, by omega, by rw [np]; rfl, by rw [ha]; rfl⟩, nofun, fun j r h => ?_, hf, al⟩, hl.symm⟩
  · match j, h with
    | 0, h => cases h; exact ⟨rfl, holds_bytes rr.1 b0, nofun⟩
    | 1, h => cases h; exact ⟨rfl, holds_bytes rr.2.1 b1, nofun⟩
    | 2, h => cases h; exact ⟨rfl, holds_bytes rr.2.2.1 b2, nofun⟩
    | 3, h => cases h; exact ⟨rfl, holds_bytes rr.2.2.2.1 b3, nofun⟩
    | _ + 4, h => cases h
  · match i, h with
    | 0, h | 1, h | 2, h | 3, h => cases h; cases w
    | _ + 4, h => cases h
  · simp only [Head.arr, hp, ha]
    match j, h with
    | 0, h => cases h; exact ⟨_, rfl, hw.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.1.symm.trans p) nofun⟩
    | 1, h => cases h; exact ⟨_, rfl, hw.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.2.1.symm.trans p) nofun⟩
    | 2, h => cases h; exact ⟨_, rfl, hw.2.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.2.2.1.symm.trans p) nofun⟩
    | 3, h => cases h; exact ⟨_, rfl, hw.2.2.2.1.symm, by simp, Nat.le_of_eq (Nat.zero_add _), fun p => absurd (ho.2.2.2.symm.trans p) nofun⟩
    | _ + 4, h => cases h
end Small
