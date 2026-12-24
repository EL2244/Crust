import Sponge.FullShaSrc
import Sponge.FullShaInv
/-! The code of kem_sha in the intermediate form, over the permutation. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {π : Sponge.St → Sponge.St}
variable {c : Call} {s0 : State} {ins : List Bytes} {i : Info} {vs : List Nat} {fp sp ra : Nat} {s : Ir.St} {m : State}

theorem Enters.safe (hR : c.Ready s0 ins) (en : Enters c s0.mem i fp sp ra vs s m) : ∀ r ∈ s.write,
    (∀ q ∈ c.rights.read, apart r q) ∧ apart r (fp, c.P.work + c.work - fp) ∧ r.1 + r.2 ≤ s0.mem.size := fun r hr => by
  have lay := hR.lay
  have room := en.room
  have wk := lay.write (inside_work (c := c) (Nat.le_refl _) (Nat.le_refl _))
  rcases en.write r hr with w | w
  · refine ⟨hR.ranges.2.1 r (List.mem_cons_of_mem _ (mem_drop_write w)), ?_, lay.write (inside_self (mem_drop_write w))⟩
    have := (List.pairwise_cons.1 (List.pairwise_cons.1 hR.ranges.1).2).1 r w
    unfold apart at this ⊢
    simp only at this ⊢
    omega
  · refine ⟨fun q hq => ?_, by unfold apart; simp only; omega, by omega⟩
    have := hR.ranges.2.1 (c.P.work, c.work) (List.mem_cons_of_mem _ List.mem_cons_self) q hq
    unfold apart at this ⊢
    simp only at this ⊢
    omega
theorem Enters.below (hR : c.Ready s0 ins) (en : Enters c s0.mem i fp sp ra vs s m) {a : Nat} (ha : inside (s.read ++ s.write) a 1 = true) :
    ¬(fp ≤ a ∧ a < c.P.work + c.work) := fun w' => by
  have room := en.room
  rw [inside_append, Bool.or_eq_true, en.read] at ha
  rcases ha with ha | ha
  · exact hR.lay.rw ha (inside_work (by omega) (by omega))
  · obtain ⟨r, hr, x1, x2⟩ := inside_iff.1 ha
    have := (en.safe hR r hr).2.1
    unfold apart at this
    simp only at this
    omega
theorem sha_ir (hS : S.Ok) (h : D.Ok vec S) (hK : S.H.lookup kf = some Kp.keccak_f) (hT : ∃ i, D.tbl kf = some i)
    (hR : c.Ready s0 ins) (hI : c.I = D.image) (O : Oracle) {q : Fn} (hp : S.H.lookup ks = some KCode.kem_sha)
    (hq : fnOf (D.cfg fun _ => none) KCode.kem_sha = some q) (rk : ranked D.tbl i q = true) {io r d o lo a la b lb : Nat}
    (en : Enters c s0.mem i fp sp ra [io, r, d, o, lo, a, la, b, lb] s m) (lt : io < 2 ^ 64 ∧ lo < 2 ^ 64) (h4 : Four r d (la + lb)) {s2 : Ir.St}
    (dn : Hashed (Sponge.Five.sponge π) s s2 o lo a la b lb (Kem.Ora.spot r d)) :
    q.ps.length = 9 ∧ ∃ u s', run (c.env O (D.hcalleeOn S π)) (i.deep + 1) q fp { s with var := Ir.bind q.ps [io, r, d, o, lo, a, la, b, lb] } =
        some (u, false, s') ∧ q.res.val s' = 0 ∧ noLeak u = [] ∧
      Turns (fnFlow D.cfgFlat (KCode.kem_sha.with flat) ⟨c.P.code, io, fp, [o, a, b], [], fun _ => true⟩ 0 fun _ => .done)
        (shaLeaks r d lo la lb) u .done ∧ s'.done = s.done ∧ ∀ x, inside (s.read ++ s.write) x 1 = true → rd s2.mem x % 256 = rd s'.mem x % 256 := by
  have pr := proper_of hS hK (lookup_mem hp)
  have safe := en.safe hR
  have room := en.room
  obtain ⟨Y, hY⟩ : ∃ Y, Y = bytes s.mem o lo := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = bytes s.mem a la := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = bytes s.mem b lb := ⟨_, rfl⟩
  have lY : Y.length = lo := hY ▸ length_bytes'
  have lA : A.length = la := hA ▸ length_bytes'
  have lB : B.length = lb := hB ▸ length_bytes'
  obtain ⟨t, m', b1, b2, b3, b4⟩ := sha_big (π := π) O Y A B (by rw [List.length_append, lA, lB]; exact h4) (lY ▸ lt.2)
  rw [lY] at b4
  rw [lY, lA, lB] at b3
  let bl : List Blk := [⟨o, .u8, lo, true⟩, ⟨a, .u8, la, false⟩, ⟨b, .u8, lb, false⟩]
  let s1 : Ir.St := St.at { s with var := Ir.bind q.ps [io, r, d, o, lo, a, la, b, lb] } 0
  have hold : ∀ {x n} {X : Bytes}, X = bytes s.mem x n → inside (s.read ++ s.write) x n = true → X.toArray.size = n ∧ Holds s1 x .u8 X.toArray :=
    fun {x n X} e k => by
      have l : X.length = n := e ▸ length_bytes'
      exact ⟨l, holds_bytes (s := s1) (by rw [l]; exact k) (by rw [l]; exact e.symm)⟩
  have a1 := dn.one.1
  have a2 := dn.two.1
  have mem : Mem (hglobeOn D S π c O io s0.mem) bl (heapOf [Y, A, B]) s1 fp := by
    refine ⟨en.agree.1.trans en.size, en.read, ⟨room.1, by show fp ≤ c.P.work + c.work; omega⟩, safe,
      fun a ha => (en.agree.2.2 a (inside_left (en.read ▸ ha))).trans (en.fixed a ha), rfl, fun j x e => ?_, fun i j x y e e' n w => ?_⟩
    · match j, e with
      | 0, e => cases e; have k := hold hY (inside_right dn.out); exact ⟨k.1, k.2, fun _ => (Nat.mul_one lo).symm ▸ dn.out⟩
      | 1, e => cases e; have k := hold hA dn.one.2; exact ⟨k.1, k.2, nofun⟩
      | 2, e => cases e; have k := hold hB dn.two.2; exact ⟨k.1, k.2, nofun⟩
      | _ + 3, e => cases e
    · match i, j, e, e' with
      | 0, 0, _, _ => exact absurd rfl n
      | 0, 1, e, e' => cases e; cases e'; simp only [apart, Blk.range, nb, sh, Nat.pow_zero, Nat.mul_one] at a1 ⊢; omega
      | 0, 2, e, e' => cases e; cases e'; simp only [apart, Blk.range, nb, sh, Nat.pow_zero, Nat.mul_one] at a2 ⊢; omega
      | 0, _ + 3, _, e' => cases e'
      | 1, _, e, _ => cases e; cases w
      | 2, _, e, _ => cases e; cases w
      | _ + 3, _, e, _ => cases e
  have wh : wholes [Y, A, B] = [⟨0, 0, lo⟩, ⟨1, 0, la⟩, ⟨2, 0, lb⟩] := by rw [← lY, ← lA, ← lB]; rfl
  have rd' : r < 2 ^ 64 ∧ d < 2 ^ 64 := by unfold Four at h4; omega
  have args : Args KCode.kem_sha.head bl [r, d] (wholes [Y, A, B]) [o, a, b] (heapOf [Y, A, B]) := by
    refine ⟨⟨rfl, by decide, rfl, rfl⟩, fun j hj => ?_, fun j x e => ?_, by rw [wh]; rfl, sha_apart r d Y A B⟩
    · match j, hj with
      | 0, _ => exact rd'.1
      | 1, _ => exact rd'.2
    · rw [wh] at e
      match j, e with
      | 0, e => cases e; exact ⟨_, rfl, rfl, rfl, Nat.le_of_eq (Nat.zero_add _), fun _ => rfl⟩
      | 1, e => cases e; exact ⟨_, rfl, rfl, rfl, Nat.le_of_eq (Nat.zero_add _), nofun⟩
      | 2, e => cases e; exact ⟨_, rfl, rfl, rfl, Nat.le_of_eq (Nat.zero_add _), nofun⟩
      | _ + 3, e => cases e
  have vse : io :: [r, d] ++ passed ([o, a, b].zip ((wholes [Y, A, B]).map (·.len))) KCode.kem_sha.head.params = [io, r, d, o, lo, a, la, b, lb] := by
    rw [wh]; rfl
  simp only [ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at rk
  obtain ⟨l0, m2, k2, r2, k3⟩ := fnOk (hglobeOn_ok hS h hK hT hR hI O lt.1) (List.mem_map.2 ⟨_, lookup_mem hp, rfl⟩)
    ((fnOf_on pr real_name).trans hq) i.deep ⟨c.P.code, io, fp, [o, a, b], [], fun _ => true⟩ bl [r, d] _ _ s1 t _
    (fun g hg => have ⟨i', a, b⟩ := rk.2 g hg; ⟨i', a, by show fp + q.frame + i'.room ≤ c.P.work + c.work; omega, b.2⟩)
    (by show fp + q.frame ≤ c.P.work + c.work; omega) ⟨rfl, rfl, rfl⟩ mem args (congrArg (Ir.bind q.ps) vse.symm) b1
  cases r2
  obtain ⟨-, u, s', c1, c2, -, c4, c5, c6, c7⟩ := k3 0 rfl
  have shf := run_shift (E := (hglobeOn D S π c O io s0.mem).E) (io := c.P.io) (dur := c.durable) (n := s.done)
    (fun f k e => by obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e) (i.deep + 1) q fp s1
  rw [c1] at shf
  refine ⟨l0.trans (congrArg List.length vse), u, s'.at s.done, shf, (val_at _).trans c2, c6.trans b2, ?_, rfl, fun x hx => ?_⟩
  · rw [← fnFlow_on (π := π) pr real_name]
    exact (c7 fun _ => .done).cast b3 rfl
  · have out := (c4.blk 0 _ rfl).2.1
    rw [b4] at out
    rw [dn.mem x hx, ← hA, ← hB]
    show _ = rd s'.mem x % 256
    generalize (Kem.Ora.spot r d (A ++ B)).1 = e1 at out ⊢
    generalize (Kem.Ora.spot r d (A ++ B)).2 = e2 at out ⊢
    by_cases w : o ≤ x ∧ x < o + lo
    · have sz : o + lo ≤ s.mem.size := by
        rw [en.agree.1, en.size]; exact inside_le dn.out fun r hr => (safe r hr).2.2
      have := out.2 (x - o) (by simp [length_stream]; omega)
      rw [show o + (x - o) <<< sh .u8 = x by simp [sh]; omega] at this
      rw [rd_splice_in w.1 (by simp [length_stream]; omega) (by omega), ← this]
      show load s'.mem x 1 % 256 = _
      rw [load_one, Nat.mod_mod]
    · rw [rd_splice_out (by simp [length_stream]; omega), c5 x (fun y hy wr => ?_) (en.below hR hx)]
      · rfl
      · simp only [bl, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · simpa [nb, sh] using w
        · cases wr
        · cases wr
end Small
