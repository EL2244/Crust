import Coordinator.DGood2
/-! think keeps what is true. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {X : List Place} {j k : Nat} {a : Bytes}
attribute [local irreducible] decode valsRead readQ under asm pickSeed evalH slab

theorem good_down (w : Wf o s D) (t : True' o s hon V D) : ∀ j, D.C (2 + j) ≠ none → D.C 2 ≠ none ∧ ∀ u, u < j → V.b u = 0
  | 0, c => ⟨c, fun _ a => absurd a (Nat.not_lt_zero _)⟩
  | j + 1, c => by
    obtain ⟨-, a, b⟩ := w.up.2 _ c
    rw [show 1 + (j + 1) = 2 + j by omega] at a b
    obtain ⟨x, y⟩ := good_down w t j a
    refine ⟨x, fun u lt => if q : u < j then y u q else ?_⟩
    obtain rfl : u = j := by omega
    exact List.head_eq_of_cons_eq ((t.val a 0).symm.trans (b.resolve_left (by omega)))
/-- The verdict is 0, 1 or -1, and the challenge that it sets is true. -/
theorem chalIx_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : D.C (2 + j) ≠ none) : let b := (val D (2 + j) 0).headD 0
    (b = 0 ∨ b = 1 ∨ b = -1) ∧ (b = 0 → j + 1 = s.n → True' o s hon V { D with chalIx := 6, done := true }) ∧
    True' o s hon V (if b = 0 then D else { D with chalIx := 2 * j + if b = 1 then 0 else 1 }) := by
  dsimp only
  rw [show (val D (2 + j) 0).headD 0 = V.b j by rw [t.val c]; rfl]
  obtain ⟨d1, d2⟩ := good_down w t j c
  obtain ⟨u1, u2⟩ := w.up.1 (w.down j c)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 u1
  obtain ⟨-, i, z⟩ := t.C 0 v hv
  have lt := (w.up.2 j c).1
  have l : V.L ≠ none := good_pair t F (w.picks (.inl (w.down j c))) (.inl (u2 d1))
  obtain ⟨g1, g2⟩ := (F.c.chalIx i z).2.1 l j lt d2
  refine ⟨F.c.bit i z j lt, fun a b => t.lift F (fun _ => .inl rfl) t.C ⟨t.chalIx.1, fun _ => (g2 a b).symm⟩
    fun _ y => absurd y (Nat.lt_irrefl 6), ?_⟩
  by_cases b : V.b j = 0
  · rw [if_pos b]; exact t
  rw [if_neg b, ← g1 b]
  by_cases q : D.chalIx < 8
  · rw [← t.chalIx.2 q]; exact t
  refine t.lift F (fun _ => .inl rfl) t.C ⟨t.chalIx.1, fun _ => rfl⟩ fun a => ?_
  rcases w.chalIx with x | x | x | x
  · rw [show D.done = true from a] at x; cases x.2
  all_goals omega
theorem level_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : CalmV o s V (level o s D j)) :
    True' o s hon V (level o s D j) := by
  unfold level at c ⊢
  split
  · exact t
  next a =>
  rw [if_neg a] at c
  have a : j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0]) :=
    let ⟨x, y, z⟩ := Classical.not_not.1 fun n => a (.inr n); ⟨x, Option.isSome_iff_ne_none.1 y, z⟩
  have w1 := (sift_bit w a).wf
  have t1 := sift_true (k := 2 + j) F w t (by omega)
  generalize sift s D (2 + j) = E at c w1 t1 ⊢
  dsimp only at c ⊢
  by_cases x : E.C (2 + j) = none
  · rw [if_pos x]; exact t1
  obtain ⟨g1, g2, g3⟩ := chalIx_true F w1 t1 x
  have n : ¬ ((val E (2 + j) 0).headD 0 ≠ 0 ∧ (val E (2 + j) 0).headD 0 ≠ 1 ∧ (val E (2 + j) 0).headD 0 ≠ -1) :=
    fun n => g1.elim n.1 fun q => q.elim n.2.1 n.2.2
  rw [if_neg x, if_neg n] at c ⊢
  by_cases y : (val E (2 + j) 0).headD 0 = 0 ∧ j + 1 = s.n
  · rw [if_pos y]; exact g2 y.1 y.2
  rw [if_neg y] at c ⊢
  obtain ⟨k1, k2⟩ := (chalIx_thinks w1 (by have := F.sheet.n; omega) x).2 g1 y
  exact rows_true F k1.wf g3 k2 (fun _ m => m) c
theorem good_z (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D)
    (m : i ∈ s.S.filter fun i => ¬ (D.partySlot i).named ∧ (D.partySlot i).z.isSome) (hh : hon i) : (D.partySlot i).z.getD [] = V.cz (ptQ i) := by
  obtain ⟨hi, a⟩ := List.mem_filter.1 m
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true a).2
  have z := t.act w hi hh (.inr (.inr ((w.partySlot i hi).z (by rw [hv]; nofun))))
  rw [hv, (t.partySlot i z).z v hv]
  exact (F.c.on i z).2
theorem good_asm (e : D'.chalIx = D.chalIx ∧ D'.C = D.C ∧ D'.picks = D.picks) : asm o s D' = asm o s D := by
  funext z
  unfold asm val
  rw [e.1, e.2.1, e.2.2]
theorem gather_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) : True' o s hon V (gather o s D) := by
  unfold gather
  dsimp only
  split
  · exact t
  split
  · next c e =>
    obtain rfl : c = V.cz := decode_true (F.sheet.dq.filter _) e F.c.poly.2 (fun i => decide (¬ hon i))
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (good_few F _) _) (by omega)) fun i m y => good_z F w t m (by simpa using y)
    refine t.lift F (good_brand fun i m a y => a (good_z F w t m y)) t.C t.chalIx fun _ _ y => ?_
    exact fun n => y ((congrFun (good_asm (D := D) (by exact ⟨rfl, rfl, rfl⟩)) _).trans n)
  · exact t.lift F (fun _ => .inl rfl) t.C t.chalIx fun a _ _ => of_decide_eq_true a
  · exact t
theorem gather_finds (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D)
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) (c : ∀ i ∈ X, (D.partySlot i).z ≠ none) : (gather o s D).done = true := by
  have e := decode_good (n := 1280) (e := fun i => (D.partySlot i).z.getD []) (F.sheet.dq.filter fun i => ¬ (D.partySlot i).named ∧ (D.partySlot i).z.isSome)
    F.c.poly.2 (fun i => decide (¬ hon i)) (good_few F _) (fun i m y => good_z F w t m (by simpa using y)) hX.1
    (fun i m => ⟨List.mem_filter.2 ⟨(hX.2.2 i m).1, decide_eq_true ⟨by rw [t.unnamed (hX.2.2 i m).1 (hX.2.2 i m).2]; nofun,
      Option.isSome_iff_ne_none.2 (c i m)⟩⟩, decide_eq_false fun n => n (hX.2.2 i m).2⟩) hX.2.1
  obtain ⟨i, m⟩ := List.exists_mem_of_length_pos (show 0 < X.length by omega)
  have g := ((w.partySlot i (hX.2.2 i m).1).z (c i m)).1
  unfold gather
  dsimp only
  split
  · next a =>
    rcases a with a | a | a
    · omega
    · exact a
    · rw [t.chalIx.1] at a; cases a
  · rw [e]
theorem think_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : CalmV o s V (think o s D)) :
    True' o s hon V (think o s D) := by
  rw [think_eq] at c ⊢
  dsimp only at c ⊢
  have a0 := (peels_thinks (X := s.S) w fun _ m => m).1
  have k0 := sift_zero a0.wf
  have one := fun c => sift_true (k := 0) F a0.wf (peels_true F w t (fun _ m => m) (CalmV.mono c k0.grow)) (by omega)
  split
  · next a => rw [if_pos a] at c; exact one c
  next a =>
  rw [if_neg a] at c
  have z := (a0.grow.trans k0.grow).ne a
  obtain ⟨k1, p⟩ := lead_thinks k0.wf z
  have k2 := sift_one k1.wf p
  have k3 := level_thinks (j := 0) k2.wf (by omega)
  have k4 := level_thinks (j := 1) k3.wf (by omega)
  have k5 := level_thinks (j := 2) k4.wf (by omega)
  have c5 := c.mono (gather_thinks k5.wf).grow
  have c4 := c5.mono k5.grow
  have c3 := c4.mono k4.grow
  exact gather_true F k5.wf (level_true F k4.wf (level_true F k3.wf (level_true F k2.wf
    (sift_true F k1.wf (lead_true F k0.wf (one (((c3.mono k3.grow).mono k2.grow).mono k1.grow)) z) (by omega)) c3) c4) c5)
end Threshold.Moulin.Out
