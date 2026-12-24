import Frm.AbbDef
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp
variable {Pt Ky Pk In X O HX HY Ω Z : Type} {D : Cls Ky Pk Unit In X O HX HY} (B : Round D Ω Z) (n : Nat)

abbrev WS (Pt Ky X Z : Type) := Fx Z × (Nat → Z) × SSt Pt Ky Unit X
structure Near (l r : WS Pt Ky X Z) : Prop where
  fx : r.1 = l.1
  tv : ∀ a, a < n → r.2.1 a = l.2.1 a
  k : r.2.2.k = l.2.2.k
  given : r.2.2.given = l.2.2.given
  sets : r.2.2.sets = l.2.2.sets
  handed : r.2.2.handed = l.2.2.handed
  xs : ∀ a, a < n → B.test (l.2.1 a) → r.2.2.xs a = l.2.2.xs a
  ok : ∀ a i, (a, i) ∈ l.2.2.handed → a < n ∧ B.test (l.2.1 a)

theorem box_mid (h : B.Couples) : Le 0 (B.box (Pt := Pt) n) (B.mid n) := by
  refine Le.of_sim (R := B.wrapSrc n _) (R' := B.wrapSrc n _) (Near B n) (fun f f' hf h0 => ?_) ?_ ?_
  · simp only [E_map, E_bind]
    refine E_mono _ fun k => Rat.le_trans ?_ (le_of_eq' (E_comm (B.zs n) (D.slots k n) _))
    exact prod_couple B h k _ _ _ (fun _ _ => h0 _) (fun w z x r _ => hf _ _ ⟨rfl, fun a ha => (r a (List.mem_range.2 ha)).1, rfl, rfl,
      rfl, rfl, fun a ha t => by
        obtain ⟨r1, r2⟩ := r a (List.mem_range.2 ha)
        exact Prod.ext rfl (by rw [r2 (r1 ▸ t), r1]), fun _ _ z => by cases z⟩) List.nodup_range
  · rintro ⟨fx, tv, k, xs, gv, st, hd⟩ ⟨fx', tv', k', xs', gv', st', hd'⟩ ⟨i, g⟩ r f f' hf _
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := id r
    dsimp only at r1 r2 r3 r4 r5 r6 r7 r8; subst r1 r3 r4 r5 r6
    simp only [E_pure]
    have : ans D ⟨k', xs, gv', st', hd'⟩ i g = ans D ⟨k', xs', gv', st', hd'⟩ i g := by
      cases g with
      | zero => rfl
      | succ a =>
        simp only [ans]; split
        · next c => rw [r7 a (r8 a i c).1 (r8 a i c).2]
        · rfl
    rw [this]; exact hf _ _ _ r
  · rintro ⟨fx, tv, k, xs, gv, st, hd⟩ ⟨fx', tv', k', xs', gv', st', hd'⟩ q r f f' hf _
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := id r
    dsimp only at r1 r2 r3 r4 r5 r6 r7 r8; subst r1 r3 r4 r5 r6
    rcases q with (_ | i | ⟨a, W⟩ | ⟨a, i⟩) | a | ⟨a, z⟩
    · simp only [Round.own, E_map, E_pure]; exact hf _ _ _ r
    · simp only [Round.own, E_map, E_pure]; exact hf _ _ _ ⟨rfl, r2, rfl, rfl, rfl, rfl, r7, r8⟩
    · simp only [Round.own, E_map, E_pure]
      split <;> exact hf _ _ _ ⟨rfl, r2, rfl, rfl, rfl, rfl, r7, r8⟩
    · by_cases c : a < n ∧ fx' a = some (tv a) ∧ B.test (tv a)
      · have c' : a < n ∧ fx' a = some (tv' a) ∧ B.test (tv' a) := by rw [r2 a c.1]; exact c
        simp only [Round.own, if_pos c, if_pos c', E_map, E_pure]
        split
        · refine hf _ _ _ ⟨rfl, r2, rfl, rfl, rfl, rfl, r7, fun b j z => ?_⟩
          rcases List.mem_cons.1 z with z | z
          · cases z; exact ⟨c.1, c.2.2⟩
          · exact r8 b j z
        · exact hf _ _ _ r
      · have c' : ¬ (a < n ∧ fx' a = some (tv' a) ∧ B.test (tv' a)) := fun z => c (by rw [← r2 a z.1]; exact z)
        simp only [Round.own, if_neg c, if_neg c', E_pure]; exact hf _ _ _ r
    · simp only [Round.own, E_pure]
      split
      · next c => rw [r2 a c]; exact hf _ _ _ r
      · exact hf _ _ _ r
    · simp only [Round.own, E_pure]
      split <;> exact hf _ _ _ ⟨rfl, r2, rfl, rfl, rfl, rfl, r7, r8⟩

noncomputable def kz (t : Option ((Nat → Z) × Fx Z) × SSt Pt Ky Unit X) : Dist (WS Pt Ky X Z) :=
  match t.1 with
  | none => (B.zs n).map fun tv => (fun _ => none, tv, t.2)
  | some p => .pure (p.2, p.1, t.2)
theorem act_le (tv fx s) (q : BA Pt Z) (init) (f : BC Pk Z × WS Pt Ky X Z → Rat) (f' : (BC Pk Z × Option _) × _ → Rat)
    (hf : ∀ a tv fx s, f (a, (fx, tv, s)) ≤ f' ((a, some (tv, fx)), s)) :
    ((B.wrapSrc n init).adv (fx, tv, s) q).E f ≤ ((B.act n tv fx q).run (D.src n).adv s).E f' := by
  unfold Round.act; dsimp only
  cases B.own n tv fx q <;> simp only [E_pure, E_map, Prog.run, E_bind] <;> exact hf _ _ _ _

theorem mid_simu : Le 0 (B.mid (Pt := Pt) n) ((B.simu n).on (D.src n)) := by
  refine le_of_kernel (R := B.wrapSrc n _) (R' := (B.simu n).on (D.src n)) (kz B n) (fun _ => 0) (fun _ => Rat.le_refl)
    (fun f f' hf => ?_) ?_
  · simp only [Rat.add_zero] at hf ⊢
    refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_bind _ _ _))) (Rat.le_trans (E_mono _ fun s => ?_) (le_of_eq' (E_map _ _ _).symm))
    have := hf (none, s); simp only [kz, E_map] at this ⊢; exact this
  · rintro ⟨t, s⟩ q f f' _ _ hf
    simp only [Rat.add_zero] at hf ⊢
    have k : ∀ a tv fx s, f (a, (fx, tv, s)) ≤ f' (a, (some (tv, fx), s)) := fun a tv fx s => by
      have := hf a (some (tv, fx), s); simpa only [kz, E_pure] using this
    rcases q with q | q
    · have := hf (.inl (ans D s q.1 q.2)) (t, s)
      cases t <;> simp only [kz, E_map, E_pure] at this ⊢ <;> exact this
    · cases t with
      | none =>
        simp only [kz, E_map, wrap, Prog.run, E_bind]
        exact E_mono _ fun tv => act_le B n _ _ _ q Dist.zero (fun r => f (.inr r.1, r.2)) _ fun a tv fx s => k _ _ _ _
      | some p =>
        simp only [kz, E_map, E_pure, wrap]
        exact act_le B n _ _ _ q Dist.zero (fun r => f (.inr r.1, r.2)) _ fun a tv fx s => k _ _ _ _

/-- **n runs of a one-round program on the arithmetic black box realize the source of slots**, with no error. -/
theorem box_realizes (h : B.Couples) : Realizes 0 (B.box (Pt := Pt) n) (B.simu n) (D.src n) :=
  (box_mid B n h).trans0 (mid_simu B n)

end Frm.Inv
