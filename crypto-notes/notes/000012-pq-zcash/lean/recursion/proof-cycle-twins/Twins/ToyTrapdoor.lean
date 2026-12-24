import Twins.ToyChances
/-! The trapdoor on the toy: a listed preimage of tau passes any root, and only the trapdoor event shows. -/
open Classical
noncomputable section
namespace LazyTwins.Toy
open Sys
variable {K : Type} [Field K] {a : Par K}
theorem trap_world (h : a.k1 ≠ a.k2) (s r : K) : Win a (fun E => Free (S a).Clash E → ∃ u, (S a).AccTV E u ∧ u.root = r) 32
    ((.inl (.trap s), a.tau) :: D0 a) := by
  by_contra x
  have n : get (D0 a) (.inl (.trap s)) = none := by simp [D0, LazyTwins.get]
  obtain ⟨D, X, c, p, t, -, F, k, i, -⟩ := honest (w := lost a _ 32) (.pay 0 0) (n := 0) (X := []) (D := (.inl (.trap s), a.tau) :: D0 a)
    ⟨⟨n, id, freeStart.mono fun _ _ _ => False.elim⟩, fun _ _ => get_cons_new n, x⟩ (by simp [Der.cost]) (fun _ m => nomatch m)
  obtain ⟨E, l, R, u, p, -, F, ⟨-, o, h1, h2, h3⟩, -, e, -⟩ := node p le_rfl F .mask r 0 0 [c] ⟨_, i, rfl⟩ (by simpa using k.sett) rfl
    (.inr ⟨s, t _ _ (by simp [LazyTwins.get])⟩)
  refine p.2.2 ⟨.stop, trivial, fun _ _ y f => ?_⟩
  cases y
  have ky : (S a).Keys E := ⟨(keys h).inj, fun d => run_mono p.2.1 ((keys h).key d), List.nil_subset _⟩
  exact ⟨u, ⟨_, TV_ok F (fun x hx y hy e => (Hashed.uniq ky f (F x hx).1 (e ▸ (F y hy).1)).2) (run_mono Sub.rfl.le h1) h2 h3⟩, e⟩
theorem calls_len {T : Ty} {S : Sys T} {W : World T} {q D r E} (b : W.Bound q 0) (x : Ends (W.prog S) D r E) :
    E.length ≤ D.length + q := by
  induction W generalizing q D with
  | stop => cases x; simp
  | check => exact absurd b.1 (by simp)
  | call c k ih =>
    have := b.1
    cases x with
    | old _ x => exact (ih _ (b.2 _) x).trans (by omega)
    | new _ x => exact (ih _ (b.2 _) x).trans (by simp; omega)
/-- **The trapdoor event is needed.** After one call that returns tau, 32 calls give any root an accepted proof with no other event. -/
theorem trap_pr [Fintype K] (h : a.k1 ≠ a.k2) (z : a.tau.1 ≠ 0) (s r : K) : ∃ W : World (T K), W.Bound 32 0 ∧
    1 - (5425 : ℝ) / Fintype.card K ≤ pr (W.prog (S a)) ((.inl (.trap s), a.tau) :: D0 a) fun E =>
      Free (fun D c v => (S a).Clash D c v ∨ (S a).BadCoin D c v ∨ (S a).LatePair D c v) E ∧ ∃ u, (S a).AccTV E u ∧ u.root = r := by
  obtain ⟨W, b, e⟩ := trap_world h s r
  refine ⟨W, b, le_trans ?_ (pr_mono fun r E x f => ⟨f, e r E x (f.mono fun _ _ _ => .inl)⟩)⟩
  let S' : Sys (T K) := { S a with trap := fun _ _ => False }
  have f : ∀ D, S'.find D = (S a).find D := fun D => funext fun x => by
    induction D with
    | nil => rfl
    | cons p D ih => simp only [find, ih]; rfl
  have e1 : (fun D c v => S'.Clash D c v ∨ (S a).BadCoin D c v ∨ S'.LatePair D c v ∨ S'.trap c v) =
      fun D c v => (S a).Clash D c v ∨ (S a).BadCoin D c v ∨ (S a).LatePair D c v := by
    funext D c v
    rw [show S'.trap c v = False from rfl, or_false]
    simp only [Clash, Armed, f]; rfl
  have R := rare (a := a)
  have X := stepEv_badCoin R fun D _ => D
  have := (budget_any_event (S := S') (fam := id) (ε := fun _ : Bool => 4 / Fintype.card K) (t := fun _ => 2) (D0 := (.inl (.trap s), a.tau) :: D0 a) ⟨R.dg, R.ok, fun _ => (dens_false fun _ => id).trans_le (by positivity),
    fun _ _ e => e.elim, R.bad, R.fbad, R.root, R.kn, R.pos⟩ ⟨X.step, X.prf, X.fld⟩ (W.prog (S a)) ?_ 35).trans (kap_le 35)
  · rw [e1] at this
    have := (pr_mono fun r E x n => ⟨E, List.suffix_rfl, List.countP_le_length.trans (calls_len b x), n⟩).trans this
    rw [pr_not] at this
    norm_num at this ⊢; linarith
  · rw [e1]
    refine ⟨by simp [D0, LazyTwins.get], ?_, freeStart.mono fun _ _ _ e => e.imp_right (.imp_right .inl)⟩
    have c : ∀ b, (S a).cls (.inl (.kdf a.reg b)) = .free := fun b => by
      rw [cls, parse_kdf]; exact if_neg (by rintro (⟨_, _, e⟩ | ⟨_, e⟩) <;> cases e)
    have t := R.trapc (.inl (.trap s)) _ ⟨⟨s, rfl⟩, rfl⟩
    have p : (S a).parse (.inl (.trap s)) = none := by
      cases p : (S a).parse (.inl (.trap s)) with
      | none => rfl
      | some e => rw [cls_parse p] at t; cases e <;> cases t
    simp [D0, Clash, BadCoin, LatePair, Armed, late, parse_kdf, c, t, p]
    exact z
end LazyTwins.Toy
