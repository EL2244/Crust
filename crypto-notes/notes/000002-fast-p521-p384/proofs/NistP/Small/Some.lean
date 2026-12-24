import NistP.Small.Flow
/-! # The checks, where the result is found with the inputs -/
namespace NistP.Small
open Isa (W Calls Fn Stmt)
open NistP.SmallBase NistP.SmallBase.Trace
variable {p : ℕ} [NeZero p] {X : Format p} {D : Ideal} {k : ℕ} {ι : ℕ → List ℕ}

theorem netCheck_some {base : ℕ} (B : Basic D) {F : Calls} {means given f want x free} {E : Expected} (N : E.Natural)
    (fr : ∀ f, free f → ∀ a, D.pre f a) (c : netCheck X.le means base given f want free E = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X D (F.fn g) k (means g)) (G : ∀ g ∈ given, g.Holds X ι x)
    {Q : List (List ℕ) → Prop} (h : ∀ ι', (∀ i < base, ι' i = ι i) → ∃ r, (E (real p D ι')).Holds D r ∧ Q r) : ∃ r, Shows X (f.eval F x) want r ∧ Q r := by
  obtain ⟨A, c⟩ := Isa.foundOk_elim c
  simp only [Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, T, e, ft⟩ := c
  let ι' := extend base ι (f.nodes F.fn x)
  have same : ∀ i < base, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := p) D ι' _ c2
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c1
  obtain ⟨n, v, rfl, k⟩ := net_sound B H (extend_node ι _) c0 (List.all_eq_true.2 fun g hg => (c1 g hg).1) e M fun g hg => by
    have := G g hg
    have s := same _ (c1 g hg).2
    cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show ι' _ = ι _ from s) ▸ this
  obtain ⟨r, hr, q⟩ := h ι' same
  have := fits_real B.toBasic H N fr ft hr
  refine ⟨r, ?_, q⟩
  exact this.2 ▸ k fun a ha => this.1 _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.map (·.eval D ι' ρ))) ha)

theorem flowCheck_some {base : ℕ} (B : Basic D) {given carry steps x ys free} {E : Expected} (N : E.Natural)
    (fr : ∀ f, free f → ∀ a, D.pre f a) (c : flowCheck X.le base k given carry steps free E = true)
    (run : Ran X D k steps x ys) (G : ∀ g ∈ given, g.Holds X ι x)
    {Q : List (List ℕ) → Prop} (h : ∀ ι', (∀ i < base, ι' i = ι i) → ∃ r, (E (real p D ι')).Holds D r ∧ Q r) : ∃ r, ShowAll X steps ys r ∧ Q r := by
  obtain ⟨A, c⟩ := Isa.foundOk_elim c
  simp only [Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, T, e, ft⟩ := c
  obtain ⟨σ, run⟩ := run.with 0
  let ι' (h : ℕ) := if h < base then ι h else [(σ ((h - base) % steps.length) ((h - base) / steps.length)).toNat]
  have same : ∀ i < base, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := p) D ι' _ c3
  simp only [flowTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨gs, eg, t, et, rfl⟩ := e
  obtain ⟨r, hr, q⟩ := h ι' same
  have := fits_real B.toBasic H N fr ft hr
  refine ⟨r, ?_, q⟩
  refine this.2 ▸ (flow_sound B H c2 et run c0 (fun j i hj => ?_)
    fun a ha => this.1 _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.map (·.eval D ι' ρ))) ha)).2 fun τ hτ g hg => ?_
  · rw [zero_add] at hj
    show (if _ < base then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, zero_add]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have all := each_some eg
    have m : given[i]'(all.length_eq ▸ hi) ∈ given := List.getElem_mem _
    refine Given.fact_holds B H hτ (c1 _ m).1 (all.get (i := i) (all.length_eq ▸ hi) hi) ?_
    have := G _ m
    have s := same _ (c1 _ m).2
    revert this s
    generalize given[i]'_ = g
    intro this s
    cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show ι' _ = ι _ from s) ▸ this

end NistP.Small
