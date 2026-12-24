import Pingo.Game.Wire.Events
import Pingo.Folding.Proof.Logs

/-! # Pingo: what a digest stands on, read from the log before a call that holds it -/
noncomputable section
namespace Pingo.Game.Fooling
open Classical Finset Function
open Common Coin Relation
open scoped ENNReal
variable {Γ : Family} {α : Type}

/-- The calls of the oracles with their answers. -/
abbrev Calls (Γ : Family) := Folding.Log Γ.shape F
/-- A call of an oracle as a call of the mirror. -/
def lifted (e : Σ z : Ora Γ, z.Ans) : Σ c : Cal Γ, c.Ans := ⟨.mint e.1, e.2⟩
/-- The call of an oracle behind a call of the mirror. -/
def lowered : (Σ c : Cal Γ, c.Ans) → Option (Σ z : Ora Γ, z.Ans)
  | ⟨.mint z, a⟩ => some ⟨z, a⟩ | ⟨.fips y, a⟩ => some ⟨.other (.fips y), a⟩ | _ => none
theorem calls_eq (L : Rec Γ) : L.calls = L.filterMap lowered := by
  unfold Rec.calls; congr 1
theorem lowered_cases {e : Σ c : Cal Γ, c.Ans} {e'} (h : lowered e = some e') :
    e = lifted e' ∨ Rec.gives (lifted e') = none ∧ Rec.holds (lifted e').1 = [] := by
  obtain ⟨c, a⟩ := e
  cases c <;> simp only [lowered, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl rfl
theorem has_calls {L : Rec Γ} {z : Ora Γ} {a : z.Ans} (h : L.Has z a) : ⟨z, a⟩ ∈ L.calls :=
  calls_eq L ▸ List.mem_filterMap.2 ⟨_, h, rfl⟩
theorem fips_calls {L : Rec Γ} {y : Bytes} {a : Out} (h : ⟨.fips y, a⟩ ∈ L) : ⟨.other (.fips y), a⟩ ∈ L.calls :=
  calls_eq L ▸ List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- The log of the calls below is a function of the record. -/
theorem logs_logged (p : Common.Prog (Cal Γ) Cal.Ans α) (L : Rec Γ) :
    Folding.logs (S := Γ.shape) (p.serve logged L) L.calls = (fun r => (r, r.2.calls)) <$> p.serve logged L := by
  induction p generalizing L with
  | ret a => rfl
  | draw l k ih => exact congrArg (Common.Prog.draw l) (funext fun b => ih b L)
  | ask x k ih =>
    cases x with
    | fips y => exact congrArg (Common.Prog.ask _) (funext fun a => ih a (⟨.fips y, a⟩ :: L))
    | mint z => exact congrArg (Common.Prog.ask _) (funext fun a => ih a (⟨.mint z, a⟩ :: L))
    | bytes => exact congrArg (Common.Prog.draw _) (funext fun a => ih a (⟨.bytes, a⟩ :: L))
    | note d => exact ih () (⟨.note d, ()⟩ :: L)

theorem suffix_filterMap {β γ : Type} {f : β → Option γ} {e : γ} {A : List γ} :
    ∀ {L : List β}, e :: A <:+ L.filterMap f → ∃ e' A', e' :: A' <:+ L ∧ f e' = some e ∧ A'.filterMap f = A
  | [], h => by simp at h
  | x :: L, h => by
    have more : e :: A <:+ L.filterMap f → ∃ e' A', e' :: A' <:+ x :: L ∧ f e' = some e ∧ A'.filterMap f = A := fun h =>
      let ⟨e', A', s, r⟩ := suffix_filterMap h; ⟨e', A', s.trans (List.suffix_cons _ _), r⟩
    cases hx : f x with
    | none => exact more (by rwa [List.filterMap_cons_none hx] at h)
    | some y =>
      rw [List.filterMap_cons_some hx] at h
      rcases List.suffix_cons_iff.1 h with h | h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨x, L, List.suffix_rfl, hx, rfl⟩
      · exact more h

/-- No call has two answers, and no new call returns a digest that it holds or that an earlier call returned or held. -/
structure Tidy (L : Calls Γ) : Prop where
  single : Folding.Single L
  fresh : ∀ A e d, Folding.Enters L A e → Rec.gives (lifted e) = some d →
    d ∉ Rec.holds (lifted e).1 ∧ ∀ e' ∈ A, Rec.gives (lifted e') ≠ some d ∧ d ∉ Rec.holds (lifted e').1

theorem tidy {L : Rec Γ} (hS : Folding.Single L.calls) (hC : ¬ L.Clash) : Tidy L.calls := by
  refine ⟨hS, fun A e d hE g => ?_⟩
  obtain ⟨e₀, A₀, s, le, rfl⟩ := suffix_filterMap (calls_eq L ▸ hE.1)
  obtain rfl : e₀ = lifted e := (lowered_cases le).resolve_right fun x => by simp [x.1] at g
  have new : ∀ e' ∈ A₀, e'.1 ≠ (lifted e).1 := by
    rintro ⟨c, a⟩ m rfl
    exact hE.2 ⟨e.1, a⟩ (List.mem_filterMap.2 ⟨_, m, rfl⟩) rfl
  refine ⟨fun x => hC ⟨A₀, _, d, s, new, g, .inl x⟩, fun e' m => ?_⟩
  obtain ⟨e₁, m₁, l₁⟩ := List.mem_filterMap.1 m
  rcases lowered_cases l₁ with rfl | x
  · exact ⟨fun y => hC ⟨A₀, _, d, s, new, g, .inr ⟨_, m₁, .inl y⟩⟩, fun y => hC ⟨A₀, _, d, s, new, g, .inr ⟨_, m₁, .inr y⟩⟩⟩
  · simp [x.1, x.2]

theorem Tidy.noClash {L : Calls Γ} (h : Tidy L) : ¬ Folding.Clash L := by
  rintro ⟨A, e, d, hE, g, e', m, x⟩
  have gv : ∀ {e : Σ z : Ora Γ, z.Ans}, Folding.gives e = some d → Rec.gives (lifted e) = some d := by
    rintro ⟨c, a⟩ h
    cases c <;> first | exact h | cases h
  have := (h.fresh A e d hE (gv g)).2 e' m
  rcases x with x | x
  · exact this.1 (gv x)
  · obtain ⟨c, a⟩ := e'
    cases c <;> cases x <;> exact this.2 List.mem_cons_self

/-- The log holds the call that gave the digest `d` at the point `p`. -/
def Gave (L : Calls Γ) (p : Point Γ) (d : Dig) : Prop := ⟨.other (.digest p), d⟩ ∈ L

theorem Tidy.unique {L : Calls Γ} (h : Tidy L) {p p' : Point Γ} {d : Dig} (a : Gave L p d) (a' : Gave L p' d) : p = p' := by
  obtain ⟨A, hA⟩ := Folding.exists_enters h.single a
  obtain ⟨A', hA'⟩ := Folding.exists_enters h.single a'
  rcases hA.cases hA' with x | x | x
  · cases x.1; rfl
  · exact absurd rfl ((h.fresh _ _ d hA' rfl).2 _ (x.subset List.mem_cons_self)).1
  · exact absurd rfl ((h.fresh _ _ d hA rfl).2 _ (x.subset List.mem_cons_self)).1
/-- A digest was given before each call that holds it. -/
theorem Tidy.before {L A : Calls Γ} (h : Tidy L) {e} (s : e :: A <:+ L) {p : Point Γ} {d : Dig} (m : d ∈ Rec.holds (lifted e).1)
    (a : Gave L p d) : Gave A p d := by
  obtain ⟨B, hB⟩ := Folding.exists_enters h.single a
  have := h.fresh _ _ d hB rfl
  rcases List.suffix_or_suffix_of_suffix s hB.1 with x | x <;> rcases List.suffix_cons_iff.1 x with y | y
  · exact absurd ((List.cons.inj y).1 ▸ m) this.1
  · exact absurd m (this.2 _ (y.subset List.mem_cons_self)).2
  · exact absurd ((List.cons.inj y).1 ▸ m) this.1
  · exact y.subset List.mem_cons_self
theorem Tidy.within {L A : Calls Γ} (h : Tidy L) (s : A <:+ L) {e} (me : e ∈ A) {p : Point Γ} {d : Dig}
    (m : d ∈ Rec.holds (lifted e).1) (a : Gave L p d) : Gave A p d := by
  obtain ⟨B, D, rfl⟩ := List.append_of_mem me
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (h.before ((List.suffix_append _ _).trans s) m a))

/-- What a content stands on: the layout, the name, `tr`, the roots and the block. -/
structure Ground (Γ : Family) where (Y : Layout Γ) (pid tr : Dig) (m : Place Γ → Roots Γ) (b : Serial)
def Stands (L : Calls Γ) (ct : Dig) (x : Ground Γ) : Prop := ∃ mu cm g list lst g' d a,
  Gave L (.content x.tr x.b mu cm g) ct ∧ Gave L (.turn lst g' d a) x.tr ∧ Gave L (.list x.pid x.m) lst ∧ Gave L (.pool x.Y list) x.pid
theorem Tidy.stands_unique {L : Calls Γ} (h : Tidy L) {ct : Dig} {x x' : Ground Γ} (a : Stands L ct x) (a' : Stands L ct x') :
    x = x' := by
  obtain ⟨Y, pid, tr, m, b⟩ := x
  obtain ⟨Y', pid', tr', m', b'⟩ := x'
  obtain ⟨_, _, _, _, _, _, _, _, a₁, a₂, a₃, a₄⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, b₁, b₂, b₃, b₄⟩ := a'
  cases h.unique a₁ b₁
  cases h.unique a₂ b₂
  cases h.unique a₃ b₃
  cases h.unique a₄ b₄
  rfl
/-- What the log finds under a content. -/
def ground (A : Calls Γ) (ct : Dig) : Option (Ground Γ) := if h : ∃ x, Stands A ct x then some h.choose else none
theorem Tidy.ground_eq {L A : Calls Γ} (h : Tidy L) {e} (s : e :: A <:+ L) {ct : Dig} (m : ct ∈ Rec.holds (lifted e).1)
    {x : Ground Γ} (a : Stands L ct x) : ground A ct = some x := by
  have s' : A <:+ L := (List.suffix_cons _ _).trans s
  have ex : ∃ x, Stands A ct x := by
    obtain ⟨mu, cm, g, list, lst, g', d, c, a₁, a₂, a₃, a₄⟩ := a
    have b₁ := h.before s m a₁
    have b₂ := h.within s' b₁ List.mem_cons_self a₂
    have b₃ := h.within s' b₂ List.mem_cons_self a₃
    exact ⟨x, mu, cm, g, list, lst, g', d, c, b₁, b₂, b₃, h.within s' b₃ List.mem_cons_self a₄⟩
  obtain ⟨mu, cm, g, list, lst, g', d, c, a₁, a₂, a₃, a₄⟩ := ex.choose_spec
  rw [ground, dif_pos ex, h.stands_unique ⟨mu, cm, g, list, lst, g', d, c, s'.subset a₁, s'.subset a₂, s'.subset a₃, s'.subset a₄⟩ a]
end Pingo.Game.Fooling
