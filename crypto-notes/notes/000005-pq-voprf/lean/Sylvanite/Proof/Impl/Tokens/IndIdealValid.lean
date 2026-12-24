import Sylvanite.Proof.Impl.Tokens.IndIdealSide
/-! The simulator forgets no key that a list has selected. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak D : Type} {one : D} {k : Kind} {l : Limits} {slack : ℕ}
  {code : U8} {mac : Bytes → Bytes → Comp Q R Bytes} {short : Bytes → Comp Q R (Option Bytes)}
  {ok : accept.Config → Prop}

/-- Every result satisfies `P`. -/
inductive Ends {Q : Type} {R : Q → Type} {α : Type} (P : α → Prop) : Comp Q R α → Prop
  | pure {a} : P a → Ends P (.pure a)
  | query {q} {k : R q → Comp Q R α} : (∀ r, Ends P (k r)) → Ends P (.query q k)
  | sample {β : Type} {p : PMF β} {k : β → Comp Q R α} : (∀ r, Ends P (k r)) → Ends P (.sample p k)

theorem Ends.bind {Q : Type} {R : Q → Type} {α β : Type} {P : α → Prop} {P' : β → Prop} {c : Comp Q R α} {f} (h : Ends P c)
    (k : ∀ a, P a → Ends P' (f a)) : Ends P' (c >>= f) := by
  induction h with
  | pure h => exact k _ h
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih
theorem Ends.any {Q : Type} {R : Q → Type} {α : Type} (c : Comp Q R α) : Ends (fun _ => True) c := by
  induction c with
  | pure => exact .pure trivial
  | query _ _ ih => exact .query ih
  | sample _ _ ih => exact .sample ih
theorem Ends.map {Q : Type} {R : Q → Type} {α β : Type} {P : β → Prop} (c : Comp Q R α) {f : α → β} (h : ∀ a, P (f a)) : Ends P (f <$> c) :=
  (any c).bind fun a _ => .pure (h a)

theorem simulate_leaves (i a σ) : Ends (fun o => σ.chosen ⊆ o.2.2.chosen)
    (simulate l slack ok code k one short mac i a σ : Sim M Leak D _) := by
  have re : σ.chosen ⊆ σ.chosen := List.Subset.refl _
  cases i <;> simp only [simulate]
  · split <;> exact .pure re
  · split
    · split; exacts [.map _ fun _ => re, .pure re]
    · exact .pure re
  · split
    swap; · exact .pure re
    split
    · exact .pure re
    refine Ends.bind (P := fun o => σ.chosen ⊆ o.2.2.2.chosen) ?_ fun _ h => .map _ fun _ => (keep_chosen ..).symm ▸ h
    generalize Busy.todo _ = t
    cases t <;> simp only [perform]
    case Validate => exact (Ends.any _).bind fun _ _ => by split; exacts [.pure re, .map _ fun _ => re]
    case List => exact .pure (List.subset_append_left ..)
    all_goals
      repeat' split
      all_goals first | exact .pure re | exact .map _ fun _ => re
  all_goals exact .pure re

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {H : ∀ q, R q} {S : Scheme Q R Leak} {X : S.ClientSim}
  {r : ℕ∞}

theorem leaves_flat {G τ α : Type} {RG : G → Type} {P : α → Prop} {h : ∀ q : G, τ → Comp Q R (RG q × τ)} {c : (rom Q R).Adv G RG α}
    (e : Ends P c) {s o} (m : May H (flat h c s) o) : P o.1 := by
  induction e generalizing s with
  | pure x => rw [May, Ind.flat_pure, Comp.eval_pure, PMF.mem_support_pure_iff] at m; exact m ▸ x
  | @query q g _ ih =>
    have : ∃ d : Comp Q R (_ × τ), flat h (.query q g) s = d >>= fun o => flat h (g o.1) o.2 := ⟨_, rfl⟩
    obtain ⟨d, e⟩ := this
    rw [May, e, Comp.eval_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨_, _, m⟩ := m; exact ih _ m
  | @sample _ p g _ ih =>
    rw [May, show flat h (.sample p g) s = Comp.coin p >>= fun b => flat h (g b) s from rfl, Comp.eval_bind,
      PMF.mem_support_bind_iff] at m
    obtain ⟨_, _, m⟩ := m; exact ih _ m

theorem right_chosen {q t o} (h : May H (right k r l slack code mac short ok X q t) o) :
    t.1.2.chosen ⊆ o.2.1.2.chosen := by
  obtain ⟨⟨a, σ⟩, c⟩ := t
  rw [May, right, stack, Comp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨o, h, rfl⟩ := h
  refine leaves_flat (P := fun o => σ.chosen ⊆ o.2.2.chosen) ?_ h
  have re : σ.chosen ⊆ σ.chosen := List.Subset.refl _
  rcases q with ⟨n, m, i⟩ | ⟨_, ⟨⟩⟩ | _ | _ <;> simp only [Simulator.ideal, simulator]
  · split
    · refine Ends.bind (P := fun o => σ.chosen ⊆ o.2.2.chosen) (Ends.bind (simulate_leaves _ _ σ) fun _ h => .pure h)
        fun _ h => .pure h
    · exact .pure re
  all_goals exact .pure re

end Sylvanite.Tok.Ind
