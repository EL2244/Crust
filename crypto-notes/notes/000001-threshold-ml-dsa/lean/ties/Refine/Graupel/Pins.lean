import Refine.Graupel.Statement.Pins
import Refine.Graupel.Witness.Won
import Common.Threshold.Proof.Simulate
/-! # The crate graupel: what pins the game -/
noncomputable section
namespace Refine.Graupel.Pins
open Classical Common Common.Threshold _root_.Graupel _root_.Graupel.Control Finset Function

section
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (ok : Move S → Prop) (C : Finset τ.Id)
/-- The log holds the corruptions of the start and steps under ok. -/
def Kept (pub : τ.Pub) (w : Log S) : Prop :=
  w.pub = pub ∧ (∀ i, w.Corrupt i → i ∈ C) ∧ ∀ i r x o n, .step i r x o n ∈ w.events → ok (.step i r x)
theorem kept (fixed : ∀ w i, ¬ M.corruptible w i) (pub) {p : Prog (Move S) Move.Reply α} (h : Only ok p) :
    ∀ g, Kept ok C pub g.log → Leaves (fun r => Kept ok C pub r.2.log) (p.serve M.answer g) := by
  induction p with
  | ret a => exact fun _ k => k
  | draw d f ih => exact fun g k b => ih b (h b) g k
  | ask x f ih =>
    refine fun g k => Leaves.bind (P := fun r => Kept ok C pub r.2.log) ?_ fun r hr => ih _ (h.2 _) _ hr
    cases x with
    | oracle z => exact Leaves.map _ (Leaves.of_forall (fun _ => k) _)
    | corrupt i => simp only [Model.answer, fixed, false_and, if_false]; exact k
    | ideal c x =>
      simp only [Model.answer]
      split
      exacts [Leaves.map _ (Leaves.of_forall (fun _ => k) _), k]
    | step i r x =>
      simp only [Model.answer]
      split
      · refine Leaves.bind (P := fun _ => True) (Leaves.of_forall (fun _ => trivial) _) fun _ _ =>
          Leaves.bind (P := fun _ => True) (Leaves.of_forall (fun _ => trivial) _) fun y _ => ⟨k.1, fun j hj => k.2.1 j ?_, fun j r' x' o n e => ?_⟩
        · exact (List.mem_cons.1 hj).resolve_left (by simp)
        · rcases List.mem_cons.1 e with e | e
          · cases e; exact h.1
          · exact k.2.2 _ _ _ _ _ e
      · exact k
theorem kept_first (pub) : Kept ok C pub (⟨pub, C.toList.map .corrupt⟩ : Log S) :=
  ⟨rfl, fun i h => by simpa [Log.Corrupt] using h, fun _ _ _ _ _ h => by simp at h⟩
theorem sure_of {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P} (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw d f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ih _ (h _)
/-- Where the corrupt parties fall short of the threshold, some party of each set that is enough took part. -/
theorem some_did {w : Log S} {h : Holding τ} {P} (few : #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T) (e : M.Enough w h P) :
    ∃ c, P c := by
  by_contra none
  rw [not_exists] at none
  simp only [Model.Enough, none, false_or] at e
  omega
end
theorem caps {X A : Type} [Fintype A] {τ : Types} (pick : τ.Aux → Option (X × Finset A)) : ∀ l : List (Command τ),
    let s := {x : X × A | ∃ r I, .sign r ∈ l ∧ pick r.aux = some (x.1, I) ∧ x.2 ∈ I}
    s.Finite ∧ s.ncard ≤ Fintype.card A * l.length
  | [] => by simp
  | c :: l => by
    obtain ⟨a, b⟩ := caps pick l
    intro s
    obtain ⟨t, sub, small⟩ : ∃ t : Finset (X × A), s ⊆ t ∪ _ ∧ #t ≤ Fintype.card A := by
      by_cases h : ∃ r y, c = .sign r ∧ pick r.aux = some y
      · obtain ⟨r, y, rfl, e⟩ := h
        refine ⟨univ.image (y.1, ·), fun x ⟨r', I, m, e', i⟩ => (List.mem_cons.1 m).imp (fun d => ?_) fun d => a.mem_toFinset.1 (a.mem_toFinset.2 ⟨r', I, d, e', i⟩),
          card_image_le⟩
        cases d
        rw [e] at e'; cases e'
        simp
      · exact ⟨∅, fun x ⟨r', I, m, e', i⟩ => (List.mem_cons.1 m).imp (fun d => (h ⟨_, _, d.symm, e'⟩).elim) fun d => ⟨r', I, d, e', i⟩, by simp⟩
    have fin := (t.finite_toSet.union a).subset sub
    refine ⟨fin, (Set.ncard_le_ncard sub (t.finite_toSet.union a)).trans ((Set.ncard_union_le ..).trans ?_)⟩
    rw [Set.ncard_coe_finset, List.length_cons, Nat.mul_succ]
    omega
theorem sum_le {β : Type} (f : β → ℕ) (k : ℕ) (h : ∀ b, f b ≤ k) (l : List β) : (l.map f).sum ≤ k * l.length := by
  have := List.sum_le_card_nsmul (l.map f) k fun x hx => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact h b
  simpa [mul_comm] using this
theorem listed {β γ : Type} (x : Option γ) (l : List β) (f : β → Option γ) : (x.toList ++ l.filterMap f).length ≤ l.length + 1 := by
  have := List.length_filterMap_le f l
  cases x <;> simp <;> omega
theorem allowed : Allowed := fun D f w i r x h => by
  suffices ∀ l : List (Command types), l.length ≤ 2 ^ 54 → Deployment.Capped l from this _ ((listed ..).trans h)
  intro l len
  refine ⟨(sum_le _ 8 (fun c => ?_) l).trans (by omega), ?_⟩
  · split
    · rename_i t; have := t.extra.2; omega
    · omega
  · have := (caps (τ := types) (X := Digest) (A := Attempt) Sum.getRight? l).2
    simp only [Sum.getRight?_eq_some_iff, Fintype.card_fin] at this
    exact this.trans (by omega)

variable (D : Deployment) (f : D.Steps)
/-- The test on moves, read on the machines with the step f. -/
def spares (msg : Bytes) (j : Request types → Party) : Move (D.schemeWith f) → Prop
  | .step i r x => D.Spares msg j (.step i r x)
  | _ => True
theorem passed {α : Type} {msg j} {p : Prog D.Moves Move.Reply α} (h : Only (D.Spares msg j) p) :
    Only (spares D f msg j) (p.via (D.pass f)) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | ideal _ x => exact x.elim
    | step => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | _ => exact ⟨trivial, fun r => ih r (h.2 r)⟩
theorem wonAfter : WonAfter := fun D moment C msg j P hC hj hP O => Witness.fixed_one O (by
  refine sure_bind.2 (sure_bind.2 (sure_map.2 (sure_deal.mono ?_)))
  rintro _ ⟨K, rfl, opens⟩
  set f := D.step (D.X O)
  set M := D.modelWith f
  simp only [Deployment.forgerAfter, via_bind]
  refine sure_serve_bind.2 ((sure_of (kept M _ C (fun _ _ h => h) K.table (passed D f (hP _)) _ (kept_first (spares D f msg j) C K.table))).mono ?_)
  rintro ⟨_, w, st, u⟩ ⟨e, bad, ok⟩
  show Sure O (D.goal f moment (forged D.T D.N O K.table.pk msg) ⟨w, st, u⟩) id
  dsimp only at e bad ok
  have few (h : Holding types) (h0 : h.com.T = D.T) : #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T :=
    lt_of_le_of_lt (card_le_card fun c hc => by
      by_contra n
      exact (mem_filter.1 hc).2 ⟨⟨c, rfl, trivial⟩, fun ⟨i, a, b, _⟩ => n (a ▸ bad i b)⟩) (h0 ▸ hC)
  have still {h new : _} (h0 : h.com.T = D.T) : ¬ M.Agreed w (strictAt 4) h new := fun ⟨aux, a⟩ =>
    let ⟨_, _, _, _, _, _, s⟩ := some_did M (few h h0) a; ok _ _ _ _ _ s
  have given : (D.schemeWith f).given w.pub ⟨K.table.pk, committee D.T D.N⟩ := by rw [e]
  refine sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v => ⟨⟨v, .inl given, fun h reach => few h ?_⟩, ?_⟩))
  · induction reach with
    | first => rfl
    | next _ a ih => exact (still ih a).elim
  · have new (Q : Party → Request types → Prop) (hQ : ∀ c r, Q c r → ∃ run, w.Started c run (.sign r)) :
        M.New w Q true 4 (forged D.T D.N O K.table.pk msg) := fun h line => by
      have : h.com.T = D.T := by
        induction line with
        | first => rfl
        | next _ a _ _ ih => exact (still ih a).elim
      rintro ⟨r, ⟨-, same⟩, enough, all, -⟩
      obtain ⟨c, did⟩ := some_did M (few h this) enough
      obtain ⟨_, _, _, s⟩ := hQ c r did
      obtain ⟨_, _, _, s'⟩ := hQ _ r (all _ (ok _ _ _ _ _ s same).1 ⟨⟨_, rfl, trivial⟩, fun ⟨i, a, b, _⟩ => hj r (a ▸ bad i b)⟩)
      exact (ok _ _ _ _ _ s' same).2 rfl
    cases moment
    · exact fun y => new _ fun c r ⟨i, a, run, s, _⟩ => ⟨run, a ▸ s⟩
    · exact fun y => new _ fun c r ⟨_, run, _, _, s, _⟩ => ⟨run, s⟩)
end Refine.Graupel.Pins
