import Ml87.Glaze.Moulin.Proof.Engine.BaseSame
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CopyRound
-- A copy of `MoulinUnaided.Proof.EngineWitness.CopySeat`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {exact : Bool}

section
variable (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (j : Party G) (exact : Bool)
structure Rest (G : Setup) (α : Type) where (fuel : ℕ) (q : Party G → PartyProg G (Option α)) (out : Option (Party G → Option α))
def blank : Got G := ⟨{}, 0, 0, (0, 0, 1, 0), 0, none⟩
def others (q : Party G → PartyProg G (Option α)) : PartyProg G (Party G → Option α ⊕ Sent G × (Got G → PartyProg G (Option α))) :=
  family fun i => if i ∈ P ∧ i ≠ j then upTo (q i) else pure (.inl none)
def hubOf : Network G (Rest G α) := fun m st => match st.out, st.fuel with
  | some _, _ => .pure (blank, st)
  | none, 0 => .pure (blank, { st with out := some fun _ => none })
  | none, n + 1 => (lawD exact (others P j st.q)).map fun r =>
    let ms (i : Party G) : Sent G := if i = j then m else (r i).elim (fun _ => {}) (·.1)
    if ∀ i ∈ P, i ≠ j → (r i).isRight then
      (hub ms j, ⟨n, fun i => if i = j then pure none else (r i).elim pure fun x => x.2 (hub ms i), none⟩)
    else (blank, { st with out := some fun i => if i = j then none else (r i).getLeft?.join })
def close (a : Option α) (st : Rest G α) : PMF (Party G → Option α) := match st.out, st.fuel with
  | some o, _ => .pure o
  | none, 0 => .pure fun _ => none
  | none, _ + 1 => (lawD exact (others P j st.q)).map fun r i => if i = j then a else (r i).getLeft?.join
variable {P hub j exact}
theorem flows_stopped {st : Rest G α} {o : Party G → Option α} (ho : st.out = some o) (p : PartyProg G (Option α)) :
    flows exact (hubOf P hub j exact) p st = (lawD exact p).map (·, st) := by
  rw [lawD_eq]
  induction p with
  | ret b => exact (PMF.pure_map (fun x => (x, st)) b).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind _ _ _).symm
    | send m =>
      show (hubOf P hub j exact m st).bind _ = _
      simp only [hubOf, ho]
      rw [PMF.pure_bind]
      exact (ih blank).trans (by rw [lawOf, portLaw, PMF.pure_bind]; rfl)
theorem close_stopped {st : Rest G α} {o : Party G → Option α} (ho : st.out = some o) (p : PartyProg G (Option α)) :
    (flows exact (hubOf P hub j exact) p st).bind (fun r => close P j exact r.1 r.2) = .pure o := by
  rw [flows_stopped ho, PMF.bind_map]
  have : ∀ a, close P j exact a st = .pure o := fun a => by simp [close, ho]
  simp only [Function.comp_def, this, PMF.bind_const]
theorem close_spent (q : Party G → PartyProg G (Option α)) (p : PartyProg G (Option α)) :
    (flows exact (hubOf P hub j exact) p ⟨0, q, none⟩).bind (fun r => close P j exact r.1 r.2) = .pure fun _ => none := by
  induction p with
  | ret b =>
    change (PMF.pure (b, (⟨0, q, none⟩ : Rest G α))).bind _ = _
    rw [PMF.pure_bind]; rfl
  | coin n k ih => rw [flows_coin, PMF.bind_bind]; simp only [ih, PMF.bind_const]
  | ask x k ih =>
    cases x with
    | draw l =>
      change ((l.pmf exact).bind fun z => flows exact (hubOf P hub j exact) (k z) ⟨0, q, none⟩).bind _ = _
      rw [PMF.bind_bind]; simp only [ih, PMF.bind_const]
    | send m =>
      change ((hubOf P hub j exact m ⟨0, q, none⟩).bind fun r =>
        flows exact (hubOf P hub j exact) (k r.1) r.2).bind _ = _
      simp only [hubOf, PMF.pure_bind]
      exact close_stopped rfl _
theorem lawD_together_seat (hj : j ∈ P) : ∀ (n : ℕ) (q : Party G → PartyProg G (Option α)) (pj : PartyProg G (Option α)),
    lawD exact (together P hub n (Function.update q j pj)) =
      (flows exact (hubOf P hub j exact) pj ⟨n, q, none⟩).bind fun r => close P j exact r.1 r.2 := by
  intro n
  induction n with
  | zero => intro q pj; rw [together_zero, lawD_pure, close_spent]
  | succ n ihn =>
    intro q pj
    let cont (r : Party G → Option α ⊕ Sent G × (Got G → PartyProg G (Option α))) : PartyProg G (Party G → Option α) :=
      if ∀ i ∈ P, (r i).isRight then
        together P hub n fun i => (r i).elim pure fun x => x.2 (hub (fun i => (r i).elim (fun _ => {}) (·.1)) i)
      else pure fun i => (r i).getLeft?.join
    have hsplit : lawD exact (together P hub (n + 1) (Function.update q j pj)) = (lawD exact (upTo pj)).bind fun x =>
        (lawD exact (others P j q)).bind fun r => lawD exact (cont (Function.update r j x)) := by
      rw [together_succ, lawD_bind, lawD_family_first _ j]
      simp only [Function.update_self, hj, if_true]
      rw [PMF.bind_bind]
      refine congrArg _ (funext fun x => ?_)
      have hO : Function.update (fun i => if i ∈ P then upTo (Function.update q j pj i) else (pure (.inl none) : PartyProg G _)) j
          (pure x) = Function.update (fun i => if i ∈ P ∧ i ≠ j then upTo (q i) else (pure (.inl none) : PartyProg G _)) j (pure x) := by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [hO, lawD_family_update_pure, PMF.bind_map]; rfl
    rw [hsplit]; clear hsplit
    induction pj with
    | ret a =>
      rw [show upTo (G := G) (.ret a : PartyProg G (Option α)) = pure (.inl a) from rfl, lawD_pure, PMF.pure_bind]
      change _ = (PMF.pure (a, (⟨n + 1, q, none⟩ : Rest G α))).bind _
      rw [PMF.pure_bind]
      change _ = (lawD exact (others P j q)).map _
      rw [← PMF.bind_pure_comp]
      refine congrArg _ (funext fun r => ?_)
      have : ¬ ∀ i ∈ P, (Function.update r j (Sum.inl a) i).isRight := fun h => by simpa using h j hj
      simp only [cont, if_neg this, lawD_pure, Function.comp_def]
      congr 1; funext i; by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    | coin n' k ih =>
      rw [show upTo (G := G) (.coin n' k) = .coin n' fun i => upTo (k i) from rfl, lawD_eq, lawOf_coin, flows_coin,
        PMF.bind_bind, PMF.bind_bind]
      refine congrArg _ (funext fun i => ?_)
      rw [← lawD_eq]; exact ih i
    | ask x k ih =>
      cases x with
      | draw l =>
        rw [show upTo (G := G) (.ask (.draw l) k) = .ask (.draw l) fun z => upTo (k z) from rfl, lawD_eq]
        change ((l.pmf exact).bind fun z => lawOf (portLaw exact) (upTo (k z))).bind _ =
          ((l.pmf exact).bind fun z => flows exact (hubOf P hub j exact) (k z) ⟨n + 1, q, none⟩).bind _
        rw [PMF.bind_bind, PMF.bind_bind]
        refine congrArg _ (funext fun z => ?_)
        rw [← lawD_eq]; exact ih z
      | send m =>
        rw [show upTo (G := G) (.ask (.send m) k) = pure (.inr (m, k)) from rfl, lawD_pure, PMF.pure_bind]
        change _ = ((hubOf P hub j exact m ⟨n + 1, q, none⟩).bind fun r =>
          flows exact (hubOf P hub j exact) (k r.1) r.2).bind _
        simp only [hubOf]
        rw [PMF.bind_map, PMF.bind_bind]
        refine congrArg _ (funext fun r => ?_)
        simp only [Function.comp_def]
        by_cases hall : ∀ i ∈ P, i ≠ j → (r i).isRight
        · rw [if_pos hall]
          have hall' : ∀ i ∈ P, (Function.update r j (Sum.inr (m, k)) i).isRight := fun i hi => by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, hall i hi hij]
          simp only [cont, if_pos hall']
          have hms : (fun i => (Function.update r j (Sum.inr (m, k)) i).elim (fun _ => ({} : Sent G)) (·.1)) =
              fun i => if i = j then m else (r i).elim (fun _ => {}) (·.1) := by
            funext i; by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
          rw [hms, ← ihn]
          congr 2; funext i; by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        · rw [if_neg hall, close_stopped rfl]
          have hall' : ¬ ∀ i ∈ P, (Function.update r j (Sum.inr (m, k)) i).isRight := fun h => hall fun i hi hij => by
            simpa [hij] using h i hi
          simp only [cont, if_neg hall', lawD_pure]
          congr 1; funext i; by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
end
theorem lawD_together_same_one (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ)
    {p p' : Party G → PartyProg G (Option α)} (j : Party G) (hj : ∀ i ≠ j, p i = p' i) (h : Same exact (p j) (p' j)) :
    lawD exact (together P hub n p) = lawD exact (together P hub n p') := by
  by_cases hjP : j ∈ P
  · have e1 : p = Function.update p j (p j) := (Function.update_eq_self j p).symm
    have e2 : p' = Function.update p j (p' j) := by
      funext i; by_cases hi : i = j
      · subst hi; simp
      · simp [hi, hj i hi]
    rw [e2, lawD_together_seat hjP, e1, lawD_together_seat hjP, ← e1, h]
  · rw [together_outside P hub n fun i hi => hj i fun e => hjP (e ▸ hi)]
theorem lawD_together_same (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ)
    {p p' : Party G → PartyProg G (Option α)} (h : ∀ j, Same exact (p j) (p' j)) :
    lawD exact (together P hub n p) = lawD exact (together P hub n p') := by
  have key : ∀ S : Finset (Party G), lawD exact (together P hub n p) =
      lawD exact (together P hub n fun i => if i ∈ S then p' i else p i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [ih]
      refine lawD_together_same_one P hub n a (fun i hi => ?_) ?_
      · by_cases hS : i ∈ S <;> simp [hS, hi]
      · simp only [Finset.mem_insert, true_or, if_true, ha, if_false]; exact h a
  rw [key Finset.univ]; simp
end MoulinUnaided.Engine.Witness
