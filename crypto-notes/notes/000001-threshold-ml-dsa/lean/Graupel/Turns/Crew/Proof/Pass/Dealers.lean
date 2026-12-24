import Graupel.Turns.Crew.Proof.Pass.Held
import Graupel.Turns.Crew.Proof.Pass.Join
/-! # Graupel by turns, the count at a pass: the test in the clear, and a dealer with seeds -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Opens dealt serve_eq self_leaves via_leaves serve_leaves)
open Graupel.Turns.Crew.Held (rule)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

def keys : Prog Oracle Oracle.Ans Keys := keyGen.via fun z => call (Sum.inl z)
/-- The whole game after the keys. -/
def rest (test : Test E) (A : Adversary F Z (Forgery types)) (κ : Keys) : Prog Oracle Oracle.Ans Prop :=
  states F Z κ >>= fun s => (A (κ.table, fun i => if i ∈ C then some (s i) else none)).serve (noting test)
    (⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩, []) >>= fun r => goal F Z r.2.2 r.1 r.2.1
theorem keyed_eq (test A) : (keyed F Z C test).chance A = (Env.random Oracle.dist).Pr (keys >>= fun κ => rest F Z C (test κ) A κ) := by
  refine congrArg (Env.random Oracle.dist).Pr ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (bind_map_left ..).trans
    (bind_congr fun s => ?_)))
  refine (congrArg (· >>= _) ((congrArg (Prog.serve · _ _) (funext fun x => funext fun g => (Functor.map_map ..).symm)).trans
    (Proof.Text.serve_const (fun κ => noting (F := F) (Z := Z) (test κ)) κ ..))).trans (bind_map_left ..)
theorem heldKeyed_eq (test A) : (heldKeyed F Z C test).chance A = (Env.random Oracle.dist).Pr (keys >>= fun κ => states F Z κ >>= fun s =>
    (A (κ.table, fun i => if i ∈ C then some (s i, (rule F Z).empty) else none)).serve (heldAnswer F Z (test κ))
      (⟨⟨κ.table, C.toList.map .corrupt⟩, fun i => (s i, (rule F Z).empty), ()⟩, []) >>= fun r =>
        (rule F Z).goal (goal F Z r.2.2) r.1 r.2.1) := by
  refine congrArg (Env.random Oracle.dist).Pr ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (bind_map_left ..).trans
    (bind_congr fun s => ?_)))
  exact (congrArg (· >>= _) (Proof.Text.serve_const (fun κ => heldAnswer F Z (test κ)) κ ..)).trans (bind_map_left ..)
theorem forge_eq (A) : forge F Z C A = (Env.random Oracle.dist).Pr (keys >>= rest F Z C Opens A) := by
  refine congrArg (Env.random Oracle.dist).Pr ?_
  simp only [play, scheme, deal, keys, Hop.via_bind, map_eq_pure_bind, LawfulMonad.bind_assoc]
  rfl
theorem keyed_relay (test A) : (heldKeyed F Z C test).chance A = (keyed F Z C test).chance (Held.relay F Z A) := by
  refine (heldKeyed_eq F Z C test A).trans (Eq.trans ?_ (keyed_eq F Z C test (Held.relay F Z A)).symm)
  exact Prog.Same.pr (.right _ fun κ => .right _ fun s => relay_same (test κ) C A κ.table s) _
variable {F Z}
theorem stays {p : Party → Secrets} (x : Move (scheme F Z)) (g : Config (scheme F Z)) (h : ∀ i, Reached Z (p i) (g.state i)) :
    Leaves (fun r => ∀ i, Reached Z (p i) (r.2.state i)) ((model F Z).answer x g) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer, if_neg fun c => c.1]; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro c
    refine Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    refine Leaves.bind (P := fun r : (_ × State E) × _ => Reached Z (p i) r.1.2)
      (serve_leaves (P := fun r : _ × State E => Reached Z (p i) r.2) _ (via_leaves _ ?_) _) ?_
    · cases input Z (State.secrets (g.state i)) x with
      | none => exact h i
      | some y => exact Leaves.map _ (via_leaves _ ((self_leaves _).mono fun y u => .step (h i) u))
    · rintro ⟨⟨y, s⟩, z⟩ u j
      by_cases e : j = i
      · subst e; exact (congrArg (Reached Z _) (dif_pos rfl)).mpr u
      · exact (congrArg (Reached Z _) (dif_neg e)).mpr (h j)
theorem same_entries {κ : Keys} (right : E.Right κ) (a : Fin Z.f → RQ) (K) (s : Party → State E)
    (h : ∀ i, Reached Z (dealt F.toPrimitives (Z.f + 1) Z.N κ a K i) (s i)) (x) (r) :
    meeting F Z (inClear κ) s x r = meeting F Z Opens s x r := by
  rcases x with _ | ⟨i, run, _ | (_ | _ | _ | _ | _ | _ | v')⟩ | _ | _ <;> try rfl
  rcases r with _ | ⟨_ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _), _⟩ <;> try rfl
  simp only [meeting]
  cases told : State.run (s i) run with
  | told t rid view live =>
    refine List.filterMap_congr fun n _ => ?_
    cases m : live n with
    | none => rfl
    | some k =>
      cases v' n with
      | none => rfl
      | some l =>
        obtain ⟨-, -, ⟨α, block⟩, iff⟩ := decrypts E Z κ a _ s (fun _ => ⟨rfl, rfl, rfl, rfl⟩) h i run t rid view live told n k m
        exact if_congr ⟨fun c => (iff α right block l).2 (c α block), fun o α' block' => (iff α' right block' l).1 o⟩ rfl rfl
  | _ => rfl
theorem rest_eq {κ : Keys} (right : E.Right κ) (A : Adversary F Z (Forgery types)) : rest F Z C (inClear κ) A κ = rest F Z C Opens A κ := by
  simp only [rest, states, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun K => congrArg (· >>= _) ?_))
  refine serve_eq (I := fun g => ∀ i, Reached Z (dealt F.toPrimitives (Z.f + 1) Z.N κ a K i) (g.1.state i)) (fun x g u => ?_)
    (fun x g u => Leaves.map _ (stays x g.1 u)) _ _ fun _ => .start
  exact congrArg (· <$> _) (funext fun r => by rw [same_entries right a K _ u])
theorem keys_law : lazy Oracle.dist keys (fun _ => none) = keyGenDist :=
  Hop.Moment.tables.1 _ _ _ _ _ Graupel.Oracle.dist Oracle.dist Sum.inl (fun _ => id) keyGen Sum.inl_injective fun _ => PMF.map_id _
/-- Two games that agree on right keys differ by ε at most. -/
theorem apart_le {f f' : Keys → Prog Oracle Oracle.Ans Prop} (same : ∀ κ, E.Right κ → f κ = f' κ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : E.Correct ε) : (Env.random Oracle.dist).Pr (keys >>= f) ≤ (Env.random Oracle.dist).Pr (keys >>= f') + ε := by
  let H := (Env.random Oracle.dist).answer
  let s₀ : (Env.random Oracle.dist).σ := fun _ => none
  let μ := lawWith H keys s₀
  have form (f : Keys → Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).law (keys >>= f) True =
      ∑' r, μ r * ((lawWith H (f r.1) r.2).map Prod.fst) True := by
    have e : (Env.random Oracle.dist).law (keys >>= f) = (lawWith H (keys.bind f) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [e, lawWith_bind, PMF.map_bind, PMF.bind_apply]
  have bad : ∑' r, μ r * (if ¬ E.Right r.1 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have : keyGenDist = μ.map Prod.fst := keys_law.symm.trans (Common.Channels.Quantum.lazy_eq_lawAns _ _ _)
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : E.Right r.1 <;> simp [Set.indicator, u]
  have le : (Env.random Oracle.dist).law (keys >>= f) True ≤ (Env.random Oracle.dist).law (keys >>= f') True + .ofReal ε := by
    rw [form, form]
    refine le_trans ?_ (add_le_add le_rfl bad)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases u : E.Right r.1
    · rw [same _ u]; exact le_self_add
    · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
  unfold Env.Pr
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) le).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0]
theorem onRequest : OnRequest := fun E F Z C => ⟨held_relay C, fun A => (held_relay C _).trans (relay_atOnce C A),
  fun ε A qH M a b c d e f u => (held_relay C A).trans_le (unforgeable E F Z C ε _ qH M a b c d e f (Held.bounded_relay u))⟩
theorem clearing : InClear := fun _ F Z C =>
  have one A : (keyed F Z C onCiphertexts).chance A = forge F Z C A := (keyed_eq ..).trans (forge_eq ..).symm
  ⟨one, fun A => (keyed_relay ..).trans ((one _).trans (held_relay C A).symm), keyed_relay F Z C, fun A ε h0 h => by
    have up := apart_le (fun κ u => rest_eq C u A) h0 h
    have down := apart_le (fun κ u => (rest_eq C u A).symm) h0 h
    have a := forge_eq F Z C A
    have b := keyed_eq F Z C inClear A
    exact abs_le.2 ⟨by linarith, by linarith⟩⟩
theorem under {lim : ∀ {E : Evaluator} (F : Primitives E) Z, Finset Party → ℝ → Adversary F Z (Forgery types) → ℕ → ℕ → ℝ}
    (twice : ∀ (E : Evaluator) (F : Primitives E) Z C ε A qH M, lim F Z C (2 * ε) A qH M = lim F Z C ε A qH M + ε)
    (base : ∀ (E : Evaluator) (F : Primitives E) Z C ε A qH M, Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → E.Correct ε →
      Bounded F Z A qH M → forge F Z C A ≤ lim F Z C ε A qH M) : Under lim := fun E F Z C ε qH qS M D a b c d pos right test ε' which => by
  obtain ⟨one, -, relay, near⟩ := clearing E F Z C
  have whole A (u : Bounded F Z A qH M) : (keyed F Z C test).chance A ≤ lim F Z C ε' A qH M := by
    have := base E F Z C ε A qH M a b c d pos right u
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := which
    · exact (one A).trans_le this
    · have up := (abs_le.1 (near A ε pos right)).2
      rw [twice]
      linarith
  have held A (u : Held.Bounded F Z A qH M) := (relay test A).trans_le (whole _ (Held.bounded_relay u))
  exact ⟨whole, held, fun A u q => ((KeySeed.transfer _ _ _ _ _ _ (keyed F Z C test) A).1 qS D q).trans (add_le_add (whole _ u) le_rfl),
    fun A u q => ((KeySeed.transfer _ _ _ _ _ _ (heldKeyed F Z C test) A).1 qS D q).trans (add_le_add (held _ u) le_rfl)⟩
theorem dealers : Dealers := under (fun _ _ _ _ _ _ _ _ => by unfold limit Graupel.bound; dsimp only; ring) unforgeable
end Graupel.Turns.Crew.Pass
