import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotSpecified.Proof.AroundHost
/-! # All that stands around the planted key is one program -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open Joined.Proof (few_map few_serve)
open Joined.Proof.Keys (Desk Tape Upper base namedOn upper₀ desk₀ memory₀)
open Joined.Proof.KeyCounts (atSeed few_image quiet_via)
open scoped ENNReal

namespace Round
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {C : Finset G.H} {φ : Type} (Φ : Filter Z P RB φ) (f : φ) (F : Family Z) (rho : Rho) (t : Vec 6 Fq) (k : ℕ)

/-- Programs that call the planted key. -/
abbrev Outer (α : Type) := Prog (Handed Z (S.K.expandA rho)) Handed.Ans α
def pass {rho' : Rho} (e : rho' = rho) (c : Handed Z (S.K.expandA rho')) : Outer (Z := Z) rho c.Ans := by
  subst e; exact call (R := Handed.Ans) c
def beside : (c : Low Z) → (Desk S × Tape S) × F.All → Outer (Z := Z) rho (Low.Ans Z c × (Desk S × Tape S) × F.All)
  | .inl c, (d, w) => (fun r => (r.1, r.2, w)) <$> sample (base (some (rho, standIn t)) k c d)
  | .inr y, (d, w) =>
    if e : y.1.2.1 = rho ∧ y.1.2.2 = t ∧ d.1.2[k]? = some y.1.1 then
      (·, d, w) <$> pass rho e.1 (y.2.1, (namedOn d.1 y.1.1).getD 0, y.2.2.2)
    else (fun r => (r.1, d, r.2)) <$> sample (F.call y w)
variable (C) in
def program (A : Attacker Z P RB) : Outer (Z := Z) rho (Bytes × Sig) :=
  (·.1.1.1.1.2) <$> (((A.serve (atop RB C) (memory₀ S)).serve (routed Φ) f).serve upper (upper₀ S)).serve (beside F rho t k)
    (desk₀ S, fun _ => none)

theorem under_beside (O : Single Z rho) (c : Low Z) (u : ((Desk S × Tape S) × F.All) × O.τ) :
    (under O.hand (beside F rho t k) c u).map (fun r => (r.1, r.2.1.1, r.2.1.2, r.2.2)) = lowOn F O t k c (u.1.1, u.1.2, u.2) := by
  obtain ⟨⟨d, w⟩, u⟩ := u
  rcases c with c | ⟨⟨rid, rho', t'⟩, told, key, x⟩
  · simp only [under, beside, lowOn, lawWith_map, lawWith_sample, PMF.map_comp]
    rfl
  · simp only [under, beside, lowOn]
    split
    · rename_i e
      obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
      simp only [pass, Single.cast, lawWith_map, lawWith_call, PMF.map_comp]
      rfl
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      rfl
theorem mean_program (A : Attacker Z P RB) (O : Single Z rho) : inside Φ C F O t k A f = alone O (program C Φ f F rho t k A) := by
  have e := lawWith_abs (fun u : ((Desk S × Tape S) × F.All) × O.τ => (u.1.1, u.1.2, u.2)) (under_beside F rho t k O)
    (((A.serve (atop RB C) (memory₀ S)).serve (routed Φ) f).serve upper (upper₀ S)) ((desk₀ S, fun _ => none), O.first)
  rw [alone, program, mean_lawWith_map, mean_lawWith_serve]
  have e' := congrArg (mean · fun r => ind (O.wins r.2.2.2 r.1.1.1.1.2.1 r.1.1.1.1.2.2)) e
  simp only [mean_map] at e'
  refine Eq.trans ?_ e'.symm
  rw [mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_serve]
  rfl

/-! ## Counts -/

variable (u : (A : Mat) → Under Z A → Bool)
/-- A class of calls under keys, above and below the two simulators. -/
def onDown : Down Z → Bool := Sum.elim (fun _ => false) fun y => u _ y.2.2.2
def onLow : Low Z → Bool := Sum.elim (fun _ => false) fun y => u _ y.2.2.2
theorem calls_routed (c : Below Z P B) (f) : (routed Φ c f).Calls (onDown u) (1 * (onBelow u c).toNat) := by
  rcases c with c | y
  · exact (quiet_via (fun _ => Prog.Calls.call_zero rfl _) _).mono (Nat.zero_le _)
  · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
theorem calls_upper (c : Down Z) (v) : (upper c v).Calls (onLow u) (1 * (onDown u c).toNat) := by
  rcases c with c | y
  · exact ((quiet_via (fun _ => Prog.Calls.call_zero rfl _) _).mono (Nat.zero_le _)).map
  · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
theorem calls_beside (c : Low Z) (v) : (beside F rho t k c v).Calls (fun c => u _ c.2.2) (1 * (onLow u c).toNat) := by
  obtain ⟨d, w⟩ := v
  rcases c with c | ⟨⟨rid, rho', t'⟩, told, key, x⟩
  · exact (Prog.Calls.sample _ _).map
  simp only [beside]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
  · exact (Prog.Calls.sample _ _).map
theorem calls_program {A : Attacker Z P RB} {n : ℕ} (h : A.Calls (onAct u) n) :
    (program C Φ f F rho t k A).Calls (fun c => u _ c.2.2) n :=
  .map ((((((((h.serve (calls_atop u) _).mono (Nat.one_mul n).le).serve (calls_routed Φ u) _).mono (Nat.one_mul n).le).serve
    (calls_upper u) _).mono (Nat.one_mul n).le).serve (calls_beside F rho t k u) _).mono (Nat.one_mul n).le)

/-- Equality of inputs, as the counts decide it. -/
local instance (priority := 2000) sameName : DecidableEq ((kid : S.Kid) × kid.J.E.Name) := fun a b => propDecidable (a = b)
/-- The key and input of a start, above and below the two simulators. -/
def takenDown : (c : Down Z) → c.Ans → Option ((kid : S.Kid) × kid.J.E.Name)
  | .inl _, _ => none
  | .inr y, a => (⟨y.1, ·⟩) <$> Hand.taken y.2.2.2 a
def takenLow : (c : Low Z) → Low.Ans Z c → Option ((kid : S.Kid) × kid.J.E.Name)
  | .inl _, _ => none
  | .inr y, a => (⟨y.1, ·⟩) <$> Hand.taken y.2.2.2 a
theorem few_routed {α : Type} {m : ℕ} (c : Below Z P B) (f) (T) (l : c.Ans RB × φ → Prog (Down Z) (Down.Ans Z) α)
    (hl : ∀ r, Few takenDown m (l r) (T ∪ (takenBelow c r.1).toFinset)) : Few takenDown m (routed Φ c f >>= l) T := by
  have less (r) : Few takenDown m (l r) T := (hl r).mono subset_union_left le_rfl
  rcases c with c | y
  · refine Few.bind (o := Sum.isRight) (fun c r h => ?_) (quiet_via (fun _ => Prog.Calls.call_zero rfl _) _) less
    rcases c with c | y
    exacts [absurd h (by simp [takenDown]), rfl]
  · exact fun a => hl (a, f)
theorem few_upper {α : Type} {m : ℕ} (c : Down Z) (v) (T) (l : c.Ans × Upper S → Prog (Low Z) (Low.Ans Z) α)
    (hl : ∀ r, Few takenLow m (l r) (T ∪ (takenDown c r.1).toFinset)) : Few takenLow m (upper c v >>= l) T := by
  have less (r) : Few takenLow m (l r) T := (hl r).mono subset_union_left le_rfl
  rcases c with c | y
  · refine Few.bind (o := Sum.isRight) (fun c r h => ?_) (Prog.Calls.map (quiet_via (fun _ => Prog.Calls.call_zero rfl _) _)) less
    rcases c with c | y
    exacts [absurd h (by simp [takenLow]), rfl]
  · exact fun a => hl (a, v)
theorem few_beside {α : Type} {m : ℕ} (c : Low Z) (v) (T) (l : Low.Ans Z c × (Desk S × Tape S) × F.All → Outer (Z := Z) rho α)
    (hl : ∀ r, Few (fun c a => Hand.taken c.2.2 a) m (l r) (T ∪ ((takenLow c r.1).bind (atSeed rho)).toFinset)) :
    Few (fun c a => Hand.taken c.2.2 a) m (beside F rho t k c v >>= l) T := by
  have less (r) : Few (fun c a => Hand.taken c.2.2 a) m (l r) T := (hl r).mono subset_union_left le_rfl
  obtain ⟨d, w⟩ := v
  rcases c with c | ⟨⟨rid, rho', t'⟩, told, key, x⟩
  · exact fun _ => less _
  simp only [beside]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    have same (a) : (takenLow (.inr ⟨(rid, rho', t'), told, key, x⟩) a).bind (atSeed rho') = Hand.taken x a := by
      simp only [takenLow]
      cases Hand.taken x a <;> simp [atSeed]
    intro a
    have := hl (a, d, w)
    rw [same] at this
    exact this
  · exact fun _ => less _
theorem tally_program {A : Attacker Z P RB} {m n c} (K : Keeps A m n c) : Tally (program C Φ f F rho t k A) n c := by
  have names : Few (fun c a => Hand.taken c.2.2 a) n.batch.names (program C Φ f F rho t k A) ∅ :=
    few_map (few_serve (few_beside F rho t k) ((few_image (atSeed rho)
      (few_serve few_upper (few_serve (few_routed Φ) (few_serve few_atop K.names _) _) _)).mono (empty_subset _) le_rfl) _)
  refine ⟨(calls_program Φ f F rho t k _ (keeps_hashes K)).of_le ?_, (calls_program Φ f F rho t k _ (of_asks K.batchSteps)).of_le ?_,
    (calls_program Φ f F rho t k _ (keeps_draws K)).of_le ?_, (calls_program Φ f F rho t k _ (of_asks K.batchTests)).of_le ?_, ?_,
    (calls_program Φ f F rho t k _ (of_asks K.steps)).of_le ?_, (calls_program Φ f F rho t k _ (of_asks K.approvals)).of_le ?_,
    (calls_program Φ f F rho t k _ (keeps_clocks K)).of_le ?_⟩
  any_goals
    rintro ⟨a, b, _ | _ | _ | x | _⟩ h
    case ask => cases x <;> exact h
    all_goals exact h
  convert names using 3 with c a
  obtain ⟨_, _, _ | _ | _ | x | _⟩ := c
  case ask => cases x <;> cases a <;> rfl
  all_goals rfl
end Round

theorem around : Around := fun _ _ _ _ _ _ _ C _ Φ f F rho t k A _ _ _ K =>
  ⟨Round.program C Φ f F rho t k A, Round.tally_program Φ f F rho t k K, Round.mean_program Φ f F rho t k A⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof
