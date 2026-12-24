import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
import ExactSeeds.SlotBatch.Proof.Joined.KeyCountsGuess
/-! All that stands around the planted key is one program. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open Keys (Family Single Low Desk base namedOn lowOn upper upper₀ desk₀ memory₀ layers)
open KeyCounts (onDown takenDown atSeed few_parties few_image quiet_via)
open scoped ENNReal

namespace Round
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {C : Finset G.H} (F : Family S) (rho : Rho) (t : Vec 6 Fq) (k : ℕ)

abbrev Outer (α : Type) := Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans α
def pass {rho' : Rho} (e : rho' = rho) (y : G.H → G.Wires) (x : (S.J (S.K.expandA rho')).Calls) :
    Outer (S := S) rho ((S.J (S.K.expandA rho')).Answers x) := by subst e; exact call (R := Handed.Ans) (y, x)
def lower : (c : Low S) → (Desk S × Keys.Tape S) × F.All → Outer (S := S) rho (Low.Ans S c × (Desk S × Keys.Tape S) × F.All)
  | .inl c, (d, w) => (fun r => (r.1, r.2, w)) <$> sample (base (some (rho, standIn t)) k c d)
  | .inr ⟨kid, key, x⟩, (d, w) =>
    if e : kid.2.1 = rho ∧ kid.2.2 = t ∧ d.1.2[k]? = some kid.1 then (·, d, w) <$> pass rho e.1 ((namedOn d.1 kid.1).getD 0) x
    else (fun r => (r.1, d, r.2)) <$> sample (F.call kid key x w)
variable (C) in
def program (B : S.Forger) : Outer (S := S) rho (Bytes × Sig) :=
  (·.1.1.1.2) <$> ((B.serve (Keys.parties C) (memory₀ S)).serve upper (upper₀ S)).serve (lower F rho t k) (desk₀ S, fun _ => none)

theorem under_lower (O : Single S rho) (c : Low S) (u : ((Desk S × Keys.Tape S) × F.All) × O.τ) :
    (under (hands O) (lower F rho t k) c u).map (fun r => (r.1, r.2.1.1, r.2.1.2, r.2.2)) =
      lowOn F O t k c (u.1.1, u.1.2, u.2) := by
  obtain ⟨⟨d, w⟩, u⟩ := u
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · simp only [under, lower, lowOn, lawWith_map, lawWith_sample, PMF.map_comp]
    rfl
  · simp only [under, lower, lowOn]
    split
    · rename_i e
      obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
      simp only [pass, Single.cast, lawWith_map, lawWith_call, PMF.map_comp]
      rfl
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      rfl
theorem mean_program (B : S.Forger) (O : Single S rho) (φ : Bytes × Sig → O.τ → ℝ≥0∞) :
    mean (lawWith (Keys.right F C O t k) B (Keys.Right.start F O)) (fun z => φ z.1.2 z.2.2.2.2.2) =
      mean (lawWith (hands O) (program C F rho t k B) O.first) fun z => φ z.1 z.2 := by
  have e := lawWith_abs (fun u : ((Desk S × Keys.Tape S) × F.All) × O.τ => (u.1.1, u.1.2, u.2)) (under_lower F rho t k O)
    ((B.serve (Keys.parties C) (memory₀ S)).serve upper (upper₀ S)) ((desk₀ S, fun _ => none), O.first)
  rw [program, mean_lawWith_map, mean_lawWith_serve]
  have e' := congrArg (mean · fun r => φ r.1.1.1.2 r.2.2.2) e
  simp only [mean_map] at e'
  refine Eq.trans ?_ e'.symm
  rw [mean_lawWith_serve, mean_lawWith_serve]
  rfl

/-- A class of calls under keys, below the two simulators. -/
def onLow (o : ∀ {J : Setup Γ G}, J.Calls → Bool) : Low S → Bool
  | .inl _ => false
  | .inr y => o y.2.2
theorem calls_upper (o : ∀ {J : Setup Γ G}, J.Calls → Bool) (c : S.Down) (u) :
    (upper c u).Calls (onLow o) (1 * (onDown o c).toNat) := by
  rcases c with c | y
  · exact ((quiet_via (fun _ => Prog.Calls.call_zero rfl _) _).mono (Nat.zero_le _)).map
  · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
theorem calls_lower (o : ∀ {J : Setup Γ G}, J.Calls → Bool) (c : Low S) (u) :
    (lower F rho t k c u).Calls (fun c => o c.2) (1 * (onLow o c).toNat) := by
  obtain ⟨d, w⟩ := u
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact (Prog.Calls.sample _ _).map
  simp only [lower]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
  · exact (Prog.Calls.sample _ _).map
theorem calls_program (o : ∀ {J : Setup Γ G}, J.Calls → Bool) {B : S.Forger} {n : ℕ} (h : B.Calls (onKeys o) n) :
    (program C F rho t k B).Calls (fun c => o c.2) n :=
  .map ((((((h.serve (KeyCounts.calls_host (o := onDown o) (.none _) (fun _ => Prog.Calls.call_zero rfl _)
    fun _ _ _ _ => (Prog.Calls.call _).map) _).mono (Nat.one_mul n).le).serve (calls_upper o) _).mono (Nat.one_mul n).le).serve
    (calls_lower F rho t k o) _).mono (Nat.one_mul n).le)

theorem quiet_program (o : (A : Mat) → (S.J A).Calls → Bool) {B : S.Forger} (h : B.Calls (atKeys o) 0) :
    (program C F rho t k B).Calls (fun c => o _ c.2) 0 := by
  let down : S.Down → Bool := Sum.elim (fun _ => false) fun y => o _ y.2.2
  let low : Low S → Bool := Sum.elim (fun _ => false) fun y => o _ y.2.2
  have a (c : S.Down) (u) : (upper c u).Calls low (1 * (down c).toNat) := by
    rcases c with c | y
    · exact ((quiet_via (fun _ => Prog.Calls.call_zero rfl _) _).mono (Nat.zero_le _)).map
    · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
  have b (c : Low S) (u) : (lower F rho t k c u).Calls (fun c => o _ c.2) (1 * (low c).toNat) := by
    obtain ⟨d, w⟩ := u
    rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
    · exact (Prog.Calls.sample _ _).map
    simp only [lower]
    split
    · rename_i e
      obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
      exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
    · exact (Prog.Calls.sample _ _).map
  exact .map (((h.serve (KeyCounts.calls_host (o := down) (u := atKeys o) (.none _) (fun _ => Prog.Calls.call_zero rfl _)
    fun _ _ _ _ => (Prog.Calls.call _).map) _).serve a _).serve b _)

local instance (priority := 2000) sameInput : DecidableEq ((kid : S.Kid) × kid.J.E.Name) := fun a b => propDecidable (a = b)
def takenLow : (c : Low S) → Low.Ans S c → Option ((kid : S.Kid) × kid.J.E.Name)
  | .inl _, _ => none
  | .inr y, a => (⟨y.1, ·⟩) <$> y.1.J.taken y.2.2 a
theorem few_upper {α : Type} {m : ℕ} (c : S.Down) (u) (T) (l : c.Ans × Keys.Upper S → Prog (Low S) (Low.Ans S) α)
    (hl : ∀ r, Few takenLow m (l r) (T ∪ (takenDown c r.1).toFinset)) : Few takenLow m (upper c u >>= l) T := by
  have less (r) : Few takenLow m (l r) T := (hl r).mono subset_union_left le_rfl
  rcases c with c | y
  · refine Few.bind (o := Sum.isRight) (fun c r h => ?_) (Prog.Calls.map (quiet_via (fun _ => Prog.Calls.call_zero rfl _) _)) less
    rcases c with c | y
    exacts [absurd h (by simp [takenLow]), rfl]
  · exact fun a => hl (a, u)
theorem few_lower {α : Type} {m : ℕ} (c : Low S) (u) (T) (l : Low.Ans S c × (Desk S × Keys.Tape S) × F.All → Outer (S := S) rho α)
    (hl : ∀ r, Few (fun c a => Setup.taken _ c.2 a) m (l r) (T ∪ ((takenLow c r.1).bind (atSeed rho)).toFinset)) :
    Few (fun c a => Setup.taken _ c.2 a) m (lower F rho t k c u >>= l) T := by
  have less (r) : Few (fun c a => Setup.taken _ c.2 a) m (l r) T := (hl r).mono subset_union_left le_rfl
  obtain ⟨d, w⟩ := u
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact fun _ => less _
  simp only [lower]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    have same (a) : (takenLow (.inr ⟨(rid, rho', t'), key, x⟩) a).bind (atSeed rho') = Setup.taken _ x a := by
      simp only [takenLow]
      cases Setup.taken _ x a <;> simp [atSeed]
    intro a
    have := hl (a, d, w)
    rw [same] at this
    exact this
  · exact fun _ => less _
theorem counted_program {B : S.Forger} {m n} (K : Suite.Keeps B m n) : Counted (program C F rho t k B) n := by
  refine ⟨(calls_program F rho t k _ K.batchHashes).of_le ?_, (calls_program F rho t k _ K.batchSteps).of_le ?_,
    (calls_program F rho t k _ K.salts).of_le ?_, (calls_program F rho t k _ K.batchTests).of_le ?_, ?_,
    (calls_program F rho t k _ K.steps).of_le ?_, (calls_program F rho t k _ K.approvals).of_le ?_⟩
  any_goals
    rintro ⟨y, (z | z) | x⟩ h
    · exact h
    · exact h
    · cases x <;> exact h
  exact few_map (few_serve (few_lower F rho t k) ((few_image (atSeed rho)
    (few_serve few_upper (few_serve few_parties K.names _) _)).mono (empty_subset _) le_rfl) _)
end Round

theorem around : Around := fun _ _ _ C F rho t k B _ _ K =>
  ⟨Round.program C F rho t k B, Round.counted_program F rho t k K, fun o => Round.quiet_program F rho t k o, fun O =>
    Round.mean_program F rho t k B O fun y u => ind (O.wins u y.1 y.2)⟩
end ExactSeeds.SlotBatch.Joined.Proof.Whole
