import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsHost
/-! The calls of the forger for one key, from the whole protocol. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open SeedEngine.Setup.Setting (Serves Wire wiredSimulator)
open KeyCounts (quiet_bench few_image atSeed)

namespace WholeCounts
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting} {T : Serves S.E Y.keying P}
  {F : P.Dg → Y.keying.Fn} {W : P.Wiring} {H : Bytes → Out} {C : Finset G.H}
  {rho : Rho} {t : Vec 6 Fq} {k : ℕ}

theorem quiet_bottom {Q : Type} {R : Q → Type} (o : Q → Bool) (c g) : (bottom (Q := Q) (R := R) Y W rho t k c g).Calls o 0 := by
  rcases c with (c | known | ⟨a, x⟩) | z
  · cases c
    case fix => trivial
    all_goals exact (quiet_bench o _ _).map
  · exact Prog.Calls.sample_bind fun _ => (quiet_bench ..).map
  · exact (quiet_fetch ..).map
  · exact (quiet_fetch ..).map
theorem quiet_grounded {Q : Type} {R : Q → Type} (o : Q → Bool) (c g) :
    (grounded (Q := Q) (R := R) Y T F W rho t k c g).Calls o 0 := .map (quiet_serve (quiet_bottom o) _ _)

/-- A class of calls under keys, among the calls of the honest parties. -/
def onBelow (o : ∀ {J : Setup Γ G}, J.Calls → Bool) : Below Y W → Bool
  | .inl _ => false
  | .inr y => o y.2.2
/-- The parties over calls. -/
abbrev above (Y : S.Keyring) (W : P.Wiring) (C : Finset G.H) :=
  parties Y W (fun c => call (R := Below.Ans Y W) (.inl c)) C fun kid key x (_ : Unit) =>
    (·, ()) <$> call (R := Below.Ans Y W) (.inr ⟨kid, key, x⟩)
variable (T F H C rho t k) in
/-- The forger for one key, from a first state. -/
def oneAt (g : Ground Y W) (B : S.Attacker W) : (S.J (S.K.expandA rho)).Caller (Bytes × Sig) :=
  (·.1.1.2) <$> (B.serve (above Y W C) (⟨0, fun _ => [], fun _ _ => none⟩, ())).serve (routes Y T F W rho t k H C) (g, Stores.start)

theorem calls_routes {o : ∀ {J : Setup Γ G}, J.Calls → Bool} (ho : ∀ (J : Setup Γ G) a b c, o (J := J) (.inr (.fix a b c)) = false)
    (c : Below Y W) (s) : (routes Y T F W rho t k H C c s).Calls o (1 * (onBelow o c).toNat) := by
  obtain ⟨g, w⟩ := s
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact ((quiet_grounded o c g).mono (Nat.zero_le _)).map
  simp only [routes]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    refine .map ?_
    simp only [passOn, onBelow, one_mul]
    split
    · exact Prog.Calls.call_zero (ho ..) _
    · simp only [handOn]
      exact Prog.Calls.call _
  · exact Prog.Calls.map ((quiet_serve (quiet_grounded o) _ _).mono (Nat.zero_le _))
theorem calls_oneAt {o : ∀ {J : Setup Γ G}, J.Calls → Bool} (ho : ∀ (J : Setup Γ G) a b c, o (J := J) (.inr (.fix a b c)) = false)
    {B : S.Attacker W} {n : ℕ} (h : B.Calls (Acts.mark (onKeys o)) n) (g) : (oneAt T F H C rho t k g B).Calls o n :=
  .map ((((h.serve (calls_parties (o := onBelow o) (u := Acts.mark (onKeys o)) (.none _) (fun _ => Prog.Calls.call_zero rfl _)
    (fun _ => Prog.Calls.call_zero rfl _) (fun _ _ => Prog.Calls.call_zero rfl _)
    fun _ _ _ _ => (Prog.Calls.call _).map) _).mono (Nat.one_mul n).le).serve (calls_routes ho) _).mono (Nat.one_mul n).le)

local instance (priority := 2000) sameInput : DecidableEq ((kid : S.Kid) × kid.J.E.Name) := fun a b => propDecidable (a = b)
/-- The key and input of a start, among the calls of the honest parties. -/
def takenBelow : (c : Below Y W) → c.Ans → Option ((kid : S.Kid) × kid.J.E.Name)
  | .inl _, _ => none
  | .inr y, a => (⟨y.1, ·⟩) <$> y.1.J.taken y.2.2 a
theorem few_above {α : Type} {m : ℕ} (x) (s) (U) (l : Acts.Ans W x × S.Memory × Unit → Prog (Below Y W) (Below.Ans Y W) α)
    (hl : ∀ r, Few takenBelow m (l r) (U ∪ (Acts.taken takenUnder x r.1).toFinset)) : Few takenBelow m (above Y W C x s >>= l) U := by
  have less (r) : Few takenBelow m (l r) U := (hl r).mono subset_union_left le_rfl
  by_cases e : ∃ kid y, x = .inr (.inr (.under kid y))
  · obtain ⟨kid, y, rfl⟩ := e
    obtain ⟨m', u⟩ := s
    simp only [above, parties, host]
    split
    · exact fun a => hl (some a, m', ())
    · exact less _
  · have q : (above Y W C x s).Calls Sum.isRight (1 * (decide (∃ kid y, x = .inr (.inr (.under kid y)))).toNat) :=
      calls_parties (R := Below.Ans Y W) (up := fun c => call (R := Below.Ans Y W) (.inl c)) (u := fun c => decide (∃ kid y, c = .inr (.inr (.under kid y)))) (.none _)
        (fun _ => Prog.Calls.call_zero rfl _) (fun _ => Prog.Calls.call_zero rfl _) (fun _ _ => Prog.Calls.call_zero rfl _)
        (fun kid key y _ => ((Prog.Calls.call_one _).mono (by rw [decide_eq_true ⟨kid, y, rfl⟩]; rfl)).map) x s
    rw [decide_eq_false e] at q
    refine Few.bind (o := Sum.isRight) (fun c r h => ?_) q less
    rcases c with c | y
    exacts [absurd h (by simp [takenBelow]), rfl]
theorem few_routes {α : Type} {m : ℕ} (c : Below Y W) (s) (U)
    (l : c.Ans × Ground Y W × S.Stores → (S.J (S.K.expandA rho)).Caller α)
    (hl : ∀ r, Few (Setup.taken _) m (l r) (U ∪ ((takenBelow c r.1).bind (atSeed rho)).toFinset)) :
    Few (Setup.taken _) m (routes Y T F W rho t k H C c s >>= l) U := by
  have less (r) : Few (Setup.taken _) m (l r) U := (hl r).mono subset_union_left le_rfl
  obtain ⟨g, w⟩ := s
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact Few.bind (o := fun _ => true) (fun _ _ _ => rfl) (quiet_grounded _ c g).map less
  simp only [routes]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    have same (a) : (takenBelow (Y := Y) (W := W) (.inr ⟨(rid, rho', t'), key, x⟩) a).bind (atSeed rho') = Setup.taken _ x a := by
      simp only [takenBelow]
      cases Setup.taken _ x a <;> simp [atSeed]
    simp only [passOn]
    split
    · exact fun a => (less _).mono (by simp [Setup.taken]) le_rfl
    · simp only [handOn]
      exact fun a => same a ▸ hl (a, g, w)
  · exact Few.bind (o := fun _ => true) (fun _ _ _ => rfl) (Prog.Calls.map (quiet_serve (quiet_grounded _) _ _)) less
theorem keeps_oneAt {B : S.Attacker W} {m n q} (K : B.Keeps m n q) (g) : Setup.Keeps (oneAt T F H C rho t k g B) n := by
  refine ⟨calls_oneAt ?_ K.batchHashes g, calls_oneAt ?_ K.batchSteps g, calls_oneAt ?_ K.salts g, calls_oneAt ?_ K.batchTests g, ?_,
    calls_oneAt ?_ K.hashes g, calls_oneAt ?_ K.steps g, calls_oneAt ?_ K.tests g, calls_oneAt ?_ K.approvals g⟩
  any_goals exact fun _ _ _ _ => rfl
  exact few_map (few_serve few_routes ((few_image (atSeed rho) (few_serve few_above K.names _)).mono (empty_subset _) le_rfl) _)
end WholeCounts
open WholeCounts

theorem wholeCounted : WholeCounted := by
  rintro H Γ G S Y P T F W C r q B m n K ⟨⟨rho, A⟩, t⟩
  unfold toOne
  split
  · rename_i e
    obtain rfl : S.K.expandA rho = A := e
    have one (k : Fin (r + 1)) (g) := keeps_oneAt (T := T) (F := F) (H := H) (C := C) (rho := rho) (t := t)
      (k := k) K g
    exact ⟨fun k _ => (one k _).1, fun k _ => (one k _).2, fun k _ => (one k _).3, fun k _ => (one k _).4, fun k _ => (one k _).5,
      fun k _ => (one k _).6, fun k _ => (one k _).7, fun k _ => (one k _).8, fun k _ => (one k _).9⟩
  · exact ⟨trivial, trivial, trivial, trivial, Nat.zero_le _, trivial, trivial, trivial, trivial⟩
end ExactSeeds.SlotBatch.Joined.Proof
