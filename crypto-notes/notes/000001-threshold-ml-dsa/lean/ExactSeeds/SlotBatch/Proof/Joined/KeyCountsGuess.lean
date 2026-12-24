import ExactSeeds.SlotBatch.Proof.Joined.KeyCountsHost
/-! The calls of the forger for one key. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)

namespace KeyCounts
section Few
variable {Q Q' α β γ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Values that are read through a partial map are no more. -/
theorem few_image {f : (c : Q) → R c → Option β} (ψ : β → Option γ) {m : ℕ} {p : Prog Q R α} {T : Finset β} (h : Few f m p T) :
    Few (fun c r => (f c r).bind ψ) m p (T.biUnion fun y => (ψ y).toFinset) := by
  induction p generalizing T with
  | ret a =>
    refine le_trans (card_biUnion_le_card_mul _ _ 1 fun y _ => ?_) ((Nat.mul_one _).le.trans h)
    cases ψ y <;> simp
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    refine fun r => (ih r (h r)).mono (fun y hy => ?_) le_rfl
    simp only [mem_union, mem_biUnion, Option.mem_toFinset, Option.mem_def, Option.bind_eq_some_iff] at hy ⊢
    obtain ⟨x, hx, e⟩ | ⟨x, hx, e⟩ := hy
    exacts [⟨x, .inl hx, e⟩, ⟨x, .inr hx, e⟩]
theorem quiet_via {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o 0) (p : Prog Q R α) :
    (p.via g).Calls o 0 :=
  (Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => hg x) (Prog.Calls.none p 0)).mono le_rfl
end Few

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {rho : Rho} {t : Vec 6 Fq} {k : ℕ}

theorem quiet_bench {Q : Type} {R : Q → Type} (o : Q → Bool) (c : S.E.Call) (b : S.Bench) :
    (b.answer (Q := Q) (R := R) rho t k c).Calls o 0 := by
  refine .map ((Prog.Calls.serve (o := Sum.isLeft) (k := 1) (m := 0) (fun x T => ?_)
    (quiet_via (fun z => Prog.Calls.call_zero rfl _) _) _).mono le_rfl)
  rcases x with x | z
  · exact (Prog.Calls.call_one x).map
  · simp only [keeps]
    split
    exacts [trivial, (Prog.Calls.sample _ _).map]

/-- A class of calls under keys, among the calls of the honest parties. -/
def onDown (o : ∀ {J : Setup Γ G}, J.Calls → Bool) : S.Down → Bool
  | .inl _ => false
  | .inr y => o y.2.2
/-- The parties over calls. -/
abbrev parties (S : Suite Γ G) (C : Finset G.H) :=
  host (fun c => call (R := Down.Ans (S := S)) (.inl c)) C fun kid key x (_ : Unit) =>
    (·, ()) <$> call (R := Down.Ans (S := S)) (.inr ⟨kid, key, x⟩)
/-- The forger for one key, at a seed, `t` and a number of the draw. -/
def guessAt (H : Bytes → Out) (C : Finset G.H) (rho : Rho) (t : Vec 6 Fq) (k : ℕ) (B : S.Forger) :
    (S.J (S.K.expandA rho)).Caller (Bytes × Sig) :=
  (·.1.1.2) <$> (B.serve (parties S C) (⟨0, fun _ => [], fun _ _ => none⟩, ())).serve (sorts rho t k H C) (.start S, fun _ => none)

theorem calls_sorts {o : ∀ {J : Setup Γ G}, J.Calls → Bool} (ho : ∀ (J : Setup Γ G) a b c, o (J := J) (.inr (.fix a b c)) = false)
    (c : S.Down) (s) : (sorts rho t k H C c s).Calls o (1 * (onDown o c).toNat) := by
  obtain ⟨b, w⟩ := s
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact ((quiet_bench o c b).mono (Nat.zero_le _)).map
  simp only [sorts]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    refine .map ?_
    simp only [handOn, onDown, one_mul]
    split
    exacts [Prog.Calls.call_zero (ho ..) _, Prog.Calls.call _]
  · exact Prog.Calls.map (quiet_apart _ _ _ _ _)
theorem calls_guessAt {o : ∀ {J : Setup Γ G}, J.Calls → Bool} (ho : ∀ (J : Setup Γ G) a b c, o (J := J) (.inr (.fix a b c)) = false)
    {B : S.Forger} {n : ℕ} (h : B.Calls (onKeys o) n) : (guessAt H C rho t k B).Calls o n :=
  .map ((((h.serve (calls_host (o := onDown o) (.none _) (fun _ => Prog.Calls.call_zero rfl _)
    fun _ _ _ _ => (Prog.Calls.call _).map) _).mono (Nat.one_mul n).le).serve (calls_sorts ho) _).mono (Nat.one_mul n).le)

local instance (priority := 2000) sameInput : DecidableEq ((kid : S.Kid) × kid.J.E.Name) := fun a b => propDecidable (a = b)
/-- The key and input of a start, among the calls of the honest parties. -/
def takenDown : (c : S.Down) → c.Ans → Option ((kid : S.Kid) × kid.J.E.Name)
  | .inl _, _ => none
  | .inr y, a => (⟨y.1, ·⟩) <$> y.1.J.taken y.2.2 a
theorem few_parties {α : Type} {m : ℕ} (x) (s) (T) (k : S.Answers x × S.Memory × Unit → Prog S.Down Down.Ans α)
    (hk : ∀ r, Few takenDown m (k r) (T ∪ (takenUnder x r.1).toFinset)) : Few takenDown m (parties S C x s >>= k) T := by
  have less (r) : Few takenDown m (k r) T := (hk r).mono subset_union_left le_rfl
  by_cases e : ∃ kid y, x = .inr (.under kid y)
  · obtain ⟨kid, y, rfl⟩ := e
    obtain ⟨m', u⟩ := s
    simp only [parties, host]
    split
    · exact fun a => hk (some a, m', ())
    · exact less _
  · refine Few.bind (o := Sum.isRight) (fun c r h => ?_) ((calls_host (o := Sum.isRight)
      (u := fun c => decide (∃ kid y, c = .inr (.under kid y))) (.none _) (fun _ => Prog.Calls.call_zero rfl _) (fun kid key y _ => ?_) x s).mono ?_) less
    · rcases c with c | y
      exacts [absurd h (by simp [takenDown]), rfl]
    · exact ((Prog.Calls.call_one _).mono (by rw [decide_eq_true ⟨kid, y, rfl⟩]; rfl)).map
    · rw [decide_eq_false e]; rfl
/-- An input under a key with the seed `rho`. -/
def atSeed (rho : Rho) (y : (kid : S.Kid) × kid.J.E.Name) : Option (S.J (S.K.expandA rho)).E.Name :=
  if e : y.1.2.1 = rho then some (e ▸ y.2) else none
theorem few_sorts {α : Type} {m : ℕ} (c : S.Down) (s) (T) (l : c.Ans × S.Bench × S.Worlds → (S.J (S.K.expandA rho)).Caller α)
    (hl : ∀ r, Few (Setup.taken _) m (l r) (T ∪ ((takenDown c r.1).bind (atSeed rho)).toFinset)) :
    Few (Setup.taken _) m (sorts rho t k H C c s >>= l) T := by
  have less (r) : Few (Setup.taken _) m (l r) T := (hl r).mono subset_union_left le_rfl
  obtain ⟨b, w⟩ := s
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact Few.bind (o := fun _ => true) (fun _ _ _ => rfl) (quiet_bench _ c b).map less
  simp only [sorts]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ : rho' = rho ∧ _ := e
    have same (a) : (takenDown (.inr ⟨(rid, rho', t'), key, x⟩) a).bind (atSeed rho') = Setup.taken _ x a := by
      simp only [takenDown]
      cases Setup.taken _ x a <;> simp [atSeed]
    simp only [handOn]
    split
    · exact fun a => (less _).mono (by simp [Setup.taken]) le_rfl
    · exact fun a => same a ▸ hl (a, b, w)
  · exact Few.bind (o := fun _ => true) (fun _ _ _ => rfl) (Prog.Calls.map (quiet_apart _ _ _ _ _)) less
theorem keeps_guessAt {B : S.Forger} {m n} (K : Keeps B m n) : Setup.Keeps (guessAt H C rho t k B) n := by
  refine ⟨calls_guessAt ?_ K.batchHashes, calls_guessAt ?_ K.batchSteps, calls_guessAt ?_ K.salts, calls_guessAt ?_ K.batchTests, ?_,
    calls_guessAt ?_ K.hashes, calls_guessAt ?_ K.steps, calls_guessAt ?_ K.tests, calls_guessAt ?_ K.approvals⟩
  any_goals exact fun _ _ _ _ => rfl
  exact few_map (few_serve few_sorts ((few_image (atSeed rho) (few_serve few_parties K.names _)).mono (empty_subset _) le_rfl) _)
end KeyCounts
open KeyCounts

theorem keysCounted : KeysCounted := by
  rintro H Γ G S C r B m n K ⟨⟨rho, A⟩, t⟩
  unfold guess
  split
  · rename_i e
    obtain rfl : S.K.expandA rho = A := e
    have one (k : Fin (r + 1)) := keeps_guessAt (H := H) (C := C) (rho := rho) (t := t) (k := k) K
    exact ⟨fun k => (one k).1, fun k => (one k).2, fun k => (one k).3, fun k => (one k).4, fun k => (one k).5, fun k => (one k).6,
      fun k => (one k).7, fun k => (one k).8, fun k => (one k).9⟩
  · exact ⟨trivial, trivial, trivial, trivial, Nat.zero_le _, trivial, trivial, trivial, trivial⟩
end ExactSeeds.SlotBatch.Joined.Proof
