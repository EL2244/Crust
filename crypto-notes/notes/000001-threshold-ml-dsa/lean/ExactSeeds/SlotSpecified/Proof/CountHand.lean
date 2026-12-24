import ExactSeeds.SlotSpecified.Proof.Defs
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsHost
import SeedEngine.Specified.Proof.RealCountsLayer
/-! # The calls that go on under the planted key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open SeedEngine.Specified (Lots layer)
open SeedEngine.Specified.Proof (realLayer_calls realReplies)
open Joined.Proof (few_map few_serve)

namespace Hand
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {A : Mat} {o : (S.J A).Calls → Bool}

variable (o) in
/-- A class of calls for one key, read on the calls of the layer. -/
def onLayer (b : ℕ) : (S.J A).E.Call → Bool
  | .hash z => o (.inl (.inl z))
  | .draw j => o (.inr (.draw ((S.J A).holder.symm j)))
  | .start j x _ => o (.inr (.start ((S.J A).holder.symm j) x))
  | .join j _ v _ => o (.inr (.join ((S.J A).holder.symm j) b v))
  | .reply j _ e _ => o (.inr (.round ((S.J A).holder.symm j) b e))
  | .verdict j _ v => o (.inr (.verdict ((S.J A).holder.symm j) b v))
  | _ => false
theorem calls_relay (fix : ∀ t u v, o (.inr (.fix t u v)) = false) (y streams b) (c : (S.J A).E.Call) (a) :
    (relay y streams b c a).Calls o (1 * (onLayer o b c).toNat) := by
  rw [Nat.one_mul]
  cases c
  case fix => exact (Prog.Calls.call_zero (fix ..) _).map
  case store | aside | result | peek => trivial
  all_goals exact (Prog.Calls.call _).map
variable (o) in
/-- What a call of the layer costs, if a call of the hash costs at most h. -/
def cost (h b : ℕ) : (Z.low A).Act → ℕ
  | .run (.hash _) | .hash _ => h
  | .run c => (onLayer o b c).toNat + h * (realReplies c).toNat
  | .draw j _ => (onLayer o b (.draw j)).toNat
  | _ => 0
/-- The ask is the reply to a round of a batch. -/
def isRound : (S.J A).Ask → Bool
  | .round .. => true
  | _ => false
variable (o) in
/-- The class o costs at most w for each call under the key. -/
structure Weighs (h : ℕ) (w : Under Z A → ℕ) : Prop where
  typed : ∀ z, (o (.inl (.inl z))).toNat ≤ h
  fix : ∀ t u v, o (.inr (.fix t u v)) = false
  round : ∀ i b e e', o (.inr (.round i b e)) = o (.inr (.round i b e'))
  hash : ∀ z, h ≤ w (.hash z)
  oracle : ∀ z, (o (.inl (.inr z))).toNat ≤ w (.oracle z)
  draw : ∀ i z, (o (.inr (.draw i))).toNat ≤ w (.draw i z)
  ask : ∀ x, (∀ i, x ≠ .draw i) → (o (.inr x)).toNat + h * (isRound x).toNat ≤ w (.ask x)

variable {h : ℕ} {w : Under Z A → ℕ} (W : Weighs o h w) (ω : Lots (Z.Y A)) (g : (Z.low A).long.Streams) (told : Told Z A)
  (y : G.H → G.Wires)
include W in
theorem calls_via (streams b) (c : (Z.low A).Act) (s a) : ((layer (S.J A).X (filling (Z.fill A)) {(S.J A).E.plus}
    (Classical.arbitrary _) ω.1 g c s).serve (relay y streams b) a).Calls o (cost o h b c) := by
  refine (Prog.Calls.serve (calls_relay W.fix y streams b) (realLayer_calls (o := onLayer o b) (b := h) (n := cost o h b) W.typed
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => W.round ..) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun c => ?_)
    (fun _ _ => le_rfl) ..) a).mono (Nat.one_mul _).le
  cases c
  case hash z => exact W.typed z
  all_goals exact le_rfl
include W in
theorem calls_handOn (x : Under Z A) (s) : (handOn ω g told y x s).Calls o (w x) := by
  have ask (x) (n : ∀ i, x ≠ .draw i) : (o (.inr x)).toNat ≤ w (.ask x) := le_self_add.trans (W.ask x n)
  cases x with
  | hash z => exact ((calls_via W ω g y _ _ _ _ _).mono (W.hash z)).map
  | oracle z => exact ((Prog.Calls.call _).mono (W.oracle z)).map
  | draw i z =>
    refine ((calls_via W ω g y _ _ _ _ _).mono ?_).map
    simpa only [cost, onLayer, Equiv.symm_apply_apply] using W.draw i z
  | clock i b u =>
    simp only [handOn]
    cases (s.2 i)[b]?
    exacts [trivial, ((calls_via W ω g y _ _ _ _ _).mono (Nat.zero_le _)).map]
  | ask x =>
    cases x
    case fix => exact ((calls_via W ω g y _ _ _ _ _).mono (Nat.zero_le _)).map
    case draw => trivial
    case start i x =>
      refine ((calls_via W ω g y _ _ _ _ _).mono ?_).map
      simpa only [cost, onLayer, Equiv.symm_apply_apply, realReplies, isRound] using W.ask (.start i x) nofun
    case join i b v =>
      refine ((calls_via W ω g y _ _ _ _ _).mono ?_).map
      simpa only [cost, onLayer, Equiv.symm_apply_apply, realReplies, isRound] using W.ask (.join i b v) nofun
    case round i b v =>
      refine ((calls_via W ω g y _ _ _ _ _).mono ?_).map
      simpa only [cost, onLayer, Equiv.symm_apply_apply, realReplies, isRound] using W.ask (.round i b v) nofun
    case verdict i b v =>
      refine ((calls_via W ω g y _ _ _ _ _).mono ?_).map
      simpa only [cost, onLayer, Equiv.symm_apply_apply, realReplies, isRound] using W.ask (.verdict i b v) nofun
    all_goals exact ((Prog.Calls.call _).mono (ask _ fun _ e => by cases e)).map

/-- The input of a start of a batch that the party takes. -/
def taken : (x : Under Z A) → x.Ans → Option (S.J A).E.Name
  | .ask (.start _ x), .named .. => some x
  | _, _ => none
/-- The starts of batches. -/
def starts : (S.J A).Calls → Bool
  | .inr (.start ..) => true
  | _ => false

/-! ## The classes that the counts name -/

/-- A class of asks, among the calls for one key and among the calls under a key. -/
def asks (u : (S.J A).Ask → Bool) : Under Z A → Bool
  | .ask x => u x
  | _ => false
theorem weighs_asks {u : (S.J A).Ask → Bool} (h₁ : ∀ z, o (.inl z) = false) (fix : ∀ t u v, o (.inr (.fix t u v)) = false)
    (round : ∀ i b e e', o (.inr (.round i b e)) = o (.inr (.round i b e'))) (draw : ∀ i, o (.inr (.draw i)) = false)
    (ask : ∀ x, o (.inr x) = u x) : Weighs (Z := Z) o 0 fun x => 1 * (asks u x).toNat :=
  ⟨fun _ => by simp [h₁], fix, round, fun _ => Nat.zero_le _, fun _ => by simp [h₁], fun _ _ => by simp [draw],
    fun x _ => by simp [asks, ask]⟩
/-- The steps of batches. -/
def steps : (S.J A).Ask → Bool
  | .start .. | .join .. | .round .. => true
  | _ => false
def hashes : Under Z A → Bool
  | .hash _ => true
  | _ => false
def oracles : Under Z A → Bool
  | .oracle _ => true
  | _ => false
def draws : Under Z A → Bool
  | .draw .. => true
  | _ => false
theorem weighs_typed : Weighs (Z := Z) (A := A) (fun | .inl (.inl _) => true | _ => false) 1
    fun x => 1 * (hashes x || asks steps x).toNat :=
  ⟨fun _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => le_rfl, fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
    fun x _ => by cases x <;> first | exact le_rfl | exact Nat.zero_le _⟩
theorem weighs_oracle : Weighs (Z := Z) (A := A) (fun | .inl (.inr _) => true | _ => false) 0 fun x => 1 * (oracles x).toNat :=
  ⟨fun _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => Nat.zero_le _,
    fun x _ => by cases x <;> exact le_rfl⟩
theorem weighs_draw : Weighs (Z := Z) (A := A) (fun | .inr (.draw _) => true | _ => false) 0 fun x => 1 * (draws x).toNat :=
  ⟨fun _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl,
    fun x n => by cases x <;> first | exact le_rfl | exact absurd rfl (n _)⟩

/-- A call goes on with its named points. -/
def host (c : Handed Z A) (s : Seat Z A) :
    Prog (Joined.Proof.Whole.Handed (S.J A)) Joined.Proof.Whole.Handed.Ans (c.Ans × Seat Z A) :=
  (handOn ω g c.1 c.2.1 c.2.2 s).via fun x => call (R := Joined.Proof.Whole.Handed.Ans) (c.2.1, x)
theorem calls_host {u : Under Z A → Bool} (W : Weighs o h fun x => 1 * (u x).toNat) {α : Type} {D : Prog (Handed Z A) Handed.Ans α}
    {n : ℕ} (hD : D.Calls (fun c => u c.2.2) n) (s) : (D.serve (host ω g) s).Calls (fun c => o c.2) n := by
  have one (c : Handed Z A) (s) : (host ω g c s).Calls (fun c => o c.2) (1 * (u c.2.2).toNat) :=
    (Prog.Calls.via (o' := fun c : Joined.Proof.Whole.Handed (S.J A) => o c.2) (k := 1)
      (g := fun x => call (R := Joined.Proof.Whole.Handed.Ans) (c.2.1, x)) (fun _ => (Prog.Calls.call _).mono (Nat.one_mul _).ge)
      (calls_handOn W ω g c.1 c.2.1 c.2.2 s)).mono (Nat.one_mul _).le
  exact (hD.serve one s).mono (Nat.one_mul n).le
theorem quiet_starts {x : Under Z A} (e : ¬ ∃ i v, x = .ask (.start i v)) (s) : (handOn ω g told y x s).Calls starts 0 := by
  refine (calls_handOn (h := 0) (w := fun x => (decide (∃ i v, x = .ask (.start i v))).toNat)
    ⟨fun _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
      fun x _ => ?_⟩ ω g told y x s).mono ?_
  · cases x <;> simp [starts]
  · rw [decide_eq_false e]; rfl
theorem taken_starts (c : (S.J A).Calls) (r) (h : ((S.J A).taken c r).isSome) : starts c := by
  rcases c with c | c
  · exact absurd h (by simp [Setup.taken])
  · cases c <;> first | rfl | exact absurd h (by simp [Setup.taken])
theorem few_handOn {α : Type} {m : ℕ} (x : Under Z A) (s) (T) (k : x.Ans × Seat Z A → (S.J A).Caller α)
    (hk : ∀ r, Few (S.J A).taken m (k r) (T ∪ (taken x r.1).toFinset)) : Few (S.J A).taken m (handOn ω g told y x s >>= k) T := by
  by_cases e : ∃ i v, x = .ask (.start i v)
  · obtain ⟨i, v, rfl⟩ := e
    intro a
    cases a <;> exact hk _
  · exact Few.bind taken_starts (quiet_starts ω g told y e s) fun r => (hk r).mono subset_union_left le_rfl
theorem few_host {α : Type} {m : ℕ} (c : Handed Z A) (s) (T)
    (k : c.Ans × Seat Z A → Prog (Joined.Proof.Whole.Handed (S.J A)) Joined.Proof.Whole.Handed.Ans α)
    (hk : ∀ r, Few (fun c a => (S.J A).taken c.2 a) m (k r) (T ∪ (taken c.2.2 r.1).toFinset)) :
    Few (fun c a => (S.J A).taken c.2 a) m (host ω g c s >>= k) T := by
  obtain ⟨told, y, x⟩ := c
  by_cases e : ∃ i v, x = .ask (.start i v)
  · obtain ⟨i, v, rfl⟩ := e
    intro a
    cases a <;> exact hk _
  · exact Few.bind (o := fun c => starts c.2) (fun c => taken_starts c.2) (Prog.Calls.via (k := 1) (m := 0)
      (fun _ => (Prog.Calls.call _).mono (Nat.one_mul _).ge) (quiet_starts ω g told y e s))
      fun r => (hk r).mono subset_union_left le_rfl

section Tally
variable {α : Type} {D : Prog (Handed Z A) Handed.Ans α} {n : Counts} {t : ℕ}
theorem of_asks {o' : Handed Z A → Bool} (u : (S.J A).Ask → Bool) (e : ∀ a b x, u x → o' (a, b, .ask x)) {m : ℕ} (hD : D.Calls o' m) :
    D.Calls (fun c => asks u c.2.2) m := hD.of_le (by
  rintro ⟨a, b, _ | _ | _ | x | _⟩ h <;> first | exact e _ _ _ h | cases h)
theorem tally_names (h : Tally D n t) : Few (fun c a => taken c.2.2 a) n.batch.names D ∅ := by
  convert h.names using 3 with c a
  obtain ⟨_, _, _ | _ | _ | x | _⟩ := c
  case ask => cases x <;> cases a <;> rfl
  all_goals rfl
/-- **A program that keeps to its counts keeps to the larger counts behind the code that hands calls on.** -/
theorem counted_host (h : Tally D n t) (s) : Joined.Proof.Whole.Counted (Prod.fst <$> D.serve (host ω g) s) (more n) := by
  have typed : D.Calls (fun c => hashes c.2.2 || asks steps c.2.2) (n.batch.hashes + n.batch.steps) :=
    Prog.Calls.or (h.batchHashes.of_le (by rintro ⟨a, b, _ | _ | _ | x | _⟩ h <;> first | rfl | cases h))
      (of_asks steps (fun _ _ x h => by cases x <;> first | rfl | cases h) h.batchSteps)
  have one {o : (S.J A).Calls → Bool} {o' : Handed Z A → Bool} {m : ℕ} (hD : D.Calls o' m) (h₁ : ∀ z, o (.inl z) = false)
      (fix : ∀ t u v, o (.inr (.fix t u v)) = false) (round : ∀ i b e e', o (.inr (.round i b e)) = o (.inr (.round i b e')))
      (draw : ∀ i, o (.inr (.draw i)) = false) (e : ∀ a b x, o (.inr x) → o' (a, b, .ask x)) :
      (Prod.fst <$> D.serve (host ω g) s).Calls (fun c => o c.2) m :=
    (calls_host ω g (weighs_asks h₁ fix round draw fun _ => rfl) (of_asks _ e hD) s).map
  refine ⟨(calls_host ω g weighs_typed typed s).map.of_le ?_,
    (one (o := Sum.elim (fun _ => false) steps) h.batchSteps ?_ ?_ ?_ ?_ ?_).of_le ?_,
    (calls_host ω g weighs_draw (h.salts.of_le ?_) s).map.of_le ?_,
    (one (o := fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) h.batchTests ?_ ?_ ?_ ?_ ?_).of_le ?_,
    few_map (few_serve (few_host ω g) (tally_names h) s),
    (one (o := fun | .inr (.run ..) | .inr (.reply ..) => true | _ => false) h.steps ?_ ?_ ?_ ?_ ?_).of_le ?_,
    (one (o := fun | .inr (.approved ..) => true | _ => false) h.approvals ?_ ?_ ?_ ?_ ?_).of_le ?_⟩
  all_goals first
    | exact fun _ => rfl
    | exact fun _ _ _ => rfl
    | exact fun _ _ _ _ => rfl
    | (intro _ _ x h; cases x <;> first | rfl | cases h)
    | (rintro ⟨_, (_ | _) | x⟩ h; exacts [h, h, by cases x <;> exact h])
    | (rintro ⟨a, b, _ | _ | _ | x | _⟩ h <;> first | rfl | cases h)
end Tally
end Hand
end ExactSeeds.SlotBatch.Joined.Specified.Proof
