import MoulinHelped.Fallback.Proof.Same
import MoulinHelped.Proof.Findings.UnionBase
import MoulinHelped.Proof.Findings.UnionMine
/-! The parts of the coordinator, and what holds of them on each path. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Common Correct Find
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} (t : Task G) (b : BatchSeen G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ)

/-- One phase, in six rounds if k is 0. -/
def onePhase (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (a : CorruptReply G) (k : ℕ) : Coordinator G (Option (Finding G) × (ℕ → Phase G)) :=
  if k = 0 then (fun r => (r.getLeft?, b.six ts m (r.getRight?.elim [] (·.2.2)))) <$>
      seenAfterCommit t i S (signing t i p ts m) {} (fun j => move (.online (.sign (c j) ts m))) true true c none
  else (fun r => (r.1, b.four ts m r.2)) <$>
    seenFourRounds t i S b.held (fastSigning t i p ts m) {} (fun j => move (.online (.fastSign (c j) ts m (sharedPad t a j)))) true c
/-- The number that the rule gives. -/
def kind (M : Memory G) (a : CorruptReply G) (ts : List ℕ) (m : Bytes) : ℕ := allows M.limit M.log m ts.length (Disjoint a.mute (t.parties \ t.signers))
def taking (k : ℕ) (ts : List ℕ) : List ℕ := if k = 0 then ts else ts.take k
def spent (M : Memory G) (a : CorruptReply G) (m : Bytes) (k n : ℕ) (found : Bool) (s : ℕ) : Log :=
  ⟨m, k ≠ 0, Disjoint a.mute (t.parties \ t.signers), found, #(t.parties \ t.signers), n, s⟩ :: M.log
theorem phases_succ (n p signed M) : phases t b i S c (n + 1) p signed M = askCorrupt {} >>= fun a =>
    match a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none with
    | some (ts, m) => let k := kind t M a ts m; let ts := taking k ts
      onePhase t b i S c p ts m a k >>= fun y => if y.1.isSome then pure ((y.1, signed), { M with log := spent t M a m k ts.length y.1.isSome 0 }) else
        oracles (validSignatures y.2) >>= fun s => phases t b i S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ }
          (signed ∨ 0 < s) { M with log := spent t M a m k ts.length y.1.isSome s, ended := if k = 0 then (y.2, s) :: M.ended else M.ended, short := if k = 0 then M.short else (y.2, s) :: M.short }
    | none => pure ((none, signed), M) := by
  rw [phases]
  congr 1; funext a
  rcases a.request.filter _ with _ | ⟨ts, m⟩
  · rfl
  · dsimp only [onePhase, kind, taking, spent]
    generalize allows _ _ _ _ _ = k
    split_ifs <;> rfl
def batchTail (key : KeyInfo) (n : ℕ) (M : Memory G) : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ) →
    Coordinator G ((Option (Finding G) × Bool) × Memory G)
  | .inl y => pure ((some y, false), M)
  | .inr (κ, h, c) => do
    let v := h.rounds.getLast?.elim {} (·.2); let word := h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
    match ← seenAfterCommit t.afterCommit i t.parties (openMaskedKey t.afterCommit i key word κ.revealed) v
        (fun j => move (.reply (c j) v.broadcast (v.priv j))) true false c none with
    | .inr (some p, c, l) => phases t.afterCommit ⟨t, key, h, l, κ.revealed⟩ i t.parties c n p false M
    | y => pure ((y.getLeft?, false), M)
theorem batch_eq (S : List (Party G)) (key : KeyInfo) (K : Size) (n M) : batch S i key K n M =
    coordBeforeCommit (.batch S.toFinset key K) key ((Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i) {} {} 0 >>=
      batchTail (.batch S.toFinset key K) i key n M := by
  unfold batch
  refine congrArg (_ >>= ·) (funext fun y => ?_)
  rcases y with y | ⟨κ, h, c⟩ <;> rfl

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
theorem always_of_bind {P : β → Prop} (p : Prog Q R α) (f : α → Prog Q R β) (h : Find.Always P (p >>= f)) : Find.Always (fun a => Find.Always P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem always_via {P : α → Prop} (r : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (h : Find.Always P p) : Find.Always P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact always_bind (r x) _ (always_true _) fun y _ => ih y (h y)
theorem fixed_never (g : (x : Q) → R x) (p : Prog Q R Bool) (h : Find.Always (· = false) p) : fixed g p true = 0 := by
  induction p with
  | ret a => cases h; simp [fixed]
  | draw q k ih => simp [fixed, fun b => ih b (h b)]
  | ask x k ih => exact ih _ (h _)
end
theorem hAlways_of_map {P : β → Prop} {p : Coordinator G α} {f : α → β} (h : HAlways P (f <$> p)) : HAlways (fun a => P (f a)) p :=
  fun m => always_of_bind (p m) _ (h m)
theorem Narrows.always {P : β → Prop} {p : Coordinator G α} {q : Coordinator G β} {f : α → β} (r : Narrows (f <$> p) q) (h : HAlways P q) :
    HAlways (fun a => P (f a)) p := hAlways_of_map fun m => by
  have r := r m; have h := h m
  generalize (f <$> p) m = p at r ⊢
  generalize q m = q at r h
  induction r with
  | ret a => exact h
  | draw p _ ih => exact fun b => ih b (h b)
  | move x _ ih => exact fun r => ih r (h r)
  | hear x φ _ ih => exact fun a => ih a (h _)
theorem hAlways_oracles {P : α → Prop} {p : X α} (h : Find.Always P p) : HAlways (G := G) P (oracles p) := fun _ =>
  always_bind (P' := P) _ _ (always_via _ p h) fun _ h => h
theorem gives_of_always {U : Above G} {μ : Mode G (Laws U)} {P : α → Prop} {p : Coordinator G α} (h : HAlways P p) (m z) :
    Gives μ p m z fun a _ _ => P a := by
  have := h m
  unfold Gives
  generalize p m = p at this
  induction p generalizing z with
  | ret a => exact this
  | draw q k ih => exact fun b _ => ih b z (this b)
  | ask x k ih => rcases x with x | x; exacts [fun r _ => ih _ _ (this _), fun a z' _ => ih _ _ (this _)]
theorem valid_le (v : ℕ → Phase G) : Find.Always (· ≤ (v 0).attempts.length) (validSignatures v) :=
  always_bind _ _ (always_true _) fun _ _ => always_bind _ _ (always_true _) fun _ _ => always_bind _ _ (always_true _) fun _ _ =>
    always_bind _ _ (always_true _) fun _ _ => List.countP_le_length.trans ((List.length_filter_le ..).trans (List.length_filter_le ..))

theorem seen_good (p : PostCommit G β) (v x new opens c due) :
    HAlways (fun y => ∀ f ∈ y.getLeft?, Good2 f) (seenAfterCommit t i S p v x new opens c due) := fun m =>
  always_mono (fun r h f hf => h f (by rcases r with ⟨r | r, _⟩ <;> exact hf)) _ (hAlways_of_map (same_late t i S p v x new opens c due ▸ late_good t i S p v x new opens c due) m)
theorem onePhase_good (p ts m a k) : HAlways (fun y => (∀ f ∈ y.1, Good2 f) ∧ (y.2 0).attempts = ts) (onePhase t b i S c p ts m a k) :=
  hAlways_ite (hAlways_map' _ _ (seen_good t i S _ _ _ _ _ _ _) fun _ h => ⟨h, rfl⟩)
    (hAlways_map' _ _ ((same_four t i S _ _ _ _ _).always (brief_good t i S _ _ _ _ _)) fun _ h => ⟨h, rfl⟩)
theorem phases_good (n : ℕ) : ∀ p signed M, HAlways (fun y => ∀ f ∈ y.1.1, Good2 f) (phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ => hAlways_pure nofun
  | succ n ih =>
    intro p signed M
    rw [phases_succ]
    refine hAlways_bind _ _ (hAlways_any _) fun a _ => ?_
    split
    · exact hAlways_bind _ _ (onePhase_good t b i S c _ _ _ _ _) fun y hy => hAlways_ite (hAlways_pure hy.1)
        (hAlways_bind _ _ (hAlways_any _) fun _ _ => ih _ _ _)
    · exact hAlways_pure nofun
theorem batch_good (S : List (Party G)) (key K n M) : HAlways (fun y => ∀ f ∈ y.1.1, Good2 f) (batch S i key K n M) := by
  rw [batch_eq]
  refine hAlways_bind _ _ (early_good _ key _ _ _ _) fun y hy => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact hAlways_pure hy
  refine hAlways_bind _ _ (seen_good _ i _ _ _ _ _ _ _ _) fun y' hy' => ?_
  split
  · exact phases_good _ _ i _ _ n _ _ _
  · exact hAlways_pure hy'
end MoulinHelped.Fallback
