import MoulinHelped.Fallback.Firm.Statement
import MoulinHelped.Fallback.Proof.Log
/-! The firm coordinator is the coordinator by reach, where the cheaters mute nobody at a request. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Firm
open Classical Finset Shared.Games Moulin.Proof Common Correct Find
variable {G : Setup} {α β : Type} (t : Task G) (b : BatchSeen G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) {L : ℕ}

def reached (a : CorruptReply G) : CorruptReply G := { a with mute := ∅ }
theorem phases_succ (n p signed M) : phases t b i S c (n + 1) p signed M = askCorrupt {} >>= fun a =>
    match (reached a).request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none with
    | some (ts, m) => let k := kind t M (reached a) ts m; let ts := taking k ts
      onePhase t b i S c p ts m (reached a) k >>= fun y => if y.1.isSome then pure ((y.1, signed), { M with log := spent t M (reached a) m k ts.length y.1.isSome 0 }) else
        oracles (validSignatures y.2) >>= fun s => phases t b i S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ }
          (signed ∨ 0 < s) { M with log := spent t M (reached a) m k ts.length y.1.isSome s, ended := if k = 0 then (y.2, s) :: M.ended else M.ended, short := if k = 0 then M.short else (y.2, s) :: M.short }
    | none => pure ((none, signed), M) := by
  rw [phases]
  congr 1; funext a
  have e : decide (Disjoint (∅ : Finset (Party G)) (t.parties \ t.signers)) = true := decide_eq_true (disjoint_empty_left _)
  have e₁ (ts m) : kind t M (reached a) ts m = allows M.limit M.log m ts.length true := congrArg (allows _ _ _ _) e
  have e₂ (m k n f s) : spent t M (reached a) m k n f s = ⟨m, k ≠ 0, true, f, #(t.parties \ t.signers), n, s⟩ :: M.log := congrArg (fun u => Spent.mk _ _ u _ _ _ _ :: _) e
  simp only [e₁, e₂]
  dsimp only [reached]
  rcases a.request.filter _ with _ | ⟨ts, m⟩
  · rfl
  · dsimp only [onePhase, taking]
    generalize allows _ _ _ _ _ = k
    split_ifs <;> rfl
theorem both {p p' : Coordinator G β} {f f' : β → Coordinator G α} (h : Narrows p p') (h' : ∀ b, Narrows (f b) (f' b)) : Narrows (p >>= f) (p' >>= f') := fun m => by
  show Refines ((p m).bind _) ((p' m).bind _)
  have r := h m
  generalize p m = p at r; generalize p' m = p' at r
  induction r with
  | ret a => exact h' _ _
  | draw q _ ih => exact .draw q ih
  | move x _ ih => exact .move x ih
  | hear x φ _ ih => exact .hear x φ ih
theorem hears (φ : CorruptReply G → CorruptReply G) {v} {f f' : _ → Coordinator G α} (h : ∀ a, Narrows (f a) (f' (φ a))) : Narrows (askCorrupt v >>= f) (askCorrupt v >>= f') :=
  fun m => .hear _ φ fun a => h a m
theorem phases_narrows (n : ℕ) : ∀ p signed M, Narrows (phases t b i S c n p signed M) (Fallback.phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ => .refl _
  | succ n ih =>
    intro p signed M
    rw [phases_succ, Fallback.phases_succ]
    refine hears reached fun a => ?_
    rcases (reached a).request.filter _ with _ | ⟨ts, m⟩
    · exact Narrows.refl _
    · exact Narrows.after _ fun y => .ite (.refl _) (.after _ fun s => ih _ _ _)
theorem batch_narrows (S : List (Party G)) (key K n M) : Narrows (batch S i key K n M) (Fallback.batch S i key K n M) := by
  unfold batch Fallback.batch
  refine .after _ fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact .refl _
  refine .after _ fun y => ?_
  rcases y with y | ⟨_ | p, c, l⟩
  exacts [.refl _, .refl _, phases_narrows _ _ _ _ _ _ _ _ _]
theorem life_narrows (key : KeyInfo) (K n : ℕ) : ∀ (p : Selector G) M, Narrows (lifetime key K n p M) (Fallback.lifetime key K n p M) := by
  induction n with
  | zero => exact fun _ _ => .refl _
  | succ n ih =>
    intro p M
    rw [lifetime, Fallback.lifetime]
    refine .after _ fun a => ?_
    rcases p.pick key.committee a.search with ⟨p', _ | _ | ⟨i, W⟩⟩
    · exact .refl _
    · exact .refl _
    exact both (batch_narrows _ _ _ _ _ _) fun ⟨⟨y, s⟩, M'⟩ => both (ih _ _) fun _ => .refl _
theorem gives {U : Above G} {μ : Mode G (Laws U)} {m z} {p q : Coordinator G α} (r : Narrows p q) {Q} (h : Gives μ q m z Q) : Gives μ p m z Q := (r m).wp h

def Held (L : ℕ) (M : Memory G) : Prop := Kept L M ∧ ∀ x ∈ M.log, x.linked
theorem linked (M : Memory G) (h : ∀ x ∈ M.log, x.linked) (a m k n f s) : ∀ x ∈ spent t M (reached a) m k n f s, x.linked :=
  List.forall_mem_cons.2 ⟨by simp [reached], h⟩
theorem phases_held (n : ℕ) : ∀ p signed M, Held L M → HAlways (fun y => Held L y.2) (phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ h => hAlways_pure h
  | succ n ih =>
    intro p signed M ⟨h, h'⟩
    rw [phases_succ]
    refine hAlways_bind _ _ (hAlways_any _) fun a _ => ?_
    split
    · rename_i ts m e
      have ne : ts ≠ [] := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).1
      refine hAlways_bind _ _ (onePhase_good t b i S c _ _ _ _ _) fun y hy => ?_
      split_ifs with e k
      · exact hAlways_pure ⟨⟨h.1, h.spent t _ ne m _ (Nat.zero_le _), by simpa [spent, sixEnded, e] using h.2.2⟩, linked t M h' _ _ _ _ _ _⟩
      all_goals
        exact hAlways_bind _ _ (hAlways_oracles (valid_le _)) fun s hs => ih _ _ _
          ⟨⟨h.1, h.spent t _ ne m _ (hy.2 ▸ hs), by simpa [spent, sixEnded, e, k] using h.2.2⟩, linked t M h' _ _ _ _ _ _⟩
    · exact hAlways_pure ⟨h, h'⟩
theorem batch_held (S : List (Party G)) (key K n M) (h : Held L M) : HAlways (fun y => Held L y.2) (batch S i key K n M) := by
  unfold batch
  refine hAlways_bind _ _ (hAlways_any _) fun y _ => ?_
  rcases y with y | ⟨κ, h', c⟩
  · exact hAlways_pure h
  refine hAlways_bind _ _ (hAlways_any _) fun y' _ => ?_
  split
  · exact phases_held _ _ i _ _ n _ _ _ h
  · exact hAlways_pure h
theorem life_held (key : KeyInfo) (K n : ℕ) : ∀ (p : Selector G) M, Held L M → HAlways (fun y => Held L y.2) (lifetime key K n p M) := by
  induction n with
  | zero => exact fun _ _ h => hAlways_pure h
  | succ n ih =>
    intro p M h
    rw [lifetime]
    refine hAlways_bind _ _ (hAlways_any _) fun a _ => ?_
    split
    · exact hAlways_bind _ _ (batch_held _ _ key _ n M h) fun ⟨⟨y, s⟩, M'⟩ h' => hAlways_bind _ _ (ih _ _ h') fun _ h => hAlways_pure h
    · exact hAlways_pure h
theorem attemptsBounded : AttemptsBounded := fun G B n L => by
  refine le_antisymm ((chance_le_of_fixed _ _ 0 (by simp) fun g => (fixed_never g _ ?_).le).trans_eq rfl) ?_
  · have h : Find.Always (fun y => Held L y.2) (beside B n L ()) := always_bind _ _ (always_serve _ _ B.first
      (hAlways_bind (P := fun y : KeyInfo × _ × Memory G => Held L y.2.2) _ _ (hAlways_any _) (fun a _ => hAlways_bind _ _
        (life_held a.key _ n {} { limit := L } ⟨⟨rfl, fun _ _ s => by simp at s, rfl⟩, nofun⟩) fun _ h => hAlways_pure h) {})) fun _ h => h
    rw [game, Hop.play_on]
    exact always_bind _ _ (always_true _) fun _ _ => always_bind _ _ (always_serve _ _ _ h) fun r hr =>
      decide_eq_false (not_not.2 fun x l s => have k := (show Held L _ from hr).1.2.1 x l s
        ⟨k.2.2.1, fun u f => (k.2.2.2 u).1 f ((show Held L _ from hr).2 x (s.subset List.mem_cons_self))⟩)
  · rw [Hop.chance_eq]; exact ENNReal.toReal_nonneg
end MoulinHelped.Fallback.Firm
