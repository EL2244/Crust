import MoulinHelped.Proof.Packed.FindPlan
import MoulinHelped.Proof.Packed.FlowHands
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (δ : Party G → ℕ → Pair)

def honestT : Table G := fun i j => if i ∈ G.corrupt ∨ j ∈ G.corrupt then 0 else T i j
def own₀ (j : Party G) : PartyState G := ⟨fun i => (honestT T j i, honestT T i j), 0, δ j⟩
def replyOf (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (n : ℕ) : Broadcast G :=
  let sums : Vals := ∑ j ∈ t.parties, (said t γ o n j).sum
  let lists : Party G → Vals := fun j => (said t γ o n j).entry j
  let clear : Vals := if n = 11 then (past t γ o).clear t (said t γ o 11) else (r n).word
  { r n with sum := sums, list := lists, word := clear }
def fillOf (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (n : ℕ) (j : Party G) : PartyState G :=
  { o j with received := t.receives (n - 1) (o j).received fun b i => if i = j then due t γ o n b j else 0 }
def build : ℕ → (ℕ → Broadcast G) × (Party G → PartyState G)
  | 0 => (r, own₀ T δ)
  | n + 1 => let γ := Function.update (build n).1 (n + 1) (replyOf t r (build n).1 (build n).2 (n + 1))
      (γ, fillOf t γ (build n).2 (n + 1))
def γOf : ℕ → Broadcast G := (build t r T δ 17).1
def oOf : Party G → PartyState G := (build t r T δ 17).2

theorem build_fst_succ (n m : ℕ) (h : m ≠ n + 1) : (build t r T δ (n + 1)).1 m = (build t r T δ n).1 m := by
  simp only [build, Function.update, dif_neg h]
theorem build_fst_new (n : ℕ) : (build t r T δ (n + 1)).1 (n + 1) = replyOf t r (build t r T δ n).1 (build t r T δ n).2 (n + 1) := by
  simp only [build, Function.update_self]
theorem build_fst_le {m n n' : ℕ} (hm : m ≤ n) (hn : n ≤ n') : (build t r T δ n').1 m = (build t r T δ n).1 m := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ n' hn ih => rw [build_fst_succ t r T δ n' m (by omega), ih]
theorem build_keys (n : ℕ) (j : Party G) : ((build t r T δ n).2 j).streams = (own₀ T δ j).streams := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [build, fillOf] using ih
theorem build_dith (n : ℕ) (j : Party G) : ((build t r T δ n).2 j).dither = δ j := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [build, fillOf] using ih
variable {t}
theorem build_handed (hk : t.slots ≠ 0) {n n' : ℕ} (hn : n ≤ n') (b : Bool) (j : Party G) {x : ℕ} (hx : x < place t b (n + 1)) :
    ((build t r T δ n').2 j).received b j x = ((build t r T δ n).2 j).received b j x := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ n' hn ih =>
    rw [← ih]
    show t.receives (n' + 1 - 1) _ _ b j x = _
    rw [Nat.add_sub_cancel]
    exact hands_keep hk (.inl (lt_of_lt_of_le hx (place_le_of (by omega)))) _ _ j
theorem build_due (hk : t.slots ≠ 0) {n : ℕ} (b : Bool) (j : Party G) {g : ℕ} (hg : g < gives t b (n + 1)) :
    ((build t r T δ (n + 1)).2 j).received b j (place t b (n + 1) + g) =
      due t (build t r T δ (n + 1)).1 (build t r T δ n).2 (n + 1) b j g := by
  show t.receives (n + 1 - 1) _ _ b j _ = _
  rw [Nat.add_sub_cancel, hands_at hk hg]
  simp only [if_true]
  rfl
end MoulinHelped.Packed.Wit
