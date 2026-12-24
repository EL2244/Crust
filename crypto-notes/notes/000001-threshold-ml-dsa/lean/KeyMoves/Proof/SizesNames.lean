import KeyMoves.Statement.Sizes
import Mathlib.Tactic.ProxyType

/-! # Words are countable, so names with no collision exist -/
noncomputable section
namespace KeyMoves
open Function
set_option synthInstance.maxSize 4000
variable {T : Sorts} [Countable T.Prof] [Countable T.Name]

instance : Countable (Setting T) := .of_equiv _ (proxy_equiv% (Setting T))
instance : Countable (Com T) := .of_equiv _ (proxy_equiv% (Com T))
instance : Countable Kind := .of_equiv _ (proxy_equiv% Kind)
instance : Countable Role := .of_equiv _ (proxy_equiv% Role)
instance : Countable (Invite T) := .of_equiv _ (proxy_equiv% (Invite T))
instance : Countable (Task T) := .of_equiv _ (proxy_equiv% (Task T))
/-- A number for each key, from numbers for committees and names. -/
def Key.code (a : Com T → ℕ) (b : T.Name → ℕ) : Key T → ℕ
  | .own n => Nat.pair 0 n
  | .common => Nat.pair 1 0
  | .kept p K j n => Nat.pair 2 (Nat.pair (Nat.pair p (a K)) (Nat.pair j n))
  | .stray p x k => Nat.pair 3 (Nat.pair (Nat.pair p x) (code a b k))
  | .seed p n => Nat.pair 4 (Nat.pair p n)
  | .salts p => Nat.pair 5 p
  | .prf k l => Nat.pair 6 (Nat.pair (code a b k) (b l))
  | .both x y => Nat.pair 7 (Nat.pair (code a b x) (code a b y))
instance : Countable (Key T) := by
  obtain ⟨a, ha⟩ := exists_injective_nat (Com T); obtain ⟨b, hb⟩ := exists_injective_nat T.Name
  refine ⟨Key.code a b, fun x => ?_⟩
  induction x <;> intro y h <;> cases y <;> simp only [Key.code, Nat.pair_eq_pair, ha.eq_iff, hb.eq_iff] at h <;> first | omega | grind
instance : Countable (Ct T) := .of_equiv _ (proxy_equiv% (Ct T))
instance : Countable (Leaf T) := .of_equiv _ (proxy_equiv% (Leaf T))
instance : Countable (Seal T) := .of_equiv _ (proxy_equiv% (Seal T))
instance : Countable (Wrap T) := .of_equiv _ (proxy_equiv% (Wrap T))
instance : Countable (Sheet T) := .of_equiv _ (proxy_equiv% (Sheet T))
instance : Countable (Genesis T) := .of_equiv _ (proxy_equiv% (Genesis T))
instance : Countable (Request T) := .of_equiv _ (proxy_equiv% (Request T))
instance : Countable (Answer T) := .of_equiv _ (proxy_equiv% (Answer T))
instance : Countable (Order T) := .of_equiv _ (proxy_equiv% (Order T))
instance : Countable (Entry T) := .of_equiv _ (proxy_equiv% (Entry T))
instance : Countable Tag := .of_equiv _ (proxy_equiv% Tag)
instance : Countable (Use T) := .of_equiv _ (proxy_equiv% (Use T))
instance : Countable (PairUse T) := .of_equiv _ (proxy_equiv% (PairUse T))
instance : Countable (Word T) := .of_equiv _ (proxy_equiv% (Word T))

theorem namesExist : NamesExist := fun T _ _ _ =>
  let ⟨a, ha⟩ := exists_injective_nat (Word T)
  ⟨Infinite.natEmbedding T.Name ∘ a, (Infinite.natEmbedding T.Name).injective.comp ha⟩

end KeyMoves
