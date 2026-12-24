import Frm.SelMain
namespace Frm.Pre
open Skel Skel.Dist Comp Classical Frm.Std

/-- LMS and XMSS with 2^h leaves and p chains of w steps. The hash functions of chains, leaves and tree are fixed functions that
read their position. num encodes the leaf index, pt is the point of H for root, index, randomizer and message, and dig reads
the digits, checksum included, from the digest. -/
structure Lms (h p w : Nat) (V In HX HY : Type) where
  v0 : V
  seeds : Dist (Fin (2 ^ h) → Fin p → V)
  rand : Dist V
  step : Nat → Fin p → Nat → V → V
  leaf : Nat → (Fin p → V) → V
  node : Nat → Nat → V → V → V
  num : Nat → V
  pt : V → V → V → In → HX
  dig : HY → Fin p → Fin (w + 1)
/-- Leaf index, randomizer, one value on each chain, and the path. -/
structure LSig (h p : Nat) (V : Type) where
  j : Nat
  α : V
  ys : Fin p → V
  path : Fin h → V

namespace Lms
variable {h p w : Nat} {V In HX HY Pt : Type} (L : Lms h p w V In HX HY)
/-- n steps on chain i of leaf j, from position s. -/
def chain (j : Nat) (i : Fin p) : Nat → Nat → V → V
  | _, 0, y => y
  | s, n + 1, y => chain j i (s + 1) n (L.step j i s y)
/-- The value at position s on chain i of leaf j. -/
def link (x : Fin (2 ^ h) → Fin p → V) (j : Nat) (i : Fin p) (s : Nat) : V := L.chain j i 0 s (x (Fin.ofNat _ j) i)
/-- Node r at height l. -/
def tree (x : Fin (2 ^ h) → Fin p → V) : Nat → Nat → V
  | 0, r => L.leaf r fun i => L.link x r i w
  | l + 1, r => L.node l r (tree x l (2 * r)) (tree x l (2 * r + 1))
def root (x : Fin (2 ^ h) → Fin p → V) : V := L.tree x h 0
def sib (r : Nat) : Nat := if r % 2 = 0 then r + 1 else r - 1
def auth (x : Fin (2 ^ h) → Fin p → V) (j l : Nat) : V := L.tree x l (sib (j / 2 ^ l))
def sig (x : Fin (2 ^ h) → Fin p → V) (j : Nat) (α : V) (y : HY) : LSig h p V :=
  ⟨j, α, fun i => L.link x j i (L.dig y i), fun l => L.auth x j l⟩
/-- **The single-party signer** on leaf j with the randomizer α. -/
def sign (x : Fin (2 ^ h) → Fin p → V) (j : Nat) (α : V) (m : In) : Prog HX HY (LSig h p V) :=
  .ask (L.pt (L.root x) (L.num j) α m) fun y => .ret (L.sig x j α y)
/-- The node at height l above leaf j, from the leaf value z and the path a. -/
def climb (j : Nat) (a : Nat → V) (z : V) : Nat → V
  | 0 => z
  | l + 1 => if j / 2 ^ l % 2 = 0 then L.node l (j / 2 ^ (l + 1)) (climb j a z l) (a l)
      else L.node l (j / 2 ^ (l + 1)) (a l) (climb j a z l)
/-- Finish the chains from the digits of the digest y, and climb to the root. -/
def top (σ : LSig h p V) (y : HY) : V :=
  L.climb σ.j (fun l => if e : l < h then σ.path ⟨l, e⟩ else L.v0)
    (L.leaf σ.j fun i => L.chain σ.j i (L.dig y i) (w - L.dig y i) (σ.ys i)) h
/-- **The verifier**, with the test of the index that RFC 8554 makes. -/
noncomputable def verify (pk : V) (m : In) (σ : LSig h p V) : Prog HX HY Bool :=
  .ask (L.pt pk (L.num σ.j) σ.α m) fun y => .ret (decide (σ.j < 2 ^ h ∧ L.top σ y = pk))
/-- The verifier without that test, as in RFC 8391. -/
noncomputable def verifyAny (pk : V) (m : In) (σ : LSig h p V) : Prog HX HY Bool :=
  .ask (L.pt pk (L.num σ.j) σ.α m) fun y => .ret (decide (L.top σ y = pk))
/-- A verifier of signatures under a root. -/
abbrev Ver (h p : Nat) (V In HX HY : Type) := V → In → LSig h p V → Prog HX HY Bool
/-- The verifier on public data. -/
def vf (ver : Ver h p V In HX HY) : SPb Pt V V → In → LSig h p V → Prog HX HY Bool
  | .inl pk, m, σ => ver pk m σ
  | .inr _, _, _ => .ret false

theorem chain_add (j i) (a b : Nat) : ∀ s y, L.chain j i s (a + b) y = L.chain j i (s + a) b (L.chain j i s a y) := by
  induction a with
  | zero => intro s y; simp only [Nat.zero_add, Nat.add_zero, chain]
  | succ a ih => intro s y; rw [Nat.add_right_comm, chain, ih, chain, Nat.add_assoc, Nat.add_comm 1 a]
theorem link_up (x : Fin (2 ^ h) → Fin p → V) (j i) {s t : Nat} (e : s ≤ t) : L.chain j i s (t - s) (L.link x j i s) = L.link x j i t := by
  unfold link
  conv => rhs; rw [show t = s + (t - s) by omega, chain_add, Nat.zero_add]
theorem climb_tree (x : Fin (2 ^ h) → Fin p → V) (j : Nat) {a : Nat → V} :
    ∀ l, (∀ t, t < l → a t = L.auth x j t) → L.climb j a (L.tree x 0 j) l = L.tree x l (j / 2 ^ l)
  | 0, _ => by simp only [climb, Nat.pow_zero, Nat.div_one]
  | l + 1, e => by
    have d : j / 2 ^ (l + 1) = j / 2 ^ l / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [climb, climb_tree x j l fun t ht => e t (by omega), e l (by omega), tree, auth, sib, d]
    generalize j / 2 ^ l = r
    split
    · rw [show 2 * (r / 2) = r by omega]
    · rw [show 2 * (r / 2) = r - 1 by omega, show r - 1 + 1 = r by omega]
theorem top_sig (x : Fin (2 ^ h) → Fin p → V) {j : Nat} (hj : j < 2 ^ h) (α : V) (y : HY) : L.top (L.sig x j α y) y = L.root x := by
  have e : (fun i => L.chain j i (L.dig y i) (w - L.dig y i) (L.link x j i (L.dig y i))) = fun i => L.link x j i w :=
    funext fun i => L.link_up x j i (Nat.le_of_lt_succ (L.dig y i).isLt)
  show L.climb j _ (L.leaf j fun i => L.chain j i (L.dig y i) (w - L.dig y i) (L.link x j i (L.dig y i))) h = _
  rw [e]
  exact (L.climb_tree x j h fun t ht => dif_pos ht).trans (by rw [Nat.div_eq_of_lt hj]; rfl)
theorem lazy_again {uY : List HY} (hY : uY ≠ []) (τ : Table HX HY) (x : HX) (G : HY → HY → Rat) (c : Rat) (e : ∀ y, G y y = c) :
    (lazy uY τ x).E (fun r => (lazy uY r.2 x).E fun r' => G r.1 r'.1) = c := by
  cases o : look τ x with
  | some y => rw [E_lazy_some o, E_lazy_some o, e]
  | none =>
    rw [E_lazy_none o, E_congr _ fun y => (E_lazy_some (τ := (x, y) :: τ) (y := y) (by simp [look]) _).trans (e y), E_const,
      mass_unif hY, Rat.one_mul]
/-- **Correctness**: on each leaf of the tree, for each key, randomizer, message and table of H, both verifiers accept. -/
theorem correct (x : Fin (2 ^ h) → Fin p → V) {j : Nat} (hj : j < 2 ^ h) (α : V) (m : In) {uY : List HY} (hY : uY ≠ [])
    (τ : Table HX HY) : (((L.sign x j α m).bind (L.verify (L.root x) m)).run (lazy uY) τ).Pr (·.1) = 1 ∧
      (((L.sign x j α m).bind (L.verifyAny (L.root x) m)).run (lazy uY) τ).Pr (·.1) = 1 := by
  simp only [Pr, sign, verify, verifyAny, Prog.bind, E_ask, E_ret]
  exact ⟨lazy_again hY τ _ (fun y y' => ind (decide (j < 2 ^ h ∧ L.top (L.sig x j α y) y' = L.root x))) 1 fun y => by
    simp [hj, L.top_sig x hj], lazy_again hY τ _ (fun y y' => ind (decide (L.top (L.sig x j α y) y' = L.root x))) 1 fun y => by
    simp [L.top_sig x hj]⟩
end Lms

/-- The places of a table: the starts of all chains (in the key), and randomizer, index, chain values and path (in a slot). -/
inductive Pl (h p w : Nat)
  | seed (j : Fin (2 ^ h)) (i : Fin p) | rand | idx | link (i : Fin p) (s : Fin (w + 1)) | path (l : Fin h)

namespace Lms
variable {h p w : Nat} {V In HX HY Pt : Type} (L : Lms h p w V In HX HY)
def key (x : Fin (2 ^ h) → Fin p → V) : Pl h p w → V | .seed j i => x j i | _ => L.v0
def sk (k : Pl h p w → V) : Fin (2 ^ h) → Fin p → V := fun j i => k (.seed j i)
def table (x : Fin (2 ^ h) → Fin p → V) (j : Nat) : Pl h p w → V
  | .idx => L.num j | .link i s => L.link x j i s | .path l => L.auth x j l | _ => L.v0
def withRand (t : Pl h p w → V) (α : V) : Pl h p w → V | .rand => α | q => t q
/-- **LMS and XMSS from a dealer as a selection.** Slot j holds a randomizer, all chain values of leaf j and its path, and its
public part is the index. The digest selects one value on each chain, and the path. -/
def sel : Sel V V In (Pl h p w) V (Fin p → Fin (w + 1)) HX HY where
  v0 := L.v0
  gen := L.seeds.map L.key
  pub k := L.root (sk k)
  leaf j k := if j < 2 ^ h then L.table (sk k) j else fun _ => L.v0
  pre t := L.rand.map fun α => (t .idx, withRand t α)
  first q := match q with | .rand => true | _ => false
  pt pk pp a m _ := L.pt pk pp (a .rand) m
  adm y := some (L.dig y)
  rev d q := match q with | .link i s => d i == s | .path _ => true | _ => false
  bound := 1
/-- The two opened tables from a signature and the digest, and the signature from them. -/
def spread (y : HY) (σ : LSig h p V) : (Pl h p w → V) × Option (Pl h p w → V) :=
  (withRand (fun _ => L.v0) σ.α, some fun q => match q with
    | .link i s => if L.dig y i = s then σ.ys i else L.v0 | .path l => σ.path l | _ => L.v0)
def gather (j : Nat) (y : HY) (a b : Pl h p w → V) : LSig h p V :=
  ⟨j, a .rand, fun i => b (.link i (L.dig y i)), fun l => b (.path l)⟩
/-- **Fin is the signer.** On leaf j of the tree the public part is the index, and Fin makes the call of H that the signer
makes and returns the signature, spread over the places of the table. -/
theorem fin_sign (k : Pl h p w → V) {j : Nat} (hj : j < 2 ^ h) (m : In) :
    (L.sel.two Pt).pre ((L.sel.two Pt).leaf j k) = L.rand.map (fun α => (L.num j, withRand (L.table (sk k) j) α)) ∧
    ∀ α, (L.sel.two Pt).fin k (L.num j) (withRand (L.table (sk k) j) α) m =
      .ask (L.pt (L.root (sk k)) (L.num j) α m) fun y => .ret (L.spread y (L.sig (sk k) j α y)) := by
  refine ⟨by simp only [Sel.two, sel, hj, if_true, table], fun α => ?_⟩
  simp only [Sel.two, sel, Sel.search, hbind, HP.prog, Option.map]
  refine congrArg (Prog.ask _) (funext fun y => congrArg Prog.ret (Prod.ext (funext fun q => ?_) (congrArg some (funext fun q => ?_))))
  · cases q <;> rfl
  · cases q with
    | link i s => by_cases e : L.dig y i = s <;> simp [Sel.proj, e, withRand, table, sig]
    | _ => rfl

end Lms
end Frm.Pre
