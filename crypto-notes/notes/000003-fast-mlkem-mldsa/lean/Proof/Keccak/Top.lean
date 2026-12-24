import Proof.Keccak.Sound
/-! # Results as terms in the inputs -/
namespace PQ.Keccak
open Isa Isa.Sym PQ.Spec PQ.Spec.Keccak

inductive Term where
  | load (l : List Atom)
  | absorb (t : Term) (l : List Atom)
  | round (t : Term) (rc : Atom)
  deriving DecidableEq, Repr, Inhabited

def Term.eval (α : Nat → W) : Term → State
  | .load l => (List.range 25).map (atomAt α l)
  | .absorb t l => (List.range 25).map fun k => (t.eval α).getD k 0 ^^^ atomAt α l k
  | .round t rc => Keccak.round (t.eval α) (rc.eval α)

theorem Term.length (α : Nat → W) (t : Term) : (t.eval α).length = 25 := by
  cases t <;> simp [Term.eval, Keccak.round, iota, build]

def Term.permute (t : Term) : Term := roundConstants.foldl (fun t c => .round t (.c c)) t

theorem Term.eval_permute (α : Nat → W) (t : Term) : t.permute.eval α = Keccak.permute (t.eval α) := (Twin.permute_real _).symm

inductive Out where
  | word (a : Atom) (c : W)
  | lane (t : Term) (k : Nat)
  deriving DecidableEq, Repr, Inhabited

def Out.eval (α : Nat → W) : Out → W
  | .word a c => a.eval α ^^^ c
  | .lane t k => (t.eval α).getD k 0

def termAt (T : Trie Term) (s : Nat) : Term := (T.get s).getD (.load [])

def Desc.term (T : Trie Term) : Desc → Term
  | .load l => .load l
  | .absorb s l => .absorb (termAt T s) l
  | .round s rc => .round (termAt T s) rc
  | .view s => termAt T s

def terms : List Desc → Nat → Trie Term → Trie Term
  | [], _, T => T
  | d :: r, i, T => terms r (i + 1) (T.set i (d.term T))

def ordered : List Desc → Nat → Bool
  | [], _ => true
  | .load _ :: r, i => ordered r (i + 1)
  | .absorb s _ :: r, i | .round s _ :: r, i | .view s :: r, i => Nat.blt s i && ordered r (i + 1)

theorem terms_old : ∀ (l : List Desc) (i T s), s < i → termAt (terms l i T) s = termAt T s
  | [], _, _, _, _ => rfl
  | d :: r, i, T, s, h => by
    rw [terms, terms_old r _ _ _ (by omega), termAt, Trie.get_set, if_neg (by omega)]; rfl

theorem terms_at : ∀ (l : List Desc) (i T), ordered l i = true → ∀ s d, l[s]? = some d →
    termAt (terms l i T) (i + s) = d.term (terms l i T)
  | e :: r, i, T, h, s + 1, d, hd => by
    rw [terms, ← Nat.add_assoc, Nat.add_right_comm]
    refine terms_at r _ _ ?_ s d hd
    cases e <;> simp only [ordered, Bool.and_eq_true] at h <;> first | exact h | exact h.2
  | e :: r, i, T, h, 0, d, hd => by
    cases hd
    rw [Nat.add_zero, terms, terms_old r _ _ _ (Nat.lt_succ_self i), termAt, Trie.get_set, if_pos rfl]
    have old : ∀ s, s < i → termAt (terms (e :: r) i T) s = termAt T s := terms_old _ _ _
    cases e <;> simp only [ordered, Bool.and_eq_true, Nat.blt_eq] at h
    · rfl
    all_goals simp only [terms, Desc.term] at old; simp only [Option.getD_some, Desc.term, old _ h.1]

theorem con_terms {l : List Desc} (h : ordered l 0 = true) (α : Nat → W) :
    Con (Trie.ofList l) α fun s => (termAt (terms l 0 .nil) s).eval α := by
  refine ⟨fun s => Term.length _ _, fun s d hd => ?_⟩
  have := terms_at l 0 .nil h s d (by simpa using hd)
  rw [Nat.zero_add] at this
  show Term.eval α _ = _
  rw [this]; cases d <;> rfl

def outOf (T : Trie Term) : V → Option Out
  | .c w => some (.word (.c 0) w)
  | .nm (.atom a) 0 c => some (.word a c)
  | .nm (.lane s k) 0 0#64 => some (.lane (termAt T s) k)
  | _ => none

/-- Inputs stand for themselves, except those with a given value. -/
def inputs (fixed : List (Nat × W)) (n : Nat) : List V :=
  (List.range n).map fun i => match fixed.lookup i with | some w => .c w | none => .nm (.atom (.n i)) 0 0#64

theorem top_sound {g : List W → List W} {prog fixed n outs} {want : List Out} (h : Summary.Holds ⟨prog, inputs fixed n, outs⟩ g)
    (ho : ordered prog 0 = true) (he : outs.map (outOf (terms prog 0 .nil)) = want.map some)
    (x : List W) (α : Nat → W) (hα : ∀ i, i < n → x.getD i 0 = α i) (hf : ∀ e ∈ fixed, x.getD e.1 0 = e.2)
    (hl : (g x).length = want.length) : g x = want.map (·.eval α) := by
  have key := h α _ x (con_terms ho α) fun i v hv => by
    simp only [inputs, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [List.getElem_range, List.length_range] at hi ⊢
    split
    · rename_i w e
      obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 e
      exact hf (i, w) (by simp [e])
    · rw [V.Is, rot_zero, BitVec.xor_zero]; exact hα i hi
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  have hj : j < want.length := hl ▸ h1
  have e := congrArg (·[j]?) he
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.map_eq_some_iff] at e
  obtain ⟨v, hv, e⟩ := e
  have := key j v hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  rw [List.getElem_map]
  unfold outOf at e
  split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> rw [← e, this]
  · exact BitVec.zero_xor.symm
  · rw [rot_zero]; rfl
  · rw [rot_zero, BitVec.xor_zero]; rfl

end PQ.Keccak
