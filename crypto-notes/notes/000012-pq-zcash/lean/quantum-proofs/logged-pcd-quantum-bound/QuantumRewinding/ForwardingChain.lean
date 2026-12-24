import QuantumRewinding.ConcreteDefinition
/-! A system that meets Definition 1, (L) and (N) at every depth and for all hash functions.
The leaf commits to a string by a Merkle tree and opens t random columns.  A node commits to a word that holds
the leaf's body and logs its symbol; it tests the leaf's body, the digest of its child, and one random combination
of all the symbols below it.  Records and bodies have the same size at every level. -/
open Finset
noncomputable section
namespace QuantumRewinding
open Classical Sig

/-- (A1) to (A5). -/
def RoundNodeSpec.verify {S : Sig} (D : RoundNodeSpec S) (b : S.A × (S.Pt → S.Val)) : Prop :=
  (¬ D.node (D.rc b.1 0).1.1.1 ∧ ∀ j < D.dep b.1, D.node (D.rc b.1 (j + 1)).1.1.1 ∧
    ∃ R n, D.ct b.1 (j + 1) = .inr R ∧ D.ix b.1 (j + 1) = some n ∧ R n = some (D.rc b.1 j)) ∧
  (∀ j ≤ D.dep b.1, (D.rc b.1 j).1.1.2 (D.sl b.1 j) = D.hnm (D.ct b.1 j)) ∧
  (∀ j ≤ D.dep b.1, D.fits (D.rc b.1 j) (D.sl b.1 j) (D.ct b.1 j) fun i => b.2 (trunc (D.rc b.1 j).1 i)) ∧
  D.Check (D.rc b.1 (D.dep b.1)) (D.bd b.1) ∧
  ∀ j ≤ D.dep b.1, ∀ j' ≤ D.dep b.1, trunc (D.rc b.1 j).1 0 = trunc (D.rc b.1 j').1 0 → j = j'

namespace Fwd
/-- The field, positions, statements, strings and digests; word length k, openings t, tree depth h, depth d. -/
structure Shape where
  (K Pos Stmt Str Dg : Type)
  (k t h d : ℕ)
  [fK : Fintype K] [fld : Field K] [ch : CharP K 2] [fPos : Fintype Pos] [fStmt : Fintype Stmt] [fStr : Fintype Str]
  [fDg : Fintype Dg] [iPos : Inhabited Pos] [iStmt : Inhabited Stmt] [iStr : Inhabited Str] [iDg : Inhabited Dg]
attribute [instance] Shape.fK Shape.fld Shape.ch Shape.fPos Shape.fStmt Shape.fStr Shape.fDg Shape.iPos Shape.iStmt
  Shape.iStr Shape.iDg
variable (s : Shape)
instance : Inhabited s.K := ⟨0⟩
abbrev Shape.Word := Fin s.k → s.K
/-- What the leaf's Check depends on: statement, first digest, positions. -/
abbrev Shape.Leaf := s.Stmt × s.Dg × (Fin s.t → s.Pos)
/-- What a node tests on its word Ω: the leaf's Check, the digest of a child that is a node, and ⟨A, Ω⟩ = Y. -/
abbrev Shape.Claim := s.Leaf × Option s.Dg × s.Word × s.K
abbrev Shape.Nv := (s.Word × (Fin s.t → s.Pos)) × Option s.Claim
/-- Types: the leaf (none), its parent (some false), a parent of a node (some true).  A clear part is a symbol and a
nonce.  A challenge is (a, c, positions).  Nm holds names and A is the attacker's register. -/
abbrev Shape.sig (Nm A : Type) [Fintype Nm] [Fintype A] : Sig :=
  { Ty := Option Bool, Slot := Unit, Dig := s.Dg ⊕ Nm, Cl := s.K × Fin (s.d + 1), Str := s.Str, Nv := s.Nv, Pos := s.Pos,
    Stmt := s.Stmt, Port := Unit, Wit := s.Pos → s.Str, A := A, K := s.K, Rs := s.K × (Fin s.t → s.Pos),
    k := s.k, r := 2, d := s.d, L := 1, lb := s.h, bm := 0, iDig := ⟨.inl default⟩ }
variable (Nm : Type) [Fintype Nm]
/-- The test of a column, the shape of the tree, the three hashes and the encodings are arbitrary.
With chk false, nodes skip the leaf's Check. -/
structure Rules where
  ok : s.Stmt → s.Pos → s.Str → Prop
  root : s.Str → s.Dg
  child : s.Pos → ℕ → s.Str → s.Dg
  (hdg htr : s.Str → s.Dg)
  hnm : (s.sig Nm Unit).Cont → Nm
  put : s.Word → s.Str
  word : s.Str → s.Word
  word_put : ∀ Ω, word (put Ω) = Ω
  dec : s.Word → (s.sig Nm Unit).Body
  chk : Prop
/-- A path: depth, records, contents and the top's body. -/
structure Path where
  dep : Fin (s.d + 1)
  rc : ℕ → (s.sig Nm Unit).Rec
  ct : ℕ → (s.sig Nm Unit).Cont
  bd : (s.sig Nm Unit).Body
variable {s Nm} (F : Rules s Nm)
abbrev Rec (s : Shape) (Nm : Type) [Fintype Nm] := (s.sig Nm Unit).Rec
instance : Inhabited (Rec s Nm) := ⟨(((none, fun _ => .inl default), 0, fun _ => none), (default, none), fun _ => (default, none))⟩
def rounds (τ : Option Bool) : ℕ := if τ = none then 1 else 2
/-- First digest, symbol and claim of a record. -/
def dg0 (ρ : Rec s Nm) : s.Dg := (last (trunc ρ.1 0)).1.elim id fun _ => default
def sym (ρ : Rec s Nm) : s.K := (last (trunc ρ.1 1)).2.1
def claim (ρ : Rec s Nm) : s.Claim := (ρ.2.2 ()).2.getD default
namespace Rules
/-- The witness is a string with at least half of its columns right. -/
def Rel (x : s.Stmt) (w : s.Pos → s.Str) : Prop := Fintype.card s.Pos ≤ 2 * (univ.filter fun p => F.ok x p (w p)).card
/-- The leaf's Check on the body β. -/
def opens (ℓ : s.Leaf) (β : (s.sig Nm Unit).Body) : Prop := F.hdg (msg β 0) = ℓ.2.1 ∧ β.2.1 = s.h ∧
  ∀ j, (∀ l < s.h, F.htr (link β (ℓ.2.2 j) (l + 1))
    = (if l + 1 = 1 then F.root else F.child (ℓ.2.2 j) (l + 1)) (link β (ℓ.2.2 j) l)) ∧ F.ok ℓ.1 (ℓ.2.2 j) (link β (ℓ.2.2 j) s.h)
def holds (T : s.Claim) (Ω : s.Word) : Prop :=
  (F.chk → F.opens T.1 (F.dec Ω)) ∧ (∀ g ∈ T.2.1, F.hdg (F.put Ω) = g) ∧ T.2.2.1 ⬝ᵥ Ω = T.2.2.2
/-- The record is well formed and carries a claim; a node's second message is empty. -/
def form (ρ : Rec s Nm) : Prop :=
  (ρ.1 = trunc ρ.1 (rounds ρ.1.1.1 - 1) ∧ ∀ i < rounds ρ.1.1.1, ρ.1.2.2 (cl 2 i) ≠ none) ∧
  (last (trunc ρ.1 0)).1 = .inl (dg0 ρ) ∧ (ρ.2.2 ()).2 = some (claim ρ) ∧
  (ρ.1.1.1 ≠ none → (last (trunc ρ.1 1)).1 = .inl (F.hdg default))
/-- The claim of a node of type τ over the child ρ, for the challenge c. -/
def next (τ : Option Bool) (ρ : Rec s Nm) (c : s.K) : Option s.Claim :=
  if τ = some true then
    if F.form ρ ∧ ρ.1.1.1 ≠ none ∧ ∀ g ∈ (claim ρ).2.1, g = dg0 ρ then
      some ((claim ρ).1, some (dg0 ρ), ρ.2.1.1.1 + c • (claim ρ).2.2.1, sym ρ + c * (claim ρ).2.2.2) else none
  else if F.form ρ ∧ ρ.1.1.1 = none then some (((claim ρ).1.1, dg0 ρ, ρ.2.1.1.2), none, 0, 0) else none
/-- The body of the child in the word of a node of type τ. -/
def slice (τ : Option Bool) (Ω : s.Word) : (s.sig Nm Unit).Body :=
  if τ = some true then (fun i => if i = 0 then F.put Ω else default, 0, default) else F.dec Ω
/-- Bad challenges.  Leaf: fewer than half of the columns are right, yet all opened ones are.
Node: the combination vanishes though the older claim is false. -/
def bad (τ : Option Bool) (R : (s.sig Nm Unit).Cont) (f : s.Pos → s.Str) (m : s.Str) : Finset (s.sig Nm Unit).Val :=
  let x := R.elim id default; let ρ : Rec s Nm := (R.elim (fun _ => none) fun R => R 0).getD default; let Ω := F.word m
  if τ = none then univ.filter fun v => ¬ F.Rel x f ∧ ∀ j, F.ok x (v.2.2.2 j) (f (v.2.2.2 j))
  else univ.filter fun v => (claim ρ).2.2.1 ⬝ᵥ Ω ≠ (claim ρ).2.2.2 ∧
    (ρ.2.1.1.1 + v.2.2.1 • (claim ρ).2.2.1) ⬝ᵥ Ω = sym ρ + v.2.2.1 * (claim ρ).2.2.2
variable {A : Type} [Fintype A] (out : A → Path s Nm)
/-- The system without validity and acceptance, which are defined from its Check. -/
abbrev core : RoundNodeSpec (s.sig Nm A) where
  rounds := rounds
  node τ := τ ≠ none
  io _ := 0
  b _ _ := 0
  eps τ _ := if τ = none then (1 / 2) ^ s.t else 1 / Fintype.card s.K
  slots _ := univ
  depth τ := if τ = none then s.h else 0
  hdg m := .inl (F.hdg m)
  htr m := .inl (F.htr m)
  hnm R := .inr (F.hnm R)
  root _ m := .inl (F.root m)
  child _ p l m := .inl (F.child p l m)
  ports _ := ()
  y _ c _ := c.1
  pos nv := univ.image nv.1.2
  Nat0 _ ch := (((ch.headD default).1, (ch.headD default).2.2.2), none)
  Natc _ z R ch := (default, R.elim (fun x => some ((x, default), none, 0, 0))
    fun R => (R 0).bind fun ρ => F.next z.1.1 ρ (ch.headD default).2.2.1)
  Dn ρ m f := (ρ.2.2 ()).2 = some (claim ρ) ∧
    if ρ.1.1.1 = none then ∀ j, ∃ c, f (ρ.2.1.1.2 j) = some c ∧ F.ok (claim ρ).1.1 (ρ.2.1.1.2 j) c
    else F.holds (claim ρ) (F.word (m.headD default)) ∧ sym ρ = ρ.2.1.1.1 ⬝ᵥ F.word (m.headD default)
  B p := if p.2.2.2.1.2.1 = 0 then F.bad p.2.2.2.1.1.1 p.2.1 p.2.2.1 (p.2.2.2.2.1.headD default) else ∅
  Rel x _ w := F.Rel x w
  Ext p := p.2.2.1
  valid _ _ _ := ∅
  slice τ _ := F.slice τ
  Om p := F.word (p.2.2.2.2.1.headD default)
  dep a := (out a).dep
  rc a := (out a).rc
  sl _ _ := ()
  ct a := (out a).ct
  ix _ _ := some 0
  bd a := (out a).bd
  acc _ := False
/-- The system.  A word is valid if the child's body in it passes Check; Acc is (A1) to (A5) and the event ev. -/
abbrev spec (ev : A → Prop) : RoundNodeSpec (s.sig Nm A) := { F.core out with
  valid := fun z _ R => univ.filter fun Ω => ∀ R' ρ, R = .inr R' → R' 0 = some ρ → (F.core out).Check ρ (F.slice z.1.1 Ω)
  acc := fun b => (F.core out).verify b ∧ ev b.1 }
/-- The system as a proof format, with its Merkle openings. -/
def model (ev : A → Prop) : Data := (F.spec out ev).data
def tree (ev : A → Prop) : Tree (F.model out ev) := (F.spec out ev).tree
instance (ev : A → Prop) : Fintype (F.model out ev).Msg := s.fStr
instance (ev : A → Prop) : Nonempty (F.model out ev).Slot := ⟨()⟩
instance (ev : A → Prop) : Nonempty (F.model out ev).Idx := ⟨none⟩
instance (ev : A → Prop) : Nonempty (F.model out ev).Val := ⟨(default : (s.sig Nm Unit).Val)⟩

theorem bad_card (τ : Option Bool) (R : (s.sig Nm Unit).Cont) (f : s.Pos → s.Str) (m : s.Str) :
    ((F.bad τ R f m).card : ℝ) ≤ (if τ = none then (1 / 2) ^ s.t else 1 / Fintype.card s.K : ℝ)
      * Fintype.card (s.sig Nm Unit).Val := by
  unfold bad
  generalize R.elim id default = x
  generalize ((R.elim (fun _ => none) fun R => R 0).getD default : Rec s Nm) = ρ
  dsimp only
  split_ifs
  · by_cases r : F.Rel x f
    · simp only [r, not_true, false_and, filter_false, card_empty, Nat.cast_zero]; positivity
    have c : (univ.filter fun v : (s.sig Nm Unit).Val => ¬ F.Rel x f ∧ ∀ j, F.ok x (v.2.2.2 j) (f (v.2.2.2 j)))
        = univ ×ˢ univ ×ˢ univ ×ˢ Fintype.piFinset fun _ => univ.filter fun p => F.ok x p (f p) := by
      ext v; simp only [mem_filter, mem_product, mem_univ, Fintype.mem_piFinset, r, true_and, not_false_iff]
    have g : ((univ.filter fun p => F.ok x p (f p)).card : ℝ) ≤ 1 / 2 * Fintype.card s.Pos := by
      have : (2 * (univ.filter fun p => F.ok x p (f p)).card : ℝ) ≤ Fintype.card s.Pos := by exact_mod_cast (not_le.1 r).le
      linarith
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) g s.t
    rw [c]
    simp only [card_product, card_univ, Fintype.card_piFinset, prod_const, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun (β := s.Pos)]
    push_cast
    rw [mul_pow] at this
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)
  · set e := (claim ρ).2.2.1 ⬝ᵥ F.word m - (claim ρ).2.2.2
    have c : (univ.filter fun v : (s.sig Nm Unit).Val => (claim ρ).2.2.1 ⬝ᵥ F.word m ≠ (claim ρ).2.2.2 ∧
        (ρ.2.1.1.1 + v.2.2.1 • (claim ρ).2.2.1) ⬝ᵥ F.word m = sym ρ + v.2.2.1 * (claim ρ).2.2.2)
        ⊆ univ ×ˢ univ ×ˢ {(sym ρ - ρ.2.1.1.1 ⬝ᵥ F.word m) / e} ×ˢ univ := fun v hv => by
      obtain ⟨a, b⟩ := (mem_filter.1 hv).2
      simp only [mem_product, mem_univ, mem_singleton, true_and, and_true]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at b
      rw [eq_div_iff (sub_ne_zero.2 a)]; linear_combination b
    refine (Nat.cast_le.2 (card_le_card c)).trans_eq ?_
    have : (Fintype.card s.K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [card_product, card_univ, card_singleton, Fintype.card_prod]
    push_cast; field_simp
variable {F out}
theorem next_low {ρ : Rec s Nm} (f : F.form ρ) (τ : ρ.1.1.1 = none) (c : s.K) :
    F.next (some false) ρ c = some (((claim ρ).1.1, dg0 ρ, ρ.2.1.1.2), none, 0, 0) := by
  rw [next, if_neg (by simp), if_pos ⟨f, τ⟩]
theorem next_high {ρ : Rec s Nm} (f : F.form ρ) (τ : ρ.1.1.1 ≠ none) (g : ∀ g ∈ (claim ρ).2.1, g = dg0 ρ) (c : s.K) :
    F.next (some true) ρ c
      = some ((claim ρ).1, some (dg0 ρ), ρ.2.1.1.1 + c • (claim ρ).2.2.1, sym ρ + c * (claim ρ).2.2.2) := by
  rw [next, if_pos rfl, if_pos ⟨f, τ, g⟩]
theorem check_leaf {ρ : Rec s Nm} (f : F.form ρ) (τ : ρ.1.1.1 = none) {β : (s.sig Nm Unit).Body}
    (o : F.opens ((claim ρ).1.1, dg0 ρ, ρ.2.1.1.2) β) : (F.core out).Check ρ β := by
  refine ⟨fun i hi => ?_, by simp [τ, o.2.1], fun p hp l hl => ?_, f.1, f.2.2.1, ?_⟩
  · obtain rfl : i = 0 := by simpa [RoundNodeSpec.rd, rounds, τ] using hi
    exact (congrArg Sum.inl o.1).trans f.2.1.symm
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
    have := (o.2.2 j).1 l (by simpa [τ] using hl)
    simp only [RoundNodeSpec.sel]; split_ifs at this ⊢ <;> exact congrArg Sum.inl this
  · rw [if_pos τ]; exact fun j => ⟨_, if_pos (mem_image_of_mem _ (mem_univ j)), (o.2.2 j).2⟩
theorem check_node {ρ : Rec s Nm} (f : F.form ρ) (τ : ρ.1.1.1 ≠ none) {Ω : s.Word} (g : F.hdg (F.put Ω) = dg0 ρ)
    (o : F.holds (claim ρ) Ω) (y : sym ρ = ρ.2.1.1.1 ⬝ᵥ Ω) : (F.core out).Check ρ (F.slice (some true) Ω) := by
  have r : (F.core out).rd ρ.1 = 2 := if_neg τ
  refine ⟨fun i hi => ?_, by simp [τ, slice], fun p hp l hl => by simp [τ] at hl, f.1, f.2.2.1, ?_⟩
  · rw [r] at hi
    interval_cases i
    · exact (congrArg Sum.inl g).trans f.2.1.symm
    · exact (f.2.2.2 τ).symm
  · rw [if_neg τ, r]
    show F.holds (claim ρ) (F.word (F.put Ω)) ∧ sym ρ = ρ.2.1.1.1 ⬝ᵥ F.word (F.put Ω)
    rw [F.word_put]; exact ⟨o, y⟩
theorem hyp (hK : 4 ≤ Fintype.card s.K) (ck : F.chk) (ev : A → Prop) : (F.spec out ev).Hyp where
  card := hK
  rounds τ := by simp only [rounds]; split_ifs <;> simp
  depth τ := by dsimp only; split_ifs <;> simp
  io τ n := by simp [rounds, show τ ≠ none from n]
  dens p := by
    have e : (F.spec out ev).ok p.2.2.2.1 = univ := by ext; simp [RoundNodeSpec.ok]
    rw [e, card_univ]
    refine (Nat.cast_le.2 (card_le_card fun v hv => (@mem_inter _ (_) _ _ _).1 hv |>.2)).trans ?_
    by_cases a : p.2.2.2.1.2.1 = 0
    · simp only [if_pos a]; exact F.bad_card _ _ _ _
    · simp only [if_neg a, card_empty, Nat.cast_zero]; split_ifs <;> positivity
  L c x f z m ch n g := by
    obtain ⟨nb, nv, dn, fit⟩ := g
    have τ : z.1.1 = none := not_not.1 n
    have r : (F.spec out ev).rd z = 1 := if_pos τ
    have b := nb 0 (by omega)
    have d := dn.2.2
    have e0 : nv.1 = (((ch 0).1, (ch 0).2.2.2), none) := by have := fit.2.2.2.1; rwa [r] at this
    have e1 : nv.2 () = (default, some ((x, default), none, 0, 0)) := fit.2.2.2.2
    by_contra no
    refine b ?_
    simp only [pre, trunc, τ, bad, cl, if_true, claim, e0, e1] at d ⊢
    exact mem_filter.2 ⟨mem_univ _, no, by simpa using d⟩
  valid z c R Ω n ρ v e := (mem_filter.1 v).2 R ρ rfl (Subsingleton.elim n 0 ▸ e)
  N c R f z m ch n g := by
    obtain ⟨nb, nv, dn, fit⟩ := g
    have τ : z.1.1 ≠ none := n
    have r : (F.spec out ev).rd z = 2 := if_neg τ
    have b := nb 0 (by omega)
    obtain ⟨d0, d⟩ := dn.2
    have e0 : nv.1 = (((ch 0).1, (ch 0).2.2.2), none) := by have := fit.2.2.2.1; rwa [r] at this
    have e1 := fit.2.2.2.2
    rw [r] at e1
    rw [if_neg τ, r] at d
    replace d : F.holds (claim (z, nv)) (F.word (m 0)) ∧ sym (z, nv) = nv.1.1.1 ⬝ᵥ F.word (m 0) := d
    refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, by rw [e0] at d; exact d.2⟩
    rintro R' ρ rfl e
    have k : F.next z.1.1 ρ (ch 0).2.2.1 = some (claim (z, nv)) := by
      rw [← d0]; show _ = (nv.2 c).2; rw [e1]; show _ = (R' 0).bind _; rw [e]; rfl
    show (F.core out).Check ρ (F.slice z.1.1 (F.word (m 0)))
    unfold next at k
    split_ifs at k with t1 t2 t3
    · have h := d.1
      rw [← Option.some.inj k] at h
      have nb : ¬ ((claim ρ).2.2.1 ⬝ᵥ F.word (m 0) ≠ (claim ρ).2.2.2 ∧ (ρ.2.1.1.1 + (ch 0).2.2.1 • (claim ρ).2.2.1) ⬝ᵥ F.word (m 0)
          = sym ρ + (ch 0).2.2.1 * (claim ρ).2.2.2) := fun u => b (by
        simp only [pre, trunc, bad, cl, if_neg τ]
        simpa [e] using u)
      have a : (claim ρ).2.2.1 ⬝ᵥ F.word (m 0) = (claim ρ).2.2.2 := by_contra fun u => nb ⟨u, h.2.2⟩
      have g := h.2.1 _ rfl
      rw [t1]
      refine check_node t2.1 t2.2.1 g ⟨h.1, fun g' u => g.trans (t2.2.2 g' u).symm, a⟩ ?_
      have := h.2.2
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, a] at this
      exact (add_right_cancel this).symm
    · have h := d.1.1 ck
      rw [← Option.some.inj k] at h
      rw [slice, if_neg t1]
      exact check_leaf t3.1 t3.2 h
  dep a := Nat.le_of_lt_succ (out a).dep.2
  APath _ a := a.1.1
  AName _ a := a.1.2.1
  AFit _ a := a.1.2.2.1
  ACheck _ a := a.1.2.2.2.1
  ADistinct _ a := a.1.2.2.2.2
end Rules
end Fwd

end QuantumRewinding
