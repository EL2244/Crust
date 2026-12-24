import Gyre.Keyed.Quantum.Proof.Walk
/-! # The values of the parts of honest code on fixed tables -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (enc : Use × Digest → Bytes) (m : Mem p π) (b : Book p.N π)

def checkedV (i : Party p) (u : Use) (d : Digest) (s : Option π.sig.Sig) : Prop := s.elim False (verdict z b i (enc (u, d)))
def vettedV (c : Record p π) (task : Digest) (M : Hellos p π) (hellos : Sigs p π) (o : Party p → Sigs p π) : Prop :=
  (∀ i, (M i).elim True fun a => checkedV z enc b i .hello (T.hash (.hello task i a.1 a.2)) (hellos i)) ∧ ∀ l i, (o l i).elim True fun s =>
    checkedV z enc b l .objection (T.hash (.objection (c.keys l).2 (c.keys i).1)) (some s) ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome
def vettedA (c : Record p π) (task : Digest) (M : Hellos p π) (o : Party p → Sigs p π) : Set (Node p π) :=
  {x | (∃ i, ∃ a ∈ M i, x = .hello task i a.1 a.2) ∨ ∃ l i, (o l i).isSome ∧ x = .objection (c.keys l).2 (c.keys i).1}
def tagV (k : Key) (sid : Digest) (i l : Party p) (y : Digest) : Key :=
  rd T z ν inlaid m (.tag (rd T z ν inlaid m (.tagKey k sid i l)) sid i l y)
def tagsV (x : Proc p π) (sid y : Digest) : Tags p := fun l => (x.keys l).map fun k => tagV T z ν inlaid m k sid l x.party y
def validV (x : Proc p π) (a : Batch p π) (y : Party p → Digest) (τ : Proofs p π) : Finset (Party p) :=
  univ.filter fun i => (a.M i).isSome ∧ match τ i with
    | some (.inl t) => t = tagV T z ν inlaid m (x.out i) a.sid x.party i (y i)
    | some (.inr s) => checkedV z enc b i .statement (y i) (some s)
    | none => False
def padKey (x : Proc p π) (sid : Digest) (i : Party p) : Key :=
  (show Key from rd T z ν inlaid m (.half (x.out i) sid x.party i)) + (show Key from rd T z ν inlaid m (.half ((x.keys i).getD 0) sid i x.party))
def partV (x : Proc p π) (sid d : Digest) (G : Finset (Party p)) (k : ℕ) (a : List Fq) : List Fq :=
  (G.erase x.party).toList.foldl (fun a i =>
    let y : Long := rd T z ν inlaid m (.pad (padKey T z ν inlaid m x sid i) sid (min i x.party) (max i x.party) d k)
    a.mapIdx fun c v => if x.party < i then v + nth y c else v - nth y c) (a.map (weight G x.party * ·))
def gammaV (sid : Digest) (i : Party p) (d : List Digest) : Ext Fq := T (.inl (.challenge (T.hash (.gamma sid i d))))
def unmaskV (x : Proc p π) (a : Batch p π) (i : Party p) (w : Parcel π) (s : Option (π.kem.CT × Key)) : Option Key :=
  let e : π.kem.CT × Key := if i ∈ x.objected then s.getD (w.ct, w.c) else (w.ct, w.c)
  let spare : Bool := (x.party, i) ∈ a.objections ∨ (i ∈ x.objected ∧ s.isSome)
  let K := if spare then π.opens x.spare.2 e.1 else opensAt z x.party e.1
  let k : Key := e.2 - (show Key from rd T z ν inlaid m (.mask spare K e.1 a.sid i x.party w.kappa))
  if rd T z ν inlaid m (.kappa k a.sid i x.party) = w.kappa then some k else none
def signedV (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) : Prop :=
  ∀ i, (h i).elim True fun k => checkedV z enc b i .header (T.hash (.head sid i k)) (s i)
def openedV (j : Party p) (r : ℕ) (a : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) : Prop :=
  j ∈ D ∧ p.T ≤ #D ∧ w j = none ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun k => i ∈ D ∧ (listed a.M i).isSome ∧
    (i = j ∨ ∃ e ∈ w i, e.item.length = (if j ∈ seeded (listed a.M) i then 0 else r + 16) ∧
      k.digests[(roll (listed a.M)).idxOf j]? = some (T.hash (.parcel (w i))))
def allowedV (approved : Option Digest) (key : Digest × Digest) (t : Bytes) : Option (Sigs p π) → Prop
  | none => approved = some (T.hash (.message t))
  | some σ => p.T ≤ #{i | checkedV z enc b i .approval (T.hash (.approval key t)) (σ i)}
def listV (c : Record p π) (x : Proc p π) (M : Hellos p π) (hellos : Sigs p π) (o : Party p → Sigs p π) : Prop :=
  (x.batch = none ∧ M x.party = some (x.nonce, x.spare.1) ∧ vettedV T z enc b c x.task M hellos o) ∧
    p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧ ∀ l, (M l).isSome → (o l x.party).isSome ∨ (linkOf z b x.party l).isSome
variable {T z ν inlaid m b}
theorem Gives.next {c : Code p π α} {f : α → Code p π β} {a a' A C} (h : Gives T z ν inlaid m b c a A)
    (h' : Gives T z ν inlaid m b (f a) a' (C \ A)) : Gives T z ν inlaid m b (c >>= f) a' C :=
  (h.bind h').mono rfl fun x hx => (Classical.em (x ∈ A)).imp id fun n => ⟨hx, n⟩
theorem Gives.done {a a' : α} {C} (e : a = a') (s : ∀ x ∈ C, False) : Gives T z ν inlaid m b (Pure.pure a) a' C := (Gives.pure a).mono e s
theorem Gives.elim {γ : Type} (o : Option γ) {x : Code p π α} {f : γ → Code p π α} {a : α} {v : γ → α} {A : γ → Set (Node p π)}
    (h : Gives T z ν inlaid m b x a ∅) (h' : ∀ e, o = some e → Gives T z ν inlaid m b (f e) (v e) (A e)) :
    Gives T z ν inlaid m b (o.elim x f) (o.elim a v) {y | ∃ e ∈ o, y ∈ A e} := by
  cases o with
  | none => exact h.mono rfl (by simp)
  | some e => exact (h' e rfl).mono rfl (by simp)
theorem gives_checked (i u d s) : Gives T z ν inlaid m b (checked enc i u d s) (checkedV z enc b i u d s) ∅ := by
  cases s with
  | none => exact .pure _
  | some s => exact .verify _ _ _
theorem gives_signedBy (i u x s) : Gives T z ν inlaid m b (signedBy enc i u x s) (checkedV z enc b i u (T.hash x) s) {x} :=
  ((Gives.hash x).bind (gives_checked enc _ _ _ _)).mono rfl (by simp)
theorem gives_vetted (c task M hellos o) : Gives T z ν inlaid m b (vetted enc c task M hellos o) (vettedV T z enc b c task M hellos o)
    (vettedA c task M o) := by
  refine .next (Gives.each fun i => .elim (M i) (.pure True) fun a _ => gives_signedBy enc i .hello (.hello task i a.1 a.2) (hellos i)) ?_
  refine .next (Gives.each fun l => Gives.each fun i => .elim (o l i) (.pure True) fun s _ =>
      (gives_signedBy enc l .objection (.objection (c.keys l).2 (c.keys i).1) (some s)).map (· ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome)) (.done rfl ?_)
  rintro x ⟨⟨⟨i, a, ha, rfl⟩ | ⟨l, i, h, rfl⟩, h₁⟩, h₂⟩
  · exact h₁ (Set.mem_iUnion.2 ⟨i, a, ha, rfl⟩)
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
    exact h₂ (Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨i, s, hs, rfl⟩⟩)
theorem gives_tag (k sid i l y) : Gives T z ν inlaid m b (do ask (.tag (← ask (.tagKey k sid i l)) sid i l y)) (tagV T z ν inlaid m k sid i l y) ∅ :=
  ((Gives.ask _).bind (.ask _)).mono rfl (by simp)
theorem gives_tagsOn (x sid y) : Gives T z ν inlaid m b (tagsOn x sid y) (tagsV T z ν inlaid m x sid y) ∅ := by
  refine (Gives.each (a := tagsV T z ν inlaid m x sid y) (A := fun _ => ∅) fun l => ?_).mono rfl (by simp)
  unfold tagsV
  cases x.keys l with
  | none => exact .pure _
  | some k => exact ((Gives.ask _).bind ((Gives.ask _).map some)).mono rfl (by simp)
theorem gives_valid (x a y τ) : Gives T z ν inlaid m b (valid enc x a y τ) (validV T z ν inlaid enc m b x a y τ) ∅ := by
  refine ((Gives.each (a := fun i => match τ i with
    | some (.inl t) => t = tagV T z ν inlaid m (x.out i) a.sid x.party i (y i)
    | some (.inr s) => checkedV z enc b i .statement (y i) (some s)
    | none => False) (A := fun _ => ∅) fun i => ?_).map _).mono rfl (by simp)
  rcases τ i with _ | t | s
  · exact .pure _
  · exact ((Gives.ask _).bind ((Gives.ask _).map _)).mono rfl (by simp)
  · exact gives_checked enc _ _ _ _
theorem gives_part (x sid d G k a) : Gives T z ν inlaid m b (part x sid d G k a) (partV T z ν inlaid m x sid d G k a) ∅ := by
  refine Gives.foldlM _ (fun _ _ => ?_) _
  exact .next (.ask _) (.next (.ask _) (.next (.ask _) (.done rfl (by simp))))
theorem gives_masked (s e sid i l κ k) : Gives T z ν inlaid m b (masked s e sid i l κ k)
    (k + (show Key from rd T z ν inlaid m (.mask s e.2 e.1 sid i l κ))) ∅ := (Gives.ask _).map _
theorem gives_gamma (sid i d) : Gives T z ν inlaid m b (gamma sid i d) (gammaV T sid i d) {.gamma sid i d} :=
  ((Gives.hash _).bind (.ask _)).mono rfl (by simp)
theorem gives_unmask {x : Proc p π} (hx : x.party ∉ p.C) (a i w s) :
    Gives T z ν inlaid m b (unmask x a i w s) (unmaskV T z ν inlaid m x a i w s) ∅ := by
  unfold unmask unmaskV
  generalize (if i ∈ x.objected then s.getD (w.ct, w.c) else (w.ct, w.c)) = e
  obtain ⟨ct, c⟩ := e
  dsimp only
  generalize decide ((x.party, i) ∈ a.objections ∨ i ∈ x.objected ∧ s.isSome = true) = v
  cases v
  · simp only [Bool.false_eq_true, if_false]
    exact .next (.decaps hx _) (.next (.ask _) (.next (.ask _) (.done rfl (by simp))))
  · simp only [if_true]
    exact .next (.pure _) (.next (.ask _) (.next (.ask _) (.done rfl (by simp))))
theorem gives_signed (sid h s) : Gives T z ν inlaid m b (signed enc sid h s) (signedV T z enc b sid h s) {x | ∃ i, ∃ k ∈ h i, x = .head sid i k} :=
  ((Gives.each fun i => .elim (h i) (.pure True) fun k _ => gives_signedBy enc i .header (.head sid i k) (s i)).map _).mono rfl
    fun _ ⟨i, k, hk, e⟩ => Set.mem_iUnion.2 ⟨i, k, hk, e⟩
theorem gives_opened (j r a D h w) : Gives T z ν inlaid m b (opened j r a D h w)
    (openedV T j r a D h w, fun i => (h i).elim 0 fun k => gammaV T a.sid i k.digests)
    {x | (∃ i, x = .parcel (w i)) ∨ ∃ i, ∃ k ∈ h i, x = .gamma a.sid i k.digests} := by
  refine .next (Gives.each fun i => .hash (.parcel (w i))) (.next (Gives.each fun i => .elim (h i) (.pure 0) fun k _ =>
    gives_gamma a.sid i k.digests) (.done rfl ?_))
  rintro x ⟨⟨⟨i, rfl⟩ | ⟨i, k, hk, rfl⟩, h₁⟩, h₂⟩
  · exact h₁ (Set.mem_iUnion.2 ⟨i, rfl⟩)
  · exact h₂ (Set.mem_iUnion.2 ⟨i, k, hk, rfl⟩)
theorem gives_vouching (locked sid V) : Gives T z ν inlaid m b (vouching locked sid V)
    (T.hash (.statement (if locked then 3 else 1) sid V 0)) {.statement (if locked then 3 else 1) sid V 0} := .hash _
theorem gives_sharing (locked shown sid V v) : Gives T z ν inlaid m b (sharing locked shown sid V v)
    (T.hash (.statement (if locked then 3 + shown else 2) sid V (T.hash (.body v))))
    {.body v, .statement (if locked then 3 + shown else 2) sid V (T.hash (.body v))} := ((Gives.hash _).bind (.hash _)).mono rfl fun _ h => h
theorem gives_allowed (approved key t σ) : Gives T z ν inlaid m b (allowed enc approved key t σ) (allowedV T z enc b approved key t σ)
    {σ.elim (.message t) fun _ => .approval key t} := by
  cases σ with
  | none => exact (Gives.hash _).map _
  | some σ => exact ((Gives.hash _).bind ((Gives.each fun i => gives_checked enc i .approval _ (σ i)).map _)).mono rfl (by simp)
theorem gives_linksSigned (c : Record p π) : Gives T z ν inlaid m b (linksSigned enc c)
    (fun l => checkedV z enc b l .link (T.hash (.link c.purpose (c.keys l).2)) (c.sigs l)) {x | ∃ l, x = .link c.purpose (c.keys l).2} :=
  (Gives.each fun l => gives_signedBy enc l .link _ _).mono rfl fun _ ⟨l, e⟩ => Set.mem_iUnion.2 ⟨l, e⟩
theorem gives_checkList (c : Record p π) {x : Proc p π} (hx : x.party ∉ p.C) (M hellos o) :
    Gives T z ν inlaid m b (checkList enc c x M hellos o)
      (if listV T z enc b c x M hellos o then some (T.hash (.list x.task M {y | (o y.1 y.2).isSome})) else none)
      (if listV T z enc b c x M hellos o then insert (.list x.task M {y | (o y.1 y.2).isSome}) (vettedA c x.task M o) else ∅) := by
  unfold checkList
  refine .next (gives_vetted enc c x.task M hellos o) ?_
  by_cases h : x.batch = none ∧ M x.party = some (x.nonce, x.spare.1) ∧ vettedV T z enc b c x.task M hellos o
  · simp only [if_neg (not_not.2 h)]
    refine .next (.hash _) (.next (.each fun l => .link hx l) (.done (by simp only [listV, h, true_and, and_self]) ?_))
    split
    · rintro y ⟨⟨⟨rfl | hy, h₁⟩, h₂⟩, -⟩
      exacts [h₂ rfl, h₁ hy]
    · simp
  · have : ¬ listV T z enc b c x M hellos o := fun a => h a.1
    simp only [if_pos h, if_neg this]
    exact .done rfl (by simp)
/-- The parcel for `l` with the keys `k` and the items `u`. -/
def parcelV (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (b : Book p.N π) (x : Proc p π) (sid : Digest)
    (M : Hellos p π) (o : Party p → Sigs p π) (k : (Party p → Key) × (Party p → Key)) (u : Party p → Rows p Fq) (l : Party p) : Option (Parcel π) :=
  ((M l).filter fun _ => l ≠ x.party).bind fun a =>
    (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else linkOf z b x.party l).map fun e =>
      let κ : Digest := rd T z ν inlaid m (.kappa (k.1 l) sid x.party l)
      ⟨e.1, k.1 l + (show Key from rd T z ν inlaid m (.mask (o l x.party).isSome e.2 e.1 sid x.party l κ)), κ,
        if l ∈ seeded (listed M) x.party then [] else flat (rows x.job M) (u l)⟩
theorem gives_parcels {x : Proc p π} (hx : x.party ∉ p.C) (sid M o k u) : Gives T z ν inlaid m b (parcels x sid M o k u)
    (parcelV T z ν inlaid m b x sid M o k u, (roll (listed M)).map fun l => T.hash (.parcel (parcelV T z ν inlaid m b x sid M o k u l)))
    {y | ∃ l, (M l).isSome ∧ y = .parcel (parcelV T z ν inlaid m b x sid M o k u l)} := by
  refine ((Gives.each (a := parcelV T z ν inlaid m b x sid M o k u) (A := fun _ => ∅) fun l => ?_).bind
    ((Gives.mapM _ fun l => .hash (.parcel _)).map _)).mono rfl ?_
  · unfold parcelV
    cases (M l).filter fun _ => l ≠ x.party with
    | none => exact .pure _
    | some a =>
      have e : Gives T z ν inlaid m b (if (o l x.party).isSome then pure (some (π.wrap a.2 (k.2 l))) else use (.link x.party l))
          (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else linkOf z b x.party l) ∅ := by
        split
        exacts [.pure _, .link hx l]
      simp only [Option.elim_some, Option.bind_some]
      refine (e.bind (B := ∅) ?_).mono rfl (by simp)
      cases (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else linkOf z b x.party l) with
      | none => exact .pure _
      | some e => exact .next (.ask _) (.next (gives_masked _ _ _ _ _ _ _) (.done rfl (by simp)))
  · rintro y ⟨l, hl, rfl⟩
    exact .inr (Set.mem_iUnion₂.2 ⟨l, by simp [roll, listed, hl], rfl⟩)
end Gyre.Keyed.Typed.Lifted
