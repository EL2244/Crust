import Aggregate.Statement
/-! # The rules for callers: an aggregate as a threshold signature, with weights, many lists and many applications

A key may stand on many lists, serve many applications and sign other work. A signer approves a message for a committee by
signing a text that names its application and holds a hash of the committee. A verifier forms the same text from the committee
that it trusts, and adds the weights of the indices that the check returns. Under these rules an accepted aggregate that names
an honest index with no approval is a forgery of the aggregate, or shows a clash of one of three fixed hash functions.

The adversary is classical, and one form of aggregate is in use. It names committees at any time, also at the end. `Unforgeable` is
for a verifier that holds the committee. `Recorded` is for one that holds a record alone, and reads size and weights from what it is
shown. The record is trusted: its hash and threshold are those of a committee under this application's code, and its identifier
names that committee's list. Hashes of texts are fixed functions, independent of the proof's hash. -/
noncomputable section
namespace Aggregate.Callers
open Classical Common Finset Form
variable {K : Type}

/-- The level (4 if `whole` holds, else 1), the code of sets (the bitmap, or its hash if `short` holds), the threshold and the
keys with their weights, in order. -/
structure Committee (K : Type) where (whole short : Bool) (threshold : ℕ) (list : List (K × ℕ))
/-- The application's constant, the committee, a set of indices, the message, and the name of the pre-hash if there is one. -/
structure Request (K : Type) where (ctx : Bytes) (com : Committee K) (set : Finset ℕ) (msg : Bytes) (pre : Option Bytes)
/-- The committees that have a code, the names of pre-hashes in use, one code for each constant, and the hashes of codes, of
bitmaps and of bodies. -/
structure Texts (K : Type) where
  coded : Committee K → Prop
  named : Bytes → Prop
  code : Bytes → Committee K → Bytes
  (hash setHash : Bytes → Bytes)
  prehash : Bytes → Bytes → Bytes
variable (X : Texts K)
/-- Each code is one-to-one, the hashes give 64 bytes, and a name has 11. -/
def Texts.Lawful : Prop := (∀ c, Set.InjOn (X.code c) {C | X.coded C}) ∧ (∀ z, (X.hash z).length = 64) ∧
  (∀ z, (X.setHash z).length = 64) ∧ ∀ name, X.named name → name.length = 11 ∧ ∀ z, (X.prehash name z).length = 64
/-- The bitmap of a set among `N` indices. -/
def bitmap (N : ℕ) (S : Finset ℕ) : Bytes :=
  List.ofFn fun j : Fin ((N + 7) / 8) => ⟨Nat.ofBits fun b : Fin 8 => decide (8 * j.val + b.val ∈ S), Nat.ofBits_lt_two_pow _⟩
/-- A byte for the form, the length of the constant and the constant, as in FIPS 204. -/
def header (form : Fin 256) (ctx : Bytes) : Bytes := form :: .ofNat _ ctx.length :: ctx

namespace Request
variable (r r' : Request K)
/-- The hash of the committee, the set at level 4, and the message, for a list of `N` keys. -/
def body (N : ℕ := r.com.list.length) : Bytes := X.hash (X.code r.ctx r.com) ++
  ((if r.com.whole then if r.com.short then X.setHash (bitmap N r.set) else bitmap N r.set else []) ++ r.msg)
/-- The string `M'` that is signed. -/
def text (N : ℕ := r.com.list.length) : Bytes :=
  r.pre.elim (header 0 r.ctx ++ r.body X N) fun name => header 1 r.ctx ++ (name ++ X.prehash name (r.body X N))
/-- The fields have their forms. -/
def Shaped : Prop := r.ctx.length ≤ 255 ∧ X.coded r.com ∧ ∀ name ∈ r.pre, X.named name
/-- The set, too, lies in the list. -/
def Formed : Prop := r.Shaped X ∧ r.set ⊆ range r.com.list.length
/-- Index `i` holds the key `pk`. -/
def Holds (i : ℕ) (pk : K) : Prop := ∃ w, r.com.list[i]? = some (pk, w)
/-- The weight of index `i`. -/
def weight (i : ℕ) : ℕ := (r.com.list[i]?).elim 0 (·.2)
/-- The two requests ask the same: one application, committee, message and form of text, and at level 4 one set. -/
def Same : Prop := r.ctx = r'.ctx ∧ r.com = r'.com ∧ r.msg = r'.msg ∧ r.pre = r'.pre ∧ (r.com.whole → r.set = r'.set)
/-- Two distinct inputs with one value, under a hash that both texts use. -/
def Clash : Prop := (X.code r.ctx r.com ≠ X.code r'.ctx r'.com ∧ X.hash (X.code r.ctx r.com) = X.hash (X.code r'.ctx r'.com)) ∨
  (r.com = r'.com ∧ r.com.whole ∧ r.com.short ∧ let N := r.com.list.length
    bitmap N r.set ≠ bitmap N r'.set ∧ X.setHash (bitmap N r.set) = X.setHash (bitmap N r'.set)) ∨
  ∃ name ∈ r.pre, r'.pre = some name ∧ r.body X ≠ r'.body X ∧ X.prehash name (r.body X) = X.prehash name (r'.body X)
end Request
/-- **A text parses in one way.** -/
def Parses : Prop := X.Lawful → ∀ r r' : Request K, r.Formed X → r'.Formed X → r.text X = r'.text X →
  r.ctx = r'.ctx ∧ (r.Same r' ∨ r.Clash X r')

/-! ## The game -/
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
/-- The adversary asks a key to approve a request or to sign other work, corrupts a key, or registers a list. -/
inductive Move | approve (u : Fin U) (r : Request Γ.PK) | other (u : Fin U) (m : Bytes) | corrupt (u : Fin U) | register (l : F.List')
variable {F U} in
def Move.Answer : Move F U → Type | .approve .. | .other .. => Option Γ.Sig | .corrupt _ => Γ.SK | .register _ => F.Salt
/-- It also calls the proof's hash. It ends with the verifier's request, whose set holds the indices that count, and an aggregate. -/
abbrev Caller := (Fin U → Γ.PK) → D.Table → F.Salt →
  Prog (Move F U ⊕ F.proof.In) (Two Move.Answer fun _ => F.proof.Out) (Request Γ.PK × F.Sub × F.proof.Pf)
variable {F U} (X : Texts Γ.PK) (kept : (Fin U → Γ.PK) → Fin U → Finset Bytes)
/-- The string begins with the header of one of the constants. -/
def Begins (cs : Finset Bytes) (m : Bytes) : Prop := ∃ c ∈ cs, c.length ≤ 255 ∧ (header 0 c <+: m ∨ header 1 c <+: m)
/-- The signers' rules, with the log of approvals. Key `u` keeps the constants `kept pk u` from its birth. It approves a request under
such a constant if the list has a line for it, which at level 4 lies in the set. It signs other work that begins with none of them. -/
def rules (pk : Fin U → Γ.PK) : (x : Move F U ⊕ F.proof.In) → List (Fin U × Request Γ.PK) → Prog (F.Call U ⊕ F.proof.In)
    (Two Call.Answer fun _ => F.proof.Out) (Two Move.Answer (fun _ => F.proof.Out) x × List (Fin U × Request Γ.PK))
  | .inl (.approve u r), log => if r.Formed X ∧ r.ctx ∈ kept pk u ∧ ∃ i, r.Holds i (pk u) ∧ (r.com.whole → i ∈ r.set) then
      .ask (.inl (.sign u (r.text X))) fun s => .ret (s, (u, r) :: log) else .ret (none, log)
  | .inl (.other u m), log => if Begins (kept pk u) m then .ret (none, log) else .ask (.inl (.sign u m)) fun s => .ret (s, log)
  | .inl (.corrupt u), log => .ask (.inl (.corrupt u)) fun k => .ret (k, log)
  | .inl (.register l), log => .ask (.inl (.register l)) fun s => .ret (s, log)
  | .inr x, log => .ask (.inr x) fun y => .ret (y, log)
/-- The end of a run: the keys, the verifier's request, the submission, the verdict of the check, approvals and corruptions. -/
structure End (F : Form Γ D) (U : ℕ) where
  (pk : Fin U → Γ.PK) (asked : Request Γ.PK) (sub : F.Sub) (accepted : Prop) (log : List (Fin U × Request Γ.PK)) (corrupt : List (Fin U))
variable (A : Caller F U)
/-- The probability that `event` holds at the end. Parties, oracle and check are those of `Form.advantage`. -/
def ends (event : End F U → Prop) : ℝ := chance do
  let keys ← each U fun _ => Γ.keygen
  let T ← sample (unif D.Table)
  let s₀ ← sample (unif F.Salt)
  let ((((r, o, π), log), hashed), v) ← (((A (pub keys) T s₀).serve (rules X kept (pub keys)) []).serve
    (keeps fun _ => unif F.proof.Out) fun _ => none).serve
    (host (fun u => (keys u).2) (fun u m => Γ.sign (keys u).2 m) fun _ => sample (unif F.Salt)) ⟨[], [], []⟩
  let (ok, _) ← (F.proof.verify (F.stmt T s₀ o) π).serve F.proof.oracle hashed
  pure (event ⟨pub keys, r, o, ok ∧ F.admitted T v.lists o, log, v.corrupt⟩)
namespace End
variable (e : End F U)
/-- The check accepts and holds the key at each index of the set as a signer of the verifier's text, and the indices, each counted
once, reach the threshold. The set may be any part of the returned indices, which only adds wins. -/
def Accepts : Prop := e.accepted ∧ e.asked.Formed X ∧ (∀ i ∈ e.asked.set, ∀ pk, e.asked.Holds i pk →
  (pk, e.asked.text X) ∈ F.asserts e.sub) ∧ e.asked.com.threshold ≤ ∑ i ∈ e.asked.set, e.asked.weight i
/-- Index `i` holds key `u`, which is not corrupt and keeps the constant, and `u` approved no such request. -/
def Framed (i : ℕ) : Prop := ∃ u, e.asked.Holds i (e.pk u) ∧ u ∉ e.corrupt ∧ e.asked.ctx ∈ kept e.pk u ∧
  ∀ r, (u, r) ∈ e.log → ¬ e.asked.Same r
/-- The adversary wins: the verifier accepts, and counts an honest index that did not approve. -/
def Wins : Prop := e.Accepts X ∧ ∃ i ∈ e.asked.set, e.Framed kept i
/-- The accepted text is that of an approved request, by a clash. The log and the verifier's request show its two inputs. -/
def Clashes : Prop := e.Accepts X ∧ ∃ y ∈ e.log, e.asked.text X = y.2.text X ∧ e.asked.Clash X y.2
end End
/-- The reduction keeps the rules, runs the adversary once and submits its aggregate. -/
def reduce : F.Adversary U := fun pk T s₀ => (·.1.2) <$> (A pk T s₀).serve (rules X kept pk) []

variable (F U) in
/-- **The threshold reading.** A win is a forgery of the aggregate or a clash. The reduction makes no more calls of the hash,
for signatures and to register than the adversary. An accepted aggregate whose threshold passes the weight of all indices that approved or are not honest is a win. -/
def Unforgeable : Prop := X.Lawful → ∀ kept (A : Caller F U),
  ends X kept A (End.Wins X kept) ≤ advantage (reduce X kept A).machine + ends X kept A (End.Clashes X) ∧
  (∀ n, (∀ pk T s, (A pk T s).Calls (·.isRight) n) → Hashes (reduce X kept A) n) ∧
  (∀ n pk T s, ((A pk T s).Calls (· matches .inl (.approve ..) | .inl (.other ..)) n →
      (reduce X kept A pk T s).Calls (· matches .inl (.sign ..)) n) ∧
    ((A pk T s).Calls (· matches .inl (.register _)) n → (reduce X kept A pk T s).Calls (· matches .inl (.register _)) n)) ∧
  ∀ e : End F U, e.Accepts X → ∑ i ∈ range e.asked.com.list.length with ¬ e.Framed kept i, e.asked.weight i <
    e.asked.com.threshold → e.Wins X kept

/-! ## A verifier with a record -/
variable (F) in
/-- The list that the verifier's identifier names, which it does not see. Then what it reads from the check: the size of the list,
the returned indices with their messages, and the sum of their weights. -/
structure Reading where
  (list : F.Sub → List (Γ.PK × ℕ)) (size : F.Sub → ℕ) (returned : F.Sub → List (ℕ × Bytes)) (counted : F.Sub → ℕ)
variable (Y : Reading F)
/-- The relation binds what is read to the list. -/
def Reading.Binds : Prop := ∀ T s l o w, F.admitted T l o → F.proof.rel (F.stmt T s o) w → Y.size o = (Y.list o).length ∧
  (∀ p ∈ Y.returned o, ∃ x, (Y.list o)[p.1]? = some x ∧ (x.1, p.2) ∈ F.asserts o) ∧
  Y.counted o ≤ ∑ i ∈ ((Y.returned o).map (·.1)).toFinset, ((Y.list o)[i]?).elim 0 (·.2)
/-- The check accepts under the identifier of the committee's list. It returns the indices of the set, each with the text that the
verifier forms at the size that it reads, and the sum that it reads reaches the threshold. -/
def End.Takes (e : End F U) : Prop := e.accepted ∧ Y.list e.sub = e.asked.com.list ∧ e.asked.Shaped X ∧
  e.asked.set = ((Y.returned e.sub).map (·.1)).toFinset ∧ (∀ p ∈ Y.returned e.sub, p.2 = e.asked.text X (Y.size e.sub)) ∧
  e.asked.com.threshold ≤ Y.counted e.sub
/-- It takes what a holder of the committee would refuse, or counts an honest index that did not approve. -/
def End.Misled (e : End F U) : Prop := e.Takes X Y ∧ (¬ e.Accepts X ∨ e.Wins X kept)
variable (U) in
/-- **The same with a record,** at one more extraction term. -/
def Recorded : Prop := X.Lawful → Y.Binds → ∀ kept (A : Caller F U), ends X kept A (End.Misled X kept Y) ≤
  unextracted (reduce X kept A).machine + (advantage (reduce X kept A).machine + ends X kept A (End.Clashes X))
end Aggregate.Callers
