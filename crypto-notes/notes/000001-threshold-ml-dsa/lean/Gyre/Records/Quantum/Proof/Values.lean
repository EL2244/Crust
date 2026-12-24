import Gyre.Records.Quantum.Proof.Walk
/-! # The values of the parts of honest code on fixed tables -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (enc : Use × Digest → Bytes) (m : Mem p π) (b : Book p.N π)

def checkedV (c : Record p π) (i : Party p) (u : Use) (d : Digest) (s : Option π.sig.Sig) : Prop := s.elim False fun s =>
  if i ∈ p.C then ∃ k ∈ c.vk i, π.checks k (enc (u, d)) s else verdict z b i (enc (u, d)) s
def vettedV (c : Record p π) (task : Digest) (M : Hellos p π) (hellos : Sigs p π) (o : Party p → Sigs p π) : Prop :=
  (∀ i, (M i).elim True fun a => checkedV z enc b c i .hello (T.hash (.hello task (num c.com i) a.1 a.2)) (hellos i)) ∧ ∀ l i, (o l i).elim True fun s =>
    checkedV z enc b c l .objection (T.hash (.objection (c.keys l) (c.vk i))) (some s) ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome
def vettedA (c : Record p π) (task : Digest) (M : Hellos p π) (o : Party p → Sigs p π) : Set (Node p π) :=
  {x | (∃ i, ∃ a ∈ M i, x = .hello task (num c.com i) a.1 a.2) ∨ ∃ l i, (o l i).isSome ∧ x = .objection (c.keys l) (c.vk i)}
def tagV (k : Key) (sid : Digest) (i l : ℕ) (y : Digest) : Key :=
  rd T z ν inlaid m (.tag (rd T z ν inlaid m (.tagKey k sid i l)) sid i l y)
def tagsV (x : Proc p π) (sid y : Digest) : Tags p := fun l => (x.keys l).map fun k => tagV T z ν inlaid m k sid (x.num l) (x.num x.party) y
def validV (x : Proc p π) (a : Batch p π) (y : Party p → Digest) (τ : Proofs p π) : Finset (Party p) :=
  univ.filter fun i => (a.M i).isSome ∧ match τ i with
    | some (.inl t) => t = tagV T z ν inlaid m (x.out i) a.sid (x.num x.party) (x.num i) (y i)
    | some (.inr s) => checkedV z enc b x.duty.who i .statement (y i) (some s)
    | none => False
def padKey (x : Proc p π) (sid : Digest) (i : Party p) : Key :=
  (show Key from rd T z ν inlaid m (.half (x.out i) sid (x.num x.party) (x.num i))) +
    (show Key from rd T z ν inlaid m (.half ((x.keys i).getD 0) sid (x.num i) (x.num x.party)))
def partV (x : Proc p π) (sid d : Digest) (G : Finset (Party p)) (k : ℕ) (a : List Fq) : List Fq :=
  (G.erase x.party).toList.foldl (fun a i =>
    let y : Long := rd T z ν inlaid m (.pad (padKey T z ν inlaid m x sid i) sid (min (x.num i) (x.num x.party)) (max (x.num i) (x.num x.party)) d k)
    a.mapIdx fun c v => if x.num x.party < x.num i then v + nth y c else v - nth y c) (a.map (x.duty.who.com.weight G x.party * ·))
def gammaV (sid : Digest) (i : ℕ) (d : List Digest) : Ext Fq := T (.inl (.challenge (T.hash (.gamma sid i d))))
def unmaskV (x : Proc p π) (a : Batch p π) (i : Party p) (w : Parcel π) (s : Option (π.kem.CT × Key)) : Option Key :=
  let e : π.kem.CT × Key := if i ∈ x.objected then s.getD (w.ct, w.c) else (w.ct, w.c)
  let spare : Bool := (x.party, i) ∈ a.objections ∨ (i ∈ x.objected ∧ s.isSome)
  let K := if spare then π.opens x.spare.2 e.1 else opensAt z x.slot e.1
  let k : Key := e.2 - (show Key from rd T z ν inlaid m (.mask spare K e.1 a.sid (x.num i) (x.num x.party) w.kappa))
  if rd T z ν inlaid m (.kappa k a.sid (x.num i) (x.num x.party)) = w.kappa then some k else none
def signedV (c : Record p π) (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) : Prop :=
  ∀ i, (h i).elim True fun k => checkedV z enc b c i .header (T.hash (.head sid (num c.com i) (k.lines c.com))) (s i)
def openedV (c : Committee p) (j : Party p) (r : ℕ) (a : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) : Prop :=
  j ∈ D ∧ c.T ≤ #D ∧ w j = none ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun k => i ∈ D ∧ (listed a.M i).isSome ∧ (∀ e, c.f < e.val → k.sums e = 0) ∧
    k.digests.length = (roll c (listed a.M)).length ∧
    (i = j ∨ ∃ e ∈ w i, e.item.length = (if j ∈ seeded c (listed a.M) i then 0 else r + 16) ∧
      k.digests[(roll c (listed a.M)).idxOf j]? = some (T.hash (.parcel (w i))))
/-- The challenges of the headers. -/
def gammasV (c : Committee p) (sid : Digest) (h : Party p → Option (Head p)) (i : Party p) : Ext Fq :=
  if c.Ok ∧ i ∈ c.members then (h i).elim 0 fun k => gammaV T sid (num c i) k.digests else 0
def allowedV (c : Record p π) (approved : Option Digest) (key : Digest × Digest) (t : Bytes) : Option (Sigs p π) → Prop
  | none => approved = some (T.hash (.message t))
  | some σ => c.com.T ≤ #{i ∈ c.com.members | checkedV z enc b c i .approval (T.hash (.approval key t)) (σ i)}
/-- The checks of a list that come before the encapsulations, the name of the batch, and the inputs that are hashed for them. -/
def listV (x : Proc p π) (M : Hellos p π) (hellos : Sigs p π) (o : Party p → Sigs p π) : Prop :=
  x.batch = none ∧ M x.party = some (x.nonce, x.spare.1) ∧ (∀ i, (M i).isSome → i ∈ x.duty.who.com.members) ∧
    vettedV T z enc b x.duty.who x.duty.task M hellos o
def listNode (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) : Node p π :=
  .list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com {y | (o y.1 y.2).isSome})
def listA (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) : Set (Node p π) := insert (listNode x M o) (vettedA x.duty.who x.duty.task M o)
/-- The checks of a list that come after the encapsulations. -/
def sizedV (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) (links : Party p → Option (π.kem.CT × Key)) : Prop :=
  x.duty.who.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ x.duty.who.com.T + x.duty.who.com.f ∧
    ∀ l, (M l).isSome → (o l x.party).isSome ∨ (links l).isSome
/-- The digests of a record's purpose and of the record. -/
def purposeV (c : Record p π) : Digest := T.hash (.purpose c.label c.origin c.parent c.f c.T c.ids)
def recordV (c : Record p π) : Digest := T.hash (.record (purposeV T c) c.links)
def namedA (c : Record p π) : Set (Node p π) := {.purpose c.label c.origin c.parent c.f c.T c.ids, .record (purposeV T c) c.links}
def soundV (u : Digest) (c : Record p π) (links : Sigs p π) : Prop :=
  c.com.Ok ∧ 1 ≤ c.com.f ∧ Set.InjOn c.keys c.com.members ∧ (everyone c.com).map c.keys = c.links ∧ (everyone c.com).map c.vk = c.ids.map some ∧
    ∀ l ∈ c.com.members, checkedV z enc b c l .link (T.hash (.link u (c.keys l))) (links l)
def soundA (u : Digest) (c : Record p π) : Set (Node p π) := {x | ∃ l ∈ c.com.members, x = .link u (c.keys l)}
/-- The digest of the old record that a purpose names. -/
def parentV (old : Option (Digest × List π.kem.EK)) : Digest := old.elim 0 fun x => T.hash (.record x.1 x.2)
/-- The task on a stored share. -/
def heldV (disk : List (Held p π)) (i : Party p) (job : Job) (c : Record p π) (name : Digest) (next : Option Digest) : Option (Duty p π) :=
  (find disk i name).map fun k => ⟨job, T.hash (.task job k.committee (some (T.hash (.key k.rho k.t))) next), k.record, k.purpose, k.committee, c,
    (k.rho, k.t, T.hash (.key k.rho k.t)), k.root, k.fit⟩
def heldA (disk : List (Held p π)) (i : Party p) (job : Job) (name : Digest) (next : Option Digest) : Set (Node p π) :=
  {x | ∃ k ∈ find disk i name, x = .key k.rho k.t ∨ x = .task job k.committee (some (T.hash (.key k.rho k.t))) next}
/-- The task at the start of a process, before the test of its slot. -/
def dutyV (disk : List (Held p π)) (i : Party p) (job : Job) (c : Record p π) (links : Sigs p π) : Option (Duty p π) := match job with
  | .sign name .. => heldV T disk i job c name none
  | .keygen _ => if c.origin = 0 ∧ c.parent = 0 ∧ soundV T z enc b (purposeV T c) c links then
      some ⟨job, T.hash (.task job (recordV T c) none none), c, purposeV T c, recordV T c, c, (0, 0, 0), 0, c.com.Fit⟩ else none
  | .reshare name _ => if c.origin = name ∧ (∃ k ∈ find disk i name, c.parent = k.committee) ∧ soundV T z enc b (purposeV T c) c links then
      heldV T disk i job c name (some (recordV T c)) else none
def dutyA (disk : List (Held p π)) (i : Party p) (job : Job) (c : Record p π) : Set (Node p π) := match job with
  | .sign name .. => heldA T disk i job name none
  | .keygen _ => namedA T c ∪ soundA (purposeV T c) c ∪ {.task job (recordV T c) none none}
  | .reshare name _ => namedA T c ∪ soundA (purposeV T c) c ∪ heldA T disk i job name (some (recordV T c))
def enlistV (σ : Drawn p π) (disk : List (Held p π)) (i : Party p) (job : Job) (c : Record p π) (links : Sigs p π) : Option (Duty p π × Slot π) :=
  (dutyV T z enc b disk i job c links).bind fun d => if d.who.com.Ok ∧ i ∈ d.who.com.members then
    (σ.slot fun x => x.1 = i ∧ x.2.1 = d.purpose ∧ x.2.2.2 = d.who.keys i).map (d, ·) else none
/-- The task of the resharing that a newcomer checks, and the gifts whose digest and signature hold. -/
def movedV (who : Record p π) (key : Rho × Vec 6 Fq) (c : Record p π) (n : Unread) : Node p π :=
  .task (.reshare c.origin n) (recordV T who) (some (T.hash (.key key.1 key.2))) (some (recordV T c))
def goodV (j : Party p) (who c : Record p π) (task sid V : Digest) (gifts : Gifts p π) (i : Party p) : Option (List Digest × Gift π) :=
  (gifts i).elim none fun g => if i ∈ who.com.members ∧ checkedV z enc b who i .given (T.hash (.given task sid V g.1)) (some g.2.1) ∧
    g.1[(everyone c.com).idxOf j]? = some (T.hash (.gift g.2.2)) then some (g.1, g.2.2) else none
def welcomeV (σ : Drawn p π) (disk : List (Held p π)) (j : Party p) (who : Record p π) (key : Rho × Vec 6 Fq) (c : Record p π)
    (links : Sigs p π) (sid V : Digest) (gifts : Gifts p π) (n : Unread) : Option (Arrival p π) :=
  (σ.slot fun x => x.1 = j ∧ x.2.1 = purposeV T c ∧ x.2.2.2 = c.keys j).bind fun s =>
    if c.parent = recordV T who ∧ j ∈ c.com.members ∧ who.com.Ok ∧ who.com.Fit ∧ soundV T z enc b (purposeV T c) c links then
      let k := disk.find? fun h => h.name = c.origin ∧ (h.rho, h.t) = key
      some ⟨s, T.hash (movedV T who key c n), ⟨j, T.hash (.name sid V (T.hash (.key key.1 key.2))), key.1, key.2, c, purposeV T c, recordV T c,
        k.elim c.origin (·.root), k.elim True (·.fit) ∧ c.com.Fit⟩, goodV T z enc b j who c (T.hash (movedV T who key c n)) sid V gifts⟩
    else none
def welcomeA (who : Record p π) (key : Rho × Vec 6 Fq) (c : Record p π) (sid V : Digest) (gifts : Gifts p π) (n : Unread) :
    Set (Node p π) :=
  namedA T who ∪ namedA T c ∪ soundA (purposeV T c) c ∪ {.key key.1 key.2, movedV T who key c n, .name sid V (T.hash (.key key.1 key.2))} ∪
    {x | ∃ i, ∃ g ∈ gifts i, x = .gift g.2.2 ∨ x = .given (T.hash (movedV T who key c n)) sid V g.1}
/-- The vectors that a newcomer finds under the streams of its gifts. -/
def gotV (a : Arrival p π) (j : Party p) (who c : Committee p) (sid V : Digest) (i : Party p) : Option (List Fq) :=
  (a.gifts i).map fun g => List.ofFn fun k =>
    g.2.2 k - nth (show Long from rd T z ν inlaid m (.give (opensAt z a.slot g.2.1) g.2.1 sid V (num who i) (num c j))) k
def wrappedV (x : Proc p π) (sid V : Digest) (links : Party p → Option (π.kem.CT × Key)) (share : Party p → Vec 5 Fq) (l : Party p) : Option (Gift π) :=
  (links l).map fun e => (e.1, fun k => share l k +
    nth (show Long from rd T z ν inlaid m (.give e.2 e.1 sid V (x.num x.party) (num x.duty.next.com l))) k)
def digestsV (c : Committee p) (parcels : Party p → Option (Gift π)) : List Digest :=
  (everyone c).map fun j => (parcels j).elim 0 fun w => T.hash (.gift w)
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
theorem gives_checked (c i u d s) : Gives T z ν inlaid m b (checked enc c i u d s) (checkedV z enc b c i u d s) ∅ := by
  cases s with
  | none => exact .pure _
  | some s =>
    simp only [checked, checkedV, Option.elim_some]
    split
    exacts [.pure _, .verify _ _ _]
theorem gives_signedBy (c i u x s) : Gives T z ν inlaid m b (signedBy enc c i u x s) (checkedV z enc b c i u (T.hash x) s) {x} :=
  ((Gives.hash x).bind (gives_checked enc _ _ _ _ _)).mono rfl (by simp)
theorem gives_vetted (c task M hellos o) : Gives T z ν inlaid m b (vetted enc c task M hellos o) (vettedV T z enc b c task M hellos o)
    (vettedA c task M o) := by
  refine .next (Gives.each fun i => .elim (M i) (.pure True) fun a _ =>
    gives_signedBy enc c i .hello (.hello task (num c.com i) a.1 a.2) (hellos i)) ?_
  refine .next (Gives.each fun l => Gives.each fun i => .elim (o l i) (.pure True) fun s _ =>
      (gives_signedBy enc c l .objection (.objection (c.keys l) (c.vk i)) (some s)).map (· ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome)) (.done rfl ?_)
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
  refine ((Gives.each (a := fun i => (a.M i).isSome ∧ match τ i with
    | some (.inl t) => t = tagV T z ν inlaid m (x.out i) a.sid (x.num x.party) (x.num i) (y i)
    | some (.inr s) => checkedV z enc b x.duty.who i .statement (y i) (some s)
    | none => False) (A := fun _ => ∅) fun i => ?_).map _).mono (by simp only [validV, and_self_left]) (by simp)
  cases a.M i with
  | none => exact (Gives.pure _).mono (by simp) (by simp)
  | some _ =>
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, Option.isSome_some, true_and]
    rcases τ i with _ | t | s
    · exact .pure _
    · exact ((Gives.ask _).bind ((Gives.ask _).map _)).mono rfl (by simp)
    · exact gives_checked enc _ _ _ _ _
theorem gives_part (x sid d G k a) : Gives T z ν inlaid m b (part x sid d G k a) (partV T z ν inlaid m x sid d G k a) ∅ := by
  refine Gives.foldlM _ (fun _ _ => ?_) _
  exact .next (.ask _) (.next (.ask _) (.next (.ask _) (.done rfl (by simp))))
theorem gives_masked (s e sid i l κ k) : Gives T z ν inlaid m b (masked s e sid i l κ k)
    (k + (show Key from rd T z ν inlaid m (.mask s e.2 e.1 sid i l κ))) ∅ := (Gives.ask _).map _
theorem gives_gamma (sid i d) : Gives T z ν inlaid m b (gamma sid i d) (gammaV T sid i d) {.gamma sid i d} :=
  ((Gives.hash _).bind (.ask _)).mono rfl (by simp)
theorem gives_unmask (x : Proc p π) (a i w s) :
    Gives T z ν inlaid m b (unmask x a i w s) (unmaskV T z ν inlaid m x a i w s) ∅ := by
  unfold unmask unmaskV
  generalize (if i ∈ x.objected then s.getD (w.ct, w.c) else (w.ct, w.c)) = e
  obtain ⟨ct, c⟩ := e
  dsimp only
  generalize decide ((x.party, i) ∈ a.objections ∨ i ∈ x.objected ∧ s.isSome = true) = v
  cases v
  · simp only [Bool.false_eq_true, if_false]
    exact .next (.decaps _ _) (.next (.ask _) (.next (.ask _) (.done rfl (by simp))))
  · simp only [if_true]
    exact .next (.pure _) (.next (.ask _) (.next (.ask _) (.done rfl (by simp))))
theorem gives_signed (c sid h s) : Gives T z ν inlaid m b (signed enc c sid h s) (signedV T z enc b c sid h s)
    {x | ∃ i, ∃ k ∈ h i, x = .head sid (num c.com i) (k.lines c.com)} :=
  ((Gives.each fun i => .elim (h i) (.pure True) fun k _ =>
    gives_signedBy enc c i .header (.head sid (num c.com i) (k.lines c.com)) (s i)).map _).mono rfl
    fun _ ⟨i, k, hk, e⟩ => Set.mem_iUnion.2 ⟨i, k, hk, e⟩
theorem gives_opened (c j r a D h w) : Gives T z ν inlaid m b (opened c j r a D h w) (openedV T c j r a D h w, gammasV T c a.sid h)
    {x | (∃ i, x = .parcel (w i)) ∨ ∃ i, c.Ok ∧ i ∈ c.members ∧ ∃ k ∈ h i, x = .gamma a.sid (num c i) k.digests} := by
  refine .next (Gives.each fun i => .hash (.parcel (w i))) (.next (Gives.each fun i => .ite (fun _ => .elim (h i) (.pure 0) fun k _ =>
    gives_gamma a.sid (num c i) k.digests) fun _ => .pure 0) (.done rfl ?_))
  rintro x ⟨⟨⟨i, rfl⟩ | ⟨i, ok, hi, k, hk, rfl⟩, h₁⟩, h₂⟩
  · exact h₁ (Set.mem_iUnion.2 ⟨i, rfl⟩)
  · exact h₂ (Set.mem_iUnion.2 ⟨i, by rw [if_pos ⟨ok, hi⟩]; exact ⟨k, hk, rfl⟩⟩)
theorem gives_vouching (locked sid V) : Gives T z ν inlaid m b (vouching locked sid V)
    (T.hash (.statement (if locked then 3 else 1) sid V 0)) {.statement (if locked then 3 else 1) sid V 0} := .hash _
theorem gives_sharing (locked shown sid V v) : Gives T z ν inlaid m b (sharing locked shown sid V v)
    (T.hash (.statement (if locked then 3 + shown else 2) sid V (T.hash (.body v))))
    {.body v, .statement (if locked then 3 + shown else 2) sid V (T.hash (.body v))} := ((Gives.hash _).bind (.hash _)).mono rfl fun _ h => h
theorem gives_allowed (c approved key t σ) : Gives T z ν inlaid m b (allowed enc c approved key t σ) (allowedV T z enc b c approved key t σ)
    {σ.elim (.message t) fun _ => .approval key t} := by
  cases σ with
  | none => exact (Gives.hash _).map _
  | some σ => exact ((Gives.hash _).bind ((Gives.each fun i => gives_checked enc c i .approval _ (σ i)).map _)).mono rfl (by simp)

/-! ## Records, tasks and newcomers -/
theorem gives_named (c : Record p π) : Gives T z ν inlaid m b (named c) (purposeV T c, recordV T c) (namedA T c) :=
  ((Gives.hash _).bind ((Gives.hash _).map _)).mono rfl fun _ h => h
theorem gives_sound (u) (c : Record p π) (links) : Gives T z ν inlaid m b (sound enc u c links) (soundV T z enc b u c links) (soundA u c) := by
  refine ((Gives.each fun l => .ite (c := l ∈ c.com.members) (fun _ => gives_signedBy enc c l .link (.link u (c.keys l)) (links l))
    fun _ => .pure True).map _).mono ?_ fun _ ⟨l, hl, e⟩ => Set.mem_iUnion.2 ⟨l, by rw [if_pos hl]; exact e⟩
  simp +contextual only [soundV, if_true]
theorem gives_purposeOf (label origin old f t ids) : Gives T z ν inlaid m b (purposeOf label origin old f t ids)
    (T.hash (.purpose label origin (parentV T old) f t ids))
    (insert (.purpose label origin (parentV T old) f t ids) {x | ∃ y ∈ old, x = .record y.1 y.2}) :=
  ((Gives.elim old (.pure 0) fun y _ => .hash (.record y.1 y.2)).bind (.hash _)).mono rfl fun _ h => h.symm
theorem gives_held (disk i job) (c : Record p π) (name next) : Gives T z ν inlaid m b ((find disk i name).elim (pure none) fun k => do
      let d ← hash (.key k.rho k.t)
      let task ← hash (.task job k.committee (some d) next)
      pure (some (⟨job, task, k.record, k.purpose, k.committee, c, (k.rho, k.t, d), k.root, k.fit⟩ : Duty p π)))
    (heldV T disk i job c name next) (heldA T disk i job name next) := by
  unfold heldV heldA
  cases find disk i name with
  | none => exact (Gives.pure _).mono rfl (by simp)
  | some k => exact .next (.hash _) (.next (.hash _) (.done rfl (by simp +contextual)))
theorem gives_enlist (σ disk i job c links) : Gives T z ν inlaid m b (enlist enc σ disk i job c links) (enlistV T z enc b σ disk i job c links)
    (if (dutyV T z enc b disk i job c links).isSome then dutyA T disk i job c else ∅) := by
  unfold enlist enlistV dutyV dutyA
  cases job with
  | sign name w B => exact .next (gives_held disk i _ c name none) (.done rfl (by dsimp only; split <;> simp))
  | keygen n =>
    refine .next (gives_named c) (.next (gives_sound enc _ c links) ?_)
    dsimp only
    split
    · exact (((Gives.hash _).map _).bind (.pure _)).mono rfl (by simp +contextual [Set.subset_def, or_imp])
    · exact ((Gives.pure _).bind (.pure _)).mono rfl (by simp)
  | reshare name n =>
    refine .next (gives_named c) (.next (gives_sound enc _ c links) ?_)
    dsimp only
    split
    · exact .next (gives_held disk i _ c name _) (.done rfl (by split <;> simp +contextual [or_imp]))
    · exact ((Gives.pure _).bind (.pure _)).mono rfl (by simp)
theorem gives_welcome (σ disk j who key c links sid V gifts n) : Gives T z ν inlaid m b (welcome enc σ disk j who key c links sid V gifts n)
    (welcomeV T z enc b σ disk j who key c links sid V gifts n)
    (if (welcomeV T z enc b σ disk j who key c links sid V gifts n).isSome then welcomeA T who key c sid V gifts n else ∅) := by
  unfold welcome welcomeV
  refine .next (gives_named who) (.next (gives_named c) ?_)
  dsimp only
  cases σ.slot fun x => x.1 = j ∧ x.2.1 = purposeV T c ∧ x.2.2.2 = c.keys j with
  | none => exact (Gives.pure _).mono rfl (by simp)
  | some s =>
    refine .next (gives_sound enc _ c links) ?_
    simp only [Option.bind_some]
    by_cases h : c.parent = recordV T who ∧ j ∈ c.com.members ∧ who.com.Ok ∧ who.com.Fit ∧ soundV T z enc b (purposeV T c) c links
    · simp only [if_neg (not_not.2 h), if_pos h]
      refine .next (.hash _) (.next (.hash _) (.next (Gives.each (a := goodV T z enc b j who c (T.hash (movedV T who key c n)) sid V gifts) fun i =>
        .elim (gifts i) (.pure none) fun g _ => (Gives.hash (.gift g.2.2)).bind
          ((gives_signedBy enc who i .given (.given (T.hash (movedV T who key c n)) sid V g.1) (some g.2.1)).bind (.pure _)))
        (.next (.hash _) (.done rfl ?_))))
      rintro x ⟨⟨⟨⟨⟨⟨⟨hx, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩
      rcases hx with (((hx | hx) | hx) | hx | hx | hx) | ⟨i, g, hg, hx⟩
      exacts [h₁ hx, h₂ hx, h₃ hx, h₄ hx, h₅ hx, h₇ hx, h₆ (Set.mem_iUnion.2 ⟨i, g, hg, hx.imp id .inl⟩)]
    · simp only [if_pos h, if_neg h]
      exact .done rfl (by simp)
theorem gives_got (a : Arrival p π) (j) (who c : Committee p) (sid V) : Gives T z ν inlaid m b
    (each p.N fun i => (a.gifts i).elim (pure none) fun g => do
      let y : Long ← ask (.give (← use (.decaps a.slot g.2.1)) g.2.1 sid V (num who i) (num c j))
      pure (some (List.ofFn fun k => g.2.2 k - nth y k))) (gotV T z ν inlaid m a j who c sid V) ∅ := by
  refine (Gives.each (A := fun _ => ∅) fun i => ?_).mono rfl (by simp)
  unfold gotV
  cases a.gifts i with
  | none => exact .pure _
  | some g => exact .next (.decaps _ _) (.next (.ask _) (.done rfl (by simp)))
theorem gives_wrapped (x sid V links share) : Gives T z ν inlaid m b (wrapped x sid V links share) (wrappedV T z ν inlaid m x sid V links share) ∅ := by
  refine (Gives.each (A := fun _ => ∅) fun l => ?_).mono rfl (by simp)
  unfold wrappedV
  cases links l with
  | none => exact .pure _
  | some e => exact (Gives.ask _).map _
theorem gives_digests (c : Committee p) (parcels : Party p → Option (Gift π)) : Gives T z ν inlaid m b
    ((everyone c).mapM fun j => (parcels j).elim (pure 0) fun w => hash (.gift w)) (digestsV T c parcels)
    {x | ∃ j ∈ everyone c, ∃ w ∈ parcels j, x = .gift w} :=
  (Gives.mapM _ fun j => .elim (parcels j) (.pure 0) fun w _ => .hash (.gift w)).mono rfl fun _ ⟨j, hj, h⟩ => Set.mem_iUnion₂.2 ⟨j, hj, h⟩
theorem W.signGifts {i : Party p} (hi : i ∉ p.C) (d : Duty p π) (sid V parcels) {l Q} (h : ∀ σ l', After T l l'
      (insert (.given d.task sid V (digestsV T d.next.com parcels)) {x | ∃ j ∈ everyone d.next.com, ∃ w ∈ parcels j, x = .gift w}) →
      Q { parcels, digests := digestsV T d.next.com parcels, sigs := fun _ => σ }
        { b with signed := (i, enc (.given, T.hash (.given d.task sid V (digestsV T d.next.com parcels)))) :: b.signed } l') :
    W T z ν inlaid m (signGifts enc i d sid V parcels) b l Q :=
  .gives (gives_digests _ parcels) fun _ a₁ => (W.signOn enc hi _ _ (Q := fun σ b' l' => Q { parcels, digests := _, sigs := fun _ => σ } b' l')
    fun σ l' a₂ => h σ l' ((a₁.trans a₂).mono fun _ q => q.symm)).bind fun _ _ _ q => .pure q

/-! ## Encapsulations -/
/-- The encapsulations of a dealing. -/
def linksC (σ : Drawn p π) (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) : Code p π (Party p → Option (π.kem.CT × Key)) :=
  each p.N fun l => if (M l).isSome ∧ (o l x.party).isNone then
    linkTo σ x.slot x.party x.duty.purpose x.duty.who.com (x.duty.who.keys l) else pure none
theorem served_links (σ : Drawn p π) (x M o) : Served (linksC σ x M o) := .each fun _ => .ite (.linkTo ..) (.pure _)
theorem served_reach (σ : Drawn p π) (x) : Served (reach σ x) := .map _ (.each fun _ => .ite (.linkTo ..) (.pure _))
theorem leaves_linksC (σ : Drawn p π) (x M o b) : Leaves (fun y => Wraps z b y.2 ∧ ∀ l, y.1 l = if (M l).isSome ∧ (o l x.party).isNone then
      linkOf z σ y.2 x.slot x.party x.duty.purpose x.duty.who.com (x.duty.who.keys l) else none) (serving z (linksC σ x M o) b) :=
  leaves_mono (fun y h => ⟨h.1, fun l => by
    have := h.2 l
    split
    · rw [if_pos ‹_›] at this; exact this _ (.refl _)
    · rwa [if_neg ‹_›] at this⟩) (leaves_links _ σ x.slot x.party x.duty.purpose x.duty.who.com x.duty.who.keys b)
theorem leaves_reach (σ : Drawn p π) (x b) : Leaves (fun y => Wraps z b y.2 ∧ ∀ links ∈ y.1, ∀ j, (j ∈ x.duty.next.com.members → (links j).isSome) ∧
      links j = if j ∈ x.duty.next.com.members then linkOf z σ y.2 x.slot x.party x.duty.purpose x.duty.who.com (x.duty.next.keys j) else none)
    (serving z (reach σ x) b) := by
  have := leaves_links (z := z) (· ∈ x.duty.next.com.members) σ x.slot x.party x.duty.purpose x.duty.who.com x.duty.next.keys b
  unfold reach serving at *
  rw [serve_map]
  refine Late.leaves_seq this fun y h => ⟨h.1, fun links hl j => ?_⟩
  dsimp only at hl
  split at hl
  · cases hl
  rename_i n
  cases hl
  refine ⟨fun hj => Option.isSome_iff_ne_none.2 fun e => n ⟨j, hj, e⟩, ?_⟩
  have := h.2 j
  split
  · rw [if_pos ‹_›] at this; exact this _ (.refl _)
  · rwa [if_neg ‹_›] at this
theorem w_reach (σ : Drawn p π) (x l) : W T z ν inlaid m (reach σ x) b l fun r b' l' => l' = l ∧ Wraps z b b' ∧ ∀ links ∈ r, ∀ j,
    (j ∈ x.duty.next.com.members → (links j).isSome) ∧
      links j = if j ∈ x.duty.next.com.members then linkOf z σ b' x.slot x.party x.duty.purpose x.duty.who.com (x.duty.next.keys j) else none :=
  .served (served_reach σ x) (leaves_reach σ x b)
/-- The checks of a list hash public data and then run on the service alone. -/
theorem walk_checkList (σ : Drawn p π) (x M hellos o l) : ∃ l', After T l l' (if listV T z enc b x M hellos o then listA x M o else ∅) ∧
    walk T z ν inlaid m (checkList enc σ x M hellos o) b l = if listV T z enc b x M hellos o then
      (fun y => (if sizedV x M o y.1 then some (T.hash (listNode x M o), y.1) else none, y.2, l')) <$> serving z (linksC σ x M o) b
      else pure (none, b, l') := by
  obtain ⟨l₁, e₁, a₁⟩ := gives_vetted (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := b) enc x.duty.who x.duty.task M hellos o l
  replace a₁ : After T l l₁ _ := a₁
  unfold checkList walk at *
  rw [serve_seq, e₁, pure_bind]
  by_cases h : listV T z enc b x M hellos o
  · obtain ⟨l₂, e₂, a₂⟩ := Gives.hash (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := b) (listNode x M o) l₁
    refine ⟨l₂, by rw [if_pos h]; exact (a₁.trans a₂).mono fun _ q => q.symm, ?_⟩
    have e₃ := (served_links σ x M o).walk (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) b l₂
    unfold walk at e₂ e₃
    dsimp only
    rw [if_pos h, if_neg (not_not.2 (by exact h))]
    refine (serve_seq ..).trans ?_
    erw [e₂, pure_bind, serve_seq, e₃, bind_map_left]
    refine congrArg _ (funext fun y => ?_)
    simp only [Function.comp_apply]
    by_cases k : sizedV x M o y.1
    · rw [if_pos k, if_pos (by exact k)]; rfl
    · rw [if_neg k, if_neg (by exact k)]; rfl
  · refine ⟨l₁, by rw [if_neg h]; exact a₁.mono (by simp), ?_⟩
    dsimp only
    rw [if_neg h, if_pos (by exact h)]; rfl
theorem w_checkList (σ : Drawn p π) (x M hellos o l) : W T z ν inlaid m (checkList enc σ x M hellos o) b l fun r b' l' => Wraps z b b' ∧
    After T l l' (if r.isSome then listA x M o else ∅) ∧ ∀ y ∈ r, listV T z enc b x M hellos o ∧ y.1 = T.hash (listNode x M o) ∧ sizedV x M o y.2 ∧
      ∀ j, y.2 j = if (M j).isSome ∧ (o j x.party).isNone then
        linkOf z σ b' x.slot x.party x.duty.purpose x.duty.who.com (x.duty.who.keys j) else none := by
  obtain ⟨l', a, e⟩ := walk_checkList (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := b) enc σ x M hellos o l
  unfold W; rw [e]
  split
  · rename_i h
    rw [if_pos h] at a
    refine Late.leaves_seq (leaves_linksC σ x M o b) fun y q => ⟨q.1, a.mono (by split <;> simp), fun r hr => ?_⟩
    dsimp only at hr
    split at hr
    · cases hr; exact ⟨h, rfl, ‹_›, q.2⟩
    · cases hr
  · exact ⟨.refl _, a.mono (by simp), nofun⟩
/-- The parcel for `l` with the links `links`, the keys `k` and the items `u`. -/
def parcelV (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (x : Proc p π) (sid : Digest)
    (M : Hellos p π) (o : Party p → Sigs p π) (links : Party p → Option (π.kem.CT × Key)) (k : (Party p → Key) × (Party p → Key))
    (u : Party p → Rows p Fq) (l : Party p) : Option (Parcel π) :=
  ((M l).filter fun _ => l ≠ x.party).bind fun a =>
    (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else links l).map fun e =>
      let κ : Digest := rd T z ν inlaid m (.kappa (k.1 l) sid (x.num x.party) (x.num l))
      ⟨e.1, k.1 l + (show Key from rd T z ν inlaid m (.mask (o l x.party).isSome e.2 e.1 sid (x.num x.party) (x.num l) κ)), κ,
        if l ∈ seeded x.duty.who.com (listed M) x.party then [] else flat (x.duty.rows M) (u l)⟩
theorem gives_parcels (x : Proc p π) (sid M o links k u) : Gives T z ν inlaid m b (parcels x sid M o links k u)
    (parcelV T z ν inlaid m x sid M o links k u,
      (roll x.duty.who.com (listed M)).map fun l => T.hash (.parcel (parcelV T z ν inlaid m x sid M o links k u l)))
    {y | ∃ l, (M l).isSome ∧ y = .parcel (parcelV T z ν inlaid m x sid M o links k u l)} := by
  refine ((Gives.each (a := parcelV T z ν inlaid m x sid M o links k u) (A := fun _ => ∅) fun l => ?_).bind
    ((Gives.mapM _ fun l => .hash (.parcel _)).map _)).mono rfl ?_
  · unfold parcelV
    cases (M l).filter fun _ => l ≠ x.party with
    | none => exact .pure _
    | some a =>
      simp only [Option.elim_some, Option.bind_some]
      cases (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else links l) with
      | none => exact .pure _
      | some e => exact .next (.ask _) (.next (gives_masked _ _ _ _ _ _ _) (.done rfl (by simp)))
  · rintro y ⟨l, hl, rfl⟩
    exact .inr (Set.mem_iUnion₂.2 ⟨l, by simp [roll, listed, hl], rfl⟩)
end Gyre.Records.Typed.Lifted
