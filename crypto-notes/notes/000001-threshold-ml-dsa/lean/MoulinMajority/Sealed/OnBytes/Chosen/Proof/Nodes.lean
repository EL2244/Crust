import MoulinMajority.Sealed.OnBytes.Chosen.Proof.Plan
import MoulinMajority.Sealed.OnBytes.Proof.Nodes
/-! # Hashes name their nodes, ciphertexts and names of keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- Where a private part was read. -/
def placeOf : Hashed G ⊕ (Party G × Source) ⊕ Handed G ⊕ Bytes → Option ((Option Dig × Party G) ⊕ Party G × Task G)
  | .inl (.part _ _ u) => some (.inl (u.th, u.i)) | .inr (.inr (.inl c)) => some (.inr (c.i, c.t)) | _ => none
/-- Equal values come from equal inputs as they were read, but for private parts at two places. -/
def Seen.Apart (l : Seen G) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1 = b.1 ∨ ∃ p ∈ placeOf a.1, ∃ p' ∈ placeOf b.1, p ≠ p'
/-- The log without the hashes of ciphertexts, on which Chain, At, Parts and Lane of Sealed/Proof/Nodes are read. -/
def Seen.heard (l : Seen G) : Heard G := l.filterMap fun
  | (.inl x, v) => some (.inl x, v) | (.inr (.inl x), v) => some (.inr x, v) | _ => none
variable {l l' : Seen G}
theorem RawApart.mono (h : RawApart l') (u : l ⊆ l') : RawApart l := fun a ma b mb => h a (u ma) b (u mb)
theorem Seen.Apart.mono (h : l'.Apart) (u : l ⊆ l') : l.Apart := fun a ma b mb => h a (u ma) b (u mb)
@[simp] theorem mem_heard {x : Hashed G} {v} : (Sum.inl x, v) ∈ l.heard ↔ (Sum.inl x, v) ∈ l := by
  simp only [Seen.heard, List.mem_filterMap]
  refine ⟨fun ⟨⟨a, w⟩, m, e⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
  rcases a with a | a | a <;> cases e
  exact m
@[simp] theorem mem_heard' {x : Party G × Source} {v} : (Sum.inr x, v) ∈ l.heard ↔ (Sum.inr (.inl x), v) ∈ l := by
  simp only [Seen.heard, List.mem_filterMap]
  refine ⟨fun ⟨⟨a, w⟩, m, e⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
  rcases a with a | a | a <;> cases e
  exact m
theorem heard_mono (u : l ⊆ l') : l.heard ⊆ l'.heard := by
  rintro ⟨x | x, v⟩ m
  exacts [mem_heard.2 (u (mem_heard.1 m)), mem_heard'.2 (u (mem_heard'.1 m))]
theorem Seen.Apart.heard (h : l.Apart) : l.heard.Apart := by
  rintro ⟨x | x, v⟩ a ⟨y | y, w⟩ b e <;> simp only [mem_heard, mem_heard'] at a b <;> obtain c | ⟨p, c, p', c', n⟩ := h _ a _ b e
  · cases c; exact .inl rfl
  · cases x <;> cases c; cases y <;> cases c'
    exact .inr ⟨_, _, _, _, _, _, rfl, rfl, fun u => n (congrArg Sum.inl u)⟩
  · cases c
  · cases c'
  · cases c
  · cases c
  · cases c; exact .inl rfl
  · cases c
theorem Seen.Apart.eq (h : l.Apart) {x y : Hashed G} {v} (a : (Sum.inl x, v) ∈ l) (b : (Sum.inl y, v) ∈ l)
    (n : ∀ h t u, x ≠ .part h t u := by intro _ _ _ e; cases e) : x = y := h.heard.eq (mem_heard.2 a) (mem_heard.2 b) n
theorem Seen.Apart.part (h : l.Apart) {x x' t t' u u' v} (a : (Sum.inl (.part x t u), v) ∈ l) (b : (Sum.inl (.part x' t' u'), v) ∈ l)
    (e : u.th = u'.th) (e' : u.i = u'.i) : x = x' ∧ t = t' ∧ u = u' := h.heard.part (mem_heard.2 a) (mem_heard.2 b) e e'
theorem Seen.Apart.source (h : l.Apart) {i j : Party G} {s s' : Source} {v} (a : (Sum.inr (.inl (i, s)), v) ∈ l) (b : (Sum.inr (.inl (j, s')), v) ∈ l) :
    i = j ∧ s = s' := (h _ a _ b rfl).elim (fun e => Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))) fun ⟨_, e, _⟩ => nomatch e
theorem Seen.Apart.cts (h : l.Apart) {c c' : Handed G} {v} (a : (Sum.inr (.inr (.inl c)), v) ∈ l) (b : (Sum.inr (.inr (.inl c')), v) ∈ l)
    (e : c.i = c'.i) (e' : c.t = c'.t) : c = c' := (h _ a _ b rfl).elim (fun u => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj u))) fun ⟨_, u, _, u', n⟩ => by
  cases u; cases u'; exact (n (by rw [e, e'])).elim
theorem Seen.Apart.cohort (h : l.Apart) {y y' : Bytes} {v} (a : (Sum.inr (.inr (.inr y)), v) ∈ l) (b : (Sum.inr (.inr (.inr y')), v) ∈ l) : y = y' :=
  (h _ a _ b rfl).elim (fun u => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj u))) fun ⟨_, e, _⟩ => nomatch e
/-- The log holds the hash of the committee y, and part 3 is this hash. -/
def Seen.About (l : Seen G) (parts : List Bytes) (y : Bytes) : Prop := ∃ v, (Sum.inr (.inr (.inr y)), v) ∈ l ∧ parts.getD 3 [] = List.ofFn v
theorem Seen.About.mono {parts y} (h : l.About parts y) (u : l ⊆ l') : l'.About parts y := let ⟨v, a, b⟩ := h; ⟨v, u a, b⟩
theorem Seen.About.unique (A : l.Apart) {parts y y'} (h : l.About parts y) (h' : l.About parts y') : y = y' := by
  obtain ⟨v, a, b⟩ := h; obtain ⟨v', a', b'⟩ := h'
  cases List.ofFn_injective (b.symm.trans b')
  exact A.cohort a a'

/-! ## Rings -/
def isBatch : Task G → Bool | .batch .. => true | _ => false
theorem isBatch_iff {t : Task G} : isBatch t = (t matches .batch ..) := by cases t <;> rfl
/-- What a start reads from the records R. -/
def holdsIn (R : List (Record G)) (i : Party G) (t : Task G) : Option (Vals × Ring G) :=
  if i ∈ t.parties then (keyIn t).elim (some (0, fun _ => none)) (R.lookup ·) else some (0, fun _ => none)
theorem holdsIn_append {R : List (Record G)} {i t y} (h : holdsIn R i t = some y) (R') : holdsIn (R ++ R') i t = some y := by
  unfold holdsIn at h ⊢
  split
  · rw [if_pos ‹_›] at h
    cases e : keyIn t with
    | none => rw [e] at h; exact h
    | some k => rw [e] at h; exact List.lookup_append.trans (by rw [show R.lookup k = some y from h]; rfl)
  · rw [if_neg ‹_›] at h; exact h
/-- The names after round 1 of a key run on the committee y with the hash cx, from the names κ before it, the answers of send and the ciphertexts taken. -/
def ringAfter (W : Wire G) (y cx : Bytes) (i : Party G) (t : Task G) (κ : Ring G) (sent cts : Party G → Ct) : Ring G :=
  fun j => let x := W.sealed y j (sent j); let n := (cx, x.2)
    if j ∈ mates i t then some (if i < j then (n, x.1, cts j) else (n, cts j, x.1)) else κ j
theorem sealed_honest (W : Wire G) (y : Bytes) {j : Party G} (h : j ∉ G.corrupt) (c : Ct) : W.sealed y j c = (c, 0) := if_neg h
theorem ringAfter_congr {W : Wire G} {y cx : Bytes} {i : Party G} {t κ} {sent sent' cts cts' : Party G → Ct} (h : ∀ j ∈ mates i t, sent j = sent' j) (h' : only (mates i t) cts = only (mates i t) cts') :
    ringAfter W y cx i t κ sent cts = ringAfter W y cx i t κ sent' cts' := funext fun j => by
  unfold ringAfter; dsimp only; split
  · rename_i m; have := congrFun h' j; simp only [only, if_pos m] at this; rw [h j m, this]
  · rfl
/-! ## Kinds -/
/-- x is the identifier or a hash of a batch (false) or of a key run (true). -/
def Kind (l : Seen G) (x : Dig) (keyRun : Bool) : Prop := ∃ t nonces, keyRun = !isBatch t ∧
  ((.inl (.rid t nonces), x) ∈ l ∨ ∃ rid first p, Chain l.heard t nonces rid first p x)
theorem Kind.mono {x b} (h : Kind l x b) (u : l ⊆ l') : Kind l' x b :=
  let ⟨t, n, e, c⟩ := h; ⟨t, n, e, c.imp (u ·) fun ⟨r, f, p, c⟩ => ⟨r, f, p, c.mono (heard_mono u)⟩⟩
theorem Kind.unique (A : l.Apart) {x b b'} (h : Kind l x b) (h' : Kind l x b') : b = b' := by
  obtain ⟨t, n, rfl, c | ⟨_, _, _, c⟩⟩ := h <;> obtain ⟨t', n', rfl, c' | ⟨_, _, _, c'⟩⟩ := h'
  · cases A.eq c c'; rfl
  · exact (c'.ne_rid A.heard (mem_heard.2 c)).elim
  · exact (c.ne_rid A.heard (mem_heard.2 c')).elim
  · rw [(c.unique A.heard c').1]
end MoulinMajority.Sealed.OnBytes.Chosen
