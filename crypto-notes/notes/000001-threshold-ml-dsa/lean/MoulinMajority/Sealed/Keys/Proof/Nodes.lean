import MoulinMajority.Sealed.Keys.Proof.Plan
import MoulinMajority.Sealed.Proof.Nodes
/-! # Hashes name their nodes, ciphertexts and names of keys -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup}

def Seen.Apart (l : Seen G) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1 = b.1
/-- The log without the hashes of ciphertexts, on which Chain, At, Parts and Lane of Sealed/Proof/Nodes are read. -/
def Seen.heard (l : Seen G) : Heard G := l.filterMap fun
  | (.inl x, v) => some (.inl x, v) | (.inr (.inl x), v) => some (.inr x, v) | _ => none
variable {l l' : Seen G}
theorem Mid.Apart.seen {s : Mid G} (h : s.Apart) : s.seen.Apart := h.1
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
  rintro ⟨x | x, v⟩ a ⟨y | y, w⟩ b e <;> simp only [mem_heard, mem_heard'] at a b <;> cases h _ a _ b e <;> rfl
theorem Seen.Apart.eq (h : l.Apart) {x y : Hashed G} {v} (a : (Sum.inl x, v) ∈ l) (b : (Sum.inl y, v) ∈ l) : x = y := Sum.inl.inj (h _ a _ b rfl)
theorem Seen.Apart.source (h : l.Apart) {i j : Party G} {s s' : Source} {v} (a : (Sum.inr (.inl (i, s)), v) ∈ l) (b : (Sum.inr (.inl (j, s')), v) ∈ l) :
    i = j ∧ s = s' := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h _ a _ b rfl)))
theorem Seen.Apart.cts (h : l.Apart) {c c' : Party G → Ct} {v} (a : (Sum.inr (.inr c), v) ∈ l) (b : (Sum.inr (.inr c'), v) ∈ l) : c = c' :=
  Sum.inr.inj (Sum.inr.inj (h _ a _ b rfl))

/-! ## Rings -/
def isBatch : Task G → Bool | .batch .. => true | _ => false
theorem isBatch_iff {t : Task G} : isBatch t = (t matches .batch ..) := by cases t <;> rfl
/-- What a start reads from the records R. -/
def holdsIn (R : List (Record G)) (i : Party G) (t : Task G) : Option (Vals × Ring G) := Desk.holds i { records := R } t
theorem holds_eq (d : Desk G) (i t) : d.holds i t = holdsIn d.records i t := rfl
theorem holdsIn_append {R : List (Record G)} {i t y} (h : holdsIn R i t = some y) (R') : holdsIn (R ++ R') i t = some y := by
  unfold holdsIn Desk.holds at h ⊢
  split
  · rw [if_pos ‹_›] at h
    cases e : keyIn t with
    | none => rw [e] at h; exact h
    | some k => rw [e] at h; exact List.lookup_append.trans (by rw [show R.lookup k = some y from h]; rfl)
  · rw [if_neg ‹_›] at h; exact h
/-- The names after round 1 of a key run, from the names κ before it and the ciphertexts sent and taken. -/
def ringAfter (i : Party G) (t : Task G) (κ : Ring G) (sent cts : Party G → Ct) : Ring G :=
  fun j => if j ∈ mates i t then some (if i < j then (t, sent j, cts j) else (t, cts j, sent j)) else κ j
theorem ringAfter_congr {i : Party G} {t κ} {sent sent' cts cts' : Party G → Ct} (h : ∀ j ∈ mates i t, sent j = sent' j) (h' : only (mates i t) cts = only (mates i t) cts') :
    ringAfter i t κ sent cts = ringAfter i t κ sent' cts' := funext fun j => by
  unfold ringAfter; split
  · rename_i m; have := congrFun h' j; simp only [only, if_pos m] at this; rw [h j m, this]
  · rfl
/-- κ holds the names of party i at a node with these nonces and this first list, where ct gives the ciphertexts of each draw. -/
def Ringed (l : Seen G) (ct : Source → Party G → Ct) (R : List (Record G)) (i : Party G) (t : Task G) (nonces list₁ : Party G → Dig) (κ : Ring G) : Prop :=
  ∃ y, holdsIn R i t = some y ∧ (isBatch t ∧ κ = y.2 ∨ ¬ isBatch t ∧ ∃ u cts, (.inr (.inl (i, u)), nonces i) ∈ l ∧
    (.inr (.inr (only (mates i t) cts)), list₁ i) ∈ l ∧ κ = ringAfter i t y.2 (ct u) cts)
variable {ct : Source → Party G → Ct} {R : List (Record G)} {i : Party G} {t : Task G} {nonces list₁ : Party G → Dig} {κ κ' : Ring G}
theorem Ringed.mono (h : Ringed l ct R i t nonces list₁ κ) (u : l ⊆ l') (R') : Ringed l' ct (R ++ R') i t nonces list₁ κ := by
  obtain ⟨y, a, b⟩ := h
  exact ⟨y, holdsIn_append a R', b.imp_right fun ⟨c, s, k, x, y, z⟩ => ⟨c, s, k, u x, u y, z⟩⟩
/-- A node fixes the names of each party's keys. -/
theorem Ringed.unique (A : l.Apart) (h : Ringed l ct R i t nonces list₁ κ) (h' : Ringed l ct R i t nonces list₁ κ') : κ = κ' := by
  obtain ⟨y, a, b⟩ := h; obtain ⟨y', a', b'⟩ := h'
  cases a.symm.trans a'
  obtain ⟨c, rfl⟩ | ⟨c, s, k, x, w, rfl⟩ := b <;> obtain ⟨c', rfl⟩ | ⟨c', s', k', x', w', rfl⟩ := b'
  · rfl
  · exact (c' c).elim
  · exact (c c').elim
  · obtain ⟨-, rfl⟩ := A.source x x'
    exact ringAfter_congr (fun _ _ => rfl) (A.cts w w')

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
end MoulinMajority.Sealed.Keys
