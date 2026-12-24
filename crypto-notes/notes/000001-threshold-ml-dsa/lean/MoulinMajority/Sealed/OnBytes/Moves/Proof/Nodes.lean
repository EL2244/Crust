import MoulinMajority.Sealed.OnBytes.Moves.Proof.Plan
import MoulinMajority.Sealed.OnBytes.Proof.Nodes
/-! # Hashes name their nodes, ciphertexts and names of keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- Where a private part was read. -/
def placeOf : Hashed G ⊕ (Party G × Source) ⊕ Handed G → Option ((Option Dig × Party G) ⊕ Party G × Task G)
  | .inl (.part _ _ u) => some (.inl (u.th, u.i)) | .inr (.inr c) => some (.inr (c.i, c.t)) | _ => none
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
theorem Seen.Apart.cts (h : l.Apart) {c c' : Handed G} {v} (a : (Sum.inr (.inr c), v) ∈ l) (b : (Sum.inr (.inr c'), v) ∈ l)
    (e : c.i = c'.i) (e' : c.t = c'.t) : c = c' := (h _ a _ b rfl).elim (fun u => Sum.inr.inj (Sum.inr.inj u)) fun ⟨_, u, _, u', n⟩ => by
  cases u; cases u'; exact (n (by rw [e, e'])).elim

/-! ## Rings -/
def isBatch : Task G → Bool | .batch .. => true | _ => false
theorem isBatch_iff {t : Task G} : isBatch t = (t matches .batch ..) := by cases t <;> rfl
/-- The names after round 1 of a key run, from the context cx, the names κ before it and the ciphertexts sent and taken. -/
def ringAfter (i : Party G) (t : Task G) (cx : Bytes) (κ : Ring G) (sent cts : Party G → Ct) : Ring G := let x : Made := ⟨cx, t.committee, target t⟩
  { κ with of := fun j => if j ∈ mates i t then some (if i < j then (x, sent j, cts j) else (x, cts j, sent j)) else κ j }
theorem ringAfter_congr {i : Party G} {t cx κ} {sent sent' cts cts' : Party G → Ct} (h : ∀ j ∈ mates i t, sent j = sent' j) (h' : only (mates i t) cts = only (mates i t) cts') :
    ringAfter i t cx κ sent cts = ringAfter i t cx κ sent' cts' := congrArg (Ring.mk · κ.new) <| funext fun j => by
  split
  · rename_i m; have := congrFun h' j; simp only [only, if_pos m] at this; rw [h j m, this]
  · rfl
theorem ringAfter_mem {i j : Party G} {t cx κ sent cts} (m : j ∈ mates i t) : ringAfter i t cx κ sent cts j =
    some (if i < j then (⟨cx, t.committee, target t⟩, sent j, cts j) else (⟨cx, t.committee, target t⟩, cts j, sent j)) := if_pos m
theorem ringAfter_not {i j : Party G} {t cx κ sent cts} (m : j ∉ mates i t) : ringAfter i t cx κ sent cts j = κ j := if_neg m
theorem mates_bare (i : Party G) (t : Task G) : mates i (bare t) = mates i t := by cases t <;> rfl
theorem Ring.ext' {κ κ' : Ring G} (h : ∀ j, κ j = κ' j) (n : κ.new = κ'.new) : κ = κ' := by
  cases κ; cases κ'; cases n; cases (funext h : _ = _); rfl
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
end MoulinMajority.Sealed.OnBytes.Moves
