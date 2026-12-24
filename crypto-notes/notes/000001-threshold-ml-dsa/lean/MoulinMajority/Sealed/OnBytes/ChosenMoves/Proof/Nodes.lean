import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinMajority.Sealed.OnBytes.Proof.Nodes
/-! # Hashes name their nodes, ciphertexts and names of keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- Where a private part was read. -/
def placeOf : Hashed G ⊕ (Party G × Source) ⊕ Handed G ⊕ Bytes × ℕ → Option ((Option Dig × Party G) ⊕ Party G × Task G)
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
theorem Seen.Apart.cohort (h : l.Apart) {y y' : Bytes × ℕ} {v} (a : (Sum.inr (.inr (.inr y)), v) ∈ l) (b : (Sum.inr (.inr (.inr y')), v) ∈ l) : y = y' :=
  (h _ a _ b rfl).elim (fun u => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj u))) fun ⟨_, e, _⟩ => nomatch e
/-- The log holds the hash of the bytes and the committee y, and the part is this hash but for two bytes. -/
def Seen.About (l : Seen G) (part : Bytes) (y : Bytes × ℕ) : Prop := ∃ v : Rear, (Sum.inr (.inr (.inr y)), widened v) ∈ l ∧ part.drop 2 = List.ofFn v
theorem Seen.About.mono {part y} (h : l.About part y) (u : l ⊆ l') : l'.About part y := let ⟨v, a, b⟩ := h; ⟨v, u a, b⟩
theorem Seen.About.unique (A : l.Apart) {part y y'} (h : l.About part y) (h' : l.About part y') : y = y' := by
  obtain ⟨v, a, b⟩ := h; obtain ⟨v', a', b'⟩ := h'
  cases List.ofFn_injective (b.symm.trans b')
  exact A.cohort a a'
/-- The parts hold the logged hashes of the bytes y of the committees of the task t. -/
def Seen.Lists (l : Seen G) (t : Task G) (parts : List Bytes) (y : Bytes × Bytes) : Prop :=
  l.About (parts.getD 3 []) (y.1, t.committee) ∧ (t matches .reshare .. → l.About (parts.getD 6 []) (y.2, target t))
theorem Seen.Lists.mono {t parts y} (h : l.Lists t parts y) (u : l ⊆ l') : l'.Lists t parts y := ⟨h.1.mono u, fun m => (h.2 m).mono u⟩
theorem listing_bare (t : Task G) (y j) : listing (bare t) y j = listing t y j := by cases t <;> rfl
theorem Seen.Lists.bare {t : Task G} {parts y} : l.Lists (bare t) parts y ↔ l.Lists t parts y := by cases t <;> rfl
theorem listing_congr {t : Task G} {y y' : Bytes × Bytes} (a : y.1 = y'.1) (b : t matches .reshare .. → y.2 = y'.2) (j) : listing t y j = listing t y' j := by
  unfold listing; split
  · cases t with
    | reshare => exact b rfl
    | _ => exact (notMem_empty _ ‹_›).elim
  · exact a
theorem Seen.Lists.unique (A : l.Apart) {t : Task G} {parts y y'} (h : l.Lists t parts y) (h' : l.Lists t parts y') (j) : listing t y j = listing t y' j :=
  listing_congr (Prod.mk.inj (h.1.unique A h'.1)).1 (fun m => (Prod.mk.inj ((h.2 m).unique A (h'.2 m))).1) j

/-! ## Rings -/
def isBatch : Task G → Bool | .batch .. => true | _ => false
theorem isBatch_iff {t : Task G} : isBatch t = (t matches .batch ..) := by cases t <;> rfl
/-- The names after round 1 of a key run on the bytes y of its committees, from the context cx, the names κ before it, the answers of send and the ciphertexts taken. -/
def ringAfter (W : Wire G) (y : Bytes × Bytes) (i : Party G) (t : Task G) (cx : Bytes) (κ : Ring G) (sent cts : Party G → Ct) : Ring G :=
  { κ with of := fun j => let z := W.sealed (listing t y j) j (sent j); let n : Made := ⟨cx, z.2, t.committee, target t⟩
      if j ∈ mates i t then some (if i < j then (n, z.1, cts j) else (n, cts j, z.1)) else κ j }
theorem sealed_honest (W : Wire G) (y : Bytes) {j : Party G} (h : j ∉ G.corrupt) (c : Ct) : W.sealed y j c = (c, 0) := if_neg h
theorem ringAfter_congr' {W : Wire G} {y y'} {i : Party G} {t cx κ} {sent sent' cts cts' : Party G → Ct} (e : ∀ j, listing t y j = listing t y' j) (h : ∀ j ∈ mates i t, sent j = sent' j)
    (h' : only (mates i t) cts = only (mates i t) cts') : ringAfter W y i t cx κ sent cts = ringAfter W y' i t cx κ sent' cts' := congrArg (Ring.mk · κ.new) <| funext fun j => by
  dsimp only; split
  · rename_i m; have := congrFun h' j; simp only [only, if_pos m] at this; rw [h j m, this, e]
  · rfl
theorem ringAfter_congr {W : Wire G} {y} {i : Party G} {t cx κ} {sent sent' cts cts' : Party G → Ct} (h : ∀ j ∈ mates i t, sent j = sent' j) (h' : only (mates i t) cts = only (mates i t) cts') :
    ringAfter W y i t cx κ sent cts = ringAfter W y i t cx κ sent' cts' := ringAfter_congr' (fun _ => rfl) h h'
theorem ringAfter_mem' {W : Wire G} {y} {i j : Party G} {t cx κ sent cts} (m : j ∈ mates i t) : ringAfter W y i t cx κ sent cts j = let z := W.sealed (listing t y j) j (sent j)
    some (if i < j then (⟨cx, z.2, t.committee, target t⟩, z.1, cts j) else (⟨cx, z.2, t.committee, target t⟩, cts j, z.1)) := if_pos m
theorem ringAfter_mem {W : Wire G} {y} {i j : Party G} {t cx κ sent cts} (m : j ∈ mates i t) (h : j ∉ G.corrupt) : ringAfter W y i t cx κ sent cts j =
    some (if i < j then (⟨cx, 0, t.committee, target t⟩, sent j, cts j) else (⟨cx, 0, t.committee, target t⟩, cts j, sent j)) := by rw [ringAfter_mem' m, sealed_honest W _ h]
theorem ringAfter_not {W : Wire G} {y} {i j : Party G} {t cx κ sent cts} (m : j ∉ mates i t) : ringAfter W y i t cx κ sent cts j = κ j := if_neg m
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
end MoulinMajority.Sealed.OnBytes.ChosenMoves
