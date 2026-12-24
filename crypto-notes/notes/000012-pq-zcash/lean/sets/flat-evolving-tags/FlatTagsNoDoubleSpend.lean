import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! No double spend for flat evolving tags (Theorem 1 with the pruning of Lemma 6), with unit and pair tiles, on one chain.
Tiles are sets, a note is its key, and each accepted statement has a witness. -/
namespace FlatEvolvingTags

/-- E is the length of an epoch, lag is Λ, K the clock's offset, tau k y the tag of key k for epoch y. fin t is the height
that the validator holds final when it applies block t. -/
structure Sys (Key Tag : Type) where
  E : Nat
  lag : Nat
  K : Nat
  hE : 0 < E
  tau : Key → Nat → Tag
  fin : Nat → Nat
  fin_le : ∀ t, fin t ≤ t - 1

/-- A spend or a checkpoint names its key. A checkpoint emits the pointer C. -/
inductive Mode (Key : Type)
  | spend (k : Key)
  | ckpt (k : Key) (C : Nat)
  | dummy

/-- h is the anchor, x the expiry, and g y the value shown for epoch y (only x - 1 and x are used). -/
structure Slot (Key Tag : Type) where
  h : Nat
  x : Nat
  g : Nat → Tag
  mode : Mode Key

inductive Ev (Key Tag : Type)
  | slot (s : Slot Key Tag)
  | note (k : Key)
  | nop

/-- The events of a chain in order, each with the height of its block. -/
structure Led (Key Tag : Type) where
  ev : Nat → Ev Key Tag
  time : Nat → Nat
  mono : ∀ i j, i ≤ j → time i ≤ time j

variable {Key Tag : Type} (S : Sys Key Tag) (L : Led Key Tag)
def e (t : Nat) := S.K + t / S.E
def U (t : Nat) := S.K + (t - S.lag) / S.E
/-- the first block after which U > y, for y ≥ K: st(y + 1) + Λ -/
def cut (y : Nat) := (y + 1 - S.K) * S.E + S.lag
/-- the validator still holds Set_y, or Log_i, when it applies block t -/
def holdsSet (y t : Nat) : Prop := e S (S.fin t) < y + 2
def holdsLog (i t : Nat) : Prop := U S (S.fin t) < 2 * i + 2
def filed (j y : Nat) (g : Tag) : Prop := ∃ s, L.ev j = .slot s ∧ e S (L.time j) = y ∧ s.g y = g
def logged (j i : Nat) (g : Tag) : Prop := ∃ s, L.ev j = .slot s ∧ s.x / 2 = i ∧ s.g (2 * i) = g
/-- Set_y as event n finds it -/
def inSet (n y : Nat) (g : Tag) : Prop := holdsSet S y (L.time n) ∧ ∃ j < n, filed S L j y g
/-- C5: a tile is built from what the validator holds at that block -/
def inUnit (y : Nat) (g : Tag) : Prop := holdsSet S y (cut S y) ∧ ∃ j, L.time j ≤ cut S y ∧ filed S L j y g
def inPair (i : Nat) (g : Tag) : Prop := holdsLog S i (cut S (2 * i + 1)) ∧ ∃ j, L.time j ≤ cut S (2 * i + 1) ∧ logged L j i g

/-- n reads under key k, of tiles below the frontier u, move a pointer from A to Z. Pointers count half epochs. -/
inductive Reads (u : Nat) (k : Key) (A : Nat) : Nat → Nat → Prop
  | start : Reads u k A 0 A
  | unit {n Z} (y) : Reads u k A n Z → 2 * y ≤ Z → y < u → ¬ inUnit S L y (S.tau k y) → Reads u k A (n + 1) (2 * y + 2)
  | pair {n Z} (i) : Reads u k A n Z → 4 * i ≤ Z + 1 → 2 * i + 1 < u → ¬ inPair S L i (S.tau k (2 * i)) →
      Reads u k A (n + 1) (4 * i + 3)
/-- C3: a catch-up chain whose last port is ψ(A, C). The first proof imports nothing, and each later one its predecessor's port. -/
inductive Port (u : Nat) (k : Key) (A : Nat) : Nat → Prop
  | first {n Z C} : Reads S L u k A n Z → C ≤ Z → Port u k A C
  | next {n B Z C} : Port u k A B → Reads S L u k B n Z → C ≤ Z → Port u k A C
/-- Rule 2: the note's leaf, or a checkpoint's, is in the note tree after block h. -/
def Source (h : Nat) (k : Key) (Z : Nat) : Prop :=
  (∃ j, L.ev j = .note k ∧ L.time j ≤ h ∧ Z = 2 * e S (L.time j)) ∨ ∃ j s, L.ev j = .slot s ∧ s.mode = .ckpt k Z ∧ L.time j ≤ h
/-- Rules 2 to 4 for a slot in block t with anchor h: the final pointer is Z. -/
def Walk (t h : Nat) (k : Key) (Z : Nat) : Prop := ∃ Z0 Z1 n, Source S L h k Z0 ∧
  (Z1 = Z0 ∨ ∃ A ≤ Z0, Port S L (U S (t - 1)) k A Z1) ∧ Reads S L (U S h) k Z1 n Z
/-- C1, C4 and rule 5 -/
def okSlot (n : Nat) (s : Slot Key Tag) : Prop :=
  (s.h < L.time n ∧ U S s.h + 1 = s.x ∧ e S (L.time n) ≤ s.x) ∧
  (∀ y, U S s.h ≤ y → y ≤ e S (L.time n) → ¬ inSet S L n y (s.g y)) ∧
  match s.mode with
  | .spend k => (∃ Z, Walk S L (L.time n) s.h k Z ∧ 2 * U S s.h ≤ Z) ∧ s.g (s.x - 1) = S.tau k (s.x - 1) ∧ s.g s.x = S.tau k s.x
  | .ckpt k C => ∃ Z, Walk S L (L.time n) s.h k Z ∧ C ≤ Z
  | .dummy => True
/-- Every slot passes, and a key belongs to one leaf (Lemma 5(a)). -/
structure Valid : Prop where
  slot : ∀ n s, L.ev n = .slot s → okSlot S L n s
  leaf : ∀ i j k, L.ev i = .note k → L.ev j = .note k → i = j
def Spends (n : Nat) (k : Key) : Prop := ∃ s, L.ev n = .slot s ∧ s.mode = .spend k

/-! Lemma 1 -/
theorem e_mono {a b} (h : a ≤ b) : e S a ≤ e S b := Nat.add_le_add_left (Nat.div_le_div_right h) _
theorem U_mono {a b} (h : a ≤ b) : U S a ≤ U S b := Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
theorem U_le_e (t) : U S t ≤ e S t := Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
theorem K_le_e (t) : S.K ≤ e S t := Nat.le_add_right ..
theorem K_le_U (t) : S.K ≤ U S t := Nat.le_add_right ..
theorem cut_spec {y} (hy : S.K ≤ y) (t) : y < U S t ↔ cut S y ≤ t := by
  unfold U cut
  have : 0 < (y + 1 - S.K) * S.E := Nat.mul_pos (by omega) S.hE
  rw [show y < S.K + (t - S.lag) / S.E ↔ y + 1 - S.K ≤ (t - S.lag) / S.E by omega, Nat.le_div_iff_mul_le S.hE]; omega
theorem le_cut {t y} (h : e S t ≤ y) : t ≤ cut S y := by
  have := (cut_spec S ((K_le_e S t).trans h) t).not.1 (by have := U_le_e S t; omega); omega

/-! Lemma 6 on one chain: what the rules search or build from is still held. -/
theorem holds_search {t y} (h : e S t ≤ y + 1) : holdsSet S y t := by
  have := e_mono S (show S.fin t ≤ t by have := S.fin_le t; omega); unfold holdsSet; omega
theorem holds_unit (hl : S.lag ≤ S.E) {y} (hy : S.K ≤ y) : holdsSet S y (cut S y) := by
  have a := e_mono S (S.fin_le (cut S y))
  have : (cut S y - 1) / S.E < y + 2 - S.K := by
    have := S.hE
    rw [Nat.div_lt_iff_lt_mul S.hE, show y + 2 - S.K = y + 1 - S.K + 1 by omega, Nat.add_mul]; unfold cut; omega
  unfold holdsSet; unfold e at a ⊢; omega
theorem holds_pair {i} (hi : S.K ≤ 2 * i + 1) : holdsLog S i (cut S (2 * i + 1)) := by
  have := S.fin_le (cut S (2 * i + 1))
  have p : 0 < (2 * i + 1 + 1 - S.K) * S.E := Nat.mul_pos (by omega) S.hE
  have := (cut_spec S hi (S.fin (cut S (2 * i + 1)))).not.2 (by unfold cut at *; omega)
  unfold holdsLog; omega

/-- No spend under key k has its position e(t) + x in [A, Z). -/
def Clear (k : Key) (A Z : Nat) : Prop := ∀ j s, L.ev j = .slot s → s.mode = .spend k → e S (L.time j) + s.x < A ∨ Z ≤ e S (L.time j) + s.x

variable {S L}
theorem spend_facts (hv : Valid S L) {j s k} (hs : L.ev j = .slot s) (hm : s.mode = .spend k) :
    e S (L.time j) ≤ s.x ∧ s.x ≤ e S (L.time j) + 1 ∧ S.K + 1 ≤ s.x ∧ ∀ y, s.x ≤ y + 1 → y ≤ s.x → s.g y = S.tau k y := by
  obtain ⟨⟨a, b, c⟩, -, d⟩ := hv.slot j s hs
  rw [hm] at d
  have := U_le_e S s.h; have := e_mono S a.le
  refine ⟨c, by omega, by have := K_le_U S s.h; omega, fun y p q => ?_⟩
  obtain rfl | rfl : y = s.x - 1 ∨ y = s.x := by omega
  exacts [d.2.1, d.2.2]

/-- Lemmas 2 and 5(d, g): reads pass no position of a spend. -/
theorem reads_clear (hl : S.lag ≤ S.E) (hv : Valid S L) {u k A B n Z} (r : Reads S L u k B n Z) (c : Clear S L k A B) :
    Clear S L k A Z := by
  induction r with
  | start => exact c
  | unit y _ h1 _ h3 ih =>
    intro j s hs hm
    obtain ⟨a, b, -, d⟩ := spend_facts hv hs hm
    by_contra z
    have := ih j s hs hm
    have ey : e S (L.time j) = y := by omega
    exact h3 ⟨holds_unit S hl (ey ▸ K_le_e S _), j, le_cut S ey.le, s, hs, ey, d y (by omega) (by omega)⟩
  | pair i _ h1 _ h3 ih =>
    intro j s hs hm
    obtain ⟨a, b, k1, d⟩ := spend_facts hv hs hm
    by_contra z
    have := ih j s hs hm
    exact h3 ⟨holds_pair S (by omega), j, le_cut S (by omega), s, hs, by omega, d _ (by omega) (by omega)⟩
/-- Lemma 5(e) -/
theorem port_clear (hl : S.lag ≤ S.E) (hv : Valid S L) {u k A C} (p : Port S L u k A C) : Clear S L k A C := by
  induction p with
  | first r h => exact fun j s a b => (reads_clear hl hv r (fun _ _ _ _ => by omega) j s a b).imp_right h.trans
  | next _ r h ih => exact fun j s a b => (reads_clear hl hv r ih j s a b).imp_right h.trans
/-- Lemma 5(c, f): a walk starts from a note in the tree at its anchor, and passes no spend of it. -/
theorem walk_clear (hl : S.lag ≤ S.E) (hv : Valid S L) {k} : ∀ h t Z, Walk S L t h k Z →
    ∃ i, L.ev i = .note k ∧ L.time i ≤ h ∧ Clear S L k (2 * e S (L.time i)) Z := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  rintro t Z ⟨Z0, Z1, n, src, prt, r⟩
  obtain ⟨i, a, b, c⟩ : ∃ i, L.ev i = .note k ∧ L.time i ≤ h ∧ Clear S L k (2 * e S (L.time i)) Z0 := by
    rcases src with ⟨i, a, b, rfl⟩ | ⟨j, s, a, m, b⟩
    · exact ⟨i, a, b, fun _ _ _ _ => by omega⟩
    · obtain ⟨⟨p, -⟩, -, d⟩ := hv.slot j s a
      rw [m] at d
      obtain ⟨Z', w, q⟩ := d
      obtain ⟨i, x, y, z⟩ := ih s.h (by omega) _ _ w
      exact ⟨i, x, by omega, fun j s a b => (z j s a b).imp_right q.trans⟩
  refine ⟨i, a, b, reads_clear hl hv r ?_⟩
  rcases prt with rfl | ⟨A, hA, p⟩
  · exact c
  · intro j s x y
    have := c j s x y; have := port_clear hl hv p j s x y; omega

/-- Only created notes are spent. -/
theorem spent_created (hl : S.lag ≤ S.E) (hv : Valid S L) {n k} (h : Spends L n k) : ∃ i, L.ev i = .note k ∧ L.time i < L.time n := by
  obtain ⟨s, hs, hm⟩ := h
  obtain ⟨⟨a, -⟩, -, d⟩ := hv.slot n s hs
  rw [hm] at d
  obtain ⟨⟨Z, w, -⟩, -⟩ := d
  obtain ⟨i, x, y, -⟩ := walk_clear hl hv _ _ _ w
  exact ⟨i, x, by omega⟩

/-- No double spend, for the validator that prunes, with unit tiles, pair tiles or both. -/
theorem nds (hl : S.lag ≤ S.E) (hv : Valid S L) {i j k} (h1 : Spends L i k) (h2 : Spends L j k) : i = j := by
  wlog hij : i < j generalizing i j
  · by_cases h : j < i
    · exact (this h2 h1 h).symm
    · omega
  exfalso
  obtain ⟨n1, c1, t1⟩ := spent_created hl hv h1
  obtain ⟨s1, hs1, hm1⟩ := h1
  obtain ⟨s, hs, hm⟩ := h2
  obtain ⟨a1, b1, -, d1⟩ := spend_facts hv hs1 hm1
  obtain ⟨a2, b2, -, d2⟩ := spend_facts hv hs hm
  obtain ⟨⟨-, b, -⟩, w, d⟩ := hv.slot j s hs
  rw [hm] at d
  obtain ⟨⟨Z, wk, hz⟩, -⟩ := d
  obtain ⟨n, c, -, cl⟩ := walk_clear hl hv _ _ _ wk
  obtain rfl := hv.leaf _ _ _ c c1
  have := cl i s1 hs1 hm1
  have := e_mono S t1.le
  have := e_mono S (L.mono i j hij.le)
  refine w (e S (L.time i)) (by omega) this ⟨holds_search S (by omega), i, hij, s1, hs1, rfl, ?_⟩
  rw [d1 _ (by omega) a1, d2 _ (by omega) (by omega)]

/-! The counts of Theorem 2, for a note whose tags are in no tile below the frontier. -/
/-- From pointer Z, unit reads reach the start of epoch Z / 2 + r in r reads. -/
theorem unit_reads {u k Z} (H : ∀ y < u, ¬ inUnit S L y (S.tau k y)) : ∀ r, Z / 2 + (r + 1) ≤ u → Reads S L u k Z (r + 1) (2 * (Z / 2 + (r + 1)))
  | 0, h => .unit (Z / 2) .start (by omega) (by omega) (H _ (by omega))
  | r+1, h => .unit (Z / 2 + (r + 1)) (unit_reads H r (by omega)) le_rfl (by omega) (H _ (by omega))
theorem pair_run {u k Z} (H : ∀ i, 2 * i + 1 < u → ¬ inPair S L i (S.tau k (2 * i))) : ∀ r, 2 * ((Z + 1) / 4 + r) + 1 < u →
    Reads S L u k Z (r + 1) (4 * ((Z + 1) / 4 + r) + 3)
  | 0, h => .pair ((Z + 1) / 4) .start (by omega) h (H _ h)
  | r+1, h => .pair ((Z + 1) / 4 + (r + 1)) (pair_run H r (by omega)) (by omega) h (H _ h)
/-- Part (c): if K ≥ 2 and r = f - Z / 2 > K, at most (r - K + 3) / 2 pair reads below f reach position 2(f - K). -/
theorem pair_reads {f k Z K} (H : ∀ i, 2 * i + 1 < f → ¬ inPair S L i (S.tau k (2 * i))) (hK : 2 ≤ K) (hr : Z / 2 + K < f) :
    ∃ n Z', Reads S L f k Z n Z' ∧ 2 * (f - K) ≤ Z' ∧ 2 * n ≤ f - Z / 2 - K + 3 :=
  ⟨_, _, pair_run H (2 * (f - K) / 4 - (Z + 1) / 4) (by omega), by omega, by omega⟩

/-! The arithmetic of Lemma 7. A version with anchor h has expiry U h + 1 and shows the epochs U h and U h + 1. -/
variable (S)
def shows (h y : Nat) : Prop := y = U S h ∨ y = U S h + 1
/-- an(v) -/
def an (γ a v : Nat) : Nat := (v - a) / γ * γ
theorem an_mono (γ a) {v w} (h : v ≤ w) : an γ a v ≤ an γ a w := Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
/-- (a) An epoch looked up at tip v under W2 is not shown by a version handed out at a tip of at least v - δ. -/
theorem lookup_not_shown {γ a δ v v' y} (w2 : y < U S (an γ a (v - δ))) (t1 : v - δ ≤ v') : ¬ shows S (an γ a v') y := by
  have := U_mono S (an_mono γ a t1); unfold shows; omega
/-- (b) Once W3 allows a lookup at tip v, every block that can accept the version lies below v - a - Λ. -/
theorem expired_at_lookup {γ a v h t} (w3 : U S h + 1 < U S (an γ a v)) (c1 : e S t ≤ U S h + 1) : t < v - a - S.lag := by
  have p : an γ a v ≤ v - a := Nat.div_mul_le_self _ _
  have q := U_mono S p
  by_contra z
  have : (v - a - S.lag) / S.E ≤ t / S.E := Nat.div_le_div_right (by omega)
  unfold U e at *; omega
/-- (c) Two versions show a common epoch exactly if their expiries differ by at most one. -/
theorem share_iff (h h') : (∃ y, shows S h y ∧ shows S h' y) ↔ U S h ≤ U S h' + 1 ∧ U S h' ≤ U S h + 1 :=
  ⟨fun ⟨_, a, b⟩ => by unfold shows at *; omega, fun a => ⟨max (U S h) (U S h'), by unfold shows; omega, by unfold shows; omega⟩⟩
/-- (d) The least anchor that W3 allows next is h' = cut x = st(x + 1) + Λ, and E < h' - h ≤ 2E. -/
theorem heal_gap {h} (hd : S.lag ≤ h) : (∀ h', U S h + 1 < U S h' ↔ cut S (U S h + 1) ≤ h') ∧
    h + S.E < cut S (U S h + 1) ∧ cut S (U S h + 1) ≤ h + 2 * S.E := by
  refine ⟨cut_spec S ((K_le_U S h).trans (Nat.le_succ _)), ?_⟩
  have a := Nat.div_add_mod (h - S.lag) S.E
  have b := Nat.mod_lt (h - S.lag) S.hE
  unfold cut U
  generalize (h - S.lag) / S.E = q at *
  rw [show S.K + q + 1 + 1 - S.K = q + 2 by omega, Nat.add_mul, Nat.mul_comm]; omega
/-- (e) A version handed out at a tip of at most v + δ expires by e(v) + 1. -/
theorem restore_bound {γ a δ v v'} (hδ : δ ≤ S.lag + a) (t1 : v' ≤ v + δ) : U S (an γ a v') + 1 ≤ e S v + 1 := by
  have p : an γ a v' ≤ v' - a := Nat.div_mul_le_self _ _
  have : (an γ a v' - S.lag) / S.E ≤ v / S.E := Nat.div_le_div_right (by omega)
  unfold U e; omega

/-! Chains at the default parameters, E = 4096, K = 3 and φ = 128, with tags (key, epoch). -/
def dflt (lag : Nat) : Sys Nat (Nat × Nat) := ⟨4096, lag, 3, by omega, fun k y => (k, y), (· - 128), fun _ => by omega⟩
def sl (h x k : Nat) (m : Mode Nat) : Ev Nat (Nat × Nat) := .slot ⟨h, x, fun y => (k, y), m⟩
/-- Notes 7 and 8 are made in epoch 3, and 8 is spent there. Note 7 gets a checkpoint after a unit read, and is spent in
epoch 10 through a catch-up chain of two pair reads and then three unit reads. -/
def L0 : Led Nat (Nat × Nat) :=
  ⟨fun n => match n with
    | 0 => .note 7 | 1 => .note 8 | 2 => sl 8 4 8 (.spend 8) | 3 => sl 5120 5 100 (.ckpt 7 8) | 4 => sl 29696 11 7 (.spend 7) | _ => .nop,
   fun n => if n < 2 then 5 else if n = 2 then 20 else if n = 3 then 5130 else 30000, fun i j h => by split_ifs <;> omega⟩
theorem witness : Valid (dflt 1024) L0 ∧ Spends L0 2 8 ∧ Spends L0 4 7 := by
  have ev : ∀ j s, L0.ev j = .slot s → (j = 2 ∧ s = ⟨8, 4, fun y => (8, y), .spend 8⟩) ∨ (j = 3 ∧ s = ⟨5120, 5, fun y => (100, y), .ckpt 7 8⟩) ∨
      (j = 4 ∧ s = ⟨29696, 11, fun y => (7, y), .spend 7⟩) := fun j s h =>
    match j, h with
    | 2, h => .inl ⟨rfl, (Ev.slot.inj h).symm⟩ | 3, h => .inr (.inl ⟨rfl, (Ev.slot.inj h).symm⟩) | 4, h => .inr (.inr ⟨rfl, (Ev.slot.inj h).symm⟩)
  have nu : ∀ y < 10, ¬ inUnit (dflt 1024) L0 y (7, y) := by
    rintro y hy ⟨-, j, -, s, h, a, b⟩
    rcases ev j s h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases b
    · cases b
    · exact absurd a (by show 10 ≠ y; omega)
  have np : ∀ i < 5, ¬ inPair (dflt 1024) L0 i (7, 2 * i) := by
    rintro y hy ⟨-, j, -, s, h, a, b⟩
    rcases ev j s h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases b
    · cases b
    · exact absurd a (by show 5 ≠ y; omega)
  refine ⟨⟨fun n s h => ?_, fun i j k a b => ?_⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  · have w : ∀ y, ¬ inSet (dflt 1024) L0 n y (s.g y) := by
      rintro y ⟨-, j, hj, s', h', -, b⟩
      rcases ev j s' h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ev n s h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | omega | cases b
    rcases ev n s h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by decide, fun y _ _ => w y, ?_⟩
    · exact ⟨⟨6, ⟨6, 6, 0, .inl ⟨1, rfl, by decide, rfl⟩, .inl rfl, .start⟩, by decide⟩, rfl, rfl⟩
    · exact ⟨8, ⟨6, 6, 1, .inl ⟨0, rfl, by decide, rfl⟩, .inl rfl, .unit 3 .start le_rfl (by decide) (nu 3 (by omega))⟩, le_rfl⟩
    · refine ⟨⟨20, ⟨8, 15, 3, .inr ⟨3, _, rfl, rfl, by decide⟩, .inr ⟨8, le_rfl,
        .next (.first (.pair 2 .start (by omega) (by decide) (np 2 (by omega))) le_rfl)
          (.pair 3 .start (by omega) (by decide) (np 3 (by omega))) le_rfl⟩, ?_⟩, by decide⟩, rfl, rfl⟩
      exact .unit 9 (.unit 8 (.unit 7 .start (by omega) (by decide) (nu 7 (by omega))) le_rfl (by decide) (nu 8 (by omega))) le_rfl
        (by decide) (nu 9 (by omega))
  · have nt : ∀ j k, L0.ev j = .note k → j + 7 = k := fun j k h =>
      match j, h with
      | 0, h => Ev.note.inj h | 1, h => Ev.note.inj h
      | 2, h | 3, h | 4, h | _ + 5, h => nomatch h
    have := nt i k a; have := nt j k b; omega
/-- With Λ = 4,224 the set of epoch 3 is gone when its tile is built, and a note is spent twice. -/
def L1 : Led Nat (Nat × Nat) :=
  ⟨fun n => match n with | 0 => .note 7 | 1 => sl 8 4 7 (.spend 7) | 2 => sl 8320 5 7 (.spend 7) | _ => .nop,
   fun n => if n = 0 then 5 else if n = 1 then 20 else 8330, fun i j h => by split_ifs <;> omega⟩
theorem lag_bound_needed : Valid (dflt 4224) L1 ∧ Spends L1 1 7 ∧ Spends L1 2 7 := by
  have ev : ∀ j s, L1.ev j = .slot s → (j = 1 ∧ s = ⟨8, 4, fun y => (7, y), .spend 7⟩) ∨ (j = 2 ∧ s = ⟨8320, 5, fun y => (7, y), .spend 7⟩) :=
    fun j s h => match j, h with
    | 1, h => .inl ⟨rfl, (Ev.slot.inj h).symm⟩ | 2, h => .inr ⟨rfl, (Ev.slot.inj h).symm⟩
  refine ⟨⟨fun n s h => ?_, fun i j k a b => ?_⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  · rcases ev n s h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by decide, ?_, ?_⟩
    · rintro y - - ⟨-, j, hj, s', h', -⟩; have := ev j s' h'; omega
    · exact ⟨⟨6, ⟨6, 6, 0, .inl ⟨0, rfl, by decide, rfl⟩, .inl rfl, .start⟩, by decide⟩, rfl, rfl⟩
    · rintro y hy - ⟨-, j, hj, s', h', a, -⟩
      obtain rfl : j = 1 := by have := ev j s' h'; omega
      have hy : 4 ≤ y := hy
      exact absurd a (by show 3 ≠ y; omega)
    · exact ⟨⟨8, ⟨6, 6, 1, .inl ⟨0, rfl, by decide, rfl⟩, .inl rfl,
        .unit 3 .start le_rfl (by decide) fun z => absurd z.1 (by unfold holdsSet; decide)⟩, by decide⟩, rfl, rfl⟩
  · have nt : ∀ j k, L1.ev j = .note k → j = 0 := fun j k h => match j, h with | 0, _ => rfl | 1, h | 2, h | _ + 3, h => nomatch h
    rw [nt i k a, nt j k b]
#print axioms nds
#print axioms spent_created
#print axioms unit_reads
#print axioms pair_reads
#print axioms lookup_not_shown
#print axioms expired_at_lookup
#print axioms share_iff
#print axioms heal_gap
#print axioms restore_bound
#print axioms witness
#print axioms lag_bound_needed
end FlatEvolvingTags
