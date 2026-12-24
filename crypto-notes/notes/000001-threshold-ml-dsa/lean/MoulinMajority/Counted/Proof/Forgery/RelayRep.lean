import MoulinMajority.Counted.Proof.Forgery.Plan
import MoulinMajority.Counted.Proof.Programs.BackStub
import MoulinMajority.Counted.Proof.Programs.RelayRep
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Forgery (Since Tab flagged)
variable {G : Setup} {E : Library} {v w w₀ : Val} {c c' c'' : Code} {b j n m m' m'' κ : ℕ} {t t' : Shelf G}

def Grown (κ b n : ℕ) (w₀ w : Val) : Prop := w.fst.nat.size ≤ 310 ∧ (n < 2 ^ 310 → Forgery.Tab κ b n w ∧ Since κ w₀ w)
theorem Grown.mono {b' n'} (h : Grown κ b n w₀ w) (e : b ≤ b') (e' : n ≤ n') : Grown κ b' n' w₀ w := ⟨h.1, fun l =>
  have ⟨⟨⟨m, p, q⟩, L, C, S⟩, S'⟩ := h.2 (e'.trans_lt l)
  ⟨⟨⟨m, p.trans e', q⟩, L, fun k => have ⟨i, x, y⟩ := C k; ⟨i, x, y.trans e⟩, S⟩, S'⟩⟩
theorem since_put {k x : Val} (h : Since κ w₀ w) (l : k.size ≤ κ) : Since κ w₀ (pair (num (w.fst.nat + 1)) (w.snd.put k.path x)) := by
  obtain ⟨p, K, q, r, s⟩ := h
  refine ⟨Nat.le_succ_of_le p, insert k K, (Finset.card_insert_le ..).trans ?_, fun y e => ?_, fun y e => ?_⟩
  · change _ ≤ w.fst.nat + 1 - _; omega
  · rcases Finset.mem_insert.1 e with rfl | e; exacts [l, r y e]
  · rw [Finset.mem_insert, not_or] at e
    change _ = (w.snd.put k.path x).get _
    rw [get_put, if_neg e.1]; exact s y e.2
def wrote (w k x : Val) : Val := pair (num ((w.fst.nat + 1) % 2 ^ 310)) (w.snd.put k.path x)
theorem Grown.put {k : Val} {i : ℕ} (h : Grown κ b n w₀ w) (l : k.size ≤ κ) (z : i ≠ 0) (l' : i.size ≤ b) :
    Grown κ b (n + 1) w₀ (wrote w k (num i)) := by
  refine ⟨Nat.size_le.2 (Nat.mod_lt _ (by positivity)), fun e => ?_⟩
  obtain ⟨⟨⟨m, p, q⟩, L, C, S⟩, S'⟩ := h.2 (by omega)
  have : w.fst.nat = m := by rw [q]; rfl
  rw [wrote, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨⟨_, by omega, rfl⟩, L.put k fun e => z (num.inj e), fun y => ?_, since_put S l⟩, since_put S' l⟩
  change ∃ x, (w.snd.put k.path (num i)).get _ = _ ∧ _
  rw [get_put]; split_ifs; exacts [⟨i, rfl, l'⟩, C y]
abbrev writeCode : Code := .pair (ap .low (ap .add (.comp .fst .fst) (.num 1)) (.num 310)) (ap .put (.comp .snd .fst) .snd)
theorem ev_write {k x : Val} (h : w.fst.nat.size ≤ 310) (l : k.size ≤ κ) :
    Ev E (pair w (pair k x)) () (fun _ u => u = wrote w k x) writeCode (2 * κ + 700) := by
  have : (w.fst.nat + 1).size ≤ 311 := Nat.size_le.2 (by have := Nat.size_le.1 h; omega)
  have : Nat.size 310 = 9 := by decide +kernel
  exact ⟨_, _, rfl, rfl, by simp only [Val.fst, Val.snd, Val.nat, Nat.size_one] at *; omega⟩

structure Past where (n : ℕ) (names streams : Val)
def Past.next (a : Past) : Past := { a with n := a.n + 1 }
instance : Preorder Past where
  le a a' := a.n ≤ a'.n ∧ a'.names = a.names ∧ a'.streams = a.streams
  le_refl _ := ⟨le_rfl, rfl, rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem Past.le_next (a : Past) : a ≤ a.next := ⟨Nat.le_succ _, rfl, rfl⟩
variable {a : Past}
def Short (x : Key) : Prop := x.2.1.length ≤ 24 ∧ x.2.2.length ≤ 3100
def names (a : Past) (j : ℕ) : _root_.Cost.Rep (Bytes → Option ℕ) := fun f u => Grown 520 j.size a.n a.names u ∧
  (∀ y, u.snd.get (code y).path = (f y).elim (num 0) fun c => num (c + 1)) ∧ ∀ y d, f y = some d → d < j
def streams (a : Past) (n : ℕ) : _root_.Cost.Rep (Key → Option Stream) := fun f u => Grown 25600 (2 ^ 28 + 1) n a.streams u ∧
  ∀ x, u.snd.get (code x).path = flagged (f x) ∧ (f x ≠ none → Short x)
def field (a : Past) (j : ℕ) : ℕ → _root_.Cost.Rep (Shelf G)
  | 0 => fun _ => backTabs .mk | 1 => fun t => table (sized 514) t.seeds | 2 => fun t => upto j t.ncts
  | 3 => fun t => table (maybe hid) t.cts | 4 => fun t => upto j t.nkems | 5 => fun t => upto j t.npairs
  | 6 => fun t => upto j t.nnames | 7 => fun t => table (maybe secret) t.kems | 8 => fun t => table (maybe secret) t.pairs
  | 9 => fun t u => table (maybe secret) t.names u ∧ ∀ i c, t.names i = some (.inl c) → c < j
  | 10 => fun t => table (sized 2) t.edges | 11 => fun t u => table (maybe hid) t.made u ∧ ∀ x c, t.made x = some c → c < j
  | 12 => fun t => table (sized 2) t.tagged | 13 => fun t => table (maybe (sized 514)) t.shown
  | 14 => fun t => table (maybe drawn) t.told | 15 => fun t => names a j t.named | 16 => fun t => streams a t.count t.held | _ => any
def shelf (a : Past) (j n : ℕ) : _root_.Cost.Rep (Shelf G) := fun t w => namedAt a.n t.named w.fst.fst ∧ heldAt t.count t.held w.fst.snd ∧ t.count ≤ n ∧
  j ≤ 2 ^ 290 ∧ ∀ i, field a j i t (w.snd.get (num i).path)
theorem field_mono {a' j' i u} (h : field a j i t u) (e₀ : a ≤ a') (e : j ≤ j') : field a' j' i t u := by
  unfold field at *; split at h
  case h_16 => exact ⟨e₀.2.1 ▸ h.1.mono (Nat.size_le_size e) e₀.1, h.2.1, fun y d g => (h.2.2 y d g).trans_le e⟩
  case h_17 => exact ⟨e₀.2.2 ▸ h.1, h.2⟩
  all_goals first | exact ⟨h.1, h.2.trans e⟩ | exact ⟨h.1, fun y d g => (h.2 y d g).trans_le e⟩ | exact h
theorem shelf.mono {a' j' n'} (h : shelf a j n t w) (e₁ : a ≤ a') (e₂ : j ≤ j') (e₃ : n ≤ n') (l : j' ≤ 2 ^ 290) : shelf a' j' n' t w :=
  ⟨⟨h.1.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ e₁.1)), h.1.2⟩, h.2.1, h.2.2.1.trans e₃, l, fun i => field_mono (h.2.2.2.2 i) e₁ e₂⟩
theorem shelf.counts (h : shelf a j n t w) : t.ncts ≤ j ∧ t.nkems ≤ j ∧ t.npairs ≤ j ∧ t.nnames ≤ j :=
  ⟨(h.2.2.2.2 2).2, (h.2.2.2.2 4).2, (h.2.2.2.2 5).2, (h.2.2.2.2 6).2⟩
theorem shelf.name (h : shelf a j n t w) {i d : ℕ} (e : (t.names i).getD (.inr []) = .inl d) : d < j := by
  cases o : t.names i <;> rw [o] at e <;> cases e
  exact (h.2.2.2.2 9).2 i d o
theorem shelf.made (h : shelf a j n t w) (l : t.nnames < j) (x) : (t.made x).getD t.nnames < j := by
  cases o : t.made x; exacts [l, (h.2.2.2.2 11).2 x _ o]
theorem below_update {X Y : Type} [DecidableEq X] {f : X → Option Y} {P : Y → Prop} {x : X} {y : Y} (h : ∀ x y, f x = some y → P y) (g : P y) (x' y')
    (e : update f x (some y) x' = some y') : P y' := by
  rw [update_apply] at e; split_ifs at e
  exacts [Option.some.inj e ▸ g, h _ _ e]

theorem ev_field (i : ℕ) (h : Ev E v t (shelf a j n) c m) (l : i < 2 ^ 4 := by decide) :
    Ev E v t (fun t u => field a j i t u ∧ j ≤ 2 ^ 290) (getCode i c) (m + 18 + 1) := h.comp fun w g =>
  ⟨_, _, rfl, ⟨g.2.2.2.2 i, g.2.2.2.1⟩, by have := Nat.size_le.2 l; simp only [Val.size, Val.snd]; omega⟩
theorem ev_counted (h : Ev E v t (shelf a j n) c m) : Ev E v t.held (streams a t.count) (getCode 16 c) (m + 24 + 1) := h.comp fun w g =>
  ⟨_, _, rfl, g.2.2.2.2 16, by have : Nat.size 16 = 5 := by decide +kernel
                               simp only [Val.size, Val.snd]; omega⟩
section
variable [h : Ev E v t (shelf a j n) c m]
include h in
theorem ev_back : Ev E v BackTabs.mk backTabs (getCode 0 c) (m + 18 + 1) := (ev_field 0 h).as fun _ g => g.1
instance : Ev E v t.seeds (table (sized 514)) (getCode 1 c) (m + 18 + 1) := (ev_field 1 h).as fun _ g => g.1
instance : Ev E v t.ncts hid (getCode 2 c) (m + 18 + 1) := (ev_field 2 h).as fun _ g => hid_of g.1 g.2
instance : Ev E v t.cts (table (maybe hid)) (getCode 3 c) (m + 18 + 1) := (ev_field 3 h).as fun _ g => g.1
instance : Ev E v t.nkems hid (getCode 4 c) (m + 18 + 1) := (ev_field 4 h).as fun _ g => hid_of g.1 g.2
instance : Ev E v t.npairs hid (getCode 5 c) (m + 18 + 1) := (ev_field 5 h).as fun _ g => hid_of g.1 g.2
instance : Ev E v t.nnames hid (getCode 6 c) (m + 18 + 1) := (ev_field 6 h).as fun _ g => hid_of g.1 g.2
instance : Ev E v t.kems (table (maybe secret)) (getCode 7 c) (m + 18 + 1) := (ev_field 7 h).as fun _ g => g.1
instance : Ev E v t.pairs (table (maybe secret)) (getCode 8 c) (m + 18 + 1) := (ev_field 8 h).as fun _ g => g.1
instance : Ev E v t.names (table (maybe secret)) (getCode 9 c) (m + 18 + 1) := (ev_field 9 h).as fun _ g => g.1.1
instance : Ev E v t.edges (table (sized 2)) (getCode 10 c) (m + 18 + 1) := (ev_field 10 h).as fun _ g => g.1
instance : Ev E v t.made (table (maybe hid)) (getCode 11 c) (m + 18 + 1) := (ev_field 11 h).as fun _ g => g.1.1
instance : Ev E v t.tagged (table (sized 2)) (getCode 12 c) (m + 18 + 1) := (ev_field 12 h).as fun _ g => g.1
instance : Ev E v t.shown (table (maybe (sized 514))) (getCode 13 c) (m + 18 + 1) := (ev_field 13 h).as fun _ g => g.1
instance : Ev E v t.told (table (maybe drawn)) (getCode 14 c) (m + 18 + 1) := (ev_field 14 h).as fun _ g => g.1
end
def Apart (i : ℕ) (t t' : Shelf G) : Prop :=
  t'.named = t.named ∧ t'.held = t.held ∧ t'.count = t.count ∧ ∀ a j i', i' ≠ i → field a j i' t' = field a j i' t
theorem ev_set (i : ℕ) (h : Ev E v t (shelf a j n) c m) (h' : Ev E v t' (field a j i) c' m') (l : i < 2 ^ 4 := by decide)
    (e : Apart i t t' := by refine ⟨rfl, rfl, rfl, fun _ _ _ n => ?_⟩; unfold field; split <;> first | rfl | exact absurd rfl n) :
    Ev E v t' (shelf a j n) (setCode i c c') (m + m' + 1 + 28 + 1) := by
  refine Ev.comp (e' := t') (r' := shelf a j n) (m' := 28) (h.two h') ?_
  rintro _ ⟨u, u', rfl, g, g'⟩
  refine ⟨pair u.fst (u.snd.put (num i).path u'), _, rfl, ⟨e.1 ▸ g.1, e.2.1 ▸ e.2.2.1 ▸ g.2.1, e.2.2.1 ▸ g.2.2.1, g.2.2.2.1, fun i' => ?_⟩, ?_⟩
  · change field a j i' t' ((u.snd.put _ _).get _)
    rw [get_put]; split_ifs with q
    · cases q; exact g'
    · rw [e.2.2.2 a j i' fun q' => q (congrArg num q')]; exact g.2.2.2.2 i'
  · have := Nat.size_le.2 l; simp only [Val.size, Val.snd, Val.fst]; omega
section
variable {e : ℕ ⊕ Bytes} (h : Ev E v t (shelf a j n) c m) (h' : Ev E v e secret c' m')
include h h'
theorem ev_kem (l : t.nkems < j) : Ev E v (t.kem e) (shelf a j n)
    (setCode 4 (setCode 7 c (ap .put (getCode 7 c) (.pair (getCode 4 c) (.pair (.num 1) c')))) (ap .add (getCode 4 c) (.num 1)))
    (4 * m + m' + 1100) :=
  (ev_set 4 (t' := t.kem e) (ev_set 7 (t' := { t with kems := update t.kems t.nkems (some e) }) h
    ((inferInstance : Ev E v (update t.kems t.nkems (some e)) _ _ _).as fun _ => id))
    ((ev_next inferInstance l).as fun _ => id)).le (by omega)
theorem ev_pair (l : t.npairs < j) : Ev E v (t.pair e) (shelf a j n)
    (setCode 5 (setCode 8 c (ap .put (getCode 8 c) (.pair (getCode 5 c) (.pair (.num 1) c')))) (ap .add (getCode 5 c) (.num 1)))
    (4 * m + m' + 1100) :=
  (ev_set 5 (t' := t.pair e) (ev_set 8 (t' := { t with pairs := update t.pairs t.npairs (some e) }) h
    ((inferInstance : Ev E v (update t.pairs t.npairs (some e)) _ _ _).as fun _ => id))
    ((ev_next inferInstance l).as fun _ => id)).le (by omega)
theorem ev_name (l : t.nnames < j) (l' : ∀ d, e = .inl d → d < j) : Ev E v (t.name e) (shelf a j n)
    (setCode 6 (setCode 9 c (ap .put (getCode 9 c) (.pair (getCode 6 c) (.pair (.num 1) c')))) (ap .add (getCode 6 c) (.num 1)))
    (4 * m + m' + 1100) :=
  have ⟨_, _, _, g, _⟩ := h.out
  (ev_set 6 (t' := t.name e) (ev_set 9 (t' := { t with names := update t.names t.nnames (some e) }) h
    ((inferInstance : Ev E v (update t.names t.nnames (some e)) _ _ _).as fun _ p => ⟨p, fun i d q =>
      below_update (x := t.nnames) (P := fun e : ℕ ⊕ Bytes => ∀ d, e = .inl d → d < j) (fun i _ o d q => (g.2.2.2.2 9).2 i d (q ▸ o)) l' i _ q d rfl⟩))
    ((ev_next inferInstance l).as fun _ => id)).le (by omega)
end
theorem ev_tell {x : Place} {d : Drawn} (h : Ev E v t (shelf a j n) c m) (h' : Ev E v x (sized b) c' m') (h'' : Ev E v d drawn c'' m'') :
    Ev E v (t.tell x d) (shelf a j n) (setCode 14 c (ap .put (getCode 14 c) (.pair c' (.pair (.num 1) c''))))
      (2 * m + m' + m'' + 2 * b + 60) :=
  (ev_set 14 (t' := t.tell x d) h ((inferInstance : Ev E v (update t.told x (some d)) _ _ _).as fun _ => id)).le (by omega)

instance (priority := 1100) {y : Bytes} [h : Ev E v t (shelf a j n) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (t.named y) (maybe (sized 301)) (.comp namedCode (.pair c c')) (m + m' + 1 + (2 * b + 330) + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ ev_named g.1 g'
instance (priority := 1100) {x : Key} [h : Ev E v t (shelf a j n) c m] [h' : Ev E v x (sized b) c' m'] :
    Ev E v (t.held x) (maybe stream) (.comp heldCode (.pair c c')) (m + m' + 1 + (2 * b + 20) + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ ev_held g.2.1 g'
end MoulinMajority.Counted.Programs.Relay.Whole
