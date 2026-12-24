import Cost.Proof.StepOption
import Rime.Counted.Proof.Protocol.Call
import Rime.Counted.Proof.Samplers.Stub
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem again_few {r : _root_.Cost.Rep α} : ∀ (i : ℕ) (l : List α) (u : Val), many r k l u →
    ∃ u' j, _root_.Cost.again (run E past) i u = pure (u', j) ∧ many r k (l.drop i) u' ∧ j ≤ i * (i.size + 6) + 1
  | 0, _, u, h => ⟨u, 1, rfl, h, by omega⟩
  | i + 1, [], _, h => by
    obtain rfl := many_nil.1 h
    refine ⟨num 0, 1 + (1 + 1 + 1) + 1 + 0 + (i + 1).size, ?_, h, by rw [Nat.succ_mul]; omega⟩
    rw [_root_.Cost.again, run_else (y := pair (num 0) (num 0)) rfl rfl]
    show Prog.bind (if num 0 = num 0 then _ else _) _ = _
    rw [if_pos rfl]; rfl
  | i + 1, y :: l, _, h => by
    obtain ⟨u, t, rfl, -, h'⟩ := h.split
    obtain ⟨u', j, g1, g2, g3⟩ := again_few i l t h'
    refine ⟨u', 1 + (Nat.size 1 + 1 + 1 + 1) + 1 + j + (i + 1).size, ?_, g2, ?_⟩
    · rw [_root_.Cost.again, run_then (x := pair u t) (y := pair (num 1) t) rfl (by simp) rfl]
      show Prog.bind (if num 1 = num 0 then _ else _root_.Cost.again _ i t) _ = _
      rw [if_neg (by simp), g1]; rfl
    · have := Nat.mul_le_mul_left i (Nat.add_le_add_right (Nat.size_le_size (Nat.le_add_right i 1)) 6)
      simp only [Nat.size_one, Nat.succ_mul i] at *; omega
instance (priority := 950) evDrop {r : _root_.Cost.Rep α} {l : List α} [h : Ev E v l (many r k) c m] [h' : Up E v n N c' m'] [u : Le N 15] :
    Ev E v (l.drop n) (many r k) (.comp (.loop past) (.pair c' c)) (m' + m + 10 * N + 3) :=
  ((h'.ev.two h).comp (m' := 10 * N + 1) fun _ ⟨_, w, e, g, g'⟩ => by
    obtain ⟨rfl, g⟩ := g; subst e
    obtain ⟨u', j, g1, g2, g3⟩ := again_few (E := E) n l w g'
    have : n.size ≤ 4 := Nat.size_le.2 (by have := u.out; omega)
    exact ⟨u', j, g1, g2, g3.trans (by nlinarith)⟩).le (by omega)
theorem length_iff (l : List α) (n : ℕ) : (l.drop n = [] ∧ (n = 0 ∨ ¬ l.drop (n - 1) = [])) ↔ l.length = n := by
  simp only [List.drop_eq_nil_iff]; omega
theorem length_made : Made 80 fun c => ∀ (α : Type) E (r : _root_.Cost.Rep α) k N (l : List α) n w u, many r k l w → upto N n u → N ≤ 15 →
    Ev E (pair w u) (l.length = n) (sized 2) c (20 * N + 70) := by
  apply Exists.intro; refine ⟨fun α E r k N l n w u g g' e => ?_, ?_⟩
  · have : Has _ l w := ⟨g⟩
    have : Has _ n u := ⟨g'⟩
    have : Le N 15 := ⟨e⟩
    have : N.size ≤ 4 := Nat.size_le.2 (by omega)
    exact (Ev.wantCode.test (length_iff l n)).le (by simp only [wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) evLength {r : _root_.Cost.Rep (Fin b → α)} {l : List (Fin b → α)} [h : Ev E v l (many r k) c m] [h' : Up E v n N c' m'] [u : Le N 15] :
    Ev E v (l.length = n) (sized 2) (.comp length_made.code (.pair c c')) (m + m' + 1 + (20 * N + 70) + 1) :=
  (h.two h'.ev).comp fun _ ⟨w, t, e, g, g'⟩ => e ▸ length_made.spec _ E r k N l n w t g g' u.out
instance (priority := 900) evParty [L : Lends E x φ] {i : Fin x.ρ.n} [h : Ev E v i (sized b) c m] : Ev E v i.val (upto 4) c m :=
  h.as fun _ g => ⟨g.1, Nat.le_of_lt_succ (i.2.trans_le (rows_of L.row).2.2.1)⟩
abbrev atParty (c c' : Code) : Code := .comp .fst (.comp (.loop past) (.pair c' c))
instance (priority := 420) evAt [L : Lends E x φ] {f : Fin x.ρ.n → α} {i : Fin x.ρ.n} {r : _root_.Cost.Rep α} [Source v f] [h : Ev E v f (listed r) c m]
    [h' : Ev E v i (sized b) c' m'] : Ev E v (f i) r (atParty c c') (m + m' + 45) := by
  have g : Ev E v (List.ofFn f) (many r 5) c m := h.as fun _ g => many_spine g (rows_of L.row).2.2.1
  have e : i.val < (List.ofFn f).length := by simp
  have := (inferInstance : Ev E v (List.ofFn f)[i.val] r (.comp .fst (.comp (.loop past) (.pair c' c))) (m' + m + 10 * 4 + 3 + 1 + 1))
  rw [List.getElem_ofFn] at this; exact this.le (by omega)
theorem listed_code [Data α] {r : _root_.Cost.Rep α} {f : Fin n → α} (h : ∀ i, r (f i) (code (f i))) : listed r f (code f) := ⟨_, code_listed f, h⟩
instance (priority := 415) evAtCode [Data α] [L : Lends E x φ] {f : Fin x.ρ.n → α} {i : Fin x.ρ.n} [Source v f] [h : Ev E v f (sized a) c m]
    [h' : Ev E v i (sized b) c' m'] : Ev E v (f i) (sized a) (atParty c c') (m + m' + 45) :=
  evAt (h := h.as fun _ g => listed_of_code g fun _ e => ⟨rfl, e⟩)

def fixed [Data α] (y : α) (s : ℕ) : Code := if (code y).size ≤ s then quote (code y) else .num 0
instance sizedFixed [Data α] {y : α} : Sized (fixed y s) (s + 1) :=
  ⟨by unfold fixed; split_ifs with h; exacts [(size_quote _).trans_le (h.trans (Nat.le_succ _)), by simp [Code.size]]⟩
theorem ev_fixed [Data α] {y : α} {r : _root_.Cost.Rep α} (h : (code y).size ≤ s) (g : r y (code y)) : Ev E v y r (fixed y s) s :=
  ⟨_, _, by rw [fixed, if_pos h]; exact run_quote .., g, h⟩
theorem many_snug [Data α] [u : Snug E α b] {l : List α} (h : l.length ≤ k) : many (sized b) k l (code l) :=
  (many_code fun y _ => ⟨rfl, u.out y⟩).le h
theorem short_size [Data α] [u : Snug E α b] {l : List α} (h : l.length ≤ k) : (code l).size ≤ k * (b + 1) + 1 :=
  (list_size l fun y _ => u.out y).trans (by gcongr)
theorem ev_lists [Data α] [L : Lends E x φ] [u : Snug E α b] {f : Fin x.ρ.n → List α} {i : Fin x.ρ.n} (h : ∀ j, (f j).length ≤ k)
    (hk : k ≤ N) (g : Ev E v i (sized a) c m) (hs : 5 * (N * (b + 1) + 2) + 1 ≤ s := by decide) :
    Ev E v (f i) (many (sized b) k) (atParty (fixed f s) c) (m + s + 45) :=
  have : Source v f := ⟨⟩
  (evAt (h := ev_fixed (((fun_size f fun j => short_size (E := E) ((h j).trans hk)).trans
    (by have := (rows_of L.row).2.2.1; gcongr)).trans hs) (listed_code fun j => many_snug (E := E) (h j)))).le (by omega)

@[irreducible] def hold (x : Caps) : ℕ := if x.ρ.t < x.ρ.n then 6 else 1
@[irreducible] def redo (x : Caps) : ℕ := if x.ρ.t < x.ρ.n then 1 else 64
theorem hold_cases (x : Caps) : x.ρ.t < x.ρ.n ∧ hold x = 6 ∧ redo x = 1 ∨ ¬ x.ρ.t < x.ρ.n ∧ hold x = 1 ∧ redo x = 64 := by
  unfold hold redo; split_ifs with h <;> simp [h]
theorem hold_le : hold x ≤ 6 := by rcases hold_cases x with h | h <;> omega
instance leHold [u : Le 6 b] : Le (hold x) b := ⟨hold_le.trans u.out⟩
instance linHold : Lin φ (hold x) 0 6 := ⟨by have := hold_le (x := x); omega⟩
instance linHoldMul [h : Lin φ e a b] : Lin φ (hold x * e) (6 * a) (6 * b) :=
  ⟨by rw [Nat.mul_assoc, ← Nat.mul_add]; exact Nat.mul_le_mul hold_le h.out⟩
theorem short_filter (h : x.ρ ∈ Rime.rows) (i : Party x.G) {p : Party x.G → Bool} (g : ¬ p i) : ((List.finRange x.ρ.n).filter p).length ≤ 4 := by
  have : ((List.finRange x.ρ.n).filter p).length < (List.finRange x.ρ.n).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨i, List.mem_finRange i, g⟩
  have := (rows_of h).2.2.1; rw [List.length_finRange] at *; omega
theorem above_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (above i).length ≤ 4 := short_filter h i (by simp)
theorem below_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (below i).length ≤ 4 := short_filter h i (by simp)
theorem others_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (others i).length ≤ 4 := short_filter h i (by simp)
theorem held_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (held i).length ≤ hold x := by
  have u : ((held i).map Subtype.val).toFinset ⊆ powersetCard (x.ρ.t - 1) (univ.erase i) := fun S hS => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS)
    have : i ∉ C.1 := by simpa using (List.mem_filter.1 hC).2
    exact mem_powersetCard.2 ⟨fun j hj => mem_erase.2 ⟨fun e => this (e ▸ hj), mem_univ j⟩, C.2⟩
  have := card_le_card u
  have d : (held i).Nodup := (nodup_sets (n := x.ρ.n) (k := x.ρ.t - 1)).filter _
  rw [List.toFinset_card_of_nodup (d.map Subtype.val_injective), List.length_map,
    card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  refine this.trans ?_
  unfold hold
  exact (by decide : ∀ ρ ∈ Rime.rows, (ρ.n - 1).choose (ρ.t - 1) ≤ if ρ.t < ρ.n then 6 else 1) _ h
theorem led_hold (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (dealtBy i).length ≤ hold x :=
  (List.Sublist.length_le (List.monotone_filter_right _ fun C g => by
    have g : dealer C = some i := by simpa using g
    simpa using List.find?_some g)).trans (held_le h i)
theorem sent_le (h : x.ρ ∈ Rime.rows) (i j : Party x.G) : (sent i j).length ≤ hold x := (List.length_filter_le ..).trans (led_hold h i)

section
variable [L : Lends E x φ] {i j : Party x.G}
instance evParties : Ev E v (parties x.G) (many (sized 4) 5) (fixed (parties x.G) 26) 26 :=
  have : (parties x.G).length ≤ 5 := List.length_finRange.trans_le (rows_of L.row).2.2.1
  ev_fixed (short_size (E := E) this) (many_snug (E := E) this)
variable [h : Ev E v i (sized a) c m]
instance evAbove : Ev E v (above i) (many (sized 4) 4) (atParty (fixed (above (G := x.G)) 111) c) (m + 111 + 45) := ev_lists (above_le L.row) le_rfl h
instance evBelow : Ev E v (below i) (many (sized 4) 4) (atParty (fixed (below (G := x.G)) 111) c) (m + 111 + 45) := ev_lists (below_le L.row) le_rfl h
instance evOthers : Ev E v (others i) (many (sized 4) 4) (atParty (fixed (others (G := x.G)) 111) c) (m + 111 + 45) :=
  ev_lists (others_le L.row) le_rfl h
instance evLed : Ev E v (dealtBy i) (many (sized 6) (hold x)) (atParty (fixed (dealtBy (G := x.G)) 221) c) (m + 221 + 45) := ev_lists (led_hold L.row) hold_le h
instance evHeld : Ev E v (held i) (many (sized 6) (hold x)) (atParty (fixed (held (G := x.G)) 221) c) (m + 221 + 45) :=
  ev_lists (held_le L.row) hold_le h
instance evSent [h' : Ev E v j (sized b) c' m'] : Ev E v (sent i j) (many (sized 6) (hold x))
    (atParty (atParty (fixed (sent (G := x.G)) 1111) c) c') (1111 + m + 45 + m' + 45) :=
  have : Source v (sent (G := x.G)) := ⟨⟩
  have n5 := (rows_of L.row).2.2.1
  evAt (h := evAt (h := ev_fixed ((fun_size (b := 221) _ fun i => (fun_size _ fun j => short_size (E := E) ((sent_le L.row i j).trans hold_le)).trans
    (by change x.ρ.n * _ + 1 ≤ _; omega)).trans (by change x.ρ.n * _ + 1 ≤ _; omega))
    (listed_code fun i => listed_code fun j => many_snug (E := E) (sent_le L.row i j))))
include L h in
theorem ev_numbers {f : Party x.G → ℕ} (hf : ∀ j, f j ≤ N) (hN : N < 2 ^ 15 := by decide) :
    Ev E v (f i) (upto N) (atParty (fixed f 86) c) (86 + m + 45) :=
  have : Source v f := ⟨⟩
  have n5 := (rows_of L.row).2.2.1
  evAt (h := ev_fixed ((fun_size (b := 16) f fun j => Nat.succ_le_succ (Nat.size_le.2 ((hf j).trans_lt hN))).trans
    (by change x.ρ.n * _ + 1 ≤ _; omega)) (listed_code fun j => ⟨rfl, hf j⟩))
instance (priority := 1100) evAboveLen : Ev E v (above i).length (upto 4) (atParty (fixed (fun j : Party x.G => (above j).length) 86) c) (86 + m + 45) :=
  ev_numbers (f := fun j => (above j).length) (above_le L.row)
instance (priority := 1100) evLedLen : Ev E v (dealtBy i).length (upto 6) (atParty (fixed (fun j : Party x.G => (dealtBy j).length) 86) c) (86 + m + 45) :=
  ev_numbers (f := fun j => (dealtBy j).length) fun j => (led_hold L.row j).trans hold_le
theorem secret_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : secretLength i ≤ 11 := by
  have := (held_le h i).trans hold_le; have := (rows_of h).2.2.1; change 1 + (x.ρ.n - 1) + _ ≤ _; omega
instance evSecret : Ev E v (32 * secretLength i) (upto 352) (atParty (fixed (fun j : Party x.G => 32 * secretLength j) 86) c) (86 + m + 45) :=
  ev_numbers (f := fun j => 32 * secretLength j) fun j => by have := secret_le L.row j; omega
end

instance evIdxOf {d : PLift (BEq α)} {l : List α} {y : α} {r} [h : Ev E v (l.findIdx fun z => @BEq.beq α d.down z y) r c m] :
    Ev E v (@List.idxOf α d.down y l) r c m := h
instance evLead [L : Lends E x φ] {C : PieceSet x.G} [h : Ev E v ((List.finRange x.ρ.n).find? fun j => decide (j ∉ C.1)) (maybe (sized a)) c m] :
    Ev E v (dealer C) (maybe (sized 4)) c m := h.as fun _ g => by
  change maybe _ (dealer C) _ at g
  exact maybe_mono (fun j _ u => ⟨u.1, u.1 ▸ Snug.out (E := E) j⟩) _ _ g
end Rime.Counted.Protocol
