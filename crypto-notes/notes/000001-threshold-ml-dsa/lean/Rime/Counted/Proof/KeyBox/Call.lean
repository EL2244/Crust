import Rime.Counted.Proof.KeyBox.Base
open Cost Rime.Counted.Kem Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w : Val} {α β : Type} {a b f n n' s : ℕ} {c c' : Code}

abbrev askAt (t : ℕ) (c : Code) : Code := .comp .ask (.pair (.num t) c)
def CellOk : Cell x.G → Prop | .own _ y | .both _ _ y => UseFits y | .dealt _ _ _ l => l.length ≤ 10 | _ => True
theorem ex_cell (t : ℕ) {k : Cell x.G} [Cost.Data β] {y : β} {r : Cost.Rep k.Ans} (h : Ev E v y (sized s) c n) (l : (code y).size ≤ b)
    (hr : ∀ a, r a (code a)) (hf : cellFee φ k ≤ f := by exact le_rfl) (ok : CellOk k := by trivial) (e : code k = pair (num t) (code y) := by rfl)
    (hb : b ≤ 2 ^ 14 + 2 ^ 13 := by decide) (ht : t < 2 ^ 5 := by decide) :
    Cost.Ex E δ (lowPort θ φ) v (Keygen.cell k) r (askAt 1 (.pair (.num t) c)) (n + b + f + 30) := by
  have := Nat.size_le.2 ht
  have z : (code k).size ≤ b + 7 := by rw [e]; simp only [Val.size]; omega
  refine (Safe.asked (s := b + 10) (f := f) (J := lowPort θ φ) (x := .inr k) ((h.tag t (y := ()) (r' := fun _ u => u = code k) fun u g => g.1 ▸ e.symm).tag 1
    (y := ()) (r' := fun _ u => u = pair (num 1) (code k)) fun u g => g ▸ rfl) fun u g => g ▸ ⟨⟨rfl, by omega, ?_⟩, ?_, hf⟩).mono
    (fun a w g => g ▸ hr a) (by simp only [Nat.size_one]; omega)
  · cases k <;> exact ok
  · simp only [Val.size, Nat.size_one]; omega
theorem ex_base {z : Ora x.T} {y : β} {r : Cost.Rep β} (h : Ev E v y r c n) (H : ∀ w, r y w → oraCall θ φ z w ∧ w.size ≤ b) :
    Cost.Ex E δ (lowPort θ φ) v (base z) exact (askAt 0 c) (n + b + oraFee θ φ z + 5) :=
  (Safe.asked (s := b + 2) (f := oraFee θ φ z) (J := lowPort θ φ) (x := .inl z) (h.tag 0 (y := ()) (r' := fun _ w => ∃ u, w = pair (num 0) u ∧ r y u)
    fun u g => ⟨u, rfl, g⟩) fun _ ⟨u, e, g⟩ => e ▸ ⟨⟨u, rfl, (H u g).1⟩, by have := (H u g).2; simp only [Val.size, Nat.size_zero]; omega, le_rfl⟩).mono
    (fun _ _ => id) (by simp only [Nat.size_zero]; omega)
theorem ex_point (t : ℕ) {p : Point x.G} [Cost.Data β] {y : β} {r : Cost.Rep p.Ans} (h : Ev E v y (sized s) c n) (l : (code y).size ≤ b)
    (hr : ∀ a, r a (code a)) (few : Few 10 (.h p : Ora x.T) := by trivial) (hf : (if Heavy (.h p : Ora x.T) then φ.big else φ.call) = f := by rfl)
    (e : code p = pair (num t) (code y) := by rfl) (e' : back θ (.h p) = .h p ∧ ∀ q, p ≠ .description q := by exact ⟨rfl, nofun⟩)
    (hb : b ≤ 2 ^ 21 := by decide) (ht : t < 2 ^ 5 := by decide) :
    Cost.Ex E δ (lowPort θ φ) v (base (.h p)) r (askAt 0 (.pair (.num 0) (.pair (.num t) c))) (n + b + f + φ.bit * (b + 9) + 30) := by
  have := Nat.size_le.2 ht
  have z : (code (.h p : Ora x.T)).size ≤ b + 9 := by
    change (pair (num 0) (code p)).size ≤ _; rw [e]; simp only [Val.size, Nat.size_zero]; omega
  refine (ex_base (b := b + 9) ((h.tag t (y := ()) (r' := fun _ u => u = code p) fun u g => g.1 ▸ e.symm).tag 0
    (y := ()) (r' := fun _ u => u = code (.h p : Ora x.T)) fun u g => g ▸ rfl) fun u g => g ▸ ⟨⟨e'.1.symm ▸ ⟨rfl, by omega⟩,
      fun q e => absurd (Ora.h.inj e) (e'.2 q), few⟩, z⟩).mono (fun a w g => g ▸ hr a) ?_
  have := Nat.mul_le_mul_left φ.bit z
  simp only [oraFee, hf, e'.1, Nat.size_zero]; omega
theorem size_pair [Cost.Data α] [Cost.Data β] {y : α} {z : β} (h : (code y).size ≤ a) (h' : (code z).size ≤ b) : (code (y, z)).size ≤ a + b + 1 :=
  Nat.succ_le_succ (Nat.add_le_add h h')
theorem two [Cost.Data α] [Cost.Data β] {y : α} {z : β} (h : Ev E v y (sized a) c n) (h' : Ev E v z (sized b) c' n') :
    Ev E v (y, z) (sized (a + b + 1)) (.pair c c') (n + n' + 1) := codePair
theorem _root_.Cost.Ev.size [Cost.Data α] {y : α} (h : Ev E v y (sized a) c n) : (code y).size ≤ a := let ⟨_, _, _, e, _⟩ := h.out; e.1 ▸ e.2
instance [Kem.Fair x] {j : Party x.G} : Cost.Small (Fin (dealtBy j).length → Rime.Wide) 384021 := ⟨fun y =>
  (Cost.Met.fun_size y fun i => Small.out (b := 38401) _).trans (by have := led_le j; omega)⟩
theorem use_size (u : Use) (h : UseFits u) : (code u).size ≤ 560 := by
  have t (k : ℕ) (l : Dig) (e : k < 2 ^ 4 := by decide) : (code (k, l)).size ≤ 560 :=
    (size_pair (below_size e) (Small.out l)).trans (by decide)
  cases u
  case id k l => exact (size_pair (below_size (b := 1) (by decide)) (size_pair (below_size h) (Small.out l))).trans (by decide)
  case mask k l => exact (size_pair (below_size (b := 1) (by decide)) (size_pair (below_size h) (Small.out l))).trans (by decide)
  case tag => exact h.elim
  all_goals exact t _ _

theorem sizes : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧
    Nat.size 7 = 3 ∧ Nat.size 8 = 4 ∧ Nat.size 9 = 4 ∧ Nat.size 10 = 4 ∧ Nat.size 11 = 4 ∧ Nat.size 13 = 4 ∧ Nat.size 15 = 4 ∧
    Nat.size 32 = 6 ∧ Nat.size 48 = 6 ∧ Nat.size 64 = 7 ∧ Nat.size 480 = 9 := by decide +kernel
class Coded [Cost.Data α] (r : Cost.Rep α) (b : outParam ℕ) (c : outParam Code) (n : outParam ℕ) : Prop where out : Encodes r b c n
instance [Cost.Data α] {r : Cost.Rep α} [h : Encodes r b c n] : Coded r b c n := ⟨h⟩
instance [F : Kem.Fair x] [Cost.Data α] {r : Cost.Rep α} [t : Encodes (many r 5) b c n] : Coded (table r : Cost.Rep (Party x.G → α)) b
    (.comp c (.comp (upToBy .snd (.num 0) storeRound) (.pair .id (cst 3 x.ρ.n)))) (n + 400) := ⟨⟨fun E z =>
  have : Fact (x.ρ ∈ Rime.rows) := ⟨F.row⟩
  ((ev_id z.ok).written (hn := upParties)).le (by simp only [sizes]; omega)⟩⟩
theorem written [Cost.Data α] {y : α} {r : Cost.Rep α} (h : Ev E v y r c n) [t : Coded r b c' n'] : Ev E v y (sized b) (.comp c' c) (n + n' + 1) := h.encoded (s := t.out)

variable [L : Lends E x φ] {m : ℕ} {i j : Party x.G} {V d : Dig} {k : Key}
abbrev cellCode (t : ℕ) (c : Code) : Code := askAt 1 (.pair (.num t) c)
instance {y : SeedUse} [h : Ev E v i (sized a) c n] [h' : Ev E v y (sized (2 ^ 14)) c' n'] : Cost.Ex (α := no_index (y.Ans x.G)) E δ (lowPort θ φ) v (call (Sum.inr (Cell.seed i y))) exact
    (cellCode 0 (.pair c c')) (n + n' + 1 + 16400 + 40 * φ.cell + 30) := have := rowed E
  ex_cell 0 (two h h') ((size_pair (Small.out i) h'.size).trans (by decide)) fun _ => rfl
instance {y : DrawName x.G} [h : Ev E v (m, V) (sized a) c n] [h' : Ev E v y (sized b) c' n'] [u : Cost.Le a 816] [u' : Cost.Le b (2 ^ 14)] : Cost.Ex (α := no_index y.Ans) E δ (lowPort θ φ) v (call (Sum.inr (Cell.draw m V y))) exact
    (cellCode 1 (.comp (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (.pair c c'))) (n + n' + 1 + 9 + 1 + 17300 + 40 * φ.cell + 30) :=
  have l : (code (m, V, y)).size ≤ 17300 := by have := h.size.trans u.out; have := h'.size.trans u'.out; simp only [code, Val.size] at *; omega
  ex_cell 1 ((h.two h').comp (e' := (m, V, y)) (r' := sized 17300) (c' := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) fun _ ⟨_, _, e, p, q⟩ => by
    obtain ⟨rfl, -⟩ := p; obtain ⟨rfl, -⟩ := q; subst e; exact ⟨_, _, rfl, ⟨rfl, l⟩, le_rfl⟩) l fun _ => rfl
instance {y : Deal x.G} [h : Ev E v m cnt c n] [h' : Ev E v y (sized b) c' n'] [u : Cost.Le b 530] : Cost.Ex (α := no_index y.Ans) E δ (lowPort θ φ) v (call (Sum.inr (Cell.deal m y))) exact
    (cellCode 2 (.pair c c')) (n + n' + 1 + 832 + 40 * φ.cell + 30) := ex_cell 2 (two h h') (size_pair h.size (h'.size.trans u.out)) fun _ => rfl
instance [h : Ev E v m cnt c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.kem m))) dig (cellCode 3 c) (n + 301 + 40 * φ.cell + 30) :=
  ex_cell 3 h h.size fun _ => tight rfl
instance [h : Ev E v (i, j) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.enc i j))) key (cellCode 4 c) (n + 9 + 40 * φ.cell + 30) :=
  have := rowed E; ex_cell 4 h (Small.out _) fun _ => tight rfl
instance [h : Ev E v i (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.root i))) key (cellCode 5 c) (n + 4 + 40 * φ.cell + 30) :=
  have := rowed E; ex_cell 5 h (Small.out _) fun _ => tight rfl
instance : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.si))) (sized 386) (cellCode 6 (.num 0)) (1 + 1 + 40 * φ.cell + 30) :=
  ex_cell 6 (y := ()) inferInstance le_rfl fun _ => tight rfl
instance : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.coin))) key (cellCode 7 (.num 0)) (1 + 1 + 40 * φ.cell + 30) :=
  ex_cell 7 (y := ()) inferInstance le_rfl fun _ => tight rfl
instance [h : Ev E v i (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.rootKey i))) (both key key) (cellCode 8 c) (n + 4 + 40 * φ.cell + 30) :=
  have := rowed E; ex_cell 8 h (Small.out _) fun _ => ⟨tight rfl, tight rfl⟩
instance {ct : B 1568} {e : Party x.G} [h : Ev E v (i, j, V, number e, ct) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.pair i j V (number e) ct))) dig
    (cellCode 9 c) (n + 13100 + 40 * φ.cell + 30) := have := rowed E; have := parties_le (x := x)
  ex_cell 9 h ((size_pair (Small.out i) (size_pair (Small.out j) (size_pair (Small.out V) (size_pair (below_size (b := 3)
    (by have : e.val < x.ρ.n := e.2; unfold number; omega)) (Small.out ct))))).trans (by decide)) fun _ => tight rfl
instance [h : Ev E v d (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.coinDig d))) dig (cellCode 10 c) (n + 514 + (φ.call + φ.bit * 2 ^ 12) + 30) :=
  ex_cell 10 h (Small.out _) fun _ => tight rfl
instance {y r d k} [h : Ev E v V (sized a) c n] [h' : Ev E v y r c' n'] [Coded r b d k] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.rho V y))) (both key dig)
    (cellCode 11 (.pair c (.comp d c'))) (n + (n' + k + 1) + 1 + 1811 + (φ.call + φ.bit * 2 ^ 12) + 30) :=
  have := rowed E; ex_cell 11 (two h (written h')) (Small.out _) fun _ => ⟨tight rfl, tight rfl⟩
instance {l} [h : Ev E v m cnt c n] [h' : Ev E v (d, j, l) (both dig (both (sized a) (many key 10))) c' n'] :
    Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.dealt m d j l))) dig (cellCode 14 (.pair c (.comp (.pair .fst (.pair (.comp .fst .snd) (.comp .snd .snd))) c')))
           (n + (n' + 9 + 1) + 1 + 3500 + (φ.call + φ.bit * 2 ^ 12) + 30) := have := rowed E
  have A : Ev E v (d, j, l) (fun y u => sized 3111 y u ∧ l.length ≤ 10) _ _ := h'.comp fun u g => have q := code_of_many g.2.2; have := g.2.2.1
    ⟨_, _, rfl, ⟨⟨by rw [g.1.1, g.2.1.1, q.1]; rfl, by
      have := g.1.2; have := (tight g.2.1.1).2; have := q.2; simp only [Val.size] at *; omega⟩, this⟩, le_rfl⟩
  have B : Ev E v (d, j, l) (sized 3111) _ _ := A.as fun _ g => g.1
  ex_cell 14 (two h B) ((size_pair h.size B.size).trans (by decide)) (fun _ => tight rfl) le_rfl (let ⟨_, _, _, g, _⟩ := A.out; g.2)
instance [h : Ev E v m cnt c n] [h' : Ev E v d (sized a) c' n'] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.pieceKey m d))) key (cellCode 15 (.pair c c'))
    (n + n' + 1 + 816 + (φ.call + φ.bit * 2 ^ 12) + 30) := ex_cell 15 (two h h') (size_pair h.size (Small.out d)) fun _ => tight rfl
theorem ev_use {u : Use} {r} (h : Ev E v u r c n) [e : Cost.Sub r use] : Ev E v u (sized 560) c n ∧ UseFits u :=
  ⟨h.as fun _ g => ⟨(e.out _ _ g).1, (e.out _ _ g).1 ▸ use_size u (e.out _ _ g).2⟩, let ⟨_, _, _, g, _⟩ := h.out; (e.out _ _ g).2⟩
instance {u : Use} {r} [h : Ev E v i (sized a) c n] [h' : Ev E v u r c' n'] [Cost.Sub r use] [e : Reads u b] : Cost.Ex (α := no_index u.Ans) E δ (lowPort θ φ) v (call (Sum.inr (Cell.own i u))) exact
    (cellCode 16 (.pair c c')) (n + n' + 1 + 565 + b * φ.cell + 30) := have := rowed E
  ex_cell 16 (two h (ev_use h').1) (size_pair (Small.out i) (ev_use h').1.size) (fun _ => rfl) (Nat.mul_le_mul_right _ e.out) (ev_use h').2
instance {u : Use} {r c'' n''} [h : Ev E v i (sized a) c n] [h'' : Ev E v j (sized s) c'' n''] [h' : Ev E v u r c' n'] [Cost.Sub r use] [e : Reads u b] :
    Cost.Ex (α := no_index u.Ans) E δ (lowPort θ φ) v (call (Sum.inr (Cell.both i j u))) exact (cellCode 17 (.pair c (.pair c'' c'))) (n + (n'' + n' + 1) + 1 + 570 + b * φ.cell + 30) :=
  have := rowed E
  ex_cell 17 (two h (two h'' (ev_use h').1)) (size_pair (Small.out i) (size_pair (Small.out j) (ev_use h').1.size)) (fun _ => rfl)
    (Nat.mul_le_mul_right _ e.out) (ev_use h').2
instance {y z r r' d k d' k'} [h : Ev E v y r c n] [Coded r a d k] [h' : Ev E v z r' c' n'] [Coded r' b d' k'] :
    Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.toss y z))) (both key dig) (cellCode 18 (.pair (.comp d c) (.comp d' c')))
           (n + k + 1 + (n' + k' + 1) + 1 + 3873 + (φ.call + φ.bit * 2 ^ 12) + 30) :=
  have := rowed E; ex_cell 18 (two (written h) (written h')) (Small.out _) fun _ => ⟨tight rfl, tight rfl⟩
instance [h : Ev E v (V, j, d) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.pad V j d))) (sized 384021) (cellCode 19 c) (n + 1034 + φ.big + 30) :=
  have := rowed E; ex_cell 19 h (Small.out _) fun _ => tight rfl
instance [h : Ev E v (V, j) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.image V j))) (both dig (sized 384021)) (cellCode 20 c) (n + 519 + φ.big + 30) :=
  have := rowed E; ex_cell 20 h (Small.out _) fun _ => ⟨tight rfl, tight rfl⟩

abbrev pointCode (t : ℕ) (c : Code) : Code := askAt 0 (.pair (.num 0) (.pair (.num t) c))
instance {ct : B 1568} [h : Ev E v (k, V, number i, number j, ct) (sized a) c n] :
    Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.pair k V (number i) (number j) ct)))) dig (pointCode 8 c) (n + 13330 + φ.call + φ.bit * (13330 + 9) + 30) :=
  have := rowed E; have := parties_le (x := x)
  have z (e : Party x.G) : (code (number e)).size ≤ 4 := below_size (b := 3) (by have : e.val < x.ρ.n := e.2; unfold number; omega)
  ex_point 8 h (size_pair (Small.out k) (size_pair (Small.out V) (size_pair (z i) (size_pair (z j) (Small.out ct))))) fun _ => tight rfl
instance [h : Ev E v d (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.give d)))) dig (pointCode 11 c) (n + 514 + φ.call + φ.bit * (514 + 9) + 30) :=
  ex_point 11 h (Small.out _) fun _ => tight rfl
instance [h : Ev E v d (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.id d)))) dig (pointCode 17 c) (n + 514 + φ.call + φ.bit * (514 + 9) + 30) :=
  ex_point 17 h (Small.out _) fun _ => tight rfl
instance {C r} [h : Ev E v (d, C, r) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.piece d C r)))) dig (pointCode 18 c)
    (n + 529 + φ.call + φ.bit * (529 + 9) + 30) := ex_point 18 h (Small.out _) fun _ => tight rfl
instance {C} [h : Ev E v (k, d, C) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.pieceKey k d C)))) key (pointCode 19 c)
    (n + 780 + φ.call + φ.bit * (780 + 9) + 30) := ex_point 19 h (Small.out _) fun _ => tight rfl
instance [h : Ev E v k (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.rootKey k)))) (both key key) (pointCode 21 c)
    (n + 258 + φ.call + φ.bit * (258 + 9) + 30) := ex_point 21 h (Small.out _) fun _ => ⟨tight rfl, tight rfl⟩
instance [h : Ev E v (d, i, k) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.coin d i k)))) dig (pointCode 22 c)
    (n + 778 + φ.call + φ.bit * (778 + 9) + 30) := have := rowed E; ex_point 22 h (Small.out _) fun _ => tight rfl
instance {l} [h : Ev E v (d, i, j) (sized a) c n] [h' : Ev E v l (many key 10) c' n'] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.dealDigest d i j l)))) dig
    (pointCode 23 (.comp (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) .snd))) (.pair c c')))
    (n + n' + 1 + 17 + 1 + 3116 + φ.call + φ.bit * (3116 + 9) + 30) := have := rowed E
  have z : (code (d, i, j, l)).size ≤ 3116 := size_pair (Small.out d) (size_pair (Small.out i) (size_pair (Small.out j) h'.coded.size))
  ex_point 23 ((h.two h'.coded).comp (e' := (d, i, j, l)) (r' := sized 3116)
    (c' := .pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) .snd))) fun _ ⟨_, _, e, p, q⟩ => by
    obtain ⟨rfl, -⟩ := p; obtain ⟨rfl, -⟩ := q; subst e; exact ⟨_, _, rfl, ⟨rfl, z⟩, le_rfl⟩) z (fun _ => tight rfl) h'.long
instance {y} [h : Ev E v (V, y) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.rho V y)))) (both key dig) (pointCode 24 c)
    (n + 1811 + φ.big + φ.bit * (1811 + 9) + 30) := have := rowed E; ex_point 24 h (Small.out _) fun _ => ⟨tight rfl, tight rfl⟩
instance [h : Ev E v d (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.pairKey d)))) key (pointCode 25 c) (n + 514 + φ.call + φ.bit * (514 + 9) + 30) :=
  ex_point 25 h (Small.out _) fun _ => tight rfl
instance {y} [h : Ev E v (V, j, y) (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.h (.image V j y)))) (both dig (sized 384021)) (pointCode 26 c)
    (n + 906 + φ.big + φ.bit * (906 + 9) + 30) := have := rowed E; ex_point 26 h (Small.out _) fun _ => ⟨tight rfl, tight rfl⟩
instance [h : Ev E v k (sized a) c n] : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inl (.a k))) matrix (askAt 0 (.pair (.num 1) c)) (n + φ.big + φ.bit * 261 + 300) :=
  have z : (code (.a k : Ora x.T)).size ≤ 261 := size_pair (below_size (b := 1) (by decide)) (Small.out k)
  (ex_base (b := 261) (h.tag 1 (y := ()) (r' := fun _ u => u = code (.a k : Ora x.T)) fun u g => g.1 ▸ rfl) fun u g =>
    g ▸ ⟨⟨⟨rfl, by omega⟩, nofun, trivial⟩, z⟩).mono (fun _ _ g => tight g) (by
      have := Nat.mul_le_mul_left φ.bit z
      change _ + (φ.big + φ.bit * (code (.a k : Ora x.T)).size) + _ ≤ _; simp only [Nat.size_one]; omega)

abbrev typed (α : Type) (p : Keygen.Low x.T α) : Keygen.Low x.T α := p
theorem base_typed (z : Ora x.T) : base z = typed z.Ans (call (Sum.inl z)) := rfl
theorem cell_typed (z : Cell x.G) : Keygen.cell z = typed (x := x) z.Ans (call (Sum.inr z)) := rfl
def idOf (x : Caps) (k : Key) (n : ℕ) (y : Dig) : Dig := x.W₀.prf.use k (.id n y)
theorem use_id (k n y) : x.W₀.prf.use k (.id n y) = idOf x k n y := rfl
instance {r r'} [h : Ev E v k r c n] [Cost.Sub r exact] [h' : Ev E v (Use.id m d) r' c' n'] [Cost.Sub r' use] : Ev E v (idOf x k m d) dig
    (.comp use_made.code (.pair c c')) (n + n' + φ.ψ + blockSteps + 300) := ((Ev.prf h h').as fun _ => tight).le (by simp only [blocks]; omega)
instance {r} [h : Ev E v i (sized a) c n] [h' : Ev E v (Use.id m d) r c' n'] [Cost.Sub r use] : Cost.Ex (α := Dig) E δ (lowPort θ φ) v (call (Sum.inr (Cell.own i (.id m d)))) dig
    (cellCode 16 (.pair c c')) (n + n' + 1 + 565 + 1 * φ.cell + 30) := have := rowed E
  ex_cell 16 (two h (ev_use h').1) (size_pair (Small.out i) (ev_use h').1.size) (fun _ => tight rfl) le_rfl (ev_use h').2
instance {r c'' n''} [h : Ev E v i (sized a) c n] [h'' : Ev E v j (sized s) c'' n''] [h' : Ev E v (Use.id m d) r c' n'] [Cost.Sub r use] :
    Cost.Ex (α := Dig) E δ (lowPort θ φ) v (call (Sum.inr (Cell.both i j (.id m d)))) dig (cellCode 17 (.pair c (.pair c'' c')))
           (n + (n'' + n' + 1) + 1 + 570 + 1 * φ.cell + 30) := have := rowed E
  ex_cell 17 (two h (two h'' (ev_use h').1)) (size_pair (Small.out i) (size_pair (Small.out j) (ev_use h').1.size)) (fun _ => tight rfl) le_rfl (ev_use h').2
end Rime.Counted.KeyBox
