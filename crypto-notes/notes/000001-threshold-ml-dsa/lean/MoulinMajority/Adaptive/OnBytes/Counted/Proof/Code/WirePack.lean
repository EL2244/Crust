-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WirePack`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteStub
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.SeatPackMore
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (rotate_made sizes take_made)
export MoulinMajority.Counted.Programs (call1 call2 ev_pair ev_table ev_upto ev_vals fill long long_le size_le_of_lt)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b i j k m m' m'' n : ℕ}

theorem evFlat {L : List X} {f : X → List Y} {r : _root_.Cost.Rep X} {r' : _root_.Cost.Rep Y} (h : Ev E v L (many r i) c m)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (many r' j) c' m') :
    Ev E v (L.flatMap f) (many r' (i * j)) (walk (walk c (.num 0) (walk (atCell c') (.comp .snd .fst) (.pair .snd (.comp .snd .fst)))) (.num 0)
      (.pair .snd (.comp .snd .fst))) (m + 40 + i * (m' + j * (j.size + 28) + i.size + 50) + i * j * ((i * j).size + 28)) := by
  have : Ev E v (L.flatMap f).reverse (many r' (i * j)) _ _ := h.walk (fun d s => many r' (d.length * j) (d.flatMap f).reverse s)
    (x := ([] : List Y)) (s₀ := many r' 0) evNil (fun _ g => by simpa using g)
    (fun d y t e u s g g' => (((h' ⟨y, u, g⟩).atCell (t := s)).revAppend (Ev.soFar g')).as fun _ p => by
      simpa [Nat.add_mul, add_comm] using p) fun _ g => g.le (g.1.trans (Nat.mul_le_mul_right _ h.long))
  have := (inferInstance : Ev E v (L.flatMap f).reverse.reverse _ _ _)
  rw [List.reverse_reverse] at this
  exact this.le (by ring_nf; omega)

abbrev sofar (c : Code) : Code := .comp c (.comp .snd .fst)
abbrev noting (c key val : Code) : Code :=
  .comp .snd (walk c (.pair (.num 0) (.num 0)) (.pair (ap .add (sofar .fst) (.num 1)) (ap .put (sofar .snd) (.pair key val))))
theorem evCount {s u : Val} (e : s.fst = num n) (h : n < 2 ^ 23) :
    Ev E (pair (pair v s) u) () (fun _ t => t = num (n + 1)) (ap .add (sofar .fst) (.num 1)) 40 := by
  have A : Ev E (pair (pair v s) u) () (fun _ t => t = num n) (sofar .fst) 5 := ⟨_, _, rfl, e, le_rfl⟩
  have := Nat.size_le.2 h
  exact (A.op .add (k := 30) (ev_num 1 2) fun _ _ p q => by
    rw [p, q.1]; exact ⟨rfl, by simp only [Op.run, Val.nat, code, Nat.size_one]; omega⟩).le (by omega)
theorem evNote {s u x y : Val} {d d' : Code} (e : s.fst = num n) (h : n < 2 ^ 23) (hx : x.size ≤ 24)
    (p : Ev E (pair (pair v s) u) () (fun _ t => t = x) d 5) (q : Ev E (pair (pair v s) u) () (fun _ t => t = y) d' 40) :
    Ev E (pair (pair v s) u) () (fun _ t => t = pair (num (n + 1)) (s.snd.put x.path y))
      (.pair (ap .add (sofar .fst) (.num 1)) (ap .put (sofar .snd) (.pair d d'))) 150 := by
  have A : Ev E (pair (pair v s) u) () (fun _ t => t = s.snd) (sofar .snd) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
  have B := A.op .put (z := ()) (r'' := fun _ t => t = s.snd.put x.path y) (k := 48) (p.two q) fun _ _ g ⟨_, _, g₁, g₂, g₃⟩ => by
    rw [g, g₁, g₂, g₃]; exact ⟨rfl, by simp only [Op.run, Val.fst]; omega⟩
  exact (((evCount e h).two B).as fun _ ⟨_, _, g₁, g₂, g₃⟩ => by rw [g₁, g₂, g₃]).le (by omega)
theorem evNoting {l : List X} {r : _root_.Cost.Rep X} {y : Y} {r' : _root_.Cost.Rep Y} {d d' : Code} (I : List X → Val → Prop) (h : Ev E v l (many r k) c m) (hk : k < 2 ^ 23)
    (start : I [] (num 0)) (step : ∀ p x t, l = p ++ x :: t → ∀ u s, r x u → s.fst = num p.length → I p s.snd → ∃ a b, a.size ≤ 24 ∧
      Ev E (pair (pair v s) u) () (fun _ t => t = a) d 5 ∧ Ev E (pair (pair v s) u) () (fun _ t => t = b) d' 40 ∧ I (p ++ [x]) (s.snd.put a.path b))
    (stop : ∀ s, I l s → r' y s) : Ev E v y r' (noting c d d') (m + k * 196 + 30) := by
  have := Nat.size_le.2 hk
  have := Nat.mul_le_mul_left k (show 150 + k.size + 23 ≤ 196 by omega)
  refine ((h.walk (e := ()) (s₁ := fun _ s => r' y s.snd) (m'' := 150) (fun p s => s.fst = num p.length ∧ I p s.snd) (x := ())
    (s₀ := fun _ s => s = pair (num 0) (num 0)) (m' := 3) ⟨_, 3, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ ⟨rfl, start⟩) (fun p x t e u s g g' => ?_)
    fun _ g => stop _ g.2).comp (m' := 1) fun _ g => ⟨_, _, rfl, g, le_rfl⟩).le (by omega)
  obtain ⟨a, b, h1, h2, h3, h4⟩ := step p x t e u s g g'.1 g'.2
  exact (evNote g'.1 ((done_lt e h.long).trans hk) h1 h2 h3).as fun _ q => q ▸ ⟨by simp [Val.fst], h4⟩
theorem evIndex {l : List X} {r : _root_.Cost.Rep X} {d : X} [z : Blank r d] (h : Ev E v l (many r k) c m) (hk : k < 2 ^ 23) :
    Ev E v (fun e => l.getD e d) (table r) (noting c (sofar .fst) .snd) (m + k * 196 + 30) := by
  refine evNoting (fun p s => table r (fun e => p.getD e d) s) h hk (fun _ => by rw [get_zero]; exact z.out) (fun p y t e u s g g₁ g₂ => ?_) fun _ => id
  refine ⟨num p.length, u, size_le_of_lt ((done_lt e h.long).trans hk), ⟨_, _, rfl, g₁, le_rfl⟩, ⟨_, 1, rfl, rfl, by decide⟩, fun i => ?_⟩
  show r _ ((s.snd.put (num p.length).path u).get (num i).path); rw [get_put]
  split_ifs with q
  · obtain rfl : i = p.length := Val.num.inj q
    simpa using g
  · have q : i ≠ p.length := fun e => q (e ▸ rfl)
    have : (p ++ [y]).getD i d = p.getD i d := by
      rcases lt_or_gt_of_ne q with q | q
      · exact List.getD_append _ _ _ _ q
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ q.le]
    beta_reduce; rw [this]; exact g₂ i
def placeIn (l : List ℕ) (g : ℕ) : ℕ := if g ∈ l then l.idxOf g + 1 else 0
theorem evPlaces {l : List ℕ} (h : Ev E v l (many (upto k) k) c m) (hk : k < 2 ^ 23) (nd : l.Nodup) :
    Ev E v (placeIn l) (table (sized 24)) (noting c .snd (ap .add (sofar .fst) (.num 1))) (m + k * 196 + 30) := by
  refine evNoting (fun p s => table (sized 24) (placeIn p) s) h hk (fun _ => by rw [get_zero]; exact ⟨rfl, by decide⟩)
    (fun p y t e u s g g₁ g₂ => ?_) fun _ => id
  have lt := done_lt e h.long
  refine ⟨num y, num (p.length + 1), size_le_of_lt (g.2.trans_lt hk), ⟨_, 1, rfl, g.1, by decide⟩, evCount g₁ (lt.trans hk), fun i => ?_⟩
  show sized 24 _ ((s.snd.put (num y).path (num (p.length + 1))).get (num i).path); rw [get_put]
  have ny : y ∉ p := fun q => by
    rw [e] at nd; exact (List.nodup_append.1 nd).2.2 y q y (by simp) rfl
  split_ifs with q
  · obtain rfl : i = y := Val.num.inj q
    rw [show placeIn (p ++ [i]) i = p.length + 1 by simp [placeIn, List.idxOf_append_of_notMem ny]]
    exact ⟨rfl, size_le_of_lt (d := 23) (by omega)⟩
  · have q : i ≠ y := fun e => q (e ▸ rfl)
    have : placeIn (p ++ [y]) i = placeIn p i := by
      unfold placeIn; by_cases o : i ∈ p
      · simp [o, List.idxOf_append_of_mem o]
      · simp [o, q]
    rw [this]; exact g₂ i
def scatter (l : List ℕ) (u : Vals) : Vals := fun g => if g ∈ l then u (l.idxOf g) else 0
theorem scatter_made : Made 600 fun g => ∀ E (z : Held (_root_.Cost.both (many (upto long) long) vals)), z.a.1.Nodup → (∀ x ∈ z.a.1, x < long) →
    Ev E z.w (scatter z.a.1 z.a.2) vals g (2 ^ 32) := by
  apply Exists.intro; refine ⟨fun E z nd lt => ?_, ?_⟩
  · apply Ev.le
    · apply (evPlaces (l := z.a.1) inferInstance (by decide) nd).keep; intro u hu
      have : Has _ _ u := ⟨hu⟩
      have e (g : ℕ) : scatter z.a.1 z.a.2 g = if placeIn z.a.1 g = 0 then 0 else z.a.2 (placeIn z.a.1 g - 1) := by
        unfold scatter placeIn; split_ifs <;> simp_all
      exact ev_vals (ev_upto long_le) le_rfl (fun i _ => by rw [e]; exact Ev.want) fun i q => if_neg fun o => (lt i o).not_ge q
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)

def sieve (T : ℕ → Bool) (N w n : ℕ) : List ℕ := (List.range n).filter fun g => T (g / w % N)
theorem sieve_made : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both (table (sized (α := Bool) 2) : _root_.Cost.Rep (ℕ → Bool)) (_root_.Cost.both (upto 128) (_root_.Cost.both (upto 128) (upto long))))),
    Ev E z.w (sieve z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (many (upto long) long) g (2 ^ 32) :=
  ⟨_, fun E z => by unfold sieve; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def marks (L : List (Party G)) (q : List (Party G) → Prop) : ℕ → Bool := fun r => decide (r < 128 ∧ q (L.rotate r))
theorem sieve_marks {L : List (Party G)} {q : List (Party G) → Prop} {d : ∀ g, Decidable (q (L.rotate (g / k)))} (h : L.length ≤ 128) (e : ¬ q []) :
    ((List.range n).filter fun g => @decide _ (d g)) = sieve (marks L q) L.length k n := by
  refine List.filter_congr fun g _ => ?_
  rw [marks, decide_eq_decide, List.rotate_mod]
  rcases L with _ | ⟨x, L⟩
  · simp [e]
  · have := Nat.mod_lt (g / k) (show 0 < (x :: L).length by simp)
    exact ⟨fun p => ⟨by omega, p⟩, fun p => p.2⟩
theorem evMarks {L : List (Party G)} {q : List (Party G) → Prop} (h : Ev E v L (many seat 128) c m)
    (h' : ∀ z : Held (many seat 128), Ev E (pair v z.w) (q z.a) (sized a) c' m') :
    Ev E v (marks L q) (table (sized 2)) (fill (.num 128) (.comp c' (.pair .fst (.comp rotate_made.code (.pair (.comp c .fst) .snd)))))
      (128 * (m + m' + 2 ^ 16 + 80) + 40) := by
  refine (ev_table (N := 128) (j := 24) (m := m + m' + 2 ^ 16 + 10) (ev_upto (by decide)) (fun i l => ?_) fun i l => ⟨by simp [marks, l.not_gt, code], by decide⟩).le
    (by simp only [sizes]; omega)
  have I : Ev E (pair v i.w) i.a (upto 129) .snd 1 := ev_snd ⟨i.ok.1, i.ok.2.trans (by decide)⟩
  have R := call2 (f := List.rotate) (rotate_made.spec _ seat E) (h.inRound (s := i.w)) I
  have F : Ev E (pair v i.w) () (fun _ t => t = v) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  have Q : Ev E (pair v i.w) (q (L.rotate i.a)) (sized a) _ _ := (F.two R).comp fun _ ⟨_, u, e, p, p'⟩ => e ▸ p ▸ h' ⟨_, u, p'⟩
  exact (Q.bool (by simp [marks, l])).le (by omega)
def tells (i j : Party G) (R O : List (Party G)) : Prop := (i ∈ O ∧ j ∈ O ∧ ¬ j = i) ∨ (¬ i ∈ O ∧ i ∈ R ∧ j ∈ O.drop 1) ∨ (¬ i ∈ R ∧ j ∈ O)
def toldIn (L : List (Party G)) (M : ℕ) (i : Party G) (D : ℕ) : List (Party G × ℕ) :=
  L.flatMap fun j => (sieve (marks L fun R => tells i j R (R.take M)) L.length 1 D).map fun g => (j, g)
def gotIn (L : List (Party G)) (M w f : ℕ) (j : Party G) (deal : Prop) (n : ℕ) : List ℕ :=
  sieve (marks L fun R => (deal ∧ j ∈ R.take M) ∨ (¬ deal ∧ j ∈ R.drop f)) L.length (if deal then w else 1) n
theorem tells_made : Made 600 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (_root_.Cost.both (seat (G := G)) seat) (_root_.Cost.both (many seat 128) (many seat 128)))),
    Ev E z.w (tells z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (sized 2) g (2 ^ 20) :=
  ⟨_, fun G E z => by unfold tells; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evTake {L : List (Party G)} (h : Ev E v L (many seat 128) c m) (h' : Ev E v n (upto 128) c' m') :
    Ev E v (L.take n) (many seat 128) (.comp take_made.code (.pair c c')) (m + m' + 1 + 40000 + 1) :=
  h.firsts (h'.as fun _ => upto_sized) (by decide) (h'.most.trans_lt (by decide))
theorem evSieve {T : ℕ → Bool} {N x : ℕ} {d d' : Code} {s s' : ℕ} (h : Ev E v T (table (sized 2)) c m) (h' : Ev E v N (upto 128) c' m')
    (g : Ev E v x (upto 128) d s) (g' : Ev E v n (upto long) d' s') : Ev E v (sieve T N x n) (many (upto long) long)
      (.comp sieve_made.code (.pair c (.pair c' (.pair d d')))) (m + (m' + (s + s' + 1) + 1) + 1 + 2 ^ 32 + 1) :=
  call1 (f := fun y : _ × _ × _ × _ => sieve y.1 y.2.1 y.2.2.1 y.2.2.2) (sieve_made.spec E) (ev_pair h (ev_pair h' (ev_pair g g')))
theorem evLength {L : List (Party G)} (h : Ev E v L (many seat 128) c m) :
    Ev E v L.length (upto 128) (walk c (.num 0) (ap .add (.comp .snd .fst) (.num 1))) (m + 2 ^ 13) :=
  (inferInstance : Up E v L.length 128 _ _).ev.le (by simp only [sizes]; omega)
theorem evOne : Ev E v 1 (upto 128) (.num 1) 2 := (ev_num 1 2).upto (by decide)
abbrev turn : _root_.Cost.Rep (List (Party G) × ℕ) := _root_.Cost.both (many seat 128) (upto 128)
theorem toldIn_made : Made 3000 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (turn (G := G)) (_root_.Cost.both seat (upto long)))),
    Ev E z.w (toldIn z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (many (_root_.Cost.both seat (upto long)) (128 * long)) g (2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · apply Ev.le
    · unfold toldIn; apply evFlat inferInstance; intro j
      have T := evMarks (E := E) (v := pair z.w j.w) (L := z.a.1.1) (q := fun R => tells z.a.2.1 j.a R (R.take z.a.1.2)) Ev.want fun R =>
        have := evTake (E := E) (v := pair (pair z.w j.w) R.w) (L := R.a) (n := z.a.1.2) Ev.want Ev.want
        call1 (f := fun y : (_ × _) × _ × _ => tells y.1.1 y.1.2 y.2.1 y.2.2) (tells_made.spec G E)
          (Ev.want (e := ((z.a.2.1, j.a), R.a, R.a.take z.a.1.2)) (r := _root_.Cost.both (_root_.Cost.both seat seat) (_root_.Cost.both (many seat 128) (many seat 128))))
      have := evSieve (N := z.a.1.1.length) (n := z.a.2.2) T (evLength inferInstance) evOne inferInstance
      exact Ev.want (r := many (_root_.Cost.both seat (upto long)) long)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem gotIn_made : Made 3000 fun g => ∀ (G : Setup) E
    (z : Held (_root_.Cost.both (turn (G := G)) (_root_.Cost.both (_root_.Cost.both (upto 128) (upto 128)) (_root_.Cost.both seat (_root_.Cost.both (sized (α := Prop) 2) (upto long)))))),
    Ev E z.w (gotIn z.a.1.1 z.a.1.2 z.a.2.1.1 z.a.2.1.2 z.a.2.2.1 z.a.2.2.2.1 z.a.2.2.2.2) (many (upto long) long) g (2 ^ 32 + 2 ^ 26) := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · apply Ev.le
    · unfold gotIn
      have T := evMarks (E := E) (v := z.w) (L := z.a.1.1) (q := fun R => (z.a.2.2.2.1 ∧ z.a.2.2.1 ∈ R.take z.a.1.2) ∨ (¬ z.a.2.2.2.1 ∧ z.a.2.2.1 ∈ R.drop z.a.2.1.2))
        Ev.want fun R =>
        have := evTake (E := E) (v := pair z.w R.w) (L := R.a) (n := z.a.1.2) Ev.want Ev.want
        Ev.want (r := sized 2)
      have := evOne (E := E) (v := z.w)
      exact evSieve T (evLength inferInstance) Ev.want inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
