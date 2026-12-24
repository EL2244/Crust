import MoulinMajority.Counted.Proof.Programs.ByteDraw
import MoulinMajority.Counted.Proof.Programs.ByteRead
import MoulinMajority.Counted.Proof.Programs.FillWord
import MoulinMajority.Counted.Proof.Programs.SafeBase
open Cost MoulinMajority.Byte.Fill
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 100000
namespace MoulinMajority.Counted.Programs.Byte.Fill
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Byte.Fill (idx put)
open MoulinMajority.Counted.Programs.Safe (size_lit)
variable {E : Library} {v : Val} {c c' d : Code} {a b i j k m m' n w x D N W bits : ℕ} {u : Stream} {V : Fin D → ℕ}
attribute [local irreducible] dig blk window bytesAt

def rank (N m bits w : ℕ) (u : Stream) (i : ℕ) : ℕ := (idx (min i N) m bits w u).length
def next (N m bits i x k : ℕ) : ℕ := if i < N ∧ lo x bits < m then k + 1 else k
def fresh (N D m bits : ℕ) (V : ℕ → ℕ) (i x k : ℕ) : ℕ := if (i < N ∧ lo x bits < m) ∧ k < D then up (hi x bits) bits + V k else x
theorem mem_idx : i ∈ idx N m bits w u ↔ i < N ∧ lo (bytesAt u (w * i) w) bits < m := by rw [MoulinMajority.Byte.Fill.mem_idx, word_eq]; rfl
theorem idx_succ : idx (n + 1) m bits w u = idx n m bits w u ++ if lo (bytesAt u (w * n) w) bits < m then [n] else [] := by
  rw [idx, List.range_succ, List.filter_append, List.filter_singleton, word_eq]; simp only [lo, idx]; split_ifs with e <;> simp [e]
theorem rank_succ : rank N m bits w u (i + 1) = next N m bits i (bytesAt u (w * i) w) (rank N m bits w u i) := by
  rw [rank, rank, next]
  by_cases e : i < N
  · rw [min_eq_left e, min_eq_left e.le, idx_succ]; simp only [e, true_and]; split_ifs <;> simp
  · rw [min_eq_right (by omega), min_eq_right (by omega), if_neg fun g => e g.1]
theorem rank_le : rank N m bits w u i ≤ N := (List.length_filter_le ..).trans (by simp)
theorem idxOf_idx (h : lo (bytesAt u (w * i) w) bits < m) : ∀ {n}, i < n → (idx n m bits w u).idxOf i = (idx i m bits w u).length
  | n + 1, e => by
    rw [idx_succ]
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl | e'
    · rw [List.idxOf_append_of_notMem fun g => lt_irrefl _ (mem_idx.1 g).1, if_pos h]; simp
    · rw [List.idxOf_append_of_mem (mem_idx.2 ⟨e', h⟩), idxOf_idx h e']
theorem put_far (full : D ≤ (idx N m bits w u).length) (p : 0 < w) (h : w * N ≤ i) : (Byte.Fill.put N D m bits w u V).read i n = u.read i n :=
  List.map_congr_left fun j _ => by
    unfold nth; split_ifs with e; swap; rfl
    refine if_neg (not_lt.2 (full.trans_eq (List.idxOf_eq_length fun g => ?_).symm))
    exact absurd (mem_idx.1 g).1 (not_lt.2 ((Nat.le_div_iff_mul_le p).2 (by rw [mul_comm]; exact h.trans (Nat.le_add_right ..))))
theorem word_fresh (S : Byte.Fill.Sized N m bits w) (full : D ≤ (idx N m bits w u).length) (r : ∀ k, V k < m) (i : ℕ) :
    bytesAt (Byte.Fill.put N D m bits w u V) (w * i) w = fresh N D m bits (nth V) i (bytesAt u (w * i) w) (rank N m bits w u i) := by
  rw [fresh]
  by_cases e : i < N
  · rw [← word_eq, Byte.Fill.word_put S r e, word_eq, rank, min_eq_left e.le]
    by_cases g : lo (bytesAt u (w * i) w) bits < m
    · rw [idxOf_idx g e]; simp only [e, g, true_and]; rfl
    · rw [if_neg (not_lt.2 (full.trans_eq (List.idxOf_eq_length fun q => g (mem_idx.1 q).2).symm)), if_neg fun q => g q.1.2]
  · rw [if_neg fun q => e q.1.1, bytesAt, put_far full S.pos (Nat.mul_le_mul_left _ (by omega)), bytesAt]
theorem bytesAt_zero (i n : ℕ) : bytesAt 0 i n = 0 := by
  rw [bytesAt, Stream.read, integer_range]; exact dig_zero fun _ _ => by unfold nth; split_ifs <;> rfl
theorem word_zero (S : Byte.Fill.Sized N m bits w) (l : D ≤ N) (p : 0 < m) (r : ∀ k, V k < m) (i : ℕ) :
    bytesAt (Byte.Fill.put N D m bits w 0 V) (w * i) w = nth V i := by
  rw [word_fresh S (by rw [Byte.idx_zero _ _ _ p, List.length_range]; exact l) r, fresh, rank, Byte.idx_zero _ _ _ p,
    List.length_range, bytesAt_zero]
  by_cases e : i < D
  · rw [min_eq_left (by omega), if_pos ⟨⟨by omega, by simpa [lo] using p⟩, e⟩]; simp [up, hi]
  · rw [if_neg (by omega), nth, dif_neg e]

attribute [local irreducible] rank

abbrev scanCode (d c : Code) : Code := upToBy d (.pair (.num 0) (.num 0)) (.comp (.pair (.comp .fst .snd) (ap .put (.comp .snd (.comp .snd .fst))
  (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .snd)))) (.pair .id (.comp c (.pair .fst (.comp .fst .snd)))))
theorem ev_scan {k y : ℕ → ℕ} (hn : Ev E v n (upto N) d j) (k0 : sized a (k 0) (num 0))
    (h : ∀ i : Held (upto N), i.a < n → ∀ u, sized a (k i.a) u → Ev E (pair (pair v i.w) u) (k (i.a + 1), y i.a) (Cost.both (sized a) (sized b)) c m) :
    Ev E v (k n, y) (Cost.both (sized a) (lower n (sized b))) (scanCode d c) (N * (m + 4 * N.size + 50) + j + 12) := by
  have H := ev_loop (E := E) (v := v) (f := fun i => i) (fun i t => sized a (k i) t.fst ∧ lower i (sized b) y t.snd) hn (m' := 3)
    (c' := .pair (.num 0) (.num 0)) ⟨pair (num 0) (num 0), _, rfl, ⟨k0, fun _ e => absurd e (Nat.not_lt_zero _)⟩, le_rfl⟩
    (m := m + 2 * N.size + 33) fun i e t p => by
      have := Nat.size_le_size i.ok.2
      refine ((evAfter (v := pair (pair v i.w) t) (c' := .pair .fst (.comp .fst .snd)) (k := 5) (h i e _ p.1) rfl).keep (m' := 2 * N.size + 24)
        (c' := .pair (.comp .fst .snd) (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .snd))))
        fun r q => ⟨pair r.fst (t.snd.put i.w.path r.snd), 3 + (5 + (5 + 3 + 1) + 1 + 2 * i.w.size + 1) + 1, rfl, ⟨q.1, ?_⟩, ?_⟩).le (by omega)
      · have : i.w.size = i.a.size + 1 := by rw [i.ok.1]; rfl
        omega
      · intro x l
        change sized b _ ((t.snd.put i.w.path r.snd).get (num x).path)
        rw [i.ok.1, get_put]; split_ifs with g
        · rw [Val.num.inj g]; exact q.2
        · exact p.2 x (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun e => g (congrArg num e))
  exact (H.as fun _ => id).le (by ring_nf; omega)
theorem two {α β : Type} {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (Cost.both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem scan_made (l : W ≤ 48) (l' : bits ≤ 44) (l'' : m ≤ 2 ^ 44) : Made 600 fun g => ∀ E w (u : Stream) V z y, W = 8 * w →
    groups (group W u) z → table (sized 45) V y → Ev E (pair z y)
      (rank 4195328 m bits w u 4195360, fun i => fresh 4195328 (2 ^ 21) m bits V i (bytesAt u (w * i) w) (rank 4195328 m bits w u i))
      (Cost.both (sized 24) (lower 4195360 (sized 94))) g 8120000000 := by
  have := fixed_size l'; have := fixed_size l''
  apply Exists.intro; refine ⟨fun E w u V z y e h h' => ?_, ?_⟩
  · have : Has _ V y := ⟨h'⟩
    have := fixed (E := E) l'; have := fixed (E := E) l''
    refine (ev_scan (N := 4195360) evFixedUpto ⟨by rw [rank]; rfl, by decide⟩ fun i _ t p => by
      have A := (ev_word l (E := E) (v := pair (pair (pair z y) i.w) t) (c := .comp .fst (.comp .fst .fst)) (m := 5) (i := i.a) ⟨_, _, rfl, h, le_rfl⟩
        inferInstance).as (e' := bytesAt u (w * i.a) w) (r' := sized 49) fun _ g => by rw [← wordOf_group, ← e]; exact g
      have q := rank_le (N := 4195328) (m := m) (bits := bits) (w := w) (u := u) (i := i.a + 1)
      rw [rank_succ] at q ⊢
      generalize rank 4195328 m bits w u i.a = k at *
      have : Has _ k t := ⟨p⟩
      apply A.keep
      generalize bytesAt u (w * i.a) w = x at *
      intro s g
      have : Has _ x s := ⟨g⟩
      refine (Safe.evIte (P := i.a < 4195328 ∧ lo x bits < m) (d := inferInstance) (r := Cost.both (sized 25) (sized 94))
        (x := (k + 1, if k < 2 ^ 21 then up (hi x bits) bits + V k else x)) (y := (k, x)) inferInstance
        (fun _ => two Safe.evCode Safe.evCode) fun _ => two Safe.evCode Safe.evCode).as fun _ g => ?_
      unfold next fresh at *
      split_ifs at * <;> simp_all only [and_true, and_false, not_true, not_false_iff] <;> exact ⟨⟨g.1.1, g.1.1 ▸ size_lt.2 (by omega)⟩, g.2⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem block_eq (s : Stream) {K : ℕ} (p : 0 < w) (h : 64 * j % w + 64 ≤ w * K) :
    integer (s.read (64 * j) 64) = lo (hi (dig (8 * w) K fun t => bytesAt s (w * (64 * j / w + t)) w) (8 * (64 * j % w))) 512 := by
  simp only [mul_add]
  rw [dig_bytesAt, show w * K = 64 * j % w + (w * K - 64 * j % w) by omega, hi_bytesAt, Nat.div_add_mod,
    show 512 = 8 * 64 from rfl, lo_bytesAt _ _ (by omega), bytesAt]
theorem blocks_made {K B : ℕ} (H : w = 3 ∧ W = 24 ∧ K = 22 ∧ B = 196656 ∨ w = 6 ∧ W = 48 ∧ K = 12 ∧ B = 393312) :
    Made 500 fun g => ∀ E (s : Stream) t u, lower 4195360 (sized 49) (fun i => bytesAt s (w * i) w) t → u.size ≤ 2 ^ 29 →
      (∀ j, B ≤ j → j < 2 ^ 19 → u.get (num j).path = code (s.read (64 * j) 64)) → Ev E (pair t u) s stream g 11260000000 := by
  have e : W = 8 * w := by omega
  have e' (j : ℕ) : 64 * j % w + 64 ≤ w * K := by rcases H with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ <;> omega
  have e'' (s j) := block_eq s (w := w) (by omega) (e' j)
  rw [← e] at e''; clear e e'
  have e' (j : ℕ) (l : j < B) : 64 * j / w ≤ 4195317 := by rcases H with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩ <;> omega
  have : Fixed w := ⟨⟩; have : Fixed W := ⟨⟩; have : Fixed K := ⟨⟩; have : Fixed B := ⟨⟩
  apply Exists.intro; refine ⟨fun E s t u h l h' => ?_, ?_⟩
  · refine ((Back.Ev.over (P := fun j x => x = code (s.read (64 * j) 64)) (K := 2 ^ 19) (a := 2 ^ 29) (b := 514) (B := B) evFixedUpto
      (c' := .snd) ⟨_, 1, rfl, ⟨l, h'⟩, le_rfl⟩ fun j e => by
      have : Has (upto 393312) j (num j) := ⟨rfl, by omega⟩
      have I := (Ev.wantCode : Ev E (pair (pair t u) (num j)) (64 * j / w) _ _ _).upto (N := 4195317) (e' j e)
      have A := ev_let (f := fun i => dig W K fun x => bytesAt s (w * (i + x)) w) I fun i => ev_dig (N := K) (W := W) evFixedUpto evFixedUpto fun x =>
        ev_at (n := 4195360) (f := fun i => bytesAt s (w * i) w) (x := i.a + x.a) (c := .comp .fst (.comp .fst (.comp .fst .fst))) (m := 7) ⟨_, _, rfl, h, le_rfl⟩ (Ev.wantCode (e := i.a + x.a)) (by
          have := i.ok.2; have := x.ok.2; omega)
      have R := (Ev.wantCode : Ev E (pair (pair t u) (num j)) (8 * (64 * j % w)) _ _ _).tight (b := 7) (size_lt.2 (by
        have := Nat.mod_lt (64 * j) (show w > 0 by omega); omega))
      have X := (inferInstance : Ev E (pair (pair t u) (num j)) (lo (hi (dig W K fun x => bytesAt s (w * (64 * j / w + x)) w) (8 * (64 * j % w))) 512) _ _ _)
      exact (ev_cap (n := 64) (b := 514) (e'' s j ▸ X) (read_length ..) (by decide) le_rfl).as fun _ g => g).as
      fun _ g => ⟨g.1.trans ?_, g.2⟩).le ?_
    all_goals rcases H with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · refine Sized.out.trans ?_
    rcases H with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide +kernel
theorem base_made : Made 700 fun g => ∀ E (u : Stream) (p : Prop) a b, stream u a → sized 2 p b →
    Ev E (pair a b) (if p then 0 else u) Back.thin g 330000000 := by
  apply Exists.intro; refine ⟨fun E u p a b h h' => ?_, ?_⟩
  · refine ((ev_lower_fits (f := fun j => (if p then 0 else u).read (64 * j) 64) (r := sized 514) (N := 2 ^ 19) (n := 2 ^ 19) evFixedUpto fun j l =>
      (Ev.soFar h').branch (fun _ => test_zero) (fun e => ?_) (c' := Cost.word (List.replicate 64 0)) (m' := 514) (fun e => ?_)
        (c'' := ap .get (.comp .fst .fst) .snd) (m'' := 60)).as fun t q => ⟨q.2.trans (by decide), fun j l => (q.1 j l).1⟩).le (by decide +kernel)
    · rw [if_pos e, show (0 : Stream).read (64 * j.a) 64 = List.replicate 64 0 by simp [Stream.read, nth]]
      exact Cost.ev_word (k := 64) _ (by simp)
    · have : j.a.size ≤ 19 := Nat.size_le.2 l
      rw [if_neg e, j.ok.1]
      exact ⟨_, _, rfl, sized_pack.2 ⟨h.2 _ l, by rw [read_length]⟩, by simp only [Val.snd, Val.size]; omega⟩
  · exact Sized.out.trans (by decide +kernel)
def blocks (h : Bool) : ℕ := if h then 196656 else 393312
theorem shape (h : Bool) : (Fill.bits h + 7) / 8 = 3 ∧ wide h = 24 ∧ (if h then 22 else 12) = 22 ∧ blocks h = 196656 ∨
    (Fill.bits h + 7) / 8 = 6 ∧ wide h = 48 ∧ (if h then 22 else 12) = 12 ∧ blocks h = 393312 := by cases h <;> decide
theorem fillAt_made (h : Bool) : Made 2600 fun g => ∀ E (u : Stream) (V : Drawn) a b, stream u a → table (sized 45) V b →
    (∀ n, V n < modulus h) → Ev E (pair a b) (u.fill (modulus h) V) stream g 23600000000 := by
  apply Exists.intro; refine ⟨fun E u V a b p p' r => ?_, ?_⟩
  · have S := Byte.sized h
    have o := Byte.spent_iff (m := modulus h) (u := u)
    have z := Byte.spent_iff.1 (Byte.zero_full h)
    have e := shape h
    rw [Byte.fill_over]
    rw [Byte.onto]; rw [Byte.places] at o z
    rw [bits_eq, show 2 ^ 22 + 1024 = 4195328 from rfl] at *
    have A : Ev E (pair a b) (nth V) (table (sized 45)) _ _ := have : Has _ V b := ⟨p'⟩; inferInstance
    apply Ev.le
    · apply A.keep
      intro y q
      apply (((evAfter ((groups_made (wide_le h)).spec E u a p) (c' := .comp .fst .fst) (k := 3) rfl).via (ev_snd q) fun z y g g' =>
        (scan_made (wide_le h) (bits_le h) (modulus_le h)).spec E _ u _ z y (wide_eq h).symm g g')).keep
      intro t q'
      have P : Ev E (pair (pair (pair a b) y) t) (u.Spent (modulus h)) (sized 2) _ _ :=
        have : Ev E (pair (pair (pair a b) y) t) (rank 4195328 (modulus h) (bits h) ((bits h + 7) / 8) u 4195360) (sized 24) (.comp .fst .snd) 3 :=
          ⟨_, _, rfl, q'.1, le_rfl⟩
        Ev.test (p := rank 4195328 (modulus h) (bits h) ((bits h + 7) / 8) u 4195360 < 2 ^ 21) inferInstance (by
          rw [rank, min_eq_right (by decide), ← not_le, ← o, not_not])
      have lt (s : Stream) (i : ℕ) : (code (bytesAt s ((bits h + 7) / 8 * i) ((bits h + 7) / 8))).size ≤ 49 :=
        size_lt.2 ((bytesAt_lt ..).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      refine (P.branch (r := lower 4195360 (sized 49)) (e := fun i => bytesAt (Byte.Fill.put 4195328 (2 ^ 21) (modulus h) (bits h) ((bits h + 7) / 8)
          (if u.Spent (modulus h) then 0 else u) V) ((bits h + 7) / 8 * i) ((bits h + 7) / 8)) (fun _ => test_zero)
        (fun s => (Ev.soFar q).as fun _ g i _ => ⟨?_, ?_⟩) (c'' := .comp .snd .snd) (m'' := 3) fun s => ⟨_, _, rfl, fun i l => ⟨?_, ?_⟩, le_rfl⟩).via
        (Ev.via (s := u) (c := .comp .fst (.comp .fst .fst)) (m := 5) ⟨_, _, rfl, p, le_rfl⟩ P fun a b => base_made.spec E u _ a b)
        fun t x g g' => (blocks_made (shape h)).spec E _ t x g g'.1 fun j l l' => ?_
      · beta_reduce; rw [if_pos s, word_zero S (by decide) (Byte.modulus_pos h) r]; exact (g i).1
      · exact (g i).2.trans (by decide)
      · beta_reduce; rw [if_neg s, word_fresh S (o.1 s) r]; exact (q'.2 i l).1
      · exact ((congrArg Val.size (q'.2 i l).1).trans (congrArg (fun x : ℕ => (code x).size) (word_fresh S (o.1 s) r i).symm)).trans_le (lt _ _)
      · rw [put_far (by split_ifs with s; exacts [z, o.1 s]) S.pos (by omega)]; exact g'.2 j l'
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte.Fill
namespace MoulinMajority.Counted.Programs
open MoulinMajority Cost.Val
open Cost.Data (code)
theorem fill_made : Made 5300 fun g => ∀ E (s : Stream) (h : Bool) (d : Drawn) u w x, stream s u → sized 2 h w → drawn d x →
    (∀ n, d n < modulus h) → Ev E (pair (pair u x) w) (s.fill (modulus h) d) stream g 23600000100 :=
  ⟨Cost.pick .snd [.comp (Byte.Fill.fillAt_made false).code .fst, .comp (Byte.Fill.fillAt_made true).code .fst] 0, fun E s h d u w x p q r l => by
    obtain ⟨rfl, -⟩ := q
    cases h
    · exact (Ev.pick (k := 0) rfl rfl (evAfter ((Byte.Fill.fillAt_made false).spec E s d u x p r.1 l) (k := 1) rfl)).le (by decide)
    · exact (Ev.pick (k := 1) rfl rfl (evAfter ((Byte.Fill.fillAt_made true).spec E s d u x p r.1 l) (k := 1) rfl)).le (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_filled {E v c c' c'' m m' m'' a} {s : Stream} {h : Bool} {d : Drawn} (p : Ev E v s stream c m) (q : Ev E v h (sized a) c' m')
    (r : Ev E v d drawn c'' m'') (l : ∀ n, d n < modulus h) : Ev E v (s.fill (modulus h) d) stream
      (.comp fill_made.code (.pair (.pair c c'') c')) (m + m'' + 1 + m' + 1 + 23600000100 + 1) :=
  (p.two r).via q fun _ w ⟨u, x, e, g, g''⟩ g' => e ▸ fill_made.spec E s h d u w x g ⟨g'.1, g'.1 ▸ Small.out h⟩ g'' l
end MoulinMajority.Counted.Programs
