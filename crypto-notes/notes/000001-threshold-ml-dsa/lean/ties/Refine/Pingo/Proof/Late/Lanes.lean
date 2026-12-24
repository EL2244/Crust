import Refine.Pingo.Statement.Late
import Refine.Pingo.Proof.Keys.Certify
import Refine.Pingo.Proof.Stream
/-! # Values below q from four streams -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
namespace Late
open Refine.Pingo.Kg (Has three_bytes k_eq)
open Refine.Pingo.Sto (cell aget sget bang_set)
open ControlFlow

def keep (b : Bytes) : Option ℕ := if number b % 2 ^ 23 < Common.q then some (number b % 2 ^ 23) else none
/-- The values that the first n tries keep, and the first 1,536 of them. -/
def kept (f : Flow) (n : ℕ) : List ℕ := (List.range n).filterMap fun t => keep (read f (3 * t) 3)
def got (f : Flow) (n : ℕ) : List ℕ := (kept f n).take 1536
theorem kept_succ (f n) : kept f (n + 1) = kept f n ++ (keep (read f (3 * n) 3)).toList := by
  rw [kept, List.range_succ, List.filterMap_append]; cases e : keep (read f (3 * n) 3) <;> simp [kept, e]
theorem kept_prefix (f) {m n : ℕ} (h : m ≤ n) : kept f m <+: kept f n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => rw [kept_succ]; exact ih.trans (List.prefix_append _ _)
theorem kept_skip (f t u) (h : ∀ v < u, ¬ (keep (read f (3 * t + 3 * v) 3)).isSome) : kept f (t + u) = kept f t := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [← add_assoc, kept_succ, ih fun v hv => h v (by omega), mul_add, Option.not_isSome_iff_eq_none.1 (h u (by omega))]; simp
theorem draws_kept (f : Flow) (m : ℕ) : match draws (firstKept 3 keep f) m 0 with
    | some p => ∃ t, p.2 = 3 * t ∧ p.1 = kept f t ∧ p.1.length = m
    | none => ∀ n, (kept f n).length < m := by
  induction m with
  | zero => exact ⟨0, rfl, rfl, rfl⟩
  | succ m ih =>
    rw [Glaze.draws]
    rcases e : draws (firstKept 3 keep f) m 0 with _ | ⟨xs, j⟩ <;> rw [e] at ih
    · exact fun n => (ih n).trans (by omega)
    obtain ⟨t, rfl, rfl, l⟩ := ih
    simp only [Option.bind_eq_bind, Option.bind_some, Glaze.firstKept]
    split_ifs with c
    · refine ⟨t + Nat.find c + 1, by dsimp only; ring, ?_, by simpa using l⟩
      rw [kept_succ, kept_skip f t _ fun v hv => Nat.find_min c hv, Nat.mul_add 3 t]
      exact congrArg (kept f t ++ Option.toList ·) (Option.some_get (Nat.find_spec c))
    · intro n
      have := (kept_prefix f (Nat.le_add_left n t)).length_le
      rw [kept_skip f t n fun v _ h => c ⟨v, h⟩] at this
      dsimp only at l; omega
theorem draws_some {f m p} (h : draws (firstKept 3 keep f) m 0 = some p) : ∃ t, p.2 = 3 * t ∧ p.1 = kept f t ∧ p.1.length = m := by
  have := draws_kept f m; rwa [h] at this
theorem draws_none {f m} (h : draws (firstKept 3 keep f) m 0 = none) : ∀ n, (kept f n).length < m := by
  have := draws_kept f m; rwa [h] at this
theorem below_eq (f) : Run.below f = (draws (firstKept 3 keep f) 1536 0).map (·.1) := by unfold Run.below keep; with_reducible rfl
theorem below_some {f xs} (h : Run.below f = some xs) : xs.length = 1536 ∧ ∃ t, ∀ n ≥ t, got f n = xs := by
  rw [below_eq] at h
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨t, -, e1, l⟩ := draws_some e
  refine ⟨l, t, fun n hn => ?_⟩
  obtain ⟨r, hr⟩ := kept_prefix f hn
  rw [got, ← hr, ← e1, List.take_left' l]
theorem below_none {f} (h : Run.below f = none) (n) : (got f n).length < 1536 := by
  rw [below_eq, Option.map_eq_none_iff] at h
  exact (List.length_take_le' _ _).trans_lt (draws_none h n)
theorem got_full {f xs n} (h : Run.below f = some xs) (l : ¬ (got f n).length < 1536) : got f n = xs := by
  obtain ⟨-, t, ht⟩ := below_some h
  obtain ⟨r, hr⟩ := kept_prefix f (le_max_left n t)
  rw [← ht _ (le_max_right n t), got, got, ← hr, List.take_append_of_le_length (by simp [got] at l; omega)]

abbrev Room := Std.Array U8 138#usize
theorem values : nonce.late.VALUES = ok 1536#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show nonce.late.VALUES ⦃ r => r.val = 1536 ⦄ by unfold nonce.late.VALUES; simp only [k_eq, bind_tc_ok]; step*)
  rw [e]; congr 1; scalar_tac
def sgn (up : Bool) : Fq := if up then 1 else -1

theorem tries_spec (b : Room) (e : Usize) (he : e.val ≤ 138) (up : Bool) (count : Usize) (out : Slice Mldsa.Poly) (f : Flow) (t : ℕ) (G : ℕ → Fq)
    (hb : ∀ i < e.val, byte b.val[i]! = f (3 * t + i)) (hc : count.val = (got f t).length) (ho : Has out.val 6 fun c => G c + sgn up * ((got f t)[c]! : ℕ)) :
    nonce.late.tries b e up count out ⦃ n b' o => n.val = (got f (t + e.val / 3)).length ∧
      (∀ i < e.val % 3, byte b'.val[i]! = f (3 * (t + e.val / 3) + i)) ∧ Has o.val 6 fun c => G c + sgn up * ((got f (t + e.val / 3))[c]! : ℕ) ⦄ := by
  unfold nonce.late.tries
  step as ⟨n, hn⟩
  have one : nonce.late.tries_loop0 ⟨0#usize, n⟩ b up count out ⦃ c o => c.val = (got f (t + n.val)).length ∧
      Has o.val 6 fun c => G c + sgn up * ((got f (t + n.val))[c]! : ℕ) ⦄ := by
    unfold nonce.late.tries_loop0
    refine index_loop _ (fun k (s : Usize × Slice Mldsa.Poly) => s.1.val = (got f (t + k)).length ∧
      Has s.2.val 6 fun c => G c + sgn up * ((got f (t + k))[c]! : ℕ)) _ _ _ _ (by simp) ⟨hc, ho⟩ ?_ ?_
    · rintro i it it' ⟨c, o⟩ hi e' ⟨q1, q2⟩
      dsimp only at q1 q2
      simp only [nonce.late.tries_loop0.body, e', values, bind_tc_ok, lift, ct.open]
      step as ⟨i0, h0⟩
      step with aget b i0 (by simp; omega) as ⟨b0, e0⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step with aget b i2 (by simp; omega) as ⟨b1, e1⟩
      step as ⟨x, hx, _⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step with aget b i4 (by simp; omega) as ⟨b2, e2⟩
      step as ⟨z, hz, _⟩
      have ev := three_bytes b0 b1 b2 x _ z hx rfl hz
      generalize (UScalar.cast .U32 b0 ||| x) ||| z = v at ev ⊢
      rw [e0, e1, e2, hb _ (by omega), hb _ (by omega), hb _ (by omega), show [f (3 * t + i0.val), f (3 * t + i2.val), f (3 * t + i4.val)] =
        read f (3 * (t + i.val)) 3 by simp [Mldsa.read, List.ofFn_succ, h0, h1, h2, h3, h4, mul_add, add_assoc]] at ev
      have nx : got f (t + (i.val + 1)) = (kept f (t + i.val) ++ (if v.val < Common.q then [v.val] else [])).take 1536 := by
        rw [got, ← add_assoc, kept_succ, keep, ← ev]; split <;> rfl
      have lg : (got f (t + i.val)).length = min 1536 (kept f (t + i.val)).length := by simp [got]
      by_cases full : c.val < 1536
      swap
      · rw [if_neg (by scalar_tac)]
        have : got f (t + (i.val + 1)) = got f (t + i.val) := by rw [nx, List.take_append_of_le_length (by omega)]; rfl
        exact (spec_ok _).2 ⟨_, rfl, by rwa [this], by rwa [this]⟩
      rw [if_pos (by scalar_tac)]
      have gk : got f (t + i.val) = kept f (t + i.val) := List.take_of_length_le (by omega)
      by_cases c1 : v.val < Common.q
      swap
      · rw [if_neg (by simpa [← Sto.Q_val] using c1)]
        have : got f (t + (i.val + 1)) = got f (t + i.val) := by rw [nx, if_neg c1, List.append_nil]; rfl
        exact (spec_ok _).2 ⟨_, rfl, by rwa [this], by rwa [this]⟩
      rw [if_pos (by simpa [← Sto.Q_val] using c1)]
      rw [if_pos c1, List.take_of_length_le (by simp; omega), ← gk] at nx
      generalize got f (t + i.val) = xs at q1 q2 nx
      step as ⟨a, ha⟩
      step as ⟨p, hp⟩
      step with sget o a (by rw [q2.1]; omega) as ⟨r, er⟩
      step with aget r p (by simp; omega) as ⟨y, ey⟩
      have old := q2.2 c.val (by omega)
      dsimp only at old
      rw [← ha, ← hp, cell, ← er, ← ey, getElem!_neg xs c.val (by omega)] at old
      refine spec_bind (Pₘ := fun u : U32 => u.val < Common.q ∧ (u.val : Fq) = G c.val + sgn up * (v.val : Fq)) ?_ fun u ⟨u1, u2⟩ => ?_
      · split
        · exact spec_mono (Mldsa.add_spec y v old.1 c1) fun u hu => ⟨hu.1, by rw [hu.2, old.2]; simp [sgn, *]⟩
        · exact spec_mono (Mldsa.sub_spec y v old.1 c1) fun u hu => ⟨hu.1, by rw [hu.2, old.2]; simp [sgn, sub_eq_add_neg, *]⟩
      step as ⟨a', ha'⟩
      step as ⟨p', hp'⟩
      refine spec_bind (Kg.smut o a' (by rw [q2.1]; omega)) ?_
      rintro ⟨_, back⟩ ⟨rfl, hk⟩
      simp only [uncurry_apply_pair]
      step as ⟨w, ew⟩
      step as ⟨c', hc'⟩
      refine ⟨_, rfl, by simp [hc', q1, nx], ?_⟩
      simp only [hk, ew, nx]
      refine (q2.set c a' p' (by omega) ha' hp' u u1).congr fun d _ => ?_
      by_cases e : d = c.val
      · rw [e, Function.update_self, u2, q1]; simp
      · rw [Function.update_of_ne e]
        congr 3
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
        rcases Nat.lt_or_gt_of_ne e with e | e
        · rw [List.getElem?_append_left (by omega)]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rintro it it' ⟨c, o⟩ e' q
      simp only [nonce.late.tries_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with one as ⟨c, o, q1, q2⟩
  step as ⟨m, hm⟩
  have two : nonce.late.tries_loop1 ⟨0#usize, m⟩ b e ⦃ r => ∀ i < m.val, r.val[i]! = b.val[e.val - m.val + i]! ⦄ := by
    unfold nonce.late.tries_loop1
    refine index_loop _ (fun k (r : Room) => (∀ i < k, r.val[i]! = b.val[e.val - m.val + i]!) ∧ ∀ i ≥ k, r.val[i]! = b.val[i]!) _ _ _ _ (by simp)
      ⟨by simp, fun _ _ => rfl⟩ ?_ ?_
    · rintro i it it' r hi e' ⟨k1, k2⟩
      simp only [nonce.late.tries_loop1.body, e', bind_tc_ok]
      step as ⟨x1, h1⟩
      step as ⟨x2, h2⟩
      step as ⟨x3, h3⟩
      step with aget r x3 (by simp; omega) as ⟨y, ey⟩
      step as ⟨r', er⟩
      have lr : i.val < r.val.length := by simp; omega
      refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [er, Std.Array.set_val_eq, bang_set _ _ _ _ lr]
      · split
        · rw [ey, k2 _ (by omega)]; congr 1; omega
        · exact k1 j (by omega)
      · rw [if_neg (by omega)]; exact k2 j (by omega)
    · rintro it it' r e' q
      simp only [nonce.late.tries_loop1.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q.1⟩
  step with two as ⟨r, hr⟩
  rw [hn] at q1 q2
  exact ⟨q1, fun i hi => by rw [hr i (by omega), hb _ (by omega)]; congr 1; omega, q2⟩

abbrev Rooms := Std.Array Room 4#usize
def at' (x : Rooms) (l i : ℕ) : Fin 256 := byte (x.val[l]!).val[i]!
theorem refill_spec (hx : Laws) {x f k} (h : Ahead x f k) (b : Rooms) (left : Usize) (hl : left.val ≤ 2) : nonce.late.refill x b left ⦃ y r =>
    Ahead y f (k + 1) ∧ ∀ l < 4, (∀ i < left.val, at' r l i = at' b l i) ∧ ∀ i < 136, at' r l (left.val + i) = f l (136 * k + i) ⦄ := by
  have W : stream.WORDS.val = 17 := by simp [stream.WORDS]
  have L : stream.LANES.val = 4 := by simp [stream.LANES]
  unfold nonce.late.refill
  step with next_spec hx h as ⟨w, y, g1, g2⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have lane (l : Usize) (h4 : l.val < 4) (b : Rooms) : nonce.late.refill_loop0_loop0 ⟨0#usize, stream.WORDS⟩ b left ⟨w⟩ l ⦃ r =>
      (∀ m, ∀ i, m ≠ l.val ∨ i < left.val → at' r m i = at' b m i) ∧ ∀ i < 136, at' r l.val (left.val + i) = f l.val (136 * k + i) ⦄ := by
    unfold nonce.late.refill_loop0_loop0
    refine index_loop _ (fun n (r : Rooms) => (∀ m, ∀ i, m ≠ l.val ∨ i < left.val → at' r m i = at' b m i) ∧
      ∀ i < 8 * n, at' r l.val (left.val + i) = f l.val (136 * k + i)) _ _ _ _ (by simp) ⟨fun _ _ _ => rfl, by simp⟩ ?_ ?_
    · rintro n it it' r hn e ⟨k1, k2⟩
      simp only [nonce.late.refill_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, back, ea, eb⟩
      step as ⟨x1, h1⟩
      step as ⟨x2, h2⟩
      step as ⟨x3, h3⟩
      step as ⟨x4, h4'⟩
      step as ⟨x5, h5⟩
      step as ⟨s, back1, s1, s2, s3⟩
      step with aget w n (by simp; omega) as ⟨u, eu⟩
      step with aget u l (by simp; omega) as ⟨v, ev⟩
      step as ⟨s', es⟩
      have vv : v.val = number (read (f l.val) (136 * k + 8 * n.val) 8) := by
        rw [ev, eu, g1 l.val h4 n.val (by simp; omega)]; congr 2; omega
      have b8 : bytes s'.val = read (f l.val) (136 * k + 8 * n.val) 8 := by
        rw [es, Array.val_to_slice, Kg.u64_le, vv]
        have := le_number (read (f l.val) (136 * k + 8 * n.val) 8)
        rwa [show (read (f l.val) (136 * k + 8 * n.val) 8).length = 8 by simp [Mldsa.read]] at this
      have l8 : s'.val.length = 8 := by simp [es]
      have la : a.val.length = 138 := by simp
      have row (m i : ℕ) : at' (back (back1 s')) m i = if m = l.val then byte (a.val.setSlice! x2.val s'.val)[i]! else at' r m i := by
        rw [at', eb, Std.Array.set_val_eq, bang_set _ _ _ _ (by simpa using h4)]
        split
        · rw [s3]
        · rfl
      have old (i : ℕ) : byte a.val[i]! = at' r l.val i := by rw [at', ea, getElem!_pos r.val _ (by simpa using h4)]
      refine ⟨_, rfl, fun m i c => ?_, fun i hi => ?_⟩ <;> rw [row]
      · split
        · subst m; rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), old, k1 _ _ c]
        · exact k1 m i c
      · rw [if_pos rfl]
        by_cases c : i < 8 * n.val
        · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), old, k2 i c]
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
          have := congrArg (·[left.val + i - x2.val]!) b8
          simp only [bytes] at this
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, getElem!_pos _ _ (by simp [Mldsa.read]; omega)] at this
          rw [getElem!_pos _ _ (by omega), this]
          simp only [Mldsa.read, List.getElem_ofFn]; congr 1; omega
    · rintro it it' r e q
      simp only [nonce.late.refill_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q.1, fun i hi => q.2 i (by omega)⟩
  have all : nonce.late.refill_loop0 ⟨0#usize, stream.LANES⟩ b left ⟨w⟩ ⦃ r =>
      ∀ l < 4, (∀ i < left.val, at' r l i = at' b l i) ∧ ∀ i < 136, at' r l (left.val + i) = f l (136 * k + i) ⦄ := by
    unfold nonce.late.refill_loop0
    refine index_loop _ (fun n (r : Rooms) => (∀ l, ∀ i < left.val, at' r l i = at' b l i) ∧
      ∀ l < n, ∀ i < 136, at' r l (left.val + i) = f l (136 * k + i)) _ _ _ _ (by simp) ⟨fun _ _ _ => rfl, by simp⟩ ?_ ?_
    · rintro l it it' r hn e ⟨k1, k2⟩
      simp only [nonce.late.refill_loop0.body, e, bind_tc_ok]
      step with lane l (by omega) r as ⟨r', m1, m2⟩
      refine ⟨_, rfl, fun m i hi => (m1 m i (.inr hi)).trans (k1 m i hi), fun m hm i hi => ?_⟩
      by_cases c : m = l.val
      · exact c ▸ m2 i hi
      · rw [m1 _ _ (.inl c)]; exact k2 m (by omega) i hi
    · rintro it it' r e q
      simp only [nonce.late.refill_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun l hl => ⟨q.1 l, q.2 l (by omega)⟩⟩
  step with all as ⟨r, hr⟩
  exact ⟨g2, hr⟩

/-- The sum of the signed values of the first n lanes, where the lanes below m have made u tries and the others t. -/
def sofar (f : ℕ → Flow) (up : List Bool) (m u t c : ℕ) : Fq :=
  ∑ l ∈ Finset.range up.length, sgn up[l]! * ((got (f l) (if l < m then u else t))[c]! : ℕ)
abbrev Counts4 := Std.Array Usize 4#usize
/-- After k blocks. -/
def Lanes' (f : ℕ → Flow) (up : List Bool) (g : ℕ → Fq) (k : ℕ)
    (s : stream.Four × Slice Mldsa.Poly × zeroize.Zeroizing Rooms × Counts4 × Usize × Usize) : Prop :=
  Ahead s.1 f k ∧ Has s.2.1.val 6 (fun c => g c + sofar f up 0 0 (136 * k / 3) c) ∧ s.2.2.2.2.1.val = 136 * k % 3 ∧
  (∀ l < up.length, (s.2.2.2.1.val[l]!).val = (got (f l) (136 * k / 3)).length ∧
    ∀ i < 136 * k % 3, at' s.2.2.1.val l i = f l (3 * (136 * k / 3) + i)) ∧
  (s.2.2.2.2.2.val < 1536 ↔ ∃ l < up.length, (got (f l) (136 * k / 3)).length < 1536)

theorem turn_spec (hx : Laws) (f) (up : Slice Bool) (hu : up.length ≤ 4) (g k s) (h : Lanes' f up.val g k s) (more : s.2.2.2.2.2.val < 1536) :
    nonce.late.add_loop0.body up s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 ⦃ r => ∃ s', r = cont s' ∧ Lanes' f up.val g (k + 1) s' ⦄ := by
  obtain ⟨x, o, b, n, left, least⟩ := s
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  dsimp only at h1 h2 h3 h4 more ⊢
  have W : stream.WORDS.val = 17 := by simp [stream.WORDS]
  simp only [nonce.late.add_loop0.body, values, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
  rw [if_pos (by scalar_tac)]
  step with refill_spec hx h1 b.val left (by omega) as ⟨y, a, g1, g2⟩
  step as ⟨w, hw⟩
  step as ⟨e, he⟩
  generalize ht : 136 * k / 3 = t at h2 h4
  have hn : 136 * (k + 1) / 3 = t + e.val / 3 := by omega
  have lanes : nonce.late.add_loop0_loop0 ⟨0#usize, up.len⟩ up o ⟨a⟩ n 1536#usize e ⦃ o' b' n' m =>
      Has o'.val 6 (fun c => g c + sofar f up.val up.length (t + e.val / 3) t c) ∧
      (∀ l < up.length, (n'.val[l]!).val = (got (f l) (t + e.val / 3)).length ∧ ∀ i < e.val % 3, at' b'.val l i = f l (3 * (t + e.val / 3) + i)) ∧
      (m.val < 1536 ↔ ∃ l < up.length, (got (f l) (t + e.val / 3)).length < 1536) ⦄ := by
    unfold nonce.late.add_loop0_loop0
    refine index_loop _ (fun j (s : Slice Mldsa.Poly × zeroize.Zeroizing Rooms × Counts4 × Usize) =>
      Has s.1.val 6 (fun c => g c + sofar f up.val j (t + e.val / 3) t c) ∧
      (∀ l < j, (s.2.2.1.val[l]!).val = (got (f l) (t + e.val / 3)).length ∧ ∀ i < e.val % 3, at' s.2.1.val l i = f l (3 * (t + e.val / 3) + i)) ∧
      (∀ l ≥ j, s.2.2.1.val[l]! = n.val[l]! ∧ s.2.1.val.val[l]! = a.val[l]!) ∧
      (s.2.2.2.val < 1536 ↔ ∃ l < j, (got (f l) (t + e.val / 3)).length < 1536)) _ _ _ _ (by simp)
      ⟨by simpa [sofar] using h2, by simp, fun _ _ => ⟨rfl, rfl⟩, by simp⟩ ?_ ?_
    · rintro j it it' ⟨o1, b1, n1, m1⟩ hj e' ⟨k1, k2, k3, k4⟩
      have hj : j.val < up.length := by simpa using hj
      dsimp only at k1 k2 k3 k4
      simp only [nonce.late.add_loop0_loop0.body, e', bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step as ⟨r, back, er, eb⟩
      have er : r = a.val[j.val]! := by rw [← (k3 _ le_rfl).2, er, getElem!_pos]
      step with sget up j hj as ⟨u, eu⟩
      step with aget n1 j (by simp; omega) as ⟨c, ec⟩
      have split (v : ℕ) (c : ℕ) : ∑ l ∈ Finset.range up.val.length, sgn up.val[l]! * ((got (f l) (if l < j.val then t + e.val / 3 else if l = j.val then v else t))[c]! : ℕ) =
          ∑ l ∈ (Finset.range up.val.length).erase j.val, sgn up.val[l]! * ((got (f l) (if l < j.val then t + e.val / 3 else t))[c]! : ℕ) +
            sgn u * ((got (f j.val) v)[c]! : ℕ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hj), if_neg (lt_irrefl _), if_pos rfl, eu]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by rw [if_neg (Finset.ne_of_mem_erase hl)]
      step with tries_spec r e (by omega) u c o1 (f j.val) t
        (fun c => g c + ∑ l ∈ (Finset.range up.val.length).erase j.val, sgn up.val[l]! * ((got (f l) (if l < j.val then t + e.val / 3 else t))[c]! : ℕ))
        (fun i hi => by
          have := g2 j.val (by omega)
          rw [er]
          by_cases c : i < left.val
          · exact (this.1 i c).trans ((h4 _ hj).2 i (by omega))
          · have := this.2 (i - left.val) (by omega)
            rw [show left.val + (i - left.val) = i by omega, show 136 * k + (i - left.val) = 3 * t + i by omega] at this
            exact this)
        (by rw [ec, (k3 _ le_rfl).1, (h4 _ hj).1])
        (k1.congr fun c _ => by rw [add_assoc, ← split t c, sofar]; simp) as ⟨c', r', o2, m1', m2, m3⟩
      step as ⟨n2, en⟩
      have ln : j.val < n1.val.length := by simp; omega
      have lb : j.val < b1.val.val.length := by simp; omega
      step with aget n2 j (by simp; omega) as ⟨c2, ec2⟩
      rw [en, Std.Array.set_val_eq, bang_set _ _ _ _ ln, if_pos rfl] at ec2
      step as ⟨m', hm⟩
      refine ⟨_, rfl, m3.congr fun c _ => ?_, fun l hl => ?_, fun l hl => ?_, ?_⟩
      · rw [add_assoc, ← split, sofar]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases a : l < j.val
        · rw [if_pos a, if_pos (by omega)]
        · by_cases a' : l = j.val
          · rw [if_neg a, if_pos a', if_pos (by omega)]
          · rw [if_neg a, if_neg a', if_neg (by omega)]
      · simp only [at', en, eb, Std.Array.set_val_eq, bang_set _ _ _ _ ln, bang_set _ _ _ _ lb]
        by_cases a : l = j.val
        · subst l; simp only [if_pos]; exact ⟨m1', m2⟩
        · simp only [if_neg a]; exact k2 l (by omega)
      · simp only [en, eb, Std.Array.set_val_eq, bang_set _ _ _ _ ln, bang_set _ _ _ _ lb, if_neg (show l ≠ j.val by omega)]
        exact k3 l (by omega)
      · dsimp only
        rw [show m'.val = min m1.val c'.val by scalar_tac, min_lt_iff, k4, m1']
        exact ⟨fun h => h.elim (fun ⟨l, a, b⟩ => ⟨l, by omega, b⟩) fun b => ⟨_, by omega, b⟩, fun ⟨l, a, b⟩ =>
          if c : l = j.val then .inr (c ▸ b) else .inl ⟨l, by omega, b⟩⟩
    · rintro it it' ⟨o1, b1, n1, m1⟩ e' ⟨k1, k2, -, k4⟩
      simp only [nonce.late.add_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, k1, k2, k4⟩
  step with lanes as ⟨o', b', n', m, q1, q2, q3⟩
  step as ⟨l', hl⟩
  refine ⟨_, rfl, g1, ?_, by dsimp only; omega, ?_, ?_⟩ <;> rw [hn]
  · exact q1.congr fun c _ => congrArg _ (Finset.sum_congr rfl fun l hl => by rw [if_pos (Finset.mem_range.1 hl), if_neg (Nat.not_lt_zero _)])
  · exact fun l hl => ⟨(q2 l hl).1, fun i hi => (q2 l hl).2 i (by omega)⟩
  · exact q3

variable (hx : Laws) {x f} (h : Ahead x f 0) (up : Slice Bool) (h0 : 0 < up.length) (hu : up.length ≤ 4) (out : Slice Mldsa.Poly) {g} (ho : Has out.val 6 g)
include h h0 hu ho in
theorem first : Lanes' f up.val g 0 (x, out, ⟨Array.repeat 4#usize (Array.repeat 138#usize 0#u8)⟩, Array.repeat 4#usize 0#usize, 0#usize, 0#usize) :=
  ⟨h, by simpa [sofar, got, kept] using ho, rfl, fun l hl => ⟨by
    have : l < 4 := hl.trans_le hu
    interval_cases l <;> rfl, by simp⟩, by simpa [got, kept] using ⟨0, h0⟩⟩
include hx h h0 hu ho
theorem add_div (l) (hl : l < up.length) (e : Run.below (f l) = none) : nonce.late.add x up out = .div := by
  unfold nonce.late.add nonce.late.add_loop0
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  exact Glaze.loop_div _ (fun s => ∃ k, Lanes' f up.val g k s) (fun s ⟨k, q⟩ =>
    spec_mono (turn_spec hx f up hu g k s q (q.2.2.2.2.2 ⟨l, hl, below_none e _⟩)) fun _ ⟨s', e, q⟩ => ⟨s', e, _, q⟩) _ ⟨0, first h up h0 hu out ho⟩
theorem add_spec (v : ℕ → List ℕ) (e : ∀ l < up.length, Run.below (f l) = some (v l)) :
    nonce.late.add x up out ⦃ r => Has r.val 6 fun c => g c + ∑ l ∈ Finset.range up.length, sgn up.val[l]! * ((v l)[c]! : ℕ) ⦄ := by
  choose! T hT using fun l hl => (below_some (e l hl)).2
  unfold nonce.late.add nonce.late.add_loop0
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have key : ∀ n k s, (Finset.range up.val.length).sup T ≤ n + k → Lanes' f up.val g k s → loop (fun (four1, out1, bytes1, count1, left1, least1) =>
      nonce.late.add_loop0.body up four1 out1 bytes1 count1 left1 least1) s ⦃ r =>
      Has r.val 6 fun c => g c + ∑ l ∈ Finset.range up.length, sgn up.val[l]! * ((v l)[c]! : ℕ) ⦄ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k s hk q
      rw [Glaze.loop_turn]
      by_cases more : s.2.2.2.2.2.val < 1536
      · obtain ⟨l, hl, short⟩ := q.2.2.2.2.1 more
        have : k < T l := by
          by_contra c
          rw [hT l hl _ (by omega), (below_some (e l hl)).1] at short; omega
        have := Finset.le_sup (f := T) (Finset.mem_range.2 hl)
        refine spec_bind (turn_spec hx f up hu g k s q more) ?_
        rintro _ ⟨s', rfl, q'⟩
        exact ih (n - 1) (by omega) (k + 1) s' (by omega) q'
      · obtain ⟨x, o, b, c, left, least⟩ := s
        simp only [nonce.late.add_loop0.body, values, bind_tc_ok]
        rw [if_neg (by dsimp only at more; scalar_tac)]
        simp only [bind_tc_ok, spec_ok]
        refine q.2.1.congr fun c _ => congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
        rw [if_neg (Nat.not_lt_zero _), got_full (e l (Finset.mem_range.1 hl)) fun s => more (q.2.2.2.2.2 ⟨l, Finset.mem_range.1 hl, s⟩)]
  exact key _ 0 _ le_rfl (first h up h0 hu out ho)

end Late
end Refine.Pingo
