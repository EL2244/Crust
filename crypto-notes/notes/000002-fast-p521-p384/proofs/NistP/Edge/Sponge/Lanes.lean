import NistP.Edge.Sponge.WordsSound
import NistP.Edge.Sponge.Round
import NistP.Edge.Layers
set_option linter.deprecated false
/-!
# Code that permutes states of Keccak, one or several side by side

Word `j` of lane `i` after `r` rounds is variable number `(25 r + j) N + i`.  The evaluator replaces a stored term by this name if it
is the round of the names of the round before.
-/
namespace NistP.Edge.Words
open NistP.Hash NistP.Hash.Keccak Sponge

def Term.rol (x : Term) (n : Nat) : Term := .or (.shl x n) (.shr x (64 - n))

def planeT (b0 b1 b2 b3 b4 : Term) : List Term :=
  [.xor b0 (.and (.not b1) b2), .xor b1 (.and (.not b2) b3), .xor b2 (.and (.not b3) b4), .xor b3 (.and (.not b4) b0),
   .xor b4 (.and (.not b0) b1)]

def planesT (a : Nat → Term) (rc : Nat) : List Term :=
  let c := fun x => Term.xor (.xor (.xor (.xor (a x) (a (x + 5))) (a (x + 10))) (a (x + 15))) (a (x + 20))
  let d := fun x => Term.xor (c ((x + 4) % 5)) ((c ((x + 1) % 5)).rol 1)
  let take := fun i n => Term.rol (.xor (a i) (d (i % 5))) n
  let e := planeT (.xor (a 0) (d 0)) (take 6 44) (take 12 43) (take 18 21) (take 24 14) ++
    planeT (take 3 28) (take 9 20) (take 10 3) (take 16 45) (take 22 61) ++
    planeT (take 1 1) (take 7 6) (take 13 25) (take 19 8) (take 20 18) ++
    planeT (take 4 27) (take 5 36) (take 11 10) (take 17 15) (take 23 56) ++
    planeT (take 2 62) (take 8 55) (take 14 39) (take 15 41) (take 21 2)
  .xor (e.getD 0 default) (.const rc) :: e.tail

theorem planesT_den (σ : Nat → UInt64) (a : Nat → Term) (rc : Nat) :
    (planesT a rc).map (·.den σ) = Sponge.round ((List.range 25).map fun j => (a j).den σ) (UInt64.ofNat rc) := by
  rw [← planes_eq _ (by simp)]; rfl

def Term.left : Term → Nat
  | .var i => i
  | .const _ => 0
  | .not a | .xor a _ | .and a _ | .or a _ | .shl a _ | .shr a _ => a.left

def rcs : List Nat := roundConstants.map (·.toNat)

def nameOf (N : Nat) (j : Nat) (t : Term) : Term :=
  let r := t.left / (25 * N)
  if r < 24 ∧ j < 25 * N ∧ ((planesT (fun k => .var ((25 * r + k) * N + j % N)) (rcs.getD r 0)).getD (j / N) default).beq t then
    .var (25 * (r + 1) * N + j) else t

def rounds (r : Nat) (a : Keccak.State) : Keccak.State := (roundConstants.take r).foldl Sponge.round a

theorem rounds_succ {r : Nat} (h : r < 24) (a : Keccak.State) :
    rounds (r + 1) a = Sponge.round (rounds r a) (UInt64.ofNat (rcs.getD r 0)) := by
  have : r < roundConstants.length := h
  rw [rounds, List.take_succ_eq_append_getElem this, List.foldl_append, List.foldl_cons, List.foldl_nil, rcs,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this, Option.map_some, Option.getD_some, UInt64.ofNat_toNat]
  rfl

theorem length_rounds' (r : Nat) {a : Keccak.State} (h : a.length = 25) : (rounds r a).length = 25 := length_rounds _ _ h

/-- The values of the names. -/
def states (N : Nat) (A : Nat → Keccak.State) (n : Nat) : UInt64 := (rounds (n / (25 * N)) (A (n % N))).getD (n / N % 25) 0

theorem states_at {N : Nat} (A : Nat → Keccak.State) (r : Nat) {k i : Nat} (hk : k < 25) (hi : i < N) :
    states N A ((25 * r + k) * N + i) = (rounds r (A i)).getD k 0 := by
  have e : ((25 * r + k) * N + i) / N = 25 * r + k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [states, Nat.mul_comm 25 N, ← Nat.div_div_eq_div_mul, e, Nat.mul_add_mod_of_lt hi,
    show (25 * r + k) / 25 = r by omega, show (25 * r + k) % 25 = k by omega]

theorem nameOf_den {N : Nat} {A : Nat → Keccak.State} (hA : ∀ i, (A i).length = 25) (j : Nat) (t : Term) :
    (nameOf N j t).den (states N A) = t.den (states N A) := by
  unfold nameOf
  dsimp only
  split
  · rename_i h
    generalize t.left / (25 * N) = r at h
    obtain ⟨hr, hj, h⟩ := h
    obtain rfl := Term.eq_of_beq h
    have hN : 0 < N := by rcases N with _ | N <;> omega
    have hq : j / N < 25 := Nat.div_lt_of_lt_mul (by omega)
    have hi := Nat.mod_lt j hN
    have := congrArg (·.getD (j / N) 0) (planesT_den (states N A) (fun k => .var ((25 * r + k) * N + j % N)) (rcs.getD r 0))
    have e : (List.range 25).map (fun k => (Term.var ((25 * r + k) * N + j % N)).den (states N A)) = rounds r (A (j % N)) := by
      apply List.ext_getElem (by simp [length_rounds' r (hA _)])
      intro k h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp [Term.den, states_at A r h1 hi, List.getD_eq_getElem?_getD, h2]
    rw [e, ← rounds_succ hr, ← states_at A _ hq hi, Nat.add_mul, Nat.add_assoc, Nat.div_add_mod'] at this
    rw [Term.den, ← this]
    have l : j / N < (planesT (fun k => .var ((25 * r + k) * N + j % N)) (rcs.getD r 0)).length := hq
    generalize planesT _ _ = T at l
    simp [List.getD_eq_getElem?_getD, l]
  · rfl

/-- The states side by side, word by word. -/
def weave (N : Nat) (A : Nat → Keccak.State) : List UInt64 := (List.range (25 * N)).map fun n => (A (n % N)).getD (n / N) 0

theorem states_level {N : Nat} (A : Nat → Keccak.State) (r : Nat) :
    ((List.range (25 * N)).map fun n => Term.var (25 * r * N + n)).map (·.den (states N A)) = weave N fun i => rounds r (A i) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro n hn
  have hn : n < 25 * N := by simpa using hn
  have hN : 0 < N := by rcases N with _ | N <;> omega
  have := states_at A r (Nat.div_lt_of_lt_mul (show n < N * 25 by omega)) (Nat.mod_lt n hN)
  rwa [Nat.add_mul, Nat.add_assoc, Nat.div_add_mod'] at this

theorem length_weave (N : Nat) (A : Nat → Keccak.State) : (weave N A).length = 25 * N := by simp [weave]

def int32 : Ty := ⟨32, true, false⟩

/-- The loop over the rounds, two at a time. -/
def looped (r : Nat) (b : Code) : Code :=
  .seq (.set r (.num 0)) (.loop (.seq (.ite (.bin .lt int32 (.get r) (.num 24)) .unset .brk) b) (.set r (.bin .add int32 (.get r) (.num 2))))

/-- With variable `x` at the states, `r` at `2 k` and the constants in block `g`, the code does two rounds and leaves these variables
and those of `kept` as they are. -/
def turn (N nv g x r : Nat) (kept : List Nat) (b : Code) (k : Nat) : Bool :=
  let V := (x, .ptr 0 0 (8 * (25 * N)) 0) :: (r, .num (2 * k)) :: kept.map (·, .keep)
  ends ⟨nv, 2, [(g, 1)], nameOf N⟩ b
    (start nv V (25 * N) (fun n => some (.var (25 * (2 * k) * N + n))) 24 fun r => some (.const (rcs.getD r 0)))
    ((List.range (25 * N)).map fun n => Term.var (25 * (2 * (k + 1)) * N + n)) V

/-- `q` is `p`, perhaps with other bounds around the `n` bytes. -/
def Like (m : Mem) (p : Ptr) (n : Nat) (q : Ptr) : Prop :=
  q.blk = p.blk ∧ q.off = p.off ∧ q.lo ≤ p.off ∧ p.off + n ≤ q.hi ∧ q.hi ≤ m.extent p.blk

theorem mem_of_lookup' {β : Type} {f : Nat} {F : β} : ∀ {l : List (Nat × β)}, l.lookup f = some F → (f, F) ∈ l
  | [], h => by cases h
  | (g, G) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (mem_of_lookup' h)

theorem looped_sound {N nv g x r kept b} (h : ∀ k, k < 12 → turn N nv g x r kept b k = true) (hr : r < nv ∧ r ≠ x ∧ r ∉ kept)
    {P X ρ γ v m Q J} {A : Nat → Keccak.State} {p : Ptr} {al : Nat}
    (hA : ∀ i, (A i).length = 25) (hv : v.size = nv) (hx : v[x]? = some (.ptr p))
    (before : ∀ y ∈ kept, ∃ w : Val, v[y]? = some w ∧ w.before m.size = true)
    (room : m.room p (8 * (25 * N)) 8 = true) (read : m.read p (8 * (25 * N)) = bytes (words (weave N A)))
    (data : m.Data (γ g) al (bytes (words roundConstants))) (hal : al % 8 = 0)
    (K : ∀ w v', v'.size = nv → (∀ y ∈ kept, v'[y]? = v[y]?) → (∃ q, v'[x]? = some (.ptr q) ∧ Like m p (8 * (25 * N)) q) →
      Q w v' (m.write p (bytes (words (weave N fun i => permute (A i)))))) : Wp P X ((looped r b).rename ρ γ) v m Q J := by
  have l : (bytes (words roundConstants)).length = 8 * 24 := by simp [length_words]; rfl
  have ⟨f1, f2, f3, f4⟩ := Ly.ok_facts (Ly.room_ok room)
  have ne := Mem.ne_of_opened (Ly.room_opened room) (Ly.data_opened data)
  have len (k : Nat) : (bytes (words (weave N fun i => rounds k (A i)))).length = 8 * (25 * N) := by simp [length_words, length_weave]
  refine Wp.seq (Wp.set (Wp.num ⟨by omega, Wp.loop (fun k v' m' => k ≤ 12 ∧ v'.size = nv ∧ (∀ y ∈ kept, v'[y]? = v[y]?) ∧
    v'[r]? = some (.int (2 * k)) ∧ (∃ q, v'[x]? = some (.ptr q) ∧ Like m p (8 * (25 * N)) q) ∧
    m' = m.write p (bytes (words (weave N fun i => rounds (2 * k) (A i))))) (12 - ·) (a := 0) ?_ ?_⟩))
  · refine ⟨by omega, by simpa using hv, fun y hy => ?_, by simp [hv, hr.1], ⟨p, ?_, rfl, rfl, f2, f3, f4⟩, ?_⟩
    · rw [Array.getElem?_setIfInBounds, if_neg (fun e : r = y => hr.2.2 (e ▸ hy))]
    · rw [Array.getElem?_setIfInBounds, if_neg hr.2.1, hx]
    · exact (read ▸ Mem.write_read m p _).symm
  rintro k v' _ ⟨hk, a1, a2, a3, ⟨q, a4, q1, q2, q3, q4, q5⟩, rfl⟩
  refine Wp.seq (Wp.ite (Wp.bin (Wp.get ?_)))
  rw [a3]
  refine Wp.num ?_
  simp only [Nat'_int]
  rw [Op.lt_small (by simp [int32]; omega) (by simp [int32])]
  by_cases c : k < 12
  case neg =>
    obtain rfl : k = 12 := by omega
    exact Wp.brk (K _ _ a1 a2 ⟨q, a4, q1, q2, q3, q4, q5⟩)
  simp only [show 2 * k < 24 by omega, decide_true, Bool.toNat_true, Opt_some, Val.truth]
  refine Wp.unset (ends_sound (h k c) (states N A) (p := q) (q := ⟨γ g, 0, 8 * 24, 0⟩) a1 ?_ ?_ (q1 ▸ ne) ?_ (nameOf_den hA) ?_ ?_ ?_ fun w v2 a e => ?_)
  · rw [Mem.room_iff, Mem.ok_iff, q1, q2]
    exact ⟨⟨by simpa using f1, q3, q4, by simpa using q5, by simpa using Ly.ok_aligned (Ly.room_ok room)⟩, by simpa using Ly.room_opened room⟩
  · exact Ly.ok_intro (by simpa using Ly.data_size data) (Nat.le_refl _) ⟨Nat.le_refl _, Nat.le_refl _, by simp [Ly.data_extent data, l]⟩
      (Ly.aligned_write (Ly.aligned_at (Ly.data_aligned data) ⟨rfl, hal, rfl⟩))
  · intro g' k e
    simp only [List.lookup] at e; split at e <;> cases e; simp_all
  · rintro j _ hj ⟨⟩ i hi
    have lv := congrArg (·.getD j 0) (states_level (N := N) A (2 * k))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some] at lv
    rw [words_of_read (w := weave N fun i => rounds (2 * k) (A i)) ?_ (by rwa [length_weave]) hi, lv, List.getD_eq_getElem?_getD]
    rw [length_weave, Ly.read_within ⟨q1, by omega, by rw [len]; omega⟩ (by rw [len]; omega), slice_all (by omega) (len _).symm]
  · rintro j _ hj ⟨⟩ i hi
    have hj' : j < roundConstants.length := hj
    rw [words_of_read (p := ⟨γ g, 0, 8 * 24, 0⟩) (w := roundConstants) (Ly.read_apart (.inl ne.symm) (l ▸ Ly.data_read data :)) hj' hi,
      Term.den, rcs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
      Option.map_some, Option.getD_some, Option.getD_some, UInt64.ofNat_toNat]
  · intro y w e
    have e := mem_of_lookup' e
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_map] at e
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hy, rfl, rfl⟩
    · exact ⟨_, a4, ⟨q, rfl, rfl, rfl, by simp [two]; omega, by simp [two]; omega, by simp [cap, two, q1, q5], Nat.le_refl _, Nat.zero_lt_two⟩, nofun⟩
    · exact ⟨_, a3, rfl, nofun⟩
    · obtain ⟨w, b1, b2⟩ := before _ hy
      exact ⟨w, (a2 _ hy).trans b1, trivial, fun _ => by simpa using b2⟩
  · obtain ⟨_, r1, rfl, -⟩ := e (r, _) (.tail _ (.head _))
    obtain ⟨_, x1, ⟨q', rfl, b1, b2, b3, b4, b5, -⟩, -⟩ := e _ (.head _)
    simp only [two, cap, ite_true, Nat.zero_lt_two, Mem.extent_write, Nat.add_zero] at b1 b2 b3 b4 b5 r1 x1
    refine Wp.set (Wp.bin (Wp.get ?_))
    rw [r1]
    refine Wp.num ?_
    simp only [Nat'_int]
    rw [Op.add_small (by simp [int32]; omega) (by simp [int32]) (by simp [int32]; omega)]
    refine ⟨by omega, k + 1, by omega, by omega, by simpa using a, fun y hy => ?_, by simp [a, hr.1]; omega,
      ⟨q', ?_, by omega, by omega, by omega, by omega, q1 ▸ b5⟩, ?_⟩
    · rw [Array.getElem?_setIfInBounds, if_neg (fun e : r = y => hr.2.2 (e ▸ hy)), ← a2 y hy]
      obtain ⟨z, c, -, d⟩ := e (y, .keep) (by simp [hy]); rw [c]; exact (d rfl).symm
    · rw [Array.getElem?_setIfInBounds, if_neg hr.2.1, x1]
    · rw [states_level, Mem.write_ptr _ _ q1 q2]
      exact Ly.write_over ⟨rfl, Nat.le_refl _, by rw [len, len]; omega⟩ rfl

end NistP.Edge.Words
