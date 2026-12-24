import Proof.Top.Backs
import Proof.Top.SoundCall
/-! # The contracts of the Keccak routines in the form of `TCB/Hashing.lean` -/
namespace PQ
open Isa (W bytesOf)
open Spec.Keccak (real little lanes State roundConstants permute absorbBlock)

/-- The contracts agree on strings of the sizes of the signature. -/
structure Meaning.Same (μ ν : Meaning) : Prop where
  sig : μ.sig = ν.sig
  pre : μ.pre = ν.pre
  shows : μ.shows = ν.shows
  post : ∀ i o, i.map (·.length) = μ.sig.inSizes → o.map (·.length) = μ.sig.outSizes → (μ.post i o ↔ ν.post i o)

variable {μ ν : Meaning}

theorem Meaning.Same.obeyed (h : μ.Same ν) {X Λ f} (k : Obeys X f ν ∧ Shows Λ f ν) : Obeys X f μ ∧ Shows Λ f μ := by
  obtain ⟨g, p, q, s, _⟩ := μ
  obtain ⟨_, _, q', _, _⟩ := ν
  obtain ⟨rfl, rfl, rfl, h⟩ : g = _ ∧ p = _ ∧ s = _ ∧ _ := ⟨h.sig, h.pre, h.shows, h.post⟩
  refine ⟨fun m args fits a b => ?_, k.2⟩
  obtain ⟨i, o, v, m', f, e, post, oc, st, r⟩ := k.1 m args fits a b
  exact ⟨i, o, v, m', f, e, (h i o (fills_sizes fits f) (Top.out_sizes fits oc st)).2 post, oc, st, r⟩

theorem Meaning.Same.has (h : μ.Same ν) {B : Build} {f} (k : B.Has f μ) : B.Has f ν := by
  obtain ⟨g, p, q, s, _⟩ := μ
  obtain ⟨_, _, q', _, _⟩ := ν
  obtain ⟨rfl, rfl, rfl, h⟩ : g = _ ∧ p = _ ∧ s = _ ∧ _ := ⟨h.sig, h.pre, h.shows, h.post⟩
  obtain ⟨a, b, x, hx, c, e, l, k⟩ := k
  refine ⟨a, b, x, hx, c, e, l, fun env ld => ?_⟩
  obtain ⟨T, k⟩ := k env ld
  refine ⟨T, fun β x s u lay lo pre px => ?_⟩
  obtain ⟨s', y, st, po, post, r⟩ := k β x s u lay lo pre px
  exact ⟨s', y, st, po, (h _ _ (sizes_cut ..) (sizes_cut ..)).1 post, r⟩

theorem Meaning.Same.total (h : μ.Same ν) (k : μ.Total) : ν.Total := fun i l p =>
  let ⟨o, a, b⟩ := k i (h.sig ▸ l) (h.pre ▸ p); ⟨o, h.sig ▸ a, (h.post i o (h.sig ▸ l) a).1 b⟩

theorem hashing_total {π π' : Perm} {n l} (k : (@Meaning.hashing π μ n l).Total) : (@Meaning.hashing π' μ n l).Total := fun i li p => by
  obtain ⟨o, a, b, -⟩ := k i li p
  replace a : o.map (·.length) = μ.sig.outSizes := a
  by_cases c : n ≤ o.length
  · have t : (o.take n).length = n := by simp [c]
    refine ⟨o.take n ++ cut _ _, ?_, by rw [List.take_left' t]; exact b, List.drop_left' t⟩
    rw [List.map_append, sizes_cut, List.map_take, a]; exact List.take_append_drop ..
  · have : μ.sig.outSizes.drop n = [] := List.drop_of_length_le (by rw [← a]; simp; omega)
    exact ⟨o, a, b, by rw [this, List.drop_of_length_le (by omega)]; rfl⟩

def Fixed (ν : Perm → Meaning) : Prop := ∀ π, ν π = ν real
def Hashed (ν : Perm → Meaning) : Prop :=
  ∃ x : Meaning × Nat × List (StateTerm × Nat), Small x.1.sig x.2.2 ∧ ∀ π : Perm, (ν π).Same (x.1.hashing x.2.1 x.2.2)

/-- Contracts for each round function that can be put in the form of `Routines`. -/
structure Build.Formed (B : Build) (P : Bytes → Prop) (C : Bytes → Bytes → Prop) (R : Perm → String → Meaning → Prop) : Prop where
  form : ∀ π f μ, R π f μ → ∃ ν : Perm → Meaning, μ = ν π ∧ (∀ π, R π f (ν π)) ∧ (Fixed ν ∨ Hashed ν ∧ B.Has f (ν real))
  backs : ∀ f μ, R real f μ → B.Backs P C f μ
  total : ∀ f μ, R real f μ → μ.Total ∧ μ.sig.tidy = true
  one : ∀ π f μ μ' m m' args, R π f μ → R π f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ'

theorem Build.Formed.routines {B : Build} {P C R} (h : B.Formed P C R) : ∃ Q : Routines, (∀ f μ, Q.at real f μ → B.Backs P C f μ) ∧
    (∀ π f μ, Q.at π f μ → (μ.Total ∧ μ.sig.tidy = true) ∧ ∃ ν, R π f ν ∧ ν.Same μ) ∧
    (∀ π f μ μ' m m' args, Q.at π f μ → Q.at π f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ') ∧
    ∀ π f μ, R π f μ → ∃ ν, Q.at π f ν ∧ μ.Same ν := by
  obtain ⟨form, backs, total, one⟩ := h
  classical
  let F (f : String) (ν : Perm → Meaning) := (∀ π, R π f (ν π)) ∧ (Fixed ν ∨ Hashed ν ∧ B.Has f (ν real))
  let Q : Routines := ⟨fun f μ => ∃ ν, F f ν ∧ Fixed ν ∧ μ = ν real, fun f μ n l => ∃ ν, F f ν ∧ ¬Fixed ν ∧ ∃ h : Hashed ν, (μ, n, l) = h.choose,
    fun _ _ _ _ ⟨_, _, _, h, e⟩ => (e ▸ h.choose_spec :).1⟩
  let c (ν : Perm → Meaning) (π : Perm) : Meaning :=
    if Fixed ν then ν real else if h : Hashed ν then h.choose.1.hashing h.choose.2.1 h.choose.2.2 else ν real
  have at' : ∀ π f μ, Q.at π f μ ↔ ∃ ν, F f ν ∧ μ = c ν π := fun π f μ => by
    refine ⟨?_, fun ⟨ν, a, e⟩ => ?_⟩
    · rintro (⟨ν, a, b, rfl⟩ | ⟨_, _, _, ⟨ν, a, b, h, e⟩, rfl⟩)
      · exact ⟨ν, a, (if_pos b).symm⟩
      · exact ⟨ν, a, by rw [show c ν π = _ from (if_neg b).trans (dif_pos h), ← e]⟩
    · by_cases b : Fixed ν
      · exact .inl ⟨ν, a, b, e.trans (if_pos b)⟩
      · have h := (a.2.resolve_left b).1
        exact .inr ⟨_, _, _, ⟨ν, a, b, h, rfl⟩, e.trans ((if_neg b).trans (dif_pos h))⟩
  have same : ∀ f ν, F f ν → ∀ π, (ν π).Same (c ν π) ∧ (c ν π).sig = (c ν real).sig := fun f ν a π => by
    by_cases b : Fixed ν
    · simp only [c, if_pos b, b π]; exact ⟨⟨rfl, rfl, rfl, fun _ _ _ _ => .rfl⟩, trivial⟩
    · have h := (a.2.resolve_left b).1
      simp only [c, if_neg b, dif_pos h]; exact ⟨h.choose_spec.2 π, rfl⟩
  have sig : ∀ f ν, F f ν → ∀ π π', (c ν π).sig = (ν π').sig := fun f ν a π π' =>
    (same f ν a π).2.trans ((same f ν a π').1.sig.trans (same f ν a π').2).symm
  refine ⟨Q, fun f μ h => ?_, fun π f μ h => ?_, fun π f μ μ' m m' args h h' x y => ?_, fun π f μ r => ?_⟩
  · obtain ⟨ν, a, rfl⟩ := (at' ..).1 h
    by_cases b : Fixed ν
    · simp only [c, if_pos b]; exact backs _ _ (a.1 _)
    · exact .inl ((same f ν a _).1.has (a.2.resolve_left b).2)
  · obtain ⟨ν, a, rfl⟩ := (at' ..).1 h
    have t := total _ _ (a.1 real)
    refine ⟨⟨?_, sig f ν a π real ▸ t.2⟩, _, a.1 π, (same f ν a π).1⟩
    have := (same f ν a real).1.total t.1
    by_cases b : Fixed ν
    · simp only [c, if_pos b]; exact t.1
    · have h := (a.2.resolve_left b).1
      simp only [c, if_neg b, dif_pos h] at this ⊢; exact hashing_total this
  · obtain ⟨ν, a, rfl⟩ := (at' ..).1 h
    obtain ⟨ν', a', rfl⟩ := (at' ..).1 h'
    rw [show ν = ν' from funext fun π' => one π' f _ _ m m' args (a.1 _) (a'.1 _) (sig f ν a π π' ▸ x) (sig f ν' a' π π' ▸ y)]
  · obtain ⟨ν, rfl, a⟩ := form π f μ r
    exact ⟨_, (at' ..).2 ⟨ν, a, rfl⟩, (same f ν a π).1⟩

theorem Build.Formed.proved {B : Build} {P C R api} (h : B.Formed P C R) (stands : ∀ e ∈ Top.called B.text, B.Stands P C e.1 e.2)
    (blind : Blind (Top.linked B.text) R api) : B.Proved api :=
  let ⟨Q, a, b, c, d⟩ := h.routines
  let ⟨s, k⟩ := blind
  ⟨P, C, Q, a, stands, fun π => obeyed (fun f μ h => (b π f μ h).1) (c π),
    s, fun π X Λ o => k π X Λ fun f μ r => let ⟨ν, q, e⟩ := d π f μ r; e.obeyed (o f ν q)⟩

namespace Top
open PQ.Keccak

def rounding (l : List W) (t : StateTerm) : StateTerm := l.foldl .round t
def wordTerm (p : Nat) : StateTerm × Nat := (.xor .zero [8 * p], 0)

def slotTerm (q : Pool) (r count j : Nat) : Nat → StateTerm
  | 0 => .xor .zero ((List.range 25).map fun i => 8 * q.place i j)
  | b + 1 => rounding roundConstants
    (.xor (slotTerm q r count j b) (if j < 2 then (List.range r).map fun i => 8 * (q.size + r * (count * j + b) + i) else []))

def finalLanes (q : Pool) (r n count : Nat) (places : List Nat) : List (StateTerm × Nat) :=
  places.map fun p => match q.find n p with
    | some (j, i) => (slotTerm q r count j count, i)
    | none => wordTerm p

def runLanes (q : Pool) (n : Nat) (lost : List Nat) (count step : Nat) : List (StateTerm × Nat) :=
  finalLanes q 17 n count (q.without lost) ++ (List.range n).flatMap fun j => (List.range ((step * (count - 1) + 168) / 8)).map fun w =>
    let b := min (8 * w / step) (count - 1)
    (slotTerm q 17 count j (b + 1), w - b * (step / 8))

def chainLanes (q : Pool) (n : Nat) (lost : List Nat) (count : Nat) : List (StateTerm × Nat) :=
  finalLanes q 17 n count (q.without lost) ++ (List.range n).flatMap fun j => (List.range 8).map (slotTerm q 17 count j count, ·)

/-- The state at offset `o` plus the `k` words after it. -/
def mixing (o k : Nat) : StateTerm := .xor (.xor .zero ((List.range 25).map (o + 8 * ·))) ((List.range k).map (o + 200 + 8 * ·))

def rotating (f : Nat → Nat) (r : Nat) (t : StateTerm) : StateTerm := if r = 0 ∨ r = 24 then t else .rotate t (owed.map f)
def roundsTerm (r r' : Nat) (t : StateTerm) : StateTerm :=
  rotating (64 - ·) r' (rounding ((roundConstants.take r').drop r) (rotating id r t))

def Common.brief : Common → Bool
  | .run _ _ _ count step => count ≤ 20 && step < 1024
  | .skip _ _ flags _ count step => count ≤ 20 && step < 1024 && flags ≤ 3
  | .chain _ _ _ count | .one _ _ count => count ≤ 20
  | _ => true

theorem size_rounding : ∀ (l : List W) (t : StateTerm), (rounding l t).size = t.size + l.length
  | [], _ => rfl
  | c :: r, t => (size_rounding r (.round t c)).trans (by simp [StateTerm.size]; omega)

theorem size_slot (q r count j) : ∀ b, (slotTerm q r count j b).size = 2 + 25 * b
  | 0 => rfl
  | b + 1 => by rw [slotTerm, size_rounding, StateTerm.size, size_slot q r count j b]; rfl

theorem size_final {q r n count places} (h : count ≤ 20) : ∀ e ∈ finalLanes q r n count places, e.1.size ≤ 512 := fun e he => by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
  split
  · rw [size_slot]; omega
  · exact (by decide : 2 ≤ 512)

theorem size_run {q n lost count step} (h : count ≤ 20) : ∀ e ∈ runLanes q n lost count step, e.1.size ≤ 512 := fun e he => by
  rcases List.mem_append.1 he with he | he
  · exact size_final h e he
  · simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨_, -, _, -, rfl⟩ := he
    rw [size_slot]; omega

theorem size_chain {q n lost count} (h : count ≤ 20) : ∀ e ∈ chainLanes q n lost count, e.1.size ≤ 512 := fun e he => by
  rcases List.mem_append.1 he with he | he
  · exact size_final h e he
  · simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨_, -, _, -, rfl⟩ := he
    rw [size_slot]; omega

theorem small_one {a64 s r count} (h : count ≤ 20) : Small (oneSig a64 s r count) (finalLanes (lone a64) r 1 count (List.range 25)) :=
  ⟨Nat.le_succ 1, by simp [oneSig, Param.both, Param.input]; omega, size_final h⟩

theorem zero_at (k : Nat) : Spec.Keccak.zero.getD k 0 = 0 := by
  simp only [Spec.Keccak.zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem word_at {b : Bytes} (h : b.length % 8 = 0) (j : Nat) : BitVec.ofNat 64 (little ((b.drop (8 * j)).take 8)) = (toWords b).getD j 0 := by
  by_cases c : j < b.length / 8
  · simp [toWords, c]
  · rw [List.drop_of_length_le (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [toWords]; omega)]; rfl

theorem Worded.flat {g : Sig} (h : Worded g) {i : List Bytes} (l : i.map (·.length) = g.inSizes) : i.flatten.length % 8 = 0 := by
  rw [List.length_flatten, show i.map List.length = _ from l, h.2]; omega

theorem getD_range (f : Nat → W) (n k : Nat) : ((List.range n).map f).getD k 0 = if k < n then f k else 0 := by
  split <;> simp [*]

theorem bytesOf_state (a : State) (k : Nat) (r : List W) (h : k ≤ 25) :
    bytesOf ((List.range k).map (a.getD · 0) ++ r) (8 * k) = (stateBytes a).take (8 * k) := by
  rw [bytesOf_words _ (by simp), List.map_append, List.take_left' (by simp), stateBytes_eq, show 25 = k + (25 - k) by omega, List.range_add,
    List.map_append, List.flatten_append, List.take_left' (by rw [length_flatten8 (by simp)]; simp), List.map_map]; rfl

variable [Perm] {b : Bytes}

theorem eval_rounding : ∀ (l : List W) (t : StateTerm), (rounding l t).eval b = l.foldl Perm.round (t.eval b)
  | [], _ => rfl
  | c :: r, t => eval_rounding r (.round t c)

theorem eval_xor (t : StateTerm) (f : Nat → Nat) (n : Nat) : (StateTerm.xor t ((List.range n).map f)).eval b =
    (List.range 25).map fun k => (t.eval b).getD k 0 ^^^ if k < n then BitVec.ofNat 64 (little ((b.drop (f k)).take 8)) else 0 :=
  List.map_congr_left fun k _ => by split <;> simp [*]

theorem eval_slot (h : b.length % 8 = 0) (q : Pool) (r count j : Nat) : ∀ n, (slotTerm q r count j n).eval b = q.after r count (toWords b) j n
  | 0 => by
    rw [slotTerm, eval_xor, Pool.after, Pool.state]
    exact List.map_congr_left fun k hk => by rw [if_pos (List.mem_range.1 hk), word_at h, StateTerm.eval, zero_at]; exact BitVec.zero_xor
  | n + 1 => by
    rw [slotTerm, eval_rounding, Pool.after, ← eval_slot h q r count j n, permute, xorIn]
    congr 1
    split
    · rw [eval_xor]; exact List.map_congr_left fun k _ => by rw [section_, getD_range, word_at h]
    · rfl

theorem eval_final (h : b.length % 8 = 0) (q : Pool) (r n count places) :
    (finalLanes q r n count places).map (fun e => (e.1.eval b).getD e.2 0) = q.final r n count (toWords b) places := by
  simp only [finalLanes, Pool.final, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp]
  rcases q.find n p with _ | ⟨j, i⟩
  · rw [← word_at h]; simp [wordTerm, StateTerm.eval, Spec.Keccak.zero]
  · simp only [eval_slot h]

omit [Perm] in
theorem onWords_hashed {g : Sig} {P} (w : Worded g) (f : Perm → List W → List W) (l : List (StateTerm × Nat)) (s : Small g l)
    (h : ∀ (π : Perm) (b : Bytes), b.length % 8 = 0 → l.map (fun e => (e.1.eval b).getD e.2 0) = f π (toWords b)) :
    Hashed fun π => onWords g (fun x y => y = f π x) P :=
  ⟨({ sig := g, pre i := P (toWords i.flatten), post _ _ := True }, 0, l), s, fun π => ⟨rfl, rfl, rfl, fun i o li _ => by
    simp only [onWords, Meaning.hashing, exists_eq_left, true_and, List.drop_zero, h π _ (w.flat li)]⟩⟩

omit [Perm] in
theorem Common.formed (s : Nat) {c : Common} (b : c.brief = true) : Fixed (@Common.meaning · s c) ∨ Hashed (@Common.meaning · s c) := by
  cases c <;> simp only [brief, Bool.and_eq_true, decide_eq_true_eq] at b
  case run q n lost count step =>
    refine .inr <| onWords_hashed (P := fun _ => True) (@worded_run q s n lost count step) (@runResult · q n lost count step) (runLanes q n lost count step)
      ⟨?_, ?_, size_run b.1⟩ fun _ _ h => by
      simp only [runLanes, runResult, List.map_append, eval_final h, List.map_flatMap, List.map_map, Function.comp_def, eval_slot h]
    all_goals simp only [runSig]; split <;> simp [Pool.param, outputs, Param.input, Param.unused] <;> omega
  case skip q n f l count step =>
    refine .inr <| onWords_hashed (P := fun x => ∀ j ∈ l, Zeros q count x j) (@worded_skip q s n f count step) (@runResult · q n [] count step)
      (runLanes q n [] count step) ⟨?_, ?_, size_run b.1.1⟩ fun _ _ h => by
      simp only [runLanes, runResult, List.map_append, eval_final h, List.map_flatMap, List.map_map, Function.comp_def, eval_slot h]
    all_goals simp only [skipSig, runSig]; split <;> simp [Pool.param, outputs, Param.input, Param.unused] <;> omega
  case chain q n lost count =>
    refine .inr <| onWords_hashed (P := fun _ => True) (@worded_chain q s n lost count) (@chainResult · q n lost count) (chainLanes q n lost count)
      ⟨?_, ?_, size_chain b⟩ fun _ _ h => by
      simp only [chainLanes, chainResult, List.map_append, eval_final h, List.map_flatMap, List.map_map, Function.comp_def, eval_slot h]
    all_goals simp [chainSig, Pool.param, outputs, Param.input, List.filterMap_replicate] <;> omega
  case one a64 r count =>
    exact .inr <| onWords_hashed (P := fun _ => True) (@worded_one a64 s r count) (@oneResult · a64 r count) _ (small_one b) fun _ _ h => eval_final h ..
  all_goals exact .inl fun _ => rfl

theorem eval_mixing {u x y : Bytes} {k : Nat} (hx : x.length = 200) (hy : y.length = 8 * k) :
    (mixing u.length k).eval (u ++ (x ++ y)) = List.zipWith (· ^^^ ·) (lanes x) (lanes y) := by
  rw [mixing, eval_xor, eval_xor, lanes, lanes, List.zipWith_map, List.zipWith_self]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [getD_range, if_pos hj, if_pos hj, StateTerm.eval, zero_at, show ∀ w : W, 0 ^^^ w = w from fun _ => BitVec.zero_xor, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega), Nat.add_assoc, ← List.drop_drop, List.drop_left,
    ← List.drop_drop, List.drop_left' hx]
  split
  · rfl
  · rw [List.drop_of_length_le (l := y) (by omega)]; rfl

theorem eval_rounds (r r' : Nat) (t : StateTerm) : (roundsTerm r r' t).eval b = rounds r r' (t.eval b) := by
  have l : ∀ r t, (rotating id r t).eval b = rotated BitVec.rotateLeft r (t.eval b) := fun r t => by
    unfold rotating rotated; split
    · rfl
    · rw [List.map_id]; rfl
  rw [roundsTerm, rounds, ← l, ← eval_rounding]
  unfold rotating rotated; split
  · rfl
  · refine List.map_congr_left fun k hk => ?_
    have : ∀ k ∈ List.range 25, owed.getD k 0 < 64 ∧ (owed.map (64 - ·)).getD k 0 = 64 - owed.getD k 0 := by decide
    obtain ⟨lt, e⟩ := this k hk
    rw [e]
    generalize owed.getD k 0 = n at lt
    generalize List.getD _ k 0 = w
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Bool.cond_eq_ite, decide_eq_true_eq]
    repeat' split
    all_goals first | omega | (simp only [hj, decide_true, Bool.true_and]; congr 1; omega) | (congr 1; omega)

omit [Perm] in
theorem sizes_append {i : List Bytes} {a r} (l : i.map (·.length) = a ++ r) :
    ∃ u v, i = u ++ v ∧ u.length = a.length ∧ u.flatten.length = a.sum ∧ v.map (·.length) = r :=
  let ⟨u, v, e, x, y⟩ := List.map_eq_append_iff.1 l
  ⟨u, v, e, by simp [← x], by rw [List.length_flatten, ← x], y⟩

omit [Perm] in
theorem riding_hashed (μ : Meaning) (st : μ.sig.status = false) (c : Small μ.sig []) (r r' : Nat) : Hashed (@Meaning.riding · μ r r') := by
  let t := roundsTerm r r' (mixing μ.sig.inSizes.sum (if r = 0 then 17 else 0))
  refine ⟨({ Meaning.riding μ r r' with post i o := μ.post (i.take μ.sig.inSizes.length) o }, μ.sig.outSizes.length, (List.range 25).map (t, ·)),
    ⟨?_, ?_, fun e he => ?_⟩, fun π => ⟨rfl, rfl, rfl, fun i o li _ => and_congr_right' ?_⟩⟩
  · have := c.1
    simp only [Meaning.riding]; split <;> simpa [Param.input] using this
  · have := c.2.1
    simp only [Meaning.riding]; split <;> simpa [Param.input] using this
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
    have z : ∀ f r t, (rotating f r t).size ≤ t.size + 1 := fun f r t => by unfold rotating; split <;> simp [StateTerm.size]
    have a := z (64 - ·) r' (rounding ((roundConstants.take r').drop r) (rotating id r (mixing μ.sig.inSizes.sum (if r = 0 then 17 else 0))))
    have b := z id r (mixing μ.sig.inSizes.sum (if r = 0 then 17 else 0))
    rw [size_rounding, List.length_drop, List.length_take, show roundConstants.length = 24 from rfl] at a
    simp only [mixing, StateTerm.size] at a b
    simp only [t, roundsTerm, mixing]; omega
  have so : (@Meaning.riding real μ r r').sig.outSizes = μ.sig.outSizes ++ [200] := by
    simp only [Meaning.riding, Sig.outSizes, st]; split <;> simp [Param.input]
  have si : (Meaning.riding μ r r').sig.inSizes = μ.sig.inSizes ++ 200 :: if r = 0 then [136] else [] := by
    simp only [Meaning.riding, Sig.inSizes]; split <;> simp [Param.input]
  obtain ⟨u, v, rfl, lu, fu, lv⟩ := sizes_append (li.trans si)
  have b := fun a : State => bytesOf_state a 25 [] (Nat.le_refl _)
  simp only [List.append_nil, List.take_of_length_le (Nat.le_of_eq (length_stateBytes _))] at b
  simp only [so, List.drop_left, cut, List.map_map, Function.comp_def, b, t, eval_rounds, ← fu, ← lu, List.flatten_append]
  obtain ⟨x, w, rfl, lx, lw⟩ := List.map_eq_cons_iff.1 lv
  split at lw <;> rename_i z <;> simp only [z, ite_true, ite_false]
  · obtain ⟨y, rfl, ly⟩ := List.map_eq_singleton_iff.1 lw
    have := eval_mixing (u := u.flatten) (k := 17) lx ly
    rw [List.length_flatten] at this
    simp [this]
  · obtain rfl := List.map_eq_nil_iff.1 lw
    have := eval_mixing (u := u.flatten) (y := []) (k := 0) lx rfl
    rw [List.append_nil, List.length_flatten] at this
    simp [this]

end Top

end PQ
