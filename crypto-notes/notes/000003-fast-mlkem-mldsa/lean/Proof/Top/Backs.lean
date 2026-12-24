import Proof.Edge.WipeLoop
import Proof.Top.Families
import Proof.Top.SpongeSound
import Proof.Routine.Sound
import Witness.Top.Witness
/-! # From the statements on words to the contracts on bytes -/
namespace PQ.Top
open Isa (W bytesOf)
open Isa.Core (Program)
open PQ.Keccak

theorem flatten_cut : ∀ (l : List Nat) (x : List W), (∀ n ∈ l, n % 8 = 0) → l.sum ≤ 8 * x.length →
    (cut l x).flatten = ((x.map b8).take (l.sum / 8)).flatten
  | [], _, _, _ => by simp [cut]
  | n :: r, x, h, le => by
    obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k := ⟨n / 8, by have := h n (by simp); omega⟩
    rw [List.sum_cons] at *
    rw [cut, List.flatten_cons, bytesOf_words x (by omega), show (8 * k + 7) / 8 = k by omega,
      flatten_cut r _ (fun n hn => h n (by simp [hn])) (by simp; omega), Nat.mul_add_div (by decide), List.take_add, List.flatten_append, List.map_drop]

theorem toWords_b8 (x : List W) : toWords (x.map b8).flatten = x := by
  have l8 : ∀ y ∈ x.map b8, y.length = 8 := fun y hy => by obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy; simp
  refine List.ext_getElem (by simp [toWords, length_flatten8 l8]) fun i h1 h2 => ?_
  simp [toWords, part_flatten8 l8, h2, little_b8]

/-- The inputs are whole words. -/
def Worded (g : Sig) : Prop := (∀ n ∈ g.inSizes, n % 8 = 0) ∧ g.inSizes.sum = 8 * g.size

theorem Worded.words {g : Sig} (h : Worded g) (x : List W) : toWords (cut g.inSizes (g.words x)).flatten = g.words x := by
  have l : (g.words x).length = g.size := by simp [Sig.words]
  rw [flatten_cut _ _ h.1 (by rw [h.2, l]; exact Nat.le_refl _), h.2, Nat.mul_div_cancel_left _ (by decide),
    List.take_of_length_le (by simp [l]), toWords_b8]

theorem Routine.onWords {p name g P R} (h : Routine p name g P R) (w : Worded g) : PQ.Acts p name (onWords g R P) := by
  obtain ⟨e, f, h1, h3, h4⟩ := h
  refine Means.acts ⟨e, f, h1, fun x hx => ⟨f x, ?_, rfl⟩, fun env hl => (h4 env hl).mono (fun x hx => ?_) fun _ _ => rfl⟩
  · have hx : P _ := hx
    rw [show (Top.onWords g R P).sig = g from rfl, w.words] at hx ⊢; exact h3 x hx
  · have hx : P _ := hx
    rwa [show (Top.onWords g R P).sig = g from rfl, w.words] at hx

theorem worded {g : Sig} (h : ∀ a ∈ g.params, match a with
    | .buffer _ _ l _ _ _ => ∀ s ∈ l, s.1 = 0 ∧ s.2 % 8 = 0
    | .pointers .. => False
    | _ => True) : Worded g := by
  unfold Worded Sig.inSizes Sig.size Sig.ins
  generalize g.arg = f
  generalize g.params = l at h
  suffices k : ∀ j, (∀ n ∈ l.flatMap _, n % 8 = 0) ∧ (l.flatMap _).sum = 8 * ((l.zipIdx j).flatMap _).length from k 0
  induction l with
  | nil => simp
  | cons a r ih =>
    intro j
    obtain ⟨p, q⟩ := ih (fun b hb => h b (by simp [hb])) (j + 1)
    have h0 := h a (by simp)
    simp only [List.flatMap_cons, List.zipIdx_cons, List.mem_append, List.sum_append, List.length_append, q, Nat.mul_add]
    cases a with
    | word | const => exact ⟨fun n hn => hn.elim (fun c => by simp at c <;> omega) (p n), by simp⟩
    | pointers => exact h0.elim
    | buffer _ _ l _ _ _ =>
      dsimp only at h0 ⊢
      refine ⟨fun n hn => hn.elim (fun c => ?_) (p n), congrArg (· + _) ?_⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 c
        have := h0 s hs; omega
      · rw [List.length_map]
        clear h ih p q
        induction l with
        | nil => rfl
        | cons s t ih =>
          have := h0 s (by simp)
          have := ih fun x hx => h0 x (by simp [hx])
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Span.cells, List.length_map, List.length_range'] at *
          omega

def Family.Holds (p : Program) (name : String) : Family → Prop
  | .runs q s n lost => Runs p name q s n lost
  | .skips q s n flags skipped => Skips p name q s n flags skipped
  | .chains q s n lost => Chains p name q s n lost
  | .absorbs a64 s r => Absorbs p name a64 s r
  | .seeds w a => Seeds p name w a

theorem mem_pairs {x : Nat × Nat} (h : x ∈ pairs) : x.1 ∈ [1, 2, 3, 4, 5] ∧ x.2 ∈ [136, 168] := by revert x; decide

theorem worded_run {q s n lost count step} : Worded (runSig q s n lost count step) := worded (by
  simp only [runSig]; split <;> simp [Pool.param, outputs, Param.input, Param.unused] <;> omega)
theorem worded_skip {q s n flags count step} : Worded (skipSig q s n flags count step) := worded (by
  simp only [skipSig, runSig]; split <;> simp [Pool.param, outputs, Param.input, Param.unused] <;> omega)
theorem worded_chain {q s n lost count} : Worded (chainSig q s n lost count) := worded fun a ha => by
  simp only [chainSig, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl) | ⟨_, rfl⟩) | rfl <;> simp [Pool.param, outputs, Param.input] <;> omega
theorem worded_one {a64 s r count} : Worded (oneSig a64 s r count) := worded (by simp [oneSig, Param.both, Param.input, Nat.mul_assoc])

theorem Family.acts {p name} {F : Family} (h : F.Holds p name) : ∀ c ∈ F.calls, PQ.Acts p name (c.1.meaning c.2) := by
  intro c hc
  cases F <;> simp only [calls, List.mem_map, List.mem_singleton] at hc
  · obtain ⟨x, hx, rfl⟩ := hc
    exact Routine.onWords (h _ (mem_pairs hx).1 _ (mem_pairs hx).2) worded_run
  · obtain ⟨x, hx, rfl⟩ := hc
    exact Routine.onWords (h _ (mem_pairs hx).1 _ (mem_pairs hx).2) worded_skip
  · obtain ⟨x, hx, rfl⟩ := hc
    exact Routine.onWords (h _ hx) worded_chain
  · obtain ⟨x, hx, rfl⟩ := hc
    exact Routine.onWords (h _ hx) worded_one
  · subst hc
    refine Routine.onWords h (worded ?_)
    simp [seedSig, Param.both, Param.input]; omega

def Family.real (F : Family) (p : Program) : Bool := F.calls.all fun c => (c.1.meaning c.2).sig.real p

theorem callsOf_acts {asm : List Program} {l} (h : ∀ e ∈ l, ∃ p ∈ asm, Family.real e.2 p = true ∧ Family.Holds p e.1 e.2) :
    ∀ e ∈ callsOf l, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) := fun e he => by
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  obtain ⟨p, hp, k⟩ := h x hx
  exact ⟨p, hp, Sig.callable _ (List.all_eq_true.1 k.1 c hc), Family.acts k.2 c hc⟩

theorem wipe_acts {p name a64 n} (h : Edge.Wipes p name a64) (s : Nat) (h0 : 0 < n) (h1 : n % 64 = 0) (h2 : n ≤ 2 ^ 32) :
    PQ.Acts p name ((Common.wipe a64 n).meaning s) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 64 * k := ⟨n / 64, by omega⟩
  refine Means.acts (Routine.mono (h k (by omega) (by omega)) (fun _ _ => trivial) fun _ y _ e => ?_)
  subst e
  show [bytesOf _ (64 * k - 0)] = _
  refine congrArg ([·]) (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  simp only [bytesOf, Isa.Core.byteOf, List.getElem_map, List.getElem_range, List.getElem_replicate, List.getD_eq_getElem?_getD,
    List.getElem?_replicate]
  split <;> simp

theorem Means.has {B : Build} {p f μ} (h : Means p f μ) (hp : p ∈ B.asm) (k : (μ.sig.a64 == B.a64 && μ.sig.wordwise && μ.sig.real p) = true) :
    B.Has f μ := by
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  exact ⟨k.1.1, k.1.2, p, hp, Sig.callable _ k.2, h.acts⟩

def Common.narrow : Common → Bool
  | .seed w _ => Nat.ble w 8
  | _ => true

theorem maskWord_nat {r m : Nat} (h : m < 256) : (maskWord r m).toNat =
    m * if r = 72 then 0x101 else if r = 136 then 0x10001 else if r = 168 then 0x1000001 else 1 := by
  rw [maskWord, BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  repeat' split
  all_goals omega

theorem maskWord_inj {r r' m m' : Nat} (hr : r ∈ [0, 72, 136, 168]) (hr' : r' ∈ [0, 72, 136, 168]) (h : m < 256) (h' : m' < 256)
    (e : maskWord r m = maskWord r' m') : m = m' ∧ (r = r' ∨ m = 0) := by
  have k := congrArg BitVec.toNat e
  clear e
  rw [maskWord_nat h, maskWord_nat h'] at k
  have low : ∀ r ∈ [0, 72, 136, 168], ∀ m < 256,
      (m * if r = 72 then 0x101 else if r = 136 then 0x10001 else if r = 168 then 0x1000001 else 1) % 256 = m := by decide +kernel
  obtain rfl : m = m' := by rw [← low r hr m h, k, low r' hr' m' h']
  refine ⟨rfl, (Nat.eq_zero_or_pos m).symm.imp_left fun p => ?_⟩
  have := Nat.eq_of_mul_eq_mul_left p k
  clear k
  revert this
  revert r'
  revert r
  decide

theorem Common.total (s : Nat) : ∀ {c : Common}, c.narrow = true → (c.meaning s).Total
  | .run .., _ | .skip .., _ | .chain .., _ | .one .., _ => fun _ _ _ => ⟨_, sizes_cut .., _, rfl, rfl⟩
  | .wipe _ n, _ => fun _ _ _ => ⟨[List.replicate n 0], by simp [meaning, Sig.outSizes, Param.output], rfl⟩
  | .memcmp n, _ => memcmp_total n
  | .spoil n, _ => spoil_total n
  | .seed w a, h => fun i _ _ => by
    have le : 2 ^ w ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (Nat.ble_eq ▸ h :)
    by_cases e : ∃ rate ∈ [0, 72, 136, 168], ∃ mask, mask < 2 ^ w ∧ (toWords i.flatten).getD (25 * w) 0 = maskWord rate mask
    · obtain ⟨r, hr, m, hm, e⟩ := e
      refine ⟨_, sizes_cut .., seedResult w a r m (toWords i.flatten), fun r' hr' m' hm' e' => ?_, rfl⟩
      have := maskWord_inj hr hr' (by omega) (by omega) (e.symm.trans e')
      obtain ⟨rfl, rfl | rfl⟩ := this
      · rfl
      · simp [seedResult]
    · exact ⟨_, sizes_cut .., [], fun r hr m hm e' => (e ⟨r, hr, m, hm, e'⟩).elim, rfl⟩

/-- The two parameter lists differ in a constant argument, so no call fits both. -/
def clash : List Param → List Param → Bool
  | .const v :: r, .const v' :: t => !Nat.beq v v' || clash r t
  | _ :: r, _ :: t => clash r t
  | _, _ => false

theorem clash_at : ∀ {a b : List Param}, clash a b = true → ∃ (i v v' : Nat), v ≠ v' ∧ a[i]? = some (.const v) ∧ b[i]? = some (.const v')
  | x :: r, y :: t, h => by
    have next : clash r t = true → ∃ (i v v' : Nat), v ≠ v' ∧ (x :: r)[i]? = some (.const v) ∧ (y :: t)[i]? = some (.const v') :=
      fun h => let ⟨i, k⟩ := clash_at h; ⟨i + 1, k⟩
    cases x <;> cases y <;> try exact next h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨0, _, _, Nat.ne_of_beq_eq_false (by simpa using h), rfl, rfl⟩
    · exact next h
  | [], _, h | _ :: _, [], h => by simp [clash] at h

theorem clash_ok {g g' : Sig} {m m' args w} (c : clash g.params g'.params = true) (h : g.Fits m args w) (h' : g'.Fits m' args w) : False := by
  obtain ⟨i, v, v', ne, a, b⟩ := clash_at c
  have := (h.const a).symm.trans (h'.const b)
  exact ne (by simpa using this)

def code (f : String) : Nat := f.toList.foldl (fun n c => 256 * n + c.toNat) 0

def distinct : List (Nat × List Param) → Bool
  | [] => true
  | a :: r => r.all (fun b => !Nat.beq a.1 b.1 || clash a.2 b.2) && distinct r

theorem distinct_ok : ∀ {l : List (Nat × List Param)}, distinct l = true → ∀ (i j : Nat) a b, i < j → l[i]? = some a → l[j]? = some b → a.1 = b.1 →
    clash a.2 b.2 = true
  | x :: r, h, i, j + 1, a, b, lt, ea, eb, e => by
    simp only [distinct, Bool.and_eq_true, List.all_eq_true] at h
    cases i with
    | zero => cases ea; simpa [e] using h.1 b (List.mem_of_getElem? eb)
    | succ i => exact distinct_ok h.2 i j a b (by omega) ea eb e

end PQ.Top
