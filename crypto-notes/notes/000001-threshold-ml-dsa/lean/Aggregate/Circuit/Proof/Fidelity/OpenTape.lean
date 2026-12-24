import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.OpenAlg
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.OpeningMeaning
import Aggregate.Circuit.Statement.Fidelity.Value

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Walk hiding rounds
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

variable (X φ) in
noncomputable def look (m : Mach K) : E4 := φ (elem X ((ahead X [4] m).take 4))

variable (X φ) in
inductive Played : Mach K → List (E4 × E4 × E4) → Mach K → Prop
  | nil (m) : Played m [] m
  | cons {m m₁ m' ms} (a b y : List K) : a.length = 4 → b.length = 4 → y.length = 4 →
      ((m.element X a).element X b).squeeze X 4 = some (y, m₁) → Played m₁ ms m' →
      Played m ((φ (elem X a), φ (elem X b), φ (elem X y)) :: ms) m'

theorem Played.append {m m₁ m' a b} (h : Played X φ m a m₁) (h' : Played X φ m₁ b m') :
    Played X φ m (a ++ b) m' := by
  induction h with
  | nil => exact h'
  | cons a b y ha hb hy hs _ ih => exact .cons a b y ha hb hy hs (ih h')

theorem elems_two {a b : List K} (ha : a.length = 4) :
    pair (elems X φ (a ++ b)) = (φ (elem X a), φ (elem X (b.take 4))) := by
  simp only [pair, elems, Nat.mul_zero, List.drop_zero, Nat.mul_one]
  rw [List.take_left' ha, List.drop_left' ha]

theorem Played.runs {S : Type} {m ms m'} (h : Played X φ m ms m') (low : ℕ) (c : E4) (pt : ℕ → E4)
    (x : E4) {k : E4 → (ℕ → E4) → E4 → Prot S} {ss s m''}
    (hk : Runs X (k (after ms c) (bindPt low (ms.map (·.2.2)) pt) (if ms = [] then x else look X φ m'))
      ss m' s m'') : Runs X (Open.rounds low ms.length c pt x k) (roundSteps X φ ms.length ++ ss) m s m'' := by
  induction h generalizing c pt x with
  | nil => simpa [Open.rounds, roundSteps, after, bindPt] using hk
  | @cons m m₁ m' ms a b y ha hb hy hs hp ih =>
    simp only [List.length_cons, Open.rounds, roundSteps, List.cons_append, msgE]
    refine .msg (a ++ b) (by simp [ha, hb, Op.len]) ?_
    have e : absorbs X [Op.e 2] m (a ++ b) = (m.element X a).element X b := by
      rw [absorbs_one (by simp [ha, hb, Op.len])]
      simp only [Op.run, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil, Nat.mul_zero, List.drop_zero, Nat.mul_one]
      rw [List.take_left' ha, List.drop_left' ha, List.take_of_length_le hb.le]
    simp only [Bool.false_eq_true, if_false, e, elems_two ha, List.take_of_length_le hb.le, draw]
    refine .draw (squeezes_one hs) ?_
    rw [elems_two hy]
    refine ih _ _ _ ?_
    have e2 : (if ms = [] then φ (elem X ((ahead X [4] m₁).take 4)) else look X φ m') = look X φ m' := by
      split_ifs with h0
      · subst h0; cases hp; rfl
      · rfl
    rw [e2]
    simpa [after, bindPt] using hk

noncomputable def tv (φ : R →ₐ[K] E4) (σ : ℕ → K) (m : Lc R × Lc R × Lc R) : E4 × E4 × E4 :=
  (val φ σ m.1, val φ σ m.2.1, val φ σ m.2.2)

theorem t_readRound (H : Steps X σ) :
    SpecT X σ (readRound X.O) fun m r m' => Played X φ m [tv φ σ r] m' := by
  refine monoT (bindT (H.readE) fun _ => bindT H.readE fun _ => bindT (t_chal H) fun _ => pureT _) ?_
  rintro - m r m' ⟨a, m₁, ⟨ea, ha, va, rfl⟩, b, m₂, ⟨eb, hb, vb, rfl⟩, y, m₃, hy, rfl, rfl⟩
  cases hy with
  | cons e he hs hv hn =>
    cases hn
    have := Played.cons (φ := φ) ea eb e ha hb he hs (.nil _)
    simpa [tv, val, va, vb, hv] using this

theorem played_of_thread {l : List ℕ} {m r m'}
    (h : Thread (fun _ m (r : Lc R × Lc R × Lc R) m' => Played X φ m [tv φ σ r] m') l m r m') :
    r.length = l.length ∧ Played X φ m (r.map (tv φ σ)) m' := by
  induction h with
  | nil => exact ⟨rfl, .nil _⟩
  | cons h _ ih => exact ⟨by simp [ih.1], h.append ih.2⟩

variable (X φ σ) in
def Rolled (m : Mach K) (n : ℕ) (h : E4) (m' : Mach K) (h' : E4) (l : List (Lc R)) : Prop :=
  ∃ ms, Played X φ m ms m' ∧ ms.length = n ∧ h' = after ms h ∧
    (ms.map (·.2.2)).reverse = l.map (val φ σ)

theorem Rolled.length {m n h m' h' l} (r : Rolled X φ σ m n h m' h' l) : l.length = n := by
  obtain ⟨ms, -, hn, -, e⟩ := r
  simpa [hn] using (congrArg List.length e).symm

theorem Rolled.append {m n h m₁ h₁ l n' m' h' l'} (a : Rolled X φ σ m n h m₁ h₁ l)
    (b : Rolled X φ σ m₁ n' h₁ m' h' l') : Rolled X φ σ m (n' + n) h m' h' (l' ++ l) := by
  obtain ⟨ms, p, hn, rfl, e⟩ := a
  obtain ⟨ms', p', hn', rfl, e'⟩ := b
  exact ⟨ms ++ ms', p.append p', by simp [hn, hn', add_comm], by simp [after], by simp [e, e']⟩

theorem t_plain (H : Steps X σ) (HR : RoundClaims X σ) (t : Lc R) (n : ℕ) :
    SpecT X σ (plain X.O t n) fun m r m' => Rolled X φ σ m n (val φ σ t) m' (val φ σ r.1) r.2 := by
  intro s
  have := (HR.turns ℕ _ (fun x _ => Paths.plainStep X.O x) (fun done m a =>
    Rolled X φ σ (view X σ s) done.length (val φ σ t) m (val φ σ a.1) a.2) (List.range n) (t, []) ?_).2 s
  · exact this.mono fun a _ h => by simpa using h ⟨[], .nil _, rfl, rfl, rfl⟩
  intro done i rest b _
  refine monoT (bindT (t_readRound (φ := φ) H) fun r => bindT (liftT (V.mul φ _ _)) fun a =>
    bindT (liftT (V.mul φ _ _)) fun _ => pureT _) ?_
  rintro - m c m' ⟨r, m₁, hp, a, _, ⟨ha, rfl⟩, d, _, ⟨hd, rfl⟩, rfl, rfl⟩ h
  have := h.append (n' := 1) (l' := [r.2.2]) (h' := val φ σ (add X.O d r.1))
    ⟨[tv φ σ r], hp, rfl, by simp [after, tv, hd, ha]; ring, by simp [tv]⟩
  simpa [add_comm] using this

noncomputable def shift (low : ℕ) (f : ℕ → E4) : ℕ → E4 := fun b => if low ≤ b then f (b - low) else 0

theorem bound_shift {ys : List E4} {l : List (Lc R)} (e : ys.reverse = l.map (val φ σ)) (low : ℕ) :
    bindPt low ys 0 = shift low (vals φ σ l) := by
  have hl : l.length = ys.length := by simpa using (congrArg List.length e).symm
  funext b
  rw [bindPt_apply, shift, e]
  by_cases h : low ≤ b
  · rw [if_pos h]
    split_ifs with h'
    · rw [← V.val_nil φ (σ := σ), List.getD_map]; rfl
    · rw [V.vals_past φ (by omega)]; rfl
  · rw [if_neg h, if_neg (by omega)]; rfl

theorem Rolled.runs {S : Type} {m n h m' h' l} (r : Rolled X φ σ m n h m' h' l) (hn : 0 < n) (low : ℕ)
    {k : E4 → (ℕ → E4) → E4 → Prot S} {ss s m''}
    (hk : Runs X (k h' (shift low (vals φ σ l)) (look X φ m')) ss m' s m'') :
    Runs X (Open.rounds low n h 0 0 k) (roundSteps X φ n ++ ss) m s m'' := by
  obtain ⟨ms, p, rfl, rfl, e⟩ := r
  refine p.runs low h 0 0 ?_
  rwa [bound_shift e, if_neg (List.ne_nil_of_length_pos hn)]

theorem elem_e4 (T : Tied X φ lb) (w : ℕ → K) :
    φ (elem X ((List.range 4).map w)) = Ran.e4 fun l => w l := by
  rw [elem, map_sum, Ran.e4, Finset.sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, AlgHom.commutes, T.limb i i.2, List.getD_eq_getElem _ _ (by simp)]
  simp

variable (X φ σ) in
def Listed (m : Mach K) (n : ℕ) (l : List (Lc R)) (m' : Mach K) : Prop :=
  l.length = n ∧ ∃ ws, ws.length = 4 * n ∧ m' = absorbs X [.list n] m ws ∧
    ∀ i < n, (Ran.e4 fun j => ws.getD (n * j + i) 0) = vals φ σ l i

theorem t_readList (T : Tied X φ lb) (H : Steps X σ) (n : ℕ) :
    SpecT X σ (readList X.O n) fun m r m' => Listed X φ σ m n r m' := by
  refine monoT (H.readList n) ?_
  rintro - m r m' ⟨w, hr, hv, rfl⟩
  refine ⟨hr, limbMajor n w, by simp, (absorbs_list _ _ _).symm, fun i hi => ?_⟩
  rw [vals, val, hv i hi, elem_e4 T]
  congr 1
  funext j
  exact limbMajor_getD w j.2 hi

theorem look_eq {m a m'} (h : Draws X σ m [a] m') :
    look X φ m = val φ σ a ∧ ∃ ws, m.squeeze X 4 = some (ws, m') := by
  cases h with
  | cons e he hs hv hn =>
    cases hn
    exact ⟨by rw [look, ahead_one hs, List.take_of_length_le he.le, val, hv], e, hs⟩

theorem number_wd (L : Laws X lb) {n : ℕ} (hn : n < 2 ^ 64) : (number X (X.wd n) : ℕ) = n := by
  have h : ∃ k : Fin (2 ^ 64), X.wd k = X.wd n := ⟨⟨n, hn⟩, rfl⟩
  rw [number, dif_pos h]
  exact L.wdInj h.choose.2 hn h.choose_spec

theorem wd_zero (L : Laws X lb) : X.wd 0 = 0 := by
  have := L.wdXor 0 (by norm_num) 0 (by norm_num)
  simpa using this

theorem passes_of (L : Laws X lb) {g : ℕ} (hg : g < 64) {w : K}
    (h : X.band w (X.wd (2 ^ g - 1)) = 0) : passes g (number X w) := by
  obtain ⟨n, hn, rfl⟩ := L.wdOnto w
  have hm : 2 ^ g - 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by norm_num) hg)
  rw [L.band n hn _ hm, ← wd_zero L] at h
  have := L.wdInj (lt_of_le_of_lt Nat.and_le_left hn) (show 0 < 2 ^ 64 by norm_num) h
  rw [Nat.and_two_pow_sub_one_eq_mod] at this
  rw [number_wd L hn, passes, Nat.mod_eq_of_lt hg, Nat.div_eq_of_lt hg]
  exact ⟨this, Nat.mod_lt _ (by norm_num)⟩

variable (X σ) in
noncomputable def fldOf (words : List (Lc R)) (t q : ℕ) : ℕ :=
  if q < t then number X (vk σ (words.getD (q % ((t + 2) / 3)) [])) / 2 ^ (21 * (q / ((t + 2) / 3))) % 2 ^ 21
  else 0

theorem squeezes_words {l : List ℕ} {m} {r : List (Lc R)} {m'} (h : Thread (fun _ m a m' => IsWord σ a ∧
    m.squeeze X 1 = some ([vk σ a], m')) l m r m') :
    r.length = l.length ∧ squeezes X (List.replicate l.length 1) m = some (r.map (vk σ), m') := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih => exact ⟨by simp [ih.1], squeezes_cons h.2 ih.2⟩

variable (X φ σ) in
def DrawnOk (pow t n : ℕ) (m : Mach K) (d : Drawn R) (m' : Mach K) : Prop :=
  d.ms.length = n ∧ d.words.length = (t + 2) / 3 ∧ ∃ m₁, Played X φ m₁ (d.ms.map (tv φ σ)) m' ∧
    Runs X (queries pow t fun fld gq => ret (fld, gq))
      [.skip [.k 1], .draw (1 :: List.replicate ((t + 2) / 3) 1 ++ [4]) [] (fields X φ t)] m
      (fldOf X σ d.words t, val φ σ d.gamma) m₁

theorem t_drawn (L : Laws X lb) (H : Steps X σ) (J : Joins X σ) (pow t n : ℕ) (hp : 0 < pow) :
    SpecT X σ (drawn X.O pow t n) (DrawnOk X φ σ pow t n) := by
  refine monoT (bindT (H.grind pow) fun _ => bindT (J.seqT _ _ _ fun _ _ => H.chalK) fun _ =>
    bindT (t_chal H) fun _ => bindT (J.eachT _ _ _ fun _ _ => t_readRound (φ := φ) H) fun _ =>
      pureT _) ?_
  rintro - m d m' ⟨_, m₁, hg, w, m₂, hw, g, m₃, hc, ms, m₄, hm, rfl, rfl⟩
  rw [if_neg hp.ne'] at hg
  obtain ⟨h64, nonce, u, hu, hband⟩ := hg
  obtain ⟨lw, sw⟩ := squeezes_words hw
  obtain ⟨lm, pm⟩ := played_of_thread hm
  rw [List.length_range] at lw sw lm
  refine ⟨lm, lw, m₃, pm, .skip [nonce] rfl ?_⟩
  cases hc with
  | cons e he hs hv hn =>
  cases hn
  rw [absorbs_word, queries, ground, draw]
  refine .draw (squeezes_cons hu (squeezes_append sw (squeezes_one hs))) ?_
  simp only [ahead_nil, List.append_nil, fields]
  refine Runs.check (passes_of L h64 hband) (runs_ret (Prod.ext (funext fun q => ?_) ?_))
  · simp only [fldOf]
    split_ifs with hq
    · have hw0 : 0 < (t + 2) / 3 := by omega
      have := Nat.mod_lt q hw0
      rw [Fin.val_ofNat, add_comm 1, List.singleton_append, List.getD_cons_succ,
        List.getD_append _ _ _ _ (by simpa [lw] using this), getD_vk]
    · rfl
  · simp only [elems, add_comm 1, List.singleton_append, List.drop_succ_cons, Nat.mul_zero, List.drop_zero]
    rw [List.drop_left' (by simpa using lw), List.take_of_length_le he.le, val, hv]

end Aggregate.Iop.Fidelity.Opening
