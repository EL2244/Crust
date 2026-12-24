import Aggregate.Circuit.Proof.Gates.Linear
import Aggregate.Circuit.Proof.Shake.Lane
import Aggregate.Unregistered.Proof.Key.SigFullChk
open Aggregate.Circuit.Rounds.Zerocheck

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

def nth : List AndW → ℕ → AndW
  | [], _ => zeroW
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

theorem nth_ok {z : ℕ → W} : ∀ {l : List AndW}, (∀ x ∈ l, x.Ok z) → ∀ i, (nth l i).Ok z
  | [], _, _ => zeroW_ok z
  | x :: _, h, 0 => h x (by simp)
  | _ :: l, h, i + 1 => nth_ok (l := l) (fun y hy => h y (by simp [hy])) i

theorem ok_iff (x : AndW) (z : ℕ → W) :
    x.Ok z ↔ ∀ p < 64, ((x.1.eval z).getLsbD p && (x.2.1.eval z).getLsbD p) = (x.2.2.1.eval z).getLsbD p := by
  rw [AndW.Ok, bits_and_iff']
  exact forall₂_congr fun _ _ => eq_comm

def cover : List AndW → ℕ → Bool
  | [], _ => true
  | x :: l, dn => force (Nat.xor 18446744073709551615 (Nat.mod dn 18446744073709551616)) fun nu =>
    bif Nat.beq nu 0 || vanish nu x.1 && vanish nu x.2.2.1 then force (Nat.shiftRight dn 64) (cover l) else false

theorem cover_sound {z : ℕ → W} : ∀ {l : List AndW} {dn : ℕ}, cover l dn = true →
    (∀ i, ∀ p < 64, dn.testBit (64 * i + p) = true → (((nth l i).1.eval z).getLsbD p &&
      ((nth l i).2.1.eval z).getLsbD p) = ((nth l i).2.2.1.eval z).getLsbD p) → ∀ x ∈ l, x.Ok z
  | [], _, _, _ => by simp
  | x :: l, dn, h, g => by
    rw [cover, force_eq, force_eq, Bool.cond_eq_ite] at h
    split_ifs at h with h0
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · refine (ok_iff _ z).2 fun p hp => ?_
      cases e : dn.testBit p
      · have hn : (Nat.xor 18446744073709551615 (Nat.mod dn 18446744073709551616)).testBit p = true := by
          show ((2 ^ 64 - 1) ^^^ dn % 2 ^ 64).testBit p = true
          rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, e]; simp [hp]
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h0
        rcases h0 with h0 | h0
        · rw [h0] at hn; simp at hn
        · rw [vanish_sound h0.1 z p hp hn, vanish_sound h0.2 z p hp hn, Bool.false_and]
      · exact g 0 p hp (by simpa using e)
    · refine cover_sound h (fun i p hp e => g (i + 1) p hp ?_) y hy
      rw [← e]
      exact (congrArg dn.testBit (by omega)).trans (Nat.testBit_shiftRight ..).symm

section Order
variable (ix dm : ℕ → ℕ) (lo : ℕ)

def run (rows : List AndW) (fin : ℕ → ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], loc, dn => fin loc dn
  | s :: l, loc, dn => force s.1 fun i => force s.2 fun mu =>
    match step ix dm lo loc (nth rows i) mu with
    | none => false
    | some loc' => force loc' fun loc' => force (Nat.lor dn (Nat.shiftLeft mu (Nat.mul 64 i))) fun dn' =>
      run rows fin l loc' dn'

theorem run_cons (rows : List AndW) (fin : ℕ → ℕ → Bool) (s : ℕ × ℕ) (l : List (ℕ × ℕ)) (loc dn : ℕ) :
    run ix dm lo rows fin (s :: l) loc dn = true ↔ ∃ loc', step ix dm lo loc (nth rows s.1) s.2 = some loc' ∧
      run ix dm lo rows fin l loc' (dn ||| s.2 <<< (64 * s.1)) = true := by
  rw [run]
  simp only [force_eq]
  cases step ix dm lo loc (nth rows s.1) s.2 with
  | none => simp
  | some y => simp only [Option.some.injEq, exists_eq_left']; rfl

theorem run_sound (hix : Function.Injective ix) {rows : List AndW} {fin : ℕ → ℕ → Bool} :
    ∀ {l : List (ℕ × ℕ)} {loc dn : ℕ}, run ix dm lo rows fin l loc dn = true → ∃ loc' dn', fin loc' dn' = true ∧
      Tri (KB (kn ix dm lo loc)) (KB (kn ix dm lo loc')) (fun z => ∀ s ∈ l, OkOn (nth rows s.1) s.2 z) ∧
      ∀ i, ∀ p < 64, dn'.testBit (64 * i + p) = true →
        dn.testBit (64 * i + p) = true ∨ ∃ s ∈ l, s.1 = i ∧ s.2.testBit p = true
  | [], loc, dn, h => ⟨loc, dn, h, (Tri.refl _).congr (by simp), fun _ _ _ e => Or.inl e⟩
  | s :: l, loc, dn, h => by
    obtain ⟨y, h1, h2⟩ := (run_cons ..).1 h
    obtain ⟨hmu, t1⟩ := step_sound ix dm lo hix h1
    obtain ⟨loc', dn', f, t2, c⟩ := run_sound hix h2
    refine ⟨loc', dn', f, (t1.comp t2).congr (by simp), fun i p hp e => ?_⟩
    rcases c i p hp e with c | ⟨u, hu, c⟩
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c
      rcases c with c | ⟨c1, c2⟩
      · exact Or.inl c
      · have : 64 * i + p - 64 * s.1 < 64 := by
          by_contra g
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hmu (Nat.pow_le_pow_right (by norm_num) (by omega)))] at c2
          simp at c2
        have e : s.1 = i := by omega
        rw [e, Nat.add_sub_cancel_left] at c2
        exact Or.inr ⟨s, by simp, e, c2⟩
    · exact Or.inr ⟨u, by simp [hu], c⟩

def packDm : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, lo => Nat.lor (Nat.mod (dm lo) 18446744073709551616) (Nat.shiftLeft (packDm n (lo + 1)) 64)

theorem packDm_bit (s : ℕ) (hs : s < 64) : ∀ n lo k,
    (packDm dm n lo).testBit (64 * k + s) = true ↔ k < n ∧ (dm (lo + k)).testBit s = true
  | 0, _, _ => by simp [packDm]
  | n + 1, lo, k => by
    show (dm lo % 2 ^ 64 ||| packDm dm n (lo + 1) <<< 64).testBit _ = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    rcases k with _ | k
    · simp [hs, show ¬ s ≥ 64 by omega]
    · rw [show 64 * (k + 1) + s - 64 = 64 * k + s by omega, decide_eq_false (by omega), decide_eq_true (by omega),
        Bool.false_and, Bool.false_or, Bool.true_and, packDm_bit s hs n (lo + 1) k,
        show lo + 1 + k = lo + (k + 1) by omega]
      simp

def KK (n : ℕ) : Bits := fun j s => s < 64 ∧ ix j < n ∧ (dm (ix j)).testBit s = true

theorem kn_pack (n j s : ℕ) : KB (kn ix dm lo (packDm dm n lo)) j s ↔ KK ix dm (lo + n) j s := by
  unfold KB KK
  refine and_congr_right fun hs => ?_
  by_cases g : lo ≤ ix j
  · rw [kn_hi ix dm lo g, packDm_bit dm s hs, show lo + (ix j - lo) = ix j by omega]
    exact and_congr_left fun _ => by omega
  · rw [kn_lo ix dm lo (by omega)]
    exact ⟨fun a => ⟨by omega, a⟩, fun a => a.2⟩

theorem kn_zero (j s : ℕ) : KB (kn ix dm lo 0) j s ↔ KK ix dm lo j s := kn_pack ix dm lo 0 j s

def done (n : ℕ) (rows : List AndW) (loc dn : ℕ) : Bool := Nat.beq loc (packDm dm n lo) && cover rows dn

theorem group_tri (hix : Function.Injective ix) {n : ℕ} {rows : List AndW} {l : List (ℕ × ℕ)}
    (h : run ix dm lo rows (done dm lo n rows) l 0 0 = true) :
    Tri (KK ix dm lo) (KK ix dm (lo + n)) fun z => ∀ x ∈ rows, x.Ok z := by
  obtain ⟨loc', dn', f, t, c⟩ := run_sound ix dm lo hix h
  simp only [done, Bool.and_eq_true, Nat.beq_eq] at f
  rw [f.1] at t
  refine (t.cast (kn_zero ix dm lo) (kn_pack ix dm lo n)).congr fun z => ⟨fun o => ?_, fun o s _ p hp _ => ?_⟩
  · refine cover_sound f.2 fun i p hp e => ?_
    rcases c i p hp e with c | ⟨s, hs, rfl, c⟩
    · simp at c
    · exact o s hs p hp c
  · exact (ok_iff _ z).1 (nth_ok o s.1) p hp

def rounds (rc : List W) (A : St) : ℕ → St
  | 0 => rnd A (rc.getD 0 0)
  | r + 1 => rnd (rounds rc A r) (rc.getD (r + 1) 0)

theorem unit_iff (u : Call) (tl : ℕ) (z : ℕ → W) :
    u.Ok tl z ↔ ∀ r < u.rc.length, state tl z (u.t0 + r) = rounds u.rc (u.inp z) r := by
  constructor
  · intro h r
    induction r with
    | zero => intro hr; rw [h 0 hr, rounds, List.getD_eq_getElem _ _ hr]; rfl
    | succ r ih =>
      intro hr
      rw [h _ hr, rounds, List.getD_eq_getElem _ _ hr, ← ih (by omega), Call.prev, if_neg (by omega)]
      rfl
  · intro h r hr
    rw [h r hr, ← List.getD_eq_getElem _ 0 hr]
    rcases r with _ | r
    · rfl
    · rw [rounds, Call.prev, if_neg (by omega), ← h r (by omega)]; rfl

def inputKnown (u : Call) : Bool :=
  (List.finRange 25).all fun l => allKnown (kn ix dm lo 0) 18446744073709551615 (u.input l).terms

theorem full_bit (p : ℕ) (hp : p < 64) : Nat.testBit 18446744073709551615 p = true := by
  show (2 ^ 64 - 1).testBit p = true
  rw [Nat.testBit_two_pow_sub_one]; simp [hp]

theorem unit_tri (u : Call) (h24 : u.rc.length = 24) (hin : inputKnown ix dm lo u = true)
    (hat : ∀ j, (lo ≤ ix j ∧ ix j < lo + 600) ↔ (j < 6400 ∧ u.t0 ≤ j % 256 ∧ j % 256 < u.t0 + 24))
    (hdm : ∀ i, lo ≤ i → i < lo + 600 → dm i = 18446744073709551615) (ht : u.t0 + 24 ≤ 256) :
    Tri (KK ix dm lo) (KK ix dm (lo + 600)) (u.Ok 8) := by
  refine ((tri_def (KK ix dm lo) (fun j s => s < 64 ∧ lo ≤ ix j ∧ ix j < lo + 600)
    (fun z j => Shake.stLanes (rounds u.rc (u.inp z) (j % 256 - u.t0)) (j / 256)) ?_ ?_).congr fun z => ?_).cast
    (fun _ _ => Iff.rfl) fun j s => ?_
  · rintro j s ⟨-, a, -⟩ ⟨-, b, -⟩; omega
  · intro z z' a j s _
    have : u.inp z = u.inp z' := by
      funext x y b
      exact allKnown_sound (List.all_eq_true.1 hin _ (List.mem_finRange _))
        (fun j s k => a j s ((kn_zero ix dm lo j s).1 k)) b b.isLt (full_bit b b.isLt)
    simp only [this]
  · rw [unit_iff, h24]
    constructor
    · intro a r hr
      funext x y b
      have hx := x.isLt; have hy := y.isLt
      have := a ((x + 5 * y) * 2 ^ 8 + (u.t0 + r)) b ⟨b.isLt, (hat _).2 (by omega)⟩
      simp only [show ((x + 5 * y) * 2 ^ 8 + (u.t0 + r)) % 256 - u.t0 = r by omega,
        show ((x + 5 * y) * 2 ^ 8 + (u.t0 + r)) / 256 = x + 5 * y by omega] at this
      rw [state, this, Shake.stLanes_getLsbD _ _ _ (by omega) b.isLt]
      congr 1 <;> exact Fin.ext (by simp only; omega)
    · rintro o j s ⟨hs, hj⟩
      obtain ⟨h1, h2, h3⟩ := (hat j).1 hj
      simp only
      rw [← o _ (by omega), Shake.stLanes_getLsbD _ _ _ (by omega) hs, state]
      congr 2
      simp only
      omega
  · unfold KK
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨a, by omega, c⟩
      · exact ⟨a, c, by rw [hdm _ b c]; exact full_bit s a⟩
    · rintro ⟨a, b, c⟩
      by_cases g : ix j < lo
      · exact Or.inl ⟨a, g, c⟩
      · exact Or.inr ⟨a, by omega, b⟩

end Order

end Aggregate.Circuit.Unregistered.SigFull
