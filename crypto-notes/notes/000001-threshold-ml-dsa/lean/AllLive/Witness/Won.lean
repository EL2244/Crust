import AllLive.Witness.Rows
import Rime.Proof.Core.Wit.Base
import Common.Hops.Proof.Eval
import Common.Tools.Calls
import Common.Tools.Prog
import Common.Tools.RoundingCount
/-! # The game can be won -/
noncomputable section
namespace AllLive.Witness
open Classical Common Common.Hop Function
open Finset hiding image
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit
variable {r : Row}

theorem zero_mem_key : (0 : Pair) ∈ Stock.key.support := by
  have b (n : ℕ) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff ..).2 ⟨fun _ => 4, PMF.mem_support_uniformOfFintype _, by funext i; rfl⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨0, b 5, (PMF.mem_support_bind_iff ..).2 ⟨0, b 6, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem passes_zero (h : r.Ok) : r.Passes 0 := by
  have t (d) : Rime.times (fun _ => 0) (Rime.conj fun _ => 0) d = 0 := by simp [Rime.times]
  have p {n : ℕ} (l : Fin n) : part (0 : Vec n ℤ) l = fun _ => 0 := rfl
  have v : (V₀ : ℤ) ≤ r.V := by exact_mod_cast h.width.1.le
  have s {n : ℕ} : size (0 : Fin n → ℤ) = 0 := by simp [size]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.fst_zero, Prod.snd_zero, p, t, sum_const_zero, mul_zero, add_zero, sub_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.2 v)
  · simp only [Prod.fst_zero, Prod.snd_zero, p, t, sum_const_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · split <;> simp [s]
theorem window_zero (i : r.Party) : r.window i 0 = 0 := by simp [Row.window, Prod.ext_iff, funext_iff]
/-- The digits of the zero key. -/
def fours : Vec 5 (Fin 9) × Vec 6 (Fin 9) := (fun _ => 4, fun _ => 4)
theorem keyOf_fours : keyOf fours = 0 := rfl
/-- Oracles on which ExpandS gives the zero key. -/
def zeroKey (r : Row) : (z : Ora r toy) → z.Ans
  | .inr (.expandS _) => fours
  | z => z.law.support_nonempty.some
theorem zeroKey_mem (z : Ora r toy) : zeroKey r z ∈ z.law.support := by
  unfold zeroKey; split
  · exact PMF.mem_support_uniformOfFintype _
  · exact Set.Nonempty.some_mem _
/-- Some path of `p` at the oracles `g` ends in `P`. -/
def Can {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (P : α → Prop) : Prop := ∃ a, Path g p a ∧ P a
section
variable {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {P : β → Prop}
theorem Can.pure {b : β} (h : P b) : Can g (pure b) P := ⟨b, rfl, h⟩
theorem Can.bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Can g p fun a => Can g (f a) P) : Can g (p >>= f) P :=
  let ⟨a, h, b, h', e⟩ := h; ⟨b, path_bind_iff.2 ⟨a, h, h'⟩, e⟩
theorem Can.map {p : Prog Z V α} {f : α → β} (h : Can g p fun a => P (f a)) : Can g (f <$> p) P :=
  let ⟨a, h, e⟩ := h; ⟨_, path_map_iff.2 ⟨a, h, rfl⟩, e⟩
theorem Can.call {z : Z} {P : V z → Prop} (h : P (g z)) : Can g (call z) P := ⟨_, rfl, h⟩
theorem Can.sample {p : PMF β} {b : β} (m : b ∈ p.support) (h : P b) : Can g (sample p) P := ⟨b, ⟨b, m, rfl⟩, h⟩
theorem Can.mono {p : Prog Z V β} {P' : β → Prop} (h : Can g p P') (e : ∀ b, P' b → P b) : Can g p P :=
  let ⟨b, h, c⟩ := h; ⟨b, h, e b c⟩
theorem Can.each {n : ℕ} {f : Fin n → Prog Z V α} {E : Fin n → α → Prop} {P : (Fin n → α) → Prop} (h : ∀ i, Can g (f i) (E i))
    (e : ∀ x, (∀ i, E i (x i)) → P x) : Can g (each n f) P := by
  choose x hx hE using h; exact ⟨x, path_each_iff.2 hx, e x hE⟩
theorem Can.any (p : Prog Z V α) : Can g p fun _ => True := by
  induction p with
  | ret a => exact ⟨a, rfl, trivial⟩
  | draw q k ih => obtain ⟨x, hx⟩ := q.support_nonempty; obtain ⟨a, h, -⟩ := ih x; exact ⟨a, ⟨x, hx, h⟩, trivial⟩
  | ask z k ih => exact ih _
theorem Can.skip {p : Prog Z V α} {f : α → Prog Z V β} (h : ∀ a, Can g (f a) P) : Can g (p >>= f) P :=
  .bind ((Can.any p).mono fun a _ => h a)
end
def seedOf (i : r.Party) : Dig := fun _ => .ofNat 256 i
theorem seedOf_injective (h : r.N ≤ 256) : Injective (seedOf (r := r)) := fun i j e => by
  have := congrArg Fin.val (congrFun e 0); have := i.2; have := j.2
  simp only [seedOf, Fin.ofNat] at *; exact Fin.ext (by omega)
section
variable {g : (z : Ora r toy) → z.Ans} (hg : ∀ s, g (.inr (.expandS s)) = fours) (ok : r.Ok) (k : r.kind = .stock)
  (b : Dig) (ek : r.Party → toy.EK)
include hg ok k
theorem path_piece (i : r.Party) : Path g (firstPiece (fun u => H (.deal b u)) i (List.finRange 32)) (some 0) := by
  have : Path g (drawPiece (κ := toy) (fun u => H (.deal b u)) i 0) 0 := by
    unfold drawPiece; rw [k]
    show r.window i (keyOf (g (.inr (.expandS _)))) = 0
    rw [hg, keyOf_fours, window_zero]
  rw [List.finRange_succ, firstPiece]
  exact path_bind_iff.2 ⟨0, this, by rw [if_pos (passes_zero ok)]; rfl⟩
theorem can_deal (fit : Injective ek) : Can g (deal (fun u => H (.deal b u)) (encapsulate (fun u => H (.deal b u)) ek) ek)
    fun d => ∃ y ∈ d, y.record.t1 = 0 := by
  unfold deal
  rw [if_pos ⟨fun _ => rfl, fit⟩]
  refine .skip fun rho => .bind (.each (fun i => ⟨_, path_piece hg ok k b i, rfl⟩) (E := fun _ y => y = some 0) fun x hx => ?_)
  obtain rfl : x = fun _ => some 0 := funext hx
  rw [if_pos (by simp)]
  refine .skip fun _ => .skip fun A => .skip fun _ => .skip fun _ => .pure ⟨_, rfl, ?_⟩
  funext p; simp [Common.image, Mat.app, ringMul, modq, high_form, modpm]
end
/-- The message digest at fixed oracles. -/
def muAt (f : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (f (take 64 (f k.encode) ++ msg))
theorem can_accepts {g : (z : Ora r toy) → z.Ans} {k : PK} {msg : Bytes} {s : Sig} {P : Prop → Prop} (w1 : Vec 6 (ZMod 16))
    (hw : (fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall (g (.inl s.ct))) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)) = w1)
    (hz : size (centred s.z) < 524288 - 196) (hc : s.ct = take 48 (g (.inl (muAt (fun y => g (.inl y)) k msg ++ w1Encode w1))))
    (hh : weight s.h ≤ 55) (hP : ∀ p : Prop, p → P p) : Can g (accepts fips 55 k msg s) P := by
  subst hw
  unfold accepts verify recompute digest fips
  exact .bind (.bind (.bind (.bind (.call (.bind (.call (.pure (.bind (.call (.pure (.bind (.call (.pure (.pure
    (hP _ ⟨⟨hz, hc⟩, hh⟩)))))))))))))))
theorem path_true {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V Bool} (h : Can g p (· = true)) : Path g p true :=
  let ⟨_, h, e⟩ := h; e ▸ h
theorem won : Won := by
  intro r hr k
  have ok := (rowsFit r hr).1
  have N : r.N ≤ 256 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨⟨fun _ => ⟨Nat.zero_le _, fun d => ?_⟩, fun _ => ⟨le_rfl, fun d => ?_⟩⟩, chance_pos zeroKey_mem ?_⟩
  · cases d
    · trivial
    · exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
  · cases d
    · trivial
    · exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
  obtain ⟨_, hd, d, ⟨⟩, t1⟩ := can_deal (g := zeroKey r) (fun _ => rfl) ok k 0 (merged (G := plain r) seedOf fun _ => (0 : Dig))
    (seedOf_injective N)
  set g := zeroKey r
  let mu := muAt (fun y => g (.inl y)) ⟨d.record.rho, 0, d.record.t1⟩ (format [] [])
  refine ⟨(_, seedOf, 0, .start), (([], [], ⟨take 48 (g (.inl (mu ++ w1Encode 0))), 0, fun _ => false⟩),
    seedOf, 0, ⟨true, some d, fun _ => none, [], []⟩), ⟨_, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, rfl⟩,
    path_bind_iff.2 ⟨(some (d.record, d.parcels), _), path_map_iff.2 ⟨_, path_map_iff.2 ⟨_, hd, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  refine path_true (.bind (.call (.bind (can_accepts 0 ?_ ?_ ?_ ?_ fun p hp => .pure (decide_eq_true
    ⟨hp, Nat.zero_lt_succ _, fun _ => ⟨⟨0, ok.size.2.trans_le' (Nat.zero_le _)⟩, by simp, by simp⟩⟩)))))
  · funext i; simp [t1, Mat.app, ringMul, scale, useHint_form, decompose_form, modpm]
  · simp [size, centred]
  · simp only [mu, muAt]; rw [PK.encode_form, PK.encode_form]
  · simp [weight]
end AllLive.Witness
