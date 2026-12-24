import Refine.Pingo.Proof.Steering
import Refine.Pingo.Proof.Steering.Read
import Refine.Pingo.Proof.Plays.Chunks
import Refine.Pingo.Proof.Claim
import Refine.Pingo.Proof.Steering.Kept
import Pingo.Squares.Main
/-! # The code's own steering and rotation -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo renaming Pick → MPick
open _root_.Pingo.Squares (Vectors)
open _root_.JointTest (Rules)
open Common (Prog each call)
open Glaze (Runs)
open List (ofFn)
namespace Ow
open Pl

theorem matrix_lt (T : Vectors) (hl : T.Long) (hv : ¬ T.Void) (i j : Fin 257) : |T.matrix i j| < 2 ^ 25 := by
  have h := (Squares.matrixNear T hl hv).2 (EuclideanSpace.single j 1)
  have a := (PiLp.norm_apply_le _ i).trans h
  have b := PiLp.norm_apply_le (T.turn (EuclideanSpace.single j 1)) i
  rw [LinearIsometryEquiv.norm_map] at b
  simp only [PiLp.norm_single, norm_one, mul_one, PiLp.sub_apply, PiLp.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Real.norm_eq_abs, Squares.close] at a b
  have c := abs_le.1 a; have d := abs_le.1 b
  have : |(T.matrix i j : ℝ)| < 2 ^ 25 := by
    rw [abs_lt]; constructor <;> nlinarith [c.1, c.2, d.1, d.2, div_mul_cancel₀ (T.matrix i j : ℝ) (show (2 : ℝ) ^ 24 ≠ 0 by norm_num)]
  exact_mod_cast this

def ints256 (c : Fin 256 → ℤ) : Std.Array I64 256#usize := .from (ofFn fun i => ⟨BitVec.ofInt 64 (c i)⟩) List.length_ofFn
theorem ints256_val (c) : (ints256 c).val = ofFn fun i => ⟨BitVec.ofInt 64 (c i)⟩ := Array.from_val ..
def unpick (c : MPick) : Pick := ⟨(0#usize, 0#usize), none, .new _, arr 64#usize (fix _ (ofFn c.ct)), ints256 c.c⟩
theorem pick_unpick (c : MPick) (h : ∀ k, |c.c k| ≤ 1) : World.pickOf (unpick c) = c := by
  obtain ⟨ct, c⟩ := c
  simp only [World.pickOf, unpick, bytes_arr, ints256_val, MPick.mk.injEq]
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have : i.val < 64 := by omega
    simp only [fix, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [this]
  · rw [ofFn_bang]
    have : -1 ≤ c i ∧ c i ≤ 1 := abs_le.1 (h i)
    show (BitVec.ofInt 64 (c i)).toInt = c i
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
theorem fixed_each {Q β : Type} {R : Q → Type} (g : (q : Q) → R q) : ∀ (n : ℕ) (f : Fin n → Prog Q R β) (r : Fin n → β),
    (∀ i, Common.fixed g (f i) = pure (r i)) → Common.fixed g (each n f) = pure r
  | 0, _, _, _ => congrArg PMF.pure (funext fun i => i.elim0)
  | n + 1, _, r, h => (fixed_seq g _ _ (h 0)).trans ((fixed_seq g _ _ (fixed_each g n _ (fun i => r i.succ) fun i => h i.succ)).trans
      (congrArg PMF.pure (Fin.cons_self_tail r)))
theorem steered (ρ : Rules) (k mu x) : ∃ p : Option (Fin 64 × MPick), Common.fixed shake (Pingo.Honest.choose ρ k mu x) = pure p ∧
    Common.fixed shake (Pingo.steer ρ k mu x) = pure (p.map (·.2)) ∧ ∀ c ∈ p, JointTest.Fit c.2.c := by
  let y (j : Fin 64) := shake (mu ++ Common.w1Encode (ρ.high k x j))
  let c (j : Fin 64) := Common.sampleInBall (shake (ofFn (JointTest.seedOf (y j))))
  refine ⟨(ρ.pick k x c).map fun j => (j, ⟨JointTest.seedOf (y j), c j⟩), (fixed_seq shake _ _ (fixed_each shake _ _ y fun _ => rfl)).trans
    (fixed_seq shake _ _ (fixed_each shake _ _ c fun _ => rfl)), ((fixed_seq shake _ _ (fixed_each shake _ _ y fun _ => rfl)).trans
    (fixed_seq shake _ _ (fixed_each shake _ _ c fun _ => rfl))).trans (congrArg PMF.pure (Option.map_map ..).symm), fun p hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
  have : j ∈ (List.finRange 64).filter fun j => decide (JointTest.Fit (c j)) := by
    have q (l : List (Fin 64)) (f : Fin 64 → ℤ) (t : Prop) [Decidable t] (e : (if t then l.head? else l.argmin f) = some j) : j ∈ l := by
      split at e
      exacts [List.mem_of_mem_head? e, List.argmin_mem e]
    exact q _ _ _ hj
  have f : JointTest.Fit (c j) := of_decide_eq_true (List.mem_filter.1 this).2
  clear_value c
  exact f

theorem rows_inj {ty} {N : Usize} (hN : 0 < N.val) : ∀ a b : List (Std.Array (UScalar ty) N),
    a.flatMap (nats ·.val) = b.flatMap (nats ·.val) → a = b
  | [], [], _ => rfl
  | [], y :: _, h => by have := congrArg List.length h; simp [nats] at this; omega
  | x :: _, [], h => by have := congrArg List.length h; simp [nats] at this; omega
  | x :: a, y :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [nats])
    rw [rows_inj hN a b h2, Aeneas.Std.Array.ext x y (List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h1)]
theorem pick_one {ρ k x y} {p q : Pick} (hp : IsPick ρ k x p y) (hq : IsPick ρ k x q y) : p = q := by
  obtain ⟨⟨a, b⟩, f, w, h, c⟩ := p; obtain ⟨⟨a', b'⟩, f', w', h', c'⟩ := q
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp; obtain ⟨q1, q2, q3, q4, q5⟩ := hq
  have e := p4.trans q4.symm
  dsimp only at *
  obtain rfl : a = a' := UScalar.eq_of_val_eq (congrArg Prod.fst e)
  obtain rfl : b = b' := UScalar.eq_of_val_eq (congrArg Prod.snd e)
  obtain rfl : w = w' := alloc.vec.Vec.ext _ _ (rows_inj (by simp) _ _ (p5.trans q5.symm))
  obtain rfl : h = h' := Aeneas.Std.Array.ext _ _ (by rw [← unbytes_bytes h.val, p1, ← q1, unbytes_bytes])
  obtain rfl : c = c' := Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ e => IScalar.eq_of_val_eq e) (p2.trans q2.symm))
  rw [p3, q3]
theorem pick_of {ρ k x y} {p : Pick} (h : IsPick ρ k x p y) : World.pickOf p = y.2 := by
  obtain ⟨j, ct, c⟩ := y
  simp only [World.pickOf, h.1, MPick.mk.injEq]
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simp only [fix, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp), List.getElem?_ofFn]; simp
  · have := congrArg (·[i.val]!) h.2.1
    simp only [ofFn_bang] at this
    rw [← this, ints, getElem!_pos _ _ (by simp), getElem!_pos _ _ (by simp), List.getElem_map]

def valueOf (ρ : Rules) (k : Common.KeyOnly.Public) (x : Common.Pad 10) (y : Fin 64 × MPick) : Pick :=
  if h : ∃ p, IsPick ρ k x p y then h.choose else unpick y.2
theorem value_pick {ρ k x y} (h : JointTest.Fit y.2.c) : World.pickOf (valueOf ρ k x y) = y.2 := by
  unfold valueOf
  split
  · rename_i e; exact pick_of e.choose_spec
  · exact pick_unpick _ h.2.2
theorem value_eq {ρ k x y a} (h : IsPick ρ k x a y) : a = valueOf ρ k x y := by
  have e : ∃ p, IsPick ρ k x p y := ⟨a, h⟩
  rw [valueOf, dif_pos e]; exact pick_one h e.choose_spec
def padOf (l : List ℕ) : Common.Pad 10 := fun c => (l[c.val]! : ℕ)
theorem pad_back (x : Common.Pad 10) : padOf (ofFn fun c => (x c).val) = x :=
  funext fun c => by rw [padOf, ofFn_bang, ZMod.natCast_zmod_val]
theorem back_pad (l : List ℕ) (ll : l.length = 6 * 256) (lb : ∀ v ∈ l, v < 1024) : l = ofFn fun c => (padOf l c).val :=
  List.ext_getElem (by rw [ll, List.length_ofFn]) fun i h1 h2 => by
    rw [List.getElem_ofFn, padOf, getElem!_pos l i h1]; exact (ZMod.val_natCast_of_lt (lb _ (List.getElem_mem h1))).symm
def chosen (ρ : Rules) (k : Common.KeyOnly.Public) (mu : Bytes) (x : Common.Pad 10) : Option (Fin 64 × MPick) := (steered ρ k mu x).choose
theorem chosen_spec (ρ : Rules) (k mu x) : Common.fixed shake (Honest.choose ρ k mu x) = pure (chosen ρ k mu x) ∧
    Common.fixed shake (Pingo.steer ρ k mu x) = pure ((chosen ρ k mu x).map (·.2)) ∧
    ∀ c ∈ chosen ρ k mu x, JointTest.Fit c.2.c := (steered ρ k mu x).choose_spec
attribute [irreducible] chosen valueOf
/-- The model's choice, as a value of the code. -/
def steerOf (ρ : Rules) (k : Common.KeyOnly.Public) (mu : Bytes) (l : List ℕ) : Option Pick :=
  (chosen ρ k mu (padOf l)).map (valueOf ρ k (padOf l))
theorem steer_model (ρ k mu) (x : Common.Pad 10) :
    Common.fixed shake (Pingo.steer ρ k mu x) = pure ((steerOf ρ k mu (ofFn fun c => (x c).val)).map World.pickOf) := by
  obtain ⟨-, h1, h2⟩ := chosen_spec ρ k mu x
  rw [h1, steerOf, pad_back]
  generalize chosen ρ k mu x = p at h2
  rcases p with _ | y
  · rfl
  · rw [Option.map_some, Option.map_some, Option.map_some, value_pick (h2 y rfl)]
theorem steer_fit (ρ k mu l) : ∀ c ∈ steerOf ρ k mu l, JointTest.Fit (World.pickOf c).c := by
  intro c hc
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
  have f := (chosen_spec ρ k mu _).2.2 y hy
  rw [value_pick f]; exact f
theorem steer_code {T k n} (h : SteersAs T k n) (mu) (cells : Slice (Std.Array U16 256#usize)) (t : Usize) (ht : t.val < 2 ^ 16)
    (hl : cells.length = 6) (hc : ∀ p ∈ cells.val, ∀ v ∈ p.val, v.val < 1024) : steer.steer T mu cells t ⦃ r =>
      r = steerOf (.spec t.val n) k (bytes mu.val) (cells.val.flatMap (nats ·.val)) ∧ ∀ c ∈ r, ∀ v ∈ c.c.val, |v.val| ≤ 1 ⦄ := by
  generalize el : cells.val.flatMap (nats ·.val) = l
  have ll : l.length = 6 * 256 := by
    rw [← el, List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun a _ => by simp [nats], List.map_const', List.sum_replicate,
      show cells.val.length = 6 from hl]; rfl
  have lb : ∀ v ∈ l, v < 1024 := fun v hv => by
    rw [← el] at hv
    obtain ⟨p, hp, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hc p hp u hu
  refine spec_mono (h mu cells t (padOf l) ht (el.trans (back_pad l ll lb))) fun r hr => ?_
  obtain ⟨h1, -, h2⟩ := chosen_spec (.spec t.val n) k (bytes mu.val) (padOf l)
  rw [sure_pure h1] at hr
  rw [steerOf]
  generalize chosen (.spec t.val n) k (bytes mu.val) (padOf l) = p at hr h2
  cases hr with
  | none => exact ⟨rfl, nofun⟩
  | @some a y hr =>
    refine ⟨congrArg some (value_eq hr), ?_⟩
    rintro _ ⟨⟩ v hv
    have : v.val ∈ ofFn y.2.c := hr.2.1 ▸ List.mem_map_of_mem hv
    obtain ⟨i, e⟩ := (List.mem_ofFn' _ _).1 this
    exact e ▸ (h2 y rfl).2.2 i

variable [Ext] [Nonempty Scores.KeptWords]
def Gave (tr : Bytes) (b k p : ℕ) (w : latent.Twist) : Prop :=
  ∃ (a : Digest) (x y z : Usize), bytes a.val = tr ∧ x.val = b ∧ y.val = k ∧ z.val = p ∧ latent.twist a x y z = ok w
def twistOf (tr : Bytes) (b k p : ℕ) : Option latent.Twist := if h : ∃ w, Gave tr b k p w then some h.choose else none
def Has (w : latent.Twist) (T : Vectors) : Prop := IsRotation w.rotation T ∧ latent.Twist.void w = ok (decide T.Void)
def keptOf (w : latent.Twist) : Scores.KeptWords := epsilon fun ω => Has w (Scores.vectors ω.1)
def vecOf (w : latent.Twist) : Vectors := Scores.vectors (keptOf w).1
omit [Nonempty Scores.KeptWords] in
theorem gave_code {a : Digest} {x y z : Usize} {w} (h : Gave (bytes a.val) x.val y.val z.val w) : latent.twist a x y z = ok w := by
  obtain ⟨a', x', y', z', h1, h2, h3, h4, e⟩ := h
  obtain rfl : a' = a := Aeneas.Std.Array.ext _ _ (by rw [← unbytes_bytes a'.val, h1, unbytes_bytes])
  rwa [UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3, UScalar.eq_of_val_eq h4] at e
theorem gave_has (hp : Proposes) (hw : Words64) {tr b k p w} (h : Gave tr b k p w) : w.shift.val < 2 ^ 32 ∧ Has w (vecOf w) := by
  obtain ⟨a, x, y, z, -, -, -, -, e⟩ := h
  have r := twists hp hw a x y z
  dsimp only at r
  rw [e] at r
  generalize eo : vectorsAt _ = o at r
  rcases o with _ | T
  · have : (ok w : Result _) ⦃ _ => True ⦄ := (spec_ok _).2 trivial
    rw [show ok w = div from r] at this
    exact (spec_div.1 this).elim
  · have := (spec_ok _).1 r
    obtain ⟨ω, rfl⟩ := asKept.2 _ T eo
    exact ⟨this.1 ▸ Nat.mod_lt _ (by norm_num), epsilon_spec (p := fun ω : Scores.KeptWords => Has w (Scores.vectors ω.1)) ⟨ω, this.2⟩⟩
end Ow
open Ow

theorem ownRest : OwnRest := by
  intro _ _ hp hm hw key r k hr hk ht
  have d2 : 0 < r.dev2 ∧ r.dev2 ≤ 50000 ∧ r.active < 2 ^ 16 := by
    have : ∀ r ∈ Coin.rows.take 10, 0 < r.dev2 ∧ r.dev2 ≤ 50000 ∧ r.active < 2 ^ 16 := by decide +kernel
    exact this r hr.2
  have hs := steers hw _ k _ r.dev2 hr.1.dev2 d2.1 d2.2.1 hk
  rw [ht] at hs
  replace hs : SteersAs key.group.val.steering k r.dev2 := (spec_ok key.group.val.steering).1 hs
  refine ⟨twistOf, fun w => decide (vecOf w).Void, fun w => (vecOf w).matrix, steerOf (.spec r.active r.dev2) k,
    fun w => (⟨w.shift.val, w.shift.bv.isLt⟩, keptOf w), fun O live he =>
    ⟨⟨he.start, he.verdict, he.step⟩, fun tr b k p => ?_, fun mu cells h1 h2 => ?_⟩, fun tr b k p w hw' => ?_, steer_model _ _, steer_fit _ _⟩
  · show Runs _ (twistOf _ _ _ _) _
    unfold twistOf
    split
    · rename_i h
      have g := h.choose_spec
      obtain ⟨g1, g2, g3⟩ := gave_has hp hw g
      rw [gave_code g]
      refine .ok ⟨rfl, g1, g3, fun v => ?_⟩
      have v : ¬ (vecOf h.choose).Void := of_decide_eq_false v
      refine spec_mono (hm _ _ _ _ _ _ (gave_code g) g2 v) fun m e => ?_
      exact ⟨e, matrix_lt _ g2.1 v⟩
    · rename_i h
      have q := twists hp hw tr b k p
      dsimp only at q
      generalize vectorsAt _ = o at q
      rcases o with _ | T
      · exact q
      · obtain ⟨w, e, -⟩ := spec_imp_exists q
        exact absurd ⟨w, tr, b, k, p, rfl, rfl, rfl, rfl, e⟩ h
  · have := steer_code hs mu cells key.group.val.d.row.active (hr.1.active ▸ d2.2.2) h1 h2
    rwa [hr.1.active] at this
  · unfold twistOf at hw'
    split at hw'
    · cases hw'
      obtain ⟨g1, g2, -⟩ := gave_has hp hw (Exists.choose_spec ‹_›)
      exact ⟨g1, g2, congrArg Nat.cast (Nat.mod_eq_of_lt g1), rfl, decide_eq_true_iff.symm⟩
    · cases hw'

end Refine.Pingo
