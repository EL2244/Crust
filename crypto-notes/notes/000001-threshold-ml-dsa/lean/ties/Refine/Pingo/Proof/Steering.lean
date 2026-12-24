import Refine.Pingo.Statement.Steering
import Refine.Pingo.Proof.Steering.Choice
import Refine.Pingo.Proof.Steering.Words
import Refine.Pingo.Proof.Steering.Near
import Refine.Pingo.Proof.Steering.Parts
import Refine.Pingo.Proof.Steering.Table
import Refine.Pingo.Proof.Claim
/-! # steer is the model's choice -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open Refine.Mldsa (Gives read)
open _root_.JointTest (Rules Chal Fit polyMul conjugate)
namespace Ch

open Fips204 (real)
open Common (highBits lowBits each)
open _root_.Pingo.Honest (choose)
theorem fixed_then {Q α β : Type} {R : Q → Type} (g : (q : Q) → R q) (p : Common.Prog Q R α) (f : α → Common.Prog Q R β) {a}
    (h : Common.fixed g p = pure a) : Common.fixed g (p >>= f) = Common.fixed g (f a) := by
  have : Common.fixed g (p >>= f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := by
    clear h
    induction p with
    | ret x => exact (PMF.pure_bind x fun a => Common.fixed g (f a)).symm
    | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask x k ih => exact ih _
  rw [this, h]; exact PMF.pure_bind ..
theorem fixed_all {Q β : Type} {R : Q → Type} (g : (q : Q) → R q) : ∀ (n : ℕ) (f : Fin n → Common.Prog Q R β) (r : Fin n → β),
    (∀ i, Common.fixed g (f i) = pure (r i)) → Common.fixed g (each n f) = pure r
  | 0, _, _, _ => congrArg PMF.pure (funext fun i => i.elim0)
  | n + 1, _, r, h => (fixed_then g _ _ (h 0)).trans ((fixed_then g _ _ (fixed_all g n _ (fun i => r i.succ) fun i => h i.succ)).trans
      (congrArg PMF.pure (Fin.cons_self_tail r)))
theorem seed_eq (m : Bytes) : List.ofFn (JointTest.seedOf (shake m)) = real.h m 48 := rfl
/-- The model's choice under SHAKE256. -/
theorem choose_eq (ρ : Rules) (k mu x) : let M (j : Fin 64) := mu ++ Common.w1Encode (ρ.high k x j)
    Common.fixed shake (choose ρ k mu x) = pure ((ρ.pick k x fun j => ballOf (M j)).map fun j => (j, ⟨JointTest.seedOf (shake (M j)), ballOf (M j)⟩)) := by
  intro M
  refine (fixed_then _ _ _ (fixed_all _ _ _ (fun j => shake (M j)) fun _ => rfl)).trans
    ((fixed_then _ _ _ (fixed_all _ _ _ (fun j => ballOf (M j)) fun j => ?_)).trans rfl)
  exact (fixed_then _ _ _ rfl).trans rfl
theorem modpm_le (x m : ℤ) (hm : 0 < m) : |Common.modpm x m| ≤ m := by
  have := Int.emod_nonneg x hm.ne'; have := Int.emod_lt_of_pos x hm
  unfold Common.modpm; rw [abs_le]; split_ifs <;> omega
theorem low_le (p : Common.Vec 6 Fq) (x) : |lowBits p x| ≤ 2 ^ 19 := by
  have := abs_le.1 (modpm_le (p x).val 523776 (by norm_num))
  (rewrite [Common.lowBits_fun]; beta_reduce; rewrite [Common.decompose_fun]; beta_reduce); rw [abs_le]; dsimp only; split_ifs <;> dsimp only <;> omega
theorem t0_le (t : Common.Vec 6 Fq) (x) : |Common.low t x| ≤ 2 ^ 12 := by
  have := Int.emod_nonneg (t x).val (show (8192 : ℤ) ≠ 0 by norm_num); have := Int.emod_lt_of_pos (t x).val (show (0 : ℤ) < 8192 by norm_num)
  (rewrite [Common.low_fun]; beta_reduce; unfold Common.modpm); rw [abs_le]; split_ifs <;> omega
theorem flat_high {v : List (Std.Array U32 256#usize)} {hi} (h : HighIs v hi) : v.flatMap (nats ·.val) = List.ofFn fun i => (hi i).val := by
  have key : ∀ (v : List (Std.Array U32 256#usize)), (v.flatMap (nats ·.val)).length = v.length * 256 ∧
      ∀ i < v.length * 256, (v.flatMap (nats ·.val))[i]! = ((v[i / 256]!).val[i % 256]!).val := fun v => by
    induction v with
    | nil => simp
    | cons a v ih =>
      have la : (nats a.val).length = 256 := by rw [nats, List.length_map]; exact a.property
      refine ⟨by rw [List.flatMap_cons, List.length_append, la, ih.1, List.length_cons]; omega, fun i hi => ?_⟩
      rw [List.flatMap_cons, List.length_cons] at *
      by_cases c : i < 256
      · rw [getElem!_pos _ i (by rw [List.length_append]; omega), List.getElem_append_left (by omega), show i / 256 = 0 by omega, Nat.mod_eq_of_lt c,
          List.getElem!_cons_zero, getElem!_pos a.val i (by rw [a.property]; exact c)]
        exact List.getElem_map ..
      · rw [getElem!_pos _ i (by rw [List.length_append, ih.1]; omega), List.getElem_append_right (by omega), ← getElem!_pos, la, ih.2 _ (by omega),
          show i / 256 = (i - 256) / 256 + 1 by omega, List.getElem!_cons_succ, show (i - 256) % 256 = i % 256 by omega]
  obtain ⟨a, b⟩ := key v
  rw [h.1] at a b
  exact List.ext_getElem (by rw [a, List.length_ofFn]) fun i h1 h2 => by
    rw [List.getElem_ofFn, ← h.2, ← b i (a ▸ h1), getElem!_pos]

theorem cost_total (dev N P t j c) : Glaze.Play.costAt dev P (moveOf N (lowBits P) j) (Common.scale c t) = total dev N (lowBits P) t j c :=
  Finset.sum_congr rfl fun i _ => by unfold costOf; with_reducible rfl
theorem move_of (N P) (j : Fin 64) (i) : Glaze.Play.moveAt N P j i = moveOf N (lowBits P) j i := by
  unfold Glaze.Play.moveAt moveOf; with_reducible rfl
theorem pick_eq (ρ : Rules) (k x) (M : ℕ → Bytes) (f : Fin 64 → ℤ) (hf : ∀ j, ρ.cost k x j (ballOf (M j)) = f j) :
    (ρ.pick k x fun j => ballOf (M j)) = chosen (decide ((x 0).val % 16 = 0)) M f 64 := by
  simp only [Rules.pick, chosen, hf, decide_eq_true_eq, List.take_of_length_le (List.length_finRange.le)]
theorem first_cell {n : ℕ} [NeZero n] (cells : List (Std.Array U16 256#usize)) (x : Fin n → ℕ) (h : cells.flatMap (nats ·.val) = List.ofFn x) :
    ∃ h : 0 < cells.length, (cells[0].val[0]!).val = x 0 := by
  have p := Nat.pos_of_ne_zero (NeZero.ne n)
  cases cells with
  | nil => have := congrArg List.length h; rw [List.length_ofFn] at this; exact absurd this p.ne
  | cons a l =>
    have la : 0 < a.val.length := by rw [a.property]; simp
    have := congrArg (·[0]?) h
    simp only [List.flatMap_cons] at this
    rw [List.getElem?_append_left (by simpa [nats] using la), List.getElem?_ofFn, dif_pos p, nats, List.getElem?_map, List.getElem?_eq_getElem la] at this
    exact ⟨by simp, by rw [List.getElem_cons_zero, getElem!_pos a.val 0 la]; exact Option.some.inj this⟩

theorem picked (ρ : Rules) (k x) (p : Pick) (j : Fin 64) (m : Bytes) (h0 : p.first = none) (h1 : p.offset.1.val = (ρ.offset k x).1.val)
    (h2 : p.offset.2.val = (ρ.offset k x).2.val) (h3 : HighIs p.w1.val (ρ.high k x j)) (h4 : Drawn (p.c_tilde, p.c) m) :
    IsPick ρ k x p (j, ⟨JointTest.seedOf (shake m), ballOf m⟩) := by
  have a := flat_high h3
  obtain ⟨b, c⟩ := h4
  rw [← seed_eq] at b
  unfold IsPick
  refine ⟨?_, ?_, h0, by rw [h1, h2], ?_⟩
  · with_reducible exact b
  · unfold ballOf; with_reducible exact c
  · with_reducible exact a

theorem steer_spec (hw : Words64) {T k dev} (hd : dev ≤ 50000) (hT : St.TableIs T k dev) : SteersAs T k dev := by
  intro mu cells t x ht hc
  generalize hρ : Rules.spec t.val dev = ρ
  have fr := St.front_spec hT cells t x ht hc
  rw [hρ] at fr
  obtain ⟨P, hP⟩ : ∃ P, P = ρ.point k x := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = JointTest.largest (lowBits P) := ⟨_, rfl⟩
  have near : ρ.near k x = N := by rw [hN, hP, ← hρ]; exact Glaze.Play.near_spec
  have move (j : Fin 64) (i) : ρ.move k x j i = moveOf N (lowBits P) j i := by rw [Glaze.Play.move_eq, near, ← hP, move_of]
  let M (j : ℕ) : Bytes := bytes mu.val ++ Common.w1Encode fun i => highBits P i + (moveOf N (lowBits P) j i : ZMod 16)
  have high (j : Fin 64) : ρ.high k x j = fun i => highBits P i + (moveOf N (lowBits P) j i : ZMod 16) := funext fun i => by
    rw [Rules.high, move, hP]
  have cost (j : Fin 64) (c) : ρ.cost k x j c = total dev N (lowBits P) (Common.low k.2) j c := by
    rw [← hρ, Glaze.Play.cost_spec, hρ, ← hP, funext (move j), cost_total]
  obtain ⟨cl, c0⟩ := first_cell _ _ hc
  unfold steer.steer
  dsimp only at fr ⊢
  step with fr as ⟨w, f1⟩
  refine spec_bind f1 ?_
  rintro ⟨b, e⟩ ⟨f2, f2', f3⟩
  simp only [uncurry_apply_pair]
  rw [← hP] at f3
  refine spec_bind f3 ?_
  rintro ⟨hi, lo⟩ ⟨g1, g2⟩
  simp only [uncurry_apply_pair]
  step with St.nearest_spec lo _ g2 (fun y => (low_le P y).trans_lt (by norm_num)) as ⟨nr, g3⟩
  rw [← hN] at g3
  step with St.others_spec hi.deref lo nr _ _ _ (by rw [deref_val]; exact g1) g2 g3 as ⟨ot, g4⟩
  step with St.words_spec mu hi.deref (by rw [deref_val]; exact g1) as ⟨pl, g5⟩
  step as ⟨a, ea⟩
  step with Mldsa.read_spec a 0#usize (by simp) as ⟨i, ei⟩
  have vi : i.val = (x 0).val := by rw [ei, ea]; exact c0
  simp only [lift, bind_tc_ok]
  have fo : decide (i &&& 15#u16 = 0#u16) = decide ((x 0).val % 16 = 0) := by
    rw [decide_eq_decide, UScalar.eq_equiv, Scalar.and_low (k := 4) rfl, vi]; rfl
  rw [fo]
  step with search_spec _ M hw ⟨hT.rows, hd, t0_le _, g2, low_le P, g3⟩ hi ot pl
    (fun a ha => St.moved_words_spec pl hi.deref nr ot a ha (by rw [deref_val]; exact g1) g3 g4 g5) as ⟨pk, hp⟩
  have pick : (ρ.pick k x fun j => ballOf (bytes mu.val ++ Common.w1Encode (ρ.high k x j))) =
      chosen (decide ((x 0).val % 16 = 0)) M (fun j => total dev N (lowBits P) (Common.low k.2) j (ballOf (M j))) 64 := by
    simp only [high]
    exact pick_eq ρ k x M _ fun j => cost j _
  rw [sure_pure (choose_eq ρ k (bytes mu.val) x), pick]
  generalize chosen _ M _ 64 = q at hp
  cases hp with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]; exact .none
  | @some y j h =>
    obtain ⟨ch, ct, c⟩ := y
    simp only [branch_some, bind_tc_ok]
    step with last_spec hi g1 nr g3 ot g4 ch as ⟨h1, hh⟩
    obtain ⟨e1, e2, e3⟩ := h
    dsimp only at e1 e2 e3
    rw [e1, ← high] at hh
    refine .some (picked ρ k x _ j _ rfl f2 f2' hh ?_)
    rw [high]; exact ⟨e2, e3⟩

end Ch
theorem steers : Steers := fun hw p k dev n hd h0 h1 hp => spec_mono (St.new_spec p k dev n hd h0 h1 hp) fun _ h => Ch.steer_spec hw h1 h

end Refine.Pingo
