import Refine.Glaze.Statement.Gates
import Refine.Glaze.Witness.Trial
import Refine.Glaze.Proof.Listed.Rows
/-! # A rest that the check refuses, and a file that Rate refuses -/
noncomputable section
namespace Refine.Glaze.Gates
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset Steering
open Common (Bytes q)
open Fips204 (R)
open Mldsa (par read)
open Nonce (sq_range)

theorem refuses : Refuses := by
  intro r d hr D s s0 s1
  have h := (Listed.atRows r d (.inr hr) D).1
  have l1 : 1 ≤ (Listed.rowOf d).l := by simp only [Listed.rowOf, KeyCheck.rowOf]; cases d.format <;> decide
  generalize Listed.rowOf d = ρ at h l1 ⊢
  let a : R := .ofFn fun i => if i.val = 0 then 2 ^ 21 else 0
  refine ⟨.replicate (ρ.l + ρ.k) a, List.length_replicate, ?_⟩
  generalize ex : List.replicate (ρ.l + ρ.k) a = x
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩ := h.pos
  have big : 2 ^ 42 ≤ KeyCheck.part x 0 ρ.l 0 := by
    rw [Listed.part_zero]
    refine le_trans ?_ (single_le_sum (f := fun j : ℕ => Glaze.sq (x[j]! : R).toList) (fun _ _ => Nonce.sq_nonneg' _) (mem_Ico.2 ⟨le_rfl, l1⟩))
    rw [← ex, getElem!_pos _ 0 (by rw [List.length_replicate]; omega), List.getElem_replicate, sq_range]
    refine le_trans ?_ (single_le_sum (f := fun e : ℕ => a[e]! ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 (by norm_num : 0 < 256)))
    rw [Nonce.ofFn_get _ 0 (by norm_num)]; norm_num
  have g0 : (2 : ℤ) ^ 42 * (ρ.v₁.2 * (2 : ℤ) ^ 64) / (ρ.v₁.1 * (2520 : ℤ) ^ 2) ≤ (Listed.gamma ρ x s)[0]! := by
    have nn (a b) (v : ℤ × ℤ) (h1 : 0 < v.1) (h2 : 0 < v.2) : 0 ≤ (KeyCheck.part x a b 0 * (v.2 * 2 ^ 64)).tdiv (v.1 * s ^ 2) :=
      Int.tdiv_nonneg (mul_nonneg (Listed.part_nonneg ..) (by positivity)) (by positivity)
    have v := fun v hv => (h.variances v hv).1
    have w := fun v hv => (h.variances v hv).2.2.1
    have p (u) (hu : u ∈ [ρ.v₁, ρ.v₀, ρ.v₂]) : 0 < u.1 := by have := v u hu; have := w u hu; omega
    have p1 := p ρ.v₁ (by simp); have q1 := v ρ.v₁ (by simp)
    rw [Listed.gamma, Nonce.ofFn_get _ 0 (by norm_num), Fin.mk_zero', add_assoc]
    refine le_add_of_le_of_nonneg ?_ (add_nonneg (nn _ _ _ (p _ (by simp)) (v _ (by simp))) (nn _ _ _ (p _ (by simp)) (v _ (by simp))))
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]
    refine Int.le_ediv_of_mul_le (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right big (by positivity)))
    refine le_trans ?_ (Int.ediv_mul_le _ (show ρ.v₁.1 * 2520 ^ 2 ≠ 0 by positivity))
    gcongr
  have room := (h.variances ρ.v₁ (by simp)).2.2.2.2
  have t0 : 0 ≤ ρ.tau := le_trans (by norm_num) h.sizes.2.2.1
  have := mul_le_mul_of_nonneg_left g0 t0
  rw [Listed.check, if_pos fun k => by have := k.1; simp only [Listed.room] at this; omega]

/-- Zero rows y, and a long v0. -/
def Long (F : File) : Prop := (∀ j < 512, ∀ p < 256, F.y j p = 0) ∧ ∀ p < 256, F.v0 p = 4013373
theorem long (m : ℕ) (hm : m = 618304) : Long (Centred.decode (.replicate m 0 ++ .replicate 768 61)) := by
  refine ⟨fun j hj p hp => ?_, fun p hp => ?_⟩
  · show Centred.signed _ _ 3 = 0
    rw [Centred.signed, List.drop_append_of_le_length (by rw [List.length_replicate]; omega), List.drop_replicate,
      List.take_append_of_le_length (by rw [List.length_replicate]; omega), List.take_replicate, min_eq_left (by omega)]
    decide
  · show Centred.signed _ _ 3 = _
    rw [Centred.signed, ← hm, ← List.drop_drop, List.drop_left' List.length_replicate, List.drop_replicate, List.take_replicate,
      min_eq_left (by omega)]
    decide
theorem far {S : Steering.Key} {F} (hF : Long F) (e : S.file = some F) {mu x T y} (h : steer S mu x T = some y) : |y.shift 0 0| = 4013373 := by
  have len : x.length = S.P.k * 256 := by by_contra c; rw [steer, if_pos c] at h; cases h
  rw [Steer.steer_placed S mu x T len] at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [placed, e, Pick.shift]
  rw [Nonce.ofFn_get _ 0 (by norm_num), centring, File.centre]
  rw [sum_eq_zero fun j hj => by rw [hF.1 j (mem_range.1 hj) 0 (by norm_num), mul_zero]]
  generalize (Option.getD _ _ : ℕ × ℕ).2 = o
  have := Nat.mod_lt o (by norm_num : 0 < 256)
  rw [Steering.turn, Steering.sign]
  split_ifs <;> rw [hF.2 _ (by omega)] <;> decide
theorem noise_le {dev f i y} (hd : |dev| ≤ 135000) (h : Centred.noise dev f i = some y) : |y.1[0]!| ≤ 1957500 := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l, a⟩ := draws_all (P := fun g : ℤ × ℤ => |g.1| ≤ 29 * 2 ^ 47) (fun _ _ e => (Rotation.pair_le e).1) hp
  obtain ⟨g, t, e⟩ := List.exists_cons_of_length_eq_add_one l
  have := a g (e ▸ List.mem_cons_self)
  simp only [e, List.flatMap_cons, List.cons_append, List.map_cons, List.getElem!_cons_zero]
  refine Rotation.roundedUp_abs (by norm_num) ?_
  rw [abs_mul]
  exact (mul_le_mul hd this (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem never {F} (hF : Long F) (f A dev cell) (r : params.Row) (hd : |r.dev1.val| ≤ 135000) (bd t) :
    ∀ y ∈ Centred.trial (Steering.keyOf f A [] dev cell (some F)) r bd t, y.1 = false := by
  intro y h
  unfold Centred.trial at h
  dsimp only at h
  split at h
  · cases h; rfl
  · rename_i pick e
    have s := far hF rfl e
    obtain ⟨⟨n, i⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [← Option.some.inj h, decide_eq_false_iff_not]
    intro z
    have a : |n[0]! + pick.shift 0 0| < _ := z.1 0 (by norm_num)
    have b : |n[0]!| ≤ 1957500 := noise_le hd hn
    have c : ((Steering.keyOf f A [] dev cell (some F)).P.gamma1 : ℤ) = 524288 ∧ (0 : ℤ) ≤ (Steering.keyOf f A [] dev cell (some F)).P.beta := by
      exact ⟨by show ((par (setOf f)).gamma1 : ℤ) = _; cases f <;> decide, by positivity⟩
    rw [abs_lt] at a
    rw [abs_le] at b
    rcases abs_eq (by norm_num) |>.1 s with s | s <;> omega
/-- The draws of noise do not read the file. -/
theorem ends {S S' : Steering.Key} (e : S'.P = S.P) {r bd t ct} (h : Centred.trial S r bd t = some (true, ct)) :
    ∃ y, Centred.trial S' r bd t = some y := by
  unfold Centred.trial at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  obtain ⟨⟨n, i⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, hm, -⟩ := Option.bind_eq_some_iff.1 h
  split
  · exact ⟨_, rfl⟩
  · rw [← e] at hn hm
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨_, hn, Option.bind_eq_some_iff.2 ⟨_, hm, rfl⟩⟩⟩
theorem under {S r bd} (h : ∀ t, ∀ y ∈ Centred.trial S r bd t, y.1 = false) (hb : 0 < r.bar.val) : ∀ y ∈ Centred.rate S r bd, y = none := by
  have all (l : List ℕ) (p) : ∀ y ∈ l.foldlM (fun (x : ℤ × Bytes) t => if x.1 + (4096 - t : ℕ) < r.bar.val then some (x.1, x.2)
      else (Centred.trial S r bd t).map fun y => (x.1 + y.1.toInt, x.2 ++ y.2.take (S.P.lambda / 4))) (0, p), y.1 = 0 := by
    induction l generalizing p with
    | nil => rintro _ ⟨⟩; rfl
    | cons t l ih =>
      intro y e
      obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
      dsimp only at hz
      split at hz
      · cases hz; exact ih _ _ e
      · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hz
        rw [h t w hw] at e
        exact ih _ _ e
  intro y e
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  exact if_pos ((all _ _ z hz).trans_lt hb)
theorem fails : Fails := by
  obtain ⟨m, hm⟩ : ∃ m, m = 618304 := ⟨_, rfl⟩
  have L := long m hm
  have rows (r) (hr : IsListed r) (h0 : r.dev0.val ≠ 0) : |r.dev1.val| ≤ 135000 ∧ 0 < r.bar.val := by
    obtain ⟨a, e, mem⟩ := hr
    have t := Wide.tabled
    rw [Wide.Tabled, e, spec_ok] at t
    have : ∀ c ∈ a.val.map Wide.shown, c.2[7]! ≠ 0 → |c.2[5]!| ≤ 135000 ∧ 0 < c.2[12]! := by rw [t]; decide +kernel
    exact this _ (List.mem_map_of_mem mem) h0
  refine ⟨.replicate m 0 ++ .replicate 768 61, by rw [List.length_append, List.length_replicate, List.length_replicate, hm], fun r hr h0 => ?_, ?_⟩
  · have no (f A c) := never L f A r.dev2.val c r (rows r hr h0).1
    refine ⟨fun f A => no f A _, fun p A l y e => ?_⟩
    unfold Centred.install at e
    dsimp only at e
    split_ifs at e
    · cases e; exact ⟨_, rfl⟩
    · cases e; exact ⟨_, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [under (no _ _ _ _) (rows r hr h0).2 z hz]
      exact ⟨_, rfl⟩
  · obtain ⟨_, -, A, -, r, bd, hr, one, t, ht, ct, e⟩ := Centred.met
    have h0 : r.dev0.val ≠ 0 := by
      obtain ⟨a, e, mem⟩ := hr
      have t := Wide.tabled
      rw [Wide.Tabled, e, spec_ok] at t
      have : ∀ c ∈ a.val.map Wide.shown, c.2[0]! = 1 → c.2[7]! ≠ 0 := by rw [t]; decide +kernel
      exact this _ (List.mem_map_of_mem mem) (by show (r.number.val : ℤ) = 1; exact_mod_cast one)
    obtain ⟨⟨b, c⟩, hy⟩ := ends (S' := Steering.keyOf .MlDsa65 A [] r.dev2.val ((q - 1) / 2 ^ r.cell_bits.val)
      (some (Centred.decode (.replicate m 0 ++ .replicate 768 61)))) (by simp only [Steering.keyOf]) e
    obtain rfl : b = false := never L _ A _ _ r (rows r hr h0).1 bd t _ hy
    exact ⟨r, A, bd, hr, h0, t, ht, c, hy⟩

end Refine.Glaze.Gates
