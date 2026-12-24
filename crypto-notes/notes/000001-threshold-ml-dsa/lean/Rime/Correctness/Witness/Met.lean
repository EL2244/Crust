import Rime.Correctness.Witness.World
/-! # The numbers of the witness, and the controls -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Shared.Games Rime.Model
open Rime.Witness.Honest (Kind)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf sampleInBall w1Encode PieceDist.draw first second
variable {ρ : Row} {W : World ρ.n} {x : Input ρ W} {r : Result ρ W} {k : Fin ρ.K} {p : Steered}

variable (x r k p) in
/-- An answered attempt with the values of the witness. -/
structure Shaped : Prop extends Good x r k p where
  row : ρ ∈ allowed
  answered : Answered x r k
  table_eq : x.τ = table x.S
  empty : format x.ctx x.msg = [0, 0]
  secret : x.s = spikes 768 0 (ρ.n.choose (ρ.t - 1)) (ρ.n.choose (ρ.t - 1))
  nonce_eq : ∀ i ∈ x.S.1, r.nonce i k = nonce ρ i
  w1_eq : p.w1 = high₀ x.S
  opened_eq : (r.steer k).1 = Correctness.opened x.S
  masks : ∀ K m lab, maskOf (W.prf.use K (.mask m lab)) ≠ 0
theorem first_zero {K : ℕ} {P : Fin K → Prop} {k : Fin K} (z : k.val = 0) (h : P k) : firstFour P k := decide_eq_true ⟨h, by
  rw [filter_eq_empty_iff.2 fun j _ u => absurd (z ▸ u.1 : j.val < 0) (Nat.not_lt_zero _)]; simp⟩
theorem shaped : Some Shaped := by
  intro ρ hρ
  have sz := allowed_sizes ρ hρ
  obtain ⟨X, hX⟩ := piece_draw ρ hρ
  obtain ⟨Y, hY⟩ := nonce_draw ρ hρ
  let h : Fin ρ.n := ⟨0, by omega⟩
  let k : Fin ρ.K := ⟨0, by omega⟩
  have w : Kind (world h X Y) :=
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨world h X Y, rfl, w, fun S suite => ?_⟩
  obtain ⟨x, st, τ, rfl, ctx, msg, E⟩ := starts hρ hX w (S := S)
  refine ⟨x, rfl, st, ?_⟩
  obtain ⟨r, run, c, n, a⟩ := runs hρ hY τ E
  obtain ⟨p, m, g⟩ := c.good hρ (a k).2
  have s : Shaped x r k p := ⟨g, hρ, (a k).2, τ, by rw [ctx, msg]; rfl,
    by rw [Input.s, E, sum_const, card_univ, card_pieces, smul_spikes, mul_one], fun i b => n i b k, by
      have := congrArg Pick.c g.pick ▸ g.passes
      rw [show x.φ = choosy (rest ρ) (high₀ x.S) from funext fun y => by rw [Input.φ, τ]; rfl] at this
      exact (choosy_pick (length_take64 _)).1 this, (a k).1, fun K m lab e => by
      have : (keyed X Y).use K (.mask m lab) = fun _ _ => 1 := by funext i; simp [Prf.use, keyed]
      rw [this] at e
      exact absurd (congrFun e 0) (by decide +kernel)⟩
  cases suite
  · exact ⟨r, run, k, (a k).2, p, m, s⟩
  have e (i) : (cut x r).z i k = r.z i k := if_pos (first_zero rfl fun j b => (c.flag j k).trans ((a k).2 j b))
  have an : Answered x (cut x r) k := fun i b => e i ▸ (a k).2 i b
  exact ⟨cut x r, gives_first.2 ⟨_, run, rfl⟩, k, an, p, m, ⟨g.pick, g.passes, g.logged,
    (congrArg (p.u + ·) (sum_congr rfl fun i _ => by rw [e i])).trans g.sum, g.opened, g.placed⟩, hρ, an, s.table_eq, s.empty,
    s.secret, s.nonce_eq, s.w1_eq, s.opened_eq, s.masks⟩

/-- The places of the signers' numbers in the first polynomial. -/
def Hit (x : Input ρ W) (i : Fin (6 * 256)) : Prop := ∃ j ∈ x.S.1, i.val = j.val
theorem sum_hit {M : Type} [AddCommMonoid M] (i) (a : M) : (∑ j ∈ x.S.1, if i.val = j.val then a else 0) = if Hit x i then a else 0 := by
  split
  · next u =>
    obtain ⟨j, m, e⟩ := u
    rw [sum_eq_single_of_mem j m (fun j' _ n => if_neg fun q => n (Fin.ext (q.symm.trans e))), if_pos e]
  · next u => exact sum_eq_zero fun j m => if_neg fun q => u ⟨j, m, q⟩
section
variable (h : Shaped x r k p)
include h
theorem Shaped.mat_eq : x.g.A = mat ρ := x.matrix.trans (by rw [h.table_eq]; rfl)
theorem Shaped.hits : #{i | Hit x i} = ρ.t := by
  have sz := allowed_sizes ρ h.row
  rw [← show #x.S.1 = ρ.t from x.S.2, ← card_image_of_injective x.S.1 (Fin.castLE_injective (show ρ.n ≤ 6 * 256 by omega))]
  exact congrArg card (Finset.ext fun i => by
    rw [mem_filter, mem_image, and_iff_right (mem_univ _)]
    exact exists_congr fun j => and_congr_right fun _ => ⟨fun e => Fin.ext e.symm, fun e => (congrArg Fin.val e).symm⟩)
theorem Shaped.key (i) : low x.g.key i = (if i.val = 0 then 2 else 1) * ρ.n.choose (ρ.t - 1) ∧
    (x.g.pk.t1 i).val = ρ.n.choose (ρ.t - 1) := by
  obtain ⟨-, -, -, -, n₁, n₂⟩ := row_facts ρ h.row
  have e : x.g.key = Common.image (mat ρ) x.s := h.mat_eq ▸ key_eq x
  have v := high_val x.g.key i
  rw [h.secret] at e
  generalize ρ.n.choose (ρ.t - 1) = n at n₁ n₂ e
  have : ((x.g.key i).val : ℤ) = 8193 * n + if i.val = 0 then n else 0 := by
    refine val_of_int ?_ (by split <;> omega) (by split <;> omega)
    rw [e, Common.image, Pi.add_apply, app_spike _ 3 0 n fun j => by simp [modq, spikes]]
    simp [matrix, modq, spikes]
  have l : low x.g.key i = (if i.val = 0 then 2 else 1) * n := by
    simp only [low_form, this, modpm]; split_ifs <;> omega
  refine ⟨l, ?_⟩
  rw [l, this] at v
  show (high x.g.key i).val = n
  split_ifs at v <;> omega
theorem Shaped.nonces (i) : ∃ m : ℤ, |m| ≤ 10 ∧ m % 2 = 0 ∧
    (∑ j ∈ x.S.1, x.g.A.app (modq (r.nonce j k).1)) i = 523776 * m + if Hit x i then 258888 else 0 := by
  obtain ⟨-, -, -, co, -⟩ := row_facts ρ h.row
  have sz := allowed_sizes ρ h.row
  choose m hm e using fun j : Fin ρ.n => app_nonce co (j := j) (by omega) (second ρ.V) i
  refine ⟨∑ j ∈ x.S.1, m j, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 2 fun j _ => by rcases hm j with u | u <;> simp [u]).trans
    (by rw [show #x.S.1 = ρ.t from x.S.2, nsmul_eq_mul]; omega)), Int.emod_eq_zero_of_dvd (dvd_sum fun j _ => by rcases hm j with u | u <;> simp [u]), ?_⟩
  rw [Finset.sum_apply, sum_congr rfl fun j a => by rw [h.nonce_eq j a, h.mat_eq, e j], sum_add_distrib, sum_hit, ← mul_sum, Int.cast_sum]
/-- The values at each place: the step u of the offset, the interval m, the high part, and the point that Combine reads. -/
theorem Shaped.place (i) : ∃ u m e : ℤ, (u = 1 ∨ u = -1 ∨ u = 3 ∨ u = -3) ∧ |m| ≤ 13 ∧ m % 2 = 1 ∧ |e| ≤ 1470 ∧
    x.g.A.app p.u i = 523776 * u ∧ p.w1 i = (m + if Hit x i then 1 else 0 : ℤ) ∧
    meant x r k p i = 523776 * m + (if Hit x i then 258888 else 0) + e := by
  obtain ⟨-, -, ⟨y₁, y₂⟩, -, n₁, n₂⟩ := row_facts ρ h.row
  have sz := allowed_sizes ρ h.row
  obtain ⟨j, u, -⟩ := h.placed
  obtain ⟨m, hm, e⟩ := app_offset (first ρ.V) (cells x.g.A ρ.hidden (r.steer k).1).shift i
  rw [← u, show matrix _ = x.g.A from h.mat_eq.symm] at e
  obtain ⟨m₀, l₀, ev, e₀⟩ := h.nonces i
  rw [abs_le] at l₀
  have c := sum_abs h.passes
  have b₁ : size (scale p.c x.s.2) ≤ 49 * 10 :=
    (size_scale_le c _).trans (Nat.mul_le_mul_left _ (h.secret ▸ (size_spikes _ _ _ _).2.trans n₂))
  have b₂ : size (scale p.c (low x.g.key)) ≤ 49 * 20 := (size_scale_le c _).trans (Nat.mul_le_mul_left _ (size_le_iff.2 fun i => by
    rw [(h.key i).1]; split <;> omega))
  refine ⟨m, m₀ + m, scale p.c (low x.g.key) i - scale p.c x.s.2 i, hm, by rw [abs_le]; omega, by omega, ?_, e, ?_, ?_⟩
  · have := natAbs_le_size (scale p.c x.s.2) i
    have := natAbs_le_size (scale p.c (low x.g.key)) i
    rw [abs_le]; omega
  · have near := natAbs_le_size (centred ((r.steer k).1 - ∑ i ∈ x.S.1, Common.image x.g.A (r.nonce i k))) i
    have c : #x.S.1 = ρ.t := x.S.2
    have := opened_near x.S.1 (card_pos.1 (by omega)) fun i => Common.image x.g.A (r.nonce i k)
    rw [c, ← openedAt.eq_1 x fun i => r.nonce i k, ← h.opened] at this
    obtain ⟨d, hd, ed⟩ : ∃ d : ℤ, d.natAbs ≤ 4100 * ρ.t ∧ (r.steer k).1 i = (∑ i ∈ x.S.1, Common.image x.g.A (r.nonce i k)) i + d :=
      ⟨_, near.trans this, by rw [centred, ZMod.coe_valMinAbs, Pi.sub_apply, add_sub_cancel]⟩
    have im : (∑ i ∈ x.S.1, Common.image x.g.A (r.nonce i k)) i =
        523776 * m₀ + (if Hit x i then 258888 else 0) + if Hit x i then (second ρ.V : Fq) else 0 := by
      simp only [Common.image]
      rw [sum_add_distrib, Pi.add_apply, e₀, Finset.sum_apply, ← sum_hit i (second ρ.V : Fq)]
      exact congrArg _ (sum_congr rfl fun j a => by rw [h.nonce_eq j a]; simp [modq, spikes])
    have g := cells_gap x.g.A ρ.hidden (r.steer k).1 0 i
    have w : (cells x.g.A ρ.hidden (r.steer k).1).w1 0 = p.w1 := by rw [h.opened_eq, h.mat_eq, h.w1_eq]; rfl
    rw [if_pos (flips_zero ..), ← u, w] at g
    generalize second ρ.V = Y at im y₁ y₂
    refine pin (e := d + if Hit x i then (Y : ℤ) - 264888 else 0) (by rw [abs_le]; split <;> omega) ?_
      (by rw [abs_le]; split <;> omega) g
    rw [Pi.add_apply, ed, im, e]
    split <;> push_cast <;> ring
  · rw [meant, ← modq_scale, ← modq_scale]
    simp only [Pi.add_apply, Pi.sub_apply, e, e₀, modq]; push_cast; ring
theorem Shaped.gap_at (i) (s : ℤ) (hs : |s| ≤ 3) : ∃ e : ℤ, |e| ≤ 1471 ∧
    gap (p.w1 i) (meant x r k p i + 523776 * s) = 523776 * s + e - if Hit x i then 264888 else 0 := by
  obtain ⟨-, m, e, -, hm, -, he, -, w, v⟩ := h.place i
  rw [abs_le] at he hm
  have := gap_step (m := m + if Hit x i then 1 else 0) (e := e - if Hit x i then 264888 else 0) (by rw [abs_le]; split <;> omega) hs
    (by rw [abs_le]; split <;> omega)
  refine ⟨e + if (m + if Hit x i then 1 else 0) < 0 then 1 else 0, by rw [abs_le]; split_ifs <;> omega, ?_⟩
  rw [w, v, show ∀ a b c d : ℤ, a + (b + c) - d = a + (b - d) + c from fun _ _ _ _ => by ring, ← this]
  refine congrArg (gap _) ?_
  split <;> push_cast <;> ring
theorem Shaped.fits : Fits (total x r k p) p.w1 (meant x r k p) ∧ #{i | ¬ Near (p.w1 i) (meant x r k p i)} = ρ.t := by
  obtain ⟨-, ⟨-, y⟩, -, -, -, n⟩ := row_facts ρ h.row
  have sz := allowed_sizes ρ h.row
  have g (i) := h.gap_at i 0 (by norm_num)
  simp only [Int.cast_zero, mul_zero, add_zero, zero_add, abs_le] at g
  have one : #{i | ¬ Near (p.w1 i) (meant x r k p i)} = ρ.t := (congrArg card (filter_congr fun i _ => by
    obtain ⟨e, l, u⟩ := g i
    rw [Near, u]
    by_cases q : Hit x i <;> simp only [q, if_true, if_false, iff_true, iff_false, not_not] <;> split <;> omega)).trans h.hits
  refine ⟨⟨?_, fun i => ?_, by omega⟩, one⟩
  · obtain ⟨j, u, -⟩ := h.placed
    have a : size (centred p.u) ≤ 1 := size_le_iff.2 fun i => by
      have : p.u i = 0 ∨ p.u i = 1 ∨ p.u i = -1 := by rw [u]; unfold shiftOf; dsimp only; split_ifs <;> simp
      rcases this with e | e | e <;> simp only [centred, e] <;> decide +kernel
    have b : size (centred (modq (∑ i ∈ x.S.1, (r.nonce i k).1))) ≤ 5 * 4096 := (size_centred_modq _).trans ((size_sum_le _ _).trans
      ((sum_le_card_nsmul _ _ 4096 fun i a => h.nonce_eq i a ▸ (size_spikes _ _ _ _).1.trans y).trans (by
        rw [show #x.S.1 = ρ.t from x.S.2, smul_eq_mul]; omega)))
    have c : size (centred (scale p.c (modq x.s.1))) ≤ 49 * 10 := (size_centred_scale (sum_abs h.passes) _).trans
      (Nat.mul_le_mul_left _ ((size_centred_modq _).trans (h.secret ▸ (size_spikes _ _ _ _).1.trans n)))
    have := size_add (p.u + modq (∑ i ∈ x.S.1, (r.nonce i k).1)) (scale p.c (modq x.s.1))
    have := size_add p.u (modq (∑ i ∈ x.S.1, (r.nonce i k).1))
    rw [h.sum]; omega
  · obtain ⟨e, l, u⟩ := g i
    rw [Reach, u]; split_ifs <;> omega
/-- A move by whole steps at each place needs too many hints. -/
theorem Shaped.moved {z} {v : Vec 6 Fq} (s : ∀ i, ∃ s : ℤ, s ≠ 0 ∧ |s| ≤ 3 ∧ v i = meant x r k p i + 523776 * s) : ¬ Fits z p.w1 v := fun f => by
  have sz := allowed_sizes ρ h.row
  have := (card_le_card (s := {i | ¬ Hit x i}) fun i m => mem_filter.2 ⟨mem_univ _, ?_⟩).trans f.2.2
  · have all := card_filter_add_card_filter_not (s := univ) (Hit x)
    rw [h.hits, card_univ, Fintype.card_fin] at all
    omega
  obtain ⟨s, z, l, e⟩ := s i
  obtain ⟨d, ld, u⟩ := h.gap_at i s l
  rw [abs_le] at l ld
  rw [Near, e, u, if_neg (mem_filter.1 m).2]; split <;> omega
/-- The signature is rejected under another key or on another message. -/
theorem Shaped.binds {σ} (c : combined x r k p = some σ) (pk m) (ne : (PK.encode pk, m) ≠ (x.g.pk.encode, format x.ctx x.msg)) :
    Reads x pk m (bytes σ) none := by
  have φ : x.φ = choosy (rest ρ) (high₀ x.S) := funext fun y => by rw [Input.φ, h.table_eq]; rfl
  have f (y) : Hop.eval x.τ (hash y) = choosy (rest ρ) (high₀ x.S) y := congrFun φ y
  have ct : σ.ct = take 48 (x.φ (muAt x.φ x.g.pk (format x.ctx x.msg) ++ w1Encode p.w1)) :=
    (combine_some c).1.trans (congrArg Pick.ctilde h.pick)
  have t : x.g.pk.encode.drop 32 = rest ρ := by
    rw [PK.encode_form]; exact (List.drop_left' (by simp)).trans (congrArg _ (funext fun i => (h.key i).2))
  rw [φ, h.empty, h.w1_eq] at ct
  have nr : NoDraw (recompute (hash (ρ := ρ) (W := W)) pk m σ) :=
    Hop.noDraw_bind (nd_digest (fun _ => Hop.noDraw_call _) _ _) fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ => trivial
  rw [Reads, pointOf, (h.valid c).1, Option.elim_some, Hop.fixed_eval _ (by
    exact Hop.noDraw_bind (Hop.noDraw_bind nr fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ => trivial) fun _ =>
      Hop.noDraw_bind nr fun _ => trivial)]
  simp only [verify, recompute, Hop.eval_bind, Hop.eval_pure, eval_digest f, f]
  rw [if_neg fun u => ne ((choosy_binds t (ct.symm.trans u.2)).trans (by rw [h.empty]))]
end
theorem Some.of {P : ∀ {ρ : Row} {W : World ρ.n}, Input ρ W → Result ρ W → Fin ρ.K → Steered → Prop}
    (h : ∀ {ρ : Row} {W : World ρ.n} {x : Input ρ W} {r k p}, Shaped x r k p → P x r k p) : Some P := fun ρ hρ =>
  let ⟨W, a, b, c⟩ := shaped ρ hρ
  ⟨W, a, b, fun S first => let ⟨x, d, e, r, f, k, g, p, m, s⟩ := c S first; ⟨x, d, e, r, f, k, g, p, m, h s⟩⟩
theorem met : Met := Some.of fun {ρ W x r k p} h => by
  obtain ⟨-, ⟨y₁, -⟩, ⟨y₂, -⟩, co, n, -⟩ := row_facts ρ h.row
  have sz := allowed_sizes ρ h.row
  have ne {j j' a b : ℕ} (l : j < 1280) (l' : j' < 1280) (ha : 1 ≤ a) (hb : 1 ≤ b) : (spikes j j' a b).1 ≠ 0 ∧ (spikes j j' a b).2 ≠ 0 :=
    ⟨fun e => by have := congrFun e ⟨j, l⟩; simp [spikes] at this; omega,
      fun e => by have := congrFun e ⟨j', by omega⟩; simp [spikes] at this; omega⟩
  refine ⟨?_, fun a b c => ?_, fun i => ?_, fun e => ?_, h.secret ▸ (ne (by omega) (by omega) n n).1, h.secret ▸ (ne (by omega) (by omega) n n).2,
    fun i a j b e => ?_, fun i a => ?_⟩
  · have f := h.fits
    rw [← h.seen_eq] at f
    refine ⟨_, (combine_eq ..).trans (if_pos f.1), Eq.trans ?_ f.2⟩
    exact congrArg card (filter_congr fun i _ => by rw [decide_eq_true_eq, ne_eq, near_iff]; rfl)
  · rw [h.mat_eq]
    simp only [matrix]
    have := ZMod.coe_mul_inv_eq_one _ co
    generalize ((first ρ.V : ℕ) : Fq) = y at this
    have inv (a : Fq) (e : a * y⁻¹ = 0) : a = 0 := by rw [← mul_one a, ← this, mul_left_comm, e, mul_zero]
    split_ifs <;> first
      | decide +kernel
      | exact fun e => absurd (inv _ e) (by decide +kernel)
  · obtain ⟨u, -, -, hu, -, -, -, e, -⟩ := h.place i
    refine ⟨fun e => by have := (h.key i).2; rw [e] at this; simp at this; omega, by rw [(h.key i).1]; split <;> omega, ?_⟩
    rw [e]; rcases hu with rfl | rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨-, m, -, -, -, odd, -, -, w, -⟩ := h.place ⟨256, by omega⟩
    rw [e, if_neg fun ⟨j, _, q⟩ => by have := j.2; simp only at q this; omega, add_zero, eq_comm, cast_eq] at w
    simp at w; omega
  · have := congrFun (congrArg Prod.snd ((h.nonce_eq i a).symm.trans (e.trans (h.nonce_eq j b)))) ⟨i, by have : i.val < ρ.n := i.2; omega⟩
    simp only [spikes, if_true] at this
    by_contra q
    rw [if_neg fun u => q (Fin.ext u)] at this
    omega
  · have := ne (j := 1024 + i) (j' := i) (by have : i.val < ρ.n := i.2; omega) (by have : i.val < ρ.n := i.2; omega) y₁ (show 1 ≤ second ρ.V by omega)
    refine ⟨h.nonce_eq i a ▸ this.1, h.nonce_eq i a ▸ this.2, fun e => ?_, fun _ => h.masks _⟩
    rw [h.table_eq] at e
    exact absurd (congrFun e 0) (show ¬ (1 : ZMod (2 ^ bits 1)) = 0 by decide +kernel)
theorem changed : Changed := ⟨changes, Some.of fun {ρ W x r k p} h => by
  refine ⟨(Option.isSome_iff_exists.1 (h.combined_eq.2 h.fits.1)).imp fun _ c => ⟨c, h.binds c⟩, (combine_eq ..).trans (if_neg (h.moved fun i => ?_)), fun i a => ?_⟩
  · obtain ⟨m, -, -, hm, -, -, -, u, -⟩ := h.place i
    refine ⟨-m, by omega, by rw [abs_le]; omega, ?_⟩
    rw [← h.seen_eq, seen, total, total, app_add, app_add, app_zero]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, u]; push_cast; ring_nf; rfl
  · have e (j) : seen x (change r i k (Pi.single 512 1)) k p j = meant x r k p j + 523776 * (1 : ℤ) := by
      rw [change_seen h.answered a, h.seen_eq, Pi.add_apply, h.mat_eq, app_spike _ 2 0 1 fun j => by simp [Pi.single_apply, Fin.ext_iff]]
      simp [matrix]
    refine ⟨512, fun q => ?_, (combine_eq ..).trans (if_neg (h.moved fun j => ⟨1, one_ne_zero, by norm_num, e j⟩))⟩
    have := e 0
    rw [q, left_eq_add] at this
    exact absurd this (by decide +kernel)⟩
end Rime.Correctness
