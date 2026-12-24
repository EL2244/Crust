import Refine.RimeSeeded.Proof.ShareKeys
import Refine.RimeSeeded.Proof.Lessen
/-! # share.rs and estimate.rs: the share, its estimates and its rest -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Sess
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {row : params.Row}

/-! ## The share of a signer set -/
theorem add_pieces_spec (hr : IsRow row ρ) {a s : U16} {i : Party (G φ κ)} {S : SignerSet (G φ κ)} (ha : IsParty a i) (hs : IsSet s S.1)
    (hi : i ∈ S.1) (sets : Slice U16) (pieces : Slice arith.Pair) {E : PieceSet (G φ κ) → Pair} (h1 : ArePieces sets.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPiece e (E C)) pieces.val (held i)) (z : arith.Pair) (hz : IsPair 0 z 0) :
    share.add_pieces row a s sets pieces z ⦃ r => IsPair (2 ^ 29) r (shareOf E i S) ⦄ := by
  have l1 := h1.length; have l2 := h2.length_eq
  have l6 := held_le hr.mem i
  have hL := (sizes ρ hr.mem).2.2.2.2.2.2.2
  unfold share.add_pieces share.add_pieces_loop
  refine index_loop _ (fun m (n : arith.Pair) => IsPair (m * (240 * 256)) n
    (((held i).take m).map fun C => (G φ κ).weight i S.1 C.1 • scaled (E C)).sum) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro m it it' n hm e hn
    have hm : m.val < (held i).length := by simpa [l1] using hm
    unfold share.add_pieces_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index sets m (by omega)) fun c hc => spec_bind (weight_row hr ha hs (hc ▸ h1.get hm) hi) fun w hw =>
      spec_bind (slice_index pieces m (by omega)) fun y hy => ?_
    have w6 : (G φ κ).weight i S.1 (held i)[m.val].1 ≤ 60 := by
      show (if _ then _ else _) ≤ 60
      split
      exacts [(Nat.div_le_self ..).trans hL, by omega]
    have ew : |w.val|.toNat = (G φ κ).weight i S.1 (held i)[m.val].1 := by rw [hw, Nat.abs_cast, Int.toNat_natCast]
    refine spec_bind (add_scaled_spec w y n (hy ▸ (forall₂_get h2 hm).1) hn (by rw [ew]; nlinarith) (by rw [hw, Nat.abs_cast]; omega)) fun r h => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← natCast_zsmul, ← hw]
    exact h.mono (by rw [ew]; nlinarith)
  · intro it it' n e hn
    unfold share.add_pieces_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨n, rfl, ?_⟩
    rw [shareOf, sum_held i _ fun C hC => by simp [hC], ← List.take_length (l := held i), ← l1]
    exact IsPair.mono (by simpa using hn) (by omega)
theorem IsPiece.small {x : arith.Pair} {y : Pair} (h : IsPiece x y) : Both 256 (scaled y) := by
  obtain ⟨⟨⟨l1, l2⟩, rfl, b1, -⟩, b2⟩ := h
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := in_iff.1 b1 k (by have := k.isLt; omega); show (coef x.one.val k).natAbs ≤ _; omega
  · have := in_iff.1 b2 k (by have := k.isLt; omega); show (4 * coef x.two.val k).natAbs ≤ _; omega
theorem both_sum {ι : Type} (w : ι → ℕ) (f : ι → Pair) (L : ℕ) : ∀ l : List ι, (∀ c ∈ l, w c ≤ L ∧ Both 256 (f c)) →
    Both (l.length * (L * 256)) (l.map fun c => w c • f c).sum
  | [], _ => ⟨fun _ => by simp, fun _ => by simp⟩
  | c :: l, h => by
    have ih := both_sum w f L l fun d hd => h d (.tail _ hd)
    obtain ⟨h1, h2⟩ := h c (.head _)
    have one (a b : ℤ) (ha : a.natAbs ≤ 256) (hb : b.natAbs ≤ l.length * (L * 256)) : (w c • a + b).natAbs ≤ (l.length + 1) * (L * 256) := by
      refine (Int.natAbs_add_le ..).trans ?_
      rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith [Nat.mul_le_mul h1 ha]
    exact ⟨fun k => one _ _ (h2.1 k) (ih.1 k), fun k => one _ _ (h2.2 k) (ih.2 k)⟩
theorem row_weights : ∀ ρ ∈ Estimates.rows, (ρ.n - 1).choose (ρ.t - 1) * (ρ.L * 256) ≤ 2 ^ 21 ∧ ρ.outside ≤ 2 ^ 20 ∧ ρ.inside ≤ 2 ^ 20 ∧
    (ρ.u1 = 0 ↔ ρ.outside = 0) ∧ (ρ.u1 = 0 → ρ.u2 = 0) ∧ (∀ o ∈ ρ.own, o.1 ≠ 0 ∧ o.2.2 ≠ 0 ∧ o.2.2 ≤ 2 ^ 20) ∧
    ∀ v ∈ (if ρ.u1 = 0 then [] else [(ρ.u1, ρ.u2)]) ++ ρ.own.toList.map fun o => (o.1, o.2.1), v.1 < 2 ^ 16 ∧ v.2 < 2 ^ 16 ∧
      Refine.Gauss.Fits (v.1, 1) (v.2, 1) 5 6 ∧ Lemmas.Sampler.bound v.1 1 ≤ (1024 : ℕ) ∧ Lemmas.Sampler.bound v.2 1 ≤ (1024 : ℕ) := by
  decide +kernel
variable {x : share.Share} {i : Party (G φ κ)} {E : PieceSet (G φ κ) → Pair}
theorem scaled_spec (hr : IsRow row ρ) (hi : IsParty x.i i) (h1 : ArePieces x.held.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPiece e (E C)) x.pieces.val (held i)) {S : SignerSet (G φ κ)} {s : U16} (hs : IsSet s S.1)
    (hS : i ∈ S.1) : share.Share.scaled x row s ⦃ y => IsPair (2 ^ 21) y (shareOf E i S) ⦄ := by
  unfold share.Share.scaled
  refine spec_bind (zero_pair hr.level) fun z hz => spec_bind (add_pieces_spec hr hi hs hS _ _ (by simpa using h1) (by simpa using h2) z hz)
    fun r h => (spec_ok _).2 ((isPair_of_both h ?_).mono (held_length i ▸ (row_weights ρ hr.mem).1))
  rw [shareOf, sum_held i _ fun C hC => by simp [hC]]
  refine both_sum _ _ _ _ fun C hC => ⟨?_, ?_⟩
  · show (if _ then _ else _) ≤ _
    split
    exacts [Nat.div_le_self .., Nat.zero_le _]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
    exact (forall₂_get h2 hk).small

/-! ## Estimates -/
theorem scaled_sum (j : Party (G φ κ)) : scaled (∑ C ∈ Finset.univ.filter fun C : PieceSet (G φ κ) => i ∉ C.1 ∧ j ∉ C.1, E C) =
    ((held i).map fun C => if j ∉ C.1 then scaled (E C) else 0).sum := by
  have e : ((held i).map fun C => if j ∉ C.1 then scaled (E C) else 0) = (held i).map fun C => if i ∉ C.1 ∧ j ∉ C.1 then scaled (E C) else 0 :=
    List.map_congr_left fun C hC => by simp [(mem_held i C).1 hC]
  rw [e, ← sum_held i _ fun C hC => by simp [hC], ← Finset.sum_filter]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [scaled, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum]
/-- The parties with which party i has an estimate, in the order of the code. -/
def guessed (i : Party (G φ κ)) : List (Party (G φ κ)) := (if ρ.u1 = 0 then [] else others i) ++ if ρ.own.isSome then [i] else []
/-- The code's estimates are the model's, on the strings Y. -/
def AreEstimates (l : List (U16 × arith.Pair)) (i : Party (G φ κ)) (E : PieceSet (G φ κ) → Pair) (Y : Fin ρ.n → Strings)
    (js : List (Party (G φ κ))) : Prop :=
  List.Forall₂ (fun e j => IsParty e.1 j ∧ ∃ z ∈ Estimates.Masked.estimate i E Y j, IsPair (2 ^ 17) e.2 z) l js
theorem noise_off (hρ : ρ ∈ Estimates.rows) {j : Party (G φ κ)} (h : j ∉ guessed i) : ρ.noise i j = none := by
  unfold guessed at h
  unfold Estimates.Row.noise
  rw [List.mem_append, not_or] at h
  split
  · rename_i e
    cases c : ρ.own with
    | none => rfl
    | some o => simp [c, e] at h
  · rename_i e
    have : ρ.u1 = 0 := by by_contra c; exact h.1 (by rw [if_neg c]; exact (mem_others i j).2 e)
    rw [if_pos ⟨this, (row_weights ρ hρ).2.2.2.2.1 this⟩]
theorem guessed_nodup : (guessed i).Nodup := by
  unfold guessed
  split <;> split <;> simp [List.nodup_append, others_nodup]
theorem guessed_le (hρ : ρ ∈ Estimates.rows) : (guessed i).length ≤ 16 := by
  have := sizes ρ hρ
  refine (List.Nodup.length_le_card guessed_nodup).trans ?_
  rw [Fintype.card_fin]; show ρ.n ≤ 16; omega
theorem rest_spec (hr : IsRow row ρ) (hi : IsParty x.i i) (h1 : ArePieces x.held.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPiece e (E C)) x.pieces.val (held i)) {Y} (h3 : AreEstimates x.estimates.val i E Y (guessed i))
    {S : SignerSet (G φ κ)} {s : U16} (hs : IsSet s S.1) (hS : i ∈ S.1) :
    share.Share.rest x row s ⦃ z => Sized z ∧ pair z = Estimates.Masked.rest i E Y S ⦄ := by
  obtain ⟨-, w1, w2, -, -, w3, -⟩ := row_weights ρ hr.mem
  have sum : (∑ j, ρ.weight i j S.1 • (Estimates.Masked.estimate i E Y j).getD 0 : Pair) =
      ((guessed i).map fun j => ρ.weight i j S.1 • (Estimates.Masked.estimate i E Y j).getD 0).sum := by
    rw [← List.sum_toFinset _ guessed_nodup]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    rw [Estimates.Masked.estimate, noise_off hr.mem (by simpa using hj)]; simp
  unfold share.Share.rest Estimates.Masked.rest Estimates.Row.guess
  refine spec_bind (scaled_spec hr hi h1 h2 hs hS) fun y hy => ?_
  step as ⟨b, hb⟩
  rw [sum]
  split
  · have e : x.estimates.val = [] := by simpa [hb] using ‹b = true›
    have e' : guessed i = [] := by have := h3.length_eq; rw [e] at this; exact List.length_eq_zero_iff.1 this.symm
    refine (spec_ok _).2 ⟨hy.1, ?_⟩
    rw [hy.2.1, e']; ext <;> simp
  let wt (u : U16) : ℤ := if c : u.val - 1 < ρ.n then ρ.weight i ⟨u.val - 1, c⟩ S.1 else 0
  have wt_at {u : U16} {j : Party (G φ κ)} (hu : IsParty u j) : wt u = ρ.weight i j S.1 := by
    have hu : u.val = j.val + 1 := hu
    simp only [wt, hu, Nat.add_sub_cancel]; exact dif_pos j.isLt
  refine spec_bind (lessen_spec hr.level x s wt (h3.length_eq ▸ guessed_le hr.mem) (fun e he => ?_) y hy) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨r1, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨pj, z, -, hz⟩ := (List.forall₂_iff_get.1 h3).2 k hk (h3.length_eq ▸ hk)
    simp only [List.get_eq_getElem] at pj hz
    generalize (guessed i)[k]'(h3.length_eq ▸ hk) = j at pj
    generalize x.estimates.val[k] = e at pj hz
    refine ⟨?_, z, hz⟩
    obtain ⟨b, eb, rfl⟩ := spec_imp_exists (has_model hs pj)
    have same : decide (e.1 = x.i) = decide (j = i) := decide_eq_decide.2 ⟨fun u => Fin.ext (by
      have a : e.1.val = j.val + 1 := pj; have b : x.i.val = i.val + 1 := hi; rw [u] at a; omega), fun u => UScalar.eq_of_val_eq (by
      have a : e.1.val = j.val + 1 := pj; have b : x.i.val = i.val + 1 := hi; rw [a, b, u])⟩
    refine ⟨_, eb, ?_⟩
    rw [same, wt_at pj, ← ints_get, hr.estimate, Estimates.Row.weight]
    by_cases c : j = i
    · subst c
      simp only [hS, decide_true, if_true]
      refine ⟨by decide, rfl, ?_⟩
      rw [Nat.abs_cast]
      cases o : ρ.own with
      | none => simp
      | some v => exact_mod_cast (w3 v o).2.2
    · by_cases c' : j ∈ S.1 <;> simp only [c, c', decide_true, decide_false, if_true, if_false] <;>
        refine ⟨by decide, rfl, ?_⟩ <;> rw [Nat.abs_cast] <;> exact_mod_cast ‹_›
  · have each (l k : ℕ) (f : Pair → ℤ) (hf : ∀ u : arith.Pair, whole u l k = f (pair u)) (h0 : f 0 = 0) (ha : ∀ a b, f (a + b) = f a + f b)
        (hm : ∀ (n : ℕ) a, f (n • a) = n * f a) : (x.estimates.val.map fun e => wt e.1 * whole e.2 l k).sum =
        f ((guessed i).map fun j => ρ.weight i j S.1 • (Estimates.Masked.estimate i E Y j).getD 0).sum := by
      unfold AreEstimates at h3
      generalize x.estimates.val = a, guessed i = c at h3
      induction h3 with
      | nil => exact h0.symm
      | cons h _ ih =>
        obtain ⟨pj, z, ez, hz⟩ := h
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ha, ih, hm, wt_at pj, hf, hz.2.1, Option.mem_def.1 ez]; rfl
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · have hk := k.isLt
      have f (u : arith.Pair) : whole u (k.val / 256) (k.val % 256) = (pair u).1 k := if_pos (by omega)
      have := r2 (k.val / 256) (by omega) (k.val % 256) (by omega)
      rw [each _ _ (·.1 k) f rfl (fun _ _ => rfl) fun _ _ => nsmul_eq_mul .., f, f, hy.2.1] at this
      exact this
    · have hk := k.isLt
      have f (u : arith.Pair) : whole u (5 + k.val / 256) (k.val % 256) = (pair u).2 k := by
        rw [whole, if_neg (by omega), Nat.add_sub_cancel_left]; rfl
      have := r2 (5 + k.val / 256) (by omega) (k.val % 256) (by omega)
      rw [each _ _ (·.2 k) f rfl (fun _ _ => rfl) fun _ _ => nsmul_eq_mul .., f, f, hy.2.1] at this
      exact this
variable [X : rime.Ext]
theorem short_in_all_spec (hr : IsRow row ρ) {x : share.Share} {y : Held (G φ κ)} (hi : IsParty x.i y.i) {R : SignerSet (G φ κ) → Pair}
    (rest : ∀ (S : SignerSet (G φ κ)) (s : U16), IsSet s S.1 → y.i ∈ S.1 → share.Share.rest x row s ⦃ z => Sized z ∧ pair z = R S ⦄) (all : Slice U16)
    (a1 : ∀ s ∈ all.val, ∃ S : Finset (Fin ρ.n), IsSet s S ∧ S.card = ρ.t) (a2 : ∀ S : Finset (Fin ρ.n), S.card = ρ.t → ∃ s ∈ all.val, IsSet s S) :
    share.short_in_all row x all ⦃ r => r = true ↔
      ∀ S : SignerSet (G φ κ), y.i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (R S) = true ⦄ := by
  unfold share.short_in_all share.short_in_all_loop
  refine spec_mono (all_loop _ (fun m => ∀ S : SignerSet (G φ κ), IsSet all.val[m]! S.1 → y.i ∈ S.1 →
    keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (R S) = true) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans ⟨fun k S hS => ?_, fun k => ?_⟩
  · intro m it it' f _ hm e
    have hm : m.val < all.val.length := by simpa using hm
    obtain ⟨S, hS, hc⟩ := a1 _ (get_mem hm)
    have one : share.short_in row x all.val[m.val]! ⦃ b => b = true ↔
        (y.i ∈ S → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (R ⟨S, hc⟩) = true) ⦄ := by
      unfold share.short_in
      refine spec_bind (has_model hS hi) fun b hb => ?_
      split
      · have hy : y.i ∈ S := by simpa [hb] using ‹b = true›
        refine spec_bind (at_row hr _ _) fun t ht => spec_bind (rest ⟨S, hc⟩ _ hS hy) fun z hz =>
          spec_mono (short_row hr t ht z hz.1) fun r hr => by rw [hr, hz.2]; simp [hy]
      · have hy : y.i ∉ S := by simpa [hb] using ‹¬ b = true›
        simp [hy]
    unfold share.short_in_all_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index all m hm) fun s hs => spec_bind (hs ▸ one) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb]
    refine and_congr_right fun _ => ⟨fun k S' hS' => ?_, fun k => k ⟨S, hc⟩ hS⟩
    obtain rfl : S' = ⟨S, hc⟩ := Subtype.ext (setNo_injective (hS'.symm.trans hS))
    exact k
  · intro it it' f e
    unfold share.short_in_all_loop.body
    simp [e]
  · obtain ⟨s, hs, hs'⟩ := a2 S.1 S.2
    obtain ⟨m, hm, rfl⟩ := mem_get hs
    exact k.2 m (by simp) (by simpa using hm) S hs' hS
  · exact ⟨rfl, fun m _ _ S _ hS => k S hS⟩
variable {p : Description (G φ κ)} {g : group.Group} {gid : Dig} {P : Public (G φ κ)} (h : HoldsKey O p g gid P) (hX : Computes φ O)
include h hX
theorem noisy_sum_spec (h1 : ArePieces x.held.val (held i)) (h2 : List.Forall₂ (fun e C => IsPiece e (E C)) x.pieces.val (held i))
    {b : U16} {j : Party (G φ κ)} (hb : IsParty b j) (k : Array U8 32#usize) (v : Slice I64) {w : ℕ × ℕ} (hv : ints v.val = [(w.1 : ℤ), w.2])
    (hw : w ∈ (if ρ.u1 = 0 then [] else [(ρ.u1, ρ.u2)]) ++ ρ.own.toList.map fun o => (o.1, o.2.1)) (hn : ρ.noise i j = some w) {Y : Fin ρ.n → Strings}
    (hY : Y j = φ.F.estimating.use (key k) (.dither (hs O (.estimate P.sid)))) : share.noisy_sum g x b k v ⦃ r =>
      (Estimates.Masked.estimate i E Y j).elim (r = .Err .Nobody) fun z => ∃ y, r = .Ok y ∧ IsPair (2 ^ 17) y z ⦄ := by
  have hr := h.group.row; have := big
  obtain ⟨w1, w2, fit, b1, b2⟩ := (row_weights ρ hr.mem).2.2.2.2.2.2 w hw
  have lv : v.val.length = 2 := by simpa [ints] using congrArg List.length hv
  have l1 := h1.length; have l2 := h2.length_eq; have l6 := held_le hr.mem i
  unfold share.noisy_sum
  refine spec_bind (slice_index v _ (by simp [lv])) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (slice_index v _ (by simp [lv])) fun a' ha' => ?_
  have e1 := ucast (ty := .U64) a (k := w.1) (by rw [ha, ← ints_get, hv]; rfl) (.inl w1) nofun
  have e2 := ucast (ty := .U64) a' (k := w.2) (by rw [ha', ← ints_get, hv]; rfl) (.inl w2) nofun
  have := Refine.Gauss.new_spec (IScalar.hcast .U64 a, 1#u64) (IScalar.hcast .U64 a', 1#u64) g.row.level.l g.row.level.k
  rw [hr.level.l', hr.level.k, e1, e2] at this
  refine spec_bind (this fit) fun sh hsh => ?_
  refine spec_bind (h_frame "estimate" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, _⟩ => spec_bind (public_frame hX a1 _) fun lab hl => ?_
  have el : dig lab = hs O (.estimate P.sid) := dig_of (by rw [hl, to_slice_val, ← dig_bytes, h.sid]; rfl)
  refine spec_bind (gaussian_within hX hr.level hsh k frame.ESTIMATE lab b1 b2 le_rfl) ?_
  rintro ⟨y, good⟩ ⟨g1, g2, -⟩
  rw [show frame.ESTIMATE.val = 10 by unfold frame.ESTIMATE; rfl, el] at g1 g2
  rw [Estimates.Masked.estimate, hn, Option.elim_some, hY, scaled_sum]
  change good = (Estimates.noiseOf w (φ.F.estimating.use (key k) (.dither (hs O (.estimate P.sid))))).isSome at g1
  change IsPair 1024 y ((Estimates.noiseOf w (φ.F.estimating.use (key k) (.dither (hs O (.estimate P.sid))))).getD 0) at g2
  generalize Estimates.noiseOf w _ = o at g1 g2
  subst g1
  cases o with
  | none => simp only [ct.open, bind_tc_ok]; exact (spec_ok _).2 rfl
  | some z =>
  simp only [ct.open, bind_tc_ok, Option.isSome_some, if_true, uncurry_apply_pair]
  unfold share.noisy_sum_loop
  refine spec_bind (index_loop _ (fun m (n : arith.Pair) => IsPair (1024 + m * 1024) n
    (z + (((held i).take m).map fun C => if j ∉ C.1 then scaled (E C) else 0).sum))
    (fun n => IsPair (2 ^ 17) n (z + ((held i).map fun C => if j ∉ C.1 then scaled (E C) else 0).sum)) _ _ _ (by simp) (by simpa using g2) ?_ ?_)
    fun r hr' => (spec_ok _).2 ⟨r, rfl, hr'⟩
  · intro m it it' n hm e hn
    have hm : m.val < (held i).length := by simpa [l1] using hm
    unfold share.noisy_sum_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine spec_bind (vec_index _ m (by omega)) fun c hc => spec_bind (has_model (hc ▸ h1.get hm) hb) fun t ht => ?_
    split
    · rw [if_neg (by simpa [ht] using ‹t = true›), add_zero]
      exact (spec_ok _).2 ⟨n, rfl, hn.mono (by omega)⟩
    · rw [if_pos (by simpa [ht] using ‹¬ t = true›)]
      refine spec_bind (vec_index _ m (by omega)) fun u hu => spec_bind (add_scaled_spec 1#i32 u n (hu ▸ (forall₂_get h2 hm).1) hn
        (by show _ + 4 * 1 * 256 < _; omega) (by decide)) fun r hr' => (spec_ok _).2 ⟨r, rfl, ?_⟩
      rw [← add_assoc]
      exact IsPair.mono (by simpa using hr') (by omega)
  · intro it it' n e hn
    unfold share.noisy_sum_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨n, rfl, IsPair.mono (by simpa [l1] using hn) (by omega)⟩
omit h hX X in
theorem estimate_part (hr : IsRow row ρ) (a b : Usize) (hab : b.val = a.val + 2) (hb : b.val ≤ 7) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice I64)) row.estimate ⟨a, b⟩
      ⦃ s => ints s.val = ((estimates ρ).drop a.val).take 2 ⦄ := by
  step as ⟨s, s1, s2⟩
  rw [s1, List.slice, hab, Nat.add_sub_cancel_left, estimates, ← hr.estimate]; simp [ints]
omit h hX X in
theorem estimate_at (hr : IsRow row ρ) (a : Usize) (ha : a.val < 7) :
    row.estimate.index_usize a ⦃ u => (u != 0#i64) = decide ((estimates ρ)[a.val]! ≠ 0) ⦄ :=
  spec_mono (array_index _ a ha) fun u hu => by
    rw [estimates, ← hr.estimate, ints_get, ← hu, Bool.eq_iff_iff]; simp [IScalar.eq_equiv]
/-- Load's estimates, or a failed draw. -/
def Estimated (r : Res Unit) (v : List (U16 × arith.Pair)) (i : Party (G φ κ)) (E : PieceSet (G φ κ) → Pair) (Y : Fin ρ.n → Strings) : Prop :=
  r = .Ok () ∧ AreEstimates v i E Y (guessed i) ∨ r = .Err .Nobody ∧ ∃ j, Estimates.Masked.estimate i E Y j = none
theorem derive_spec {l : List Key} (k : HasKeys O P i l x) (h2 : List.Forall₂ (fun e C => IsPiece e (E C)) x.pieces.val (held i)) :
    estimate.derive g x ⦃ r y => y = { x with estimates := y.estimates } ∧
      Estimated r y.estimates.val i E fun j => φ.F.estimating.use (keyAt O P i l j) (.dither (hs O (.estimate P.sid))) ⦄ := by
  have hr := h.group.row; have := big; have := hr.sizes
  obtain ⟨-, -, -, -, w2, w3, -⟩ := row_weights ρ hr.mem
  generalize hY : (fun j => φ.F.estimating.use (keyAt O P i l j) (.dither (hs O (.estimate P.sid)))) = Y
  have lo : (others i).length ≤ 10 := by rw [others_length]; show ρ.n - 1 ≤ 10; omega
  have own (v : alloc.vec.Vec (U16 × arith.Pair)) (hv : AreEstimates v.val i E Y (if ρ.u1 = 0 then [] else others i)) :
      v.val.length ≤ 10 ∧ if (estimates ρ)[4]! ≠ 0 then ∀ s : Slice I64, ints s.val = ((estimates ρ).drop 4).take 2 →
        share.noisy_sum g { x with estimates := v } x.i x.key s ⦃ r => r = .Err .Nobody ∧ Estimated (.Err .Nobody) v.val i E Y ∨
          ∃ y, r = .Ok y ∧ Estimated (.Ok ()) (v.val ++ [(x.i, y)]) i E Y ⦄ else Estimated (.Ok ()) v.val i E Y := by
    refine ⟨by rw [hv.length_eq]; split <;> simp [lo], ?_⟩
    cases o : ρ.own with
    | none =>
      rw [if_neg (by simp [estimates, o])]
      exact .inl ⟨rfl, by simpa [guessed, o] using hv⟩
    | some w =>
      rw [if_pos (by simpa [estimates, o] using (w3 w o).1)]
      refine fun s hs' => spec_mono (noisy_sum_spec h hX (x := { x with estimates := v }) k.held h2 k.i' x.key s
        (w := (w.1, w.2.1)) (by simpa [estimates, o] using hs') (by simp [o]) (by simp [Estimates.Row.noise, o]) (Y := Y) (by rw [← hY, k.root])) fun r hr' => ?_
      cases e : Estimates.Masked.estimate i E Y i with
      | none => rw [e] at hr'; exact .inl ⟨hr', .inr ⟨rfl, i, e⟩⟩
      | some z =>
        rw [e] at hr'; obtain ⟨y, rfl, hy⟩ := hr'
        refine .inr ⟨y, rfl, .inl ⟨rfl, ?_⟩⟩
        rw [guessed, o]
        exact List.rel_append hv (.cons ⟨k.i', z, e, hy⟩ .nil)
  unfold estimate.derive
  refine spec_bind (estimate_at hr _ (by decide)) fun a ha => ?_
  rw [ha]
  by_cases u : ρ.u1 = 0
  · rw [if_neg (by simp [estimates, u])]
    obtain ⟨lv, o⟩ := own x.estimates (by rw [k.estimates, if_pos u]; exact .nil)
    refine spec_bind (estimate_at hr 4#usize (by decide)) fun a ha => ?_
    rw [ha]
    split at o <;> rename_i c4
    · rw [if_pos (by exact decide_eq_true c4)]
      refine spec_bind (estimate_part hr _ _ rfl (by decide)) fun s hs' => spec_bind (o s hs') ?_
      rintro _ (⟨rfl, q⟩ | ⟨y, rfl, q⟩)
      · refine try_err _ _ ?_
        simp only [Sess.residual, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, q⟩
      · refine try_ok _ _ ?_
        step as ⟨v', hv'⟩
        exact hv' ▸ q
    · rw [if_neg (by rw [decide_eq_true_eq]; exact c4)]
      exact (spec_ok _).2 ⟨rfl, o⟩
  rw [if_pos (by simpa [estimates] using u)]
  have lp : x.pairs.val.length = (others i).length := by simpa using congrArg List.length k.pairs
  unfold estimate.derive_loop
  refine spec_bind (span_loop stepsSize _ (fun m (v : alloc.vec.Vec (U16 × arith.Pair)) => AreEstimates v.val i E Y ((others i).take m))
    (fun y => y.2.1 = x.key ∧ Estimated y.1 y.2.2.val i E Y) _ _ _ (by rw [k.estimates]; exact .nil) ?_ ?_) ?_
  · intro m it it' v _ hm e hv
    have hm : m.val < (others i).length := by simpa [lp] using hm
    obtain ⟨⟨j, w⟩, ex, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec x.pairs m (by simpa [lp] using hm))
    have := congrArg (·[m.val]?) k.pairs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (show m.val < x.pairs.val.length by omega), ← hx,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    have lv : v.val.length ≤ 10 := by rw [hv.length_eq, List.length_take]; omega
    have ne := (mem_others i _).1 (List.getElem_mem hm)
    unfold estimate.derive_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ex]
    refine spec_bind (estimate_part hr _ _ rfl (by decide)) fun s hs' => spec_bind (noisy_sum_spec h hX (x := { x with estimates := v }) k.held h2 this.1 w s
      (w := (ρ.u1, ρ.u2)) (by simpa [estimates] using hs') (by simp [u]) (by simp [Estimates.Row.noise, ne, u]) (Y := Y) (by rw [← hY, this.2])) fun r hr' => ?_
    cases e : Estimates.Masked.estimate i E Y (others i)[m.val] with
    | none =>
      rw [e] at hr'; obtain rfl : r = _ := hr'
      refine try_err _ _ ?_
      simp only [Sess.residual, bind_tc_ok]
      exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, .inr ⟨rfl, _, e⟩⟩)
    | some z =>
      rw [e] at hr'; obtain ⟨y, rfl, hy⟩ := hr'
      refine try_ok _ _ ?_
      step as ⟨v', hv'⟩
      refine .inl ⟨v', rfl, ?_⟩
      rw [hv', List.take_succ_eq_append_getElem hm]
      exact List.rel_append hv (.cons ⟨this.1, z, e, hy⟩ .nil)
  · intro it it' v e hv
    unfold estimate.derive_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨lv, o⟩ := own v (by rwa [if_neg u, ← List.take_of_length_le (l := others i) (i := max (0#usize).val (alloc.vec.Vec.len x.pairs).val) (by simp [lp])])
    refine spec_bind (estimate_at hr 4#usize (by decide)) fun a ha => ?_
    rw [ha]
    split at o <;> rename_i c4
    · rw [if_pos (by exact decide_eq_true c4)]
      refine spec_bind (estimate_part hr _ _ rfl (by decide)) fun s hs' => spec_bind (o s hs') ?_
      rintro _ (⟨rfl, q⟩ | ⟨y, rfl, q⟩)
      · refine try_err _ _ ?_
        simp only [Sess.residual, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, q⟩
      · refine try_ok _ _ ?_
        step as ⟨v', hv'⟩
        exact ⟨_, rfl, rfl, hv' ▸ q⟩
    · rw [if_neg (by rw [decide_eq_true_eq]; exact c4)]
      exact (spec_ok _).2 ⟨_, rfl, rfl, o⟩
  rintro ⟨r, w, v⟩ ⟨hw, hv⟩
  obtain rfl : x.key = w := hw.symm
  exact (spec_ok _).2 (And.intro rfl hv)
theorem estimated_spec {l : List Key} (k : HasKeys O P i l x) (h2 : List.Forall₂ (fun e C => IsPiece e (E C)) x.pieces.val (held i)) :
    share.estimated g x ⦃ r => let Y := fun j => φ.F.estimating.use (keyAt O P i l j) (.dither (hs O (.estimate P.sid)))
      (∃ v, r = .Ok { x with estimates := v } ∧ AreEstimates v.val i E Y (guessed i)) ∨
        r = .Err .Nobody ∧ ∃ j, Estimates.Masked.estimate i E Y j = none ⦄ := by
  have hr := h.group.row
  obtain ⟨-, -, -, w1, -, w3, -⟩ := row_weights ρ hr.mem
  obtain ⟨⟨r, y⟩, e, hy, hr'⟩ := spec_imp_exists (derive_spec h hX k h2)
  unfold share.estimated
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (estimate_at hr _ (by decide)) fun a ha => ?_
  refine spec_ite (fun _ => ?_) fun c => spec_bind (estimate_at hr _ (by decide)) fun b hb => spec_ite (fun _ => ?_) fun c' => ?_
  iterate 2
    obtain ⟨rfl, v⟩ | ⟨rfl, v⟩ := hr'
    · exact try_ok _ _ ((spec_ok _).2 (.inl ⟨_, congrArg _ hy, v⟩))
    · refine try_err _ _ ?_
      simp only [Sess.residual]
      exact (spec_ok _).2 (.inr ⟨rfl, v⟩)
  refine (spec_ok _).2 (.inl ⟨x.estimates, rfl, ?_⟩)
  rw [ha] at c; rw [hb] at c'
  have u : ρ.u1 = 0 := w1.2 (by simpa [estimates] using c)
  have o : ρ.own = none := by
    cases o : ρ.own with
    | none => rfl
    | some w => exact absurd (by simpa [estimates, o] using c') (w3 w o).2.1
  rw [k.estimates, guessed, if_pos u, o]; exact .nil
end Rime.Tie.Seeded
