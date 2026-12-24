import HidingJoin.ZeroKnowledgeAllFormats
import FormatInstances
import ReleasedRun
/-! hideZ and hideK at the seal's parameters. -/
open Finset Classical TowerProofs ReferenceVerifier ByteImages.FTwoLanes SliceQuantum
set_option maxRecDepth 100000
namespace MaskedSeal
attribute [local irreducible] instFintypeQ

instance (s : Vs) : Decidable (Layout s) := by unfold Layout; infer_instance

/-- In each format the small program has a witness W. Against every strategy the prover's view on W has the law of the simulator's
on the table 0, and against some strategy a view is released with positive probability. -/
theorem hides (F) (m : F ∈ formats) : let s := F.vs; let L := F.top.lu.1
    let view := fun x t W S (ω : s.Om L) => AP.play S (s.prv L x t L.t (AP.TsZero L) (s.tO L W ω) (AP.ex0 ω.2)) []
    (∀ x W, s.Tb L W → s.Hon (fun i => W (s.ix i)) x → ∀ S v, pr (view x 0 W S · = some v) = pr (view x 1 0 S · = some v)) ∧
    ∃ x W, s.Tb L W ∧ s.Hon (fun i => W (s.ix i)) x ∧ ∃ S v, 0 < pr (view x 0 W S · = some v) := by
  intro s L view
  have G := (levels_pass.2 F m).2.2.1; have z : s.Tb L 0 := fun _ _ => ⟨.inl rfl, fun _ => rfl⟩
  refine ⟨fun x W b h S v => Vs.zk0 G (core F m) b h z (fun _ _ => id) S v, ?_⟩
  obtain ⟨x, h⟩ := witness F m
  have : ∀ F ∈ formats, Layout F.vs ∧ pads F.vs ≤ 2048 ∧ F.top.lu.1.R = 8 ∧ F.top.lu.1.np = 14 ∧ 10 ≤ F.top.lu.1.nv ∧ F.top.lu.1.N < 2 ^ 32 := by decide +kernel
  obtain ⟨a, b, c⟩ := this F m
  obtain ⟨S, v, e⟩ := released (core F m).num G a b c (g := AP.TsZero L) (fun _ _ u a b v => (u 0 (Nat.zero_le _) a b v).imp fun _ w => ⟨w.1, fun y m => w.2.1 y (.tail _ m), w.2.2⟩) x 0 (s.tO L 0 0) (AP.ex0 (0 : s.Om L).2)
  have : ∀ {X : Type} [Fintype X] (p : X → Prop) a, p a → 0 < pr p := fun p a u =>
    have : Nonempty _ := ⟨a⟩; div_pos (Nat.cast_pos.2 (card_pos.2 ⟨a, by simpa using u⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  exact ⟨x, 0, z, h, S, v, this _ 0 e⟩

attribute [local irreducible] Im.okX Im.lX Vs.prv in
/-- The same release for circuit files that pass okX and form, in a format with one of the layouts, under the test of hideK. -/
theorem released_files {τ ρ : Type} {I : Im} {f c pin} {aL : ℕ → AdL τ ρ} (o : I.okX f c aL pin = true) (p : I.form = true) {i} (l : i < I.nf) (y : Layout (I.vX i)) (x t C q) :
    let L := (I.lX i (I.vX i)).1; ∃ S v, AP.play S (((I.vX i).sx I.la x).prv L x t L.t (Vs.TsPoints L) C q) [] = some v :=
  have ⟨⟨a, b, n⟩, _⟩ := Im.geoX o i l; have ⟨_, d, _⟩ := (Im.okX_fm o).2.2 i l
  released (s := (I.vX i).sx I.la x) (a.sx _ x).num b y
    (of_decide_eq_true (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 p).2 i (List.mem_range.2 l))).1).2.2.2.2
    ⟨d.2.1, d.2.2.1, le_trans (by norm_num) d.2.2.2.1, n⟩ (fun _ _ => id) x t C q

theorem pr_le {X : Type} [Fintype X] (y : X) {n : ℕ} (h : 2 ^ n ≤ Fintype.card X) : pr (· = y) ≤ 1 / 2 ^ n :=
  (pr_card (a := 1) (Nat.cast_le_one.2 (card_le_one.2 fun _ u _ v => (mem_filter.1 u).2.trans (mem_filter.1 v).2.symm))).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h))

theorem card_sub : ∀ n ≤ 32, 2 ^ n ≤ Fintype.card (fix Q 32) := fun n l => (Fintype.card_fin _).symm.trans_le (Fintype.card_le_of_injective
  (fun x : Fin (2 ^ n) => (⟨om cbQ x, om_fix cantorQ (x.2.trans_le (Nat.pow_le_pow_right two_pos l))⟩ : fix Q 32)) fun a b e => Fin.ext (om_inj cantorQ n l _ a.2 _ b.2 (congrArg Subtype.val e)))
theorem pr_coords {B : Type} [Fintype B] [AddGroup B] {n k w : ℕ} (h : 2 ^ n ≤ Fintype.card B) (e : Fin k ↪ Fin w) (b : Fin w → B) :
    (pr fun a : Fin w → B => a ∘ e = b ∘ e) ≤ 1 / 2 ^ (n * k) :=
  (unif_add (fun a : Fin w → B => a ∘ e) (fun _ _ => rfl) e.injective.surjective_comp_right (· = b ∘ e)).trans_le
    (pr_le _ (by rw [Fintype.card_fun, Fintype.card_fin, pow_mul]; exact Nat.pow_le_pow_left h k))

attribute [local irreducible] Im.okX Im.lX Im.vX in
/-- With chaining values of 256 bits, and pieces that each determine eight symbols of the column, the masses of hideK are 2^-256. -/
theorem hideK_256 {τ ρ E X D R IM Dat : Type} [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype IM] [Fintype Dat] {I : Im} {f c pin} {aL : ℕ → AdL τ ρ}
    (o : I.okX f c aL pin = true) {i} (l : i < I.nf) (sp mp h0) {dat : Fin (5 + 1) → (Fin 128 → Q) × Q → Dat} {dec : (IM → D × R) → _} (S) (ud : Unif dec)
    (hD : 2 ^ 256 ≤ Fintype.card D) (hd : ∀ j, ∃ e : Fin 8 ↪ Fin 128, ∀ a b, dat j a = dat j b → ∀ t, a.1 (e t) = b.1 (e t)) {A q n} (bd : CosetLeafHiding.Bd A q n) :
    ((I.vX i).sl (E := E) (X := X) (c := 1) I.la (I.lX i (I.vX i)).1 sp mp h0 dat dec S).adv A ≤
      n * (2 * q + n * (2 + (Fintype.card IM + ((I.lX i (I.vX i)).1.N + 1) * 6))) * (1 / 2 ^ 256) := by
  have s : ∀ (g : D × R → Dat) y, (pr fun a : D × R => (a.1, g a) = y) ≤ 1 / 2 ^ 256 := fun g y =>
    (pr_mono (q := fun a : D × R => a.1 = y.1 ∧ True) fun _ e => ⟨congrArg Prod.fst e, trivial⟩).trans ((pr_and (· = y.1) fun _ : R => True).trans_le
      ((mul_le_of_le_one_right (pr_nonneg _) (pr_le_one _)).trans (pr_le _ hD)))
  refine Im.hideK o l h0 S ud (by positivity) (fun r y => ⟨fun j => s _ y, s _ y⟩) (fun j y => ?_) bd
  obtain ⟨e, u⟩ := hd j
  by_cases w : ∃ b : Fin 128 → fix Q 32, ∃ z, dat j ((b ·), z) = y; swap
  · exact (pr_false fun a v => w ⟨a, v⟩).trans_le (by positivity)
  obtain ⟨b, z, rfl⟩ := w
  exact (pr_mono fun a ⟨_, v⟩ => funext fun t => Subtype.ext (u _ _ v t)).trans (pr_coords (card_sub 32 le_rfl) e b)

/-- At 2^31 attempts of fewer than 2^31 calls, beside 2^128 calls of the adversary, that bound is below 2^-95. -/
theorem hideK_number {c : ℝ} (h : c ≤ 2 ^ 31) : 2 ^ 31 * (2 * 2 ^ 128 + 2 ^ 31 * c) * (1 / 2 ^ 256) < 1 / 2 ^ 95 := by
  norm_num at h ⊢; linarith

/-- In each format, calls with answers of 512 bits give exactly the masks: a balanced decoder exists, and an attempt has fewer than 2^31 private calls. -/
theorem masks (F) (m : F ∈ formats) {D : Type} [Fintype D] (hD : Fintype.card D = 2 ^ 256) : ∃ n, (∃ dec : (Fin n → D × D) → F.vs.Om F.top.lu.1, Unif dec) ∧ 2 + (n + (F.top.lu.1.N + 1) * 6) ≤ 2 ^ 31 := by
  have : ∀ F ∈ formats, let b := 32 * F.vs.N0 + 128 * F.top.lu.1.k; b = 512 * (b / 512) ∧ 2 + (b / 512 + (F.top.lu.1.N + 1) * 6) ≤ 2 ^ 31 := by decide +kernel
  obtain ⟨a, b⟩ := this F m
  refine ⟨_, ?_, b⟩
  have c : Fintype.card Vs.B2 = 2 := by
    rw [← Fintype.card_bool]; refine (Fintype.card_of_bijective (f := fun b : Bool => (⟨if b then 1 else 0, by cases b; exacts [.inl rfl, .inr rfl]⟩ : Vs.B2)) ⟨fun a b e => ?_, ?_⟩).symm
    · have := congrArg Subtype.val e; revert this; cases a <;> cases b <;> decide
    · rintro ⟨_, rfl | rfl⟩; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  generalize (32 * F.vs.N0 + 128 * F.top.lu.1.k) / 512 = n at a
  have e : Fintype.card (Fin n → D × D) = Fintype.card (F.vs.Om F.top.lu.1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, c, hD, card_Q, ← pow_add, ← pow_mul]; rw [a]
  refine ⟨Fintype.equivOfCardEq e, fun u => ?_⟩
  simp only [← Equiv.eq_symm_apply, filter_eq', mem_univ, if_true, card_singleton, one_mul, e]
end MaskedSeal
