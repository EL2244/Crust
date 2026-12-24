import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Box.BatchLaw
import MoulinUnaided.Proof.Box.KeyingMake
import MoulinUnaided.Proof.Names.Law
open MoulinUnaided.Box MoulinUnaided.Proof
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Proof.Names Shared.Games
open scoped ENNReal
variable {Ω α β ι : Type} {Z : States Ω} {V : View} {ω : Ω} {G : Setup}

theorem le_total {c : Program Fp α} {sup view b} (F : α → ℕ → ℝ≥0∞) : ∀ {u w}, c.Exact .id sup view u w →
    c.out sup view u w = some b → ∃ w', F b w' ≤ c.total view w F := by
  induction c with
  | ret a => rintro u w - ⟨⟩; exact ⟨w, le_rfl⟩
  | fresh κ _ k ih =>
    intro u w h e
    exact (ih _ h e).imp fun w' l => l.trans (single_le_sum (f := fun v => (k v).total view w F) (fun _ _ => zero_le) (mem_univ _))
  | mul κ _ x y k ih =>
    intro u w h e
    have := ih _ h.2 e
    rwa [show since κ sup u = x * y from funext h.1] at this
  | tell κ _ x k ih =>
    intro u w h e
    have := ih _ h.2 e
    have e' : since κ view w = x := funext h.1
    rwa [Program.total, if_pos e', ← e']
  | need p k ih =>
    intro u w h e
    rw [Program.out] at e
    split_ifs at e with hp
    rw [Program.total, if_pos hp]
    exact ih h e
theorem _root_.MoulinUnaided.Proof.Names.Plays.meets {pre c R T t} {a : α} (h : Plays Z V pre c R T a t) (h1 : ω ∈ pre) (h2 : ω ∈ Tr Z V T) {χ : α → β} {c'}
    (i : Program.Image (Z.φ V.k ω) χ c c') {Q : β → Prop}
    (hQ : ∀ view, c'.total view 0 (fun b _ => if Q b then 0 else 1) = 0) : Q (χ a) := by
  obtain ⟨u, w, M, hp⟩ := (h _ subset_rfl).played 0 0
  generalize laid 0 t.took = F, laid 0 t.shown = view at hp
  obtain ⟨_, l⟩ := le_total (fun b _ => if Q b then 0 else 1)
    ((hp.exact ω _ _ c' i (fun k => Z.φ V.k ω (F k)) view (fun _ _ _ => rfl) fun _ _ _ => rfl).1 ⟨h1, h2⟩).2
    (hp.ends _ _ _ χ c' i _ view (fun _ _ _ => rfl) fun _ _ _ => rfl)
  by_contra n
  rw [hQ, if_neg n] at l
  exact absurd l (by simp)

structure Signs (Z : States Ω) (V : View) (ω : Ω) (σ : Sign → Bool) : Prop where
  (aux : ω ∈ Aux Z V) (sq : ∀ s, s.Uses V.k → V.sq s = 1) (val : ∀ s, s.Uses V.k → Z.val ω (.sign s) = sign (σ s))
theorem root_one' : root 1 = 1 := by
  obtain ⟨h1, h2⟩ := root_spec 1
  rw [mul_one] at h1 h2
  rcases mul_self_eq_one_iff.1 h2 with h | h
  · exact h
  · rw [h] at h1; exact absurd h1 (by decide +kernel)
variable {σ : Sign → Bool} (h : Signs Z V ω σ)
include h
theorem Signs.squares : V.Squares := fun s hs => by rw [h.sq s hs]; exact ⟨IsSquare.one, one_ne_zero⟩
theorem Signs.holds {s} (hs : s.Uses V.k) : Names.Holds Z V ω (.inl s) := by
  rw [Names.Holds, h.sq s hs, φ_sign Z hs, φ_name Z (x := .sign s) hs, h.val s hs, sign_mul_sign]
theorem Signs.sign {s} (hs : s.Uses V.k) : Z.φ V.k ω (V.sign s) = Proof.sign (σ s) := by
  rw [View.sign, map_smul, h.sq s hs, root_one', inv_one, one_smul, φ_name Z (x := .sign s) hs, h.val s hs]
theorem Signs.bit {s} (hs : s.Uses V.k) : Z.φ V.k ω (V.bit s) = (σ s).toNat := by
  rw [View.bit, map_smul, map_add, φ_one, h.sign hs, half_sign]
theorem Signs.tr {n : NumId} (hn : n.Uses V.k) : ω ∈ Tr Z V (sT (numS n)) := by rintro _ ⟨p, rfl⟩; exact h.holds (s := numS n p) hn
theorem Signs.num {n : NumId} (hn : n.Uses V.k) {N : ℕ} (e : ∀ i a, σ (.bit n i a) = N.testBit (2 * i.val + a.val)) :
    (V.num n).map (Z.φ V.k ω) = .of n.g N := by
  have b (p) : Z.φ V.k ω ((V.num n).bit p) = bitAt N (2 * p.1.val + p.2.val) := (h.bit (s := numS n p) hn).trans (by rw [numS, e]; rfl)
  exact congrArg₂ Num.mk (funext b) (funext fun i => (num_pair h.aux hn h.squares (h.tr hn) i).trans (by rw [b, b]; rfl))
theorem Signs.less {c : Cmp} (hc : c.Uses V.k) {n : NumId} (hn : n.Uses V.k) {N k : ℕ} (hg : n.g ≤ 32) (hN : N < 4 ^ n.g)
    (hk : k < 4 ^ n.g) (e : ∀ i a, σ (.bit n i a) = N.testBit (2 * i.val + a.val))
    (st : V.start c = (List.finRange n.g).reverse.map ((V.num n).segment k)) :
    Z.φ V.k ω (V.less c) = if N < k then 1 else 0 := by
  have p := plays_less (pre := {ω}) (Set.singleton_subset_iff.2 h.aux) hc fun _ e => by
    rw [e, st]; exact seg_start (sound_num h.aux hn h.squares (h.tr hn)) k
  rw [st] at p
  exact p.meets rfl (by rw [tr_empty]; trivial) (image_less (φ_one Z ω) (V.num n) k) (Q := (· = _)) fun view => by
    rw [h.num hn e, total_less hg hN hk, if_pos rfl]
theorem Signs.good {c : Cand} (hc : c.Uses V.k) (e : ∀ i a, σ (.bit (.cand c) i a) = false) : Z.φ V.k ω (V.less (.good c)) = 1 :=
  (h.less (c := .good c) hc (n := .cand c) hc (N := 0) (show 22 ≤ 32 by omega) (by positivity) P_lt (by simpa using e) rfl).trans
    (if_pos (by norm_num))

variable {i : Tn} (hb : V.k.Block i.1)
include hb
theorem Signs.nx {b : Block} (e1 : ∀ g, σ (.sg i.1 g) = b.1 g) (e2 : ∀ g j, σ (.e i.1 g j) = (b.2 g).1 j)
    (e3 : ∀ g j, σ (.lc i.1 g j) = (b.2 g).2 j) (g) : Z.φ V.k ω (V.nx i.1 g) = (b.nonce g : ℤ) := by
  have e := tied_eq (m := .sg i.1 g) h.aux (shows_other (m := .sg i.1 g) hb nofun nofun)
  have e' := φ_prod Z (p := .sg i.1 g) (k := V.k) ⟨hb, hb⟩ ω
  have half (w g) : Z.φ V.k ω (V.half w i.1 g) = (2 : Fp)⁻¹ • ∑ j, (w j : Fp) • (Proof.sign ((b.2 g).1 j) : Fp) := by
    simp only [View.half, map_smul, map_sum, h.sign (s := .e i.1 g _) hb, e2]
  have tw (g) := twins_eq h.aux (shows_other (m := .left (.lc i.1 g)) hb nofun nofun)
    (shows_other (m := .right (.lc i.1 g)) hb nofun nofun) (p := .twin (.lc i.1 g)) rfl
  trans Z.φ V.k ω (V.sign (.sg i.1 g)) * Z.φ V.k ω (V.tiedTo (.sg i.1 g))
  · rw [e]
    simp only [View.nx, View.sign, map_add, map_smul, smul_eq_mul, e', Pr.sides, cell]
    ring
  · simp only [View.tiedTo, View.mixed, map_sum, map_smul, map_add, tw, half, h.sign (s := .sg i.1 g) hb, e1,
      h.bit (s := .lc i.1 _ _) hb, e3, coordinate, Block.nonce, Int.cast_mul, Int.cast_sum, smul_eq_mul (Nonce.Hd _ _ : Fp)]
theorem Signs.gn {u : Coin} (e1 : ∀ j p a, σ (.bit (.U i j) p a) = (u.1 j).val.testBit (2 * p.val + a.val))
    (e2 : ∀ j, σ (.nb i j) = u.2 j) : Z.φ V.k ω (V.gn i) = u.gn := by
  have l (k) := h.less (c := .th i k) hb (n := .U i (.ofNat 12 (min k 11))) hb (show 23 ≤ 32 by omega) (u.1 _).2 (th_lt k) (e1 _) rfl
  simp only [View.gn, map_add, map_sum, map_smul, l, h.bit (s := .nb i _) hb, e2]
  rw [noise_weights fun i k => if (u.1 i).val < th k then 1 else 0, Coin.gn]
  push_cast
  rfl
theorem Signs.hot {c} (e : ∀ p a, σ (.bit (.cand (.try i c)) p a) = false) :
    Z.φ V.k ω (V.num (.cand (.try i c))).val = 0 ∧ Z.φ V.k ω ∘ V.hot i c = hots 0 := by
  have n := h.num (n := .cand (.try i c)) hb (N := (0 : Fp).val) (by simpa using e)
  constructor
  · have := congrArg Num.val n
    rw [val_of_val] at this
    rw [← this, Num.val, Num.val, map_sum]
    exact sum_congr rfl fun _ _ => map_smul ..
  · exact (plays_hot (pre := {ω}) (Set.singleton_subset_iff.2 h.aux) hb fun _ e => by
      rw [e]; exact sound_num (n := .cand (.try i c)) h.aux hb h.squares (h.tr hb)).meets rfl (by rw [tr_empty]; trivial)
      (image_hot (φ_one Z ω) _) (Q := (· = _)) fun view => by rw [n, total_hot, if_pos rfl]
omit h hb

variable (hT : ω ∈ Aux Z V ∩ Tr Z V (Open V))
include hT
theorem made_form (hG : G.Ok) (hq : V.Squares) (hg : V.Goods ∧ V.Cubes) (hk : V.k = .keygen) {ρ} (hr : V.r = (G.cls ρ).row) :
    let φ := Z.φ V.k ω; let r := (G.cls ρ).row
    ∃ (e : Proof.Signs) (x : Moving) (tk β qm β' t₁ t₂ t₃ : _), (fun p => V.sh (.Δ p)) = MoulinUnaided.Box.whole r (keyOf e) tk - (fun p => φ (V.base (.inl p))) ∧
      moveFrom V.sh (φ ∘ V.held) = (Conversion.blank t₁).plus (modP (keyOf e)).1 x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      teeFrom V.sh (φ ∘ V.held) = (blankTee t₂ t₃).plus r (keyOf e) qm β β' := by
  intro φ r
  have := (plays_making hG subset_rfl hq hg hk hr).meets hT.1 hT.2 (image_making (φ_one Z ω) ρ V.g)
    (Q := fun o => ∃ (e : Proof.Signs) (x : Moving) (tk β qm β' t₁ t₂ t₃ : _),
      o.Δ = MoulinUnaided.Box.whole r (keyOf e) tk - (fun p => o.deal.point none (.inl p)) ∧
      o.move = (Conversion.blank t₁).plus (modP (keyOf e)).1 x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      o.tee = (blankTee t₂ t₃).plus r (keyOf e) qm β β') fun view => by
    rw [total_making]
    refine ENNReal.tsum_eq_zero.2 fun k => sum_eq_zero fun b _ => sum_eq_zero fun co _ => ite_eq_right_iff.2 fun _ => ?_
    obtain ⟨Δ, t₁, t₂, t₃, M, e⟩ := total_keyRest (G.cls ρ) view (0 + Fintype.card (Fin 6))
    refine (e k _).trans (mul_eq_zero_of_right _ ?_)
    simp only [ENNReal.tsum_eq_zero, ite_eq_right_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
    exact fun e x tk β qm β' h => ⟨e, x, tk, β, qm, β', t₁, t₂, t₃, h.trans (congrArg _ (funext fun p => by simp [node])), rfl, rfl⟩
  simpa only [KeygenOut.map, Dealt.map, Names.dealt, moveFrom_map, teeFrom_map, node, Option.elim_none, zero_pow (Nat.succ_ne_zero _), zero_smul, sum_const_zero,
    add_zero] using this
theorem batch_form (hq : V.Squares) {nb} (hk : V.k = .batch nb) : let o := batchFrom V.sh (Z.φ V.k ω ∘ V.held) nb
    ∃ d, o = (o.map fun _ => 0).plus V.r d := by
  have := (plays_batching subset_rfl hq hk).meets hT.1 hT.2 (image_batching (φ_one Z ω) V.r nb)
    (Q := fun o => ∃ d, o = (o.map fun _ => 0).plus V.r d) fun view => by
    obtain ⟨t, N, w, e⟩ := total_batching V.r nb view 0
    rw [e]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun d => if_pos ⟨d, ?_⟩)
    rw [Batch.plus_zero, Batch.map_map]
    rfl
  rwa [batchFrom_map] at this
end Moulin.Proof.Wit
