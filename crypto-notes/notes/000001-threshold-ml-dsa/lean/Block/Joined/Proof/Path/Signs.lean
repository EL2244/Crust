import Block.Joined.Proof.Names.Make
import MoulinUnaided.Proof.EngineWitness.PathValue
import MoulinUnaided.Proof.Box.GadgetTry
/-! # The values of the formulas where each source of a sign is 1 or -1 -/
open Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Path
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Names Shared.Games
open MoulinUnaided.Proof.Names (laid)
open Moulin.Proof.Wit (le_total root_one')
open MoulinTracked.Signer (lines18)
open scoped ENNReal
variable {Ω α β ι : Type} {Z : States Ω} {V : View} {ω : Ω} {G : Setup}

theorem cube_eq (hω : ω ∈ Aux Z V) (hk : V.k = .keygen) (i : Trit) : Z.φ V.k ω (V.cube i) = Z.val ω (.source i) ^ 3 := by
  have e := tied_eq hω (m := .tw i) (shows_other hk nofun nofun)
  have e' := φ_prod Z (k := V.k) (p := .tw i) ⟨hk, hk⟩ ω
  have e'' := φ_prod Z (k := V.k) (p := .sq i) ⟨hk, hk⟩ ω
  have a := φ_name Z (k := V.k) (x := .source i) hk ω
  change Z.φ V.k ω (prod (.sq i)) = _ at e
  change _ = Z.φ V.k ω (cell (.tw i)) * Z.φ V.k ω (atom (.cell (.source i))) at e'
  change _ = Z.φ V.k ω (atom (.cell (.source i))) * Z.φ V.k ω (atom (.cell (.source i))) at e''
  rw [View.cube, map_add, map_smul, smul_eq_mul, e', ← a]
  linear_combination Z.φ V.k ω (atom (.cell (.source i))) * (e'' - e)
theorem cubes_of (hω : ω ∈ Aux Z V) (h : ∀ x, V.Shows x → V.sh x = Z.φ V.k ω (V.told x))
    (h0 : V.k = .keygen → ∀ i, Z.val ω (.source i) ≠ 0) : V.Cubes := fun hk i => by
  rw [h (.cube i) hk, View.told, cube_eq hω hk]
  exact ⟨⟨_, rfl⟩, pow_ne_zero _ (h0 hk i)⟩
theorem _root_.Block.Joined.Names.Plays.meets {pre c R T t} {a : α} (h : Plays Z V pre c R T a t) (h1 : ω ∈ pre) (h2 : ω ∈ Tr Z V T) {χ : α → β} {c'}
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
  (aux : ω ∈ Aux Z V) (sq : ∀ s, s.Uses V.k → V.sq s = 1) (val : ∀ s, s.Uses V.k → Z.val ω (.sign s) = Proof.sign (σ s))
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

variable {i : Tn} (hb : V.k = .block)
include hb
theorem Signs.nx (e : ∀ l, Z.φ V.k ω (V.long l) = 0) (v) : Z.φ V.k ω (V.nx v) = 0 := by
  have e₀ := tied_eq (m := .sg v) h.aux (shows_other (m := .sg v) hb nofun nofun)
  have e' := φ_prod Z (p := .sg v) (k := V.k) ⟨hb, hb⟩ ω
  have tw (l) : Z.φ V.k ω (V.entry l) = 0 := (twins_eq h.aux (shows_other (m := .left (.line l)) hb nofun nofun)
    (shows_other (m := .right (.line l)) hb nofun nofun) (p := .twin (.line l)) rfl).trans (mul_eq_zero_of_right _ (e l))
  trans Z.φ V.k ω (V.sign (.sg v)) * Z.φ V.k ω (V.tiedTo (.sg v))
  · rw [e₀]
    simp only [View.nx, View.sign, map_add, map_smul, smul_eq_mul, e', Pr.sides, cell]
    ring
  · refine mul_eq_zero_of_right _ ?_
    rw [View.tiedTo, Box.mixed, map_sum]
    exact sum_eq_zero fun l _ => by rw [map_smul, tw, smul_zero]
theorem Signs.gn {u : Moulin.Coin} (e1 : ∀ j p a, σ (.bit (.U i j) p a) = (u.1 j).val.testBit (2 * p.val + a.val))
    (e2 : ∀ j, σ (.nb i j) = u.2 j) : Z.φ V.k ω (V.gn i) = MoulinTracked.Signer.noise (K := lines18) u := by
  have l (k) := h.less (c := .th i k) hb (n := .U i (.ofNat 12 (min k 11))) hb (show 23 ≤ 32 by omega) (u.1 _).2 ((by decide : ∀ k, lines18.threshold k < 4 ^ 23) k) (e1 _) rfl
  simp only [View.gn, map_add, map_sum, map_smul, l, h.bit (s := .nb i _) hb, e2]
  rw [noise_weights fun i k => if (u.1 i).val < lines18.threshold k then 1 else 0]
  unfold MoulinTracked.Signer.noise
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
end Block.Joined.Path
