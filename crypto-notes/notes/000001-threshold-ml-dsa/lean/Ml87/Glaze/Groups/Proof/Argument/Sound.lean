import Ml87.Glaze.Groups.Proof.Argument.Steps
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Sound` for keys on small groups.
/-! # What a proof that checks has behind it -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {κ : Kind} {C : Finset (Party Γ.ρ)} {s : Lab Γ}

/-- What a proof that checks has read. -/
theorem proof_read {π : Proof κ} {b c d} (h : Runs s.full (π.check b c) (some d)) : let t : Start Γ κ := ⟨b, π.root, π.test, c⟩
    ∃ γ' γ e v w, s.table (.digest κ b π.root π.test) = some d ∧ s.chal (.degree κ b π.root) = some γ' ∧ s.chal (.mix κ t) = some γ ∧
      s.chal (.points κ t π.q π.n) = some e ∧ s.chal (.finish κ t π.q π.n v π.n') = some w ∧ (∀ i, Fixed Γ c γ π.q (e.2 i) (v.1 i)) ∧ e.1 = 0 ∧ w.1 = 0 ∧
      ∀ p ∈ w.2, ∃ top u, s.table (.leaf κ b p (leafValues γ' π.test e.2 v p top)) = some u ∧ Leads (Forks s.table) 14 p u π.root := by
  simp only [Proof.check, runs_bind, runs_ora, runs_each, runs_pure] at h
  obtain ⟨d', h₁, γ', h₂, γ, h₃, e, h₄, w, h₅, roots, h₆, h₇⟩ := h
  split at h₇
  swap; · cases h₇
  obtain ⟨z₁, z₂, all⟩ := ‹_ ∧ _ ∧ _›
  cases h₇
  rw [s.full_table (z := .digest ..) id] at h₁
  rw [s.full_challenge (z := .degree ..) trivial] at h₂
  rw [s.full_challenge (z := .mix ..) trivial] at h₃
  rw [s.full_challenge (z := .points ..) trivial] at h₄
  rw [s.full_challenge (z := .finish ..) trivial] at h₅
  refine ⟨γ', γ, e, _, w, h₁, h₂, h₃, h₄, h₅, fun i => ⟨_, rfl⟩, z₁, z₂, fun p hp => ?_⟩
  have h := h₆ p
  rw [if_pos hp, all p hp] at h
  generalize π.shown p = o at h
  obtain _ | y := o
  · cases h
  simp only [Option.elim_some, runs_bind, runs_ora] at h
  obtain ⟨u, a, l⟩ := h
  rw [s.full_table (z := .leaf ..) id] at a
  exact ⟨_, u, a, s.forks_full ▸ forks_of_climb l⟩
/-- What an opening that checks has read. -/
theorem opening_read {o : Opening} {r : Node Γ} {K c} {ok : Prop} (h : Runs s.full (o.check r K c) ok) (yes : ok) : let b : Name Γ := (r.1, r.2.1, r.2.2.1)
    c.n / K = b.2.2 ∧ (∀ k, |c.pick.2 k| ≤ 1) ∧ Bounded o.z ∧ ∃ G d root u, s.full (.matrix ⟨b, o.proof.root, o.proof.test, .early c o.leaf o.salt o.y⟩) = some G ∧
      Runs s.full (o.proof.check b ⟨c, o.leaf, o.salt, o.y, G, o.z, o.later, o.bits⟩) (some d) ∧ s.table (.entries b c.n o.salt o.leaf) = some u ∧
      Leads (Trees s.table b) (Nat.clog 2 K) (c.n % K) u root ∧ s.table (.node b d root) = some r.2.2.2 := by
  simp only [Opening.check, runs_bind, runs_ora, runs_pure] at h
  obtain ⟨G, h₁, d, h₂, u, h₃, root, h₄, node, h₅, rfl⟩ := h
  obtain ⟨e, small, short, rfl⟩ := yes
  rw [s.full_table (z := .entries ..) id] at h₃
  rcases d with _ | d
  · cases h₅
  rcases root with _ | root
  · cases h₅
  simp only [Option.bind_some, Option.map_some, Option.elim_some, runs_map, runs_ora, Option.some.injEq, exists_eq_right'] at h₅
  rw [s.full_table (z := .node ..) id] at h₅
  exact ⟨e, small, short, G, d, root, u, h₁, h₂, h₃, s.trees_full _ ▸ trees_of_climb h₄, h₅⟩
theorem key_read {π : Proof .key} {r : KeyRoot Γ} {c} {ok : Prop} (h : Runs s.full (π.checkKey r c) ok) (yes : ok) : Runs s.full (π.check (r.1, r.2.1, 0) c) (some r.2.2) := by
  obtain ⟨d, h', rfl⟩ := (runs_map ..).1 h
  exact (show d = _ from yes) ▸ h'

/-- A proof that checks against an honest digest has the statement of the honest proof. -/
theorem proof_own (tidy : Tidy C s) {π : Proof κ} {b c d} {y : Blank κ} (planted : Planted s b y d) (h : Runs s.full (π.check b c) (some d)) :
    ∃ P, s.done (κ, b) = some (label c, P) := by
  obtain ⟨block, leaves⟩ := planted
  obtain ⟨γ', γ, e, v, w, h₁, -, -, -, h₅, -, -, -, all⟩ := proof_read h
  have same := tidy.once (.digest ..) _ (.digest ..) _ trivial trivial h₁ block rfl
  simp only [Ora₃.digest.injEq, true_and, heq_eq_eq] at same
  have card : #w.2 = 21 := finish_card (tidy.law _ _ h₅)
  have shown (p) (hp : p ∈ w.2) : ∃ x ∈ s.done (κ, b), p ∈ x.2 := by
    obtain ⟨top, u, a, l⟩ := all p hp
    obtain rfl := l.start tidy.forks (same.1 ▸ (leaves p).1)
    exact (leaves p).2.2 _ a
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #w.2 by omega)
  obtain ⟨x, hx, -⟩ := shown p hp
  obtain ⟨few, own⟩ := tidy.own _ _ x hx
  have sub : w.2 ⊆ x.2 := fun p hp => by
    obtain ⟨x', hx', h⟩ := shown p hp
    rwa [Option.mem_unique hx hx']
  exact ⟨x.2, hx.trans (by rw [show label c = x.1 from own _ _ _ _ _ w h₅ rfl (eq_of_subset_of_card_le sub (by omega))])⟩
theorem owns : Owns := fun Γ C s id i m ok tidy stands yes => ⟨fun b u K c o hu h => by
  obtain ⟨-, -, -, G, d, root, _, -, h, -, -, node⟩ := opening_read h yes
  obtain ⟨y, -, d', planted, node'⟩ := stands.2 b u hu
  have same := tidy.once (.node ..) _ (.node ..) _ trivial trivial node node' rfl
  simp only [Ora₃.node.injEq, true_and] at same
  exact proof_own tidy (same.1 ▸ planted) h, fun c π h => proof_own tidy stands.1 (key_read h yes)⟩

theorem points_law {t : Start Γ κ} {q n e} (h : e ∈ (Ora₃.points κ t q n).law.support) : Injective e.2 ∧ ∀ i, e.2 i ≠ 0 := by
  have := Game.Argument.given_holds (P := fun e : Fin 256 × (Fin 5 → Score) => Injective e.2 ∧ ∀ i, 2 ^ 20 ≤ (e.2 i).val)
    ⟨(0, fun i => ((2 ^ 20 + i.val : ℕ) : Score)), by
      have v (i : Fin 5) : ((2 ^ 20 + i.val : ℕ) : Score).val = 2 ^ 20 + i.val := ZMod.val_cast_of_lt (by have := i.2; norm_num; omega)
      exact ⟨fun i j e => Fin.ext (by have := congrArg ZMod.val e; simp only [v] at this; omega), fun i => by rw [v]; omega⟩⟩ h
  exact ⟨this.1, fun i z => absurd (this.2 i) (by rw [z, ZMod.val_zero]; norm_num)⟩
/-- If more than `d₀` positions pass and the challenge hides no line, the lines fit polynomials. -/
theorem lines_some (hD : DegreeTest) {T : Table₃ Γ} {b : Name Γ} {y : Seed × Degree κ} {γ}
    (luck : ¬ HidesLine {p | T.leafAt κ b y.1 p ≠ none} (fun p => (T.leafAt κ b y.1 p).getD 0) γ) (many : κ.span ≤ #{p | T.passing b y γ p ≠ none}) : linesOf T b y γ ≠ none := by
  have pass {p} (hp : p ∈ ({p | T.passing b y γ p ≠ none} : Finset _)) := (passing_some ..).1 (Option.ne_none_iff_exists'.1 (mem_filter.1 hp).2).choose_spec
  choose R d fit using (hD κ _ _).2 γ luck {p | T.passing b y γ p ≠ none}
    (fun p hp => mem_filter.2 ⟨mem_univ _, by obtain ⟨v, e, -⟩ := pass hp; simp [e]⟩) fun j =>
      ⟨poly (y.2 j), Game.Argument.poly_degree_lt _, fun p hp => by obtain ⟨v, e, h, -⟩ := pass hp; simpa only [e, Option.getD_some] using h j⟩
  refine fun z => anyOf_none.1 z R ⟨many, d, fun p v hv k r => ?_⟩
  obtain ⟨v', e, -, rfl⟩ := (passing_some ..).1 hv
  simpa only [e, Option.getD_some] using fit k r p (mem_filter.2 ⟨mem_univ _, by rw [hv]; simp⟩)

/-- A proof that checks under the name of a cheater has polynomials behind it, whose columns meet all laws. -/
theorem proof_sound (hD : DegreeTest) (hP : Places) (hE : Points) (tidy : Tidy C s) {π : Proof κ} {b c d} (bad : b.2.1 ∈ C) (h : Runs s.full (π.check b c) (some d)) :
    ∃ R, (∀ c', s.lines ⟨b, π.root, π.test, c'⟩ = some R) ∧ matrixAt s κ b d = some (held (colsOf R)) ∧ Solves Γ c (held (colsOf R) + offset c) := by
  obtain ⟨γ', γ, e, v, w, h₁, h₂, h₃, h₄, h₅, ids, z₁, zero, all⟩ := proof_read h
  have pass (p) (hp : p ∈ w.2) : ∃ top, s.table.passing b (π.root, π.test) γ' p = some (leafValues γ' π.test e.2 v p top).1 := by
    obtain ⟨top, u, a, l⟩ := all p hp
    refine ⟨top, (passing_some ..).2 ⟨leafValues γ' π.test e.2 v p top, ?_, fun j => (sub_add_cancel ..).symm, rfl⟩⟩
    have one : (anyOf fun x => s.table (.leaf κ b p x) = some u) = some (leafValues γ' π.test e.2 v p top) := anyOf_eq a fun x hx => by
      simpa using tidy.once (.leaf ..) _ (.leaf ..) _ bad bad hx a rfl
    have walk := l.walk tidy.forks
    simp only [Forks] at walk
    simp only [Table₃.leafAt, walk, Option.bind_eq_bind, Option.bind_some, one]
  have lines (c') : s.lines ⟨b, π.root, π.test, c'⟩ = linesOf s.table b (π.root, π.test) γ' := by unfold Lab.lines; rw [h₂]; rfl
  have lucky {z w} (cz : IsChallenge z) (o : s.chal z = some w) (f : Foul C z) := (tidy.lucky z w (by rwa [s.full_challenge cz]) f).2
  have many (sub : w.2 ⊆ s.spots ⟨b, π.root, π.test, c⟩ e.2 v) : κ.span ≤ #(s.spots ⟨b, π.root, π.test, c⟩ e.2 v) :=
    not_lt.1 fun few => lucky (z := .finish ..) trivial h₅ bad ⟨e, h₄, few, zero, sub⟩
  obtain no | ⟨R, hR⟩ := (linesOf s.table b (π.root, π.test) γ').eq_none_or_eq_some
  · have spots : s.spots ⟨b, π.root, π.test, c⟩ e.2 v = univ.filter fun p => s.table.passing b (π.root, π.test) γ' p ≠ none := by
      unfold Lab.spots; rw [lines, no, h₂]
      ext p; simp only [Option.elim, mem_filter]
      exact and_congr_right' ⟨fun ⟨_, e, h⟩ => Option.some.inj e ▸ h, fun h => ⟨γ', rfl, h⟩⟩
    rw [spots] at many
    exact (lines_some (y := (π.root, π.test)) hD (lucky (z := .degree ..) trivial h₂ bad) (many fun p hp => mem_filter.2 ⟨mem_univ _, by
      obtain ⟨top, a⟩ := pass p hp; exact fun z => nomatch a.symm.trans z⟩) no).elim
  obtain ⟨-, deg, fit⟩ := anyOf_spec hR
  have spots : s.spots ⟨b, π.root, π.test, c⟩ e.2 v = agreeing R e.2 v := by unfold Lab.spots; rw [lines, hR]; rfl
  have law := points_law (tidy.law _ _ h₄)
  rw [spots] at many
  have true := (hP κ).2.1 R e.2 v deg (many fun p hp => by
    obtain ⟨top, a⟩ := pass p hp
    exact (hP κ).1 γ' π.test e.2 v p top R law.1 law.2 fun k r => (fit p _ a k r).symm)
  have behind : s.table.behind κ b d = some (π.root, π.test) := anyOf_eq h₁ fun y hy => by
    have := tidy.once (.digest ..) _ (.digest ..) _ trivial trivial hy h₁ rfl
    simp only [Ora₃.digest.injEq, true_and, heq_eq_eq] at this
    exact Prod.ext this.1 this.2
  refine ⟨R, fun c' => (lines c').trans hR, by simp only [matrixAt, behind, Option.bind_some, h₂, columns_eq, hR, Option.map_some], by_contra fun no =>
    lucky (z := .mix ..) trivial h₃ bad ⟨R, (lines c).trans hR, no, fun j => ⟨π.q j, by_contra fun ne =>
      lucky (z := .points ..) trivial h₄ bad ⟨R, (lines c).trans hR, γ, h₃, ⟨j, ne⟩, z₁, fun i => (hE Γ κ ⟨b, π.root, π.test, c⟩ _ γ π.q).1 _ ?_⟩⟩⟩⟩
  have := ids i
  rwa [show v.1 i = _ from funext fun g => true i g] at this

/-! ## The values in a matrix -/
theorem number_spot {n : ℕ} (h : n < 833) : (spot n : Spot .block).number = n := by
  simp only [spot, Spot.number, Fin.val_ofNat, Kind.rows]; omega
theorem offset_held (t : Spoken) {n : ℕ} (h : n < 132) : offset (κ := .block) t (spot n) = 0 := by
  have e := number_spot (n := n) (by omega)
  simp only [offset]
  rw [dif_neg (by unfold IsLeaf; omega), dif_neg (by unfold IsLater; omega), if_neg (by omega)]
theorem offset_leaf (t : Spoken) {c : Spot .block} (h : IsLeaf c) : offset (κ := .block) t c = t.leaf ⟨c, h⟩ := dif_pos h
theorem offset_mask (t : Spoken) (j : Fin 70) : offset (κ := .block) t (spot (533 + j)) = t.y j := by
  have e := number_spot (n := 533 + j) (by omega)
  simp only [offset]
  rw [dif_neg (by unfold IsLeaf; omega), dif_neg (by unfold IsLater; omega), if_pos (by omega), e]
  exact congrArg t.y (Fin.ext (by simp))
theorem leaf_spot {n : ℕ} (h : n = 134 ∨ 264 ≤ n ∧ n < 268 ∨ 271 ≤ n ∧ n < 533) : IsLeaf (spot n) := by
  unfold IsLeaf; rw [number_spot (by omega)]; exact h
/-- The leaf of a matrix reads the places of a leaf alone. -/
theorem leafOf_congr {w w' : Spot .block → Score} (e : ∀ c, IsLeaf c → w c = w' c) : direction w = direction w' ∧ leafOf w = leafOf w' := by
  have d : direction w = direction w' := funext fun t => e _ (leaf_spot (by omega))
  refine ⟨d, ?_⟩
  unfold leafOf
  rw [d, e _ (leaf_spot (n := 271) (by omega)), e _ (leaf_spot (n := 134) (by omega)), funext fun p : Fin 4 => e _ (leaf_spot (n := 264 + p) (by omega)),
    funext fun p : Fin 4 => e _ (leaf_spot (n := 529 + p) (by omega))]
/-- The equations of the test put `y + G a` within the bound on `z`. -/
theorem slips {t : Spoken} {w : Spot .block → Score} (h : Solves Γ (κ := .block) t w) (short : Bounded t.z) : Slips (direction w) (fun j => w (spot (533 + j))) t.G := by
  refine le_trans (sum_le_sum fun j _ => ?_) short
  have := h (.test j)
  simp only [laws, Law.form, entry, map_sub, map_add, map_sum, map_mul, map_intCast, MvPolynomial.eval_X, sub_eq_zero] at this
  show (w (spot (533 + j)) + ∑ i, t.G j i * w (spot (272 + i))).valMinAbs ^ 2 ≤ _
  rw [this, sq_le_sq, ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
  exact ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

theorem sound_of (hD : DegreeTest) (hP : Places) (hE : Points) (hL : Lifts) (hK : KeyLifts) : Sound := fun Γ C s ok row tidy yes => ⟨fun r K c o bad tame h => by
  obtain ⟨at', small, short, G, d, root, u, hG, h, entries, up, node⟩ := opening_read h yes
  obtain ⟨R, lines, matrix, solves⟩ := proof_sound hD hP hE tidy (b := (r.1, r.2.1, r.2.2.1)) bad h
  set t : Spoken := ⟨c.shown, o.leaf, o.salt, o.y, G, o.z, o.later, o.bits⟩
  set w := held (colsOf R) + offset (κ := .block) t with hw
  have brief : Brief (direction w) := by_contra fun no => (tidy.lucky _ _ hG bad).2 ⟨R, lines _, by
    have := (leafOf_congr (w := held (colsOf R) + offset (κ := .block) (.early c.shown o.leaf o.salt o.y)) (w' := w) fun x hx => by
      simp only [hw, Pi.add_apply, offset_leaf _ hx]; rfl).1
    simp only [this, Pi.add_apply, offset_mask]
    have e := slips solves short
    simp only [hw, Pi.add_apply, offset_mask] at e
    exact ⟨no, e⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, leafOf w = some x := by
    obtain ⟨d, hd⟩ := brief; obtain ⟨d', e⟩ := anyOf_some hd
    exact ⟨_, by rw [leafOf, e]; rfl⟩
  have found : (anyOf fun y : Seed × Seed => s.table (.node (r.1, r.2.1, r.2.2.1) y.1 y.2) = some r.2.2.2) = some (d, root) := anyOf_eq node fun y hy => by
    have := tidy.once (.node ..) _ (.node ..) _ trivial trivial hy node rfl
    simp only [Ora₃.node.injEq, true_and] at this
    exact Prod.ext this.1 this.2
  have opened : s.table.opened (r.1, r.2.1, r.2.2.1) K root c.n = some o.leaf := by
    have one : (anyOf fun x : B32 × Opened => s.table (.entries (r.1, r.2.1, r.2.2.1) c.n x.1 x.2) = some u) = some (o.salt, o.leaf) := anyOf_eq entries fun y hy => by
      have := tidy.once (.entries (r.1, r.2.1, _) ..) _ (.entries (r.1, r.2.1, _) ..) _ bad bad hy entries rfl
      simp only [Ora₃.entries.injEq, true_and] at this
      exact Prod.ext this.2.1 this.2.2
    have walk := up.walk (tidy.trees _)
    simp only [Trees] at walk
    rw [Table₃.opened, if_pos (show c.n / K = _ from at')]
    erw [walk]
    simp only [Option.bind_eq_bind, Option.bind_some, one, Option.map_eq_map, Option.map_some]
  refine ⟨_, by rw [Option.mem_def, pulled, found, Option.bind_some, matrix]; rfl, x, _, (hL Γ c _ (row.2 _) tame small).1 t w x rfl solves
    ⟨fun j => ?_, fun j => ?_⟩ hx ?_⟩
  · simp only [hw, Pi.add_apply, offset_held t (n := j) (by omega), add_zero]
  · simp only [hw, Pi.add_apply, offset_held t (n := 128 + j) (by omega), add_zero]
  · simp only [opened, Option.bind_some]
    exact (leafOf_congr fun x hx => by simp only [hw, Pi.add_apply, offset_leaf _ hx, dif_pos hx]; rfl).2.trans hx,
  fun r c π bad h => by
    obtain ⟨R, -, matrix, solves⟩ := proof_sound hD hP hE tidy (b := (r.1, r.2.1, 0)) bad (key_read h yes)
    refine ⟨_, by rw [Option.mem_def, pulledKey, matrix]; rfl, (hK Γ c).1 _ ?_⟩
    rwa [show offset (κ := .key) c = 0 from rfl, add_zero] at solves⟩

end Glaze.Game.Joined.Argument
