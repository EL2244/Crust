import Ml87.Glaze.Centred.Game.Proof.Argument.Paths
import Ml87.Glaze.Centred.Game.Proof.Argument.Opened
import Ml87.Glaze.Game.Proof.Argument.Masks
-- A copy of `Glaze.Centred.Game.Proof.Argument.Sound` at the constants of ML-DSA-87.
/-! # What an opening that checks has behind it -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {s : Lab Γ} {ok : Prop}

/-- What a proof that checks has read. -/
theorem proof_read {π : Proof} {b c d x} (h : Runs s.full (π.check b c d x) ok) (yes : ok) :
    let t : Start Γ := (b, c, d, x, π.root, π.test, π.later)
    ∃ γ' γ e w, s.book.table (.block b π.root π.test) = some d ∧ s.chal (.degree b π.root) = some γ' ∧ s.chal (.mix t) = some γ ∧
      s.chal (.points t π.q) = some e ∧ s.chal (.finish t π.q π.v π.nonce) = some w ∧ (∀ k, |c.2.2.1 k| ≤ 1) ∧ w.1 = 0 ∧
      Identities t γ π.q e π.v.1 ∧ ∀ p ∈ w.2, ∃ top salt u, s.book.table (.leaf b p (leafValues γ' π.test e π.v p top) salt) = some u ∧
        Leads (Nodes s.book.table) 13 p u π.root := by
  simp only [Proof.check, runs_bind, runs_ora, runs_each, runs_pure] at h
  obtain ⟨d', h₁, γ', h₂, γ, h₃, e, h₄, w, h₅, roots, h₆, rfl⟩ := h
  obtain ⟨small, rfl, zero, all, ids⟩ := yes
  rw [s.full_digest (z := .block ..) id] at h₁
  rw [s.full_challenge (z := .degree ..) trivial] at h₂
  rw [s.full_challenge (z := .mix ..) trivial] at h₃
  rw [s.full_challenge (z := .points ..) trivial] at h₄
  rw [s.full_challenge (z := .finish ..) trivial] at h₅
  refine ⟨γ', γ, e, w, h₁, h₂, h₃, h₄, h₅, small, zero, ids, fun p hp => ?_⟩
  have h := h₆ p
  rw [if_pos hp, all p hp] at h
  generalize π.shown p = o at h
  obtain _ | y := o
  · cases h
  simp only [Option.elim_some, runs_bind, runs_ora] at h
  obtain ⟨u, a, l⟩ := h
  rw [s.full_digest (z := .leaf ..) id] at a
  exact ⟨_, _, u, a, s.nodes_full ▸ nodes_of_climb l⟩
/-- What an opening that checks has read. -/
theorem opening_read {o : Opening} {r : Root Γ} {B c} (h : Runs s.full (o.check r B c) ok) (yes : ok) :
    let b : Name Γ := (r.1, r.2.1, c.1 / B.K)
    c.1 / B.K < B.blocks ∧ (∃ u, s.book.table (.entries b (c.1 % B.K) o.leaf o.salt) = some u ∧
      Leads (Trees s.book.table) (depth B) (B.blocks + c.1) (widen u) r.2.2) ∧
    Leads (Trees s.book.table) (depth B) (c.1 / B.K) o.block r.2.2 ∧
    ∃ ok' : Prop, Runs s.full (o.proof.check b c (narrow o.block) o.leaf) ok' ∧ ok' := by
  simp only [Opening.check, runs_bind, runs_ora, runs_pure] at h
  obtain ⟨u, h₁, x, h₂, y, h₃, ok', h₄, rfl⟩ := h
  obtain ⟨lt, rfl, rfl, yes⟩ := yes
  rw [s.full_digest (z := .entries ..) id] at h₁
  exact ⟨Nat.div_lt_of_lt_mul (mul_comm B.blocks _ ▸ lt), ⟨u, h₁, s.trees_full ▸ trees_of_climb h₂⟩, s.trees_full ▸ trees_of_climb h₃, ok', h₄, yes⟩

theorem owns : Owns := by
  intro Γ C s id i m c o ok tidy stands h yes
  obtain ⟨lt, -, up, ok', h, yes⟩ := opening_read h yes
  obtain ⟨y, -, ⟨block, leaves⟩, up'⟩ := stands _ lt
  obtain ⟨γ', γ, e, w, h₁, -, -, -, h₅, -, zero, -, all⟩ := proof_read h yes
  have same := tidy.once (.block ..) _ (.block ..) _ trivial trivial h₁ block (by rw [up.start tidy.trees up']; exact narrow_widen _)
  simp only [Ora₃.block.injEq, true_and] at same
  have card : #w.2 = 27 := finish_card (tidy.law _ _ h₅)
  have shown (p) (hp : p ∈ w.2) : ∃ x ∈ s.done (id, i, c.1 / m.B.K), p ∈ x.2 := by
    obtain ⟨top, salt, u, a, l⟩ := all p hp
    obtain rfl := l.start tidy.nodes (same.1 ▸ (leaves p).1)
    exact (leaves p).2.2 _ _ a
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #w.2 by omega)
  obtain ⟨x, hx, -⟩ := shown p hp
  obtain ⟨few, own⟩ := tidy.own _ x hx
  have sub : w.2 ⊆ x.2 := fun p hp => by
    obtain ⟨x', hx', h⟩ := shown p hp
    rwa [Option.mem_unique hx hx']
  exact ⟨x.2, hx.trans (by rw [show c = x.1 from own _ _ _ _ w h₅ rfl zero (eq_of_subset_of_card_le sub (by omega))])⟩

theorem points_law {t : Start Γ} {q e} (h : e ∈ (Ora₃.points t q).law.support) : Injective e ∧ ∀ i, e i ≠ 0 := by
  have := given_holds (P := fun e : Fin 6 → Score => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val)
    ⟨fun i => ((2 ^ 20 + i.val : ℕ) : Score), by
      have v (i : Fin 6) : ((2 ^ 20 + i.val : ℕ) : Score).val = 2 ^ 20 + i.val := ZMod.val_cast_of_lt (by have := i.2; norm_num; omega)
      exact ⟨fun i j e => Fin.ext (by have := congrArg ZMod.val e; simp only [v] at this; omega), fun i => by rw [v]; omega⟩⟩ h
  exact ⟨this.1, fun i z => absurd (this.2 i) (by rw [z, ZMod.val_zero]; norm_num)⟩
/-- The leaf of a matrix reads no place that is chosen after the toss. -/
theorem leafOf_early (w : Spot → Score) (x : Opened) (y : Later) :
    leafOf (fun c => w c + offset x y c) = leafOf fun c => w c + offset x 0 c := by
  have e (n : ℕ) (h : n < 1632) : offset x y (spot n) = offset x 0 (spot n) := by
    have : ¬ IsLater (spot n) := by simp only [IsLater, spot, Spot.number, Fin.val_ofNat]; omega
    simp only [offset, dif_neg this]
  simp only [leafOf, Prod.mk.injEq, Entry.mk.injEq]
  refine ⟨⟨funext fun t => ?_, funext fun t => ?_, ?_, ?_⟩, ?_, funext fun t => ?_⟩
  · rw [e _ (by omega)]
  · exact congrArg _ (sum_congr rfl fun k hk => by rw [e _ (by have := mem_range.1 hk; omega)])
  all_goals rw [e _ (by omega)]
/-- If 83 positions pass and the challenge hides no row, the rows fit polynomials. -/
theorem rows_some (hD : DegreeTest) {T : Table₃ Γ} {b : Name Γ} {y : Seed × Test} {γ}
    (luck : ¬ HidesRow {p | leafAt T b y.1 p ≠ none} (fun p => (leafAt T b y.1 p).getD 0) γ)
    (many : 83 ≤ #{p | T.passing b y γ p ≠ none}) : rowsOf T b y γ ≠ none := by
  have pass {p} (hp : p ∈ ({p | T.passing b y γ p ≠ none} : Finset _)) := (passing_some ..).1 (Option.ne_none_iff_exists'.1 (mem_filter.1 hp).2).choose_spec
  choose R d fit using (hD _ _).2 γ luck {p | T.passing b y γ p ≠ none}
    (fun p hp => mem_filter.2 ⟨mem_univ _, by obtain ⟨v, e, -⟩ := pass hp; simp [e]⟩) fun j =>
      ⟨poly (y.2 j), Order.lt_succ_iff.1 (poly_degree_lt _), fun p hp => by obtain ⟨v, e, h, -⟩ := pass hp; simpa only [e, Option.getD_some] using h j⟩
  refine fun z => anyOf_none.1 z R ⟨many, d, fun p v hv k r => ?_⟩
  obtain ⟨v', e, -, rfl⟩ := (passing_some ..).1 hv
  simpa only [e, Option.getD_some] using fit k r p (mem_filter.2 ⟨mem_univ _, by rw [hv]; simp⟩)

/-- A proof that checks under the name of a cheater has polynomials behind it, whose columns meet all constraints. -/
theorem proof_sound (hD : DegreeTest) (hP : Places) (tidy : Tidy C s) {π : Proof} {b c d x} (bad : b.2.1 ∈ C)
    (h : Runs s.full (π.check b c d x) ok) (yes : ok) : ∃ γ R, s.book.table (.block b π.root π.test) = some d ∧
      s.chal (.degree b π.root) = some γ ∧ rowsOf s.book.table b (π.root, π.test) γ = some R ∧ (∀ k, |c.2.2.1 k| ≤ 1) ∧
      Solves (Γ.row c.size) c fun p => held (colsOf R) p + offset x π.later p := by
  obtain ⟨γ', γ, e, w, h₁, h₂, h₃, h₄, h₅, small, zero, ids, all⟩ := proof_read h yes
  have pass (p) (hp : p ∈ w.2) : ∃ top, s.book.table.passing b (π.root, π.test) γ' p = some (leafValues γ' π.test e π.v p top).1 := by
    obtain ⟨top, salt, u, a, l⟩ := all p hp
    refine ⟨top, (passing_some ..).2 ⟨leafValues γ' π.test e π.v p top, ?_, fun j => (sub_add_cancel ..).symm, rfl⟩⟩
    have one : (anyOf fun v : (Rows × (Fin 20 → Score)) × B24 => s.book.table (.leaf b p v.1 v.2) = some u) =
        some (leafValues γ' π.test e π.v p top, salt) := anyOf_eq a fun v hv => by
      have := tidy.once (.leaf ..) _ (.leaf ..) _ bad bad hv a rfl
      simp only [Ora₃.leaf.injEq, true_and] at this
      exact Prod.ext this.1 this.2
    have walk := l.walk tidy.nodes
    simp only [Nodes] at walk
    simp only [leafAt, walk, Option.bind_eq_bind, Option.bind_some, one, Option.map_eq_map, Option.map_some]
  generalize ht : ((b, c, d, x, π.root, π.test, π.later) : Start Γ) = t at *
  have bad' : t.1.2.1 ∈ C := ht ▸ bad
  have test : s.chal (tested t) = some γ' := ht ▸ h₂
  have rows : s.rows t = rowsOf s.book.table b (π.root, π.test) γ' := by unfold Lab.rows; rw [test, ← ht]; rfl
  have many (sub : w.2 ⊆ s.spots t e π.v) : 83 ≤ #(s.spots t e π.v) :=
    not_lt.1 fun few => (tidy.lucky _ _ h₅ bad').2 ⟨e, h₄, by omega, zero, sub⟩
  obtain no | ⟨R, hR⟩ := (rowsOf s.book.table b (π.root, π.test) γ').eq_none_or_eq_some
  · have spots : s.spots t e π.v = univ.filter fun p => s.book.table.passing b (π.root, π.test) γ' p ≠ none := by
      unfold Lab.spots; rw [rows, no, test, ← ht]
      ext p; simp only [Option.elim, mem_filter]
      exact and_congr_right' ⟨fun ⟨_, e, h⟩ => Option.some.inj e ▸ h, fun h => ⟨γ', rfl, h⟩⟩
    rw [spots] at many
    exact (rows_some (y := (π.root, π.test)) hD (tidy.lucky _ _ h₂ bad).2 (many fun p hp => mem_filter.2 ⟨mem_univ _, by
      obtain ⟨top, a⟩ := pass p hp; exact fun z => nomatch a.symm.trans z⟩) no).elim
  obtain ⟨-, deg, fit⟩ := anyOf_spec hR
  have spots : s.spots t e π.v = agreeing R e π.v := by unfold Lab.spots; rw [rows, hR]; rfl
  have law := points_law (tidy.law _ _ h₄)
  rw [spots] at many
  have true := hP.2.1 R e π.v deg (many fun p hp => by
    obtain ⟨top, a⟩ := pass p hp
    exact hP.1 γ' π.test e π.v p top R law.1 law.2 fun k r => (fit p _ a k r).symm)
  refine ⟨γ', R, h₁, h₂, hR, small, by_contra fun no => (tidy.lucky _ _ h₃ bad').2 ⟨R, rows.trans hR, ht ▸ no, fun j =>
    ⟨π.q.1 j, π.q.2 j, by_contra fun ne => (tidy.lucky _ _ h₄ bad').2 ⟨R, rows.trans hR, γ, h₃, ⟨j, ne⟩, ?_⟩⟩⟩⟩
  rwa [show π.v.1 = _ from funext fun i => funext fun g => true i g] at ids

theorem sound_of (hD : DegreeTest) (hP : Places) (_ : Points) (hL : Lifts) : Sound := by
  intro Γ C s r B c o ok row tidy bad tame h yes
  obtain ⟨lt, ⟨u, entries, up₁⟩, up₂, ok', h, yes⟩ := opening_read h yes
  obtain ⟨γ, R, h₁, h₂, hR, small, solves⟩ := proof_sound hD hP tidy bad h yes
  have proves := (hL Γ c row tame small).1 _ solves
  rw [leafOf_early] at proves
  refine ⟨_, ?_, _, proves⟩
  rw [show c.shown.1 = c.n from rfl] at lt entries up₁ up₂ h₁ h₂ hR
  have behind : s.book.table.behind r B (c.n / B.K) = some (o.proof.root, o.proof.test) := by
    rw [Table₃.behind, show s.book.table.poolLeaf r.2.2 B (c.n / B.K) = some o.block from up₂.walk tidy.trees]
    refine anyOf_eq h₁ fun v hv => ?_
    have := tidy.once (.block ..) _ (.block ..) _ trivial trivial hv h₁ rfl
    simp only [Ora₃.block.injEq, true_and] at this
    exact Prod.ext this.1 this.2
  have one : (anyOf fun x : Opened × B24 => (s.book.table (.entries (r.1, r.2.1, c.n / B.K) (c.n % B.K) x.1 x.2)).map widen =
      some (widen u)) = some (o.leaf, o.salt) := anyOf_eq (congrArg (Option.map widen) entries) fun v hv => by
    obtain ⟨u', hv, e⟩ := Option.map_eq_some_iff.1 hv
    have := tidy.once (.entries (r.1, r.2.1, _) ..) _ (.entries (r.1, r.2.1, _) ..) _ bad bad hv entries (widen_injective e)
    simp only [Ora₃.entries.injEq, true_and] at this
    exact Prod.ext this.1 this.2
  have leaf : s.book.table.poolLeaf r.2.2 B (B.blocks + c.n) = some (widen u) := up₁.walk tidy.trees
  rw [Option.mem_def, pulled, if_pos lt, behind]
  simp only [Option.bind_eq_bind, Option.bind_some, leaf, h₂, columns_eq, hR, Option.map_some, one]; rfl

end Glaze.Game.Argument
