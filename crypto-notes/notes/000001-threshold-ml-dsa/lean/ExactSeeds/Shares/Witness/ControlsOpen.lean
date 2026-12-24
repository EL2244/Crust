import ExactSeeds.Shares.Witness.ControlsBase
import SeedEngine.Proof.CheckLevel
/-! # Control: Open from a panel

Open shows the last entry of `X` after the folds. It is a weighted sum of the left factors of all products plus a multiple of the
mask `x₀`. The form has degree `f`, so `f + 1` senders could open it, but the rule is that all online parties send. Without
this rule one attempt opens under two online sets, on two views with coins of their own and one `x₀`. The two openings give a
relation on the left factors with no mask. These factors name the near places of the attempt, which the ideal engine hides. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed Nodes Meets fold)
open SeedEngine.Points (Shares)
open SeedEngine.Proof.Check (folds reach folds_zero isUnit_reach fold_node through eval_through natDegree_through)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ}

namespace Open
/-! ## Folds under uniform coins -/

/-- The coins of `n` levels as a sequence. -/
def coins {K : Type} [Zero K] {n : ℕ} (z : Fin n → K) (i : ℕ) : K := if h : i < n then z ⟨i, h⟩ else 0
/-- A vector that is not zero folds to zero with chance at most `7/k` for each level. -/
theorem folds_rare {K : Type} [Field K] [Fintype K] {ν : ℕ → K} (h : Nodes ν) (bs : List ℕ) (hb : ∀ b ∈ bs, b ≤ 8) (U : ℕ → K)
    {n : ℕ} (hn : n < bs.prod) (hU : U n ≠ 0) :
    mean (unif (Fin bs.length → K)) (fun z => ind (folds ν bs (coins z) U 0 = 0)) ≤ bs.length * (7 / Fintype.card K) := by
  induction bs generalizing U n with
  | nil =>
    obtain rfl : n = 0 := by simpa using hn
    exact mean_le _ fun z _ => (ind_neg hU).trans_le (zero_le)
  | cons b bs ih =>
    rw [List.prod_cons] at hn
    have pos : 0 < bs.prod := Nat.pos_of_ne_zero fun e => by simp [e] at hn
    have b8 := hb b (by simp)
    set g := through (range b) ν fun m => U (m * bs.prod + n % bs.prod)
    have ev (a : K) : g.eval a = fold ν b bs.prod U a (n % bs.prod) := eval_through ..
    have g0 : g ≠ 0 := fun e => hU (by
      rw [← Nat.div_add_mod' n bs.prod, ← fold_node h (b := b) (by omega) ((Nat.div_lt_iff_lt_mul pos).2 hn) bs.prod U, ← ev, e,
        Polynomial.eval_zero])
    have few : {a | g.eval a = 0}.encard ≤ (7 : ℕ) := by
      have e : {a | g.eval a = 0} = ↑g.roots.toFinset := by ext a; simp [g0]
      rw [e, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans
        ((natDegree_through ..).trans (by rw [card_range]; omega)))
    refine (mean_unif_congr (Fin.consEquiv fun _ : Fin (bs.length + 1) => K) _).symm.trans_le ?_
    rw [mean_unif_prod]
    refine (mean_le_add_bad _ (g' := fun _ => bs.length * (7 / Fintype.card K)) (B := fun a => a ∈ {a | g.eval a = 0})
      (fun _ => mean_ind_le_one ..) fun a _ ne => ?_).trans ?_
    · refine le_of_eq_of_le ?_ (ih (fun b' h' => hb b' (by simp [h'])) (fold ν b bs.prod U a) (Nat.mod_lt _ pos) fun e => ne ((ev a).trans e))
      refine mean_congr _ fun z _ => ?_
      have e : (fun i => coins (Fin.consEquiv (fun _ : Fin (bs.length + 1) => K) (a, z)) (i + 1)) = coins z := by
        funext i; simp only [coins, Nat.add_lt_add_iff_right]; rfl
      exact congrArg (fun y => ind (folds ν bs y (fold ν b bs.prod U a) 0 = 0)) e
    · rw [mean_const, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add le_rfl (by simpa using mean_unif_set _ 7 few)

/-! ## The term of Open -/

variable (one : Bool) (c : Rg)
/-- The vector with the entry `g t` at the position of `t`. -/
def spread (g : Option (Product Γ.σ c) → G.K c) (n : ℕ) : G.K c := ∑ t with G.lay one c t = n, g t
variable (G) in
/-- The weight of a product, or at `none` of `x₀`, in the opened value under the coins `z` of the levels. -/
def lead (z : ℕ → G.K c) (t : Option (Product Γ.σ c)) : G.K c := reach (G.node c) (G.blocks one c) z (G.lay one c t)
/-- The left factor of a product, which reads wires only. -/
def left (s : G.Seen) (w : G.Wires) (t : Product Γ.σ c) : G.K c := (s.factors ⟨w, 0⟩ c t).1
/-- The weighted sum of the left factors. -/
def bare (s : G.Seen) (w : G.Wires) (z : ℕ → G.K c) : G.K c := ∑ t, lead G one c z (some t) * left c s w t

variable {c}
theorem left_eq (s : G.Seen) (u : G.Hand) (t : Product Γ.σ c) : (s.factors u c t).1 = left c s u.wire t := by
  cases c
  · rfl
  · rcases t with t | t <;> rfl
  · exact t.elim
theorem folded_folds (A : Mat) (s : G.Seen) (u : G.Hand) (n : ℕ) (l : n ≤ (G.blocks one c).length) :
    folds (G.node c) ((G.blocks one c).drop n) (fun i => s.z c (n + i)) ((s.folded A u one c n).X ()) =
      folds (G.node c) (G.blocks one c) (s.z c) ((s.batch A u one c).X ()) := by
  induction n with
  | zero => simp [Seen.folded]
  | succ n ih =>
    rw [← ih (by omega), List.drop_eq_getElem_cons (i := n) l, folds, ← List.getD_eq_getElem _ 0 l]
    simp only [Nat.add_assoc, Nat.add_comm 1]; rfl
variable (V : G.Valid) (slow : Γ.fast = false) (hc : c ≠ .long)
include V slow hc
theorem folds_spread (z : ℕ → G.K c) (g) : folds (G.node c) (G.blocks one c) z (spread one c g) 0 = ∑ t, lead G one c z t * g t := by
  rw [folds_zero, ← sum_fiberwise_of_maps_to (g := G.lay one c) fun t _ => mem_range.2 ((V.folds slow one c hc).2.2.2.2.2 t)]
  refine sum_congr rfl fun n _ => ?_
  rw [spread, mul_sum]
  exact sum_congr rfl fun t ht => by rw [lead, (mem_filter.1 ht).2]
theorem spread_lay (g : Option (Product Γ.σ c) → G.K c) (t) : spread one c g (G.lay one c t) = g t :=
  sum_eq_single_of_mem t (by simp) fun _ h ne => absurd ((V.folds slow one c hc).2.2.2.2.1 (mem_filter.1 h).2) ne
/-- The term of Open is a multiple of the mask plus the weighted left factors. -/
theorem term_eq (A : Mat) (s : G.Seen) (u : G.Hand) :
    s.term A u one (.opened c) = lead G one c (s.z c) none * u.mask (.opened c) + bare one c s u.wire (s.z c) := by
  have e := folded_folds one (c := c) A s u _ le_rfl
  rw [List.drop_length] at e
  refine (congrFun e 0).trans ((folds_spread one V slow hc _ _).trans ?_)
  simp only [Fintype.sum_option, Option.elim, left_eq, bare]
/-- No weight is zero if no coin meets a node. -/
theorem lead_ne {z : ℕ → G.K c} (hz : ∀ i < (G.blocks one c).length, ¬ Meets (G.node c) (z i)) (t) : lead G one c z t ≠ 0 :=
  (isUnit_reach (V.nodes c) (fun b h => ((V.folds slow one c hc).2.1 b h).2.trans (by norm_num)) hz
    ((V.folds slow one c hc).2.2.2.2.2 t)).ne_zero
omit slow hc in
theorem lies_left (d : Dealt G) (s : G.Seen) (t : Product Γ.σ c) : Lies (G.ptsK c) Γ.f fun o => left c s (d.at o) t := by
  have w (c w) := lies_emb (lies_wire V d (Classical.arbitrary _) (Classical.arbitrary _) c w)
  cases c
  · refine Shares.const_mul _ ?_
    simp only [Seen.markPair]
    cases (mixed _)[t.2.val]?
    exacts [Shares.const .., w .two _]
  · rcases t with ⟨P, i⟩ | ⟨x, h⟩
    · exact Shares.sum univ fun (j : Fin (Γ.σ.count P)) _ => (w .short (.b (s.owner P) P j i)).const_mul (G.left (s.wt .short) ⟨P, j⟩)
    · exact (w .short _).const_mul _
  · exact t.elim
omit slow hc in
/-- A corrupt party has its hand from the named points and the known streams alone. -/
theorem hand_known {C : Finset G.H} (hC : C ⊆ G.plus.1) {j : G.H} (hj : j ∈ C) {d d' : Dealt G} (e : d.named = d'.named)
    (hid known : G.Streams) (g : G.Tag) : d.hand (hid.mix C known) g (some j) = d'.hand known g (some j) := by
  refine congrArg₂ Hand.mk (funext₂ fun c w => ?_) (funext fun y => Points.point_congr _ _ fun U hU => ?_)
  · exact (Points.fill_mem (V.zero c) _ _ (hC hj)).trans (e ▸ (Points.fill_mem (V.zero c) _ (d'.named · c w) (hC hj)).symm)
  · simp only [Streams.mix, if_neg (show U ≠ G.plus from fun h => hU (h ▸ hC hj))]
end Open
open Open

section Panels
variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (u : G.Sight) (P : Finset G.H) (a : Fin G.most) (c : Rg)
/-- The message of Open from `j` if the panel `P` sends: the weighted term and the signed pads inside the panel. -/
def opensFrom (j : G.H) : G.K c := (G.ptsK c).weight 0 P j * termAt A d t u a (.opened c) (some j) +
  ∑ l ∈ P.erase j, signed j l (t.pad (u.round + 1 : ℕ) u.g s(j, l) a (.opened c))
/-- The sum of the messages of the panel. -/
def opening : G.K c := ∑ j ∈ P, opensFrom A d t u P a c j
variable {t₀ u a c}
/-- **The rule.** All online parties send Open. -/
theorem open_senders (h : u.Holds t₀ a (.opened c)) : u.senders t₀ a (.opened c) = u.req.O := if_pos h
/-- With the online set as the panel, the message above is the message of the parties. -/
theorem opensFrom_online (h : u.Holds t₀ a (.opened c)) {j : G.H} (hj : j ∈ u.req.O) :
    opensFrom A d t u u.req.O a c j = (speech A t₀ d t u j).1 a (.opened c) := by
  simp only [speech, message, weighted, padding, open_senders h, if_pos hj, inter_univ]; rfl
theorem opening_online (h : u.Holds t₀ a (.opened c)) : opening A d t u u.req.O a c = heard A t₀ d t u a (.opened c) := by
  rw [heard, open_senders h]; exact sum_congr rfl fun _ hj => opensFrom_online A d t h hj
/-- The corrupt members of a panel compute their messages from the named points and the known streams. -/
theorem opensFrom_corrupt (V : G.Valid) {C : Finset G.H} (hC : C ⊆ G.plus.1) {j : G.H} (hj : j ∈ C) {d d' : Dealt G}
    (e : d.named = d'.named) (hid known : G.Streams) :
    opensFrom A d (hid.mix C known) u P a c j = opensFrom A d' known u P a c j := by
  simp only [opensFrom, termAt, hand_known V hC hj e]
  refine congrArg _ (sum_congr rfl fun l _ => ?_)
  simp only [Streams.mix, if_neg (show ¬ ∀ i ∈ s(j, l), i ∉ C from fun h => h j (Sym2.mem_mk_left ..) hj)]
end Panels

section Twice
variable (V : G.Valid) (slow : Γ.fast = false) {c : Rg} (hc : c ≠ .long) (A : Mat) {u u' : G.Sight} {P P' : Finset G.H}
  {a a' : Fin G.most}
/-- The weight of `x₀` in the opened value of a view. It reads the coins of the levels only. -/
def maskWeight (u : G.Sight) (a : ℕ) (c : Rg) : G.K c := lead G u.one c ((u.seen a).z c) none
/-- The weighted sum of the left factors of a view, on values. It reads no stream. -/
def leftSum (d : Dealt G) (u : G.Sight) (a : ℕ) (c : Rg) : G.K c := bare u.one c (u.seen a) (d.at none) ((u.seen a).z c)
/-- A combination of the left factors of two views, with weights that read the coins only. -/
def relation (d : Dealt G) (u u' : G.Sight) (a a' : ℕ) (c : Rg) : G.K c :=
  maskWeight u' a' c * leftSum d u a c - maskWeight u a c * leftSum d u' a' c
/-- What the coordinator computes from the openings of two panels. -/
def combined (A : Mat) (d : Dealt G) (t : G.Streams) (u u' : G.Sight) (P P' : Finset G.H) (a a' : Fin G.most) (c : Rg) : G.K c :=
  maskWeight u' a' c * opening A d t u P a c - maskWeight u a c * opening A d t u' P' a' c
/-- The view with the coins `z` at the levels of one attempt and ring. -/
def withCoins (u : G.Sight) (a : ℕ) (c : Rg) (z : ℕ → G.K c) : G.Sight :=
  { u with seen := update u.seen a { u.seen a with z := update (u.seen a).z c z } }
include V slow hc
/-- More than `f` senders open the value. -/
theorem opening_eq (d : Dealt G) (t : G.Streams) (l : Γ.f < #P) :
    opening A d t u P a c = maskWeight u a c * ∑ U, t.mask (u.seen a).tag U (.opened c) + leftSum d u a c := by
  have h : Lies (G.ptsK c) Γ.f (termAt A d t u a (.opened c)) := by
    simp only [Lies, termAt, term_eq _ V slow hc]
    exact ((lies_mask V d t _ (.opened c)).const_mul _).add (Shares.sum _ fun p _ => (lies_left V d _ p).const_mul _)
  simp only [opening, opensFrom, sum_add_distrib]
  rw [SeedEngine.Proof.Pad.sum_signed _ fun p => t.pad _ u.g p a (.opened c), add_zero, h.interpolate (Set.subset_univ _) l,
    termAt, term_eq _ V slow hc]
  rfl
/-- **Control.** Two views of one attempt, each opened by a panel of more than `f`, give a relation on the left factors. The
right side reads no stream. -/
theorem open_twice (d : Dealt G) (t : G.Streams) (l : Γ.f < #P) (l' : Γ.f < #P') (e : (u.seen a).tag = (u'.seen a').tag) :
    combined A d t u u' P P' a a' c = relation d u u' a a' c := by
  rw [combined, relation, opening_eq V slow hc A d t l, opening_eq V slow hc A d t l', e]; ring
/-- **Contrast.** One opening is uniform over the hidden streams, whatever the values are, if no coin meets a node. -/
theorem open_once (d : Dealt G) (C : Finset G.H) (known : G.Streams) (l : Γ.f < #P)
    (hz : ∀ i < (G.blocks u.one c).length, ¬ Meets (G.node c) ((u.seen a).z c i)) :
    (unif G.Streams).map (fun hid => opening A d (hid.mix C known) u P a c) = unif (G.K c) := by
  have w : maskWeight u a c ≠ 0 := lead_ne _ V slow hc hz none
  refine unif_of_shift _ (fun y => shift ⟨fun _ _ => Pi.single (.opened c) ((maskWeight u a c)⁻¹ * y), 0, 0, 0, 0⟩) fun y hid => ?_
  have e (x : G.One) : ∑ U, (Streams.mix C (shift ⟨fun _ _ => x, 0, 0, 0, 0⟩ hid) known).mask (u.seen a).tag U =
      ∑ U, (hid.mix C known).mask (u.seen a).tag U + x := by
    rw [← Fintype.sum_ite_eq' G.plus fun _ => x, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    simp only [Streams.mix]; split_ifs
    exacts [by rw [Fintype.sum_ite_eq']; rfl, (add_zero _).symm]
  rw [opening_eq V slow hc A d _ l, opening_eq V slow hc A d _ l, ← Finset.sum_apply, ← Finset.sum_apply, e, Pi.add_apply,
    Pi.single_eq_same, mul_add, mul_inv_cancel_left₀ w]
  ring
/-- **The relation tells values apart.** Let two lists of values differ in one left factor of the second view. Over uniform coins at
the levels of this view, the relation is the same on both lists with chance at most `7/k` for each level. -/
theorem open_twice_separates (d d' : Dealt G) (a a' : ℕ) (hz : ∀ i < (G.blocks u.one c).length, ¬ Meets (G.node c) ((u.seen a).z c i))
    {p : Product Γ.σ c} (ne : left c (u'.seen a') (d.at none) p ≠ left c (u'.seen a') (d'.at none) p) :
    mean (unif (Fin (G.blocks u'.one c).length → G.K c)) (fun z =>
      ind (relation d u (withCoins u' a' c (coins z)) a a' c = relation d' u (withCoins u' a' c (coins z)) a a' c)) ≤
      (G.blocks u'.one c).length * (7 / Fintype.card (G.K c)) := by
  have w : maskWeight u a c ≠ 0 := lead_ne _ V slow hc hz none
  let g : Option (Product Γ.σ c) → G.K c := fun t => t.elim (leftSum d u a c - leftSum d' u a c) fun t =>
    -maskWeight u a c * (left c (u'.seen a') (d.at none) t - left c (u'.seen a') (d'.at none) t)
  refine le_of_eq_of_le (mean_congr _ fun z _ => ind_congr ?_) (folds_rare (V.nodes c) _
    (fun b h => ((V.folds slow u'.one c hc).2.1 b h).2) (spread u'.one c g) ((V.folds slow u'.one c hc).2.2.2.2.2 (some p)) ?_)
  · have mw : maskWeight (withCoins u' a' c (coins z)) a' c = lead G u'.one c (coins z) none := by
      simp only [maskWeight, withCoins, update_self]; rfl
    have ls (d : Dealt G) : leftSum d (withCoins u' a' c (coins z)) a' c =
        ∑ t, lead G u'.one c (coins z) (some t) * left c (u'.seen a') (d.at none) t := by
      simp only [leftSum, withCoins, update_self]
      refine sum_congr rfl fun t _ => congrArg _ ?_
      cases c
      · rfl
      · rcases t with t | t <;> rfl
      · exact t.elim
    have e : ∑ t, lead G u'.one c (coins z) (some t) * g (some t) = -maskWeight u a c *
        (leftSum d (withCoins u' a' c (coins z)) a' c - leftSum d' (withCoins u' a' c (coins z)) a' c) := by
      rw [ls, ls, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun t _ => by simp only [g, Option.elim]; ring
    rw [folds_spread _ V slow hc, ← sub_eq_zero, Fintype.sum_option, e, relation, relation, mw]
    refine Eq.congr_left ?_
    simp only [g, Option.elim]; ring
  · rw [spread_lay _ V slow hc]
    exact mul_ne_zero (neg_ne_zero.2 w) (sub_ne_zero.2 ne)
/-- So the messages of two panels tell the two lists of values apart, whatever the streams are under each list. -/
theorem open_twice_shows (d d' : Dealt G) (t t' : G.Streams) (l : Γ.f < #P) (l' : Γ.f < #P') (e : (u.seen a).tag = (u'.seen a').tag)
    (hz : ∀ i < (G.blocks u.one c).length, ¬ Meets (G.node c) ((u.seen a).z c i))
    {p : Product Γ.σ c} (ne : left c (u'.seen a') (d.at none) p ≠ left c (u'.seen a') (d'.at none) p) :
    mean (unif (Fin (G.blocks u'.one c).length → G.K c)) (fun z => ind (combined A d t u (withCoins u' a' c (coins z)) P P' a a' c =
      combined A d' t' u (withCoins u' a' c (coins z)) P P' a a' c)) ≤ (G.blocks u'.one c).length * (7 / Fintype.card (G.K c)) := by
  have e' (z) : (u.seen a).tag = ((withCoins u' a' c z).seen a').tag := by simp only [withCoins, update_self, e]
  simp only [open_twice V slow hc A _ _ l l' (e' _)]
  exact open_twice_separates V slow hc d d' a a' hz ne
end Twice
/-- The left factor of a product of Shift is an entry of the vector `a`, which names the row of a near place. Two lists of values
that differ in this entry differ in the factor, unless its weight is zero. -/
theorem left_shift_ne (s : G.Seen) {d d' : Dealt G} {x : Seat Γ.σ} {h : Fin x.1.height} (w : G.weight .short (s.wt .short) (.shift x) ≠ 0)
    (ne : d.val .short (.a (s.owner x.1) x.1 x.2 h) ≠ d'.val .short (.a (s.owner x.1) x.1 x.2 h)) :
    left .short s (d.at none) (.inr ⟨x, h⟩) ≠ left .short s (d'.at none) (.inr ⟨x, h⟩) := fun e =>
  haveI : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
  ne (G.embP.injective (mul_left_cancel₀ w e))

/-! ## Online sets and panels -/

/-- **With the rule.** Two online sets of a profile with a varying online set share an honest party, which holds one view only. -/
theorem online_meet (v : Γ.Valid) (vary : Γ.fixed = false) {prep O O' C : Finset G.H} (m : #prep = Γ.M) (h : O ⊆ prep) (h' : O' ⊆ prep)
    (n : #O = Γ.T) (n' : #O' = Γ.T) (k : #C ≤ Γ.f) : ∃ j ∈ O ∩ O', j ∉ C := by
  have := v.meet.resolve_left (by simp [vary])
  have := card_union_add_card_inter O O'
  have := card_le_card (union_subset h h')
  exact not_subset.1 fun s => by have := card_le_card s; omega
/-- **Without it.** If `f` corrupt parties lie in two online sets, each set has a panel whose honest member lies outside the other. -/
theorem panels_apart {O O' C : Finset G.H} (ne : O ≠ O') (n : #O = #O') (h : C ⊆ O ∩ O') (k : #C = Γ.f) :
    ∃ P P', G.Panel O P ∧ G.Panel O' P' ∧ Disjoint (P \ C) O' ∧ Disjoint (P' \ C) O := by
  have one {O O' : Finset G.H} (ne : O ≠ O') (n : #O = #O') (h : C ⊆ O ∩ O') : ∃ P, G.Panel O P ∧ Disjoint (P \ C) O' := by
    obtain ⟨j, j₁, j₂⟩ := not_subset.1 fun s => ne (eq_of_subset_of_card_le s n.ge)
    refine ⟨insert j C, ⟨insert_subset j₁ (h.trans inter_subset_left), ?_⟩, disjoint_left.2 fun l hl => ?_⟩
    · rw [card_insert_of_notMem fun e => j₂ (mem_inter.1 (h e)).2]; omega
    · obtain rfl := (mem_insert.1 (mem_sdiff.1 hl).1).resolve_right (mem_sdiff.1 hl).2
      exact j₂
  obtain ⟨P, p⟩ := one ne n h
  obtain ⟨P', p'⟩ := one ne.symm n.symm (inter_comm O O' ▸ h)
  exact ⟨P, P', p.1, p'.1, p.2, p'.2⟩
/-- Four holders with three online and one corrupt meet the bound on online sets, and have two such sets. -/
theorem four_holders : 4 + 1 < 2 * 3 ∧ ∃ O O' C : Finset (Fin 4), O ≠ O' ∧ #O = 3 ∧ #O' = 3 ∧ C ⊆ O ∩ O' ∧ #C = 1 :=
  ⟨by decide, {0, 1, 2}, {0, 1, 3}, {0}, by decide⟩
end ExactSeeds.Shares.Witness
