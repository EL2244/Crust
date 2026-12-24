import Seed.Proof.SessionInv
import Seed.Proof.SessionTrueAlg
/-! # One record and true values -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

theorem Good.rank_held {π : Pr} (h : Good z σ π) {i x} (hx : (σ.mem π).held i = some x) : 3 ≤ (σ.mem π).rank := by
  by_contra a
  rw [h.held0 (not_le.1 a)] at hx
  cases hx
theorem held_mono (hi : Inv z σ) (h : σ.Le σ') {ρ : Pr} {i x} (hx : (σ.mem ρ).held i = some x) :
    (σ'.mem ρ).held i = some x := by rw [(h.mem ρ).held ((hi.good ρ).rank_held hx), hx]
theorem Fit.of_le (hi : Inv z σ) (h : σ.Le σ') (hf : Fit σ') : Fit σ := fun r i d => by
  obtain ⟨c, hc⟩ := hf r i d
  refine ⟨c, fun π y e hy => hc π y ?_ (held_mono hi h hy)⟩
  rw [(h.mem π).joins (le_trans (by omega) ((hi.good π).rank_held hy)), e]
/-- In a run with a process, exposed parties are corrupt. -/
theorem At.C_subset (hi : Inv z σ) {ρ : Pr} {j : F} (h : At σ ρ r j) : σ.C r ⊆ σ.corruptIn r.1 :=
  (exposedIn_mono hi.book.tail).trans (h.tail_subset hi)

/-- Lemma 3. -/
theorem one_record (hw : w.Ok N B ε η) (hi : Inv z σ) {π π' : Pr} (e : σ.run π = σ.run π')
    (hc : #(σ.C (σ.run π)) ≤ p.f (w.attempt π)) (h : 7 ≤ (σ.mem π).rank) (h' : 7 ≤ (σ.mem π').rank) :
    (σ.mem π).counted = (σ.mem π').counted ∧ (σ.mem π).files = (σ.mem π').files := by
  obtain ⟨J, h1, h2, h3⟩ := (hi.good π).echoes h
  obtain ⟨J', h1', h2', h3'⟩ := (hi.good π').echoes h'
  have ea : w.attempt π' = w.attempt π := (congrArg Prod.fst e).symm
  rw [← e] at h1' h3'
  rw [ea] at h2'
  have a1 : #(J ∪ J') ≤ #(p.committee (w.attempt π)) := card_le_card ((union_subset h1 h1').trans membersOf_subset)
  have a2 := card_union_add_card_inter J J'
  have a3 := (hw.quorum (w.attempt π)).2.1
  obtain ⟨j, hj, hn⟩ := exists_mem_notMem_of_card_lt_card (s := σ.C (σ.run π)) (t := J ∩ J') (by omega)
  obtain ⟨ρ, a⟩ := (h3 j (mem_inter.1 hj).1).resolve_left hn
  obtain ⟨ρ', a'⟩ := (h3' j (mem_inter.1 hj).2).resolve_left hn
  obtain rfl : ρ = ρ' := At.unique hi a.1 (e ▸ a'.1)
  exact ⟨a.2.2.1.symm.trans a'.2.2.1, a.2.2.2.symm.trans a'.2.2.2⟩
theorem record_eq (hw : w.Ok N B ε η) (hi : Inv z σ) {π : Pr} (hc : #(σ.C (σ.run π)) ≤ p.f (w.attempt π))
    (h : 7 ≤ (σ.mem π).rank) : σ.record (σ.run π) = some ((σ.mem π).counted, (σ.mem π).files) := by
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (hi.recorded π h)
  obtain ⟨π', e, h', rfl⟩ := hi.record _ D hD
  obtain ⟨a, b⟩ := one_record hw hi e.symm hc h h'
  rw [hD, a, b]
/-- The posts that a process counted beside at most f exposed parties are settled. -/
theorem settled_mem (hw : w.Ok N B ε η) (hi : Inv z σ) {π : Pr} (hr : σ.run π = r) (hc : #(σ.C r) ≤ p.f r.1)
    (h : 5 ≤ (σ.mem π).rank) (hD : (σ.mem π).counted = D.1) : Settled r σ D := by
  subst hr
  refine ⟨hD ▸ (hi.good π).dealers h, fun i d hd => ?_⟩
  obtain ⟨⟨o, ho⟩, J, -, h2, h3⟩ := (hi.good π).counted i d (hD ▸ hd)
  refine ⟨((hi.good π).held i d o ho).1, J \ σ.C (σ.run π), ?_, fun j hj =>
    (h3 j (mem_sdiff.1 hj).1).resolve_left (mem_sdiff.1 hj).2⟩
  have a1 := le_card_sdiff (σ.C (σ.run π)) J
  have a2 := (hw.quorum (w.attempt π)).1
  change _ ≤ p.f (w.attempt π) at hc
  change p.f (w.attempt π) + 1 ≤ _
  omega
theorem settled (hw : w.Ok N B ε η) (hi : Inv z σ) (hc : #(σ.C r) ≤ p.f r.1) (hD : σ.record r = some D) :
    Settled r σ D := by
  obtain ⟨π, e, h, rfl⟩ := hi.record r D hD
  exact settled_mem hw hi e hc (by omega) rfl
theorem Settled.mono (hi : Inv z σ) (h : σ.Le σ') (hs : Settled r σ D) : Settled r σ' D := by
  refine ⟨hs.1, fun i d hd => ?_⟩
  obtain ⟨a, J, h1, h2⟩ := hs.2 i d hd
  refine ⟨a, J, h1, fun j hj => ?_⟩
  obtain ⟨ρ, y, b, c⟩ := h2 j hj
  exact ⟨ρ, y, b.mono h, held_mono hi h c⟩

theorem poly_truth (i : F) : Poly (p.f r.1 + 1) (truth σ r D i) := by
  unfold truth
  cases D.1 i with
  | none => exact poly_zero
  | some d => exact ⟨family σ r i d, fun _ => rfl⟩
theorem poly_column (j : F) : Poly (p.f r.1 + 1) (column σ r D j) :=
  poly_through_of (y := fun i x => (truth σ r D i x).1) _ (fun i => poly_fst (poly_truth i)) j
/-- A point on which a process said good is true. -/
theorem truth_held (hf : Fit σ) {ρ : Pr} {i j : F} {d y} (h : At σ ρ r j)
    (hk : r.2 j = some (w.keys ρ) ∧ w.attempt ρ = r.1 ∧ j ∈ p.committee r.1) (hd : D.1 i = some d)
    (hy : (σ.mem ρ).held i = some (d, some y)) : truth σ r D i j = y := by
  rw [truth, hd, Option.map_some, Option.getD_some]
  exact family_at (hf r i d) hk.1 hk.2.2 h.1 h.2.1 hy
/-- True values stay. -/
theorem truth_stable (hi : Inv z σ) (h : σ.Le σ') (hf : Fit σ') (hs : Settled r σ D) :
    truth σ' r D = truth σ r D := funext fun i => by
  cases hd : D.1 i with
  | none => funext x; simp [truth, hd]
  | some d =>
    obtain ⟨-, J, h1, h2⟩ := hs.2 i d hd
    refine poly_ext (poly_truth i) (poly_truth i) h1 fun j hj => ?_
    obtain ⟨ρ, y, a, b⟩ := h2 j hj
    rw [truth_held hf (a.mono h) (a.joins hi) hd (held_mono hi h b), truth_held (hf.of_le hi h) a (a.joins hi) hd b]
theorem column_stable (hi : Inv z σ) (h : σ.Le σ') (hf : Fit σ') (hs : Settled r σ D) :
    column σ' r D = column σ r D := by unfold column; rw [truth_stable hi h hf hs]
theorem value_stable (hi : Inv z σ) (h : σ.Le σ') (hf : Fit σ') (hs : Settled r σ D) :
    value σ' r D = value σ r D := by unfold value; rw [column_stable hi h hf hs]
theorem trueTable_stable (hi : Inv z σ) (h : σ.Le σ') (hf : Fit σ') (hs : Settled r σ D) :
    trueTable σ' r D = trueTable σ r D := by
  unfold trueTable
  rw [value_stable hi h hf hs, column_stable hi h hf hs, truth_stable hi h hf hs]
theorem At.live (hi : Inv z σ) {ρ : Pr} {j : F} (h : At σ ρ r j) : w.Live r j :=
  h.1 ▸ h.2.1 ▸ ((hi.good ρ).joins h.2.2).2.1
/-- A point held under an honest post is the dealer's. -/
theorem held_honest (hw : w.Ok N B ε η) (hi : Inv z σ) {ρ : Pr} {i j : F} {y} (h : At σ ρ r j)
    (hy : (σ.mem ρ).held i = some (hdealing z r i, some y)) : y = (hshare z r i j).1 := by
  have hl := h.live hi
  have hj := (h.joins hi).1
  obtain ⟨rfl, rfl, -⟩ := h
  obtain ⟨a1, -, a3, a4⟩ := (hi.good ρ).held _ _ _ hy
  by_cases e : i = w.point ρ
  · exact e ▸ Option.some.inj (a3 e).2
  · exact Option.some.inj ((a4 e y rfl).symm.trans
      (accepted_honest hw ⟨a1, hl.2⟩ (mem_erase.2 ⟨Ne.symm e, hl.1⟩) rfl rfl hj))
/-- The true family of an honest post is the dealer's. -/
theorem truth_honest (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) (hs : Settled r σ D) {i : F}
    (hd : D.1 i = some (hdealing z r i)) (x : F) : truth σ r D i x = (hshare z r i x).1 := by
  obtain ⟨a, J, h1, h2⟩ := hs.2 i _ hd
  obtain ⟨j, hj⟩ := card_pos.1 ((Nat.succ_pos _).trans_le h1)
  obtain ⟨ρ, -, b, -⟩ := h2 j hj
  refine congrFun (poly_ext (poly_truth i) (poly_fst (poly_hshare hw ⟨a, (b.live hi).2⟩)) h1 fun j hj => ?_) x
  obtain ⟨ρ, y, b, c⟩ := h2 j hj
  rw [truth_held hf b (b.joins hi) hd c, held_honest hw hi b c]

/-! ## What a process with all its points computes is true -/
section Whole
variable {ρ π : Pr} {h : F}
theorem At.attempt (a : At σ ρ r h) : w.attempt ρ = r.1 := congrArg Prod.fst a.1
theorem dealers_eq (hr : σ.run ρ = r) (hD : (σ.mem ρ).counted = D.1) :
    dealers (w.env z ρ) (σ.mem ρ) = dom (p := p) r.1 D.1 := hr ▸ hD ▸ rfl
theorem missing_eq (hr : σ.run ρ = r) (hD : (σ.mem ρ).counted = D.1) :
    missing (w.env z ρ) (σ.mem ρ) = p.committee r.1 \ dom (p := p) r.1 D.1 := hr ▸ hD ▸ rfl
theorem share_true (hi : Inv z σ) (hf : Fit σ) (a : At σ ρ r h) (hD : (σ.mem ρ).counted = D.1)
    (hW : Whole (w.env z ρ) (σ.mem ρ)) {i : F} (hm : i ∈ dom (p := p) r.1 D.1) :
    (share (σ.mem ρ) i).getD 0 = truth σ r D i h := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hm).2
  obtain ⟨⟨o, ho⟩, -⟩ := (hi.good ρ).counted i d (hD ▸ hd)
  have := hW i (dealers_eq (z := z) a.1 hD ▸ hm)
  rw [share, ho, Option.bind_some] at this ⊢
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 this
  exact (truth_held hf a (a.joins hi) hd ho).symm
theorem column_true (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) (a : At σ ρ r h) (hD : (σ.mem ρ).counted = D.1)
    (hW : Whole (w.env z ρ) (σ.mem ρ)) (hT : p.T r.1 ≤ #(dom (p := p) r.1 D.1)) (j : F) :
    Session.column w.plan (w.env z ρ) (σ.mem ρ) j = column σ r D j h := by
  have e : (w.env z ρ).s = r.1 := a.attempt
  rw [Session.column, dealers_eq a.1 hD, e]
  exact through_congr (fun i hm => by rw [share_true hi hf a hD hW ((hw.low _ _ hT).1 hm)]) j
/-- A decoded polynomial is the one on which all peers lie. -/
theorem Decoded.eq {W g : F → F} {Q : Pr → F → Prop} (hd : Decoded σ π W Q) (hr : σ.run π = r)
    (hc : #(σ.C r) ≤ p.f r.1) (hg : Poly (p.f r.1 + 1) g) (hQ : ∀ ρ h a, Peer σ π ρ h → Q ρ a → a = g h) : W = g := by
  subst hr
  obtain ⟨h1, J, h2, h3⟩ := hd
  refine poly_ext h1 hg (J := J \ σ.C (σ.run π)) ?_ fun j hj => ?_
  · have := le_card_sdiff (σ.C (σ.run π)) J
    change _ ≤ p.f (w.attempt π) at hc
    omega
  · obtain ⟨ρ, a, b⟩ := (h3 j (mem_sdiff.1 hj).1).resolve_left (mem_sdiff.1 hj).2
    exact hQ ρ j _ a b
theorem coin_mem (hi : Inv z σ) (hf : Fit σ) (hr : σ.run π = r) (hc : #(σ.C r) ≤ p.f r.1)
    (hD : (σ.mem π).counted = D.1) {g : p.Coin} (hg : (σ.mem π).coin = some g) : g = (trueTable σ r D).coin := by
  funext l
  obtain ⟨W, e, hd⟩ := (hi.good π).coin g hg l
  rw [e, hd.eq hr hc (g := fun x => (∑ i ∈ dom (p := p) r.1 D.1, (truth σ r D i x).2) l)
    (poly_apply (Poly.sum _ fun i _ => poly_snd (poly_truth i)) l) fun ρ h a b c => ?_]
  · rfl
  · have b1 := hr ▸ b.1
    have b2 := b.2.2.1.trans hD
    rw [← c.2.1, coinPoint, dealers_eq b1.1 b2]
    exact congrFun (sum_congr rfl fun i hm => by rw [share_true hi hf b1 b2 c.1 hm]) l
theorem shown_mem (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) (hr : σ.run π = r) (hc : #(σ.C r) ≤ p.f r.1)
    (hD : (σ.mem π).counted = D.1) (h9 : 9 ≤ (σ.mem π).rank) (x : F) (y : V × F × Fin p.w) :
    (σ.mem π).shown x y = if y.2.1 ∈ p.committee r.1 \ dom (p := p) r.1 D.1 then
      tag (trueTable σ r D).coin (column σ r D y.2.1 x y.1) y.2.2 else 0 := by
  have hT := (settled_mem hw hi hr hc (by omega) hD).1
  have hs := (hi.good π).shown h9
  rw [missing_eq hr hD] at hs
  split_ifs at hs with e
  · rw [hs, e, if_neg (notMem_empty _)]
    rfl
  refine congrFun ((hs y).eq hr hc (g := fun x => if y.2.1 ∈ p.committee r.1 \ dom (p := p) r.1 D.1 then
    tag (trueTable σ r D).coin (column σ r D y.2.1 x y.1) y.2.2 else 0) ?_ fun ρ h a b c => ?_) x
  · split_ifs
    · exact poly_apply (poly_tag _ (poly_apply (poly_column _) _)) _
    · exact poly_zero
  · have b1 := hr ▸ b.1
    have b2 := b.2.2.1.trans hD
    obtain ⟨c1, g, c2, rfl⟩ := c
    rw [shownOf, missing_eq b1.1 b2, column_true hw hi hf b1 b2 c1 hT, ← coin_mem hi hf b1.1 hc b2 c2]

variable (σ r D) in
/-- The points at x of the true sharings of the dealers' entries. -/
def trueEntries (x : F) : Entries p := fun v j => if j ∈ dom (p := p) r.1 D.1 then
  ((column σ r D j x v - (truth σ r D j x).1 v).1, tag (trueTable σ r D).coin ((truth σ r D j x).1 v)) else 0
theorem poly_trueEntries : Poly (p.f r.1 + 1) (trueEntries σ r D) := by
  refine poly_pi fun v => poly_pi fun j => ?_
  unfold trueEntries
  split_ifs
  · have := poly_apply (poly_fst (poly_truth (σ := σ) (r := r) (D := D) j)) v
    exact poly_prod (poly_fst ((poly_apply (poly_column j) v).sub this)) (poly_tag _ this)
  · exact poly_zero
theorem entries_true (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) (a : At σ ρ r h) (hD : (σ.mem ρ).counted = D.1)
    (hW : Whole (w.env z ρ) (σ.mem ρ)) (hT : p.T r.1 ≤ #(dom (p := p) r.1 D.1)) :
    entries w.plan (w.env z ρ) (σ.mem ρ) (trueTable σ r D).coin = trueEntries σ r D h := by
  funext v j
  rw [entries, trueEntries, dealers_eq a.1 hD]
  split_ifs with hm
  · rw [column_true hw hi hf a hD hW hT, share_true hi hf a hD hW hm]
  · rfl
variable (σ r D) in
/-- The true slice for the reader j at the point x. -/
def trueSlice (j x : F) : Col → F := ∑ l, (Dealing.basis (p.f r.1) l).eval j •
  w.base.flat r.1 (dom (p := p) r.1 D.1) (trueEntries σ r D x) l
theorem gather_true (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) (a : At σ π r h) (hc : #(σ.C r) ≤ p.f r.1)
    (hD : (σ.mem π).counted = D.1) {c y} (hl : (π, c, .gather (some y)) ∈ σ.log) : y = trueSlice σ r D h 0 := by
  obtain ⟨h9, -, hy⟩ := hi.log _ _ _ hl
  have hT := (settled_mem hw hi a.1 hc (by omega) hD).1
  funext col
  obtain ⟨W, e, hd⟩ := hy y rfl col
  rw [e, hd.eq a.1 hc (g := fun x => trueSlice σ r D h x col) (poly_apply (Poly.sum _ fun l _ =>
    (poly_apply (poly_trueEntries.map (w.base.flat r.1 _)) l).smul _) col) fun ρ j _ b c => ?_]
  have b1 := a.1 ▸ b.1
  have b2 := b.2.2.1.trans hD
  obtain ⟨c1, g, sl, c2, c3, rfl⟩ := c
  obtain rfl := coin_mem hi hf b1.1 hc b2 c2
  rw [slices, entries_true hw hi hf b1 b2 c1 hT, dealers_eq b1.1 b2, a.2.1] at c3
  obtain ⟨-, c3⟩ := Option.ite_none_right_eq_some.1 c3
  obtain ⟨rfl, -⟩ := b1
  rw [← Option.some.inj c3]
  rfl
end Whole

/-- Lemma 4 for the coin and for the table. -/
theorem coin_true (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) {π : Pr} (hc : #(σ.C (σ.run π)) ≤ p.f (w.attempt π))
    {g : p.Coin} (hg : (σ.mem π).coin = some g) (hD : σ.record (σ.run π) = some D) :
    g = (trueTable σ (σ.run π) D).coin := by
  have h8 := (hi.good π).coin0.1 (by simp [hg])
  obtain rfl := Option.some.inj (hD.symm.trans (record_eq hw hi hc (by omega)))
  exact coin_mem hi hf rfl hc rfl hg
theorem table_true (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) {π : Pr} (hc : #(σ.C (σ.run π)) ≤ p.f (w.attempt π))
    {t : w.τ.Root} (ht : (σ.mem π).table = some t) :
    ∃ D, σ.record (σ.run π) = some D ∧ t = trueTable σ (σ.run π) D := by
  have h10 := (hi.good π).table0.1 (by simp [ht])
  refine ⟨_, record_eq hw hi hc (by omega), ?_⟩
  set D : w.Record := ((σ.mem π).counted, (σ.mem π).files)
  have hD : (σ.mem π).counted = D.1 := rfl
  have hT := (settled_mem hw hi rfl hc (by omega) hD).1
  obtain ⟨g, W, hg, rfl, hW⟩ := (hi.good π).table t ht
  obtain rfl := coin_mem hi hf rfl hc hD hg
  have e1 : ∀ x, W x = trueSlice σ (σ.run π) D x 0 := fun x => funext fun col => by
    refine congrFun ((hW col).eq rfl hc (g := fun x => trueSlice σ (σ.run π) D x 0 col)
      (poly_apply (Poly.sum _ fun l _ => poly_eval (natDegree_basis _ l) _) col) fun ρ h a b c => ?_) x
    obtain ⟨c, y, c1, rfl⟩ := c
    rw [gather_true hw hi hf b.1 hc (b.2.2.1.trans hD) c1]
  have e2 : w.base.unflat (w.attempt π) (dealers (w.env z π) (σ.mem π)) (fun l => W (-((l.val : F) + 1))) =
      trueEntries σ (σ.run π) D 0 := by
    refine Eq.trans (congrArg _ (funext fun l => (e1 _).trans (sum_basis (hw.slots _) _ l)))
      (hw.flat _ _ (filter_subset _ _) _ (fun v j hj => if_neg hj) fun v j hj => ?_)
    have hj' : j ∈ w.base.low (p.T (σ.run π).1) (dom (p := p) (σ.run π).1 D.1) := hj
    rw [trueEntries, if_pos ((hw.low _ _ hT).1 hj), column, through_node hj', sub_self]
    rfl
  rw [e2]
  unfold tableOf trueTable
  dsimp only
  congr 1
  funext v j h
  split_ifs with h0 h1 h2
  · exact if_pos h1
  · exact if_neg h1
  · congr 2
    exact funext fun l => (shown_mem hw hi hf rfl hc hD (by omega) h (v, j, l)).trans (if_pos h2)
  · congr 2
    exact funext fun l => (shown_mem hw hi hf rfl hc hD (by omega) h (v, j, l)).trans (if_neg h2)
/-- Outside Split, a table that became final beside at most f corrupt parties is the true table of a settled record,
which was set while at most f parties were exposed. -/
theorem fixed_true (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) {t : w.τ.Root}
    (h : (t, true) ∈ (after rule z xs).fixed) : ∃ D ys, ys <:+ xs ∧ (after rule z ys).record t.run = some D ∧
      #((after rule z ys).C t.run) ≤ p.f t.run.1 ∧ Settled t.run (after rule z ys) D ∧
      t = trueTable (after rule z xs) t.run D := by
  obtain ⟨ys, h1, h2, ρ, h3, h4⟩ := fixed_origin hw h
  have hi : Inv z (after rule z ys) := inv_after hw
  have h10 := (hi.good ρ).table0.1 (by simp [h4])
  have a : At (after rule z ys) ρ ((after rule z ys).run ρ) (w.point ρ) := ⟨rfl, rfl, by omega⟩
  rw [← h3] at h2
  have hc := (card_le_card (a.C_subset hi)).trans h2
  obtain ⟨D, hD, e⟩ := table_true hw hi (hf.of_le hi (le_after h1)) hc h4
  have er : t.run = (after rule z ys).run ρ := congrArg Table.run e
  rw [er]
  have hs := settled hw hi hc hD
  exact ⟨D, ys, h1, hD, hc, hs, e.trans (trueTable_stable hi (le_after h1) hf hs).symm⟩
theorem not_twoRecords (hw : w.Ok N B ε η) : ¬ TwoRecords (after rule z xs) := by
  rintro ⟨π, π', h1, h2, h3, h4, h5, h6⟩
  have hi : Inv z (after rule z xs) := inv_after hw
  obtain ⟨a, b⟩ := one_record hw hi (Prod.ext h1 h2) h3 ((hi.good π).passed.1 h4) ((hi.good π').passed.1 h5)
  exact h6 (Prod.ext a b)
theorem not_falseTable (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) : ¬ FalseTable (after rule z xs) := by
  rintro ⟨t, h, hn⟩
  obtain ⟨D, ys, h1, h2, -, -, h3⟩ := fixed_true hw hf h
  exact hn ⟨D, (le_after h1).record _ _ h2, h3⟩

/-- Under the true table an uncorrupted party's field passes and gives its point. -/
theorem field_true (hw : w.Ok N B ε η) (hi : Inv z σ) (hf : Fit σ) (hc : #(σ.C r) ≤ p.f r.1)
    (hD : σ.record r = some D) (v : V) {j : F} (hj : j ∈ p.committee r.1) (hn : p.party r.1 j ∉ σ.book.corrupt) :
    ∃ J, Table.Passes (τ := w.τ) (trueTable σ r D) z.pad v j J
        (fun h => derived z r v j h ((trueTable σ r D).capsule j h)) ∧
      Table.read (τ := w.τ) (trueTable σ r D) z.pad v j J
        (fun h => derived z r v j h ((trueTable σ r D).capsule j h)) = value σ r D v j := by
  have hs := settled hw hi hc hD
  obtain ⟨π, hr, h7, eD⟩ := hi.record r D hD
  have e1 : (σ.mem π).counted = D.1 := eD ▸ rfl
  have e2 : (σ.mem π).files = D.2 := eD ▸ rfl
  have a : At σ π r (w.point π) := ⟨hr, rfl, by omega⟩
  by_cases hm : j ∈ dom (p := p) r.1 D.1
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hm).2
    obtain ⟨⟨o, ho⟩, -⟩ := (hi.good π).counted j d (e1 ▸ hd)
    obtain rfl : d = hdealing z r j := hr ▸ ((hi.good π).held j d o ho).2.1.resolve_left
      fun b => hn (mem_filter.1 (a.C_subset hi (hr ▸ b))).2
    have e3 : (truth σ r D j 0).1 = truePairs z r j 0 := by rw [truth_honest hw hi hf hs hd, hshare_zero]
    have e4 : z.pad r v j 0 (derived z r v j 0 ((trueTable σ r D).capsule j 0)) = truePairs z r j 0 v := by
      simp only [derived, truePairs, trueKey, secret, if_true]
    have e5 : (trueTable σ r D).entry v j 0 = (value σ r D v j - (truePairs z r j 0 v).1,
        tag (trueTable σ r D).coin (truePairs z r j 0 v)) := by
      rw [← e3]
      exact (if_pos rfl).trans (if_pos hm)
    refine ⟨{0}, ⟨(if_pos hm).ge, (card_singleton _).trans (if_pos hm).symm, fun h hh => ?_⟩, ?_⟩
    · obtain rfl := mem_singleton.1 hh
      rw [e5]
      exact congrArg _ e4
    · rw [Table.read, through_singleton, e5]
      exact (congrArg (·.1 + _) e4).trans (add_sub_cancel _ _)
  · have hj' : j ∈ p.committee r.1 \ dom (p := p) r.1 D.1 := mem_sdiff.2 ⟨hj, hm⟩
    have hl := (hi.good π).listed (by omega) (missing_eq (z := z) hr e1 ▸ ne_empty_of_mem hj')
    rw [a.attempt, e2] at hl
    have := le_card_sdiff (σ.C r) (dom (p := p) r.1 D.2)
    obtain ⟨J, J1, J2⟩ := exists_subset_card_eq (s := dom (p := p) r.1 D.2 \ σ.C r) (n := p.f r.1 + 1) (by omega)
    have key : ∀ h ∈ J, z.pad r v j h (derived z r v j h ((trueTable σ r D).capsule j h)) = truePairs z r j h v ∧
        (trueTable σ r D).entry v j h = ((column σ r D j h v - truePairs z r j h v).1,
          tag (trueTable σ r D).coin (truePairs z r j h v)) := fun h hh => by
      obtain ⟨b1, b2⟩ := mem_sdiff.1 (J1 hh)
      have h0 : h ≠ 0 := fun e => hw.zero _ (e ▸ (mem_dom.1 b1).1)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_dom.1 b1).2
      obtain ⟨-, -, c1, c2⟩ := (hi.good π).files h y (e2 ▸ hy)
      rw [hr] at c2
      obtain ⟨ρ, d1, -, d3, rfl⟩ := c2.resolve_left b2
      have d4 := d3.trans e1
      rw [missing_eq hr e1] at c1
      have d5 : (fileOf w.plan (w.env z ρ) (σ.mem ρ) j).isSome := (mem_dom.1 (c1.ge hj')).2
      have d6 : j ∈ missing (w.env z ρ) (σ.mem ρ) ∧ Whole (w.env z ρ) (σ.mem ρ) := by
        by_contra b
        simp only [fileOf, if_neg b] at d5
        cases d5
      have d7 : fileOf w.plan (w.env z ρ) (σ.mem ρ) j =
          some ((w.filed r h j).1, column σ r D j h - truePairs z r j h) := by
        simp only [fileOf, if_pos d6, column_true hw hi hf d1 d4 d6.2 hs.1]
        obtain ⟨rfl, rfl, -⟩ := d1
        exact congrArg (fun a => some (_, _ - a)) (pairs_file ρ _ h0 j)
      constructor
      · simp only [derived, trueTable, hy, Option.bind_some, d7, Option.map_some, Option.getD_some, if_neg h0,
          truePairs, trueKey, secret, (hw.exact r h j).2]
      · refine (if_neg h0).trans ?_
        simp only [hy, Option.bind_some, d7, Option.map_some, Option.getD_some, if_pos hj', Pi.sub_apply, tag_sub,
          sub_sub_cancel]
        rfl
    refine ⟨J, ⟨(J1.trans sdiff_subset).trans (if_neg hm).ge, J2.trans (if_neg hm).symm, fun h hh => ?_⟩, ?_⟩
    · rw [(key h hh).2]
      exact congrArg _ (key h hh).1
    · refine (through_congr (y' := fun h => (column σ r D j h v).1) (fun h hh => ?_) 0).trans
        (through_poly (poly_fst (poly_apply (poly_column j) v)) J2.ge 0)
      rw [(key h hh).2]
      exact (congrArg (·.1 + _) (key h hh).1).trans (add_sub_cancel _ _)
theorem not_falseCarry (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) : ¬ FalseCarry z (after rule z xs) := by
  rintro ⟨π, y, h, hc, hn⟩
  have hi : Inv z (after rule z xs) := inv_after hw
  obtain ⟨h1, h⟩ := Option.ite_none_right_eq_some.1 h
  have h7 := (hi.good π).passed.1 h1.1
  refine hn ⟨_, record_eq hw hi hc h7, fun v => ?_⟩
  rw [← Option.some.inj h]
  exact congrArg (fun c : Pairs p => (c v).1.2)
    (column_true (D := (((after rule z xs).mem π).counted, ((after rule z xs).mem π).files)) hw hi hf
      ⟨rfl, rfl, by omega⟩ rfl h1.2 ((hi.good π).dealers (by omega)) 0)
theorem not_noField (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) : ¬ NoField z (after rule z xs) := by
  rintro ⟨t, h, v, j, hj, hn, hno⟩
  obtain ⟨D, ys, h1, h2, h3, h4, h5⟩ := fixed_true hw hf h
  have hi : Inv z (after rule z ys) := inv_after hw
  have hl := le_after (rule := rule) (z := z) h1
  have es : t.s = t.run.1 := congrArg Table.s h5
  rw [es] at hj hn
  obtain ⟨J, a⟩ := field_true hw hi (hf.of_le hi hl) h3 h2 v hj fun b => hn (hl.corrupt b)
  rw [← trueTable_stable hi hl hf h4, ← value_stable hi hl hf h4, ← h5] at a
  exact hno ⟨D, hl.record _ _ h2, J, a⟩
theorem not_bent (hf : Fit σ) : ¬ Bent σ := by
  rintro ⟨r, i, d, hn⟩
  obtain ⟨c, hc⟩ := hf r i d
  refine hn ⟨c, fun j y h => ?_⟩
  obtain ⟨π, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h1, h3⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨⟨d', o⟩, h2, h4⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨rfl, rfl⟩ := Option.ite_none_right_eq_some.1 h4
  exact h1.2 ▸ hc π y h1.1 h2
/-- A process that passed with all its points keeps its tails, then and later. -/
theorem kept_of (hi : Inv z σ) (hi' : Inv z σ') (hl : σ.Le σ') {ρ : Pr} {j : F} (a : At σ ρ r j)
    (h7 : 7 ≤ (σ.mem ρ).rank) (hW : Whole (w.env z ρ) (σ.mem ρ)) : (kept z σ' r j).isSome := by
  have a' := a.mono hl
  unfold kept
  rw [(a.joins hi).1]
  change (ite _ _ _ : Option _).isSome
  rw [if_pos ⟨a'.1, a'.2.1⟩, carry, if_pos ⟨(hi'.good ρ).passed.2 (h7.trans (hl.mem ρ).rank),
    (whole_eq (ρ := ρ) hl (by omega)).mpr hW⟩]
  rfl
theorem not_few (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) : ¬ Few z (after rule z xs) := by
  rintro ⟨h0, t, h, hn⟩
  obtain ⟨ys, h1, h2, ρ, h3, h4⟩ := fixed_origin hw h
  have hi : Inv z (after rule z ys) := inv_after hw
  have h10 := (hi.good ρ).table0.1 (by simp [h4])
  have a : At (after rule z ys) ρ ((after rule z ys).run ρ) (w.point ρ) := ⟨rfl, rfl, by omega⟩
  rw [← h3] at h2 hn
  have hc := (card_le_card (a.C_subset hi)).trans h2
  obtain ⟨D, -, e⟩ := table_true hw hi (hf.of_le hi (le_after h1)) hc h4
  rw [show t.run = (after rule z ys).run ρ from congrArg Table.run e] at hn
  obtain ⟨g, -, hg, -⟩ := (hi.good ρ).table t h4
  obtain ⟨W, -, -, J, j1, j2⟩ := (hi.good ρ).coin g hg ⟨0, h0⟩
  have := le_card_sdiff ((after rule z ys).C ((after rule z ys).run ρ)) J
  have := card_le_card (s := J \ (after rule z ys).C ((after rule z ys).run ρ)) (t := {j ∈ p.committee (w.attempt ρ) |
      (kept z (after rule z xs) ((after rule z ys).run ρ) j).isSome}) fun j hj => by
    obtain ⟨π, b, c⟩ := (j2 j (mem_sdiff.1 hj).1).resolve_left (mem_sdiff.1 hj).2
    exact mem_filter.2 ⟨(b.1.joins hi).2.2, kept_of hi (inv_after hw) (le_after h1) b.1 c.2.2 c.1⟩
  omega
end Seed.Session.Frame
