import RangeKeys.Proof.ListsTable
/-! # The state below follows the true state -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {E : Fin G.f ↪ Party G} {w : ℕ} {L : Listing Y} {κ : Fin G.U} {l : Party G} {a : Rho × Mat}

theorem moved_place (π : Plan L.on) (u i) : (movedPlan L π).place u i = (L.perm (π.place u i).1, (π.place u i).2) := by
  cases u with
  | none => exact Prod.ext rfl (congrArg π.deal.key (L.perm.symm_apply_apply _))
  | some v => exact Prod.ext rfl (congrArg (π.deal.kept · _) (L.perm.symm_apply_apply _))
theorem moved_cm (d : Deal L.on) (i) : (movedDeal L d).cm (L.perm i) = d.cm i := by simp [movedDeal]
theorem moved_ok (d : Deal L.on) : (movedDeal L d).Ok ↔ d.Ok := by
  simp only [Deal.Ok, movedDeal, card_map, comp]
  exact and_congr Iff.rfl ⟨fun h i => by simpa using h (L.perm i), fun h i => h _⟩
theorem moved_spare (d : Deal L.on) (i b) : (movedDeal L d).Spare (L.perm i) b ↔ d.Spare i b := by simp [Deal.Spare, movedDeal]
theorem moved_plan_ok (π : Plan L.on) : (movedPlan L π).Ok ↔ π.Ok :=
  and_congr (forall_congr' fun i => mem_map' L.perm.toEmbedding) (forall_congr' fun _ =>
    ⟨fun ⟨k, e⟩ => ⟨k, L.perm.injective e⟩, fun ⟨k, e⟩ => ⟨k, congrArg L.perm e⟩⟩)
def movedReq (r : Request L.on) : Request (bare G) := ⟨r.msg, r.mu, r.sum⟩

theorem fit_bare (h : Y.Fit E w) : (bare G).Fit E 0 :=
  ⟨h.base.size, h.base.corrupt, fun _ _ _ _ e => e, trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
theorem mem_E (h : Y.Fit E w) (k) : E k ∈ G.C := by
  have : G.C = univ.map E := eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨k, rfl⟩ := h.base.corrupt j hj; exact mem_map_of_mem _ (mem_univ k)) (by simp [h.full])
  rw [this]; exact mem_map_of_mem _ (mem_univ k)
theorem filled_end (h : Y.Fit E w) (x : L.Filled l) : ∃ k, L.ends E k = l := by
  obtain ⟨k, e⟩ := h.base.corrupt _ x; exact ⟨k, by simp [e]⟩
theorem quorum_moves (h : Y.Fit E w) (hL : L.Sound) {p p' : Party G → Prop} (i : ∀ j, ¬ L.Filled j → p j → p' (L.perm j))
    (x : Quorum (G := L.on) p) : Quorum (G := bare G) p' := by
  have key : ∀ A B F : Finset (Party G), A ⊆ (B.map L.perm.symm.toEmbedding) ∪ (F \ L.bad) → L.bad ⊆ F → #F = G.f →
      G.N - G.f ≤ #A + #L.bad → G.N - G.f ≤ #B + #G.C := by
    intro A B F h1 h2 h3 h4
    have := (card_le_card h1).trans (card_union_le _ _)
    rw [card_map, card_sdiff_of_subset h2] at this
    have := card_le_card h2; have := h.full; omega
  refine key _ _ _ (fun j hj => ?_) (fun j hj => mem_filter.2 ⟨mem_univ _, turn_bad h hL j hj⟩) (card_filled h L) x
  simp only [mem_filter, mem_univ, true_and] at hj
  by_cases c : L.Filled j
  · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, c⟩, hj.1⟩)
  · exact mem_union_left _ (mem_map.2 ⟨L.perm j, mem_filter.2 ⟨mem_univ _, c, i j c hj.2⟩, by simp⟩)
theorem quorum_free (h : Y.Fit E w) (hL : L.Sound) {p : Party G → Prop} (x : Quorum (G := L.on) p) : ∃ j, ¬ L.Filled j ∧ p j := by
  have q := quorum_moves h hL (p' := fun j => p (L.perm.symm j)) (fun j _ y => by simpa using y) x
  obtain ⟨j, h1, h2, -⟩ := (fit_bare h).meet q q
  exact ⟨L.perm.symm j, by simpa [Listing.Filled] using h1, h2⟩
/-- The value at 0 comes back from the share at a place outside `E`, and a filled place needs no share. -/
theorem shift_eq (h : Y.Fit E w) {M : Type} [AddCommGroup M] [Module Fq M] {l' : Party G} (hl : l' ∉ G.C) (v : M) (u l) :
    shift L E l' (through E v u l') u l = through (L.ends E) v u l := by
  have ne : through E (1 : Fq) 0 l' ≠ 0 := by
    rw [through_eq, Fintype.sum_option]
    simp only [Option.elim, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, smul_eq_mul, mul_one, weightAt]
    refine prod_ne_zero_iff.2 fun o ho => div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 fun e => ?_)
    · cases o with
      | none => exact absurd rfl (ne_of_mem_erase ho)
      | some k => exact fun e => hl (pointOf_inj h.base.size.2 e ▸ mem_E h k)
    · exact ne_of_mem_erase ho (node_inj h.base.size.2 e).symm
  have e : through E v u l' - through E 0 u l' = through E (1 : Fq) 0 l' • v := by
    simp only [through_eq, Fintype.sum_option, Option.elim, Pi.zero_apply, smul_zero, sum_const_zero, add_zero, smul_eq_mul,
      mul_one, mul_zero, zero_add, add_sub_cancel_right]
  rw [shift, e, inv_smul_smul₀ ne]
theorem shift_filled (h : Y.Fit E w) {M : Type} [AddCommGroup M] [Module Fq M] (x : L.Filled l) (l' : Party G) (y v : M) (u) :
    shift L E l' y u l = through (L.ends E) v u l := by
  obtain ⟨k, rfl⟩ := filled_end h x
  rw [shift, through_at h.base.size.2, through_at h.base.size.2]

/-- The tables of the true run and of the run below. -/
structure Match (E : Fin G.f ↪ Party G) (L : Listing Y) (t : Book L.on) (b : Book (bare G)) : Prop where
  H : t.H = b.H
  cm : ∀ e op, t.cm e op = b.cm (label (G := G) L e) op
  x : ∀ e, ¬ L.Filled e.2.1 → (t.co e).x = (b.co (label (G := G) L e)).x
  op : ∀ e, ¬ L.Filled e.2.1 → (t.co e).op = (b.co (label (G := G) L e)).op
  share : ∀ e, ¬ L.Filled e.2.1 → ∀ l, (t.co e).share l = through (L.ends E) ((t.co e).op, modq (t.co e).x.1)
    (fun k => (b.co (label (G := G) L e)).share (E k)) l
structure Alike (L : Listing Y) (p : Process L.on) (p' : Process (bare G)) : Prop where
  got : ∀ i, p'.got (L.perm i) = p.got i
  deal : p'.deal = p.deal.map (movedDeal L)
  plan : p'.plan = p.plan.map (movedPlan L)
  t : p'.t = p.t
  known : p'.known = p.known
def muOf (H : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))
structure Sync (H : Bytes → Out) (a : Rho × Mat) (L : Listing Y) (κ : Fin G.U) (s : RangeKeys.State L.on)
    (c : RangeKeys.State (bare G)) : Prop where
  dealt : ∀ i, ¬ L.Filled i → (c.dealt κ (L.perm i) ↔ s.dealt κ i)
  proc : ∀ l, ¬ L.Filled l → Alike L (s.proc κ l) (c.proc κ (L.perm l))
  req : ∀ l, ¬ L.Filled l → ∀ v r', (c.proc κ (L.perm l)).req v = some r' → ∃ π r, s.HoldsRequest κ l π v r ∧ r' = movedReq r
  mu : ∀ l v r t, (s.proc κ l).req v = some r → (s.proc κ l).t = some t → r.mu = muOf H (PK.of a t) r.msg
variable {H : Bytes → Out} {s s' : RangeKeys.State L.on} {c c' : RangeKeys.State (bare G)}
theorem Sync.holdsDeal (h : Y.Fit E w) (hL : L.Sound) (y : Sync H a L κ s c) (hl : ¬ L.Filled l) {d} (x : s.HoldsDeal κ l d) :
    c.HoldsDeal κ (L.perm l) (movedDeal L d) :=
  ⟨by rw [(y.proc l hl).deal, x.1]; rfl, quorum_moves h hL (fun j hj e => by rw [(y.proc j hj).deal, e]; rfl) x.2⟩
theorem Sync.holdsPlan (h : Y.Fit E w) (hL : L.Sound) (y : Sync H a L κ s c) (hl : ¬ L.Filled l) {π} (x : s.HoldsPlan κ l π) :
    c.HoldsPlan κ (L.perm l) (movedPlan L π) :=
  ⟨by rw [(y.proc l hl).plan, x.1]; rfl, quorum_moves h hL (fun j hj e => by rw [(y.proc j hj).plan, e]; rfl) x.2⟩
/-- A step of both runs at a party that is not filled. -/
theorem Sync.both (y : Sync H a L κ s c) (hl : ¬ L.Filled l) (le : s.Le s') {p p'} (e1 : s'.proc = (s.put κ l p).proc)
    (e2 : s'.dealt = s.dealt) (e3 : c'.proc = (c.put κ (L.perm l) p').proc) (e4 : c'.dealt = c.dealt) (al : Alike L p p')
    (rq : p'.req = (c.proc κ (L.perm l)).req)
    (mu : ∀ v r t, p.req v = some r → p.t = some t → r.mu = muOf H (PK.of a t) r.msg) : Sync H a L κ s' c' := by
  refine ⟨fun i hi => by rw [e2, e4]; exact y.dealt i hi, fun j hj => ?_, fun j hj v r' e => ?_, fun j => ?_⟩
  · rw [e1, e3, put_proc, put_proc]
    by_cases b : j = l
    · subst b; simpa using al
    · simpa [b] using y.proc j hj
  · refine (y.req j hj v r' ?_).imp fun _ => Exists.imp fun _ x => ⟨le.holdsRequest x.1, x.2⟩
    rw [e3, put_proc] at e; split at e
    · rename_i b; rw [b.2, ← rq]; exact e
    · exact e
  · rw [e1, put_proc]; split; exacts [mu, y.mu j]
/-- A step of the true run alone, at a filled party or in its requests. -/
theorem Sync.left (y : Sync H a L κ s c) (le : s.Le s') {p} (e1 : s'.proc = (s.put κ l p).proc)
    (e2 : ∀ i, ¬ L.Filled i → (s'.dealt κ i ↔ s.dealt κ i)) (al : ¬ L.Filled l → Alike L p (c.proc κ (L.perm l)))
    (mu : ∀ v r t, p.req v = some r → p.t = some t → r.mu = muOf H (PK.of a t) r.msg) : Sync H a L κ s' c := by
  refine ⟨fun i hi => (y.dealt i hi).trans (e2 i hi).symm, fun j hj => ?_,
    fun j hj v r' e => (y.req j hj v r' e).imp fun _ => Exists.imp fun _ x => ⟨le.holdsRequest x.1, x.2⟩, fun j => ?_⟩
  · rw [e1, put_proc]; split
    · rename_i b; rw [b.2] at hj ⊢; exact al hj
    · exact y.proc j hj
  · rw [e1, put_proc]; split; exacts [mu, y.mu j]
theorem put_self (s : RangeKeys.State G) (κ l) : (s.put κ l (s.proc κ l)).proc = s.proc := by simp [State.put]
variable {t : Book L.on} {b : Book (bare G)}
theorem Match.seal (m : Match E L t b) (A : Mat) {e : Label G} (x : ¬ L.Filled e.2.1) : t.seal A e = b.seal A (label (G := G) L e) := by
  simp only [Book.seal, m.cm, m.x e x, m.op e x]; rfl
theorem Match.pads (m : Match E L t b) (A : Mat) (π : Plan L.on) (u ops) :
    eval (b.val A) (pads κ (movedPlan L π) u ops) = eval (t.val A) (pads κ π u ops) := by
  simp only [RangeKeys.pads, eval_bind, eval_each, eval_call, eval_pure, Book.val, moved_place, m.cm]
  simp only [movedPlan, moved_cm]; rfl
/-- The request of a party that echoed a held request is taken below. -/
theorem request_below (h : Y.Fit E w) (y : Sync b.H a L κ s c) (i : Inv a s) {j π v r r'} (hj : ¬ L.Filled j)
    (q : Quorum (G := L.on) (s.Echoed κ π v r)) (e : s.Echoed κ π v r j) (hr : (s.proc κ j).req v = some r') :
    let c' := (stepAt b a c κ (L.perm j) (.request v r'.msg r'.sum)).2
    Sync b.H a L κ s c' ∧ (c'.proc κ (L.perm j)).req v = some (movedReq r') := by
  have al := y.proc j hj
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ((i.proc κ j).req v (by simp [hr])).1
  have hv := (i.req_plan e.1 (v := v) (by simp [hr])).2
  have held : s.HoldsRequest κ j π v r' := by
    obtain ⟨h0, r'', h1, h2, h3⟩ := e
    obtain rfl : r'' = r' := Option.some.inj ((Option.mem_def.1 h1).symm.trans hr)
    exact ⟨h0, hr, q.mono fun _ _ ⟨k1, z, k2, k3, k4⟩ => ⟨k1, z, k2, k3.trans h2.symm, k4.trans h3.symm⟩⟩
  simp only [stepAt, act, al.plan, e.1, al.t, ht, Option.map_some]
  split
  · rename_i ok
    have mu : eval (b.val a.2) (digest needHash (PK.of a t) r'.msg) = r'.mu := by rw [y.mu j v r' t hr ht]; rfl
    simp only [eval_bind, eval_pure, mu, put_same, update_self]
    refine ⟨⟨y.dealt, fun k hk => ?_, fun k hk u z x => ?_, y.mu⟩, rfl⟩
    · rw [put_proc]; split
      · rename_i x; obtain rfl := L.perm.injective x.2
        exact ⟨al.got, al.deal, by rw [e.1]; rfl, ht.symm, al.known⟩
      · exact y.proc k hk
    · rw [put_proc] at x; split at x
      · rename_i o; obtain rfl := L.perm.injective o.2
        by_cases d : u = v
        · subst d; simp only [update_self, Option.some.injEq] at x; exact ⟨π, r', held, x.symm⟩
        · exact y.req k hk u z (by simpa only [update_of_ne d] using x)
      · exact y.req k hk u z x
  · rename_i no
    refine ⟨y, ?_⟩
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 fun x => no ⟨hv, x⟩
    obtain ⟨_, _, k1, rfl⟩ := y.req j hj v z hz
    rw [eval_pure, hz, Option.some.inj (k1.2.1.symm.trans hr)]
end RangeKeys.Lists
