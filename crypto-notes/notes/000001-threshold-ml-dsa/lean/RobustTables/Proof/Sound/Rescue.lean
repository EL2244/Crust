import RobustTables.Proof.Sound.RescueShow
import Common.Tools.Ring
import Common.Tools.RingSlots

/-! # Progress: (Z1) and (Z2) -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
namespace Rescue
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z}
  {v : View p} {chals : List Chal} {i : Fin 16} {k : p.Party → X.R.K} {S : Finset p.Party}

/-- What a round of showings leaves. -/
structure After (g : X.Fixed) (l : Listing p) (u u' : Both' Z) : Prop where
  beside : Beside Z l u u'
  near : Near u.2.2.1 u'.2.2.1
theorem After.trans {l : Listing p} {u'' : Both' Z} (h : After g l u u') (h' : After g l u' u'') : After g l u u'' :=
  ⟨h.beside.trans h'.beside, h.near.trans h'.near⟩
theorem After.quiet (h : Quiet g Z u u') (l : Listing p) : After g l u u' := ⟨h.beside l, h.held ▸ .refl _⟩
theorem After.nonces {l : Listing p} (h : After g l u u') : u'.2.2.2.nonces = u.2.2.2.nonces := by
  obtain ⟨T, e, -⟩ := h.beside.vault; rw [e]
theorem After.placesAt {l : Listing p} (h : After g l u u') (v i c j) :
    placesAt C' key u'.2.2.1.desk u'.2.2.2 v i c j = placesAt C' key u.2.2.1.desk u.2.2.2 v i c j := by
  rw [h.near.placesAt]; simp only [Firm.placesAt, h.nonces]

theorem runs_lanes {s : Salt} {a : p.Party → Option (Fin (p.T - p.f) → X.F)} (hS : Showing C C' g v chals i k S u.2.2.1) (hd : done v ≤ chals.length)
    (hb : bodyView v i = v) (h : Runs C C' Q key g Z (order (.round S (.lanes v.list.coin i k s))) u a u') :
    After g v.list u u' ∧ ∀ j ∈ S \ C, let y := laneSums (g.late (.lanes v i s)) (placesAt C' key u.2.2.1.desk u.2.2.2 v i (chals.getD i 0) j)
      a j = some y ∧ .lanes v i (chals.getD i 0) s y ∈ u'.2.2.1.told j ∧
      (OpenAt v chals u.2.2.1.desk.book j → FreeAt v.list i chals.length u'.2.2.1.desk.book j) := by
  obtain ⟨N, F, W, V⟩ := u
  obtain ⟨b, s₁, h1, h2, h3⟩ := runs_round (fun _ e => by cases e) h
  obtain ⟨W', rfl, n, h4⟩ := plays_showing hS hd (mv := fun j => play (.late (.lanes j v.list.coin i (k j) s)))
    (y := fun j => laneSums (g.late (.lanes v i s)) (placesAt C' key W.desk V v i (chals.getD i 0) j))
    (f := fun j o W => do
      let v := bodyView o.view i; let c := o.chals.getD i 0
      let y := laneSums (← asked (.lanes v i s)) (placesAt C' key W.desk V v i c j)
      pure (y, { W with told := update W.told j (insert (.lanes v i c s y) (W.told j)) }))
    (c := fun j => {.lanes v i (chals.getD i 0) s (laneSums (g.late (.lanes v i s)) (placesAt C' key W.desk V v i (chals.getD i 0) j))})
    (fun j W' a t h => (plays_late (x := .lanes j v.list.coin i (k j) s) (fun _ _ _ e => by cases e) (fun _ _ e => by cases e)).1 h) (fun j W' e x hx => by
      have e' : placesAt C' key W'.desk V v i (chals.getD i 0) j = placesAt C' key W.desk V v i (chals.getD i 0) j := by
        simp only [Firm.placesAt, Desk.at', e]
      simp only [hb, mem_fixed_bind, mem_lanes, exists_eq_left, mem_fixed_pure, e'] at hx
      rw [hb] at hx
      subst hx
      dsimp only
      refine ⟨rfl, _, rfl, fun l => ?_, ?_⟩
      · by_cases e : l = j
        · subst e; rw [update_self]; exact Set.subset_insert _ _
        · exact (update_of_ne e ..).superset
      · rw [update_self]; exact Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1
  refine ⟨.trans ⟨n.beside _, n⟩ (.quiet h3 _), fun j hj => ?_⟩
  have := h4 j hj
  rw [h3.held]
  exact ⟨(h2 j (mem_sdiff.1 hj).2).trans this.1, Set.singleton_subset_iff.1 this.2.1, this.2.2⟩
theorem runs_places {a : p.Party → Option (Vec 5 Fq)} (hS : Showing C C' g v chals i k S u.2.2.1) (hd : done v ≤ chals.length)
    (h : Runs C C' Q key g Z (order (.round S (.places v.list.coin i k))) u a u') :
    After g v.list u u' ∧ ∀ j ∈ S \ C, a j = some (placesAt C' key u.2.2.1.desk u.2.2.2 v i (chals.getD i 0) j) := by
  obtain ⟨N, F, W, V⟩ := u
  obtain ⟨b, s₁, h1, h2, h3⟩ := runs_round (fun _ e => by cases e) h
  obtain ⟨W', rfl, n, h4⟩ := plays_showing hS hd (mv := fun j => play (.late (.places j v.list.coin i (k j))))
    (y := fun j => placesAt C' key W.desk V v i (chals.getD i 0) j) (c := fun _ => ∅)
    (f := fun j o W => pure (placesAt C' key W.desk V o.view i (o.chals.getD i 0) j, W))
    (fun j W' a t h => (plays_late (x := .places j v.list.coin i (k j)) (fun _ _ _ e => by cases e) (fun _ _ e => by cases e)).1 h) (fun j W' e x hx => by
      rw [mem_fixed_pure.1 hx]
      exact ⟨by simp only [Firm.placesAt, Desk.at', e], _, rfl, fun _ => le_rfl, Set.empty_subset _⟩) h1
  exact ⟨.trans ⟨n.beside _, n⟩ (.quiet h3 _), fun j hj => (h2 j (mem_sdiff.1 hj).2).trans (h4 j hj).1⟩

theorem path_join {Q α β σ : Type} {R : Q → Type} {step : (x : Q) → σ → R x → σ → Prop} {s t : σ} {c : Prop} {_ : Decidable c} {x y : Prog Q R α}
    {k : α → Prog Q R β} {b : β} : Path step (if c then x >>= k else y >>= k) s b t ↔
      ∃ a u, ((c ∧ Path step x s a u) ∨ ¬ c ∧ Path step y s a u) ∧ Path step (k a) u b t := by
  split <;> simp only [path_bind, *, true_and, not_true, false_and, or_false, false_or, not_false_iff]
theorem done_le (v : View p) : done v ≤ (v.steps.map (·.2)).sum := by
  rcases List.eq_nil_or_concat v.steps with e | ⟨l, a, e⟩ <;> simp [done, e]
theorem all_join (e e' : Event p) : (e.join e').all = e.all ∪ e'.all := by
  simp only [Event.all, Event.join]; ext; simp only [mem_union]; tauto
/-- One run of (Z1), after the weights. All parties that it leaves have sent true sums, which meet the test. -/
theorem runs_laneRest (ft : FitsTrue) (dc : Decodes) {ε : ℝ} (fine : X.Fine C C' ε) {y : p.Party → Vec 5 Fq} {b : Bool} {s : Salt} {e : Event p}
    (hS : Showing C C' g v chals i k S u.2.2.1) (hd : done v ≤ chals.length) (hb : bodyView v i = v) (big : p.f < #(S \ C))
    (h : Runs C C' Q key g Z (laneRest ⟨v, i, chals.getD i 0, S, y, b⟩ k s (g.late (.lanes v i s))) u e u') :
    let χ : Vec 5 X.F := g.late (.lanes v i s); let Y j := laneSums χ (placesAt C' key u.2.2.1.desk u.2.2.2 v i (chals.getD i 0) j)
    let x : Check p := ⟨v, i, chals.getD i 0, S, y, b⟩
    After g v.list u u' ∧ (∀ j ∈ S \ C, OpenAt v chals u.2.2.1.desk.book j → FreeAt v.list i chals.length u'.2.2.1.desk.book j) ∧
      ((∀ j ∈ S \ C, x.Ok χ j (Y j)) → e.all ⊆ S ∩ C ∧ ∀ j ∈ S \ e.all, x.Ok χ j (Y j)) := by
  intro χ Y x
  obtain ⟨a, u₁, h1, h2⟩ := path_bind.1 h
  obtain ⟨e₁, u₂, h2, rfl, rfl⟩ := path_join.1 h2
  obtain ⟨n, h1⟩ := runs_lanes hS hd hb h1
  set S₁ := S \ {j ∈ S | a j = none} with hS₁
  have sub : S \ C ⊆ S₁ := fun j hj => mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, fun m => by have := (mem_filter.1 m).2; rw [(h1 j hj).1] at this; cases this⟩
  have hon : ∀ j ∈ S \ C, (a j).getD 0 = Y j := fun j hj => (congrArg (·.getD 0) (h1 j hj).1).trans Option.getD_some
  have key' : Quiet g Z u₁ u' ∧ e₁.all ⊆ S₁ ∩ C ∧ ∀ j ∈ S₁ \ e₁.all, (a j).getD 0 = Y j := by
    rcases h2 with ⟨fits, rfl, rfl⟩ | ⟨-, h2⟩
    · refine ⟨.refl _, by simp [Event.all], fun j hj => funext fun t => ?_⟩
      exact (ft p X.F X.ptsF S₁ (S \ C) (fun j => (a j).getD 0 t) (fun j => Y j t) sub big).1
        (((dc p X ε C' _ _ _ _ _ fine.ok fine.card).2.2.2 χ).1 t) (fits t) (fun j hj => congrFun (hon j hj) t) j (mem_sdiff.1 hj).1
    · have := runs_verdicts h2 fun j hj => by
        have m : j ∈ S \ C := mem_sdiff.2 ⟨(mem_sdiff.1 (mem_sdiff.1 hj).1).1, (mem_sdiff.1 hj).2⟩
        refine ⟨?_, ?_⟩
        · show _ = laneSums _ _
          rw [n.placesAt]; exact hon j m
        · show Aft.lanes v i (chals.getD i 0) s ((a j).getD 0) ∈ u₁.2.2.1.told j
          rw [hon j m]; exact (h1 j m).2.1
      refine ⟨this.1, this.2.2.1, fun j hj => ?_⟩
      have t : _ = laneSums _ _ := this.2.2.2 j hj
      rwa [n.placesAt] at t
  obtain ⟨q, k1, k2⟩ := key'
  refine ⟨n.trans (.quiet q _), fun j hj o => q.held ▸ (h1 j hj).2.2 o, fun ok => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · simp only [all_join, mem_union] at hj
    rcases hj with (hj | hj) | hj
    · simp only [Event.all, empty_union, mem_filter] at hj
      refine mem_inter.2 ⟨hj.1, by_contra fun c => ?_⟩
      have := (h1 j (mem_sdiff.2 ⟨hj.1, c⟩)).1
      rw [hj.2] at this; cases this
    · exact mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 (k1 hj)).1).1, (mem_inter.1 (k1 hj)).2⟩
    · simp only [Event.all, union_empty, mem_filter] at hj
      have m := (mem_sdiff.1 (mem_sdiff.1 hj.1).1).1
      refine mem_inter.2 ⟨m, by_contra fun c => hj.2 ?_⟩
      rw [hon j (mem_sdiff.2 ⟨m, c⟩)]; exact ok j (mem_sdiff.2 ⟨m, c⟩)
  · simp only [all_join, mem_sdiff, mem_union, not_or] at hj
    obtain ⟨m, ⟨m1, m2⟩, m3⟩ := hj
    have m' : j ∈ S₁ \ e₁.all := mem_sdiff.2 ⟨mem_sdiff.2 ⟨m, fun c => m1 (mem_union_right _ c)⟩, m2⟩
    rw [← k2 j m']
    exact by_contra fun c => m3 (mem_union_left _ (mem_filter.2 ⟨m', c⟩))
/-- One run of (Z1). All parties that it leaves have true points under test. -/
theorem runs_laneTest (ft : FitsTrue) (dc : Decodes) {ε : ℝ} (fine : X.Fine C C' ε) {y : p.Party → Vec 5 Fq} {b : Bool} {e : Event p}
    (hS : Showing C C' g v chals i k S u.2.2.1) (hd : done v ≤ chals.length) (hb : bodyView v i = v) (big : p.f < #(S \ C))
    (fx : ∀ x ∈ .coin v.list.coin :: v.list.items, x ∈ u.1.fixed) (laid : Laid u.2.2.1.desk v.list) (hi : i.val < v.list.positions.length)
    (hy : ∀ j ∈ S \ C, y j = Check.truthAt C' key ⟨v, i, chals.getD i 0, S, y, b⟩ u.2.2.1.desk u.2.2.2 j)
    (h : Runs' C C' Q key g Z (laneTest' ⟨v, i, chals.getD i 0, S, y, b⟩ k) u e u') :
    After g v.list u u' ∧ (∀ j ∈ S \ C, OpenAt v chals u.2.2.1.desk.book j → FreeAt v.list i chals.length u'.2.2.1.desk.book j) ∧
      e.all ⊆ S ∩ C ∧ ∀ j ∈ S \ e.all, y j = Check.truthAt C' key ⟨v, i, chals.getD i 0, S, y, b⟩ u.2.2.1.desk u.2.2.2 j := by
  obtain ⟨⟨s, χ⟩, u₁, h1, h2⟩ := path_bind.1 h
  obtain ⟨⟨e1, rfl⟩, good⟩ := path_call.1 h1
  obtain rfl : χ = g.late (.lanes v i s) := e1
  obtain ⟨n, fr, h3⟩ := runs_laneRest ft dc fine hS hd hb big (runs_plain.1 h2)
  have D j := ((dc p X ε C' (u₁.2.2.1.desk.at' none) (u₁.2.2.1.desk.at' (some (.attempt (position v i).attempt))) (modq key.2.1)
    (u₁.2.2.2.nonces (position v i).attempt).mask (chals.getD i 0) fine.ok fine.card).2.2.2 (g.late (.lanes v i s))).2 j
  obtain ⟨k1, k2⟩ := h3 fun j hj => by
    have := hy j hj
    cases b
    · exact (D j).trans (congrArg (fun z : Vec 5 Fq => ∑ t, (g.late (.lanes v i s) : Vec 5 X.F) t * X.emb (z t)) this.symm)
    · exact congrArg _ this.symm
  refine ⟨n, fr, k1, fun j hj => ?_⟩
  by_cases c : j ∈ C
  · refine good fx laid hi j (mem_inter.2 ⟨(mem_sdiff.1 hj).1, c⟩) ?_
    have := k2 j hj
    cases b
    · exact Eq.trans (Eq.symm this) (D j)
    · exact Eq.symm this
  · exact hy j (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, c⟩)
theorem Showing.after {l : Listing p} {S' : Finset p.Party} (h : Showing C C' g v chals i k S u.2.2.1) (a : After g l u u') (s : Sane C key u'.2)
    (sub : S' ⊆ S) : Showing C C' g v chals i k S' u'.2.2.1 := by
  refine ⟨a.near.key ▸ h.key, h.low, fun j hj => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := h.held j (sdiff_subset_sdiff sub le_rfl hj)
  have e := a.near.seen ▸ h1
  refine ⟨e, a.near.holds ▸ h2, fun o ho => Option.some.inj ((s.lists j _ o ho).symm.trans e), ?_⟩
  rw [h4]; simp only [seedOf, a.beside.setting]
end Rescue
open Rescue

set_option linter.constructorNameAsVariable false in
theorem rescues_of (kp : Keeps) (kn : KeepsNet) (ft : FitsTrue) (dc : Decodes) : Rescues := by
  intro p X C C' Q ε key g Z fine v chals i k y u r u' st form laid within fx hold opened rel hb hd hy h
  have big : p.f < #(v.list.signers \ C) := (fine.outside form.card.ge).2
  have hi : i.val < v.list.positions.length := rel.2.trans_le ((done_le v).trans within.1)
  have hS : Showing C C' g v chals i k v.list.signers u.2.2.1 := ⟨by rw [st.key]; exact Option.some_ne_none _, rel.2, fun j hj =>
    ⟨(hold j hj).1, (hold j hj).2.1, fun o ho => Option.some.inj (ho.symm.trans (opened j hj).1), (hy j hj).1⟩⟩
  obtain ⟨e, u₁, h1, h2⟩ := path_bind.1 h
  have st₁ := (st.runs' kp kn fine h1).1
  obtain ⟨n₁, fr, k1, k2⟩ := runs_laneTest ft dc fine hS hd hb big fx laid hi (fun j hj => (hy j hj).2) h1
  rcases path_ite.1 h2 with ⟨em, rfl, rfl⟩ | ⟨ne, h2⟩
  · exact ⟨n₁.beside, fun j hj => fr j hj (opened j hj), fun j hj => k2 j (by rwa [em, sdiff_empty])⟩
  obtain ⟨a, u₂, h2, h3⟩ := path_bind.1 h2
  dsimp only at h3
  rw [path_join] at h3
  obtain ⟨e', u₃, h3, h4⟩ := h3
  obtain ⟨er, eu⟩ := path_pure.1 h4
  subst eu
  rw [er]
  clear h4 er h
  have st₂ := (st₁.runs' kp kn fine h2).1
  have hS₁ := hS.after n₁ st₁.sane (sdiff_subset (t := e.all))
  obtain ⟨n₂, h2⟩ := runs_places hS₁ hd (runs_plain.1 h2)
  set S := v.list.signers
  set e₂ := e.join { late := {j ∈ S \ e.all | a j = none} } with he₂
  let Y j := placesAt C' key u.2.2.1.desk u.2.2.2 v i (chals.getD i 0) j
  have out {E : Finset p.Party} (hE : E ⊆ S ∩ C) : (S \ E) \ C = S \ C := by
    ext j; simp only [mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun c => h.2 (mem_inter.1 (hE c)).2⟩, h.2⟩⟩
  rw [out k1] at h2
  have hon : ∀ j ∈ S \ C, (a j).getD 0 = Y j := fun j hj => by rw [h2 j hj, n₁.placesAt]; exact Option.getD_some
  have k3 : e₂.all ⊆ S ∩ C := by
    rw [he₂, all_join]
    refine union_subset k1 fun j hj => ?_
    simp only [Event.all, empty_union, mem_filter] at hj
    have m := (mem_sdiff.1 hj.1).1
    refine mem_inter.2 ⟨m, by_contra fun c => ?_⟩
    have := h2 j (mem_sdiff.2 ⟨m, c⟩)
    rw [hj.2] at this; cases this
  have D := dc p X ε C' (u.2.2.1.desk.at' none) (u.2.2.1.desk.at' (some (.attempt (position v i).attempt))) (modq key.2.1)
    (u.2.2.2.nonces (position v i).attempt).mask (chals.getD i 0) fine.ok fine.card
  have n := n₁.trans n₂
  have last : After g v.list u₂ u' ∧ e'.all ⊆ S ∩ C ∧ ∀ j ∈ (S \ e₂.all) \ e'.all, (a j).getD 0 = Y j := by
    rcases h3 with ⟨fits, rfl, rfl⟩ | ⟨-, h3⟩
    · refine ⟨.quiet (.refl _) _, by simp [Event.all], fun j hj => funext fun t => ?_⟩
      have := Slots.primeQ
      exact (ft p Fq X.R.ptsQ (S \ e₂.all) (S \ C) (fun j => (a j).getD 0 t) (fun j => Y j t) (out k3 ▸ sdiff_subset) big).1
        (D.2.1 t) (fits t) (fun j hj => congrFun (hon j hj) t) j (mem_sdiff.1 hj).1
    · obtain ⟨n₃, -, k4, k5⟩ := runs_laneTest ft dc fine (hS.after n st₂.sane (sdiff_subset (t := e₂.all))) hd hb (by rwa [out k3])
        (n.beside.fixed ▸ fx) (by simpa only [Laid, n.near.named] using laid) hi
        (fun j hj => (hon j (out k3 ▸ hj)).trans (n.placesAt ..).symm) h3
      exact ⟨n₃, k4.trans (inter_subset_inter_right sdiff_subset), fun j hj => (k5 j hj).trans (n.placesAt ..)⟩
  obtain ⟨n₃, k4, k5⟩ := last
  have k6 : (e₂.join e').all ⊆ S ∩ C := by rw [all_join]; exact union_subset k3 k4
  refine ⟨(n.trans n₃).beside, ⟨?_, k6⟩, ?_⟩
  · rw [all_join, he₂, all_join]
    exact ((nonempty_iff_ne_empty.2 ne).mono subset_union_left).mono subset_union_left
  · rw [modq_scale, ← D.2.2.1 (S \ (e₂.join e').all) (big.trans_le (card_le_card (out k6 ▸ sdiff_subset)))]
    refine funext fun t => sum_congr rfl fun s _ => sum_congr rfl fun j hj => ?_
    rw [all_join, mem_sdiff, mem_union, not_or] at hj
    exact congrArg _ (congrFun (k5 j (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hj.1, hj.2.1⟩, hj.2.2⟩)) t)

end RobustTables.Sound
