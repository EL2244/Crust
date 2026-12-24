import ExactSeeds.Joined.Proof.CarriesPageClerk
/-! # Uniform openings decide whether the second attempt gives output, and the values are drawn afterwards -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
namespace Paging
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (User Hash Adv Both Call user adversary put front)
open Prep (preparing mends draws opens mix about)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq leaves_via middle)
open Page (Lasts Same Under Mild Soft Bounds ask_same ask_name ask_go went mem_under adversary_req note_gives handed mean_opens)
open scoped ENNReal

namespace Data
variable {D : Data}
theorem worth_Φ (o) (v : Right D.J D.h D.a) : worthAfter D.old D.V D.V₀ v ≤ D.Φ o (v.1.inner.desk, v.2) := by
  by_cases c : D.Kept o (v.1.inner.desk, v.2)
  swap
  · exact le_top.trans (if_neg c).ge
  refine iSup₂_le fun rid ne => iSup₂_le fun B hB => iSup₂_le fun y hy => iSup₂_le fun sp go => ?_
  obtain ⟨B', hB', e⟩ := c.held rid y ne hy
  cases hB'.symm.trans hB
  have n : ¬ ∀ r ≠ D.old, v.1.inner.desk.state.2 r = none := fun n => by cases (n rid ne).symm.trans hy
  rw [e.resolve_left sp]
  exact ((if_pos c).trans ((if_neg n).trans (if_pos ⟨⟨rid, ne, B, hB, sp⟩, go⟩))).ge
theorem worth_le (v : Right D.J D.h D.a) : worthAfter D.old D.V D.V₀ v ≤ D.top v := by
  unfold top Θ Ψ
  split_ifs
  any_goals exact le_top
  exact (mean_const ..).ge.trans (mean_mono _ fun o _ => worth_Φ (D := D.withBlank (v.1.names = [D.first])) o v)
theorem fine_of {v : Right D.J D.h D.a} (h : D.top v ≠ ⊤) : (D.withBlank False).Fine v.2.1.2 := by
  unfold top Θ Ψ at h
  split_ifs at h
  any_goals exact (h rfl).elim
  exact let ⟨_, k⟩ := exists_kept h; ⟨k.fine.1, k.fine.2, k.fine.3, k.fine.4, False.elim⟩
/-- The first state. -/
theorem top_start (ν : D.ν = none) {u : Left D.J D.h D.a} {v : Right D.J D.h D.a}
    (b : Between D.H D.C D.s D.x D.old D.g D.w u v) (all : ∀ j, ∀ B ∈ (u.1.party j).books, B.x = D.first) : D.top v ≤
    mean (Batch.openings D.S.D.batch D.z.r) fun o => if D.gives o .low 0 then D.V₁ else D.V₀ := by
  have R := b.rel
  obtain ⟨j, hj⟩ : D.x.O.Nonempty := card_pos.1 (by have := D.set.runs.profile.online; have := D.fits.sets.2.2.1; omega)
  obtain ⟨B, hB, out, ho, -⟩ := b.one.2.1 j (D.fits.sets.2.1 hj)
  have mem : B ∈ (u.1.party j).books := by simp [hB]
  obtain ⟨-, -, -, -, pass, -⟩ := (R.party j).record 0 B (by rw [hB]; rfl)
  obtain ⟨Z, held, y, hZ, hv, -⟩ := pass out ho
  obtain ⟨-, ⟨Z', hZ', ex, -⟩, -⟩ := (R.party j).record 0 B (by rw [hB]; rfl)
  cases hZ.symm.trans hZ'
  rw [b.one.2.2 j B mem] at hZ hv
  rw [all j B mem] at ex
  obtain ⟨sp, pa, one⟩ := b.batches
  obtain ⟨-, len, -, named⟩ := R.desks.names
  have names : v.1.names = [D.first] := by
    obtain ⟨n, hn⟩ := List.length_eq_one_iff.1 (show v.1.names.length = 1 by rw [← len, one]; rfl)
    have := named _ _ hZ
    rw [hn, ex, List.mem_singleton] at this
    rw [hn, this]
  have left (r Y) (hY : u.2.2.1.desk.state.1.records r = some Y) : r = D.old := by
    have := named _ _ hY
    rw [names, List.mem_singleton] at this
    exact Option.some.inj ((this ▸ (R.tidy.named _ _ hY).1).symm.trans (ex ▸ (R.tidy.named _ _ hZ).1))
  have records (r) : v.1.inner.desk.state.1.records r = none ↔ u.2.2.1.desk.state.1.records r = none := by
    have := congrArg (·.records r = none) R.desks.same.2.2.2.2.2
    simpa [hollow] using this
  have values (r) : v.1.inner.desk.state.2 r = none ↔ u.2.2.1.desk.state.2 r = none := by
    rw [← Option.map_eq_none_iff (f := (·.2)), (R.desks.held r).1, Option.map_eq_none_iff]
  have unset (r) (ne : r ≠ D.old) : v.1.inner.desk.state.2 r = none := (values r).2 (by_contra fun n => by
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (mt (R.tidy.went r).1.1 n)
    obtain ⟨y, hy, e⟩ := (R.tidy.went r).2 g hg
    obtain ⟨-, Y, hY, -⟩ := R.tidy.offers g y hy
    exact ne (e ▸ left _ Y hY))
  have n : ¬ Next v.2.1.2 := by simp [Next, one]
  have tag : D.Tag [D.first] v.1 := ⟨names, fun _ i B' hB' => by
    obtain ⟨B₀, h₀, e⟩ := (show ∃ B₀ ∈ (u.1.party i).books, B'.x = B₀.x from by
      have := (R.party i).books
      generalize (u.1.party i).books = l at this
      generalize v.1.books i = l' at this hB'
      induction this with
      | nil => cases hB'
      | cons r _ ih =>
        rcases List.mem_cons.1 hB' with rfl | h
        exacts [⟨_, List.mem_cons_self, r.1⟩, (ih h).imp fun _ k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩])
    exact e.trans (all i B₀ h₀)⟩
  have paged : D.Paged v.1.inner.pages := fun r y ne hy => by
    obtain ⟨Y, hY, -⟩ := R.tidy.pages r (by rw [← R.desks.same.2.1, hy]; nofun)
    exact absurd (left r Y hY) ne
  rw [top, if_pos (.inl tag), Θ, Ψ, if_pos (by exact paged), opened, show (D.withBlank _).ν = none from ν]
  have alone (r Y) (ne : r ≠ D.old) (hY : v.1.inner.desk.state.1.records r = some Y) : False := by
    obtain ⟨Y', hY'⟩ := Option.ne_none_iff_exists'.1 (mt (records r).2 (by simp [hY]))
    exact ne (left r Y' hY')
  refine mean_mono _ fun o _ => ?_
  rw [Φ, if_pos ⟨by simp [ν], ⟨mt (records _).1 (by simp [hZ]), mt (values _).1 (by simp [hv])⟩, fun r Y ne hY => (alone r Y ne hY).elim,
    fun r y ne hy => (by cases (unset r ne).symm.trans hy), ⟨⟨_, [], one, rfl, rfl, by simp, nofun⟩, fun c => (n c).elim,
      ⟨b.marked.1, b.marked.2.1, b.marked.2.2.1, b.marked.2.2.2.1⟩, fun _ => b.values, fun _ => by rw [one]; rfl⟩, fun _ => n⟩,
    value, if_pos (by exact unset)]
variable (D) in
/-- The data once the input and the name of the second batch are known. -/
@[reducible] def named (salts : D.S.E.H → D.S.E.Dg) (rid : D.S.E.Dg) : Data :=
  { D with
    ν := some (D.z.name D.old D.g salts, rid)
    parse := fun p hp => by
      cases hp
      obtain ⟨z, e, -, g, -⟩ := D.later.parse D.old D.g salts
      exact ⟨z, e, (D.S.π.ok _ _ g).2.symm⟩
    apart := fun p hp c => by
      cases hp
      obtain ⟨z, e, -, g, -⟩ := D.later.parse D.old D.g salts
      obtain ⟨u, ne, att, -⟩ := D.later.attempts
      have : D.z.y D.old = D.x.y := Option.some.inj ((show D.S.order _ = _ by rw [Setup.order, e]; exact g).symm.trans (c ▸ D.names))
      rw [← (D.later.order D.old).1, this, D.fits.attempts.1] at att
      simp [ne.symm] at att
    asks := fun p hp number zero q hq => by
      cases hp
      obtain ⟨z, e, -, g, on', -⟩ := D.later.parse D.old D.g salts
      obtain ⟨u, ne, att, -, src⟩ := D.later.attempts
      obtain ⟨r, -, prep, -⟩ := D.later.order D.old
      cases hn : number D.old with
      | none => simp [request, Setup.order, e, g, r, att, ne, src, hn] at hq
      | some n =>
        obtain rfl := zero n hn
        simp [request, Setup.order, e, g, r, att, ne, src, hn, on', prep] at hq
        exact hq.symm }
theorem top_named (ν : D.ν = none) (salts rid) (v : Right D.J D.h D.a)
    (t : v.1.inner.desk.table (.name (D.z.name D.old D.g salts)) = some rid) : (D.named salts rid).top v ≤ D.top v := by
  by_cases h : D.top v = ⊤
  · exact le_top.trans h.ge
  have no (r) : ¬ D.Is r := by simp [Is, ν]
  unfold top Θ Ψ at h ⊢
  split_ifs at h with n p
  any_goals exact (h rfl).elim
  have nil : D.Tag [D.first] v.1 := n.resolve_right (by simp [ν])
  have blank (r) (ne : r ≠ D.old) : v.1.inner.pages r = none :=
    Option.eq_none_iff_forall_ne_some.2 fun y e => no r (p r y ne e).1
  have new : (if rid = D.old then none else v.1.inner.pages rid) = none := by
    split_ifs with c
    exacts [rfl, blank rid c]
  rw [if_pos (.inl nil), if_pos n, if_pos p, if_pos (by exact fun r y ne e => by cases (blank r ne).symm.trans e), opened, opened,
    show (D.withBlank _).ν = none from ν]
  simp only [Option.bind_some, new]
  refine mean_mono _ fun o _ => ?_
  unfold Φ
  split_ifs with c c'
  · exact le_rfl
  · exact le_top
  · rename_i c'
    exact (c ⟨fun p hp => by cases hp; exact t, c'.past, fun r B ne e => (no r (c'.records r B ne e).1).elim, c'.held,
      ⟨c'.fine.1, c'.fine.2, c'.fine.3, c'.fine.4, c'.fine.5⟩, c'.idle⟩).elim
  · exact le_rfl

theorem again_le (ν : D.ν = none) {F : Right D.J D.h D.a → ℝ≥0∞} (hF : ∀ salts rid v, F v ≤ (D.named salts rid).top v) (v) :
    mean (lawWith D.host (D.x.again D.z D.old D.g) v) (fun r => F r.2) ≤ D.top v := by
  have other {D : Data} {α : Type} {p : D.S.Caller α} (hp : Only Other p) : Bounds D.host D.top p fun _ => D.top := fun v =>
    hp.potential (Inv := fun _ => True) (Ψ := D.top) (fun _ _ _ _ _ _ => trivial) (fun _ v ok _ => other_le ok v) trivial
  let y := D.x.later D.z D.old D.g
  have key (salts) (f : (D.G.H → D.S.Answer) → D.G.H → D.S.E.Mac) : Bounds D.host D.top
      (call (R := D.S.Answers) (.inl (.inl (.name (y.name salts)))) >>= fun rid : D.S.E.Dg =>
        toAll (D.S.preparers y.y) (.start · (y.name salts)) >>= fun b =>
        toAll (D.S.preparers y.y) (fun v => .join v 1 (f b v)) >>= fun o => (rid, ·) <$> y.roundsAt 1 (program y.y).last 0 rid o)
      fun _ => F := ?_
  · exact Page.Bounds.bind (B' := fun _ => F) (other (.toAll fun _ _ => by exact trivial)) (fun _ => Page.Bounds.map
      (Page.Bounds.bind (other (.toAll fun _ _ => by exact trivial)) fun _ => key _ _)) _
  refine Page.Bounds.bind (B := fun rid => (D.named salts rid).top) (fun v => ?_) fun rid =>
    Page.Bounds.bind (B := fun _ => (D.named salts rid).top) (fun v => ?_) fun _ =>
    (other (D := D.named salts rid) (.toAll fun _ _ => by exact trivial)).bind fun _ => Page.Bounds.map fun v => ?_
  · refine le_trans (mean_mono _ fun r hr => top_named ν _ _ _ ?_) (other (.call (by exact trivial)) v)
    rw [lawWith_call] at hr
    obtain ⟨w, hw, rfl⟩ := mem_under hr
    exact engine_hash (D := D) v.1 (.name (y.name salts)) v.2 w hw
  · exact Only.potential (ok := fun c => ∃ i, c = .inr (.start i (y.name salts))) (Inv := fun _ => True) (Ψ := (D.named salts rid).top)
      (.toAll fun j _ => ⟨j, rfl⟩) (fun _ _ _ _ _ _ => trivial)
      (fun _ v ⟨_, e⟩ _ => by subst e; exact start_le (D := D.named salts rid) rfl v) trivial
  · exact le_trans (mean_mono _ fun r _ => hF _ rid r.2) (other (D := D.named salts rid) (only_roundsAt y ..) v)
end Data
end Paging

open Paging Paging.Data Common in
theorem pageLater : PageLater := fun Γ G J h H E C cap a s hid k' set x z l e fits later _ rid g w u v b => by
  obtain ⟨first, names, all⟩ := b.one.1
  refine ⟨fun r hr => ?_, fun V V₀ V₁ go => ?_⟩
  · let D : Data := ⟨Γ, G, J, h, H, E, C, a, s, hid, x, z, k', l, e, first, rid, g, w, 0, 0, 0, none, True, set, fits, later, names,
      fun _ _ _ => (mean_const ..).le, nofun, nofun, nofun⟩
    have f : (D.withBlank False).Fine r.2.2.1.2 := not_not.1 <| by
      refine (mean_ind_eq_zero _ fun r : _ × Right J h a => ¬ (D.withBlank False).Fine r.2.2.1.2).1 (le_antisymm ?_ zero_le) r hr
      refine (again_le (D := D) rfl (F := fun v => ind (¬ (D.withBlank False).Fine v.2.1.2)) (fun salts rid v => ?_) v).trans
        ((top_start (D := D) rfl b fun j B hB => ((all j).2 B hB).1).trans (mean_le _ fun _ _ => by split <;> rfl))
      by_cases c : (D.named salts rid).top v = ⊤
      · exact le_top.trans c.ge
      · have f := fine_of c
        exact (ind_neg (not_not.2 ⟨f.1, f.2, f.3, f.4, f.5⟩)).le.trans zero_le
    obtain ⟨T, l, e, req, go, short, later⟩ := f.batches
    refine ⟨⟨T, l, e, req, go, short, fun T' hT' => ⟨later T' hT', fun c => f.values ⟨T', ?_, c⟩⟩⟩, f.rest.1, f.rest.2.1, f.rest.2.2.1,
      f.rest.2.2.2, by rw [again_tape x z rid g v r hr]; exact b.marked.2.2.2.2⟩
    rw [show r.2.2.1.2.batches = _ from e]
    rcases l with _ | ⟨T₁, _ | _⟩
    · cases hT'
    · cases List.mem_singleton.1 hT'; rfl
    · simp at short
  · let D : Data := ⟨Γ, G, J, h, H, E, C, a, s, hid, x, z, k', l, e, first, rid, g, w, V, V₀, V₁, none, True, set, fits, later, names,
      go, nofun, nofun, nofun⟩
    exact (again_le (D := D) rfl (fun salts rid v => worth_le (D := D.named salts rid) v) v).trans
      (top_start (D := D) rfl b fun j B hB => ((all j).2 B hB).1)
end ExactSeeds.Joined.Proof.Carry
