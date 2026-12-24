import MoulinHelped.Adaptive.Proof.BriefBuffer
/-! # The game with a buffer keeps the rules of the box -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Queue
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinHelped.Adaptive.Brief (Trail Caller Ruled Fits)
open MoulinHelped.Adaptive.Gap
variable {G : Setup} {α β : Type} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {z : Bool} {l : Trail G} {h : Held G}

omit [Bad] in
theorem obeys_mono {P : Trail G → Brief.Ask G → Prop} {Q Q' : β → Trail G → Prop} (h : ∀ r l, Q r l → Q' r l) (p : Caller G β) :
    ∀ l, Obeys P p l Q → Obeys P p l Q' := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact fun l o y hy => ih y l (o y hy)
  | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
variable (g z) in
/-- What a move at the runs keeps. -/
def Keeps (w : World G) (ds : List (Due G)) (s s' : State G) (l : Trail G) : Prop :=
  Well w g s' ds ∧ Trailed g z s' (w.crowds ds) ds.length l ∧ Up.Among s s'
section
variable (hG : G.Ok) (W : Well w g s ds) (R : Trailed g z s (w.crowds ds) ds.length l)
include hG W R
theorem keeps_lands (y : OnlineMove G) (E : Flying G ⊕ State G) (fl : flightOf g s y = E.getLeft?) (lt : ∀ s', E = .inr s' → Later s s')
    (well : ∀ r, ∀ x ∈ (landing g (fixedPad r) E).support, Well w g x.2 ds ∧ Up.Among s x.2) :
    Obeys (Both G) (lands z E) l fun r => Keeps g z w ds s r.2 := by
  cases E with
  | inr s' =>
    have := well none (.quiet, s') ((PMF.mem_support_pure_iff ..).2 rfl)
    exact ⟨this.1, R.later (lt s' rfl), this.2⟩
  | inl F =>
    obtain ⟨C, hC, key, L⟩ := flights G g w s ds y F hG W fl
    have hC' := W.tidy.at_no hC
    refine ⟨L.ok hG W.tidy hC' R (Up.crowds_length w ds ▸ (List.getElem?_eq_some_iff.1 hC').1), fun r fits => ?_⟩
    have := well r (F.heard r) (by rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl)
    exact ⟨this.1, L.trailed W.tidy hC' R fits, this.2⟩
theorem keeps_late (y : OnlineMove G) : Obeys (Both G) (late g z s y) l fun r => Keeps g z w ds s r.2 := by
  have k (y r) : ∀ x ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) (fixedPad r)) y s)).support, Well w g x.2 ds ∧ Up.Among s x.2 :=
    fun x hx => ⟨((kept_holds G g hG).2 w s ds W).2.2.2 y _ _ (fits_fixedPad g r) x hx,
      (Up.answer_tidy W.tidy W.shorts hG _ (fits_fixedPad g r) y x hx).2.2⟩
  have quiet (y : OnlineMove G) (h : ∀ r ∈ (fixed g (State.answer mute y s)).support, Later s r.2) :
      Obeys (Both G) (sample (fixed g (State.answer mute y s))) l fun r => Keeps g z w ds s r.2 := fun r hr =>
    ⟨(k y none r hr).1, R.later (h r hr), (k y none r hr).2⟩
  cases y with
  | ora x => exact quiet _ (later_pure (g := g) (.refl _))
  | look => exact quiet _ (later_pure (.refl _))
  | peek c r => exact quiet _ (by rw [fixed_peek]; exact later_pure (g := g) (.refl _))
  | next c r p => exact quiet _ (later_next c r p)
  | sign c ts msg => exact quiet _ (later_wave c ts msg)
  | fastSign c ts msg x =>
    exact keeps_lands hG W R (.fastSign c ts msg x) _ rfl (fun _ => later_brief) fun r y hy =>
      k (.fastSign c ts msg x) r y (brief_lands g _ _ s c ts msg x ▸ hy)
  | fastNext c r x =>
    exact keeps_lands hG W R (.fastNext c r x) _ rfl (fun _ => later_onward) fun r' y hy =>
      k (.fastNext c r x) r' y (onward_lands g _ _ s c r x ▸ hy)
end

variable (g z) in
/-- The state is well, the calls so far are those of its runs, and the buffer holds the entries that wait. -/
def Lined (w : World G) (h : Held G) (l : Trail G) : Prop :=
  ∃ ds, Well w g h.s ds ∧ Trailed g z h.s (w.crowds ds) ds.length l ∧ Queued w ds w.committed h h
theorem lined_after (hG : G.Ok) (L : Lined g z w h l) {x : OnlineMove G} (k : Kind x) :
    Obeys (Both G) (after g z h k) l fun r => Lined g z w r.2 := by
  obtain ⟨ds, W, R, B⟩ := id L
  cases k with
  | idle r => exact L
  | plain y f =>
    exact obeys_map _ _ _ (obeys_mono (fun r l K => ⟨ds, K.1, K.2.1, B.plain K.2.2⟩) _ _ (keeps_late hG W R y))
  | frees i r f =>
    simp only [after]
    rcases B.due i with ⟨e, -⟩ | ⟨e, e', he, -, hb, wt, fresh⟩
    · rw [e]; exact L
    rw [he]
    intro v hv
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    obtain ⟨W', came⟩ := release_well W wt fresh r y hy
    exact ⟨ds, W', R.later (later_enter _ y hy), B.freed hb came⟩
theorem adds_mem {aim : Aim G} {a κ} (ix : ∃ n ∈ w.index a.transcript, n < G.maxRuns) :
    ∀ v ∈ (adds aim w a κ).support, ∃ o ∈ (aim w a κ).support, ∃ π, v = w.added a κ o π := fun v hv => by
  rw [adds, if_pos ix] at hv
  obtain ⟨o, ho, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
  obtain ⟨π, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
  exact ⟨o, ho, π, (PMF.mem_support_pure_iff ..).1 hv⟩

theorem rules : Rules := by
  intro G α g z aim A hG bare
  refine ruled_serve _ (fun (y : Stage G) l => y.2.lost = true ∨ Lined g z y.1 y.2 l) (fun x ⟨w, h⟩ l inv y hy => ?_) A _ _
    (.inr ⟨[], (kept_holds G g hG).1, ⟨fun _ => by simp, nofun, nofun, rfl, fun _ => nofun⟩, .start⟩)
  dsimp only at inv hy ⊢
  by_cases lost : h.lost = true
  · cases y with
    | said r w' => exact .inl lost
    | late y f =>
      simp only [rest, lost, if_true]
      intro r hr
      obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inl ((held_after g _ _ y h r h1).2.trans lost)
    | pass w' a κ f =>
      simp only [rest]
      cases a.transcript.sid with
      | none => exact .inl lost
      | some I =>
        simp only [Option.elim, lost, true_or, if_true]
        split_ifs
        exacts [.inl lost, .inl rfl]
  have L := inv.resolve_left lost
  obtain ⟨ds, W, R, B⟩ := id L
  obtain ⟨k1, k2, -, -⟩ := (kept_holds G g hG).2 w h.s ds W
  have fr := (fronts_holds G w h.s.takes x hG W.sane).2 y hy
  cases y with
  | said r w' => exact .inr ⟨ds, k1 w' fr.1 fr.2.1, Up.crowds_congr fr.2.1.passed ds ▸ R, fr.2.1.passed ▸ B.goes fr.2.1⟩
  | late y f =>
    simp only [rest, if_neg lost]
    exact obeys_map _ _ _ (obeys_mono (fun _ _ => .inr) _ _ (lined_after hG L (kind y)))
  | pass w' a κ f =>
    obtain ⟨I, ps⟩ := fr
    have rd := k2 w' a κ I ps
    have sane := ps.sane
    have cc := Up.crowds_congr ps.grows.passed ds
    have B' : Queued w' ds w'.committed h h := ps.grows.passed ▸ B.goes ps.grows
    simp only [rest, ps.run.2.2, Option.elim, ps.grows.passed]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at rd ⊢
      have := Queued.add (ds' := []) hG B (by rwa [List.append_nil]) (by rw [List.append_nil]; exact rd.well) rfl ps.run ps.fresh.1
      rw [List.append_nil] at this
      exact .inr ⟨ds, rd.well, cc ▸ R, this⟩
    rw [if_neg c] at rd sane ⊢
    by_cases sd : w'.Sound Task.plan a.transcript
    swap
    · rw [if_pos (.inr sd)]; exact .inl rfl
    rw [if_neg (not_or.2 ⟨lost, not_not.2 sd⟩)]
    have owes : w'.Owes ds := by
      unfold World.Owes; rw [ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    have len : ds.length = w'.committed.length := owes.length_eq
    obtain ⟨-, lt, ix, -⟩ := firsts_holds G w' ds a κ I h.s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    rw [← ps.grows.passed, ← len]
    refine ⟨⟨⟨len ▸ lt, fun y m => lt_irrefl _ ((R.opens _).1 ⟨y, m⟩)⟩, trivial⟩, fun r _ v hv => ?_⟩
    obtain ⟨v, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    obtain ⟨o, ho, π, rfl⟩ := adds_mem ix v h1
    have rd' := rd sd o π 0
    rw [show (fun j => Pi.single .wideMask ((0 : Party G → MoulinMajority.Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
      add_zero] at rd'
    have cr := Up.crowds_with len I (w'.added a κ o π) (w'.due a κ h.s)
    refine .inr ⟨_, rd'.well, ⟨fun no => ?_, fun x b m => ?_, fun j d m => ?_, R.extra, fun hz C hC hb => ?_⟩,
      Queued.add hG B B'.first rd'.well rfl rd'.run ps.fresh.1⟩
    · rw [List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq, ← R.opens]
      simp only [List.mem_cons, Prod.mk.injEq, Sum.inl.injEq, exists_or, exists_and_left, exists_eq, and_true, or_comm]
    · obtain ⟨h3, C, hC, h4⟩ := R.sends x b ((List.mem_cons.1 m).resolve_left nofun)
      refine ⟨h3, C, ?_, h4⟩
      rw [cr, cc, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1]; exact hC
    · obtain ⟨x, b, m, e⟩ := R.marks j d m
      exact ⟨x, b, List.mem_cons_of_mem _ m, e⟩
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
      have ok := rd'.well.tidy.ok hn
      rw [cr, cc] at hC
      rcases List.mem_append.1 hC with hC | hC
      · exact R.bare hz C hC hb
      · obtain ⟨b1, b2⟩ := tot_guard hG len o π C (List.mem_singleton.1 hC) ok hb
        exact b2.trans (bare hz w' a κ b1 o ho)
end MoulinHelped.Adaptive.Queue
