import MoulinHelped.Adaptive.Proof.LiesBase
/-! # The game with a buffer keeps the rules of the box, and so would the next call of a run -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Trail Caller Ruled Fits)
open MoulinHelped.Adaptive.Gap MoulinHelped.Adaptive.Queue
variable {G : Setup} {α β : Type} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {z : Bool} {l : Trail G} {h : Held G}

section
omit [Bad]
variable {P : Trail G → Brief.Ask G → Prop}
theorem obeys_bind {k : β → Caller G α} {Q E} (h : ∀ a l, Q a l → Obeys P (k a) l E) (p : Caller G β) :
    ∀ l, Obeys P p l Q → Obeys P (p.bind k) l E := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact fun l o y hy => ih y l (o y hy)
  | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
theorem obeys_serve {Q σ : Type} {R : Q → Type} (H : (x : Q) → σ → Caller G (R x × σ)) (Inv : σ → Trail G → Prop)
    (step : ∀ x y l, Inv y l → Obeys P (H x y) l fun r => Inv r.2) (A : Prog Q R α) :
    ∀ y l, Inv y l → Obeys P (A.serve H y) l fun r => Inv r.2 := by
  induction A with
  | ret a => exact fun _ _ i => i
  | draw p k ih => exact fun y l i b _ => ih b y l i
  | ask x k ih => exact fun y l i => obeys_bind (fun r l i => ih r.1 r.2 l i) _ l (step x y l i)
end

section
variable (hG : G.Ok) (W : Well w g s ds) (R : Trailed g z s (w.crowds ds) ds.length l)
include hG W R
/-- The call of a run keeps the rules. -/
theorem rule_flight {y : OnlineMove G} {F : Flying G} (fl : flightOf g s y = some F) : Rule l (.inr (F.call z)) := by
  obtain ⟨C, hC, key, L⟩ := flights G g w s ds y F hG W fl
  have hC' := W.tidy.at_no hC
  have cx : Canon g z C key (F.call z) := L.canon W.tidy hC' R.extra
  refine ⟨(L.ok hG W.tidy hC' R (Up.crowds_length w ds ▸ (List.getElem?_eq_some_iff.1 hC').1)).1, fun x b m e => ?_⟩
  obtain ⟨cy, -⟩ := R.same W.tidy hC' m L.batch (.inr (e ▸ cx.under.1))
  rw [cy.note, cx.note, e, (body_seat x.seat (F.call z).seat).1]
theorem rule_lands (y : OnlineMove G) (E : Flying G ⊕ State G) (fl : flightOf g s y = E.getLeft?) (lt : ∀ s', E = .inr s' → Later s s')
    (well : ∀ r, ∀ x ∈ (landing g (fixedPad r) E).support, Well w g x.2 ds ∧ Up.Among s x.2) :
    Obeys Rule (lands z E) l fun r => Queue.Keeps g z w ds s r.2 := by
  cases E with
  | inr s' =>
    have := well none (.quiet, s') ((PMF.mem_support_pure_iff ..).2 rfl)
    exact ⟨this.1, R.later (lt s' rfl), this.2⟩
  | inl F =>
    obtain ⟨C, hC, key, L⟩ := flights G g w s ds y F hG W fl
    have hC' := W.tidy.at_no hC
    refine ⟨rule_flight hG W R fl, fun r fits => ?_⟩
    have := well r (F.heard r) (by rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl)
    exact ⟨this.1, L.trailed W.tidy hC' R fits, this.2⟩
theorem rule_late (y : OnlineMove G) : Obeys Rule (late g z s y) l fun r => Queue.Keeps g z w ds s r.2 := by
  have k (y r) : ∀ x ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) (fixedPad r)) y s)).support, Well w g x.2 ds ∧ Up.Among s x.2 :=
    fun x hx => ⟨((kept_holds G g hG).2 w s ds W).2.2.2 y _ _ (fits_fixedPad g r) x hx,
      (Up.answer_tidy W.tidy W.shorts hG _ (fits_fixedPad g r) y x hx).2.2⟩
  have quiet (y : OnlineMove G) (h : ∀ r ∈ (fixed g (State.answer mute y s)).support, Later s r.2) :
      Obeys Rule (sample (fixed g (State.answer mute y s))) l fun r => Queue.Keeps g z w ds s r.2 := fun r hr =>
    ⟨(k y none r hr).1, R.later (h r hr), (k y none r hr).2⟩
  cases y with
  | ora x => exact quiet _ (later_pure (g := g) (.refl _))
  | look => exact quiet _ (later_pure (.refl _))
  | peek c r => exact quiet _ (by rw [fixed_peek]; exact later_pure (g := g) (.refl _))
  | next c r p => exact quiet _ (later_next c r p)
  | sign c ts msg => exact quiet _ (later_wave c ts msg)
  | fastSign c ts msg x =>
    exact rule_lands hG W R (.fastSign c ts msg x) _ rfl (fun _ => later_brief) fun r y hy =>
      k (.fastSign c ts msg x) r y (brief_lands g _ _ s c ts msg x ▸ hy)
  | fastNext c r x =>
    exact rule_lands hG W R (.fastNext c r x) _ rfl (fun _ => later_onward) fun r' y hy =>
      k (.fastNext c r x) r' y (onward_lands g _ _ s c r x ▸ hy)
end


theorem rule_after (hG : G.Ok) (L : Lined g z w h l) {x : OnlineMove G} (k : Kind x) :
    Obeys Rule (Queue.after g z h k) l fun r => Lined g z w r.2 := by
  obtain ⟨ds, W, R, B⟩ := id L
  cases k with
  | idle r => exact L
  | plain y f =>
    exact obeys_map _ _ _ (obeys_mono (fun r l K => ⟨ds, K.1, K.2.1, B.plain K.2.2⟩) _ _ (rule_late hG W R y))
  | frees i r f =>
    simp only [Queue.after]
    rcases B.due i with ⟨e, -⟩ | ⟨e, e', he, -, hb, wt, fresh⟩
    · rw [e]; exact L
    rw [he]
    intro v hv
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    obtain ⟨W', came⟩ := release_well W wt fresh r y hy
    exact ⟨ds, W', R.later (later_enter _ y hy), B.freed hb came⟩
theorem rule_move (hG : G.Ok) {aim : Aim G} (bare : z → Bare aim) (x : Move G) (y : Queue.Stage G) (l : Trail G)
    (inv : y.2.lost = true ∨ Lined g z y.1 y.2 l) : Obeys Rule (Queue.move g z aim x y) l fun r l => r.2.2.lost = true ∨ Lined g z r.2.1 r.2.2 l := by
  obtain ⟨w, h⟩ := y
  intro y hy
  dsimp only at inv hy ⊢
  by_cases lost : h.lost = true
  · cases y with
    | said r w' => exact .inl lost
    | late y f =>
      simp only [Queue.rest, lost, if_true]
      intro r hr
      obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inl ((held_after g _ _ y h r h1).2.trans lost)
    | pass w' a κ f =>
      simp only [Queue.rest]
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
    simp only [Queue.rest, if_neg lost]
    exact obeys_map _ _ _ (obeys_mono (fun _ _ => .inr) _ _ (rule_after hG L (kind y)))
  | pass w' a κ f =>
    obtain ⟨I, ps⟩ := fr
    have rd := k2 w' a κ I ps
    have sane := ps.sane
    have cc := Up.crowds_congr ps.grows.passed ds
    have B' : Queued w' ds w'.committed h h := ps.grows.passed ▸ B.goes ps.grows
    simp only [Queue.rest, ps.run.2.2, Option.elim, ps.grows.passed]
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
theorem named : Named := by
  intro G α g A aim hG
  refine obeys_mono (fun r l inv c hc => ?_) _ _ (obeys_serve _ (fun (y : Queue.Stage G) l => y.2.lost = true ∨ Lined g true y.1 y.2 l)
    (rule_move hG fun _ => bare_unguarded _) A _ _
    (.inr ⟨[], (kept_holds G g hG).1, ⟨fun _ => by simp, nofun, nofun, rfl, fun _ => nofun⟩, .start⟩))
  obtain ⟨p, -, hc⟩ := Option.mem_bind_iff.1 hc
  rw [callAt] at hc
  split_ifs at hc with d
  · cases hc
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨ds, W, R, -⟩ := inv.resolve_left fun e => d (.inl e)
  exact rule_flight hG W R (y := .fastNext p.1 p.2 0) hF
end MoulinHelped.Adaptive.Liar
