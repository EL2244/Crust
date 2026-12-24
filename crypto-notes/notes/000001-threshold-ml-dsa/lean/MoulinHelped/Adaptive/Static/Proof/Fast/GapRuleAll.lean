-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapRuleAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapRuleOk
import MoulinHelped.Adaptive.Static.Proof.Simulation.WellBase
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinHelped.Adaptive.Brief (Trail Caller Ruled Fits)
variable {G : Setup} {α β : Type} {g : Oracles} {w w' : World G} {s s' : State G} {ds : List (Due G)} {z : Bool} {l : Trail G}
  {P : Trail G → Brief.Ask G → Prop} {c : ℕ} {a a' : OnlineRun G}

variable (P) in
def Obeys : Caller G β → Trail G → (β → Trail G → Prop) → Prop
  | .ret a, l, Q => Q a l
  | .draw p k, l, Q => ∀ y ∈ p.support, Obeys (k y) l Q
  | .ask x k, l, Q => P l x ∧ ∀ r, Fits x r → Obeys (k r) ((x, r.isSome) :: l) Q
theorem ruled_bind {k : β → Caller G α} {Q} (h : ∀ a l, Q a l → Ruled P (k a) l) (p : Caller G β) :
    ∀ l, Obeys P p l Q → Ruled P (p.bind k) l := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact fun l o y hy => ih y l (o y hy)
  | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
theorem obeys_map (f : β → α) {Q} (p : Caller G β) : ∀ l, Obeys P p l (fun b => Q (f b)) → Obeys P (f <$> p) l Q := by
  induction p with
  | ret a => exact fun _ => id
  | draw p k ih => exact fun l o y hy => ih y l (o y hy)
  | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
theorem ruled_serve {Q σ : Type} {R : Q → Type} (H : (x : Q) → σ → Caller G (R x × σ)) (Inv : σ → Trail G → Prop)
    (step : ∀ x y l, Inv y l → Obeys P (H x y) l fun r => Inv r.2) (A : Prog Q R α) : ∀ y l, Inv y l → Ruled P (A.serve H y) l := by
  induction A with
  | ret a => exact fun _ _ _ => trivial
  | draw p k ih => exact fun y l i b _ => ih b y l i
  | ask x k ih => exact fun y l i => ruled_bind (fun r l i => ih r.1 r.2 l i) _ l (step x y l i)

theorem later_set (h : s.runs[c]? = some a) (e : s'.runs = s.runs.set c a') (seat : a'.party = a.party) (no : a'.own.1 = a.own.1)
    (p : a.transcript.Pre a'.transcript) (side : s'.fast.marks = s.fast.marks ∧ s'.fast.extra = s.fast.extra) : Later s s' := ⟨fun b hb => by
  rw [e]
  rcases mem_set_or h hb a' with rfl | hb
  exacts [⟨a', set_has h _, seat, no, p⟩, ⟨b, hb, rfl, rfl, .refl _⟩], side⟩
theorem later_more (e : s.runs ⊆ s'.runs) (side : s'.fast = s.fast) : Later s s' :=
  ⟨fun b hb => ⟨b, e hb, rfl, rfl, .refl _⟩, by rw [side], by rw [side]⟩
theorem later_called {γ : Type} (p : PostCommit G γ) : Later s (s.called g a p) :=
  later_more (called_runs g s a p ▸ fun _ => id) (called_side ..)
theorem later_ends (h : s.runs[c]? = some a) (p : PostCommit G (Option ReadyBatch)) : Later s (s.ends g c a p).2 := by
  have h' : (s.called g a p).runs[c]? = some a := called_runs g s a p ▸ h
  refine (later_called (g := g) (a := a) p).trans ?_
  unfold State.ends; dsimp only; split
  · exact later_set h' rfl rfl rfl (.refl _) ⟨rfl, rfl⟩
  · rename_i b _
    exact later_set (a' := a.ready b) h' (by rw [List.modify_eq_set_getElem?, h']; rfl) rfl rfl (.refl _) ⟨rfl, rfl⟩
  · exact .refl _
theorem later_open {pool ts} (h : s.runs[c]? = some a) (e : s'.runs = s.runs.set c (a.left pool ts) ++ [a']) (side : s'.fast = s.fast) :
    Later s s' := (later_set (s' := { s with runs := s.runs.set c (a.left pool ts) }) h rfl rfl rfl (.refl _) ⟨rfl, rfl⟩).trans
  (later_more (e ▸ List.subset_append_left ..) side)
theorem later_enter (e : Entry G) : ∀ r ∈ (fixed g (State.enter mute e s)).support, Later s r.2 := by
  intro r hr
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  exact hr ▸ (later_more (s' := s.add _) (List.subset_append_left ..) rfl).trans (later_ends (add_get ..) _)
theorem later_flying {x p} (h : flying g c a x p s = .inr s') : Later s s' := by
  unfold flying at h
  split at h
  · cases h
  · exact Sum.inr.inj h ▸ later_called p
theorem later_brief {ts msg x} (h : briefOf g s c ts msg x = .inr s') : Later s s' := by
  unfold briefOf at h
  split at h
  · split at h
    · split_ifs at h
      · exact Later.trans (by exact later_open ‹_› rfl rfl) (later_flying h)
      · exact Sum.inr.inj h ▸ .refl _
    · exact Sum.inr.inj h ▸ .refl _
  · exact Sum.inr.inj h ▸ .refl _
theorem later_onward {r x} (h : onwardOf g s c r x = .inr s') : Later s s' := by
  unfold onwardOf at h
  split at h
  · rename_i a _ ha _
    refine Later.trans ?_ (later_flying h)
    exact later_set (a' := a.on r) ha rfl rfl rfl (a.transcript.pre_cons r) ⟨rfl, rfl⟩
  · exact Sum.inr.inj h ▸ .refl _
theorem later_settle {p} (h : s'.runs[c]? = some a) (r : Later s s') :
    ∀ y ∈ (fixed g (State.settle mute c p s')).support, Later s y.2 := fun y hy => by
  rw [fixed_settle g _ _ _ h, PMF.mem_support_pure_iff] at hy; exact hy ▸ r.trans (later_ends h p)
theorem later_pure {γ : Type} {v : γ} (r : Later s s') : ∀ y ∈ (fixed g (pure (v, s') : Box.X _)).support, Later s y.2 :=
  fun y hy => by rw [fixed_pure, PMF.mem_support_pure_iff] at hy; exact hy ▸ r
theorem later_next (c r p) : ∀ y ∈ (fixed g (State.answer mute (.next c r p) s)).support, Later s y.2 := by
  rw [answer_next]; split
  · exact later_pure (.refl _)
  · rename_i a ha
    have := later_set (s' := s.put c (a.took r)) ha rfl rfl rfl (a.transcript.pre_cons r) ⟨rfl, rfl⟩
    split
    exacts [later_pure (.refl _), later_pure this, later_settle (put_get ha _) this]
theorem later_wave (c ts msg) : ∀ y ∈ (fixed g (State.answer mute (.sign c ts msg) s)).support, Later s y.2 := by
  rw [answer_wave]; split
  · exact later_pure (.refl _)
  · split
    · split_ifs
      exacts [later_settle (waved_get ..) (later_open ‹_› rfl rfl), later_pure (.refl _)]
    · exact later_pure (.refl _)

variable (g z) in
def Good (w : World G) (s : State G) (l : Trail G) : Prop := ∃ ds, Well w g s ds ∧ Trailed g z s (w.crowds ds) ds.length l
variable (g z) in
def Inv (y : St G) (l : Trail G) : Prop := y.2.2 = true ∨ Good g z y.1 y.2.1 l
abbrev Both (G : Setup) : Trail G → Brief.Ask G → Prop := fun l x => Brief.Ok l x ∧ Brief.Sums l x
variable (hG : G.Ok) (kept : Kept') (W : Well w g s ds) (R : Trailed g z s (w.crowds ds) ds.length l)
include hG kept W R
theorem good_quiet (y : OnlineMove G) (h : ∀ r ∈ (fixed g (State.answer mute y s)).support, Later s r.2) :
    Obeys (Both G) (sample (fixed g (State.answer mute y s))) l fun r => Good g z w r.2 := fun r hr =>
  ⟨ds, ((kept G g hG).2 w s ds W).2.2.2 y _ _ (fits_fixedPad g none) r hr, R.later (h r hr)⟩
omit kept in
theorem good_lands (y : OnlineMove G) (E : Flying G ⊕ State G) (fl : flightOf g s y = E.getLeft?) (lt : ∀ s', E = .inr s' → Later s s')
    (well : ∀ r, ∀ x ∈ (landing g (fixedPad r) E).support, Well w g x.2 ds) :
    Obeys (Both G) (lands z E) l fun r => Good g z w r.2 := by
  cases E with
  | inr s' => exact ⟨ds, well none (.quiet, s') ((PMF.mem_support_pure_iff ..).2 rfl), R.later (lt s' rfl)⟩
  | inl F =>
    obtain ⟨C, hC, key, L⟩ := flights G g w s ds y F hG W fl
    have hC' := W.tidy.at_no hC
    refine ⟨L.ok hG W.tidy hC' R (Up.crowds_length w ds ▸ (List.getElem?_eq_some_iff.1 hC').1), fun r fits => ⟨ds, well r _ ?_,
      L.trailed W.tidy hC' R fits⟩⟩
    rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem good_late (y : OnlineMove G) : Obeys (Both G) (late g z s y) l fun r => Good g z w r.2 := by
  have k (y r) := ((kept G g hG).2 w s ds W).2.2.2 y (fun _ => drawWideMask) _ (fits_fixedPad g r)
  cases y with
  | ora x => exact good_quiet hG kept W R _ (later_pure (g := g) (.refl _))
  | look => exact good_quiet hG kept W R _ (later_pure (.refl _))
  | peek c r => exact good_quiet hG kept W R _ (by rw [fixed_peek]; exact later_pure (g := g) (.refl _))
  | next c r p => exact good_quiet hG kept W R _ (later_next c r p)
  | sign c ts msg => exact good_quiet hG kept W R _ (later_wave c ts msg)
  | fastSign c ts msg x =>
    exact good_lands hG W R (.fastSign c ts msg x) _ rfl (fun _ => later_brief) fun r y hy =>
      k (.fastSign c ts msg x) r y (brief_lands g _ _ s c ts msg x ▸ hy)
  | fastNext c r x =>
    exact good_lands hG W R (.fastNext c r x) _ rfl (fun _ => later_onward) fun r' y hy =>
      k (.fastNext c r x) r' y (onward_lands g _ _ s c r x ▸ hy)
omit W in
theorem good_enters {a κ I} (f : Response G → β) (rd : Ready w g s ds a κ I) (b : Bool) :
    ∀ r ∈ (enters g a κ I f (w, s, b)).support, Inv g z r.2 l := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact .inr ⟨ds, ((kept G g hG).2 w s ds rd.well).2.2.1 a κ I _ _ rd x hx, R.later (later_enter _ x hx)⟩
omit hG kept W R
theorem lost_enters {a κ I} (f : Response G → β) {y : St G} (h : y.2.2 = true) : ∀ r ∈ (enters g a κ I f y).support, r.2.2.2 = true :=
  fun r hr => by
    obtain ⟨_, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact h
theorem first_cases (aim : Aim G) (w : World G) (a κ I) (y : State G × Bool) : ∀ r ∈ (firstLaw g aim w a κ I y).support,
    if w.Sound Task.plan a.transcript then r.2 = y ∧ ((∃ n ∈ w.index a.transcript, n < G.maxRuns) → ∃ o ∈ (aim w a κ).support, ∃ π,
      r.1 = w.with I (w.added a κ o π)) else r.2.2 = true := fun r hr => by
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  change x ∈ ((if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (laterOn G g mute) _) y).support at hx
  by_cases sd : w.Sound Task.plan a.transcript
  swap
  · rw [if_pos ⟨rfl, sd⟩] at hx; rw [if_neg sd]
    exact congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hx)
  rw [if_neg fun c => c.2 sd] at hx; rw [if_pos sd]
  split_ifs at hx with ix
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    obtain ⟨o, ho, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    obtain ⟨π, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    exact ⟨rfl, fun _ => ⟨o, ho, π, congrArg (w.with I) ((PMF.mem_support_pure_iff ..).1 hv)⟩⟩
  · exact ⟨congrArg (·.2) ((PMF.mem_support_pure_iff ..).1 hx), fun e => absurd e ix⟩
theorem tot_guard (hG : G.Ok) {a : PrepRun G} {κ I} (len : ds.length = w.committed.length) (o : OutputShares) (π : Table G)
    (C : Crowd G) (e : C = Up.crowdOf (w.with I (w.added a κ o π)) ds.length (w.due a κ s)) (ok : C.t.Ok)
    (hb : C.t matches .batch ..) : a.transcript.task matches .batch .. ∧ C.tot .macKeys = o .macKeys := by
  have ct : C.t = a.transcript.task.afterCommit := by rw [e]; exact Transcript.after_t _
  obtain ⟨S, key, K, hk⟩ : ∃ S key K, C.t = .batch S key K := by rcases h : C.t with _ | _ | _ <;> simp_all
  obtain ⟨S', K', ht, -⟩ := Task.batch_of_after (ct ▸ hk)
  refine ⟨by rw [ht], ?_⟩
  have nw : C.t.receivers = ∅ := by rw [hk]; rfl
  have pass : (w.with I (w.added a κ o π)).committed[ds.length]? = some (I, w.added a κ o π) := by
    rw [len]; exact List.getElem?_concat_length
  let v (j : Party G) : OutputShares := (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b)
  have E (j : Party G) : C.E j .macKeys = (v + fun j => vanishing C.t.committee j • (o - w.secrets a κ) : Party G → OutputShares) j .macKeys := by
    have f1 : C.E j = fill C.t j ((w.due a κ s).key j) ((w.due a κ s).raw j + w.added a κ o π j) := by
      rw [e]; simp only [Up.crowdOf, pass]; rfl
    have raw : (w.due a κ s).raw j .macKeys = v j .macKeys := by
      show ((w.peerRun a.transcript j).elim 0 _ : OutputShares) _ = ((w.peerRun a.transcript j).elim 0 _ : OutputShares) _
      cases w.peerRun a.transcript j with
      | none => rfl
      | some b => simp only [Option.elim, Pi.add_apply, Pi.single_eq_of_ne (show Output.macKeys ≠ .pad from nofun), add_zero]
    rw [f1, hk, fill, update_of_ne (show Output.macKeys ≠ .key from nofun), Pi.add_apply, raw, World.added, Pi.add_apply,
      Pi.single_eq_of_ne (show Output.macKeys ≠ .pad from nofun), add_zero, ← hk, ct, Task.after_home, ht]
    rfl
  have t0 : w.secrets a κ .macKeys = secretOf C.t.parties C.t.f v .macKeys := by
    rw [ct, Task.after_old, Task.after_f]; exact if_neg fun c => nomatch c.1
  rw [Crowd.tot, total_congr (x' := .macKeys) fun j _ => E j, total_add, Pi.add_apply, ← t0]
  show _ + secretOf _ (G.f C.t.committee) _ _ = _
  rw [total_Z hG ok.1 (honest_count hG ok.1 (f_bounds hG ok nw).2), Pi.sub_apply, add_sub_cancel]

theorem rules_of (fronts : Fronts) (firsts : Firsts) (kept : Kept') : Rules := by
  intro G α g z aim A hG bare
  refine ruled_serve _ (Inv g z) (fun x ⟨w, s, b⟩ l inv y hy => ?_) A _ _
    (.inr ⟨[], (kept G g hG).1, fun _ => by simp, nofun, nofun, rfl, fun _ => nofun⟩)
  cases b with
  | true =>
    cases y with
    | said r w' => exact .inl rfl
    | late y f =>
      simp only [rest, if_true]
      intro r hr
      obtain ⟨_, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      exact .inl rfl
    | pass w' a κ f =>
      simp only [rest]
      cases a.transcript.sid with
      | none => exact .inl rfl
      | some I =>
        simp only [Option.elim, true_or, if_true]
        split_ifs
        · exact fun r hr => .inl (lost_enters f rfl r hr)
        · intro r hr
          obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
          have := first_cases aim w' a κ I _ v hv
          refine .inl (lost_enters f ?_ r hr)
          split_ifs at this
          exacts [congrArg (·.2) this.1, this]
  | false =>
  obtain ⟨ds, W, R⟩ := inv.resolve_left nofun
  obtain ⟨k1, k2, -, -⟩ := (kept G g hG).2 w s ds W
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  cases y with
  | said r w' => exact .inr ⟨ds, k1 w' fr.1 fr.2.1, Up.crowds_congr fr.2.1.passed ds ▸ R⟩
  | late y f =>
    simp only [rest, Bool.false_eq_true, if_false]
    refine obeys_map _ _ _ ?_
    have mono {γ : Type} {Q Q' : γ → Trail G → Prop} (h : ∀ r l, Q r l → Q' r l) (p : Caller G γ) :
        ∀ l, Obeys (Both G) p l Q → Obeys (Both G) p l Q' := by
      induction p with
      | ret a => exact h a
      | draw p k ih => exact fun l o y hy => ih y l (o y hy)
      | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
    exact mono (fun _ _ => .inr) _ _ (good_late hG kept W R y)
  | pass w' a κ f =>
    obtain ⟨I, ps⟩ := fr
    have rd := k2 w' a κ I ps
    have sane := ps.sane
    have cc := Up.crowds_congr ps.grows.passed ds
    simp only [rest, ps.run.2.2, Option.elim, ps.grows.passed]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at rd ⊢
      exact good_enters hG kept (cc ▸ R) f rd false
    rw [if_neg c] at rd sane ⊢
    by_cases sd : w'.Sound Task.plan a.transcript
    swap
    · rw [if_pos (.inr sd)]
      intro r hr
      obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      have := first_cases aim w' a κ I _ v hv
      rw [if_neg sd] at this
      exact .inl (lost_enters f this r hr)
    rw [if_neg (not_or.2 ⟨nofun, not_not.2 sd⟩)]
    have owes : w'.Owes ds := by
      unfold World.Owes; rw [ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    have len : ds.length = w'.committed.length := owes.length_eq
    obtain ⟨-, lt, ix, -⟩ := firsts G w' ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    rw [← ps.grows.passed, ← len]
    refine ⟨⟨⟨len ▸ lt, fun y m => lt_irrefl _ ((R.opens _).1 ⟨y, m⟩)⟩, trivial⟩, fun r _ v hv => ?_⟩
    obtain ⟨⟨w₁, y₁⟩, h1, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    have := first_cases aim w' a κ I _ _ h1
    rw [if_pos sd] at this
    obtain ⟨rfl, h2⟩ : y₁ = (s, false) ∧ _ := this
    obtain ⟨o, ho, π, rfl⟩ : ∃ o ∈ (aim w' a κ).support, ∃ π, w₁ = w'.with I (w'.added a κ o π) := h2 ix
    have rd' := rd sd o π 0
    rw [show (fun j => Pi.single .wideMask ((0 : Party G → MoulinMajority.Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
      add_zero] at rd'
    have cr := Up.crowds_with len I (w'.added a κ o π) (w'.due a κ s)
    refine good_enters hG kept ⟨fun no => ?_, fun x b m => ?_, fun j d m => ?_, R.extra, fun hz C hC hb => ?_⟩ f rd' false v hv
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
end MoulinHelped.Adaptive.Gap
