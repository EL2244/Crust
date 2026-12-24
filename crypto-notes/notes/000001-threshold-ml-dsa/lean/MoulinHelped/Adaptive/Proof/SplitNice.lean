import MoulinHelped.Adaptive.Proof.SplitLog
import MoulinHelped.Adaptive.Proof.BriefRules
/-! # The states of the static game are nice -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Proof.Box (X)
open MoulinHelped.Adaptive.Tags
open MoulinHelped.Adaptive.Queue (Queued Waits queue freed due kind stepAt restAt stepAt_eq answer_does)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s : State G} {w : World G} {ds : List (Due G)} {h : Held G}

theorem ok_over (hG : G.Ok) {D : Finset (Party G)} (bears : G.Bears D) : @Setup.Ok (Bad.of D) G :=
  ⟨hG.1, fun ρ => ⟨(hG.2 ρ).1, by rw [corrupt_of]; exact bears ρ, (hG.2 ρ).2.2⟩⟩
/-- A record of a key comes from its generation. -/
theorem born_from (hG : G.Ok) (W : Well w g s ds) (L : Logged s (w.crowds ds)) {D : Finset (Party G)} (bears : G.Bears D) {of v}
    (h : BornAt D s of v) : ∃ C ∈ w.crowds ds, ∃ ρ, C.t = .keygen ρ ∧ C.of = of ∧ ∃ i d, s.Reached C i d ∧ C.at d = 6 ∧
      v = C.record d (@Crowd.totT (Bad.of D) G (crowd (.keygen ρ) (points s C.no))) := by
  obtain ⟨no, ρ, x, sm, ne, all, rfl⟩ := h
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (@honest_on (Bad.of D) G (ok_over hG bears) ρ ne))
  obtain ⟨b, hb, -, rfl, tb, sent⟩ := all j (by rwa [testers_make])
  obtain ⟨C, hC, t, -, τ, hτ, -, st, rfl, rfl, -⟩ := L.tag b hb _ _ _ _ sent
  have mC := List.mem_of_getElem? hC
  have no : C.no = b.own.1 := (W.tidy.crowds.2 _ C hC).1
  have m : C.t = .keygen ρ := (own_of W.tidy mC t hb no.symm).1.symm.trans tb
  exact ⟨C, mC, ρ, m, by rw [Crowd.keyNo, m], τ.1, τ.2.1, (tag_under W.tidy mC hτ st.1).1, st.2.trans (Crowd.lag_make m 4), by rw [no]⟩
theorem nice_of (hG : G.Ok) (W : Well w g s ds) (L : Logged s (w.crowds ds)) : Nice s := by
  have T := W.tidy
  refine ⟨fun a _ b hb _ seat _ no k hk of x sm of' x' sm' all sent => ?_, fun a ha _ _ new k of x sm sent j hj => ?_,
    fun D _ bears of v v' h h' => ?_⟩
  · obtain ⟨b', hb', e1, e2, -, sent'⟩ := all _ seat
    obtain ⟨C, hC, t, -, τ, hτ, p, st, rfl, rfl, rfl⟩ := L.tag b hb _ _ _ _ sent
    obtain ⟨C', hC', -, -, τ', hτ', p', st', rfl, rfl, rfl⟩ := L.tag b' hb' _ _ _ _ sent'
    obtain rfl : C = C' := Option.some.inj (hC.symm.trans (by rw [no, ← e2]; exact hC'))
    have mC := List.mem_of_getElem? hC
    have e : C.rep τ.2.1 1 = C.rep τ'.2.1 1 := by
      by_cases c : k = 2
      · subst c
        rw [tagged_eq T mC t ⟨τ, hτ, rfl, rfl⟩ ⟨τ', hτ', p'.trans (e1.trans p.symm), rfl⟩ st.1 st'.1 (st.2.trans st'.2.symm)]
      · have l (k) := (lag_bounds (C := C) k).1
        have := l k; have := l (need k)
        have n : need k = k - 1 := if_neg c
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        exact sum_eq hG T mC t (tag_under T mC hτ st.1).1 (by rw [st.2]; omega) (tag_under T mC hτ' st'.1).1 (by rw [st'.2]; omega)
    rw [record_congr e, sums_congr e]
  · obtain ⟨C, hC, t, hk, τ, hτ, -, st, -⟩ := L.tag a ha _ _ _ _ sent
    have mC := List.mem_of_getElem? hC
    have no : C.no = a.own.1 := (T.crowds.2 _ C hC).1
    have ta := (own_of T mC t ha no.symm).1
    rw [ta] at hj new
    obtain ⟨b, hb, e1, e2⟩ := run_of T mC t (tag_under T mC hτ st.1).1 (by
      rcases t.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
      · rw [st.2, Crowd.lag_make m]; omega
      · exact absurd new (new_hand (crowd_facts T mC).1 m)) hj
    exact ⟨b, hb, e2, e1.trans no⟩
  · obtain ⟨C, hC, ρ, m, o, i, d, re, at', rfl⟩ := born_from hG W L bears h
    obtain ⟨C', hC', ρ', m', o', i', d', re', at'', rfl⟩ := born_from hG W L bears h'
    obtain rfl := make_unique W.owes hC hC' ⟨ρ, m⟩ ⟨ρ', m'⟩ (o.trans o'.symm)
    obtain rfl : ρ = ρ' := Task.keygen.inj (m.symm.trans m')
    rw [record_congr (sum_eq hG T hC (by rw [m]; nofun) re (by omega) re' (by omega))]

variable (g) in
/-- The game is lost, or the state is well, its buffer holds the entries that wait, and its logs match the tags. -/
def Neat (y : World G × Held G) : Prop := y.2.lost = true ∨
  ∃ ds, Well y.1 g y.2.s ds ∧ Queued y.1 ds y.1.committed y.2 y.2 ∧ Logged y.2.s (y.1.crowds ds)
theorem waits_eq {e e' : Entry G} (H : Waits w ds w.committed e e') (r : Broadcast G) : ∃ D, ds[e.runNo]? = some D ∧
    e.party ∈ (D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt ∧
    e.rehead r = (entryOf D e.runNo e.party r w).trim := by
  obtain ⟨no, j, ⟨t, past⟩, D, x, x', hD, hx, -, rfl, -, ht, tail, seat, -⟩ := H
  dsimp only at ht tail seat
  subst ht
  refine ⟨D, hD, seat, ?_⟩
  rw [rehead_trim]
  simp only [Entry.rehead, tail, entryOf, trim_runNo, trim_party, hx, Option.elim]
theorem neat_late (hG : G.Ok) (W : Well w g h.s ds) (B : Queued w ds w.committed h h) (L : Logged h.s (w.crowds ds)) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (Held.answer real pure x h)).support, Neat g (w, r.2) := by
  have D := answer_does (g := g) (wide := fun _ => drawWideMask) (pad := State.padded) (h := h) x
  generalize kind x = k at D
  intro r hr
  cases k with
  | plain y f =>
    rw [show fixed g (Held.answer real pure x h) = _ from D] at hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact .inr ⟨ds, ((kept_holds G g hG).2 w h.s ds W).2.2.2 y _ _ (fits_padded g) v hv,
      B.plain (Up.answer_tidy W.tidy W.shorts hG _ (fits_padded g) y v hv).2.2, logged_answer hG W L y _ (fits_padded g) v hv⟩
  | frees i v f =>
    rw [show fixed g (Held.answer real pure x h) = _ from D] at hr
    rcases B.due i with ⟨e, -⟩ | ⟨e, e', he, -, hb, wt, fresh⟩
    · rw [e] at hr
      exact (PMF.mem_support_pure_iff ..).1 hr ▸ .inr ⟨ds, W, B, L⟩
    rw [he] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have same : fixed g (State.enter real (e.rehead v) h.s) = fixed g (State.enter Gap.mute (e.rehead v) h.s) :=
      (Apart.fixed_enter ..).trans (by
        rw [enter_eq, Up.fixed_bind]
        exact congrArg₂ PMF.bind (by unfold Entry.draw Apart.wideLaw; cases (e.rehead v).transcript.task <;> rfl)
          (funext fun u => (fixed_settle g _ _ _ (add_get ..)).symm))
    obtain ⟨W', came⟩ := Queue.release_well W wt fresh v y (same ▸ hy)
    obtain ⟨D, hD, -, eq⟩ := waits_eq wt v
    rw [eq, enter_trim] at hy
    exact .inr ⟨ds, W', B.freed hb came, logged_enter W L _ v _ _ hD y hy⟩
  | idle v =>
    obtain ⟨u, rfl⟩ := D r hr
    exact .inr ⟨ds, W, ⟨B.waits, B.used, B.apart, B.came⟩, L⟩
theorem neat_step (hG : G.Ok) (x : Move G) (y : World G × Held G) (inv : Neat g y) :
    ∀ r ∈ (stepAt g (fun _ => drawWideMask) State.padded World.ideal x y).support, Neat g r.2 := by
  by_cases lost : y.2.lost = true
  · exact fun r hr => .inl (Queue.stepAt_lost _ x y lost r hr)
  obtain ⟨w, h⟩ := y
  obtain ⟨ds, W, B, L⟩ := inv.resolve_left lost
  dsimp only at W B L
  intro r hr
  rw [stepAt_eq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain ⟨k1, k2, -, -⟩ := (kept_holds G g hG).2 w h.s ds W
  have fr := (fronts_holds G w h.s.takes x hG W.sane).2 y hy
  cases y with
  | said v w' =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact .inr ⟨ds, k1 w' fr.1 fr.2.1, fr.2.1.passed ▸ B.goes fr.2.1, Up.crowds_congr fr.2.1.passed ds ▸ L⟩
  | late y f =>
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact neat_late hG W B L y v hv
  | pass w' a κ f =>
    obtain ⟨I, ps⟩ := fr
    have rd := k2 w' a κ I ps
    have sane := ps.sane
    have B' : Queued w' ds w'.committed h h := ps.grows.passed ▸ B.goes ps.grows
    simp only [restAt, ps.run.2.2, Option.elim, ps.grows.passed] at hr
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at rd hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      have := Queued.add (ds' := []) hG B (by rwa [List.append_nil]) (by rw [List.append_nil]; exact rd.well) rfl ps.run ps.fresh.1
      rw [List.append_nil] at this
      exact .inr ⟨ds, rd.well, this, Up.crowds_congr ps.grows.passed ds ▸ L⟩
    rw [if_neg c] at rd sane hr
    by_cases sd : w'.Sound Task.plan a.transcript
    swap
    · rw [if_neg sd] at hr
      exact (PMF.mem_support_pure_iff ..).1 hr ▸ .inl rfl
    rw [if_pos sd] at hr
    have owes : w'.Owes ds := by
      unfold World.Owes; rw [ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    obtain ⟨-, -, ix, -⟩ := firsts_holds G w' ds a κ I h.s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    obtain ⟨v, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨o, -, π, rfl⟩ := Queue.adds_mem ix v h1
    have rd' := rd sd o π 0
    rw [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
      add_zero] at rd'
    exact .inr ⟨_, rd'.well, Queued.add hG B B'.first rd'.well rfl rd'.run ps.fresh.1, logged_first W L rd'.well ps.grows.passed⟩
theorem nices : Nices := by
  intro G β g B hG
  refine Gap.val_dead (h := stepAt g (fun _ => drawWideMask) State.padded World.ideal) (Neat g) (fun o y inv => ?_) (neat_step hG) B _
    (.inr ⟨[], (kept_holds G g hG).1, .start, ⟨nofun, nofun⟩⟩)
  unfold heldOf
  split_ifs with l
  · rfl
  obtain ⟨ds, W, -, L⟩ := inv.resolve_left l
  cases o
  exacts [rfl, if_pos (nice_of hG W L)]
end MoulinHelped.Adaptive.Rift
