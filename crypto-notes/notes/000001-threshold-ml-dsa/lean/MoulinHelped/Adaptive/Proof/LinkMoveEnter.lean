import MoulinHelped.Adaptive.Proof.HeldBase
import MoulinHelped.Adaptive.Proof.LinkMoveAnswer
/-! # The release of an entry that has waited -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {n : Notes G}
  {l : List KeyState} {C : Crowd G} {e e' : Entry G}

/-- The transcript with which a party enters the session of C. -/
def head (C : Crowd G) (r : Broadcast G) : Transcript G := ⟨C.t, r :: C.base.past⟩
omit [Bad] in
theorem head_under (r : Broadcast G) : C.Under (head C r) :=
  ⟨le_rfl, by simp only [head, Transcript.upto, Crowd.len, List.length_cons, Nat.add_sub_cancel, Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]⟩
omit [Bad] in
theorem head_at (r : Broadcast G) : C.at (head C r) = 0 := Nat.sub_self _
/-- An entry that waits, once it has its new head. -/
theorem Waits.opened (h : Waits w ds q e e') (r : Broadcast G) : ∃ (C : Crowd G) (D : Due G) (v : Party G → OutputShares) (x' : SessionId G × (Party G → OutputShares)),
    (w.crowds ds)[C.no]? = some C ∧ ds[C.no]? = some D ∧ q[C.no]? = some x' ∧ C.base = D.base.afterCommit ∧ e.runNo = C.no ∧
    C.E e.party = fill C.t e.party (D.key e.party) (D.raw e.party + v e.party) ∧
    e.rehead r = Entry.trim ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩ ∧
    e'.rehead r = Entry.trim ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + x'.2 e.party⟩ ∧
    e.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt ∧ w.Entered D.base e.party := by
  obtain ⟨no, j, ⟨t, past⟩, D, x, x', hD, hx, hx', rfl, rfl, ht, tail, seat, en⟩ := h
  dsimp only at ht tail seat
  subst ht
  refine ⟨D.crowd no (w.of no) fun j => w.committed[no]?.elim 0 (·.2 j), D, x.2, x', ?_, hD, hx', rfl, rfl, ?_, ?_, ?_, seat, en⟩
  · show (w.crowds ds)[no]? = _
    rw [crowds_get, hD]; rfl
  · simp only [Due.crowd, hx]; rfl
  · rw [rehead_trim]; simp only [Entry.rehead, tail]; rfl
  · rw [rehead_trim]; simp only [Entry.rehead, tail]; rfl
section
variable (W : Well w g s ds) {D : Due G} (hD : ds[C.no]? = some D) (hb : C.base = D.base.afterCommit) {j : Party G}
  (seat : j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) (o : OutputShares)
include W hD hb seat
theorem share_due (h : j ∈ C.t.parties) : s.share C.t j = some (D.key j) := by
  have key : ∀ j ∈ C.t.parties \ G.corrupt, s.share C.t j = some (D.key j) := by rw [Crowd.t, hb]; exact (W.keys _ D hD).1
  exact key _ (mem_sdiff.2 ⟨h, (mem_sdiff.1 seat).2⟩)
theorem fill_share : fill C.t j ((s.share C.t j).getD 0) o = fill C.t j (D.key j) o :=
  fill_congr (mem_sdiff.1 seat).1 (fun h => by rw [share_due W hD hb seat h]; rfl) _
theorem fill_down [Side] :
    fill C.t j (((s.down γ l).share C.t j).getD 0) o = fill C.t j (D.key j - vanishing C.t.committee j • C.t.fullKey l) o :=
  fill_congr (mem_sdiff.1 seat).1 (fun h => by rw [less_share, share_due W hD hb seat h, Option.map_some, if_pos h]; rfl) _
end

theorem stays : Stays := by
  intro G g w s ds hG W
  refine ⟨fun x => tags_answer midWide (fits_ideal g) x s, fun q e e' r h fresh y hy => ?_⟩
  obtain ⟨C, D, v, x', hC, hD, -, hb, no, E, he, -, seat, en⟩ := h.opened r
  rw [he, enter_trim] at hy
  have sub := recs_enter g midWide _ s y hy
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨u, -, hy⟩ := hy
  rw [fixed_settle g midWide _ _ (add_get ..), PMF.mem_support_pure_iff] at hy
  subst hy
  have T := (W.tidy.enter (e := ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩) hC (head_under r) (head_at r) seat rfl rfl
    ((fill_share W hD hb seat _).trans E.symm) (no ▸ fresh) u).2
  have among := Up.among_ends (g := g) (add_get s (Entry.run ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩ s u))
    (Entry.flow ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩)
  have tags := tags_ends (g := g) (s := s.add (Entry.run ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩ s u)) (c := s.runs.length)
    (a := Entry.run ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩ s u)
    (Entry.flow ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩)
  have long : ¬ C.Short (head C r) := fun h => absurd h.1.2 (by rw [head_at]; decide)
  have S := (W.shorts.add (s' := s.add (Entry.run ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩ s u)) hC long rfl rfl).ends
    (add_get ..) hC long (Entry.flow ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩)
  generalize State.ends g _ _ _ _ = y at T S sub among tags ⊢
  have came (b) (hb : b ∈ y.2.runs) : (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ b.party = e.party ∧ b.own.1 = e.runNo := by
    obtain ⟨x, hx, e1, e2⟩ := among b hb
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl ⟨x, hx, e1, e2⟩
    · obtain rfl := List.mem_singleton.1 hx
      exact .inr ⟨e1.symm, e2.symm.trans no.symm⟩
  refine ⟨W.late T S sub fun b hb D' hD' => ?_, tags, came⟩
  rcases came b hb with ⟨x, hx, e1, e2⟩ | ⟨e1, e2⟩
  · exact e1 ▸ W.entered x hx D' (e2 ▸ hD')
  · obtain rfl : D = D' := Option.some.inj (hD.symm.trans (no ▸ e2 ▸ hD'))
    exact e1 ▸ en

omit [Bad] in
theorem fill_wide {t : Task G} {j : Party G} {k u : Vals} (h : ¬ t matches .keygen _ → u = 0) (o : OutputShares) :
    fill t j k (o + Pi.single .wideMask u) = fill t j k o + Pi.single .wideMask u := by
  cases t with
  | keygen => rfl
  | _ => rw [h Bool.false_ne_true, Pi.single_zero, add_zero, add_zero]
theorem add_law (e : Entry G) : onBox G g (Sim.addLate e n) l = (fixed g (e.draw (plainHooks midWide State.ideal))).map fun z =>
    (({ e with out := e.out + Pi.single .wideMask z + (n.moved[e.runNo]?.bind fun y => n.coins[y.k]?.map fun ω =>
      y.added ω e.transcript.task e.party).getD 0 }, n), l) := by
  have key {β : Type} (P : X Vals) (P' : OverIdeal Vals) (h : onBox G g P' l = (fixed g P).map (·, l)) (f : Vals → β) :
      onBox G g (P' >>= fun v => pure (f v)) l = (fixed g P).map fun z => (f z, l) := by
    rw [onBox_bind, h, PMF.bind_map]; rfl
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold Sim.addLate
  dsimp only
  cases t with
  | keygen ρ =>
    show onBox G g (if true = true ∧ ¬ (Task.keygen ρ : Task G).IsLeader j then _ else _) l = (fixed g (midWide (decide _))).map _
    unfold midWide
    by_cases c : (Task.keygen ρ : Task G).IsLeader j
    · rw [if_neg fun h => h.2 c, if_pos (decide_eq_true c)]; exact key (pure 0) (pure 0) (PMF.pure_map (·, l) 0).symm _
    · rw [if_pos ⟨rfl, c⟩, if_neg (mt of_decide_eq_true c)]; exact key _ _ (onBox_boxed ..) _
  | _ => rw [if_neg fun h => Bool.false_ne_true h.1]; exact key (pure 0) (pure 0) (PMF.pure_map (·, l) 0).symm _
theorem wide_zero (e : Entry G) {z : Vals} (hz : z ∈ (fixed g (e.draw (plainHooks midWide State.ideal))).support) (c : ¬ e.transcript.task matches .keygen _) : z = 0 := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen => exact absurd rfl c
  | _ => exact (PMF.mem_support_pure_iff ..).1 hz
theorem releases (ah : Aheads) : Releases := by
  intro _ G g w s ds p q γ n l e e' r hG W J N h fresh
  obtain ⟨C, D, v, x', hC, hD, hx', hb, no, E, he, he', seat, en⟩ := h.opened r
  rw [no] at fresh
  obtain ⟨y, hy, ω, hω, x, hx, x'', hx'', R⟩ := N.recs C (List.mem_of_getElem? hC)
  obtain rfl : x' = x'' := Option.some.inj (hx'.symm.trans hx'')
  generalize e.party = j at *
  have u := head_under (C := C) r
  have h0 := head_at (C := C) r
  have re : s.Reached C j (head C r) := ⟨u, seat, fun h => absurd h.2 (by omega), fun n hn => absurd hn (by omega), fun _ _ _ h => absurd h (by omega),
    fun h => absurd h.1.2 (by omega)⟩
  set e₀ : Entry G := ⟨j, head C r, C.no, C.of, C.told, D.raw j + v j⟩
  let e₁ (z : Vals) : Entry G := ⟨j, head C r, C.no, C.of, C.told, D.raw j + x.2 j + Pi.single .wideMask z⟩
  have right : onBox G g ((Sim.addLate (e'.rehead r) >>= fun e₁ => State.enter Sim.freeHooks e₁ (s.down γ l)) n) l =
      (fixed g (e₀.draw (plainHooks midWide State.ideal))).bind fun z => onBox G g (State.enter Sim.freeHooks (e₁ z) (s.down γ l) n) l := by
    rw [he']
    show onBox G g (Sim.addLate _ n >>= _) l = _
    rw [onBox_bind, add_law, PMF.bind_map]
    refine congrArg _ (funext fun z => ?_)
    show onBox G g (State.enter Sim.freeHooks _ (s.down γ l) n) l = _
    rw [add_assoc, enter_trim_add]
    simp only [trim_runNo, trim_transcript, trim_party, Option.mem_def.1 hy, Option.mem_def.1 hω, Option.bind_some, Option.map_some, Option.getD_some, e₁,
      R.due j seat fresh]
    rw [← add_assoc, add_right_comm, add_assoc (D.raw j)]; rfl
  have fl : e₀.flow = C.flow g j (head C r) := entry_flow W.tidy hC u h0 rfl rfl rfl
  rw [right, he, enter_trim, enter_eq, fixed_bind]
  intro F F' H
  rw [Up.mean_bind, Up.mean_bind]
  refine Up.mean_mono _ fun z hz => ?_
  have zero := wide_zero e₀ hz
  have run : (s.down γ l).add ((e₁ z).run (s.down γ l) 0) = (s.add (e₀.run s z)).down γ l := by
    have := J.due C.no D C _ hD hC hx j seat fresh
    simp only [State.add, State.down, List.map_append, List.map_singleton, Entry.run, OnlineRun.less]
    congr 6
    show fill C.t j (((s.down γ l).share C.t j).getD 0) (_ + _) + _ = fill C.t j ((s.share C.t j).getD 0) (D.raw j + v j) + _ - γ C.no j
    rw [fill_down W hD hb seat, fill_share W hD hb seat, ← E, fill_wide (t := C.t) zero, this, Pi.single_zero, add_zero, add_sub_right_comm]
  obtain ⟨γ', n', l', e1, J', N'⟩ := settle_link ah hG W J N hC (add_get s (e₀.run s z)) rfl re
    (fun new => base_of_new hb new ▸ en) rfl rfl
    ⟨fun b hb => ⟨b, List.mem_append_left _ hb, rfl, rfl, id⟩, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩
    (fun h => absurd h (by show ¬ 4 ≤ C.at (head C r); omega))
    (fun _ h => absurd (h.trans_eq h0) (not_le.2 (UpTag.lag_pos (by decide)))) nofun
    fun _ => ⟨fun ⟨b, hb, e1, e2, _⟩ => fresh b hb e1 e2, z, congrArg (· + _) ((fill_share W hD hb seat _).trans E.symm)⟩
  have e2 := fixed_settle g midWide (pad := State.ideal) e₀.flow _ (add_get s (e₀.run s z))
  have e3 : State.enter Sim.freeHooks (e₁ z) (s.down γ l) = State.settle Sim.freeHooks s.runs.length e₀.flow ((s.add (e₀.run s z)).down γ l) := by
    have : (e₁ z).draw Sim.freeHooks = pure 0 := by unfold Entry.draw; split <;> rfl
    rw [enter_eq, this, pure_bind, run, less_runs, List.length_map]; rfl
  rw [e3, e2, fl, Up.mean_pure]
  refine (H _ _ _ _ _ ?_ J' N').trans_eq ((congrArg (avg · F') e1).trans (Up.mean_pure ..)).symm
  exact (PMF.mem_support_bind_iff ..).2 ⟨z, hz, by rw [e2, fl]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
end MoulinHelped.Adaptive.Link
