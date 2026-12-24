import Refine.GraupelReshare.Marked.Proof.Link
import Refine.GraupelReshare.Proof.Game
import Graupel.Reshare.Last.Main
/-! # The game with the last call: a step, a run, and the bound -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Deployment (vector)
open MeasureTheory
namespace Deployment
open Refine.GraupelReshare.Field GameSign
open Refine.Graupel.Deployment (fixed_map')
variable {D : Deployment} {W : Tables} {g : D.Marking W} {u : D.Notes} {h : D.Model'} {i : Seat D.L} {r : ℕ} {x : Command D.τ ⊕ Sent}

/-- The relay's notes after a step with the reply y and the record w. -/
def Notes.after (u : D.Notes) (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Sent) (y : Option (Option Bytes × List (Note D.τ))) (w : D.Record) : D.Notes :=
  { u with
    w := w
    origin := if x.isLeft ∧ y.isSome then update u.origin i (update (u.origin i) r (u.w.offered i)) else u.origin
    came := if ∃ z ∈ y, ∃ k, .key k ∈ z.2 then update u.came i (u.origin i r) else u.came
    began := if x.isLeft ∧ y.isSome then update u.began i (update (u.began i) r ((u.form i).getD [])) else u.began
    bound := update u.bound i (match (u.w.sign i.1).run i.2 r, (w.sign i.1).run i.2 r with
      | .opened _, .bound _ rid => update (u.bound i) rid (u.began i r)
      | _, _ => u.bound i) }
theorem after_none : u.after i r x none u.w = u := by cases e : (u.w.sign i.1).run i.2 r <;> simp [Notes.after, e]
theorem filed_run (w : D.Record) (f) : ((w.filed i f).sign i.1).run = (w.sign i.1).run := by simp only [Record.filed, Record.signing, update_self]
theorem model_step : D.modelHost W (.inl (.step i r x)) (u, h) =
    match (act (u.w.filed i (u.file i x)) i r x).refile i (u.w.sign i.1).file with
    | .refuse => .pure (none, u, h)
    | .silent w => .pure (some (none, []), u.after i r x (some (none, [])) w, h)
    | .forward y next => (Common.fixed W (D.rules.answer (.step i r y) h.1)).map fun z =>
        let a := z.1.map fun z => (told ((u.w.sign i.1).run i.2 r).signers z.1, z.2)
        (a, u.after i r x a (z.1.elim u.w fun z => next z.1), z.2, Last.noted (kem := D.M.kem) D.F (fun s => (h.1.state s).1) h.2 (.step i r y) z.1) := by
  unfold modelHost hosting
  dsimp only
  rw [host_act]
  cases act (u.w.filed i (u.file i x)) i r x with
  | refuse => exact congrArg (fun v => PMF.pure (none, v, h)) ((congrArg (u.after i r x none) (filed_back _)).trans after_none)
  | silent w => rfl
  | forward y next =>
    simp only [Act.refile]
    rw [serve_map, Common.via_map, Common.via_call, serve_map, serve_call]
    erw [fixed_map', fixed_map', fixed_map', fixed_map', PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext ?_)
    rintro ⟨_ | z, c⟩
    · exact congrArg (fun v => (none, u.after i r x none v, _)) (filed_back _)
    · simp only [comp, filed_run u.w]; rfl
theorem code_step : D.codeHost W (.inl (.step i r x)) g =
    if ¬ g.1.log.Corrupt i ∧ (D.modelWith (D.step W)).allows g.1.log i r x ∧ (x.isLeft → ∀ t, ¬ g.1.log.Started i r t) then
      (unif Seed).map fun seed => let y := D.step W i r x seed (g.1.state i)
        (some y.1, ⟨g.1.log.add (.step i r x y.1.1 y.1.2), update g.1.state i y.2, g.1.shared⟩,
          update g.2 i ((D.storing W r x (g.1.state i)).or (g.2 i)))
    else .pure (none, g) := by
  unfold codeHost respond
  dsimp only
  rw [fixed_map']
  erw [show Common.fixed W _ = _ from D.hostC_step W i r x g.1]
  split_ifs
  · refine (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun seed => ?_))
    cases D.storing W r x (g.1.state i) <;> simp
  · exact PMF.pure_map ..

/-- What the relation on records asks after a step that both sides take, or that the code takes alone. -/
theorem Tied.step (t : D.Tied W g u h) (hi : ¬ u.w.corrupt i) (seed) {w' h'} (fresh : x.isLeft → ∀ c, ¬ g.1.log.Started i r c) :
    let y := D.step W i r x seed (g.1.state i); let log := g.1.log.add (.step i r x y.1.1 y.1.2)
    D.Link W ⟨(D.strip W g.1).log.add (.step i r x y.1.1 y.1.2), update (D.strip W g.1).state i (bare i y.2), (D.strip W g.1).shared⟩ w' h'.1 →
    Leaves u.w w' i r → (∀ s ≠ i, h'.1.state s = h.1.state s ∧ h'.2 s = h.2 s) → (D.storing W r x (g.1.state i) = none ∨ Plain y.2 ∧ u.form i = none) →
    Recorded u.w.pub i y.2 (h'.1.state i) (fun r => ∃ c, log.Started i r c) (if ∃ k, .key k ∈ y.1.2 then u.origin i r else u.came i) (u.form i)
      ((D.storing W r x (g.1.state i)).or (g.2 i)) (h'.2 i) →
    D.Tied W (⟨log, update g.1.state i y.2, g.1.shared⟩, update g.2 i ((D.storing W r x (g.1.state i)).or (g.2 i))) (u.after i r x (some y.1) w') h' := by
  intro y log link leaves others filed record
  have hp := t.link.parties i hi
  have hp' := link.parties i (mt (leaves.corrupt i).1 hi)
  simp only [update_self] at hp'
  have := t.next hi ((strip_step ..).symm ▸ link) leaves.pub leaves.corrupt (fun s q c a => (started_add ..).2 (.inr a)) others
    (fr := if x.isLeft then update (u.began i) r ((u.form i).getD []) else u.began i) (fb := match (u.w.sign i.1).run i.2 r, (w'.sign i.1).run i.2 r with
      | .opened _, .bound _ rid => update (u.bound i) rid (u.began i r)
      | _, _ => u.bound i)
    (fun z => filed.elim (fun st => (congrArg (Filed _ _ _) (filing_phases (r := r) hp hp' z)).mp
      (step_filed (t.filed i hi z) (fun l => bare_fresh hp z fun ⟨c, a⟩ => fresh l c a) st))
      fun a => a.2 ▸ a.1.filed ..)
    (origins_step (s := i) (r := r) (x := x) (seed := seed) (t.origins i hi) fun l => bare_runs.symm ▸ (hp.fresh r fun ⟨c, a⟩ => fresh l c a).1) record
  convert this using 1
  simp only [Notes.after, Option.isSome_some, and_true, Option.mem_def, Option.some.injEq, exists_eq_left', update_eq_self,
    show (g.1.state i).offered = u.w.offered i from bare_offered.symm.trans hp.offered]
  split_ifs <;> simp
theorem started_more {S : Scheme D.τ Oracles Oracles.Ans} {l : Log S} (e) (q) : (∃ c, l.Started i q c) → ∃ c, (l.add e).Started i q c :=
  fun ⟨c, o, n, a⟩ => ⟨c, o, n, List.mem_cons_of_mem _ a⟩
/-- A step that stores nothing keeps the records. -/
theorem Tied.kept (t : D.Tied W g u h) (st : D.storing W r x (g.1.state i) = none) (seed) (x' : D.model.State)
    (keep : ∀ q, (∃ c, g.1.log.Started i q c) → (h.1.state i).1.runs q = .idle → x'.2.1.made q = (h.1.state i).2.1.made q ∧ x'.1.runs q = .idle) :
    let y := D.step W i r x seed (g.1.state i)
    Recorded u.w.pub i y.2 x' (fun q => ∃ c, (g.1.log.add (.step i r x y.1.1 y.1.2)).Started i q c)
      (if ∃ k, .key k ∈ y.1.2 then u.origin i r else u.came i) (u.form i) ((D.storing W r x (g.1.state i)).or (g.2 i)) (h.2 i) := by
  intro y
  rw [st, if_neg fun ⟨k, a⟩ => (Deployment.unstored st).2 k a]
  exact (t.records i).next (Deployment.unstored st).1 (started_more _) keep
/-- A forwarded step, given its outcome. -/
theorem Tied.forward (hR : Participants) (t : D.Tied W g u h) (hi : ¬ u.w.corrupt i) (new : x.isLeft → ¬ ∃ c, g.1.log.Started i r c) {y next}
    (cap : D.Capped (x.getLeft?.toList ++ u.w.commands)) (hf : ∀ z, Leaves u.w (next z) i r ∧ (next z).commands = x.getLeft?.toList ++ u.w.commands)
    (hx : (∃ c, x = .inl c ∧ (y = .inl c ∨ y = .inl dummy ∧ ∀ z, u.w.Dead i r → (next z).Dead i r)) ∨
      (∃ b y', x = .inr (.bytes b) ∧ y = .inr y' ∧ ¬ u.w.Dead i r) ∧ act u.w i r x = .forward y next)
    (same : Coupled (fun (s s' : Seed) => let a := D.step W i r x s (g.1.state i)
      D.Same W i r u.w (fun r => ∃ c, g.1.log.Started i r c) next (a.1, bare i a.2) (D.modelStep W (h.1.state i) r y s')) 1 0 (unif Seed) (unif Seed)) :
    Coupled (fun (a : Acts.Reply D (.inl (.step i r x)) × D.Marking W) (b : _ × D.Notes × D.Model') => a.1 = b.1 ∧ D.Tied W a.2 b.2.1 b.2.2) 1 0
      ((unif Seed).map fun seed => let y := D.step W i r x seed (g.1.state i)
        (some y.1, ⟨g.1.log.add (.step i r x y.1.1 y.1.2), update g.1.state i y.2, g.1.shared⟩, update g.2 i ((D.storing W r x (g.1.state i)).or (g.2 i))))
      ((Common.fixed W (D.rules.answer (.step i r y) h.1)).map fun z =>
        let a := z.1.map fun z => (told ((u.w.sign i.1).run i.2 r).signers z.1, z.2)
        (a, u.after i r x a (z.1.elim u.w fun z => next z.1), z.2, Last.noted (kem := D.M.kem) D.F (fun s => (h.1.state s).1) h.2 (.step i r y) z.1)) := by
  have link := t.link
  have fresh : x.isLeft → ∀ c, ¬ g.1.log.Started i r c := fun l c a => new l ⟨c, a⟩
  have hp : D.SeatRel W i (bare i (g.1.state i)) (h.1.state i) u.w fun r => ∃ c, g.1.log.Started i r c := link.parties i hi
  have left : y.isLeft → x.isLeft := fun e => by
    rcases hx with ⟨c, rfl, -⟩ | ⟨⟨b, _, -, rfl, -⟩, -⟩
    exacts [rfl, nomatch e]
  have hM : ¬ h.1.log.Corrupt i ∧ D.rules.allows h.1.log i r y ∧ (y.isLeft → ∀ c, ¬ h.1.log.Started i r c) := by
    refine ⟨fun e => hi ((link.corruptM i).1 e), D.allows_of _ _ _ _ (D.capped_of ?_ cap), fun e c hc => new (left e) ((link.started i r).2 ⟨c, hc⟩)⟩
    rw [link.commands]
    rcases hx with ⟨c, rfl, rfl | ⟨rfl, -⟩⟩ | ⟨⟨b, _, rfl, rfl, -⟩, -⟩
    exacts [.cons (.inl rfl) link.modelCommands, .cons (.inr rfl) link.modelCommands, link.modelCommands]
  rw [D.answerM_pos W i r y h.1 hM]
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) (PMF.map_comp _ _ _)) (Coupled.map (same.mono (fun s s' e => ⟨congrArg some e.1, ?_⟩) le_rfl le_rfl))
  have hn : (D.step W i r x s (g.1.state i)).1.2 = (D.modelStep W (h.1.state i) r y s').1.2 := congrArg Prod.snd e.1
  have said : (told ((u.w.sign i.1).run i.2 r).signers (D.modelStep W (h.1.state i) r y s').1.1, (D.modelStep W (h.1.state i) r y s').1.2) = _ := e.1.symm
  dsimp only [comp, Option.map, Option.elim]
  rw [said]
  have lk := D.link_step W link i r x y ((D.step W i r x s (g.1.state i)).1, bare i (D.step W i r x s (g.1.state i)).2)
    (D.modelStep W (h.1.state i) r y s') _ (hf _).1 (hf _).2 ((hf _).2 ▸ cap) hn ?_ e.2 (fun o v e1 e2 => ?_) fun v z e1 e2 => ?_
  · have others (j) (ne : j ≠ i) : Last.noted (kem := D.M.kem) D.F (fun s => (h.1.state s).1) h.2 (.step i r y)
        (some (D.modelStep W (h.1.state i) r y s').1) j = h.2 j := by
      rcases Out.Late.noted_cases (kem := D.M.kem) D.F (fun s => (h.1.state s).1) h.2 i r y _ with e | ⟨_, _, _, _, _, _, _, _, -, -, -, e⟩ <;> rw [e]
      exact update_of_ne ne ..
    by_cases st : D.storing W r x (g.1.state i) = none
    · refine t.step hi s (h' := (_, _)) fresh lk (hf _).1 (fun j ne => ⟨update_of_ne ne .., others j ne⟩) (.inl st) ?_
      rcases Out.Late.noted_cases (kem := D.M.kem) D.F (fun s => (h.1.state s).1) h.2 i r y (some (D.modelStep W (h.1.state i) r y s').1) with
        e' | ⟨_, _, _, _, _, _, _, _, rfl, e', -⟩
      · simp only [update_self]
        erw [e']
        exact t.kept st s _ fun q a idle => model_keeps (r := r) y q idle fun l z => new (left l) (z ▸ a)
      · refine ((Deployment.unstored (s := i) (seed := s) st).2 (h.1.state i).1.table.pk ?_).elim
        rw [hn]
        show _ ∈ Reshare.notes _ (D.modelStep W (h.1.state i) r _ s').1.1
        rw [congrArg Prod.fst (Option.some.inj e')]
        exact List.mem_singleton_self _
    · obtain ⟨k, st⟩ := Option.ne_none_iff_exists'.1 st
      obtain ⟨b, q, me, rfl, hw, len, ⟨l, due⟩, none', -, later, all⟩ := stores hR hp (t.origins i hi) st
      rcases hx with ⟨c, ⟨⟩, -⟩ | ⟨-, ha⟩
      simp only [act, hw, if_neg hi, if_neg (not_lt.2 len)] at ha
      obtain ⟨l', e', due'⟩ := some'_eq (P := D.Due q me b .seven) ⟨l, due⟩
      rw [e'] at ha
      obtain ⟨rfl, -⟩ := Act.forward.inj ha
      obtain ⟨key, filed', record⟩ := all l' due' s s' h.2 (fun s => (h.1.state s).1) rfl
      refine t.step hi s (h' := (_, _)) fresh lk (hf _).1 (fun j ne => ⟨update_of_ne ne .., others j ne⟩) (.inr ⟨filed', t.unstored none'⟩) ?_
      simp only [update_self, if_pos key, st, t.unstored none', Option.some_or]
      have began : ∃ c, g.1.log.Started i r c := by_contra fun n => by simp [(hp.fresh r n).2.2] at hw
      exact record.next rfl (fun q a => started_more _ q (by
        by_cases e : q = r
        exacts [e ▸ began, by rwa [update_of_ne e] at a])) fun _ _ a => ⟨rfl, a⟩
  · rcases hx with ⟨c, rfl, rfl | ⟨rfl, hd⟩⟩ | ⟨⟨b, y', rfl, rfl, hd⟩, -⟩
    · exact .inl ⟨c, c, rfl, rfl, new rfl, .inl rfl⟩
    · exact .inl ⟨c, dummy, rfl, rfl, new rfl, .inr ⟨rfl, hn.trans rfl, hd _ (hp.dead (new rfl))⟩⟩
    · exact .inr ⟨_, y', rfl, rfl, by_contra fun n => hd (hp.dead n), hd⟩
  · subst e1
    rcases hx with ⟨c, -, e | ⟨e, -⟩⟩ | ⟨⟨b, _, rfl, -⟩, ha⟩
    · cases e
    · cases e
    · obtain rfl := Sent.bytes.inj (D.openers_bytes W hp ha e2)
      exact ⟨_, rfl, (congrArg Prod.fst e.1).trans (by rw [e2]; rfl)⟩
  · subst e1
    rcases hx with ⟨c, -, e | ⟨e, -⟩⟩ | ⟨⟨b, _, rfl, -⟩, ha⟩
    · cases e
    · cases e
    · obtain ⟨e3, hd⟩ := D.values_bytes W hp ha e2
      obtain rfl := Sent.bytes.inj e3
      exact ⟨⟨_, rfl, (congrArg Prod.fst e.1).trans (by rw [e2]; rfl)⟩, show (next _).Dead i r by rw [e2]; exact hd⟩
/-- A request for a key file at a later committee. -/
theorem Tied.file (hP : Parties) (hR : Participants) (t : D.Tied W g u h) (hi : ¬ u.w.corrupt i) (new : x.isLeft → ¬ ∃ c, g.1.log.Started i r c)
    (later : i.1 ≠ 0) (file : ∃ msg, KeyFile u.w.pub.1.pk i x msg) :
    Coupled (fun a b => a.1 = b.1 ∧ D.Tied W a.2 b.2.1 b.2.2) 1 0 (D.codeHost W (.inl (.step i r x)) g) (D.modelHost W (.inl (.step i r x)) (u, h)) := by
  have link := t.link
  have fresh : x.isLeft → ∀ c, ¬ g.1.log.Started i r c := fun l c a => new l ⟨c, a⟩
  have hp : D.SeatRel W i (bare i (g.1.state i)) (h.1.state i) u.w fun r => ∃ c, g.1.log.Started i r c := link.parties i hi
  have table : (g.1.state i).sign.table = u.w.pub.1 := bare_table.symm.trans hp.loaded
  have allowed (cap : D.Capped (x.getLeft?.toList ++ u.w.commands)) : ¬ g.1.log.Corrupt i ∧ (D.modelWith (D.step W)).allows g.1.log i r x ∧
      (x.isLeft → ∀ c, ¬ g.1.log.Started i r c) := ⟨fun e => hi ((link.corruptC i).1 e), (D.allowsC W _ _ _ _).2 (link.commands ▸ cap), fresh⟩
  obtain ⟨msg, c, hh, S, aux, rfl, hc, head⟩ := file
  obtain ⟨⟨rid, I⟩, rfl⟩ : ∃ z, aux = .inr z := by
    unfold signed at hc
    split at hc
    · cases hc
    · split_ifs at hc; cases hc; exact ⟨_, rfl⟩
    · cases hc
  have hq : D.request u.w.pub.1.pk c = none := by unfold signed at hc; split at hc <;> first | rfl | cases hc
  have files := (t.filed i hi later).2
  have bared : (bare i (g.1.state i)).sign = dress (alloc.vec.Vec.new U8) (bare i (g.1.state i)).sign.share (g.1.state i).sign := by
    simp only [bare, if_neg later]; rfl
  generalize ef : u.file i (.inl c) = f
  obtain rfl : f = u.bound i rid := by rw [← ef, Notes.file, if_neg later]; simp only [Sum.getLeft?, Option.bind, hc]
  have ek : (g.1.state i).ek = u.w.pub.2 := (show (bare i (g.1.state i)).ek = _ by unfold bare; split <;> rfl).symm.trans hp.ek.2
  have code (seed) : D.step W i r (.inl c) seed (g.1.state i) = D.signOut W i r (.inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩)) seed (g.1.state i) := by
    unfold Deployment.step
    simp only [table, hq, hc, Option.elim]; rfl
  have own : (u.w.filed i (u.bound i rid)).sign i.1 = { u.w.sign i.1 with file := u.bound i rid } := update_self ..
  have passes : D.Passes (u.w.filed i (u.bound i rid)) i c ↔ ((u.w.sign i.1).ready i.2 rid).isSome ∧ msg.length + 321 ≤ Usize.max ∧ msg = u.bound i rid := by
    simp [Passes, show (u.w.filed i (u.bound i rid)).pub = u.w.pub from rfl, hq, hc, own, Refine.Graupel.Deployment.Passes, head]
  let w' : D.Record := { u.w with commands := c :: u.w.commands }
  let next : Output ⊕ Reply Capsule → D.Record := fun
    | .inl o => w'.signing i (·.next i.2 r (.inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩)) o)
    | .inr (.greeting ..) => w'.put i r none
    | .inr _ => w'
  have acts : (act (u.w.filed i (u.bound i rid)) i r (.inl c)).refile i (u.w.sign i.1).file = if ¬ D.Capped (c :: u.w.commands) then .refuse
      else if ¬ D.Passes (u.w.filed i (u.bound i rid)) i c then .forward (.inl dummy) fun _ => w' else .forward (.inl c) next := by
    have back : Record.filed { u.w.filed i (u.bound i rid) with commands := c :: u.w.commands } i (u.w.sign i.1).file = w' := by
      simp [Record.filed, Record.signing, w']
    simp only [act, show (u.w.filed i (u.bound i rid)).commands = u.w.commands from rfl, show (u.w.filed i (u.bound i rid)).pub = u.w.pub from rfl, hq, hc]
    split_ifs
    swap; · exact congrArg _ (funext fun _ => back)
    swap; · rfl
    refine congrArg (Act.forward _) (funext ?_)
    rintro (o | o)
    · exact signing_filed _ _ (·.next i.2 r _ o) fun _ _ => next_filed ..
    · cases o <;> first | exact back | simp [Record.filed, Record.signing, Record.put, w', next]
  rw [code_step, model_step, ef, acts]
  by_cases cap : D.Capped (c :: u.w.commands)
  swap
  · rw [if_pos cap, if_neg]
    exacts [.pure ⟨rfl, t⟩, fun a => cap (link.commands ▸ (D.allowsC W g.1.log i r (.inl c)).1 a.2.1)]
  rw [if_neg (not_not.2 cap), if_pos (allowed cap)]
  by_cases pass : D.Passes (u.w.filed i (u.bound i rid)) i c
  · rw [if_neg (not_not.2 pass)]
    obtain ⟨free, len, mine⟩ := passes.1 pass
    obtain ⟨st, hs⟩ : ∃ st, (h.1.state i).1.held = some st := Option.ne_none_iff_exists'.1 fun e => by simp [((hp.unheld e).2.2.2 rid).2] at free
    obtain ⟨-, a2, -, party, -⟩ := hp.held st hs
    rcases D.action_of W hp c hq with ⟨e, -⟩ | ⟨c', z, e1, e2, e3⟩
    · cases e.symm.trans hc
    cases e1.symm.trans hc
    refine t.forward hR hi new (y := .inl c) (next := next) cap (fun z => ?_) (.inl ⟨c, rfl, .inl rfl⟩)
      ((Coupled.refl _).mono (fun s _ e => e ▸ ?_) le_rfl le_rfl)
    · rcases z with z | z
      · exact ⟨.commands _ (.next _ _), rfl⟩
      · cases z <;> first | exact ⟨.commands _ .refl, rfl⟩ | exact ⟨.commands _ (.put _), rfl⟩
    obtain ⟨b1, b2⟩ := signs hP party (new rfl) bared files s hh S msg rid I (u.w.sign i.1) i.2 rfl rfl (if_neg later) free len mine
    erw [signer_X, D.signer_model W _ st (h.1.state i).2.1.held (e3 _ a2 party.dealt.T party.dealt.N)] at b1 b2
    have share : (D.raw W u.w.pub.2 i r (.inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩)) s (g.1.state i).sign).2.share = (g.1.state i).sign.share := step_share ..
    dsimp only
    rw [code, signOut, ek]
    rw [Same, D.model_sign W hs e2]
    refine ⟨?_, ?_⟩
    · have b1' : (D.raw W u.w.pub.2 i r (.inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩)) s (g.1.state i).sign).1 = _ := b1
      dsimp only
      rw [b1']
      refine Prod.ext rfl ?_
      dsimp only
      generalize (value _ s (_root_.Graupel.step st r z)).1 = o
      cases o <;> rfl
    · have := seat_of_party hp hs (started_update (r := r)) (c :: u.w.commands) _ _ b2 rfl (Refine.Graupel.Deployment.next_file ..) fun q hq' =>
        (Refine.Graupel.Deployment.next_other _ _ _ _ _ q fun e => hq' (e ▸ (hp.fresh r (new rfl)).2.2)).trans (hp.either q hq')
      refine (congrArg (D.SeatRel W i · _ _ _) ?_).mp this
      simp only [bare, if_neg later, share, ek]
      rfl
  · rw [if_pos pass]
    refine t.forward hR hi new (y := .inl dummy) (next := fun _ => w') cap (fun _ => ⟨.commands _ .refl, rfl⟩) (.inl ⟨c, rfl, .inr ⟨rfl, fun _ d => d⟩⟩)
      ((Coupled.refl _).mono (fun s _ e => e ▸ ?_) le_rfl le_rfl)
    have : (D.signer W u.w.pub.2 i.1).step (D.X W).toExt r (.inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩)) s (g.1.state i).sign = ((none, []), (g.1.state i).sign) := by
      cases hs : (h.1.state i).1.held with
      | none => exact step_empty _ _ _ _ _ _ (bare_none (hp.unheld hs).2.1) ((unheld hp hs).1 r) (unheld hp hs).2.1
      | some st => exact D.signer_X W u.w.pub.2 i.1 ▸ refuses hP (hp.held st hs).2.2.2.1 (new rfl) bared files s hh S msg rid I head fun a b e => pass (passes.2 ⟨a, b, e⟩)
    have out : D.step W i r (.inl c) s (g.1.state i) = ((none, []), g.1.state i) := by rw [code, signOut, raw, ek, this, ← ek]; rfl
    dsimp only
    rw [out, Same, D.model_refused W (y := .inl dummy) (.inl rfl)]
    exact ⟨rfl, seat_mono hp (started_update (r := r)) _⟩
theorem step_coupled (hP : Parties) (hR : Participants) (t : D.Tied W g u h) :
    Coupled (fun a b => a.1 = b.1 ∧ D.Tied W a.2 b.2.1 b.2.2) 1 0 (D.codeHost W (.inl (.step i r x)) g) (D.modelHost W (.inl (.step i r x)) (u, h)) := by
  have stay : Coupled (fun (a : Acts.Reply D (.inl (.step i r x)) × D.Marking W) (b : _ × D.Notes × D.Model') => a.1 = b.1 ∧ D.Tied W a.2 b.2.1 b.2.2)
      1 0 (.pure (none, g)) (.pure (none, u, h)) := .pure ⟨rfl, t⟩
  have link := t.link
  have barred (hg : u.w.corrupt i ∨ x.isLeft ∧ ∃ c, g.1.log.Started i r c) : D.codeHost W (.inl (.step i r x)) g = .pure (none, g) := by
    rw [code_step, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hg with hg | ⟨hl, c, hc⟩
    exacts [h1 ((link.corruptC i).2 hg), h3 hl c hc]
  by_cases hg : u.w.corrupt i ∨ x.isLeft ∧ ∃ c, g.1.log.Started i r c
  · rw [barred hg, model_step]
    generalize ha : act (u.w.filed i (u.file i x)) i r x = a
    have bad : (u.w.filed i (u.file i x)).corrupt i ↔ u.w.corrupt i := by
      simp only [Record.corrupt, Record.filed, Record.signing, update_self]
    rcases a with _ | w' | ⟨y, next⟩
    · exact stay
    · obtain ⟨⟨z, rfl⟩, c, -⟩ := act_silent ha
      exact (hg.elim (fun e => c (bad.2 e)) fun e => nomatch e.1).elim
    · simp only [Act.refile]
      rw [D.answerM_neg]
      · erw [PMF.pure_map]
        rcases Out.Late.noted_cases (kem := D.M.kem) D.F (fun s => (h.1.state s).1) h.2 i r y none with e | ⟨_, _, _, _, _, _, _, _, -, ⟨⟩, -⟩
        simp only [Option.map_none, Option.elim_none, after_none, e]
        exact stay
      rintro ⟨h1, -, h3⟩
      rcases hg with hg | ⟨hl, hg⟩
      · exact h1 ((link.corruptM i).2 hg)
      · obtain ⟨c, hc⟩ := (link.started i r).1 hg
        refine h3 ?_ c hc
        rcases (act_forward ha).2 with ⟨c, -, -, rfl | ⟨rfl, -⟩⟩ | ⟨b, _, rfl, -⟩
        exacts [rfl, rfl, nomatch hl]
  rw [not_or, not_and] at hg
  obtain ⟨hi, new⟩ := hg
  have fresh : x.isLeft → ∀ c, ¬ g.1.log.Started i r c := fun l c a => new l ⟨c, a⟩
  have hp : D.SeatRel W i (bare i (g.1.state i)) (h.1.state i) u.w fun r => ∃ c, g.1.log.Started i r c := link.parties i hi
  have table : (g.1.state i).sign.table = u.w.pub.1 := bare_table.symm.trans hp.loaded
  by_cases file : i.1 ≠ 0 ∧ ∃ msg, KeyFile u.w.pub.1.pk i x msg
  · exact t.file hP hR hi new file.1 file.2
  rw [model_step, code_step]
  have allowed (cap : D.Capped (x.getLeft?.toList ++ u.w.commands)) : ¬ g.1.log.Corrupt i ∧ (D.modelWith (D.step W)).allows g.1.log i r x ∧
      (x.isLeft → ∀ c, ¬ g.1.log.Started i r c) := ⟨fun e => hi ((link.corruptC i).1 e), (D.allowsC W _ _ _ _).2 (link.commands ▸ cap), fresh⟩
  rw [← act_filed _ fun c e => ?_]
  swap
  · by_cases z : i.1 = 0
    · rw [Notes.file, if_pos z, show u.w.filed i (u.w.sign i.1).file = u.w by simp [Record.filed, Record.signing]]
    · refine and_congr_right' (forall₂_congr fun c' hc => ?_)
      rw [show (u.w.filed i (u.file i x)).sign i.1 = { u.w.sign i.1 with file := u.file i x } from update_self ..]
      rcases c' with _ | _ | ⟨a, S, msg, _ | _⟩ | _ | _ <;> try rfl
      have no : msg.head? ≠ some 255 := fun y => file ⟨z, msg, c, a, S, _, e, hc, y⟩
      simp [Refine.Graupel.Deployment.Passes, no]
  have bared (seed) : D.step W i r x seed (bare i (g.1.state i)) = Prod.map id (bare i) (D.step W i r x seed (g.1.state i)) := by
    by_cases z : i.1 = 0
    · simp only [Prod.map, bare, if_pos z]; rfl
    cases st : D.storing W r x (g.1.state i) with
    | none => exact step_bare z (fun msg a => file ⟨z, msg, table ▸ a⟩) st
    | some k =>
      obtain ⟨b, q, me, -, -, -, ⟨l, due⟩, -, plain, -, all⟩ := stores hR hp (t.origins i hi) st
      rw [plain.bare]
      exact Prod.ext rfl (all l due seed seed h.2 (fun _ => _) rfl).2.1.bare.symm
  cases ha : act u.w i r x with
  | refuse =>
    rw [if_neg]; · exact stay
    rintro ⟨h1, h2, -⟩
    rcases act_refuse ha with ⟨c, rfl, hc⟩ | ⟨-, hc⟩
    exacts [hc (link.commands ▸ (D.allowsC W _ _ _ _).1 h2), hi hc]
  | silent w' =>
    obtain ⟨⟨z, rfl⟩, -, hf, hc, hd⟩ := act_silent ha
    have st : D.storing W r (.inr z) (g.1.state i) = none := Option.eq_none_iff_forall_ne_some.2 fun k st => by
      obtain ⟨b, q, me, ⟨⟩, hw, len, due, -⟩ := stores hR hp (t.origins i hi) st
      obtain ⟨l, e, -⟩ := some'_eq due
      simp only [act, hw, if_neg hi, if_neg (not_lt.2 len), e] at ha
      cases ha
    have hk (seed : Seed) : (D.step W i r (.inr z) seed (bare i (g.1.state i))).1 = (none, []) ∧
        D.SeatRel W i (D.step W i r (.inr z) seed (bare i (g.1.state i))).2 (h.1.state i) w' fun r => ∃ c, g.1.log.Started i r c := by
      by_cases e : (∃ d, z = .offer d) ∨ u.w.runs i r ≠ none
      · exact D.run_silent W hp hR z e ha seed
      · rw [not_or, not_exists, not_not] at e
        exact D.sign_silent W hp hP z e.1 e.2 ha seed
    rw [if_pos (allowed link.capped)]
    dsimp only
    rw [← PMF.map_const (unif Seed)]
    refine Coupled.map ((Coupled.refl _).mono (fun s _ _ => ?_) le_rfl le_rfl)
    obtain ⟨a, b⟩ := hk s
    rw [bared s] at a b
    have a' : (D.step W i r (.inr z) s (g.1.state i)).1 = (none, []) := a
    refine ⟨congrArg some a', ?_⟩
    have := t.step hi s (w' := w') (h' := h) fresh (by rw [a']; exact D.link_local W link i r z _ w' hf hc hd b) hf (fun _ _ => ⟨rfl, rfl⟩)
      (.inl st) (t.kept st s _ fun _ _ a => ⟨rfl, a⟩)
    rw [a'] at this ⊢
    exact this
  | forward y next =>
    obtain ⟨hf, hx⟩ := act_forward ha
    have cap : D.Capped (x.getLeft?.toList ++ u.w.commands) := by
      rcases hx with ⟨c, rfl, hc, -⟩ | ⟨b, _, rfl, -⟩
      exacts [hc, link.capped]
    rw [if_pos (allowed cap)]
    refine t.forward hR hi new cap hf (hx.imp (fun ⟨c, a, _, b⟩ => ⟨c, a, b⟩) fun ⟨b, y', a, c, _, d⟩ => ⟨⟨b, y', a, c, d⟩, ha⟩)
      ((D.seat_forward W hP hR hp ha ⟨new, fun e => ?_⟩).of_map.mono (fun s s' e => ?_) le_rfl le_rfl)
    · rcases hx with ⟨c, rfl, -⟩ | ⟨b, _, rfl, -, -, hd⟩
      exacts [rfl, (hd (hp.dead e)).elim]
    · rw [bared s] at e; exact e
end Deployment
end Refine.GraupelReshare
