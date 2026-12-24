import Gyre.Records.Proof.FollowTags
import Gyre.Records.Proof.FollowStill
/-! # Calls of the oracle, and the moves enrol, draw, status, attest, answer and start -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}
theorem forall₂_some {β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {a} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih => exact (List.mem_cons.1 ha).elim (fun e => ⟨_, .head _, e ▸ r⟩) fun h => let ⟨b, hb, r⟩ := ih h; ⟨b, .tail _ hb, r⟩
theorem tri_on {D} {c : Sim p π α} (b : Blind c) {st post} (e : Same s.state st) (h : Tri g D c s post) :
    Tri g D c (s.on st) fun _ _ => True := by unfold Tri; rw [(b s st e).1]; exact Path.map h fun _ _ => trivial
/-- The conditions of a start, given the verdict on the new record. -/
def Admits (st : State p π) (i : Party p) (job : Job p π) (ok : Prop) : Prop :=
  st.procs.length < p.procs ∧ ok ∧ job.com.Ok ∧ i ∈ job.com.members ∧ ∀ n ∈ job.name, (st.stored i n).isSome
def begun (b : State p π) (i : Party p) (job : Job p π) (a : Slot π) (y : (π.kem.EK × π.kem.DK) × Option π.sig.Sig) : Sent p π × State p π :=
  ({ ek := some y.1.1, sigs := fun _ => y.2 },
    { b with procs := b.procs ++ [⟨i, job, a, y.1, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, []⟩] })
def greet (enc : Text p π → Bytes) (n : ℕ) (i : Party p) (job : Job p π) : Code p π ((π.kem.EK × π.kem.DK) × Option π.sig.Sig) := do
  let e ← closed π.kem.keygen
  pure (e, ← use (.sign i (enc (.hello n job e.1))))
def vet (enc : Text p π → Bytes) (job : Job p π) (links : Sigs p π) : Code p π Prop :=
  job.fresh.elim (pure True) fun x => checkRecord enc x.1 x.2 links
/-- The code of a start, which reads the state only through the conditions `P` and the number `n`. -/
def opening (enc : Text p π → Bytes) (P : Prop → Prop) (n : ℕ) (i : Party p) (job : Job p π) (links : Sigs p π) :
    Code p π (Option ((π.kem.EK × π.kem.DK) × Option π.sig.Sig)) :=
  vet enc job links >>= fun ok => if P ok then some <$> greet enc n i job else pure none
theorem drive_opening {st : State p π} {i job links a} (h : st.seeds.slot (· = (i, Job.purpose job, job.record.keys i)) = some a) :
    drive enc Γ H E (.start i job links) st =
      (fun o => o.elim ({}, st) (begun st i job a)) <$> opening enc (Admits st i job) st.procs.length i job links := by
  rw [drive_start, h, opening, map_bind, Option.elim_some]
  refine congrArg (vet enc job links >>= ·) (funext fun ok => ?_)
  by_cases c : Admits st i job ok
  · rw [if_pos c, if_pos (by exact c)]; simp only [greet, begun, map_bind, map_pure, Option.elim]
  · rw [if_neg c, if_neg (by exact c)]; rfl
theorem stored_bare (a : State p π) (i n) : (a.bare.stored i n).isSome = (a.stored i n).isSome := by
  simp [State.stored, State.bare, List.find?_map, Function.comp_def]
theorem admits_bare {a b : State p π} (e : b.bare = a.bare) (i job) : Admits b i job = Admits a i job := by
  have l : b.procs.length = a.procs.length := by simpa [State.bare] using congrArg (·.procs.length) e
  funext ok; simp only [Admits, l, ← stored_bare a, ← stored_bare b, e]
theorem still_vet {wd} (job links) : Still (reader g z wd ω gf) s (vet enc job links)
    (· = job.fresh.elim True fun x => checked z enc s.book x.1 x.2 links) := by
  unfold vet; cases job.fresh; exacts [.pure rfl, still_checkRecord _ _ _]
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (nb : ¬ s.Bad)
include T in
theorem step_oracle (x : In p π) : Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inl x)) s)
    (rgt g ω Γ H E (respond z enc Γ H E keys (.inl x)) (s', t)) := by
  have := couple_blind (ω := ω) (Γ := Γ) (H := H) (E := E) (Blind.read z (widthOf Γ H E) False x s _ T.same).1 (Tri.read T.listed T.shows False x)
  rw [← T.twin] at this
  refine this.mono ?_ le_rfl le_rfl
  rintro r _ ⟨rfl, m, -⟩; exact .inr ⟨rfl, T.grown m⟩
include inj T
theorem step_enrol (i a) : Couples g z keys ω gf enc Γ H E s s' t (.enrol i a) :=
  step_plain (mv := .enrol i a) inj T (by simp [Move.kind]) rfl (by simp) (core := use (.enrol i a)) (fL := fun _ => ({}, s.state)) (fR := fun _ => ({}, s'.state))
    (by rw [sieved_eq (by simp) (by simp) (by simp)]; rfl) (by rw [sieved_eq (by simp) (by simp) (by simp)]; rfl) (.use _)
    fun _ _ m gd => ⟨rfl, T.stay m gd⟩
theorem plain_idle {mv : Move p π} (hk : mv.kind ≠ 3) (ha : ahead mv = pure ()) (hd : ∀ n τ, mv ≠ .disclose n τ) {o}
    (eL : drive enc Γ H E (sieved s mv) s.state = pure (o, s.state)) (eR : drive enc Γ H E (sieved s mv) s'.state = pure (o, s'.state)) :
    Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inr mv)) s) (rgt g ω Γ H E (Prod.fst <$> shadowed z enc Γ H E mv) (s', t)) :=
  step_plain inj T hk ha hd (core := pure ()) (fL := fun _ => (o, s.state)) (fR := fun _ => (o, s'.state)) eL eR trivial
    fun _ _ m gd => ⟨rfl, T.stay m gd⟩
theorem step_draw (i v) : Couples g z keys ω gf enc Γ H E s s' t (.draw i v) := by
  have sv : sieved s (.draw i v) = .draw i v := sieved_eq (by simp) (by simp) (by simp)
  have sd := T.seeds
  by_cases c : i ∉ p.C ∧ (∀ x ∈ s.state.seeds, ¬ (x.1 = i ∧ x.2.1 = v)) ∧ s.state.seeds.length < π.slots
  swap
  · exact plain_idle (mv := .draw i v) inj T (by simp [Move.kind]) rfl (by simp) (o := {}) (by rw [sv, drive_draw, dif_neg c])
      (by rw [sv, drive_draw, dif_neg (by rwa [sd])])
  let f (a : State p π) (y : π.kem.EK × Option π.sig.Sig) : Sent p π × State p π :=
    ({ ek := some y.1, sigs := fun _ => y.2 }, { a with seeds := s.state.seeds ++ [(i, v, y.1)] })
  refine step_plain (mv := .draw i v) inj T (by simp [Move.kind]) rfl (by simp)
    (core := use (.key ⟨_, c.2.2⟩) >>= fun (ek : π.kem.EK) => (ek, ·) <$> use (.sign i (enc (.link v ek)))) (fL := f s.state) (fR := f s'.state)
    (by rw [sv, drive_draw, dif_pos c]; rfl) (by
      rw [sv, drive_draw, dif_pos (by rwa [sd]), show (⟨s'.state.seeds.length, _⟩ : Slot π) = ⟨_, c.2.2⟩ from Fin.ext (congrArg List.length sd), sd]; rfl)
    (.bind (.use _) fun _ => .map _ (.use _)) fun y u m gd => ⟨rfl, ?_⟩
  refine T.side m (st := (f s.state y).2) (st' := (f s'.state y).2) rfl rfl gd (later_same (s' := (f s.state y).2) rfl (List.prefix_append ..)) ⟨?_, T.bare.2⟩ T.diskW
  have := T.bare.1; simp only [State.bare, State.mk.injEq, f] at this ⊢; exact ⟨this.1, this.2.1, trivial, trivial⟩
theorem step_status (n) : Couples g z keys ω gf enc Γ H E s s' t (.status n) := by
  have sv : sieved s (.status n) = .status n := sieved_eq (by simp) (by simp) (by simp)
  cases hx : s.state.procs[n]? with
  | none =>
    exact plain_idle (mv := .status n) inj T (by simp [Move.kind]) rfl (by simp) (o := {}) (by rw [sv]; simp only [drive, Move.proc, hx])
      (by rw [sv]; simp only [drive, Move.proc, T.none' hx])
  | some x =>
    obtain ⟨v, hv⟩ := T.proc' hx
    have d (a : State p π) : (a.disk.filter (·.1 = x.party)).map (·.2.1) = (a.bare.disk.filter (·.1 = x.party)).map (·.2.1) := by
      simp [State.bare, List.filter_map, Function.comp_def]
    refine plain_idle (mv := .status n) inj T (by simp [Move.kind]) rfl (by simp)
      (o := { script := x.script, halted := x.halted, names := (s.state.disk.filter (·.1 = x.party)).map (·.2.1) }) (by rw [sv]; simp only [drive, Move.proc, hx]) ?_
    rw [sv]; simp only [drive, Move.proc, hv]; rw [d, T.bare.1, ← d]
variable [Countable π.kem.EK]
include G nb
theorem step_attest (n y) : Couples g z keys ω gf enc Γ H E s s' t (.attest n y) := by
  have sv : sieved s (.attest n y) = .attest n y := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .attest n y) G T nb trivial (fun a b _ => plain_idle (mv := .attest n y) inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  rw [sv] at eL eR; unfold step at eL eR
  generalize place Γ H E s.state x = c at eL; generalize place Γ H E s'.state _ = c' at eR
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'; dsimp only at eL eR
  split_ifs at eL eR
  · exact step_plain (mv := .attest n y) inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) (.use _) fun _ _ m gd => ⟨rfl, T.stay m gd⟩
  · exact plain_idle (mv := .attest n y) inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR)
theorem step_answer (n l σ) : Couples g z keys ω gf enc Γ H E s s' t (.answer n l σ) := by
  have sv : sieved s (.answer n l σ) = .answer n l σ := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .answer n l σ) G T nb trivial (fun a b _ => plain_idle (mv := .answer n l σ) inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  rw [sv] at eL eR; unfold step at eL eR
  generalize place Γ H E s.state x = c at eL; generalize place Γ H E s'.state _ = c' at eR
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'; dsimp only at eL eR
  cases hw : x.own.bind (·.wires l) with
  | none => rw [hw] at eL eR; exact plain_idle (mv := .answer n l σ) inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR)
  | some w =>
    rw [hw] at eL eR
    let core : Code p π (Sent p π) := do
      if ¬ (← signedBy enc l (.objection (x.job.record.keys l) x.party) (some σ)) then return {}
      let e := π.wrap (M.2 l) (x.coins l)
      pure { ct := some e.1, keys := [← masked true e (x.job, M.1) x.party l w.kappa (x.out l)] }
    refine step_plain (mv := .answer n l σ) inj T (by simp [Move.kind]) rfl (by simp) (core := core) (fL := (·, s.state)) (fR := (·, s'.state))
      ?_ ?_ (.bind (.signedBy ..) fun _ => ?_) fun o u m gd => ⟨rfl, T.stay m gd⟩
    · rw [sv, eL]; simp only [core, Option.elim, map_bind]; congr 1; funext b; split <;> simp
    · rw [sv, eR]; simp only [core, Option.elim, map_bind]; congr 1; funext b; split <;> simp
    · split; exact .pure _; exact .bind (.map _ (.ask _ trivial)) fun _ => .pure _
omit G in
theorem step_start (i job links) : Couples g z keys ω gf enc Γ H E s s' t (.start i job links) := by
  unfold Couples mimic
  rw [host_other (by simp [Move.kind])]; unfold driveSim
  rw [lft_get, show ahead (.start i job links) = (fun _ => ()) <$> (task job).run from rfl, bind_map_left, lft_bind, rgt_bind]
  have := couple_blind (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t) (Blind.task job s _ T.same).1 (Tri.task T.listed job)
  rw [← T.twin] at this
  refine coupled_bind this ?_
  rintro ⟨o, u⟩ _ ⟨rfl, ⟨m, hh, e, -⟩, -⟩
  have T' := T.grown m
  have sv (s : Shadow p π) : sieved s (.start i job links) = .start i job links := sieved_eq (by simp) (by simp) (by simp)
  have ln : s'.state.procs.length = u.state.procs.length := by simpa [State.bare, Shadow.on] using congrArg (·.procs.length) T'.bare.1
  dsimp only at e m T' ⊢; rw [sv, ← m.state]
  cases hs : u.state.seeds.slot (· = (i, job.purpose, job.record.keys i)) with
  | none =>
    have eL : drive enc Γ H E (sieved u (.start i job links)) u.state = (fun _ => ({}, u.state)) <$> pure () := by rw [sv, drive_start, hs]; rfl
    have eR : drive enc Γ H E (sieved u (.start i job links)) (u.on s'.state).state = (fun _ => ({}, s'.state)) <$> pure () := by
      rw [sv, drive_start, T'.seeds, hs]; rfl
    cases o with
    | none => rw [drive_start, hs]; exact Coupled.pure (.inr ⟨rfl, T'⟩)
    | some a =>
      unfold after; dsimp only; rw [lft_bind, rgt_bind, ← congrArg (drive enc Γ H E · u.state) (sv u)]
      refine coupled_bind (couple_shadowed inj T' (by rw [sv]; simp [Move.kind]) eL eR trivial) ?_
      rintro _ _ ⟨y, v, rfl, rfl, mv, -, gd, l⟩
      dsimp only; rw [lft_modify, if_neg (by simp), if_neg (fun h => h rfl)]
      exact Coupled.pure (.inr ⟨rfl, T'.stay mv gd⟩)
  | some sl =>
  have eL := drive_opening (enc := enc) (Γ := Γ) (H := H) (E := E) (links := links) hs
  rcases o with _ | a
  · have st : Still (reader g z (widthOf Γ H E) ω gf) u (drive enc Γ H E (.start i job links) u.state) (· = ({}, u.state)) := by
      rw [eL]
      refine .map ((still_vet job links).bind fun ok _ => ?_)
      rw [if_neg fun c => ?_]; · exact .pure rfl
      have tr (n) (hn : n ∈ job.name) : ∃ b, trName u n = some b := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c.2.2.2.2 n hn)
        obtain ⟨b, -, -, hb, -⟩ := forall₂_some T'.disk (stored_mem hv); exact ⟨_, hb⟩
      cases job with
      | keygen => cases e
      | sign n => obtain ⟨b, hb⟩ := tr n rfl; cases e.trans (trTask_sign.2 ⟨b, hb, rfl⟩)
      | reshare n => obtain ⟨b, hb⟩ := tr n rfl; cases e.trans (trTask_reshare.2 ⟨b, hb, rfl⟩)
    rw [lft_bind, lft_still st, PMF.pure_bind]; exact Coupled.pure (.inr ⟨rfl, T'⟩)
  have eR := drive_opening (enc := enc) (Γ := Γ) (H := H) (E := E) (links := links) (st := (u.on s'.state).state) (T'.seeds ▸ hs)
  rw [admits_bare T'.bare.1, show (u.on s'.state).state.procs.length = _ from ln, ← congrArg (drive enc Γ H E · _) (sv u)] at eR
  rw [← congrArg (drive enc Γ H E · _) (sv u)] at eL
  unfold after; dsimp only; rw [lft_bind, rgt_bind, ← congrArg (drive enc Γ H E · u.state) (sv u)]
  refine coupled_bind (couple_shadowed inj T' (by rw [sv]; simp [Move.kind]) eL eR (.bind (by
    unfold vet; cases job.fresh; exacts [.pure _, .checkRecord ..]) fun _ => by
      split; exacts [.map _ (.bind (.closed _) fun _ => .bind (.use _) fun _ => .pure _), .pure _])) ?_
  rintro _ _ ⟨_ | y, v, rfl, rfl, mv, run, gd, l⟩
  · dsimp only; rw [lft_modify, if_neg (by simp), if_neg (fun h => h rfl)]
    exact Coupled.pure (.inr ⟨rfl, T'.stay mv gd⟩)
  obtain ⟨ok, _, r1, r2⟩ := run.bind
  obtain ⟨rfl, -⟩ := still_vet job links _ _ r1
  obtain ⟨c, -⟩ | ⟨-, r2⟩ := r2.ite
  swap; · cases r2.pure.1
  dsimp only; rw [Option.elim_some] at gd l
  rw [lft_modify, if_neg (by simp), if_pos (by simp [begun, Shadow.on]), rgt_bind, rgt_ideal, PMF.pure_bind]
  by_cases b : v.Bad
  · exact Coupled.pure (.inl b)
  have short : u.entries.length < q ^ 16 := mv.entries.length_le.trans_lt (not_le.1 fun c => b (.inl c))
  have io : (idealOn g ω Γ H E (.start i a) t).2 = { t with procs := t.procs ++ [⟨i, a, none, [], false, none⟩] } := by
    simp only [idealOn, moveOn, Reshare.answer, ev_pure]
    refine if_pos ⟨T'.good.drawer (List.mem_of_getElem? (Drawn.slot_eq hs)), T'.length ▸ c.1, ⟨trTask_com e.symm ▸ c.2.2.1, ?_⟩,
      trTask_com e.symm ▸ c.2.2.2.1, fun n hn => ?_⟩
    · cases job with
      | keygen => cases e; trivial
      | sign => obtain ⟨b, -, rfl⟩ := trTask_sign.1 e.symm; trivial
      | reshare => obtain ⟨b, -, rfl⟩ := trTask_reshare.1 e.symm; exact c.2.1.1
    · obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 ((trTask_name e.symm).1.symm.trans hn)
      rw [stored_eq T' short h2]; exact c.2.2.2.2 b h1
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  rw [io]
  have w : Wider u (v.on (begun u.state i job sl y).2) := wider_of_later mv.entries l
  refine T'.update (u := v.on (begun u.state i job sl y).2) (n := u.state.procs.length) mv.entries l mv.listed (fun sid j r hr => ?_) gd ?_ (fun k c => ?_)
    (by simp [begun, Shadow.on, T'.length]) (fun x hx => ?_) (fun _ h => h) (fun _ h => .inl h) (T'.diskW w) (T'.firstW w) fun _ h => .inl (mv.opened ▸ h)
  · obtain ⟨r', hr', rfl⟩ := shadow_dealer.1 hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := State.dealer_iff.1 hr'
    have lt : r'.1 < u.state.procs.length := by
      by_contra d; simp only [begun, Shadow.on] at h2; rw [List.getElem?_append_right (by omega)] at h2
      have := List.mem_singleton.1 (List.mem_of_getElem? h2); simp [this] at h5
    simp only [begun, Shadow.on] at h2; rw [List.getElem?_append_left lt] at h2
    obtain ⟨d1, d, d2, d3⟩ := T'.shows sid j _ (shadow_dealer.2 ⟨r', State.dealer_iff.2 ⟨h1, h2, h3, h4, h5⟩, rfl⟩)
    exact ⟨d1, d, w.sid d2, mv.known ▸ d3⟩
  · refine ⟨?_, fun x hx => (List.mem_append.1 hx).elim (T'.bare.2 x) fun e => List.mem_singleton.1 e ▸ rfl⟩
    have := T'.bare.1; simp only [State.bare, Shadow.on, State.mk.injEq, begun, List.map_append, Option.elim_some] at this ⊢; exact ⟨by rw [this.1], this.2⟩
  · refine ⟨?_, ?_, congrFun mv.items k, congrFun mv.known k, fun h => mv.opened ▸ h⟩
    · simp only [begun, Shadow.on, List.getElem?_append]; split; rfl; rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · have := T'.length; simp only [List.getElem?_append]; split; rfl; rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · obtain rfl : _ = x := by simpa [begun, Shadow.on] using hx
    exact ⟨a, [], w.task e.symm, by simp [← T'.length, ownIdeal], fun _ => rfl, by simp, by simp, by simp, by simp, by simp⟩
end Gyre.Records
