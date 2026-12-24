import Gyre.Links.Proof.FollowTags
import Gyre.Links.Proof.FollowEnd
/-! # Calls of the oracle, and the moves enrol, status, attest, answer, start and release -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Engine.State p} {α : Type}
theorem tri_on {D} {c : Sim p π α} (b : Blind c) {st post} (e : Same s.state st) (h : Tri g D c s post) :
    Tri g D c (s.on st) fun _ _ => True := by unfold Tri; rw [(b s st e).1]; exact Path.map h fun _ _ => trivial
def Holds (st : State p π) (i : Party p) : Job p π → Prop | .keygen => True | .sign name .. => (st.stored i name).isSome
def born (b : State p π) (i : Party p) (job : Job p π) (y : (π.kem.EK × π.kem.DK) × Option π.sig.Sig) : Sent p π × State p π :=
  ({ ek := some y.1.1, sigs := fun _ => y.2 },
    { b with procs := b.procs ++ [⟨i, job, y.1, none, 0, none, [], ∅, fun _ => none, 0, none, false, []⟩] })
def greet (enc : Text p π → Bytes) (n : ℕ) (i : Party p) (job : Job p π) : Code p π ((π.kem.EK × π.kem.DK) × Option π.sig.Sig) := do
  let e ← closed π.kem.keygen
  pure (e, ← use (.sign i (enc (.hello n job e.1))))
theorem drive_start (st : State p π) (i job) : drive enc Γ H E (.start i job) st =
    if i ∉ p.C ∧ st.procs.length < p.procs ∧ Holds st i job then born st i job <$> greet enc st.procs.length i job else pure ({}, st) := by
  cases job <;> simp only [drive, Holds, greet, born, map_bind, map_pure] <;> congr
theorem holds_bare (a : State p π) (i job) : Holds a.bare i job ↔ Holds a i job := by
  cases job <;> simp [Holds, State.stored, State.bare, List.find?_map, Function.comp_def]
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z ω enc s s' t) (nb : ¬ s.Bad)
include T in
theorem step_oracle (x : In p π) : Coupled (Goal g z ω enc) 1 0 (lft g (hostSim z keys ω enc Γ H E (.inl x)) s)
    (rgt g ω Γ H E (respond z enc Γ H E keys (.inl x)) (s', t)) := by
  have := couple_blind (ω := ω) (Γ := Γ) (H := H) (E := E) (Blind.read z False x s _ T.same).1 (Tri.read T.listed T.shows False x)
  rw [← T.twin] at this
  refine this.mono ?_ le_rfl le_rfl
  rintro r _ ⟨rfl, m, -⟩; exact .inr ⟨rfl, T.grown m⟩
include inj T
theorem step_enrol (i a b) : Couples g z keys ω enc Γ H E s s' t (.enrol i a b) :=
  step_plain (mv := .enrol i a b) inj T (by simp [Move.kind]) rfl (by simp) (core := use (.enrol i a b)) (fL := fun _ => ({}, s.state)) (fR := fun _ => ({}, s'.state))
    (by rw [sieved_eq (by simp) (by simp) (by simp)]; rfl) (by rw [sieved_eq (by simp) (by simp) (by simp)]; rfl) (.use _)
    fun _ _ m gd => ⟨rfl, T.stay m gd⟩
theorem plain_idle {mv : Move p π} (hk : mv.kind ≠ 3) (ha : ahead mv = pure ()) (hd : ∀ n τ, mv ≠ .disclose n τ) {o}
    (eL : drive enc Γ H E (sieved s mv) s.state = pure (o, s.state)) (eR : drive enc Γ H E (sieved s mv) s'.state = pure (o, s'.state)) :
    Coupled (Goal g z ω enc) 1 0 (lft g (hostSim z keys ω enc Γ H E (.inr mv)) s) (rgt g ω Γ H E (Prod.fst <$> shadowed z enc Γ H E mv) (s', t)) :=
  step_plain inj T hk ha hd (core := pure ()) (fL := fun _ => (o, s.state)) (fR := fun _ => (o, s'.state)) eL eR trivial
    fun _ _ m gd => ⟨rfl, T.stay m gd⟩
theorem step_status (n) : Couples g z keys ω enc Γ H E s s' t (.status n) := by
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
    rw [sv]; simp only [drive, Move.proc, hv]; rw [d, T.bare, ← d]
include G nb
theorem step_attest (n y) : Couples g z keys ω enc Γ H E s s' t (.attest n y) := by
  have sv : sieved s (.attest n y) = .attest n y := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .attest n y) G T nb trivial (fun a b _ => plain_idle (mv := .attest n y) inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  rw [sv] at eL eR; unfold step at eL eR
  generalize place Γ H E s.state x = c at eL; generalize place Γ H E s'.state _ = c' at eR
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'; dsimp only at eL eR
  split_ifs at eL eR
  · exact step_plain (mv := .attest n y) inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) (.use _) fun _ _ m gd => ⟨rfl, T.stay m gd⟩
  · exact plain_idle (mv := .attest n y) inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR)
theorem step_answer (n l σ) : Couples g z keys ω enc Γ H E s s' t (.answer n l σ) := by
  have sv : sieved s (.answer n l σ) = .answer n l σ := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .answer n l σ) G T nb trivial (fun a b _ => plain_idle (mv := .answer n l σ) inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  rw [sv] at eL eR; unfold step at eL eR
  generalize place Γ H E s.state x = c at eL; generalize place Γ H E s'.state _ = c' at eR
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'; dsimp only at eL eR
  cases hw : x.own.bind (·.wires l) with
  | none => rw [hw] at eL eR; exact plain_idle (mv := .answer n l σ) inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR)
  | some w =>
    rw [hw] at eL eR
    let core : Code p π (Option ((π.kem.CT × Key) × Key)) := do
      if ¬ (← signedBy enc l (.objection x.party) (some σ)) then return none
      let e ← closed (π.kem.encaps (M.2 l))
      pure (some (e, ← masked true e (x.job, M.1) x.party l w.kappa (x.out l)))
    let f (st : State p π) (y : Proc p π) (o : Option ((π.kem.CT × Key) × Key)) : Sent p π × State p π := o.elim ({}, st) fun e =>
      ({ ct := some e.1.1, keys := [e.2] }, { st with procs := st.procs.set n { y with fresh := e.1.2 :: y.fresh } })
    refine step_plain (mv := .answer n l σ) inj T (by simp [Move.kind]) rfl (by simp) (core := core) (fL := f s.state x) (fR := f s'.state { x with points := v })
      ?_ ?_ (.bind (.signedBy ..) fun _ => ?_) fun o u m gd => ?_
    · rw [sv, eL]; simp only [core, Option.elim, map_bind]; congr 1; funext b; split <;> simp [f, Move.proc]
    · rw [sv, eR]; simp only [core, Option.elim, map_bind]; congr 1; funext b; split <;> simp [f, Move.proc]
    · split; exact .pure _; exact .bind (.closed _) fun _ => .bind (.map _ (.ask _ trivial)) fun _ => .pure _
    · cases o with
      | none => exact ⟨rfl, T.stay m gd⟩
      | some e =>
        have k : x.Keeps { x with fresh := e.1.2 :: x.fresh } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
        exact ⟨rfl, T.put m h.left rfl gd k (bare_put T.bare n rfl) (set_same h.ideal).symm rfl
          (fun w => ⟨a, W, h.mirror.step w m.items m.known m.opened k (fun _ h => h) h.mirror.proc h.mirror.fresh rfl rfl (.inl ⟨rfl, rfl⟩)
            (fun _ _ _ h => .inl h) id⟩) (fun _ h => h) (fun _ _ h => .inl h) T.diskW T.firstW⟩
omit G in
theorem step_start (i job) : Couples g z keys ω enc Γ H E s s' t (.start i job) := by
  unfold Couples mimic
  rw [host_other (by simp [Move.kind])]; unfold driveSim
  rw [lft_get, show ahead (.start i job) = (fun _ => ()) <$> (task job).run from rfl, bind_map_left, lft_bind, rgt_bind]
  have := couple_blind (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t) (Blind.task job s _ T.same).1 (Tri.task T.listed job)
  rw [← T.twin] at this
  refine coupled_bind this ?_
  rintro ⟨o, u⟩ _ ⟨rfl, ⟨m, hh, e, -⟩, -⟩
  have T' := T.grown m
  have sv (s : Shadow p π) : sieved s (.start i job) = .start i job := sieved_eq (by simp) (by simp) (by simp)
  have ln : s'.state.procs.length = u.state.procs.length := by simpa [State.bare, Shadow.on] using congrArg (·.procs.length) T'.bare
  have hb : Holds s'.state i job ↔ Holds u.state i job := by rw [← holds_bare, show s'.state.bare = u.state.bare from T'.bare, holds_bare]
  dsimp only at e m T' ⊢; rw [sv, ← m.state]
  by_cases c : i ∉ p.C ∧ u.state.procs.length < p.procs ∧ Holds u.state i job
  swap
  · have eL : drive enc Γ H E (sieved u (.start i job)) u.state = (fun _ => ({}, u.state)) <$> pure () := by rw [sv, drive_start, if_neg c]; rfl
    have eR : drive enc Γ H E (sieved u (.start i job)) (u.on s'.state).state = (fun _ => ({}, s'.state)) <$> pure () := by
      rw [sv, drive_start, if_neg fun d => c ⟨d.1, ln ▸ d.2.1, hb.1 d.2.2⟩]; rfl
    cases o with
    | none => rw [drive_start, if_neg c]; exact Coupled.pure (.inr ⟨rfl, T'⟩)
    | some a =>
      unfold after; dsimp only; rw [lft_bind, rgt_bind, ← congrArg (drive enc Γ H E · u.state) (sv u)]
      refine coupled_bind (couple_shadowed inj T' (by rw [sv]; simp [Move.kind]) eL eR trivial) ?_
      rintro _ _ ⟨y, v, rfl, rfl, mv, -, gd, l⟩
      dsimp only; rw [lft_modify, if_neg (by simp), if_neg (fun h => h rfl)]
      exact Coupled.pure (.inr ⟨rfl, T'.stay mv gd⟩)
  obtain ⟨a, rfl⟩ : ∃ a, o = some a := by
    cases job with
    | keygen => exact ⟨_, e⟩
    | sign name w B =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans c.2.2)
      have := List.find?_some hy; simp only [decide_eq_true_eq] at this
      obtain ⟨b, -, -, hb, -⟩ := forall₂_left T'.disk (List.mem_of_find?_eq_some hy)
      exact ⟨_, e.trans (by simp only [trTask, ← this.2, hb]; rfl)⟩
  have eL : drive enc Γ H E (sieved u (.start i job)) u.state = born u.state i job <$> greet enc u.state.procs.length i job := by
    rw [sv, drive_start, if_pos c]
  have eR : drive enc Γ H E (sieved u (.start i job)) (u.on s'.state).state = born s'.state i job <$> greet enc u.state.procs.length i job := by
    rw [sv, drive_start, if_pos ⟨c.1, ln ▸ c.2.1, hb.2 c.2.2⟩, ← ln]; rfl
  unfold after; dsimp only; rw [lft_bind, rgt_bind, ← congrArg (drive enc Γ H E · u.state) (sv u)]
  refine coupled_bind (couple_shadowed inj T' (by rw [sv]; simp [Move.kind]) eL eR (.bind (.closed _) fun _ => .bind (.use _) fun _ => .pure _)) ?_
  rintro _ _ ⟨y, v, rfl, rfl, mv, -, gd, l⟩
  dsimp only; rw [lft_modify, if_neg (by simp), if_pos (by simp [born, Shadow.on]), rgt_bind, rgt_ideal, PMF.pure_bind]
  by_cases b : v.Bad
  · exact Coupled.pure (.inl b)
  have short : u.entries.length < q ^ 16 := mv.entries.length_le.trans_lt (not_le.1 fun c => b (.inl c))
  have io : (idealOn g ω Γ H E (.start i a) t).2 = { t with procs := t.procs ++ [⟨i, a, none, [], false, none⟩] } := by
    simp only [idealOn, moveOn, Engine.answer, ev_pure]; refine if_pos ⟨c.1, T'.length ▸ c.2.1, ?_⟩
    cases job with
    | keygen => cases e; trivial
    | sign name w B => obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e.symm; dsimp only; rw [stored_eq T' short hb]; exact c.2.2
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  rw [io]
  have w : Wider u (v.on (born u.state i job y).2) := wider_of_later mv.entries l
  refine T'.update (u := v.on (born u.state i job y).2) (n := u.state.procs.length) mv.entries l mv.listed (fun sid j r hr => ?_) gd ?_ (fun k c => ?_)
    (by simp [born, Shadow.on, T'.length]) (fun x hx => ?_) (fun _ h => h) (fun _ h => .inl h) (T'.diskW w) (T'.firstW w) fun _ h => .inl (mv.opened ▸ h)
  · obtain ⟨r', hr', rfl⟩ := shadow_dealer.1 hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := State.dealer_iff.1 hr'
    have lt : r'.1 < u.state.procs.length := by
      by_contra d; simp only [born, Shadow.on] at h2; rw [List.getElem?_append_right (by omega)] at h2
      have := List.mem_singleton.1 (List.mem_of_getElem? h2); simp [this] at h5
    simp only [born, Shadow.on] at h2; rw [List.getElem?_append_left lt] at h2
    obtain ⟨d1, d, d2, d3⟩ := T'.shows sid j _ (shadow_dealer.2 ⟨r', State.dealer_iff.2 ⟨h1, h2, h3, h4, h5⟩, rfl⟩)
    exact ⟨d1, d, w.sid d2, mv.known ▸ d3⟩
  · have := T'.bare; simp only [State.bare, Shadow.on, State.mk.injEq, born, List.map_append] at this ⊢; exact ⟨by rw [this.1], this.2⟩
  · refine ⟨?_, ?_, congrFun mv.items k, congrFun mv.known k, fun h => mv.opened ▸ h⟩
    · simp only [born, Shadow.on, List.getElem?_append]; split; rfl; rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · have := T'.length; simp only [List.getElem?_append]; split; rfl; rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · obtain rfl : _ = x := by simpa [born, Shadow.on] using hx
    exact ⟨a, [], w.task e.symm, by simp [← T'.length, ownIdeal], fun _ => rfl, by simp, by simp, by simp, by simp, by simp⟩
end Gyre.Links
