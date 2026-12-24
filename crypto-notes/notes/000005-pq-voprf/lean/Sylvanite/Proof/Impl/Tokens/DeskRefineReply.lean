import Sylvanite.Proof.Impl.Tokens.DeskRefinePost
/-! The reply to a request. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem responses_err {c : Client.Config L} {ev e} (h : Client.responses c (Ind.plain ev) = .error e) : ∃ x, errV x = e := by
  have ap {l e} (h : Client.allParts l = .error e) : e = .refused := by
    induction l with
    | nil => cases h
    | cons x xs ih =>
      rcases x with _ | x
      · cases h; rfl
      · simp only [Client.allParts] at h
        cases q : Client.allParts xs <;> rw [q] at h <;> cases h
        exact ih q
  cases ev <;> simp only [Ind.plain, eventV, Client.BEvent.plain, Client.Event.map, Client.responses, Client.Event.err] at h
  case Reply s m b =>
    split_ifs at h
    · cases h; exact ⟨.Refused, rfl⟩
    · cases h; exact ⟨.Malformed, rfl⟩
    · change (Client.orElse .malformed (readResponses _ _)).bind _ = _ at h
      cases q : readResponses (List.replicate c.count c.kind) (vV b) <;> rw [q] at h
      · cases h; exact ⟨.Malformed, rfl⟩
      · exact ⟨.Refused, (ap h).symm⟩
  all_goals cases h
  all_goals first | exact ⟨.Malformed, rfl⟩ | exact ⟨_, rfl⟩

theorem responses_vec {c : Client.Config L} (hc : Client.ConfigOk c) {ev ys} (h : Client.responses c (Ind.plain ev) = .ok ys) :
    ∀ y ∈ ys, ∃ v : Cl.V, vV v = y := by
  have ap {l ys} (h : Client.allParts l = .ok ys) : l = ys.map some := by
    induction l generalizing ys with
    | nil => cases h; rfl
    | cons x xs ih =>
      rcases x with _ | x
      · cases h
      · simp only [Client.allParts] at h
        cases q : Client.allParts xs <;> rw [q] at h <;> cases h
        rw [ih q]; rfl
  cases ev <;> simp only [Ind.plain, eventV, Client.BEvent.plain, Client.Event.map, Client.responses, reduceCtorEq] at h
  rename_i s m b
  split_ifs at h
  swap; · cases h; simp
  change (Client.orElse .malformed (readResponses _ _)).bind _ = _ at h
  cases q : readResponses (List.replicate c.count c.kind) (vV b) <;> rw [q] at h
  · cases h
  have n : c.count ≤ 16 := by have := hc.batch; unfold Client.Config.count; split <;> omega
  have an := ((readResponses_iff (fun k x => (List.mem_replicate.1 x).2 ▸ hc.kind) (by simpa using n) ..).1 q).1
  rw [ap h] at an
  intro y hy
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hy
  have l := an.length_eq
  have := List.Forall₂.get an (i := i) (by simp at l ⊢; omega) (by simpa using lt) ys[i] (by simp)
  have b : ∀ k ∈ kinds, k.response ≤ 9000 := by decide
  have := b _ hc.kind
  exact ⟨.from (ys[i].map fun y => ⟨y⟩) (by simp at *; scalar_tac), by simpa using Un.bytesV_from ys[i]⟩

/-- The keys are those from before, and the sessions are the same. -/
def Cores (c c' d d' : Bl S Z.X) : Prop := d.keys = c.keys ∧ d'.keys = c'.keys ∧ d.sessions = d'.sessions ∧ d.rejected = d'.rejected

theorem core_finish {c c' d d' : Bl S Z.X} (h : Cores c c' d d') (j y) : Lf Z.H (fun o o' => o.1 = o'.1 ∧ Cores c c' o.2 o'.2)
    (core Z.X false Z.r (.finish j y) d) (core Z.X false Z.r (.finish j y) d') := by
  simp only [core, ← h.2.2.1, ← h.2.2.2]
  split
  · split
    · exact .pure ⟨rfl, h⟩
    · exact .map (by simpa only [bind_pure] using Lf.same (f := pure) (g := pure) _ fun _ _ => .pure ⟨rfl, h.1, h.2.1, rfl, rfl⟩)
  · exact .pure ⟨rfl, h⟩

theorem rust_oprf : rust (.fail (.oprf 0)) = .Fail (.Oprf 0#u8) := Visits.rust_fail (.Oprf 0#u8)

/-- The end of the calls of Finalize. -/
def Finals (n i : ℕ) (a : ℕ → Whole) (σ : Ind.Notes) (c c' : Bl S Z.X) (pos : Pos) (began : U64)
    (o : Option Action × ((ℕ → Whole) × Ind.Notes) × Bl S Z.X) (o' : Bool × Bl S Z.X) : Prop :=
  Cores c c' o.2.2 o'.2 ∧ ∃ seat, o.2.1 = (Function.update a n { a n with seats := put (a n).seats true i seat }, σ) ∧
    if o'.1 then o.1 = some (.Read 2#u8) ∧ ∃ x, seat.busy = some x ∧ x.pos = pos ∧ x.todo = .Read 2#u8 ∧ x.swap = none ∧ x.drawn = true ∧
      x.began = began else o.1 = some (.Fail (.Oprf 0#u8)) ∧ seat.busy = none

theorem finals_tied {n i broken now σ cf p k parts began} {a : ℕ → Whole} {c c' : Bl S Z.X} (hc : (a n).cfg = some cf)
    (ok : Client.ConfigOk (cfgV (completed cf.1))) (kd : (cfgV (completed cf.1)).kind = Z.k) (rd : Ind.Reads 300 σ.time cf.2 now)
    (len : parts.length = (cfgV (completed cf.1)).count) (vec : ∀ y ∈ parts, ∃ v : Cl.V, vV v = y) (fuel : ℕ) :
    ∀ t ys (x : Busy) mem d d', t < parts.length → parts.length ≤ t + fuel → ys.length = t * Z.k.outputs → Cores c c' d d' →
    x.pos = .finalize p k (.replicate (Visits.batch (cfgV (completed cf.1))) ()) ys parts t → x.todo = rust (.finalize (parts.getD t [])) →
    x.drawn = true → x.began = began →
    Lf Z.H (Finals n i a σ c c' (.addRead p (.replicate (Visits.batch (cfgV (completed cf.1))) (Visits.blank (cfgV (completed cf.1)) p k))) began)
      (flat Z.under (drive n i broken now fuel (some x.todo))
        ((Function.update a n { a n with seats := put (a n).seats true i ⟨mem, some x⟩ }, σ), d))
      (flat (core Z.X false Z.r) (finals (M := rom Q R) (Leak := Leak) (parts.drop t) x.opened) d') := by
  induction fuel with
  | zero => intro t _ _ _ _ _ _ _; omega
  | succ fuel ih =>
  intro t ys x mem d d' lt le yl co p₁ p₂ dr bg
  obtain ⟨v, hv⟩ := vec _ (List.getElem_mem lt)
  have p₂ : x.todo = .Finalize v := by
    rw [p₂, List.getD_eq_getElem _ _ lt, ← hv]; exact Visits.rust_of rfl
  have pp (y z : Seat) : put (put (a n).seats true i y) true i z = put (a n).seats true i z := by simp [put]
  have ps (y : Seat) : put (a n).seats true i y true i = y := by simp [put]
  have out (act : Action) (e : inward act = false) (s) : flat Z.under (drive n i broken now fuel (some act)) s = pure (some act, s) := by
    cases fuel <;> simp only [drive, e] <;> rfl
  rw [List.drop_eq_getElem_cons lt, ← hv, p₂]
  simp only [drive, inward, Engine.draws, if_true, Bool.false_eq_true, and_false, if_false, Ind.flat_bind, under_send, Function.update_self,
    Function.update_idem, bind_map_left]
  rw [one_step (a := { a n with seats := put (a n).seats true i ⟨mem, some x⟩ }) (b := x) (cf := cf) hc (by simp only [ps]) rd (by simp [Late, p₂, counts])]
  simp only [p₂, Ind.perform, filled, p₁, ps, Ind.Notes.keep, bind_assoc]
  have bad (y : Busy) (e e') (co : Cores c c' e e') : Lf Z.H (Finals n i a σ c c' (.addRead p (.replicate (Visits.batch (cfgV (completed cf.1)))
      (Visits.blank (cfgV (completed cf.1)) p k))) began) (flat (core Z.X false Z.r) (seated (M := rom Q R) (Leak := Leak) Z.X.one
        { a n with seats := put (a n).seats true i ⟨mem, some x⟩ } true i y now σ (Client.stop mem (.oprf 0))) e >>= fun o =>
        flat Z.under (drive n i broken now fuel o.1.1.head?) ((Function.update a n o.1.2.1, o.1.2.2), o.2)) (pure (false, e')) := by
    rw [flat_seated (fun _ z => by cases z)]
    simp only [Visits.cut, Client.stop, rust_oprf, timed, Bool.false_eq_true, and_false, if_false, pure_bind, List.head?_cons, pp]
    rw [out _ rfl]
    exact .pure ⟨co, _, rfl, rfl, by simp [Visits.landed, rust_oprf, ended]⟩
  rcases x.opened with _ | ⟨j, js⟩
  · exact bad _ _ _ co
  simp only [finals, Ind.flat_map, Ind.flat_bind, Ind.flat_call, bind_map_left]
  refine (core_finish co j (vV v)).bind ?_
  rintro ⟨⟨l, _ | z⟩, e⟩ ⟨_, e'⟩ ⟨rfl, co⟩
  · exact bad _ _ _ co
  simp only [Option.elim_some, Option.isSome_some, if_true, Client.step, List.length_replicate, kd, ne_eq, not_true, if_false]
  split
  · rw [flat_seated (fun _ z => by cases z)]
    have cu (y : Busy) (u) (w : Bytes) : Visits.cut y now (mem, u, .finalize w) = (mem, u, .finalize w) := by
      have : timed y.drawn (rust (.finalize w)) = false := by
        rcases Visits.rust_inv (x := .finalize w) rfl with q | q
        · rw [q]; rfl
        · generalize rust (.finalize w) = act at q; cases act <;> first | rfl | cases q
      simp [Visits.cut, this]
    obtain ⟨v', hv'⟩ := vec _ (List.getElem_mem ‹t + 1 < _›)
    have r' : rust (.finalize (parts.getD (t + 1) [])) = .Finalize v' := by
      rw [List.getD_eq_getElem _ _ ‹_›, ← hv']; exact Visits.rust_of rfl
    simp only [cu, pure_bind, List.head?_cons, pp, Visits.landed, r', ended, Bool.false_eq_true, if_false]
    exact ih (t + 1) _ ⟨_, _, _, _, _, _, _⟩ mem e e' ‹_› (by omega) (by simp [yl, Nat.succ_mul]) co rfl r'.symm (by simp [dr]) bg
  · rw [List.drop_eq_nil_of_le (by omega), flat_seated (fun _ z => by cases z), Visits.signed_eq (by simp) (by
      obtain q : (cfgV (completed cf.1)).count = t + 1 := by omega
      simp [yl, Visits.batch, kd, q, Nat.mul_succ, Nat.mul_comm])]
    simp only [Visits.cut, Visits.rust_read, timed, Bool.false_eq_true, and_false, if_false, pure_bind, List.head?_cons, pp]
    rw [out _ rfl]
    simp only [Visits.landed, Visits.rust_read, ended, Bool.false_eq_true, if_false]
    exact .pure ⟨co, _, rfl, rfl, ⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, by simp [dr], bg⟩

theorem give_far {w : Hall Λ} {h} {cl : Clerk} {ev fault broken now} {a : ℕ → Whole} {σ c b}
    (hb : ((a cl.owner).seats true (3 * h + cl.shelf)).busy = some b) (n₁ : ∀ p o y, b.pos ≠ .list p o y) (n₂ : ∀ p k, b.pos ≠ .keySwap p k) :
    flat Z.under (give Z.P w h cl ev fault broken now) ((a, σ), c) = Z.one (.step true (3 * h + cl.shelf) ev fault now) (a cl.owner) σ c >>= fun o =>
      (fun o => let cl' := o.1.elim { cl with stage := .idle } fun x =>
          cl.plan x (((o.2.1.1 cl.owner).seats true (3 * h + cl.shelf)).busy.any (·.drawn)) now.val
        let y := o.1.bind fun _ => cl'.emit now
        ((y, w.set h { cl' with dead := y.isNone }), o.2)) <$>
      flat Z.under (drive cl.owner (3 * h + cl.shelf) broken now 17 o.1.1.head?) ((Function.update a cl.owner o.1.2.1, o.1.2.2), o.2) := by
  simp only [give, Ind.flat_bind, under_whole, under_send, pure_bind, bind_map_left, bind_assoc, hb, Option.map_some, map_eq_pure_bind]
  congr 1; funext o; congr 1; funext ⟨y, ⟨a', σ'⟩, c'⟩
  rw [under_whole, pure_bind]
  generalize b.pos = p at n₁ n₂
  cases p <;> first | exact (n₁ _ _ _ rfl).elim | exact (n₂ _ _ rfl).elim | rfl

theorem goes_post : Goes .post := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm hN K hj hc hp g - tm
  have ph : Within' j.phase .post .add := by rw [hp]; decide
  obtain ⟨cl, hl, lv, nl, bt, -, e⟩ := left_late K hj hc ph g tm
  obtain ⟨ow, op, n1, hh, dd, la, st, o, sh, bz⟩ := late_facts K hj hc hl ph
  obtain ⟨-, -, -, -, ha, set, rc, -⟩ := K.job hj hc
  obtain ⟨b, hb, bg, td, -, d⟩ := bz.doing (by rw [hp]; nofun)
  simp only [Doing, hp] at d
  obtain ⟨k, hk, p₁, p₂, p₃, p₄, dr⟩ := d
  obtain ⟨u₁, u₂, u₃, u₄, p₂⟩ : ∃ u₁ u₂ u₃ u₄, b.todo = .Post u₁ u₂ u₃ u₄ := by
    generalize b.todo = x at p₂; cases x <;> first | exact ⟨_, _, _, _, rfl⟩ | cases p₂
  have rd := (K.read (lead := cm.2.lead) g).2
  have one := one_step (Z := Z) (c := c) (ev := r.ev) (fault := none) ha hb rd (by simp [Late, p₂, counts])
  refine e ?_
  simp only [p₂, Ind.perform, reduceCtorEq, p₃, if_false, Ind.flat_pure', pure_bind, filled, p₁, Ind.Notes.keep, outer, Client.step] at one
  simp only [answer, if_neg nl, st, hp, stageOf, refill, td, p₂, Bool.false_eq_true, if_false]
  rcases q : Client.responses (cfgV (completed cm.1)) (Ind.plain r.ev) with x | ys <;> rw [q] at one
  · obtain ⟨x', e₁, k₁⟩ := to_tally K hj hc hl ph lv (fault := r.fault) (bt := bt) (broken := r.broken) (y := .fail x)
      hb (by simp [p₁]) (by simp [p₁]) one (by simp [dr]) bg (responses_err q) (by simp [hp])
    rw [e₁]
    exact .pure ⟨rfl, nx_tally (by decide) _, k₁⟩
  have len := Visits.responses_len set.ok q
  have pos := Visits.count_pos set.ok
  obtain ⟨v, hv⟩ := responses_vec set.ok q _ (List.getElem_mem (show 0 < ys.length by omega))
  have r₀ : rust (.finalize (ys.getD 0 [])) = .Finalize v := by
    rw [List.getD_eq_getElem _ _ (by omega), ← hv]; exact Visits.rust_of rfl
  simp only [Client.orRefund] at one
  rw [flat_seated (fun _ z => by cases z), List.headD_eq_getD] at one
  simp only [Visits.cut, Visits.landed, r₀, timed, ended, Bool.false_eq_true, and_false, if_false] at one
  rw [← ow] at one hb ha
  rw [give_far hb (by simp [p₁]) (by simp [p₁]), one, pure_bind]
  dsimp only
  rw [Ind.flat_map, ← p₄]
  have n16 : (cfgV (completed cm.1)).count ≤ 16 := by have := set.ok.batch; unfold Client.Config.count; split <;> omega
  refine .map ((finals_tied (began := b.began) ha set.ok set.kind rd len (responses_vec set.ok q) 17 0 [] ⟨_, _, _, _, _, _, _⟩ _ c c' (by omega) (by omega)
    (by simp) ⟨rfl, rfl, K.glob.core.1, K.glob.core.2.1⟩ rfl r₀.symm (by simp [dr]) rfl).mono ?_)
  rintro ⟨y, ⟨a', σ₂⟩, d⟩ ⟨z, d'⟩ ⟨co, seat, e₁, e₂⟩
  cases e₁
  cases z
  · obtain ⟨rfl, e₂⟩ : y = some (.Fail (.Oprf 0#u8)) ∧ seat.busy = none := e₂
    refine ⟨by simp [Clerk.plan, Clerk.emit, hh, ending], nx_release (by decide) _, ?_⟩
    have := K.onward hj hc hl ph lv (st := (a j.owner).stock) (seat := seat) (p' := .release) (fault := r.fault) (b := bt)
      (z' := { zs h with result := .fail (.oprf 0) }) (cl' := { cl with todo := .Fail (.Oprf 0#u8), stage := .release, last := cl.began + 3600 })
      (by decide) (by rw [hp]; decide) co rfl ⟨rfl, rfl⟩ (by simp [hp]) (fun _ => ⟨fun _ => rfl, rfl⟩) fun x => (x rfl).elim
    simpa [Clerk.plan, Clerk.emit, n1, counts, dd, ow, hh, ending, p₄] using this
  · obtain ⟨rfl, x, x₁, x₂, x₃, x₄, x₅, x₆⟩ := (if_pos rfl).mp e₂
    refine ⟨by simp [Clerk.plan, Clerk.emit, passed], nx (p' := .shelf) (by decide) (by decide) nofun, ?_⟩
    have := K.onward hj hc hl ph lv (st := (a j.owner).stock) (seat := seat) (p' := .shelf) (fault := r.fault) (b := bt)
      (z' := zs h) (cl' := { cl with todo := .Read 2#u8, stage := .pass, last := cl.began + 3600 })
      (by decide) (by rw [hp]; decide) co rfl ⟨rfl, rfl⟩ (by simp [hp]) nofun fun _ =>
        ⟨x, x₁, x₆ ▸ bg, x₃.symm, k, hk, ⟨x₂, x₃.trans Visits.rust_read.symm, x₄⟩, x₅⟩
    simpa [Clerk.plan, Clerk.emit, n1, counts, dd, ow, passed] using this

end Sylvanite.Tok.Desk
