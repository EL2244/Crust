import Sylvanite.Proof.Impl.Tokens.DeskRounds
import Sylvanite.Proof.Impl.Tokens.DeskRealClerk
import Sylvanite.Proof.Impl.Tokens.Mac
import Sylvanite.Proof.Impl.BridgeHolderEnds
/-!
Over a scheme whose calls return, as those of the library do (`returns_plain`), no call of desk.rs panics, whatever its
arguments and whatever came before.
-/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Impl Impl.Tok Impl.Tok.Cl Engine Impl.Tok.Shape
open Impl.Bridge (Ends SchemeEnds ends)
open Impl.Hold (ShortEnds)

variable {T K St Sk E : Type} {k : Kind} {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8}

theorem spec_of {α} {x : Result α} {P : α → Prop} (h : Ends x) (p : Post x P) : x ⦃ r => P r ⦄ := by
  obtain ⟨r, rfl⟩ := h; exact (WP.spec_ok _).2 (p r rfl)

variable (I) in
/-- The scheme returns on this key and on the sessions that it starts. -/
def Usable (x : K) : Prop := Ends (I.blind_coins x) ∧ ∀ xs info coins, Ends (I.blind x xs info coins) ∧
  ∀ req st resp, I.blind x xs info coins = .ok (.Ok (req, st)) → Ends (I.finalize x st resp)

variable (I) in
/-- The key is usable, the open sessions are its own, and there are at most `n` sessions. -/
structure Held (e : engine.Engine K St) (n : ℕ) : Prop where
  key : ∀ x, e.key = some x → Usable I x
  own : ∀ x, e.key = some x → ∀ i st, e.next.val ≤ i → e.states.val[i]? = some st → ∀ resp, Ends (I.finalize x st resp)
  few : e.states.length ≤ n

theorem Held.mono {e : engine.Engine K St} {m n} (h : Held I e m) (l : m ≤ n) : Held I e n := ⟨h.key, h.own, h.few.trans l⟩

theorem Held.clear {e : engine.Engine K St} {m} (h : Held I e m) (n d) :
    Held I { e with states := .new _, next := 0#usize, drawn := d } n := ⟨h.key, by simp, by simp⟩

theorem Held.rekey {e : engine.Engine K St} (h : Held I e 0) {x} (u : Usable I x) (y) : Held I { e with key := some x, error := y } 0 :=
  ⟨fun _ q => Option.some.inj q ▸ u, fun _ _ i st _ q => by
    have := (List.getElem?_eq_some_iff.1 q).1; have := h.few; scalar_tac, h.few⟩

theorem room_le (p : At) : room p ≤ after p := by cases p <;> simp [after, room]

variable (I) in
structure Steady (c : engine.Client K St) (a : Action) : Prop where
  fit : Fit c a
  sound : Sound c.config
  held : Held I c.engine (room c.at)
  fits : Shape.Fits c.at a

theorem Steady.list {c : engine.Client K St} {a} (h : Steady I c a) : Steady I c .List := ⟨h.fit.list, h.sound, h.held, trivial⟩

theorem held_enter {e : engine.Engine K St} {n p a} (h : Held I e n) (g : Good n (p, a)) :
    Held I (if Shape.ends a then { e with states := .new _, next := 0#usize } else e) (room p) := by
  split
  · exact h.clear ..
  · exact h.mono (g.1.resolve_left ‹_›)

theorem begin_steady {c : engine.Client K St} {a} (h : Steady I c a) (op f o t) :
    engine.begin c op f o t ⦃ r => Steady I r.2 r.1 ⦄ := by
  obtain ⟨⟨⟨p, b⟩, m⟩, e, -⟩ := WP.spec_imp_exists (start_spec c.config h.fit.ok c.memory op f o t)
  have g := start_good _ _ _ _ _ _ _ e
  have y := begin_fit h.fit op f o t
  unfold engine.begin engine.clear at y ⊢
  simp only [bind_tc_ok, e, uncurry, Impl.Tok.Engine.val_enter] at y ⊢
  exact (WP.spec_ok _).2 ⟨y _ rfl, h.sound, held_enter (h.held.clear 0 false) g, g.2⟩

theorem resume_steady {c : engine.Client K St} {a} (f : Fit c a) (s : Sound c.config) (h : Held I c.engine (after c.at)) (ev t) :
    engine.resume c ev t ⦃ r => Steady I r.2 r.1 ⦄ := by
  obtain ⟨⟨⟨p, b⟩, m⟩, e, -⟩ := WP.spec_imp_exists (step_spec c.config f.ok c.memory c.at ev f.inv)
  have g := step_good _ _ _ _ _ e
  have y := resume_fit f ev t
  obtain ⟨st, es⟩ : Ends (engine.stale c.began t) := ends (p := fun _ => True) (by unfold engine.stale; step*)
  have tm (d) : Ends (engine.timed b d) := by
    cases b <;> simp only [engine.timed] <;> (try split) <;> exact ⟨_, rfl⟩
  have h' := held_enter h g
  unfold engine.resume engine.step at y ⊢
  simp only [core.mem.replace, bind_tc_ok, e, uncurry, Impl.Tok.Engine.val_enter, es] at y ⊢
  generalize (if Shape.ends b then _ else c.engine) = e' at *
  obtain ⟨tv, et⟩ := tm e'.drawn
  simp only [et, bind_tc_ok] at y ⊢
  cases st <;> cases tv <;> simp only [Bool.false_eq_true, if_false, if_true] at y ⊢
  iterate 3 exact (WP.spec_ok _).2 ⟨(y _ rfl).1, s, h', g.2⟩
  exact (WP.spec_ok _).2 ⟨(y _ rfl).1, s, h'.clear .., trivial⟩

variable {𝒪 : List Byte → Block} [Hashing 𝒪]

theorem perform_held (A : SchemeEnds I) (B : ShortEnds I) {e : engine.Engine K St} {p a} (h : Held I e (room p)) (f : Shape.Fits p a) (x) :
    engine.perform I e a x ⦃ r => Held I r.2 (after p) ⦄ := by
  have h' := h.mono (room_le p)
  have err (y) : Held I { e with error := y } (after p) := ⟨h'.key, h'.own, h'.few⟩
  cases a <;> unfold engine.perform <;> dsimp only
  case Seal => step*
  case Check => step*
  case Validate ref pk =>
    have z : Held I e 0 := (show room p = 0 from f) ▸ h
    obtain ⟨r, q⟩ := (A.make e.code pk.deref ref.deref).1
    obtain ⟨r', q'⟩ := (B.make e.code pk.deref ref.deref).1
    unfold engine.validate engine.failed
    rw [q, bind_tc_ok]
    cases r with
    | Err => exact (WP.spec_ok _).2 (err _)
    | Ok y =>
      have u := A.key _ _ _ _ q
      have u : Usable I y := ⟨u.1.imp fun _ w => w.1, u.2⟩
      simp only [q', bind_tc_ok]
      cases r' <;> exact (WP.spec_ok _).2 ((z.rekey u _).mono (Nat.zero_le _))
  case Load ref sh =>
    have z : Held I e 0 := (show room p = 0 from f) ▸ h
    obtain ⟨r, q⟩ := (B.make e.code sh.deref ref.deref).2
    unfold engine.load engine.failed
    rw [q, bind_tc_ok]
    cases r with
    | Err => exact (WP.spec_ok _).2 (err _)
    | Ok y =>
      have u := B.key _ _ _ _ q
      exact (WP.spec_ok _).2 ((z.rekey ⟨u.1.imp fun _ w => w.1, u.2⟩ _).mono (Nat.zero_le _))
  case Blind xs info =>
    obtain ⟨_, _, _, rs, rfl, lt⟩ := f
    have b : engine.blind I e xs info.deref x.deref ⦃ r => Held I r.2 (rs.length + 1) ⦄ := by
      unfold engine.blind engine.failed
      cases ek : e.key with
      | none => simp only [bind_tc_ok, uncurry]; exact (WP.spec_ok _).2 ⟨nofun, nofun, h'.few⟩
      | some y =>
        obtain ⟨⟨r, q⟩, fin⟩ := (h.key y ek).2 xs info.deref x.deref
        simp only [q, bind_tc_ok, uncurry]
        cases r with
        | Err => exact (WP.spec_ok _).2 ⟨ek ▸ h.key, ek ▸ h.own, h'.few⟩
        | Ok r =>
          have few : e.states.length ≤ rs.length := h.few
          obtain ⟨req, st⟩ := r
          step as ⟨v, hv⟩
          refine ⟨ek ▸ h.key, fun y' ey i s li q' resp => ?_, by simp [hv]; scalar_tac⟩
          obtain rfl := Option.some.inj ey
          rw [hv, List.getElem?_append] at q'
          split at q'
          · exact h.own _ ek i s li q' resp
          · obtain rfl : s = st := List.mem_singleton.1 (List.mem_of_getElem? q')
            exact fin _ _ resp q
    step with b as ⟨ev, e₁, q⟩
    simp only [lift, bind_tc_ok, uncurry]
    step
    exact q
  case Finalize resp =>
    unfold engine.finalize engine.failed
    dsimp only
    split
    · exact (WP.spec_ok _).2 (err _)
    step as ⟨n, hn⟩
    cases ek : e.key with
    | none => simp only [bind_tc_ok, uncurry]; exact (WP.spec_ok _).2 ⟨nofun, nofun, h'.few⟩
    | some y =>
      obtain ⟨⟨s, back⟩, q, hs, hb⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec e.states e.next (by scalar_tac))
      obtain ⟨⟨r, s'⟩, q'⟩ := h.own y ek e.next.val s le_rfl (by rw [hs]; exact List.getElem?_eq_getElem _) resp.deref
      simp only [q, q', bind_tc_ok, uncurry]
      have z (w) : Held I { e with key := some y, states := back s', next := n, error := w } (after p) := by
        refine ⟨ek ▸ h.key, fun y' ey i u li qu => h.own y' (ek.trans ey) i u (by dsimp only at li; omega) ?_, ?_⟩
        · rw [hb] at qu
          simpa only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (show e.next.val ≠ i by dsimp only at li; omega)] using qu
        · rw [hb]; simpa using h'.few
      cases r <;> exact (WP.spec_ok _).2 (z _)
  all_goals exact (WP.spec_ok _).2 h'

theorem inner_steady (A : SchemeEnds I) (B : ShortEnds I) {c : engine.Client K St} {a} (h : Steady I c a) (x t) :
    engine.inner I c a x t ⦃ r => Steady I r.2 r.1 ⦄ := by
  have hd (d) : Held I { c.engine with drawn := d } (room c.at) := ⟨h.held.key, h.held.own, h.held.few⟩
  have go {e} (y : Held I e (after c.at)) (ev) :=
    resume_steady (c := { c with engine := e }) (a := .List) ⟨h.fit.ok, h.fit.inv, nofun⟩ h.sound y ev t
  unfold engine.inner
  cases x with
  | none =>
    cases a <;> simp only [engine.failed, bind_tc_ok, uncurry] <;> refine go ?_ _ <;>
      exact ⟨h.held.key, h.held.own, h.held.few.trans (room_le _)⟩
  | some x =>
    obtain ⟨⟨ev, e⟩, q, y⟩ := WP.spec_imp_exists (perform_held A B (hd (c.engine.drawn || asks a)) h.fits x)
    cases a <;> simp only [asks, Bool.or_true, Bool.or_false] at q <;> simp only [q, bind_tc_ok, uncurry] <;> exact go y _

theorem coins_ends {c : engine.Client K St} {n} (h : Held I c.engine n) (a) : Ends (engine.coins I c a) := by
  cases a <;> unfold engine.coins <;> dsimp only
  case Blind =>
    cases e : c.engine.key with
    | none => exact ⟨_, rfl⟩
    | some x => obtain ⟨n, q⟩ := (h.key x e).1; exact ⟨_, by simp only [q, bind_tc_ok]; rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- The two versions after the one read fit in 64 bits. -/
def Low (c : desk.Clerk) : Prop := c.version.val + 2 < 2 ^ 64

theorem plan_low {c : desk.Clerk} (h : Low c) (a d t) : desk.plan c a d t ⦃ r => Low r ⦄ := by
  unfold desk.plan
  cases a <;> simp only [desk.swaps, desk.ends, desk.lists, desk.outer, lift, bind_tc_ok]
  all_goals repeat' first | exact (WP.spec_ok _).2 h | split | simp only [bind_tc_ok]

theorem timely_ends {c : accept.Config} (h : Sound c) (t x) : Ends (desk.timely c t x) := by
  have := h.period
  have := Nat.mod_le t.val c.period.val
  obtain ⟨o, e, -⟩ := WP.spec_imp_exists (get64_spec x)
  refine ends (p := fun _ => True) ?_
  unfold desk.timely
  simp only [nums, e, lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hf := sat b c.period
  generalize core.num.U64.saturating_add b c.period = f at *
  rcases o with _ | ⟨δ, rest⟩
  · simp
  simp only [uncurry]
  step as ⟨d, hd⟩
  split <;> simp

theorem read_lease_low (b) : desk.read_lease b ⦃ r => ∀ v u, r = some (v, u) → v.val + 2 < 2 ^ 64 ⦄ := by
  have mx : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  unfold desk.read_lease
  dsimp only
  split
  · simp
  step as ⟨o, ho⟩
  rcases o with _ | ⟨v, r⟩
  · simp
  simp only [uncurry]
  step as ⟨o, ho⟩
  rcases o with _ | ⟨u, r'⟩
  · simp
  simp only [uncurry]
  split
  swap; · simp
  step as ⟨m, hm⟩
  split <;> simp
  scalar_tac

theorem heard_low {c : accept.Config} (s : Sound c) {x : desk.Clerk} (h : Low x) (ev t) : desk.heard c x ev t ⦃ r => Low r.2 ⦄ := by
  have go {y} (l : Low y) (b n) : desk.goes y b n ⦃ r => Low r.2 ⦄ := by
    unfold desk.goes desk.refuse; simp only [bind_tc_ok]; split <;> exact (WP.spec_ok _).2 l
  have fi : Ends (desk.filed c x.began ev) := by
    cases ev <;> simp only [desk.filed]
    case Bytes v =>
      obtain ⟨b, e⟩ := timely_ends s x.began v.deref
      rw [e, bind_tc_ok]; cases b <;> exact ⟨_, rfl⟩
    all_goals exact ⟨_, rfl⟩
  have pe : desk.peeked x ev t ⦃ r => Low r.2 ⦄ := by
    cases ev <;> simp only [desk.peeked, desk.refuse, bind_tc_ok]
    case Bytes v =>
      obtain ⟨o, e, l⟩ := WP.spec_imp_exists (read_lease_low v.deref)
      rw [e, bind_tc_ok]
      rcases o with _ | ⟨v, u⟩
      exacts [(WP.spec_ok _).2 h, go (by exact l v u rfl) _ _]
    all_goals exact (WP.spec_ok _).2 h
  obtain ⟨_, fi⟩ := fi
  obtain ⟨_, ye⟩ : Ends (desk.yes ev) := by cases ev <;> exact ⟨_, rfl⟩
  obtain ⟨_, un⟩ : Ends (desk.unbarred ev) := by cases ev <;> exact ⟨_, rfl⟩
  unfold desk.heard
  simp only [fi, ye, un, bind_tc_ok]
  repeat' split
  all_goals first | exact (WP.spec_ok _).2 h | exact pe | exact go (by exact h) _ _

variable (I) in
def Whole (d : desk.Desk K St) : Prop := Steady I d.client d.todo ∧ Low d.clerk

theorem emit_whole {d : desk.Desk K St} (h : Whole I d) : desk.emit I d ⦃ r => Whole I r.2 ⦄ := by
  have n := fun r s => (name_eq h.1.sound r s).1
  have lo : d.clerk.version.val + 2 < 2 ^ 64 := h.2
  obtain ⟨_, p⟩ : Ends (desk.pass d.client.config d.clerk d.todo) := by
    cases d.todo <;> exact ⟨_, by simp only [desk.pass, n, bind_tc_ok]; rfl⟩
  obtain ⟨_, w⟩ : Ends (desk.wanted I d) := by
    obtain ⟨o, e⟩ := coins_ends h.1.held d.todo
    cases o <;> exact ⟨_, by simp only [desk.wanted, e, bind_tc_ok]; rfl⟩
  obtain ⟨_, o⟩ : Ends (desk.own d.client.config d.clerk) := by
    refine ends (p := fun _ => True) ?_
    unfold desk.own
    simp only [n, nums, lift, bind_tc_ok, fun v u => (lease_text_eq v u).1]
    repeat' split
    all_goals step*
  unfold desk.emit
  simp only [core.mem.replace, uncurry, p, w, o, bind_tc_ok]
  repeat' split
  all_goals first | exact (WP.spec_ok _).2 h | exact (WP.spec_ok _).2 ⟨h.1.list, h.2⟩

theorem enter_whole {d : desk.Desk K St} {a} (h : Steady I d.client a) (l : Low d.clerk) (t) : desk.enter I d a t ⦃ r => Whole I r.2 ⦄ :=
  WP.spec_bind (plan_low l ..) fun c y => emit_whole (d := { d with clerk := c, todo := a }) ⟨h, y⟩

theorem start_whole {d : desk.Desk K St} (h : Whole I d) (f t) : desk.start I d f t ⦃ r => Whole I r.2 ⦄ := by
  have a := admit_spec h.1.sound d.clerk f t
  unfold desk.start
  dsimp only at a
  split at a
  · simp only [a, bind_tc_ok, uncurry]; exact (WP.spec_ok _).2 h
  obtain ⟨s, -, a⟩ := a
  simp only [a, bind_tc_ok, uncurry, if_true]
  refine WP.spec_bind (begin_steady h.1 ..) fun ⟨b, c⟩ y => WP.spec_bind (plan_low (by exact h.2) ..) fun x l => ?_
  split <;> simp only [bind_tc_ok] <;> exact emit_whole ⟨y, l⟩

theorem resume_whole {d : desk.Desk K St} (h : Whole I d) (ev t) : desk.resume I d ev t ⦃ r => Whole I r.2 ⦄ := by
  refine WP.spec_bind (heard_low h.1.sound h.2 ..) fun ⟨y, c⟩ l => ?_
  cases y <;> simp only [uncurry, desk.follow]
  · exact emit_whole ⟨h.1, l⟩
  · exact WP.spec_bind (resume_steady h.1.fit h.1.sound (h.1.held.mono (room_le _)) ..) fun ⟨a, c'⟩ y => enter_whole y l t
  · exact (WP.spec_ok _).2 ⟨h.1, l⟩

theorem inner_whole (A : SchemeEnds I) (B : ShortEnds I) {d : desk.Desk K St} (h : Whole I d) (x t) :
    desk.inner I d x t ⦃ r => Whole I r.2 ⦄ :=
  WP.spec_bind (inner_steady A B h.1 ..) fun ⟨a, c⟩ y => enter_whole (d := { d with client := c, todo := .List }) y h.2 t

theorem open_ends (c key op site) : Ends (desk.open I c key op site) := by
  obtain ⟨b, e, -⟩ := WP.spec_imp_exists (roomy_spec c)
  obtain ⟨r, n⟩ : Ends (engine.new I c key) := by
    obtain ⟨o, e, -⟩ := WP.spec_imp_exists (kind_spec c.kind.value)
    simp only [engine.new, lift, e, bind_tc_ok, memory]
    rcases o with _ | x
    · exact ⟨_, rfl⟩
    obtain ⟨b, e, -⟩ := WP.spec_imp_exists (config_ok_spec { c with kind := x })
    simp only [e, bind_tc_ok]
    split <;> exact ⟨_, rfl⟩
  simp only [desk.open, e, n, bind_tc_ok]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.convert.FromSame.from,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] <;> (repeat' split) <;> exact ⟨_, rfl⟩

theorem made_key {c key c₀} (h : made I code k c key = some c₀) : c₀.engine.key = none := by
  simp only [made, engine.new, lift, bind_tc_ok, Impl.Tok.Engine.val_bind, memory] at h
  rcases e : val (kind.kind c.kind.value) with _ | _ | x <;> simp [e, Impl.Tok.Engine.val_ok, Impl.Tok.Engine.val_bind] at h
  rcases e₃ : val (accept.config_ok { c with kind := x }) with _ | _ | _ <;> simp [e₃, Impl.Tok.Engine.val_ok] at h
  rw [← h.2.2]

variable [Ind.Secrets]

theorem reach_whole (A : SchemeEnds I) (B : ShortEnds I) {d : desk.Desk K St} (h : Reach k I code d) : Whole I d := by
  have use {x : Result (desk.Io × desk.Desk K St)} {r} (s : x ⦃ r => Whole I r.2 ⦄) (e : x = .ok r) : Whole I r.2 := by
    rwa [e, WP.spec_ok] at s
  induction h with
  | @opened c no op site d e =>
    have f := reach_fit (.opened e)
    rw [opened_eq] at e
    split at e
    swap; · cases e
    obtain ⟨c₀, m, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨x, y, z, p, -⟩ := made_facts _ _ _ m
    refine ⟨⟨f, x ▸ sound_of z p ‹_ ∧ _›.1, ?_, trivial⟩, show 0 + 2 < _ by decide⟩
    have n : c₀.engine.key = none := made_key m
    exact ⟨by simp [n], by simp [n], by rw [y.2.2]; simp⟩
  | start _ e ih => exact use (start_whole ih ..) e
  | resume _ e ih => exact use (resume_whole ih ..) e
  | inner _ e ih => exact use (inner_whole A B ih ..) e

theorem returns (A : SchemeEnds I) (B : ShortEnds I) : Returns k I code :=
  have v {α} {x : Result α} (h : Ends x) : (val x).isSome := by obtain ⟨_, rfl⟩ := h; simp [Impl.Tok.Engine.val_ok]
  ⟨fun _ _ _ _ => v (open_ends ..), fun _ h =>
    have w := reach_whole A B h
    ⟨fun _ _ => v (ends (start_whole w ..)), fun _ _ => v (ends (resume_whole w ..)), fun _ _ => v (ends (inner_whole A B w ..))⟩⟩

theorem returns_plain : Returns k Impl.Scheme.plain code := returns Bridge.plain_ends Hold.plain_short

end Sylvanite.Tok.Desk
