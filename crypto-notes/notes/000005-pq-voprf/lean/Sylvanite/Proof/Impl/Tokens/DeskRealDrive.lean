import Sylvanite.Proof.Impl.Tokens.DeskRealClerk
import Sylvanite.Proof.Impl.Tokens.IndRealRel
import Sylvanite.Proof.Impl.Tokens.Gate
import Sylvanite.Proof.Math.Tokens.Bis
/-! The loop over `Coins` and `drive`. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Impl.Tok.Shape

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} (l : Limits) (k : Kind) (I : sylvanite_core.scheme.Scheme T K St Sk E)
  (code : U8) [sylvanite_core.Hasher] [Secrets]

abbrev Below (K St : Type) := (ℕ → Ind.User K St) × Shared

/-- A program of the adversary over the clients. -/
noncomputable def below {α} (A : Adv M α) (s : Below K St) : M.Adv Empty Empty.elim (α × Below K St) :=
  wrap ((clients l 300 (fun _ => True) I code k M).real leak) A s

theorem below_bind {α β} (A : Adv M α) (f : α → Adv M β) (s : Below K St) : below l k I code (A >>= f) s =
    below l k I code A s >>= fun o => below l k I code (f o.1) o.2 := wrap_bind ..
theorem below_map {α β} (A : Adv M α) (f : α → β) (s : Below K St) : below l k I code (f <$> A) s =
    (fun o => (f o.1, o.2)) <$> below l k I code A s := wrap_map ..
theorem below_pure {α} (a : α) (s : Below K St) : below (M := M) l k I code (pure a) s = pure (a, s) := rfl

theorem below_send (n i) (s : Below K St) : below (M := M) l k I code (send n i) s =
    (fun o => (o.1.head?, Function.update s.1 n o.2.1, o.2.2)) <$> client l 300 (fun _ => True) I code k i (s.1 n) s.2 := by
  obtain ⟨s, h⟩ := s
  unfold send below
  erw [wrap_map, wrap_call, Machine.real, if_pos trivial]
  erw [Functor.map_map]; rfl

theorem below_whole (n) (s : Below K St) : below (M := M) l k I code (whole n) s = pure ((s.1 n).whole, s) := wrap_call ..

/-- Only the object `i` has changed. -/
structure Alone (u u' : Ind.User K St) (i : ℕ) : Prop where
  cfg : u'.cfg = u.cfg
  no : u'.no = u.no
  records : u'.records = u.records
  shelves : u'.shelves = u.shelves
  tabs : ∀ j ≠ i, u'.tabs true j = u.tabs true j

def dueAt (u : Ind.User K St) (i : ℕ) : Prop := ∃ x ∈ u.tabs true i, x.todo.isSome ∧ ∃ p, x.now.at = .DueSwap p

/-- After the engine has given the action `a`. -/
structure Entered (d : desk.Desk K St) (c : Clerk) (now : U64) (u : Ind.User K St) (i : ℕ) (a : Action) (io : desk.Io)
    (d' : desk.Desk K St) : Prop where
  tab : ∃ x ∈ u.tabs true i, x.now = d'.client ∧ x.todo = (if ended a then none else some a) ∧ x.asked = now.val ∧
    x.drawn = d'.client.engine.drawn
  out : inward a = false
  pair : Pair d'.client.at a
  cfg : d'.client.config = d.client.config
  kept : d'.site = d.site ∧ d'.clerk.shelf = d.clerk.shelf
  same : Same d'.clerk c
  last : d'.clerk.last.val = (c.plan (Ind.shown a) d'.client.engine.drawn now.val).last
  stage : d'.clerk.stage = stg (c.plan (Ind.shown a) d'.client.engine.drawn now.val).stage
  io : io = ioOf d.client.config d'.clerk a (c.plan (Ind.shown a) d'.client.engine.drawn now.val).stage
  todo : (c.plan (Ind.shown a) d'.client.engine.drawn now.val).stage ≠ .idle →
    (c.plan (Ind.shown a) d'.client.engine.drawn now.val).stage ≠ .pass → d'.todo = a

def Lost (o : Option (desk.Io × desk.Desk K St)) (a : Option Action) (u : Ind.User K St) (i : ℕ) : Prop :=
  (∀ x ∈ o, (∃ n, x.1 = .Coins n) ∧ ∀ p, x.2.client.at ≠ .DueSwap p) ∧ (∀ y ∈ a, inward y) ∧ ¬ dueAt u i

def Driven (d : desk.Desk K St) (c : Clerk) (now : U64) (n i : ℕ) (sh : Bool) (s : Below K St)
    (o : Option (desk.Io × desk.Desk K St)) (o' : Option Action × Below K St) : Prop :=
  (∀ j ≠ n, o'.2.1 j = s.1 j) ∧ Alone (s.1 n) (o'.2.1 n) i ∧ o'.2.2.time = s.2.time ∧ o'.2.2.users = s.2.users ∧
  (Lost o o'.1 (o'.2.1 n) i ∨ ∃ a io d', o = some (io, d') ∧ o'.1 = some (Ind.shown a) ∧ Entered d c now (o'.2.1 n) i a io d' ∧
    d'.client.memory.shown = sh)

omit [sylvanite_core.Hasher] [Secrets] in
theorem shown_inward (a) : inward (Ind.shown a) = inward a ∧ draws (Ind.shown a) = draws a := by
  cases a <;> first | exact ⟨rfl, rfl⟩ | (rw [shown_swap]; exact ⟨rfl, rfl⟩)

omit [sylvanite_core.Hasher] [Secrets] in
theorem enter_alone (u : Ind.User K St) (i t now r) : Alone u (u.enter true i t now r).2 i := by
  unfold User.enter
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun j e => put_other u.tabs (a := true) (b := true) _ fun x => e x.2⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem Alone.trans {u u' u'' : Ind.User K St} {i} (a : Alone u u' i) (b : Alone u' u'' i) : Alone u u'' i :=
  ⟨b.cfg.trans a.cfg, b.no.trans a.no, b.records.trans a.records, b.shelves.trans a.shelves, fun j e => (b.tabs j e).trans (a.tabs j e)⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem inward_facts {a p} (w : inward a) (h : Pair p a) : ended a = false ∧ counts a = false ∧ ∀ x, p ≠ .DueSwap x := by
  refine ⟨by cases a <;> simp_all [inward, ended], by cases a <;> simp_all [inward, counts], ?_⟩
  rintro x rfl
  cases a <;> simp_all [inward, keyed, Pair]

omit [sylvanite_core.Hasher] [Secrets] in
theorem coins_some (cl : engine.Client K St) {a} (w : inward a) : ∀ o, val (engine.coins I cl a) = some o → o.isSome := by
  cases a <;> simp_all [inward, engine.coins, Impl.Tok.Engine.val_ok]
  cases cl.engine.key <;> simp [Impl.Tok.Engine.val_ok, Impl.Tok.Engine.val_bind]
  cases val (I.blind_coins _) <;> simp

omit [Secrets] in
theorem work_none (b now f) {r : Result (desk.Io × desk.Desk K St)} (h : val r = none) : work (M := M) I b now f r = pure none := by
  unfold work; rw [h]

omit [sylvanite_core.Hasher] [Secrets] in
theorem drive_none (n i b now f) : drive (M := M) n i b now f none = pure none := by cases f <;> rfl

theorem drive_bis {c : Clerk} {now : U64} {n i : ℕ} {broken} (cb : c.began < 2 ^ 63) (cv : c.version < 2 ^ 63 + 64) (nb : now.val < 2 ^ 63)
    (fuel : ℕ) {d : desk.Desk K St} {s : Below K St} {u : Ind.User K St} {t : Ind.Tab K St} {r sh cf} {c₀ : engine.Client K St}
    (same : Same d.clerk c) (so : Sound d.client.config) (kept : Post r (Kept c₀ t.drawn)) (e₁ : c₀.config = d.client.config)
    (e₂ : c₀.memory.shown = sh) (cfg : u.cfg = some cf) (rd : Ind.Reads 300 s.2.time cf.2 now) :
    Bis (Driven d c now n i sh (Function.update s.1 n u, s.2))
      (work (M := M) I broken now fuel (r >>= fun x => desk.enter I { d with client := x.2 } x.1 now))
      (below l k I code (drive n i broken now fuel (u.enter true i t now r).1.head?)
        (Function.update s.1 n (u.enter true i t now r).2, s.2)) := by
  induction fuel using Nat.strong_induction_on generalizing d s u t r c₀ with | _ fuel ih => ?_
  have al := enter_alone u i t now r
  have fin {o a} (h : Lost o a (u.enter true i t now r).2 i ∨ ∃ x io d', o = some (io, d') ∧ a = some (Ind.shown x) ∧
      Entered d c now (u.enter true i t now r).2 i x io d' ∧ d'.client.memory.shown = sh) :
      Driven d c now n i sh (Function.update s.1 n u, s.2) o (a, Function.update s.1 n (u.enter true i t now r).2, s.2) :=
    ⟨fun j e => by simp [Function.update_of_ne e], by simpa using al, rfl, rfl, by simpa using h⟩
  rcases hr : val r with _ | ⟨a, cl⟩
  · rw [work_none I _ _ _ (by rw [Impl.Tok.Engine.val_bind, hr]; rfl)]
    have : (u.enter true i t now r).1.head? = none := by simp [User.enter, hr]
    rw [this, drive_none]
    exact .pure (fin (.inl ⟨(fun _ h => by cases h), (fun _ h => by cases h), by simp [dueAt, User.enter, hr, put_self]⟩))
  obtain rfl := Impl.Tok.Engine.val_some.1 hr
  have kp := kept _ rfl
  obtain ⟨la, hl, pl⟩ := plan_eq same a (d := cl.engine.drawn) (d' := cl.engine.drawn) (fun _ => rfl) cb nb
  have en : u.enter true i t now (.ok (a, cl)) = ([Ind.shown a], { u with tabs := put u.tabs true i (some { t with
      now := cl, todo := if ended a then none else some a, asked := now.val, opened := if ended a then [] else t.opened }) }) := by
    simp [User.enter, hr]
  have so' : Sound cl.config := by rw [kp.cfg, e₁]; exact so
  simp only [bind_tc_ok, desk.enter, pl]
  by_cases w : inward a
  swap
  · rw [if_neg w]
    have em := emit_eq I { d with client := cl, todo := a, clerk := { d.clerk with
      last := la, stage := stg (c.plan (Ind.shown a) cl.engine.drawn now.val).stage } } rfl so' (same.began ▸ cb) (same.version ▸ cv)
    have nc : ∀ cf kk s m, ioOf cf kk a s ≠ .Coins m := fun _ _ s _ => by
      cases s <;> simp only [ioOf] <;> (try split) <;> nofun
    have : ∀ io d', (∀ m, io ≠ .Coins m) → work (M := M) I broken now fuel (.ok (io, d')) = pure (some (io, d')) := fun io d' h => by
      unfold work; rw [Impl.Tok.Engine.val_ok]; split
      · rename_i e; cases e; exact (h _ rfl).elim
      · rfl
    rw [em, this _ _ (nc _ _ _)]
    have : drive (M := M) n i broken now fuel (u.enter true i t now (.ok (a, cl))).1.head? = pure (some (Ind.shown a)) := by
      rw [en]; cases fuel <;> simp [drive, shown_inward, w]
    rw [this]
    refine .pure (fin (.inr ⟨a, _, _, rfl, rfl, ?_, ?_⟩))
    · rw [en]
      exact ⟨by simpa [put_self] using kp.drawn.symm, by simpa using w, kp.pair, kp.cfg.trans e₁, ⟨rfl, rfl⟩,
        ⟨same.1, same.2, same.3, same.4, same.5⟩, hl, rfl, by rw [← e₁, ← kp.cfg], fun x y => if_neg (not_or.2 ⟨x, y⟩)⟩
    · exact kp.shown.trans e₂
  rw [if_pos w]
  have ne := inward_facts w kp.pair
  dsimp only at ne
  have em := emit_work I { d with client := cl, todo := a, clerk := { d.clerk with last := la, stage := 2#u8 } } rfl w
  dsimp only at em
  rcases fuel with _ | fuel
  · have : drive (M := M) n i broken now 0 (u.enter true i t now (.ok (a, cl))).1.head? = pure (some (Ind.shown a)) := by rw [en]; rfl
    rw [this]
    have : ∀ r, work (M := M) I broken now 0 r = pure (val r) := fun r => by unfold work; split <;> simp_all
    rw [this, em]
    refine .pure (fin (.inl ⟨?_, by simp [shown_inward, w], by simp [en, dueAt, put_self, ne]⟩))
    rintro _ h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨⟨_, rfl⟩, ne.2.2⟩
  set u₁ := (u.enter true i t now (.ok (a, cl))).2 with hu
  let d₁ : desk.Desk K St := { d with client := cl, todo := .List, clerk := { d.clerk with last := la, stage := 2#u8 } }
  have back {o o' h} (ht : h.time = s.2.time ∧ h.users = s.2.users)
      (x : Driven d₁ c now n i sh (Function.update (Function.update s.1 n u₁) n u₁, h) o o') :
      Driven d c now n i sh (Function.update s.1 n u, s.2) o o' := by
    obtain ⟨x₁, x₂, x₃, x₄, x₅⟩ := x
    refine ⟨fun j e => by simpa [Function.update_of_ne e] using x₁ j e, ?_, x₃.trans ht.1, x₄.trans ht.2, x₅.imp_right ?_⟩
    · simp only [Function.update_self] at x₂ ⊢; exact al.trans x₂
    · rintro ⟨b, io, d', y₁, y₂, y, y₃⟩
      have z : cl.config = d.client.config := kp.cfg.trans e₁
      exact ⟨b, io, d', y₁, y₂, { y with cfg := y.cfg.trans z, io := z ▸ y.io }, y₃⟩
  have dr : drive (M := M) n i broken now (fuel + 1) (u.enter true i t now (.ok (a, cl))).1.head? =
      send n (.step true i failed (if broken = some (16 - fuel) ∧ draws a then some false else none) now) >>= drive n i broken now fuel := by
    rw [en]; simp [drive, shown_inward, w]
  have tb : u₁.tabs true i = some { t with now := cl, todo := some a, asked := now.val } := by simp [hu, en, put_self, ne]
  have go (x) (st : List ℕ × ℕ) := (ih fuel (Nat.lt_succ_self _) (d := d₁) (s := (Function.update s.1 n u₁, { s.2 with starts := st.2 }))
    (u := u₁) (t := { t with now := cl, todo := some a, asked := now.val, drawn := t.drawn || asks a, opened := st.1 })
    (r := engine.inner I cl a x now) (c₀ := cl) ⟨same.1, same.2, same.3, same.4, same.5⟩ so'
    (kp.drawn ▸ inner_kept I cl a x now) rfl (kp.shown.trans e₂) (al.cfg.trans cfg) rd)
  have inn (x) : desk.inner I { d with client := cl, todo := a, clerk := { d.clerk with last := la, stage := 2#u8 } } x now =
      engine.inner I cl a x now >>= fun y => desk.enter I { d₁ with client := y.2 } y.1 now := rfl
  rw [dr, below_bind, below_send, bind_map_left]
  simp only [Function.update_self, client, al.cfg.trans cfg, tb]
  rw [if_neg (by simp [rd, Late, ne])]
  unfold work
  rw [em]
  have cs := coins_some I cl w
  rcases hc : val (engine.coins I cl a) with _ | _ | m
  · simp only [Option.join_none, Option.map_none, pure_bind, User.enter, show val (.fail .panic : Result (Action × engine.Client K St)) = none from rfl,
      List.head?_nil, drive_none]
    refine .pure ⟨fun j e => by simp [Function.update_of_ne e], ?_, rfl, rfl, .inl ⟨(fun _ h => by cases h), (fun _ h => by cases h), by simp [dueAt, put_self]⟩⟩
    simp only [Function.update_self]
    exact al.trans ⟨rfl, rfl, rfl, rfl, fun j e => put_other u₁.tabs (a := true) (b := true) _ fun x => e x.2⟩
  · cases cs _ hc
  simp only [Option.join_some, Option.map_some, inn]
  by_cases b : broken = some (16 - fuel) ∧ draws a
  · simp only [if_pos b]
    simp only [b.2, and_self, if_true, Option.isSome_some, pure_bind]
    exact Gt.bis_mono (go none (t.opened, s.2.starts)) fun _ _ => back ⟨rfl, rfl⟩
  · simp only [if_neg b, Option.isSome_none, Bool.false_eq_true, false_and, if_false, bind_map_left]
    exact .same _ fun x => Gt.bis_mono (go (some x) (sessions { t with now := cl, todo := some a, asked := now.val } s.2.starts a)) fun _ _ => back ⟨rfl, rfl⟩

end Sylvanite.Tok.Desk
