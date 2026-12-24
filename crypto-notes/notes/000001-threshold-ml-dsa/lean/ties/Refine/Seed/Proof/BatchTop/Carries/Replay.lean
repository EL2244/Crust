import Refine.Seed.Proof.BatchTop.Carries.Steady

/-! # Seven passes teach the wrapper all that a replay reads -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)
open _root_.Seed.Phase (capsule parts dealing trueDeal trueShare trueSlices under catchUp_name Frame slices maskedOf)
open _root_.Seed.Phase.Real (mark)

variable {st : setup.Setup} {G : Given st}

theorem has_refl (y : Y G) (c : DCall (frame G).toCore Dig) : Has y y c := by
  rcases c with _ | (_ | _ | _ | _ | _) | _ | _ | _ <;> first | trivial | rfl | exact ⟨rfl, rfl⟩

/-- A member, what it knows and a delivery. -/
structure CaseOf (st : setup.Setup) (τ : _root_.Seed.Phase.Types) where
  T : Posts
  Nm : Names st
  vk : Holder → Vk
  known : List (Part F τ)
  m : Member F τ
  t : Trail
  j : F
  b : List ℕ
variable (G) in
abbrev Case := CaseOf st (τ G)

namespace Case
variable (D : Case G) (y y' y'' : Y G)
abbrev i := inbox D.T D.Nm D.vk D.known D.m D.t D.j D.b y
abbrev at' (k : Step → Ctx (τ G)) := inboxAt y.2.2.1 D.T D.Nm D.vk D.known D.m D.t D.j D.b k
abbrev ctx := contexts D.T D.Nm D.vk D.known D.m D.t D.j D.b y
abbrev n := catchUp (host y).plan D.m (D.i y)
abbrev nm := nameOf (host y).plan D.m
abbrev fr := frameOf (host y).plan (D.n y)
abbrev r := runOf (host y).plan (D.n y)
abbrev sd := seedsIn (host y).plan D.m (view (host y).plan D.m (D.i y)).1
abbrev H := (host y').tables (D.nm y) (D.fr y).joins
abbrev W := wants D.T D.Nm D.vk D.known D.m D.t D.j D.b y
abbrev K := Learnt D.T D.Nm D.vk D.known D.m D.t D.j D.b y y' y''
abbrev A := First D.known D.m D.b y y'

variable {D y y' y''} (hl : D.m.last = some .reveal)
theorem fr_name : (D.fr y).name = D.nm y := catchUp_name (q := (host y).plan) (m := D.m) (D.i y)
theorem A.refl : D.A y y := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl⟩
theorem at_named (A : D.A y y') {k k' s} (hs : s ≠ .deal) (e : k' s = k s) : (D.at' y' k').1 s = (D.at' y k).1 s :=
  (inboxAt_eq A.marked A.parted fun _ => ⟨e, fun c => absurd c hs⟩).1

include hl
theorem ctx_named {s} (hs : s = .join ∨ s = .decide ∨ s = .reveal) : D.ctx y s = .name (D.nm y) := by
  unfold ctx contexts
  dsimp only
  rw [if_neg (not_not.2 hl), if_neg (by rcases hs with rfl | rfl | rfl <;> simp)]
  rcases hs with rfl | rfl | rfl <;> exact congrArg Ctx.name (catchUp_name _)
theorem join_eq (A : D.A y y') {k} (e : k .join = .name (D.nm y)) : (D.at' y' k).1 .join = (D.i y).1 .join :=
  at_named A nofun (e.trans (ctx_named hl (.inl rfl)).symm)
theorem frame_eq (A : D.A y y') {k} (e : k .join = .name (D.nm y)) :
    frameOf (host y').plan (catchUp (host y').plan D.m (D.at' y' k)) = D.fr y :=
  frame_caught (q := (host y).plan) (o := (host y').plan) (join_eq hl A e)
theorem fr_eq (A : D.A y y') : D.fr y' = D.fr y := frame_eq hl A (ctx_named (y := y') hl (.inl rfl))
theorem sd_eq (A : D.A y y') : D.sd y' = D.sd y := by
  have e : (view (host y').plan D.m (D.i y')).1 .reveal = (view (host y).plan D.m (D.i y)).1 .reveal :=
    under_fst (x := D.i y) (x' := D.i y') (at_named (s := .reveal) A nofun ((ctx_named (y := y') hl (.inr (.inr rfl))).trans
      (ctx_named (y := y) hl (.inr (.inr rfl))).symm)) _
  unfold sd seedsIn
  rw [e]
  rfl
theorem listed_is (x) : (host y).listed D.m x = (frameOf (host y).plan (catchUp (host y).plan D.m x)).joins := by
  unfold Host.listed
  rw [if_neg (by simp [hl]), if_pos hl]
theorem tables_eq (A : D.A y y') : (host y').tablesOf D.m (D.i y') = D.H y y' := by
  unfold Host.tablesOf
  rw [listed_is hl, show frameOf (host y').plan (catchUp (host y').plan D.m (D.i y')) = D.fr y from fr_eq hl A]
  rfl
theorem caught_eq : caughtOf D.T D.Nm D.vk D.known D.m D.t D.j D.b y = D.n y := if_pos hl

/-- The calls that a shown seed brings. -/
theorem seed_mem (A : D.A y y') {l s} (hs : D.sd y l = some s) :
    let q := (host y').plan; let H := D.H y y'; let d := dealing q H (D.fr y) l s
    .peek (.keySeed (D.nm y, l, s)) ∈ D.W y' ∧ .peek (.dealt (D.nm y, (D.fr y).joins) l s) ∈ D.W y' ∧
    .hash (.id (D.r y', l, d)) ∈ D.W y' ∧
    (∀ κ, .hashWeigh (D.r y') κ l (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) d.1) ∈ D.W y') ∧
    ∀ k ∈ committee st, .peek (.coins ((D.nm y, (D.fr y).joins), l, s, k)) ∈ D.W y' ∧
      .hash (.part (parts (τ := τ G) q H (D.fr y) l s k)) ∈ D.W y' ∧
      .hash (.slice (trueSlices q H (D.n y') (D.sd y) l k)) ∈ D.W y' ∧
      ∀ c ∈ capsule q H (D.fr y) l s k, ∀ κ, .hashStream (D.r y') κ l k c.2 ∈ D.W y' ∧ ∀ s' ∈ D.sd y k,
        .hashStream (D.r y') κ l k (q.kem.decaps (keyPair q H (D.nm y) k s').2 c.1) ∈ D.W y' := by
  have key : ∀ c ∈ seedCalls D.T D.Nm D.vk D.known D.m D.t D.j D.b y' l s, c ∈ D.W y' := fun c =>
    mem_seed hl ((congrFun (sd_eq hl A) l).trans hs)
  unfold seedCalls trueDeal at key
  dsimp only at key
  rw [caught_eq hl, tables_eq hl A, show seedsIn (host y').plan D.m (view (host y').plan D.m (D.i y')).1 = D.sd y from
    sd_eq hl A, show frameOf (host y').plan (D.n y') = D.fr y from fr_eq hl A, hs] at key
  refine ⟨key _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)),
    key _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    key _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)), fun κ => key _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))), fun k hk => ?_⟩
  · cases κ
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]
  replace key := fun c hc => key c (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_toFinset.1 hk, hc⟩))
  refine ⟨key _ (List.mem_append_left _ List.mem_cons_self),
    key _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    key _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    fun c hc κ => ?_⟩
  rw [Option.mem_def.1 hc] at key
  have hκ : κ ∈ [false, true] := by cases κ <;> simp
  refine ⟨key _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨κ, hκ, List.mem_cons_self⟩)), fun s' h' => key _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨κ, hκ, List.mem_cons_of_mem _ ?_⟩))⟩
  rw [Option.mem_def.1 h']
  exact List.mem_singleton_self _
omit hl

/-! ## The second pass: the run after late joins, and what the shown seeds give -/

variable (D y y') in
structure Second : Prop where
  first : D.A y y'
  run : (D.fr y).run (host y').plan = D.r y
  seed : ∀ l s, D.sd y l = some s → Has y y' (.peek (.keySeed (D.nm y, l, s))) ∧
    Has y y' (.peek (.dealt (D.nm y, (D.fr y).joins) l s)) ∧
    ∀ k ∈ committee st, Has y y' (.peek (.coins ((D.nm y, (D.fr y).joins), l, s, k)))
theorem Second.refl : D.Second y y :=
  ⟨A.refl, rfl, fun _ _ _ => ⟨has_refl _ _, has_refl _ _, fun _ _ => has_refl _ _⟩⟩
theorem Second.runOf (B : D.Second y y') {n} (e : frameOf (host y').plan n = D.fr y) : runOf (host y').plan n = D.r y := by
  unfold _root_.Seed.Phase.runOf
  rw [e]
  exact B.run
theorem joins_in (ht : Tidy (committee st) D.m) {k} (h : ((D.fr y).joins k).isSome) : k ∈ committee st := by
  obtain ⟨J, a, c, e, hJ⟩ := _root_.Seed.Phase.catchUp_eq (host y).plan D.m (D.i y)
  change (((catchUp (host y).plan D.m (D.i y)).joins.getD fun _ => none) k).isSome at h
  rw [e] at h
  dsimp only at h
  rcases hJ with rfl | ⟨J', rfl, hJ⟩
  · rcases e : D.m.joins with _ | J <;> rw [e] at h
    · cases h
    · exact ht.joins J e k h
  · exact active_sub (hJ k h)
theorem Second.capsule (B : D.Second y y') (ht : Tidy (committee st) D.m) {l s} (hs : D.sd y l = some s) (k) :
    capsule (host y').plan (D.H y y') (D.fr y) l s k = capsule (host y).plan (D.H y y) (D.fr y) l s k := by
  unfold _root_.Seed.Phase.capsule
  rcases e : (D.fr y).joins k with _ | ek
  · rfl
  exact congrArg (fun u => some ((kem G).encaps ek u)) ((B.seed l s hs).2.2 k (joins_in ht (by rw [e]; rfl)))
theorem Second.pair (B : D.Second y y') {l s} (hs : D.sd y l = some s) :
    (keyPair (host y').plan (D.H y y') (D.nm y) l s).1 = (keyPair (host y).plan (D.H y y) (D.nm y) l s).1 ∧
    ∀ c, (host y').plan.kem.decaps (keyPair (host y').plan (D.H y y') (D.nm y) l s).2 c =
      (host y).plan.kem.decaps (keyPair (host y).plan (D.H y y) (D.nm y) l s).2 c :=
  ⟨congrArg (fun u => ((kem G).keygen u).1) (B.seed l s hs).1,
    fun c => congrArg (fun u => (kem G).decaps ((kem G).keygen u).2 c) (B.seed l s hs).1⟩

include hl
theorem second (A : D.A y y') (K : D.K y y' y'') : D.Second y y'' := by
  refine ⟨K.first, ?_, fun l s hs => ?_⟩
  · have := K (.hash (.run (D.nm y', (host y').listed D.m (D.i y')))) (mem_fixed (by simp [fixedIn]))
    rw [listed_is hl, show frameOf (host y').plan (catchUp (host y').plan D.m (D.i y')) = D.fr y from fr_eq hl A] at this
    show y''.2.2.1 (.run ((D.fr y).name, (D.fr y).joins)) = y.2.2.1 (.run ((D.fr y).name, (D.fr y).joins))
    rw [fr_name]
    exact this
  · obtain ⟨h1, h2, -, -, h3⟩ := seed_mem hl A hs
    exact ⟨K _ h1, K _ h2, fun k hk => K _ (h3 k hk).1⟩
theorem Second.r_eq (B : D.Second y y') : D.r y' = D.r y := B.runOf (fr_eq hl B.first)
/-- The contexts under which the posts for the digest of the dealings are read. -/
theorem Second.middle (B : D.Second y y') :
    let k := context (host y').plan (catchUp (host y').plan D.m (D.at' y' (context (host y').plan D.m)))
    k .join = .name (D.nm y) ∧ k .deal = .run (D.r y) ∧ k .state = .run (D.r y) :=
  ⟨congrArg Ctx.name (catchUp_name _), congrArg Ctx.run (B.runOf (frame_eq hl B.first rfl)),
    congrArg Ctx.run (B.runOf (frame_eq hl B.first rfl))⟩
theorem Second.ctx_run (B : D.Second y y') {s} (hs : s = .deal ∨ s = .state) : D.ctx y' s = .run (D.r y) := by
  unfold ctx contexts
  dsimp only
  rw [if_neg (not_not.2 hl), if_neg (by rcases hs with rfl | rfl <;> simp)]
  rcases hs with rfl | rfl
  exacts [(B.middle hl).2.1, (B.middle hl).2.2]
omit hl

/-! ## The third and fourth passes: dealings, streams and parts -/

variable (D y y') in
structure Third : Prop where
  second : D.Second y y'
  headed : Headed y.2.2.1 y'.2.2.1 D.m D.b (D.r y)
  stream : ∀ l s, D.sd y l = some s → ∀ k, ∀ c ∈ capsule (host y).plan (D.H y y) (D.fr y) l s k, ∀ κ,
    Has y y' (.hashStream (D.r y) κ l k c.2) ∧ ∀ s' ∈ D.sd y k, Has y y' (.hashStream (D.r y) κ l k
      ((host y).plan.kem.decaps (keyPair (host y).plan (D.H y y) (D.nm y) k s').2 c.1))
theorem Third.refl : D.Third y y :=
  ⟨.refl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => ⟨has_refl _ _, fun _ _ => has_refl _ _⟩⟩
theorem Third.same (C : D.Third y y') (ht : Tidy (committee st) D.m) {l s} (hs : D.sd y l = some s) :
    Same (host y).plan (host y').plan (D.H y y) (D.H y y') (D.fr y) l s :=
  ⟨C.second.run, C.second.capsule ht hs, fun κ k c hc => (C.stream l s hs k c hc κ).1, (C.second.seed l s hs).2.1.1,
    (C.second.seed l s hs).2.1.2⟩
variable (y) in
/-- The input that names the dealing of l in the state n. -/
def nameBy (n : Member F (τ G)) (l : F) : Option (In (frame G).toCore Dig) :=
  match n.seen .deal l with
  | some (_, .deal d) => some (.id (runOf (host y).plan n, l, d))
  | some (_, .malformed _ u) => some (.id (runOf (host y).plan n, l, fun _ => y.2.2.1 (.part none), mark (frame G).toCore l u))
  | _ => none
theorem rec_named (n : Member F (τ G)) : recorded (host y).plan n = y.2.2.1 (.counted (runOf (host y).plan n,
    fun l => if l ∈ active (host y).plan n then (nameBy y n l).map y.2.2.1 else none)) := by
  refine congrArg (fun x => y.2.2.1 (.counted (runOf (host y).plan n, x))) (funext fun l => ?_)
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  unfold nameBy
  rcases n.seen .deal l with _ | ⟨c, u⟩
  · rfl
  · cases u <;> rfl
theorem Second.nameBy (B : D.Second y y') {n} (e : frameOf (host y').plan n = D.fr y)
    (e' : n.seen .deal = (D.n y).seen .deal) : nameBy y' n = nameBy y (D.n y) := by
  funext l
  unfold Case.nameBy
  rw [e', B.runOf e, B.first.marked.none]

include hl
theorem third (ht : Tidy (committee st) D.m) (B : D.Second y y') (K : D.K y y' y'') : D.Third y y'' := by
  refine ⟨second hl B.first K, fun e he a ha => K (.hash a) (mem_post he ?_), fun l s hs k c hc κ => ?_⟩
  · rw [show contexts D.T D.Nm D.vk D.known D.m D.t D.j D.b y' .deal = _ from B.ctx_run hl (.inl rfl),
      postIn_eq B.first.marked]
    exact ha
  · have hk : k ∈ committee st := joins_in (y := y) ht (by
      obtain ⟨ek, e, -⟩ := Option.map_eq_some_iff.1 hc
      rw [e]; rfl)
    obtain ⟨h1, h2⟩ := ((seed_mem hl B.first hs).2.2.2.2 k hk).2.2.2 c (by rw [B.capsule ht hs]; exact hc) κ
    rw [B.r_eq hl] at h1 h2
    exact ⟨K _ h1, fun s' h' => K _ (by have := h2 s' h'; rwa [(B.pair h').2] at this)⟩
theorem Third.seen (C : D.Third y y') {k} (e : k .join = .name (D.nm y)) (e' : k .deal = .run (D.r y)) :
    (catchUp (host y').plan D.m (D.at' y' k)).seen .deal = (D.n y).seen .deal := by
  have c := (Second.refl (D := D) (y := y)).ctx_run hl (.inl rfl)
  refine deals_caught (q := (host y).plan) (o := (host y').plan) (join_eq hl C.second.first e)
    (inboxAt_eq C.second.first.marked C.second.first.parted fun _ => ⟨e'.trans c.symm, fun _ => ?_⟩).1 ?_
  · rw [c]
    exact C.headed
  · have := C.second.run
    rw [Frame.run, fr_name] at this
    exact this
theorem Third.named (C : D.Third y y') : namedOf D.T D.Nm D.vk D.known D.m D.t D.j D.b y' = nameBy y (D.n y) := by
  rw [← C.second.nameBy (fr_eq hl C.second.first)
    (C.seen hl (ctx_named (y := y') hl (.inl rfl)) (C.second.ctx_run hl (.inl rfl))), ← caught_eq hl]
  rfl
omit hl

variable (D y y') in
structure Fourth : Prop where
  third : D.Third y y'
  named : ∀ l ∈ committee st, ∀ a ∈ nameBy y (D.n y) l, y'.2.2.1 a = y.2.2.1 a
  part : ∀ l s, D.sd y l = some s → ∀ k, y'.2.2.1 (.part (parts (τ := τ G) (host y).plan (D.H y y) (D.fr y) l s k)) =
    y.2.2.1 (.part (parts (τ := τ G) (host y).plan (D.H y y) (D.fr y) l s k))
variable (D y y') in
structure Fifth : Prop where
  fourth : D.Fourth y y'
  counted : y'.2.2.1 (.counted (D.r y, fun l => if l ∈ active (host y).plan (D.n y) then
    (nameBy y (D.n y) l).map y.2.2.1 else none)) = recorded (host y).plan (D.n y)
  weigh : ∀ l s, D.sd y l = some s → ∀ κ, Has y y' (.hashWeigh (D.r y) κ l
    (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) (dealing (host y).plan (D.H y y) (D.fr y) l s).1))
theorem Fifth.refl : D.Fifth y y :=
  ⟨⟨.refl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, (rec_named _).symm, fun _ _ _ _ => has_refl _ _⟩
theorem Fourth.ids (E : D.Fourth y y') : (fun l => if l ∈ active (host y).plan (D.n y) then
    (nameBy y (D.n y) l).map y'.2.2.1 else none) = fun l => if l ∈ active (host y).plan (D.n y) then
    (nameBy y (D.n y) l).map y.2.2.1 else none := funext fun l => ite_congr rfl (fun k => by
  rcases e : nameBy y (D.n y) l with _ | a
  · rfl
  · exact congrArg some (E.named l (active_sub k) a e)) fun _ => rfl
theorem Fifth.recorded (E : D.Fifth y y') {n} (e : frameOf (host y').plan n = D.fr y)
    (e' : n.seen .deal = (D.n y).seen .deal) : recorded (host y').plan n = recorded (host y).plan (D.n y) := by
  have B := E.fourth.third.second
  rw [rec_named, B.runOf e, B.nameBy e e',
    show active (host y').plan n = active (host y).plan (D.n y) from congrArg (·.active) e, E.fourth.ids]
  exact E.counted
theorem Fifth.dealing (E : D.Fifth y y') (ht : Tidy (committee st) D.m) {l s} (hs : D.sd y l = some s) :
    dealing (host y').plan (D.H y y') (D.fr y) l s = dealing (host y).plan (D.H y y) (D.fr y) l s :=
  (E.fourth.third.same ht hs).dealing (E.fourth.part l s hs) (E.weigh l s hs)
theorem Fifth.deals (E : D.Fifth y y') (ht : Tidy (committee st) D.m) :
    trueDeal (host y').plan (D.H y y') (D.n y) (D.sd y) = trueDeal (host y).plan (D.H y y) (D.n y) (D.sd y) := by
  funext l
  unfold trueDeal
  rcases e : D.sd y l with _ | s
  · rfl
  · exact congrArg some (E.dealing ht e)
theorem Fifth.shares (E : D.Fifth y y') (ht : Tidy (committee st) D.m) :
    trueShare (host y').plan (D.H y y') (D.n y) (D.sd y) = trueShare (host y).plan (D.H y y) (D.n y) (D.sd y) := by
  refine trueShare_mix (q := (host y).plan) (o := (host y').plan) (fun l s hs => E.fourth.third.same ht hs) (E.deals ht)
    (fun l d hd κ => ?_) fun l s hs k s' h' c hc κ => ?_
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact E.weigh l s hs κ
  · rw [show nameOf (host y).plan (D.n y) = D.nm y from fr_name]
    exact (congrArg (y'.2.2.2.1 (D.r y) κ l k) ((E.fourth.third.second.pair h').2 c.1)).trans
      ((E.fourth.third.stream l s hs k c hc κ).2 s' h')
theorem Fifth.slices (E : D.Fifth y y') (ht : Tidy (committee st) D.m) :
    trueSlices (host y').plan (D.H y y') (D.n y) (D.sd y) = trueSlices (host y).plan (D.H y y) (D.n y) (D.sd y) := by
  funext l
  unfold trueSlices
  rw [E.shares ht]
  rfl

include hl
theorem fourth (ht : Tidy (committee st) D.m) (C : D.Third y y') (K : D.K y y' y'') : D.Fourth y y'' := by
  refine ⟨third hl ht C.second K, fun l k a ha => K (.hash a) (mem_named k (by rw [C.named hl]; exact ha)),
    fun l s hs k => ?_⟩
  by_cases hk : k ∈ committee st
  · have := ((seed_mem hl C.second.first hs).2.2.2.2 k hk).2.1
    rw [show parts (τ := τ G) (host y').plan (D.H y y') (D.fr y) l s = _ from (C.same ht hs).parts] at this
    exact K _ this
  · rw [show parts (τ := τ G) (host y).plan (D.H y y) (D.fr y) l s k = none from
      if_neg fun c => hk (active_sub (y := y) (m := D.n y) (SessionTop.Proof.Machine.in_erase.1 c).2)]
    exact K.first.marked.none
theorem fifth (ht : Tidy (committee st) D.m) (E : D.Fourth y y') (K : D.K y y' y'') : D.Fifth y y'' := by
  have B := E.third.second
  refine ⟨fourth hl ht E.third K, ?_, fun l s hs κ => ?_⟩
  · have := K (.hash (.counted (runOf (host y').plan (caughtOf D.T D.Nm D.vk D.known D.m D.t D.j D.b y'), fun l =>
      if l ∈ active (host y').plan (caughtOf D.T D.Nm D.vk D.known D.m D.t D.j D.b y') then
        (namedOf D.T D.Nm D.vk D.known D.m D.t D.j D.b y' l).map y'.2.2.1 else none))) (mem_fixed (by simp [fixedIn]))
    rw [caught_eq hl, E.third.named hl, show runOf (host y').plan (D.n y') = D.r y from B.r_eq hl,
      show active (host y').plan (D.n y') = active (host y).plan (D.n y) from congrArg (·.active) (fr_eq hl B.first),
      E.ids] at this
    rw [rec_named]
    exact this
  · have := (seed_mem hl B.first hs).2.2.2.1 κ
    rw [B.r_eq hl, show (dealing (host y').plan (D.H y y') (D.fr y) l s).1 = _ from
      (E.third.same ht hs).digests (E.part l s hs)] at this
    exact K _ this
theorem Fifth.ctx_count (E : D.Fifth y y') {s} (hs : s = .spread ∨ s = .gather) :
    D.ctx y' s = .counted (_root_.Seed.Phase.recorded (host y).plan (D.n y)) := by
  obtain ⟨e1, e2, -⟩ := E.fourth.third.second.middle hl
  unfold ctx contexts
  dsimp only
  rw [if_neg (not_not.2 hl), if_pos hs]
  exact congrArg Ctx.counted (E.recorded (frame_eq hl E.fourth.third.second.first e1) (E.fourth.third.seen hl e1 e2))
theorem Fifth.ctx_eq (E : D.Fifth y y') {s} (r : Reads D.m s) :
    D.ctx y' s = D.ctx y s ∧ (s = .deal → Headed y.2.2.1 y'.2.2.1 D.m D.b (contextOf st (ctxDown D.Nm D.m (D.ctx y s)))) := by
  have B := E.fourth.third.second
  have c : ∀ s, s = .deal ∨ s = .state → D.ctx y s = .run (D.r y) := fun _ => (Second.refl (D := D)).ctx_run hl
  refine ⟨?_, fun e => by rw [c s (.inl e)]; exact E.fourth.third.headed⟩
  have : (s = .join ∨ s = .decide ∨ s = .reveal) ∨ (s = .deal ∨ s = .state) ∨ (s = .spread ∨ s = .gather) := by
    obtain ⟨l, e, r⟩ := r
    obtain rfl : l = .reveal := Option.some.inj ((Option.mem_def.1 e).symm.trans hl)
    cases s <;> simp_all [Step.noted]
  rcases this with k | k | k
  · exact (ctx_named (y := y') hl k).trans (ctx_named (y := y) hl k).symm
  · exact (B.ctx_run hl k).trans (c s k).symm
  · exact (E.ctx_count hl k).trans ((Fifth.refl (D := D)).ctx_count hl k).symm
theorem Fifth.inbox (E : D.Fifth y y') : D.i y' = D.i y :=
  have A := E.fourth.third.second.first
  Prod.ext (funext fun _ => (inboxAt_eq A.marked A.parted (E.ctx_eq hl)).1)
    (funext fun _ => (inboxAt_eq A.marked A.parted (E.ctx_eq hl)).2)
omit hl
theorem Fifth.caught (E : D.Fifth y y') : catchUp (host y').plan D.m (D.i y) = D.n y :=
  catchUp_mix (q := (host y).plan) (o := (host y').plan) E.fourth.third.second.run (E.recorded (n := D.n y) rfl rfl)

/-! ## The last passes: what the replay compares -/

theorem unshown {τ : _root_.Seed.Phase.Types} {q : Plan F τ} {H n sd l} (h : sd l = none) (r : F) :
    trueSlices q H n sd l r = none ∨ trueSlices q H n sd l r = some 0 := by
  have e : trueShare q H n sd l = fun _ => none := funext fun i => by
    unfold trueShare
    rw [h]
    cases sd i <;> rfl
  have z : maskedOf q (active q n) (fun _ => none) = 0 := funext fun s => by
    unfold maskedOf _root_.Seed.Phase.valuesOf _root_.Seed.Phase.extract
    cases q.square s <;> simp
  unfold trueSlices slices
  rw [e, z]
  split_ifs
  · exact .inr (congrArg some (funext fun c => by simp))
  · exact .inl rfl
/-- The digests of the true slices, by sender. -/
def readList {F : Type} [Field F] {τ : _root_.Seed.Phase.Types} (q : Plan F τ) (H : _root_.Seed.Phase.Tables F τ)
    (n : Member F τ) (sd : F → Option τ.Bs) (l : F) : Option (F → τ.SliceD) :=
  if l ∈ active q n then some fun k => q.slice (trueSlices q H n sd l k) else none
variable (D y y') in
structure Sixth : Prop where
  fifth : D.Fifth y y'
  id : ∀ l s, D.sd y l = some s → y'.2.2.1 (.id (D.r y, l, dealing (host y).plan (D.H y y) (D.fr y) l s)) =
    y.2.2.1 (.id (D.r y, l, dealing (host y).plan (D.H y y) (D.fr y) l s))
  slice : ∀ l k, y'.2.2.1 (.slice (trueSlices (host y).plan (D.H y y) (D.n y) (D.sd y) l k)) =
    y.2.2.1 (.slice (trueSlices (host y).plan (D.H y y) (D.n y) (D.sd y) l k))
variable (D y y') in
structure Seventh : Prop where
  sixth : D.Sixth y y'
  read : (host y').plan.read (recorded (host y).plan (D.n y)) (readList (host y).plan (D.H y y) (D.n y) (D.sd y)) =
    _root_.Seed.Phase.trueRead (host y).plan (D.H y y) (D.n y) (D.sd y)
theorem Seventh.replay (S : D.Seventh y y') (ht : Tidy (committee st) D.m) (two) :
    _root_.Seed.Phase.replay (mix (host y).plan (host y').plan) (D.H y y') (D.n y) (D.sd y) two =
      _root_.Seed.Phase.replay (host y).plan (D.H y y) (D.n y) (D.sd y) two := by
  have E := S.sixth.fifth
  have B := E.fourth.third.second
  refine replay_mix (q := (host y).plan) (o := (host y').plan) (m := D.n y) (H := D.H y y) (H' := D.H y y') (sd := D.sd y)
    B.run (E.recorded (n := D.n y) rfl rfl) (fun l s hs => ?_) (E.deals ht) (E.shares ht) (fun l d hd => ?_)
    (fun l _ => S.sixth.slice l) S.read two
  · rw [show nameOf (host y).plan (D.n y) = D.nm y from fr_name]
    exact (B.pair hs).1
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact S.sixth.id l s hs

include hl
theorem Fifth.n_eq (E : D.Fifth y y') : D.n y' = D.n y := by
  unfold n
  rw [E.inbox hl]
  exact E.caught
theorem sixth (ht : Tidy (committee st) D.m) (E : D.Fifth y y') (K : D.K y y' y'') : D.Sixth y y'' := by
  have B := E.fourth.third.second
  refine ⟨fifth hl ht E.fourth K, fun l s hs => ?_, fun l k => ?_⟩
  · have := (seed_mem hl B.first hs).2.2.1
    rw [B.r_eq hl, E.dealing ht hs] at this
    exact K _ this
  rcases hs : D.sd y l with _ | s
  · rcases unshown (q := (host y).plan) (H := D.H y y) (n := D.n y) hs k with e | e <;> rw [e]
    exacts [K.first.marked.bare, K.first.marked.zero]
  by_cases hk : k ∈ committee st
  · have := ((seed_mem hl B.first hs).2.2.2.2 k hk).2.2.1
    rw [E.n_eq hl, E.slices ht] at this
    exact K _ this
  · rw [show trueSlices (host y).plan (D.H y y) (D.n y) (D.sd y) l k = none from if_neg fun c => hk (active_sub c)]
    exact K.first.marked.bare
theorem seventh (ht : Tidy (committee st) D.m) (E : D.Sixth y y') (K : D.K y y' y'') : D.Seventh y y'' := by
  have A := E.fifth.fourth.third.second.first
  refine ⟨sixth hl ht E.fifth K, ?_⟩
  have := K _ (mem_read hl)
  rw [caught_eq hl, tables_eq hl A, show seedsIn (host y').plan D.m (view (host y').plan D.m (D.i y')).1 = D.sd y from
    sd_eq hl A, E.fifth.n_eq hl, E.fifth.slices ht, E.fifth.recorded (n := D.n y) rfl rfl] at this
  have e : (fun l => if l ∈ active (host y').plan (D.n y) then some fun k =>
      (host y').plan.slice (trueSlices (host y).plan (D.H y y) (D.n y) (D.sd y) l k) else none) =
      readList (host y).plan (D.H y y) (D.n y) (D.sd y) :=
    funext fun l => (ite_congr rfl (fun _ => congrArg some (funext fun k => (E.slice l k).symm)) fun _ => rfl).symm
  rw [e] at this
  exact this
theorem Seventh.settled (ht : Tidy (committee st) D.m) (S : D.Seventh y y') :
    Settled D.T D.Nm D.vk D.known D.m D.t D.j D.b y y' := by
  have E := S.sixth.fifth
  have B := E.fourth.third.second
  refine ⟨B.first.marked, E.inbox hl, fun s => ?_, fun ek u v n o _ e => ?_⟩
  · by_cases r : Reads D.m s
    · rw [show contexts D.T D.Nm D.vk D.known D.m D.t D.j D.b y' s = _ from (E.ctx_eq hl r).1]
      exact postAt_eq B.first.marked B.first.parted (E.ctx_eq hl r).2
    · rw [postAt_unread r, postAt_unread r]
  have t1 : (host y').tablesOf (lift u v D.m) (D.i y) = D.H y y' := by
    unfold Host.tablesOf
    rw [listed_lift, listed_is hl, E.caught]
    rfl
  rw [tables_eq hl A.refl] at e
  obtain ⟨n', o', e', k⟩ := blame_mix (q := (host y).plan) (o := (host y').plan) (H' := D.H y y')
    (e' := (host y').env D.j) (a := u) (b := v) hl E.caught (S.replay ht) n o e
  rw [follow_eq, if_pos (show (lift u v D.m).last = _ from hl), t1,
    show _root_.Seed.Phase.round (host y').plan (D.H y y') _ _ _ = _ from e']
  exact k
omit hl

variable (D y) in
/-- What the wrapper knows after k passes. -/
def Stage : ℕ → Y G → Prop
  | 0, _ => True | 1, y' => D.A y y' | 2, y' => D.Second y y' | 3, y' => D.Third y y' | 4, y' => D.Fourth y y'
  | 5, y' => D.Fifth y y' | 6, y' => D.Sixth y y' | _ + 7, y' => D.Seventh y y'
theorem Stage.next (hl : D.m.last = some .reveal) (ht : Tidy (committee st) D.m) (K : D.K y y' y'') :
    ∀ k, D.Stage y k y' → D.Stage y (k + 1) y''
  | 0, _ => K.first | 1, h => second hl h K | 2, h => third hl ht h K | 3, h => fourth hl ht h K
  | 4, h => fifth hl ht h K | 5, h => sixth hl ht h K | 6, h => seventh hl ht h K
  | _ + 7, h => seventh hl ht h.sixth K
end Case

variable {T : Posts} {Nm : Names st} {vk : Holder → Vk}
  {known : List (Part F (τ G))} {m : Member F (τ G)} {t : Trail} {j : F} {b : List ℕ} {y : Y G}

theorem settle_reveal (ht : Tidy (committee st) m) (hl : m.last = some .reveal) (y₀ : Y G) (σ : Scene F (τ G)) :
    ∃ y', ev (dS y) (settle (wants T Nm vk known m t j b) 7 y₀) σ = (y', σ) ∧ Settled T Nm vk known m t j b y y' := by
  let D : Case G := ⟨T, Nm, vk, known, m, t, j, b⟩
  obtain ⟨y', e, h⟩ := ev_settle (y := y) (σ := σ) (w := wants T Nm vk known m t j b) (fun _ => wants_still) (D.Stage y)
    (fun k _ _ h _ K => Case.Stage.next (D := D) hl ht K k h) 7 0 y₀ trivial
  exact ⟨y', e, Case.Seventh.settled (D := D) hl ht h⟩

end Refine.Seed.BatchTop.Proof.Wrap
