import Refine.Nunatak.Proof.Whole.HonestLink
import Refine.Nunatak.Proof.Whole.HonestClean
import Refine.Nunatak.Proof.Dealer.FormsPlan
/-! # The calls of an honest batch against the byte game's parties -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Delivery
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

theorem toB32_append (a : B32) (y : Bytes) : toB32 (b32Bytes a ++ y) = a :=
  (bitsFrom_append_left (by rw [b32Bytes_length])).trans (toB32_b32Bytes a)
theorem framed_eq' {x : Bytes} (h : x.length < 2 ^ 32) (y : Bytes) : Batch.framed (le 4 x.length ++ x ++ y) = some (x, y) := by
  have n : number (le 4 x.length) = x.length := (number_le ..).trans (Nat.mod_eq_of_lt h)
  simp [Batch.framed, Wire.cut, List.take_left' (le_length 4 x.length), List.drop_left' (le_length 4 x.length), n]
theorem isPlan_left' {r r' : nunatak.engine.Plan} {p} (h : IsPlan r p) (h' : IsPlan r' p) : r = r' := by
  have v {a b : Usize} (e : a.val = b.val) : a = b := UScalar.eq_of_val_eq e
  have i : Function.Injective fun o : nunatak.engine.OldNonce => (bytes o.sid.val, o.number.val) := fun ⟨a, b⟩ ⟨c, d⟩ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [show a = c from Std.Array.ext _ _ (bytes_injective e₁), show b = d from UScalar.eq_of_val_eq e₂]
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := r
  obtain ⟨⟨a', b', c'⟩, d', e', f'⟩ := r'
  rw [show a = a' from v (h.roles.1.trans h'.roles.1.symm), show b = b' from v (h.roles.2.1.trans h'.roles.2.1.symm),
    show c = c' from v (h.roles.2.2.trans h'.roles.2.2.symm), show d = d' from v (h.fresh.trans h'.fresh.symm),
    show e = e' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 i (h.old.trans h'.old.symm)),
    show f = f' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => v) (h.attempts.trans h'.attempts.symm))]
theorem isPlan_right {r : nunatak.engine.Plan} {p p'} (h : IsPlan r p) (h' : IsPlan r p') : p = p' :=
  rawOf_inj (h.raw.symm.trans h'.raw)
variable {Y : Scene} {α β : Type}
/-- Each run of the call succeeds, with a reply and states that meet Φ. -/
def Passes (Y : Scene) (prog : Act α) (B : Books) (u : U) (Φ : α → Books → U → Prop) : Prop :=
  Leaves (fun r => ∃ a, r.1.1 = .ok a ∧ Φ a r.1.2 r.2) (semA Y prog B u)
variable {plan : nunatak.engine.Plan} {m : Plan} (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = [])
  (hc : ∀ r ≠ 0, ¬ Y.c.At m.roles r) {B : Books} {u : U}
include old in
theorem gOf_zero (z : Z) (p) : z.gOf p m = fun _ _ => 0 := funext fun j => by
  simp [RState.gOf, Plan.oldAt, old]; rfl
include hp old in
theorem no_old : plan.old.val = [] := List.map_eq_nil_iff.1 (hp.old.trans (by rw [old]; rfl))
include ok old in
theorem takes_first (z : Z) (p) : z.takes p m := ⟨ok, by simp [old]⟩
/-- E₁'s run after round 0. -/
def first (m : Plan) (n₁ : B32) : ERun := ⟨m.roles 1, 0, m, n₁, none, none, fun _ _ => 0, fresh, false, none⟩
/-- The books, apart from the stages and the count of runs. -/
def Bare' (n : Note) : Prop := n.batches = [] ∧ n.nonces = [] ∧ n.attempts = [] ∧ n.session = none ∧ n.made = 0
def Calm' (B : Books) (p : Party) : Prop := B.notes.forged = false ∧ B.seen p = [] ∧ Bare' (B.notes.party p)
theorem note_keeps {P : Note → Prop} {p q f} (h : P (B.notes.party p)) (hf : ∀ n, P n → P (f n)) : P ((B.note q f).notes.party p) := by
  show P (update B.notes.party q (f (B.notes.party q)) p)
  by_cases e : p = q
  · subst e; rw [update_self]; exact hf _ h
  · rw [update_of_ne e]; exact h
theorem note_self {p f} : (B.note p f).notes.party p = f (B.notes.party p) := update_self ..
theorem note_other {p q f} (e : p ≠ q) : (B.note q f).notes.party p = B.notes.party p := update_of_ne e ..
theorem bare_enter {p q s} (h : Bare' (B.notes.party p)) : Bare' ((B.enter q s).notes.party p) :=
  note_keeps (B := { B with stage := update B.stage q s }) h fun _ => id
theorem calm_enter {q s} (h : ∀ p, Calm' B p) (p) : Calm' (B.enter q s) p := ⟨(h p).1, (h p).2.1, bare_enter (h p).2.2⟩
/-- No slip has come, if the fresh bytes and the keys of the batch differ. -/
def Tidy (Y : Scene) (rq : Request) (D : List Sent') (u : U) : Prop :=
  Mild Y rq.plan.roles → rq.n₁ ≠ rq.n₂ → (keysAt Y rq).Nodup → Clean Y rq D u
theorem after_eq {x r u'} {P : _ × U → Prop} (e : Y.host x u = pure (r, u')) (h : Leaves P (Y.host x u)) : P (r, u') := by
  rw [e] at h; exact h
theorem ne_roles (ρ : Roles) : ρ 2 ≠ ρ 1 := fun h => absurd (ρ.injective h) (by decide)

theorem Passes.ret {a : α} {Φ} (h : Φ a B u) : Passes Y (pure a) B u Φ := by rw [Passes, semA_pure]; exact ⟨a, rfl, h⟩
theorem Passes.step {x : Act α} {f : α → Act β} {a B' u' Φ} (e : semA Y x B u = pure ((.ok a, B'), u'))
    (h : Passes Y (f a) B' u' Φ) : Passes Y (x >>= f) B u Φ := by rw [Passes, semA_bind_ok Y B u f e]; exact h
theorem Passes.bind {x : Act α} {f : α → Act β} {Φ} (h : Passes Y x B u fun a B' u' => Passes Y (f a) B' u' Φ) :
    Passes Y (x >>= f) B u Φ := by
  rw [Passes, semA_bind, leaves_bind]
  exact leaves_mono h fun ⟨⟨_, _⟩, _⟩ ⟨a, e, h⟩ => by subst e; exact h
theorem Passes.mono {x : Act α} {Φ Ψ} (h : Passes Y x B u Φ) (i : ∀ a B u, Φ a B u → Ψ a B u) : Passes Y x B u Ψ :=
  leaves_mono h fun _ ⟨a, e, h⟩ => ⟨a, e, i _ _ _ h⟩
theorem Passes.get {f : Books → Act β} {Φ} (h : Passes Y (f B) B u Φ) : Passes Y (get >>= f) B u Φ := .step (semA_get ..) h
theorem Passes.ask {x : Batch.Ask} {f : x.Reply → Act β} {r u' Φ} (e : Y.host (.inr x) u = pure (r, u'))
    (h : Passes Y (f r) B u' Φ) : Passes Y (asks x >>= f) B u Φ := .step (by rw [semA_asks, e]; rfl) h
theorem Passes.draw {x : Batch.Ask} {f : x.Reply → Act β} {r : B32 → x.Reply} {F : B32 → U} {Φ}
    (e : Y.host (.inr x) u = sample (unif B32) >>= fun n => pure (r n, F n)) (h : ∀ n, Passes Y (f (r n)) B (F n) Φ) :
    Passes Y (asks x >>= f) B u Φ := .bind (by rw [Passes, semA_asks, e]; exact fun n => ⟨_, rfl, h n⟩)
theorem Passes.try {x : Act α} {f Φ} (h : Passes Y x B u Φ) : Passes Y (tryCatch x f) B u Φ := by
  rw [Passes, semA_tryCatch, leaves_bind]
  exact leaves_mono h fun ⟨⟨_, _⟩, _⟩ ⟨a, e, h⟩ => by subst e; exact ⟨a, rfl, h⟩
theorem idle_eq {p} (s : B.stage p = none) : semA Y (Batch.idle p) B u = pure ((.ok (), B), u) := by
  rw [Batch.idle, semA_bind_ok Y B u _ (semA_get ..), s]; exact semA_pure ..
theorem holdsOld_eq {p} (h : plan.old.val = []) : semA Y (holdsOld p plan) B u = pure ((.ok (), B), u) := by
  rw [semA_holdsOld, h]; rfl
theorem Passes.unseen {p rq D} {f : Sid → Act β} {Φ} (s : B.seen p = []) (old : rq.plan.old = []) (t : Tidy Y rq D u)
    (h : ∀ u' : U, u'.1.1.runs = u.1.1.runs → Tidy Y rq D u' → Passes Y (f (Y.name' rq)) B u' Φ) : Passes Y (unseen p rq >>= f) B u Φ := by
  obtain ⟨u', e, -, a, -⟩ := host_sid Y u rq
  refine .bind (.step (by rw [semA_nameOf, e]; rfl) (.get ?_))
  rw [s, if_neg List.not_mem_nil]
  exact .ret (h u' a.1.runs fun i n d => after_eq e (clean_sid old d i (t i n d)))

include hp ok old hc
theorem passes_begin (s : ∀ p, B.stage p = none) (n : B.runs = 0) (c : ∀ p, Calm' B p) (z : u.1.1.runs = [])
    (w : ∀ rq, Clean Y rq [] u) : Passes Y (Batch.begin (m.roles 1) plan) B u fun a B u => ∃ n₁, a = planBytes m ++ b32Bytes n₁ ∧
      B.stage (m.roles 1) = some (.begun 0 plan m n₁) ∧ B.stage (m.roles 2) = none ∧ B.runs = 1 ∧ (∀ p, Calm' B p) ∧
      u.1.1.runs = [first m n₁] ∧ ∀ rq, Clean Y rq [] u := by
  obtain ⟨F, e, hF⟩ := host_start Y u (hc 1 (by decide)) (takes_first ok old ..)
  have t := the_eq' (P := fun m => IsPlan plan m ∧ m.Ok) ⟨hp, ok⟩ fun b hb => isPlan_right hb.1 hp
  unfold Batch.begin
  refine .step (idle_eq (s _)) ?_
  simp only [t]
  rw [if_neg (not_not.2 hp.roles.2.1)]
  refine .step (holdsOld_eq (no_old hp old)) (.draw e fun n₁ => .step (semA_given_some ..) (.step (semA_newRun ..)
    (.step (semA_enter ..) (.ret ⟨n₁, rfl, by simp [Books.enter, Books.note, n], by simp [Books.enter, Books.note, ne_roles, s],
      congrArg (· + 1) n, calm_enter (B := { B with runs := B.runs + 1 }) c, ?_, fun rq => ?_⟩))))
  · rw [(hF n₁).2.1.1.runs, z, gOf_zero old]; rfl
  · have := clean_start old (w rq) z
    rw [e] at this; exact this n₁
/-- E₂ has joined. -/
structure Joined' (Y : Scene) (plan : nunatak.engine.Plan) (rq : Request) (B : Books) (u : U) : Prop where
  one : B.stage (rq.plan.roles 1) = some (.begun 0 plan rq.plan rq.n₁)
  two : B.stage (rq.plan.roles 2) = some (.joined 1 plan rq)
  calm : ∀ p, Calm' B p
  runs : u.1.1.runs = [first rq.plan rq.n₁, (Y.ex rq).run 1 fresh false none]
  tidy : Tidy Y rq [] u
  count : B.runs = 2
def answer' (Y : Scene) (rq : Request) : Bytes := b32Bytes rq.n₂ ++ b32Bytes ((Y.seed rq.plan.roles 1 (Y.name' rq)).requestTag 1)
theorem join_eq {n₁} (s₁ : B.stage (m.roles 1) = some (.begun 0 plan m n₁)) (s₂ : B.stage (m.roles 2) = none) (n : B.runs = 1)
    (c : ∀ p, Calm' B p) (z : u.1.1.runs = [first m n₁]) (w : ∀ rq, Clean Y rq [] u) : ∃ (B' : B32 → Books) (F : B32 → U),
    semA Y (Batch.join (m.roles 2) plan.roles (planBytes m ++ b32Bytes n₁)) B u =
      (sample (unif B32) >>= fun n₂ => pure ((.ok (answer' Y ⟨m, n₁, n₂⟩), B' n₂), F n₂)) ∧
    ∀ n₂, Joined' Y plan ⟨m, n₁, n₂⟩ (B' n₂) (F n₂) := by
  obtain ⟨F, e, hF⟩ := host_join Y u n₁ (hc 2 (by decide)) (takes_first ok old ..)
  have t : readBegin (planBytes m ++ b32Bytes n₁) = some (plan, m, n₁) := the_eq' ⟨hp, ok, rfl⟩ fun ⟨r, m', n'⟩ ⟨h₁, h₂, h₃⟩ => by
    simp only [planBytes_eq] at h₃
    obtain ⟨a, b⟩ := Raw.enc_inj (rawOf_fits ok) (rawOf_fits h₂) h₃
    obtain rfl := rawOf_inj a
    exact Prod.ext (isPlan_left' h₁ hp) (Prod.ext rfl (b32Bytes_inj b).symm)
  refine ⟨fun n₂ => Books.enter { B with runs := B.runs + 1 } (m.roles 2) (some (.joined B.runs plan ⟨m, n₁, n₂⟩)), F, ?_, fun n₂ =>
    ⟨by simp [Books.enter, Books.note, (ne_roles _).symm, s₁], by simp [Books.enter, Books.note, n],
      calm_enter (B := { B with runs := B.runs + 1 }) c, ?_, fun i x d => ?_, congrArg (· + 1) n⟩⟩
  · unfold Batch.join
    rw [semA_bind_ok Y B u _ (idle_eq s₂)]
    simp only [t]
    rw [if_neg (not_or.2 ⟨not_not.2 rfl, not_not.2 hp.roles.2.2⟩), semA_bind_ok Y B u _ (holdsOld_eq (no_old hp old)), semA_bind,
      semA_asks, e, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine bind_congr fun n₂ => ?_
    rw [pure_bind, pure_bind]
    dsimp only
    rw [semA_bind_ok Y _ _ _ (semA_given_some ..)]
    dsimp only
    rw [semA_bind_ok Y _ _ _ (semA_newRun ..), semA_bind_ok Y _ _ _ (semA_enter ..), semA_pure]; rfl
  · rw [(hF n₂).2.1.1.runs, z, gOf_zero old]; rfl
  · have := clean_join (n₁ := n₁) i old w fun r hr => by rw [z] at hr; rw [List.mem_singleton.1 hr]; rfl
    rw [e] at this; exact this n₂ _ rfl x d
omit hp ok old hc
variable {rq : Request}
/-- The stages and the runs from the request on. -/
structure Asked (Y : Scene) (plan : nunatak.engine.Plan) (rq : Request) (D : List Sent') (B : Books) (u : U) : Prop where
  one : B.stage (rq.plan.roles 1) = some (.asked 0 plan rq)
  two : B.stage (rq.plan.roles 2) = some (.joined 1 plan rq)
  calm : ∀ p, Calm' B p
  runs : u.1.1.runs = pair [] fun j => (Y.ex rq).run j fresh false none
  tidy : Tidy Y rq D u
def tagged (Y : Scene) (rq : Request) : Bytes := requestBytes Y.tr rq ++
  b32Bytes ((Y.seed rq.plan.roles 0 (Y.name' rq)).requestTag 0) ++ b32Bytes ((Y.seed rq.plan.roles 1 (Y.name' rq)).requestTag 1)
theorem passes_ask (old : rq.plan.old = []) (h : Joined' Y plan rq B u) :
    Passes Y (Batch.ask Y.tr (rq.plan.roles 1) (answer' Y rq)) B u fun a B u => a = tagged Y rq ∧ Asked Y plan rq [] B u := by
  have hr : u.1.1.runs[0]? = some (first rq.plan rq.n₁) := by rw [h.runs]; rfl
  obtain ⟨u', e, -, s, -⟩ := host_adopt Y rq.n₂ hr rfl rfl
  unfold Batch.ask answer'
  refine .get ?_
  simp only [h.one]
  rw [if_neg (not_not.2 (by rw [List.length_append, b32Bytes_length, b32Bytes_length]))]
  refine .step (semA_enter ..) ?_
  rw [toB32_append, List.drop_left' (b32Bytes_length _)]
  refine .ask e (.step (semA_given_some ..) (.step (semA_enter ..) (.ret ⟨rfl, by simp [Books.enter, Books.note],
    by simp [Books.enter, Books.note, ne_roles, h.two], calm_enter (calm_enter h.calm), ?_,
    fun i n d => after_eq e (clean_adopt old d i (h.tidy i n d) hr rfl)⟩)))
  rw [s.1.runs, RState.setRun, withName, h.runs]; rfl
/-- The dealer's parts as bytes. -/
def partOne (Y : Scene) (rq : Request) : Bytes := oneBytes rq.plan (Y.dealing rq).1.1 ++ b32Bytes (Y.dealing rq).1.2
def partTwo (Y : Scene) (rq : Request) : Bytes := twoBytes rq.plan (Y.dealing rq).2.1 ++ b32Bytes (Y.dealing rq).2.2
theorem one_spec : (oneBytes rq.plan (Y.dealing rq).1.1).length = oneLen rq.plan ∧
    oneOf rq.plan (oneBytes rq.plan (Y.dealing rq).1.1) = (Y.dealing rq).1.1 := by
  rw [Y.dealing_eq]; exact oneBytes_spec _
theorem two_spec : (twoBytes rq.plan (Y.dealing rq).2.1).length = twoLen rq.plan ∧
    twoOf rq.plan (twoBytes rq.plan (Y.dealing rq).2.1) = (Y.dealing rq).2.1 := by
  rw [Y.dealing_eq]; exact twoBytes_spec _
theorem partOne_length : (partOne Y rq).length = oneLen rq.plan + 32 := by
  rw [partOne, List.length_append, one_spec.1, b32Bytes_length]
theorem partTwo_length : (partTwo Y rq).length = twoLen rq.plan + 32 := by
  rw [partTwo, List.length_append, two_spec.1, b32Bytes_length]
/-- The dealer's message, as the engine notes it. -/
def noted' (Y : Scene) (rq : Request) : List Sent' := [(rq, Y.name' rq, Y.dealing rq)]
theorem given_one : (Y.dealing rq).1 = ((oneOf rq.plan (partOne Y rq)).restrict rq, toB32 ((partOne Y rq).drop (oneLen rq.plan))) := by
  rw [oneOf_restrict, partOne, oneOf_append one_spec.1, one_spec.2, List.drop_left' one_spec.1, toB32_b32Bytes]
theorem given_two : (Y.dealing rq).2 = ((twoOf rq.plan (partTwo Y rq)).restrict rq, toB32 ((partTwo Y rq).drop (twoLen rq.plan))) := by
  rw [twoOf_restrict, partTwo, twoOf_append two_spec.1, two_spec.2, List.drop_left' two_spec.1, toB32_b32Bytes]
theorem opened_one' : Y.opened (Y.inputs ((Y.ex rq).run 0 fresh false none) rq (Y.name' rq))
    (.inl (oneOf rq.plan (partOne Y rq))) (toB32 ((partOne Y rq).drop (oneLen rq.plan))) = some ((Y.ex rq).P 0) := by
  have k := known.restrict
  rw [partOne, oneOf_append one_spec.1, one_spec.2, List.drop_left' one_spec.1, toB32_b32Bytes, Y.dealing_eq]
  have a : ((Y.deal rq).msg Y.T.1).1.1.restrict rq = ((Y.deal rq).msg Y.T.1).1.1 := (k.1 _ _ rq _ 0).2.2
  have b : (.inl ((((Y.deal rq).msg Y.T.1).1.1.restrict rq - (Y.seed rq.plan.roles 0 (Y.name' rq)).padOne).restrict rq) : Got) =
      (Y.ex rq).P 0 := congrArg Sum.inl (k.2.2.1 _ _ rq _ _)
  refine (if_pos ⟨(congrArg (fun x => Y.T.1 (.mac (Y.seed rq.plan.roles 0 (Y.name' rq)).linkMac (.one x))) a).symm, ?_⟩).trans (congrArg some b)
  exact (congrArg (fun P => (Part.tags gfField etaMac P).isSome) b).trans (by rw [Scene.ex, Deal.tags_one _ _ _ known]; rfl)
theorem opened_two' : Y.opened (Y.inputs ((Y.ex rq).run 1 fresh false none) rq (Y.name' rq))
    (.inr (twoOf rq.plan (partTwo Y rq))) (toB32 ((partTwo Y rq).drop (twoLen rq.plan))) = some ((Y.ex rq).P 1) := by
  have k := known.restrict
  rw [partTwo, twoOf_append two_spec.1, two_spec.2, List.drop_left' two_spec.1, toB32_b32Bytes, Y.dealing_eq]
  have a : ((Y.deal rq).msg Y.T.1).2.1.restrict rq = ((Y.deal rq).msg Y.T.1).2.1 := (k.2.1 _ _ rq _ 0).2.2
  have b : (.inr ((((Y.deal rq).msg Y.T.1).2.1.restrict rq - (Y.deal rq).pad).restrict rq) : Got) =
      (Y.ex rq).P 1 := congrArg Sum.inr (k.2.2.2.1 _ _ rq _ _)
  refine (if_pos ⟨(congrArg (fun x => Y.T.1 (.mac (Y.seed rq.plan.roles 1 (Y.name' rq)).linkMac (.two x))) a).symm, ?_⟩).trans (congrArg some b)
  exact (congrArg (fun P => (Part.tags gfField etaMac P).isSome) b).trans (by rw [Scene.ex, Deal.tags_two _ _ _ known]; rfl)

end Refine.Nunatak.Whole
