import Sylvanite.Witness.TokDesk.Defaults
import Sylvanite.Proof.HeadlineTokensDeskFeeds
import Sylvanite.Proof.Impl.Tokens.DeskFeedsWit
import Sylvanite.Proof.Impl.Tokens.DeskRealAnswer
import Sylvanite.Proof.Impl.Tokens.DeskKindsBase
import Sylvanite.Proof.Impl.Tokens.DeskCost
import Sylvanite.Proof.Impl.Tokens.DeskEnds
import Sylvanite.Proof.Math.Tokens.Ends
import Sylvanite.Spec.Claims.Tokens
import Sylvanite.Spec.Tokens.DeskLead
import Sylvanite.Spec.Suite
/-! The hypotheses under the claims on tokens hold together: at the default settings for V192, with lists that mirror.rs and
json.rs accept, on the translated desk.rs and on the ideal client with its own simulator. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Desk.Met
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Keys Tok.Ind Desk.Wit
open Impl.Tok.Cl.Wit (vec cfg)

/-! ### The setting: one list, an hour into day 112 -/

def K : Kind := kinds[0]
def C : accept.Config := usual 0x5303#u16 false
noncomputable def c₀ : Client.Config L := ⟨K, [105], [98], [117], [], none, [⟨[111], []⟩], 1, 604800, 86400, 8, false⟩
def lim : Gate.Limits := ⟨1, 8, 9676800, 1, 3600⟩
def week (c : accept.Config) : Prop := c.window = 604800#u64
abbrev F := oneList 604800#u64
def now : U64 := 9680400#u64
noncomputable def goal : Client.Plan := Client.plan c₀ 1 0 9680400
noncomputable def plan : Client.Plan := { goal with key := some Dir.keyA, url := [117] }

theorem typ_eq : typ K = 0x5303#u16 := by decide +kernel

theorem code_eq : UScalar.cast .U8 0x5303#u16 = 3#u8 := by decide +kernel

theorem C_admitted : (Engine.admitted 3#u8 K C).isSome := code_eq ▸ usual_admitted (k := K) (by decide) 0x5303#u16 rfl false

theorem C_view : cfgV (completed C) = c₀ := by
  have a := C_admitted
  unfold Engine.admitted at a; unfold Engine.completed
  rcases e : (val (kind.kind C.kind.value)).join with _ | x <;> rw [e] at a
  · cases a
  simp only [Option.bind_some] at a
  split at a
  swap; · cases a
  rename_i h
  simp only [cfgV, Option.elim, h.2.2]
  simp [C, usual, cfg, c₀, vec, cellV, bytesV]

theorem C_roomy : val (desk.roomy C) = some true := by
  obtain ⟨b, eb, rb⟩ := WP.spec_imp_exists (roomy_spec C)
  obtain rfl : b = true := rb.2 (by simp [C, usual, cfg, vec])
  simp [eb, val]

theorem consistent : Consistent F 3000 86400 K week 604800 0 := (oneList_sound 604800#u64 3000 86400 K week le_rfl fun _ h => h).1

theorem law : F.Lawful 604800 := (oneList_sound 604800#u64 3000 86400 K week le_rfl fun _ h => h).2

/-- The list in a file with the date `δ`. -/
theorem file (δ : U64) : ∃ z : Cl.V, vV z = be 8 δ.val ++ (dirV dA).json ∧ (∀ t, F.file (some dA) t z) ∧
    ∃ rest, bytes.get64 z.deref = ok (some (δ, rest)) ∧ json.read_directory rest = ok (.Ok dA) := by
  obtain ⟨x, wx, -⟩ := written sA
  obtain ⟨z, rest, dz, go, rz⟩ := filed sA wx δ
  have l := written_len sA wx
  have v : vV z = be 8 δ.val ++ (dirV dA).json := by
    have a := of_ok (dated_spec δ x.deref (by simp [Slice.length]; omega)) dz
    have b := of_ok (write_directory_spec dA (by have := sA.2; scalar_tac)) wx
    rw [vV_eq, a, ← b]; simp
  refine ⟨z, v, fun _ => ⟨?_, dA, δ, rest, rfl, go, rz⟩, rest, go, rz⟩
  have := congrArg List.length v
  have := sA.2
  simp at *; omega

theorem pass_eq : F.pass (.inr dA) (0, none) = (0, some dA) ∧ F.pass (.inl 9680400) (0, some dA) = (9680400, some dA) := by
  refine ⟨?_, by rw [Feed.pass, Sum.elim_inl, if_pos (by decide)]; rfl⟩
  change (0, (Keys.fixed 604800#u64).next dA 0 none) = _
  simp [Keys.fixed, lawful (d := dA) (by rw [wA]; decide +kernel), val]

theorem reached : F.Reached (9680400, some dA) :=
  pass_eq.2 ▸ Feed.Reached.next _ (pass_eq.1 ▸ Feed.Reached.next (F := F) (.inr dA) .init)

theorem read_now : Visits.reading 9680400 0 0 = now := by decide +kernel

theorem passes {z : Cl.V} {δ : U64} {u} (g : bytes.get64 z.deref = ok (some (δ, u))) (l : 9504000 ≤ δ.val ∧ δ.val ≤ 9676800) :
    desk.filed (completed C) now (.Bytes z) = ok (.Bytes z) := by
  have a : (completed C).period.val = 86400 := by rw [(completed_eq C).1]; rfl
  have b : (completed C).window.val = 604800 := by rw [(completed_eq C).2]; rfl
  have n : now.val = 9680400 := rfl
  obtain ⟨v, p, q⟩ := dates (completed C) now z (by omega) (by rw [n, a]; decide)
  rw [n, a, b] at q
  obtain rfl := q.2 ⟨_, _, g, by omega, by omega⟩
  exact p

theorem listed_eq {N A W} (m o w) : (Client.listed c₀ m goal o w (be 8 9676800 ++ (dirV dA).json) : Client.Next _ N A W) =
    (m, .dueSwap plan, .swap 0 o w) := by
  have r := readDirectory_json sA.1 (by have := sA.2; omega)
  have e : Dir.shipped (dirV dA) 604800 = some ⟨dirV dA, 0⟩ := by rw [wA]; decide +kernel
  have l : L.list (be 8 9676800 ++ (dirV dA).json) 604800 9680400 = .ok ⟨dirV dA, 0⟩ := by
    rw [Client.list_dated (by decide) (by decide)]; simp only [r, Option.elim, e, Client.orElse]
  have hc : Dir.current ⟨dirV dA, 0⟩ 0x5303 9676800 = some Dir.keyA := by rw [wA]; decide +kernel
  unfold Client.listed
  rw [show c₀.window = 604800 from rfl, show goal.now = 9680400 from rfl, l]
  dsimp only
  rw [show Client.requestUrl c₀ _ = .ok [117] by simp [Client.requestUrl, c₀]]
  dsimp only
  rw [show Client.lasting c₀ goal ⟨dirV dA, 0⟩ = some Dir.keyA from by
    rw [Client.lasting, show Client.begun _ _ = 9676800 from rfl]
    exact (congrArg _ hc).trans (by rw [show goal.till = 9849600 from rfl]; decide +kernel)]
  rfl

theorem short {z : Cl.V} (v : vV z = be 8 9676800 ++ (dirV dA).json) : (vV z).length ≤ Client.maxList := by
  have := sA.2
  rw [v]; simp [Client.maxList]; omega

theorem list_step {z : Cl.V} {u} (v : vV z = be 8 9676800 ++ (dirV dA).json) (g : bytes.get64 z.deref = ok (some (9676800#u64, u))) :
    (Client.step c₀ {} (.list (Client.plan c₀ 1 0 9680400) [] []) (handed C 9680400 ⟨.Bytes z, none, none, 0, none⟩) :
      Client.Next L Unit Unit Ind.Stock) = ({}, .dueSwap plan, .swap 0 [] []) := by
  rw [handed, read_now, passes g (by decide), ← listed_eq {} [] [], ← v]
  simp only [Impl.Tok.Engine.val_ok, Option.getD_some, Ind.plain, eventV, Client.BEvent.plain, Client.Event.map, Client.step,
    Client.Event.toBytes, if_pos (short v), Client.orStop]
  rfl

/-! ### Keys -/

/-- Two versions of a mirror's list; the second adds a key. -/
theorem history : ∃ m m' : mirror.Mirror, History 604800#u64 [m', m] ∧ m.served = dA ∧ m'.served = dB ∧ m'.at.val = 9676800 := by
  obtain ⟨m, f, vm⟩ := gives_some (first_spec dA 9504000#u64 604800#u64)
    (y := ⟨⟨[], [Dir.keyA]⟩, 9504000, [Dir.keyA], []⟩) (by rw [wA]; decide +kernel)
  obtain ⟨m', n, vm'⟩ := gives_some (next_spec m dB 9676800#u64 604800#u64)
    (y := ⟨⟨[], [Dir.keyB, Dir.keyA]⟩, 9676800, [Dir.keyA, Dir.keyB], []⟩) (by rw [wB, vm]; decide +kernel)
  exact ⟨m, m', .next (.first f) n, dirV_inj ((congrArg Dir.Mirror.served vm).trans wA.symm),
    dirV_inj ((congrArg Dir.Mirror.served vm').trans wB.symm), congrArg Dir.Mirror.time vm'⟩

/-- `Keys.OneKey`, at any split of the day between clocks and copies: one client holds the old version and one the new. They select the
same key before the new one starts, and different keys if it starts between the readings. -/
theorem one_key_met (s g : ℕ) (e : s + g = 86400) : ∃ h a a', History 604800#u64 h ∧ Fresh s g h dA a ∧ Fresh s g h dB a' ∧ dA ≠ dB ∧
    ∀ n' ∈ [(10367999#u64, rA), (10368000#u64, rB)], (10367999#u64 : U64).val < a + 604800 ∧ n'.1.val < a' + 604800 ∧
      (10367999#u64 : U64).val ≤ n'.1.val ∧ directory.current ⟨dA⟩ 0x5303#u16 10367999#u64 = ok (some rA) ∧
      directory.current ⟨dB⟩ 0x5303#u16 n'.1 = ok (some n'.2) := by
  obtain ⟨m, m', h, a, b, t⟩ := history
  have cA : directory.current ⟨dA⟩ 0x5303#u16 10367999#u64 = ok (some rA) :=
    current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel)
  refine ⟨_, 9763200, 10367999, h, ⟨9676800 + g, [m'], m, [], by omega, rfl, a, by simp [t]⟩,
    ⟨10367999, [], m', [m], by omega, rfl, b, nofun⟩, fun q => absurd (wA.symm.trans (q ▸ wB)) (by decide +kernel), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact ⟨by decide, by decide, by decide, cA, current_of (by rw [vA]; simp only [consistentV, wB]; decide +kernel)⟩
  · exact ⟨by decide, by decide, by decide, cA, current_of (by rw [vB]; simp only [consistentV, wB]; decide +kernel)⟩

/-- `Rules.two`: two different keys of one history are valid at one time. -/
theorem two_valid : ∃ h, History 604800#u64 h ∧ (∀ e ∈ [rA, rB], (∃ m ∈ h, e ∈ m.served.keys.val) ∧ ValidAt e 10368000) ∧
    rA.kind = rB.kind ∧ rA ≠ rB := by
  obtain ⟨m, m', h, -, b, -⟩ := history
  refine ⟨_, h, ?_, rfl, fun q => absurd (vA.symm.trans (q ▸ vB)) (by decide +kernel)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) <;> exact ⟨⟨m', .inl rfl, by simp [b, dB]⟩, by unfold ValidAt; decide⟩

/-! ### Feeds -/

theorem C_kind : kindV (completed C).kind = K := congrArg (·.kind) C_view

/-- One list for life: two files with different dates meet the hypotheses of `Feed.Sound` and `Feed.Alike`, and give a key. -/
theorem one_list_met : Consistent F 3000 86400 K week 604800 0 ∧ F.Lawful 604800 ∧ F.Reached (9680400, some dA) ∧ week C ∧ C.period.val = 86400 ∧
    kindV (completed C).kind = K ∧ ∃ z z' : Cl.V, z ≠ z' ∧ ∀ y ∈ [z, z'], let x : Reply := ⟨.Bytes y, none, none, 0, none⟩
      F.Timely 3000 C (9680400, some dA) 9680400 x ∧ listing C 0 9680400 x = .ok (some Dir.keyA, [117]) ∧
      ∃ δ rest, bytes.get64 y.deref = ok (some (δ, rest)) ∧ json.read_directory rest = ok (.Ok dA) ∧ 9680400 ≤ δ.val + 604800 := by
  obtain ⟨z, v, f, u, g, r⟩ := file 9676800#u64
  obtain ⟨z', -, f', u', g', r'⟩ := file 9504000#u64
  have t {y : Cl.V} {δ : U64} {u} (f : ∀ t, F.file (some dA) t y) (g : bytes.get64 y.deref = ok (some (δ, u)))
      (l : 9504000 ≤ δ.val ∧ δ.val ≤ 9676800) : F.Timely 3000 C (9680400, some dA) 9680400 ⟨.Bytes y, none, none, 0, none⟩ :=
    ⟨by decide, by decide, by decide, by decide, y, rfl, f _, read_now ▸ passes g l⟩
  have l : listing C 0 9680400 ⟨.Bytes z, none, none, 0, none⟩ = .ok (some Dir.keyA, [117]) := by
    simp only [listing, C_view, list_step v g]; rfl
  refine ⟨consistent, law, reached, rfl, rfl, C_kind, z, z', fun q => ?_, ?_⟩
  · subst q; cases Result.ok_injective (g.symm.trans g')
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact ⟨t f g (by decide), l, _, _, g, r, by decide⟩
  · exact ⟨t f' g' (by decide), l ▸ Headline.tokens_feeds.2.2.1 F _ _ _ _ _ _ consistent law _ _ reached .refl C rfl rfl (by decide)
      (by decide) C_kind 0 0 _ _ _ _ rfl (t f' g' (by decide)) (t f g (by decide)), _, _, g', r', by decide⟩

/-- A publisher an hour ahead, with two different versions: a file of each is in date for the default settings, under the hypothesis. -/
theorem published_met : let G := published 604800#u64 (typ K) 3000 3600
    (Consistent G 3000 86400 K week 604800 7200 ∧ G.Lawful 604800) ∧ week C ∧ ∃ p x x', G.Reached p ∧
      (∃ m m', p.2.2 = [m', m] ∧ m.served ≠ m'.served ∧ Reply.Holds x m.served ∧ Reply.Holds x' m'.served) ∧
      G.Timely 3000 C p p.1 x ∧ G.Timely 3000 C p p.1 x' ∧ ∃ ref, Selects 86400 K p.2 (p.1 / 86400) ref :=
  let ⟨p, x, x', ref, r, n, s, t⟩ := Wit.admitted
  ⟨published_sound 604800#u64 3000 3600 86400 K week le_rfl (fun _ h => h) (by decide) (by decide), rfl, p, x, x', r, n,
    (t C rfl rfl).1, (t C rfl rfl).2, ref, s⟩

/-! ### A refill on the translated desk.rs -/

section Code
variable {T Key St Sk E : Type} {I : sylvanite_core.scheme.Scheme T Key St Sk E} [sylvanite_core.Hasher] [Secrets]

/-- The object is in a refill that began at `now`, and the machine is at `p`. -/
structure Runs (d : desk.Desk Key St) (p : Client.At L Bytes Bytes) : Prop where
  cfg : d.client.config = completed C
  pos : atV d.client.at = p
  inv : p.Inv c₀
  mem : memV d.client.memory = {}
  since : d.client.began = now
  op : d.clerk.op = 1#u8
  began : d.clerk.began = now
  version : d.clerk.version.val < 2 ^ 63

variable (I) in
def At (p : Client.At L Bytes Bytes) (s : Stage) : Prop :=
  ∃ d, Reach K I 3#u8 d ∧ Runs d p ∧ ¬ d.clerk.last < now ∧ d.clerk.stage = stg s

theorem C_ok : accept.config_ok (completed C) = ok true := by
  have a := C_admitted
  unfold Engine.admitted at a; unfold Engine.completed
  rcases e : (val (kind.kind C.kind.value)).join with _ | x <;> rw [e] at a
  · cases a
  simp only [Option.bind_some] at a
  split at a
  swap; · cases a
  rename_i h
  exact Impl.Tok.Engine.val_some.1 h.2.1

theorem sound : Sound (completed C) := sound_of C_ok (completed_eq C).1 C_roomy

theorem fine : Client.ConfigOk (cfgV (completed C)) := by
  have o := config_ok_spec (completed C)
  rw [C_ok, WP.spec_ok] at o
  exact o rfl

theorem emits {d : desk.Desk Key St} {p s} (r : Runs d p) (e : d.clerk.stage = stg s) : ∃ io d', desk.emit I d = ok (io, d') ∧
    Runs d' p ∧ d'.clerk = d.clerk :=
  ⟨_, _, emit_eq I d e (r.cfg ▸ sound) (by rw [r.began]; decide) (by have := r.version; omega), { r with }, rfl⟩

theorem plans {d : desk.Desk Key St} {p} (r : Runs d p) (a : machine.Action) (b) : ∃ l : U64, ¬ l < now ∧ ∃ c : Clerk, c.op = 1#u8 ∧
    desk.plan d.clerk a b now = ok { d.clerk with last := l, stage := if inward a then 2#u8 else stg (c.plan (Ind.shown a) b now.val).stage } := by
  obtain ⟨l, v, e⟩ := plan_eq (k := d.clerk) (c := { owner := 0, op := 1#u8, site := .new _, started := d.clerk.started, began := now.val, holds := d.clerk.holds, version := d.clerk.version.val })
    ⟨r.op, rfl, by rw [r.began], rfl, rfl⟩ a (d := b) (d' := b) (fun _ => rfl) (now := now) (show now.val < _ by decide) (by decide)
  refine ⟨l, ?_, _, rfl, e⟩
  simp only [Clerk.plan] at v
  rw [UScalar.lt_equiv, v]; split <;> omega

theorem steps {d : desk.Desk Key St} {p p' y} (r : Runs d p) (ev) (e : Client.step c₀ {} p ((eventV ev).typed p) = ({}, p', y)) :
    ∃ a c, engine.resume d.client ev now = ok (a, c) ∧ actionV a = y.bytes ∧ Runs { d with client := c } p' := by
  obtain ⟨⟨⟨q, a⟩, m⟩, s, x⟩ := WP.spec_imp_exists (step_spec d.client.config (r.cfg ▸ fine) d.client.memory d.client.at ev
    (by rw [r.cfg, C_view, r.pos]; exact r.inv))
  rw [r.cfg, C_view, r.mem, r.pos, e] at x
  have st : engine.stale now now = ok false := by
    obtain ⟨z, a, b⟩ := WP.spec_imp_exists (show (now - now : Result U64) ⦃ r => r.val = 0 ⦄ by step*)
    simp [engine.stale, a, engine.PATIENCE, b]
  let g := if Shape.ends a then { d.client.engine with states := .new _, next := 0#usize } else d.client.engine
  refine ⟨a, { d.client with memory := m, «at» := q, engine := g }, ?_, x.2.2.1, ?_⟩
  · simp [engine.resume, engine.step, core.mem.replace, s, uncurry, Impl.Tok.Engine.val_enter, r.since, st, g]
  · exact { r with pos := x.2.1, inv := C_view ▸ x.2.2.2, mem := x.1 }

/-- The result of an action reaches the machine, whose next action is not for MAC or OPRF. -/
theorem give {d : desk.Desk Key St} {p p' y s} (R : Reach K I 3#u8 d) (r : Runs d p) {ev} (h : desk.heard d.client.config d.clerk ev now = ok (.Give ev, d.clerk))
    (e : Client.step c₀ {} p ((eventV ev).typed p) = ({}, p', y))
    (n : ∀ a, actionV a = y.bytes → inward a = false ∧ ∀ (c : Clerk) b t, (c.plan (Ind.shown a) b t).stage = s) : At I p' s := by
  obtain ⟨a, c, u, v, r'⟩ := steps r ev e
  obtain ⟨l, t, k, -, w⟩ := plans r' a c.engine.drawn
  rw [(n a v).1, (n a v).2] at w
  obtain ⟨io, d', x, r'', z⟩ := emits (I := I) (d := { d with client := c, clerk := { d.clerk with last := l, stage := stg s }, todo := a }) { r' with } rfl
  exact ⟨d', R.resume (ev := ev) (t := now) (by simpa [desk.resume, h, uncurry, desk.follow, u, desk.enter, w] using x), r'', z ▸ t, z ▸ rfl⟩

/-- The clerk takes a step of its own. -/
theorem next {d : desk.Desk Key St} {p s k} (R : Reach K I 3#u8 d) (r : Runs { d with clerk := k } p) {ev}
    (h : desk.heard d.client.config d.clerk ev now = ok (.Next, k)) (t : ¬ k.last < now) (e : k.stage = stg s) : At I p s := by
  obtain ⟨io, d', x, r', z⟩ := emits (I := I) r e
  exact ⟨d', R.resume (ev := ev) (t := now) (by simpa [desk.resume, h, uncurry, desk.follow] using x), r', z ▸ t, z ▸ e⟩

theorem started : At I (.dueRead goal) .pass := by
  obtain ⟨d, o⟩ := Option.isSome_iff_exists.1 (code_eq ▸ usual_opened I (k := K) (by decide) 0x5303#u16 rfl false 0 1#u8 (.new _) (by simp))
  have R : Reach K I 3#u8 d := .opened o
  obtain ⟨m, em, mk⟩ := made_eq (I := I) (code := 3#u8) K C (secret C 0)
  rw [show usual 0x5303#u16 false = C from rfl, opened_eq, if_pos ⟨C_roomy, by simp⟩] at o
  obtain ⟨c, mc, rfl⟩ := Option.map_eq_some_iff.1 o
  obtain ⟨cf, -⟩ := made_facts _ _ _ mc
  have mm : memV c.memory = {} := by
    rw [mk] at mc
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 mc
    cases Result.ok_injective em; rfl
  have ad := admit_spec sound (blankClerk 1#u8) (vec [0#u8]).deref now
  rw [if_neg (by rw [(completed_eq C).1]; decide +kernel)] at ad
  obtain ⟨sh, -, ad⟩ := ad
  obtain ⟨⟨⟨q, a⟩, m'⟩, s, x⟩ := WP.spec_imp_exists (start_spec c.config (cf ▸ fine) c.memory 1#u8 (vec [0#u8]).deref (alloc.vec.Vec.new U8).deref now)
  have e : (Client.start c₀ {} (1#u8 : U8).val (bytesV (vec [0#u8]).deref.val) (bytesV (alloc.vec.Vec.new U8).deref.val) now.val :
      Client.Next L Bytes Bytes Bytes) = ({}, .dueRead goal, .read 0) := by
    simp [Client.start, vec, bytesV, c₀]; rfl
  simp only [WP.uncurry', cf, C_view, mm, e] at x
  obtain ⟨r, rfl⟩ : ∃ r, a = .Read r := by have := x.2.2.1; cases a <;> simp [actionV, Client.Action.bytes] at this ⊢
  let d : desk.Desk Key St := ⟨{ c with memory := m', «at» := q, began := now, engine := { c.engine with states := .new _, next := 0#usize, drawn := false } },
    .new _, { blankClerk 1#u8 with started := true, shelf := sh, began := now }, .Read r⟩
  have r' : Runs d (.dueRead goal) := ⟨cf, x.2.1, C_view ▸ x.2.2.2, x.1, rfl, rfl, rfl, show (0#u64 : U64).val < _ by decide⟩
  obtain ⟨l, t, k, -, w⟩ := plans r' (.Read r) false
  obtain ⟨io, d', x, r'', z⟩ := emits (I := I) (s := .pass) (d := { d with clerk := { d.clerk with last := l, stage := stg .pass } }) { r' with } rfl
  refine ⟨d', R.start (f := (vec [0#u8]).deref) (t := now) (io := io) ?_, r'', z ▸ t, z ▸ rfl⟩
  rw [← x]
  simp only [d] at w
  rw [cf] at s
  unfold desk.start
  dsimp only
  rw [cf, ad, bind_tc_ok]
  simp only [blankClerk] at w
  simp only [uncurry, if_true, engine.begin, engine.clear, blankClerk, bind_tc_ok, cf]
  erw [s]
  simp only [bind_tc_ok, uncurry, Impl.Tok.Engine.val_enter]
  simp only [Shape.ends, Bool.false_eq_true, if_false, w, bind_tc_ok, recs, show ¬ (1#u8 = 3#u8) by decide, d, cf]
  rfl

theorem acts (r : ℕ) : (∀ a, actionV a = .list → inward a = false ∧ ∀ (c : Clerk) b t, (c.plan (Ind.shown a) b t).stage = .list) ∧
    (∀ o n a, actionV a = .swap 0 o n → inward a = false ∧ ∀ (c : Clerk) b t, (c.plan (Ind.shown a) b t).stage = .peek) ∧
    ∀ a, actionV a = .read r → inward a = false ∧ ∀ (c : Clerk) b t, (c.plan (Ind.shown a) b t).stage = .pass := by
  refine ⟨fun a e => ?_, fun o n a e => ?_, fun a e => ?_⟩ <;> cases a <;> simp [actionV] at e
  · exact ⟨rfl, fun _ _ _ => rfl⟩
  · rename_i x _ _
    obtain rfl : x = 0#u8 := by scalar_tac
    exact ⟨rfl, fun _ _ _ => by rw [shown_swap]; rfl⟩
  · exact ⟨rfl, fun _ _ _ => rfl⟩

/-- **A refill reaches `Coins`**, over any scheme: after marks, list, lease, bar and mark, the stored key is to be validated, with no bytes drawn. -/
theorem asks_met : ∃ d ev t, Reach K I 3#u8 d ∧ Asks I 1 (desk.resume I d ev t) := by
  obtain ⟨z, v, -, u, g, -⟩ := file 9676800#u64
  obtain ⟨d, R, r, t, s⟩ := started (I := I)
  obtain ⟨d, R, r, t, s⟩ := give (ev := .Bytes (.new _)) R r (heard_eq _ _ _ t s)
    (y := .list) (p' := .list goal [] (Rec.encTimes (Client.marked [] 1 0 9676801))) (by
      simp [Client.step, eventV, Client.BEvent.typed, Client.BEvent.plain, Client.Event.toTimes, Client.Event.toBytes, Client.orStop, Rec.readTimes, bytesV]
      rfl) (acts 0).1
  obtain ⟨d, R, r, t, s⟩ := give (ev := .Bytes z) R r (by rw [heard_eq _ _ _ t s, r.cfg, r.began]; simp only [passes g (by decide), bind_tc_ok])
    (y := .swap 0 [] (Rec.encTimes (Client.marked [] 1 0 9676801))) (p' := .dueSwap plan) (by
      simp only [Client.step, eventV, Client.BEvent.typed, Client.BEvent.plain, Client.Event.toBytes, if_pos (short v), Client.orStop]
      rw [v]; exact listed_eq ..) ((acts 0).2.1 _ _)
  obtain ⟨_, e, a, b, rfl, a₀, b₀⟩ := WP.spec_imp_exists (read_lease_spec (alloc.vec.Vec.new U8).deref (x := (0, 0)) (by simp [enc, bytesV]) (by decide))
  obtain ⟨d, R, r, t, s⟩ := next (ev := .Bytes (.new _)) (k := { d.clerk with lease := .new _, version := a, stage := stg .take }) (s := .take) R
    { r with version := by simp [a₀] } (by
      rw [heard_eq _ _ _ t s]; simp [desk.peeked, e, desk.goes, b₀, now, nums, stg, uncurry]) t rfl
  obtain ⟨d, R, r, t, s⟩ := next (ev := .Flag true) (k := { d.clerk with holds := true, stage := stg .unbar }) (s := .unbar) R { r with }
    (by rw [heard_eq _ _ _ t s]; simp [desk.yes, desk.goes]) t rfl
  obtain ⟨d, R, r, t, s⟩ := next (ev := .Flag true) (k := { d.clerk with stage := stg .pass }) (s := .pass) R { r with }
    (by rw [heard_eq _ _ _ t s]; simp [desk.yes, desk.goes]) t rfl
  have ok : Dir.entryOk Dir.keyA = true ∧ Dir.keyA.kind = K.value ∧ Dir.keyA.key ≠ [] := by decide +kernel
  obtain ⟨d, R, r, t, s⟩ := give (ev := .Flag true) R r (heard_eq _ _ _ t s) (y := .read 1) (p' := .keyRead plan Dir.keyA) (by
      simp [Client.step, eventV, Client.BEvent.typed, Client.BEvent.plain, Client.Event.toFlag, Client.orStop, Client.needKey, plan, c₀, ok, ok.2.2.symm])
    (acts 1).2.2
  let old : Cl.V := vec (.replicate 64 0#u8) (by simp)
  have lo : (vV old).length = 64 := by simp [old, vec]
  obtain ⟨x, c, u, v, r'⟩ := steps r (.Bytes old) (y := .validate Dir.keyA.key (vV old)) (p' := .keyOld plan Dir.keyA (vV old)) (by
    simp only [Client.step, eventV, Client.BEvent.typed, Client.BEvent.plain, Client.Event.toBytes, lo, Client.orStop]
    rw [if_pos (by decide)]
    simp only [lo]
    rw [if_neg (by decide)]; rfl)
  obtain ⟨l, -, k, -, w⟩ := plans r' x c.engine.drawn
  cases x <;> simp [actionV, Client.Action.bytes] at v
  refine ⟨d, .Bytes old, now, R, ?_⟩
  simp only [desk.resume, heard_eq _ _ _ t s, bind_tc_ok, uncurry, desk.follow, u, desk.enter, w, inward, if_true, desk.emit, nums,
    desk.wanted, engine.coins]
  rw [if_neg (by decide), if_neg (by decide)]
  exact .succ (x := none) (t := now) .zero

end Code

/-- At each suite with tokens, over the scheme of the game, an object at the default settings opens and starts. -/
theorem reach_suites (s : SuiteId) (k) (h : Claim.IsType s.row.C.id k) (O) [Hashing O] [Secrets] (sealed f t) :
    ∃ d io d', opened k Impl.Scheme.plain s.row.rust.id (usual (typ k) sealed) 0 1#u8 (.new _) = some d ∧
      desk.start Impl.Scheme.plain d f t = ok (io, d') ∧ Reach k Impl.Scheme.plain s.row.rust.id d' := by
  have : k ∈ kinds ∧ (typ k).val = k.value ∧ s.row.rust.id = UScalar.cast .U8 (typ k) := by
    cases s
    · exact nomatch (show none = some k from h)
    all_goals (obtain rfl := Option.some.inj (h.symm.trans rfl); decide +kernel)
  rw [this.2.2]
  obtain ⟨d, o⟩ := Option.isSome_iff_exists.1 (usual_opened Impl.Scheme.plain this.1 _ this.2.1 sealed 0 1#u8 (.new _) (by simp))
  obtain ⟨⟨io, d'⟩, e⟩ := Option.isSome_iff_exists.1 ((returns_plain.2 d (.opened o)).1 f t)
  exact ⟨d, io, d', o, Impl.Tok.Engine.val_some.1 e, .start (.opened o) (Impl.Tok.Engine.val_some.1 e)⟩

/-! ### A refill of the ideal client with its own simulator -/

section Ideal
variable {Q : Type} {R : Q → Type} (M : Model Q R) (Leak : Type) {Dev : Type} (one : Dev)

noncomputable abbrev sim := simulation lim 3000 86400 K week 3#u8 one (fun pk => pure (some pk)) M Leak

def succ : Phase → Phase
  | .marks => .list | .list => .peek | .peek => .hold | .hold => .unbar | .unbar => .mark | .mark => .key | .key => .fetch
  | .fetch => .keep | .keep => .count | .count => .raise | .raise => .post | .post => .shelf | .shelf => .barred | .barred => .add
  | .add => .tally | .tally => .refund | .refund => .release | _ => .idle
def shows : Phase → Bool | .hold | .mark | .add => true | _ => false
def reply (ev : machine.Event) : Reply := ⟨ev, none, none, 0, none⟩

/-- The refill is in phase `p`, with the simulator's note `z`. -/
def In (p : Phase) (z : Note) (s : Scene (Keys.fixed 604800#u64) (sim M Leak one)) : Prop :=
  Reached F lim 3000 86400 K (sim M Leak one) s ∧ s.1.now = (9680400, some dA) ∧ s.2.2 0 = z ∧ s.1.jobs 1 = none ∧ ∃ j m,
  s.1.jobs 0 = some j ∧ s.1.clients 0 = some (C, m) ∧ j.owner = 0 ∧ j.op = 1#u8 ∧ j.began = 9680400 ∧ j.cell = 0 ∧ j.shelf = 2 ∧ j.phase = p ∧
  (p = .marks → m.tried 0 = false) ∧ (p.ctorIdx ≤ 8 → m.lease = 0) ∧ (p.ctorIdx ≤ 12 → m.kept = false) ∧ (6 < p.ctorIdx → j.fresh .marks) ∧
  (8 < p.ctorIdx → j.fresh .lease) ∧ (10 < p.ctorIdx → j.fresh .bar) ∧ (18 < p.ctorIdx → j.fresh .wallet) ∧
  (7 < p.ctorIdx → s.1.issued 113 = some Dir.keyA.key)

theorem yields_bind {Q R α β} {c : Comp Q R α} {f : α → Comp Q R β} {a b} (x : Yields c a) (y : Yields (f a) b) : Yields (c >>= f) b := by
  induction x with
  | pure => exact y
  | query r _ ih => exact .query r (ih y)
  | sample r _ ih => exact .sample r (ih y)

theorem selects : Selects (Λ := Keys.fixed 604800#u64) 86400 K (some dA) 112 Dir.keyA.key :=
  ⟨dA, 9680400, rA, 9676800#u64, rfl, rfl, rfl, by rw [typ_eq]; exact current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel),
    by decide, (congrArg (·.key) vA).symm⟩

theorem begun : ∃ s, In M Leak one .marks {} s := by
  have mv (s : Scene (Keys.fixed 604800#u64) (sim M Leak one)) (q) {a u} (e : ideal F lim 3000 86400 K (sim M Leak one) q s = pure (a, u)) :
      ∃ q, Moves F lim 3000 86400 K (sim M Leak one) s q u := ⟨q, a, e ▸ .pure _⟩
  let σ : Counts × (ℕ → Note) := ({ users := 1 }, fun _ => {})
  let j : Job := { owner := 0, op := 1#u8, site := .new _ }
  let s₀ : Ideal (Keys.fixed 604800#u64) := { now := (0, some dA) }
  let s₁ : Ideal (Keys.fixed 604800#u64) := { now := (9680400, some dA) }
  let s₂ : Ideal (Keys.fixed 604800#u64) := { s₁ with clients := Function.update (fun _ => none) 0 (some (C, {})) }
  let j' : Job := { j with used := true, phase := .marks, began := 9680400, shelf := 2 }
  refine ⟨((s₂.set 0 j).set 0 j', σ), .tail (.tail (.tail (.tail (.single
    (mv _ (.ask (.inr dA)) (a := (s₀.now, fun _ => none)) (u := (s₀, (sim M Leak one).init)) ?_))
    (mv _ (.ask (.inl 9680400)) (a := (s₁.now, fun _ => none)) (u := (s₁, (sim M Leak one).init)) ?_))
    (mv _ (.setup 0 C 0) (a := true) (u := (s₂, σ)) ?_))
    (mv _ (.make 0 0 1#u8 (.new _)) (a := true) (u := (s₂.set 0 j, σ)) ?_))
    (mv _ (.start 0 (vec [0#u8]).deref 0) (a := some (.read 0)) ?_), rfl, rfl, by simp [Ideal.set, s₁, s₂], j', {}, by simp [Ideal.set], rfl, by simp [j, j', Phase.ctorIdx]⟩
  · simp only [ideal, s₀]; erw [pass_eq.1]; rfl
  · simp only [ideal, s₀, s₁]; erw [pass_eq.2]; rfl
  · have f : Fits lim 3000 86400 week 0 C 0 := let ⟨a, b, _, c⟩ := usual_fits 0x5303#u16 false 0; ⟨a, b, rfl, c⟩
    have e : (sim M Leak one).admits C (sim M Leak one).init = (true, σ) := if_pos ⟨f, C_admitted, C_roomy⟩
    simp [ideal, s₁, s₂, e]
  · simp [ideal, s₁, s₂, Ideal.set, j]
  · have a : (vec [0#u8]).deref.length = 1 := by decide +kernel
    have b : ((Engine.bv (vec [0#u8]).deref).headD 0).toNat = 0 := by decide +kernel
    have c : C.cells.length = 1 := by decide +kernel
    have w : Within lim 3000 9680400 := by unfold Within; decide
    simp only [ideal, s₁, s₂, j, j', Ideal.set, Function.update_self, Option.bind_some, Option.map_some, Job.start, a, b, c, w]
    rw [if_pos (by decide)]; rfl

variable {M Leak one}

theorem onward {p z s} (a : In M Leak one p z s) (h : 6 ≤ p.ctorIdx) {ev} (f : p = .list → F.Admits (9680400, some dA) (reply ev)) {o z' σ'}
    (y : Yields (refill (M := M) (Leak := Leak) (Dev := Dev) K (fun pk => pure (some pk)) C 0 9680400 9680400 (reply ev) (shows p) z s.2.1 p)
      (o, succ p, z', σ')) (k : z'.key = some Dir.keyA ∨ p = .marks) :
    ∃ s', Yields (ideal F lim 3000 86400 K (sim M Leak one) (.go 0 (reply ev)) s) (some o, s') ∧ (succ p ≠ .idle → In M Leak one (succ p) z' s') := by
  obtain ⟨s, σ, zs⟩ := s
  obtain ⟨r, t, rfl, no, j, m, e, g, ow, op, bg, ce, sh, rfl, w⟩ := a
  dsimp only at *
  have er : era 86400 9680400 = 112 := rfl
  have b : bit 86400 m j 9680400 0 = shows j.phase := by
    revert h w; simp only [bit, ce]
    cases j.phase <;> simp +contextual [shows, Phase.ctorIdx]
  have nx : j.phase.Next (succ j.phase) (((reply ev).fault = none ∨ j.phase = .list) ∧ j.phase.wants (shows j.phase) ∧
      (j.phase = .mark → (s.issued 113).isSome)) := by
    revert h w
    cases j.phase <;> simp +contextual [succ, shows, reply, Phase.Next, Phase.ctorIdx, Phase.wants, Phase.swaps]
  have Y : Yields (ideal F lim 3000 86400 K (sim M Leak one) (.go 0 (reply ev)) (s, σ, zs))
      (some o, s.fin 86400 K 0 j (C, m) (reply ev) (succ j.phase) (z'.key.map (·.key)), σ', Function.update zs 0 z') := by
    have n₁ : ¬ (j.phase = .idle ∨ 300 < (reply ev).jitter ∨ j.phase = .list ∧ ¬ F.Admits s.now (reply ev)) := by
      rintro (v | v | v)
      · rw [v] at h; cases h
      · simp [reply] at v
      · exact v.2 (t ▸ f v.1)
    have n₂ : ¬ j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + (reply ev).jitter := by simp [bg, op, t, reply]
    simp only [ideal, e, ow, g, Option.bind_some, Option.map_some, if_neg n₁, if_neg n₂, Ideal.fin]
    have jt : (reply ev).jitter = 0 := rfl
    split <;> try (rename_i v; simp [v, Phase.ctorIdx] at h; done)
    simp only [simulation, t, jt, b, er, ce, bg]
    refine yields_bind (yields_bind y (.pure _)) ?_
    have nx' : j.phase.Next (succ j.phase) ((((reply ev).fault = none ∨ j.phase = .list) ∧
        j.phase.wants (bit 86400 m j s.now.1 (reply ev).jitter)) ∧ (j.phase = .mark → (s.issued (era 86400 s.now.1 + 1)).isSome)) := by
      rw [t, jt, b, and_assoc]; exact nx
    simp only [Function.comp, if_pos nx']
    exact .pure _
  refine ⟨_, Y, fun n => ?_⟩
  have mv : Moves F lim 3000 86400 K (sim M Leak one) (s, σ, zs) _ _ := ⟨_, Y⟩
  obtain ⟨nw, jh, jo, κ, lo, cl⟩ := wf_fin (s := s) (P := 86400) (k := K) (h := 0) (j := j) (c := (C, m)) (x := reply ev) (p' := succ j.phase)
    (key := z'.key.map (·.key))
  refine ⟨r.moves mv, nw.trans t, Function.update_self 0 z' zs, by rw [jo 1 (by decide), no]; rfl, _, _, jh, by rw [cl, if_pos ow.symm]; rfl, ow, op, bg, ce, sh, rfl, ?_, ?_, fun v => ?_, ?_, ?_, ?_, ?_,
    fun v => ?_⟩
  iterate 2
    revert h n w; simp only [Mem.after, Mem.write]
    cases j.phase <;> simp +contextual [succ, Phase.ctorIdx]
  · refine Bool.eq_false_iff.2 fun x => ?_
    have := lo _ x
    revert h n w v this; simp only [Mem.after, Mem.write]
    cases j.phase <;> simp +contextual [succ, Phase.ctorIdx] <;> intros <;> split <;> simp_all
  iterate 4
    revert h n w
    cases j.phase <;> simp +contextual [succ, Phase.ctorIdx, Phase.reads]
  by_cases l : j.phase = .list
  · rcases i : s.issued 113 with _ | x
    · simp only [Ideal.fin, l, if_true, k.resolve_right (by simp [l]), Option.map_some, Option.elim_some, Ideal.issue, Ideal.effect, t, er]
      rw [if_pos ⟨selects, i⟩]; rfl
    · rw [mv.step.issued i, ← (oneKey (F := F) (w := 604800) (o := 0) le_rfl consistent.1 (by decide) _ r 112 x i).2.1 _ |>.1 (by dsimp only; rw [t]; exact selects)]
  · exact mv.step.issued (w.2.2.2.2.2.2.2 (by revert h n v l; cases j.phase <;> simp [succ, Phase.ctorIdx]))

theorem yields_call {G RG} (q : G) (r : RG q) : Yields (call (M := M) (RG := RG) q) r := .query r (.pure _)

variable (M Leak one)

def yes : machine.Event := .Flag true
def z₁ : Note := { key := some Dir.keyA, url := [117] }

theorem at_mark : ∃ s, In M Leak one .mark z₁ s := by
  obtain ⟨z, v, f, u, g, -⟩ := file 9676800#u64
  obtain ⟨s, a⟩ := begun M Leak one
  obtain ⟨s, -, a⟩ := onward a (by decide) (ev := yes) nofun (z' := {}) (.pure _) (.inr rfl)
  obtain ⟨s, -, a⟩ := onward (a nofun) (by decide) (ev := .Bytes z) (fun _ y e => by cases e; exact f _) (o := .read 4) (z' := z₁)
    (σ' := s.2.1) (by
      have := list_step v g
      simp only [refill, succ, C_view, reply, Fin.val_zero, this]; exact .pure _) (.inl rfl)
  iterate 3 obtain ⟨s, -, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := z₁) (.pure _) (.inl rfl)
  exact ⟨s, a nofun⟩

/-- **The ideal client sends a request and reports a token**, under a key that the list selects: the hypotheses of `Posts`, `Reports` and `OneKey`. -/
theorem refill_met : (Keys.fixed 604800#u64).Sound 604800 0 (typ K) ∧
    (∃ s x u f b n t s', Reached F lim 3000 86400 K (sim M Leak one) s ∧
      Yields (ideal F lim 3000 86400 K (sim M Leak one) (.go 0 x) s) (some (.post u f b n t), s')) ∧
    ∃ s x s', Reached F lim 3000 86400 K (sim M Leak one) s ∧ s.1.issued 113 = some Dir.keyA.key ∧
      Yields (ideal F lim 3000 86400 K (sim M Leak one) (.go 0 x) s) (some (.count 1), s') := by
  have nil : Ind.plain (ofBytes (some [])) = .bytes [] := plain_bytes (by decide)
  obtain ⟨s, a⟩ := at_mark M Leak one
  obtain ⟨s, -, a⟩ := onward a (by decide) (ev := yes) nofun (o := .read 1) (z' := z₁) (σ' := s.2.1) (by
    simp only [refill, succ]; erw [if_neg (by simp [z₁])]; exact .pure _) (.inl rfl)
  obtain ⟨s, -, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := z₁) (.pure _) (.inl rfl)
  obtain ⟨s, -, a⟩ := onward (a nofun) (by decide) (ev := .Bytes (.new _)) nofun (o := .swap 1) (z' := z₁) (σ' := s.2.1) (by
    have e : (Ind.plain (reply (.Bytes (.new _))).ev).toBytes K.maxPublicKey = .ok [] := by
      simp [Ind.plain, reply, eventV, Client.BEvent.plain, Client.Event.map, Client.Event.toBytes, bytesV]
    simp only [refill, succ, e]
    refine yields_bind (yields_call _ ([], some [])) ?_
    rw [if_neg (by simp)]
    refine yields_bind (.pure _) ?_
    simp only [nil, Client.Event.toBytes, List.length_nil, Nat.zero_le, if_true]
    exact .pure _) (.inl rfl)
  obtain ⟨s, -, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := z₁) (.pure _) (.inl rfl)
  obtain ⟨s, -, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := { z₁ with asked := 9680400 }) (.pure _) (.inl rfl)
  have r := (a nofun).1
  let z₂ : Note := { z₁ with asked := 9680400, opened := [s.2.1.starts] }
  obtain ⟨s₁, post, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := z₂) (σ' := { s.2.1 with starts := s.2.1.starts + 1 })
    (o := .post [117] 0 (Client.request c₀ (Client.plan c₀ 1 0 9680400) Dir.keyA []) (K.response + 3 + 8) 3600) (by
    simp only [refill, succ, C_view, show c₀.count = 1 from rfl, blinds, reply]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    refine yields_bind (yields_bind (yields_call _ ([], some [])) (by
      simp only [nil, Client.Event.toBytes, List.length_nil, Nat.zero_le, if_true]; exact .pure _)) ?_
    simp only [Function.comp]
    rw [if_neg (by decide)]
    simp only [z₂, z₁, Nat.add_sub_cancel, one_mul]
    exact .pure _) (.inl rfl)
  let form : Cl.V := Cl.Wit.text (Client.media 0) (by decide +kernel)
  obtain ⟨s₂, -, a⟩ := onward (a nofun) (by decide) (ev := .Reply 200#u16 form (.new _)) nofun (o := .read 2) (z' := z₂) (σ' := s₁.2.1) (by
    have e : Client.responses c₀ (Ind.plain (.Reply 200#u16 form (.new _))) = .ok [[]] := by
      have : vV form = Client.media 0 := by decide +kernel
      simp only [Ind.plain, eventV, Client.BEvent.plain, Client.Event.map, Client.responses, this]
      rw [if_neg (by decide), if_neg (fun h => h rfl), if_neg (by decide)]; rfl
    simp only [refill, succ, C_view, reply, e, z₂, finals]
    refine yields_bind (a := true) (yields_bind (yields_call _ ([], some [])) ?_) (.pure _)
    exact .pure _) (.inl rfl)
  iterate 2 obtain ⟨s₂, -, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := z₂) (.pure _) (.inl rfl)
  obtain ⟨s₃, -, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (o := .read 3) (z' := { z₂ with result := .count 1 }) (σ' := s₂.2.1)
    (by simp only [refill, succ, C_view]; exact .pure _) (.inl rfl)
  iterate 2 obtain ⟨s₃, -, a⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := { z₂ with result := .count 1 }) (.pure _) (.inl rfl)
  obtain ⟨s₄, done, -⟩ := onward (a nofun) (by decide) (ev := yes) nofun (z' := { z₂ with result := .count 1 }) (.pure _) (.inl rfl)
  obtain ⟨r', -, -, -, _, _, -, -, -, -, -, -, -, -, w⟩ := a nofun
  exact ⟨consistent.1, ⟨s, _, _, _, _, _, _, s₁, r, post⟩, s₃, _, s₄, r', w.2.2.2.2.2.2.2 (by decide), done⟩

variable {M Leak one} in
theorem forget_step {s : Ideal (Keys.fixed 604800#u64)} (σ) {j m p} (t : s.now.1 = 9680400) (e : s.jobs 1 = some j) (g : s.clients 0 = some (C, m))
    (ow : j.owner = 0) (op : j.op = 3#u8) (bg : j.began = 9680400)
    (h : j.phase = .bar ∧ p = .read ∨ j.phase = .read ∧ p = .clear ∨ j.phase = .clear ∧ p = .idle ∧ j.fresh .wallet) :
    Moves F lim 3000 86400 K (sim M Leak one) (s, σ) (.go 1 (reply yes)) (s.fin 86400 K 1 j (C, m) (reply yes) p none, σ) ∧
      Writes 86400 s (.go 1 (reply yes)) 1 j := by
  have n₁ : ¬ (j.phase = .idle ∨ 300 < (reply yes).jitter ∨ j.phase = .list ∧ ¬ F.Admits s.now (reply yes)) := by
    rcases h with h | h | h <;> simp [h.1, reply]
  have n₂ : ¬ j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + (reply yes).jitter := by simp [bg, op, t, reply]
  refine ⟨?_, _, _, rfl, e, ow ▸ g, by decide, by simp [t, bg, reply], by simp [reply], by rcases h with h | h | h <;> simp [h, bit, Phase.swaps]⟩
  unfold Moves
  simp only [ideal, e, ow, g, Option.bind_some, Option.map_some, if_neg n₁, if_neg n₂, Ideal.fin]
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl, f⟩ <;> simp only [h] <;> rw [if_pos (by simp [*, reply, bit, Phase.wants, Phase.swaps])] <;>
    exact ⟨_, .pure _⟩

/-- Object 1 forgets shelf 2, in phase `p`, while object 0 waits at its mark. -/
def Both (p : Phase) (u : Ideal (Keys.fixed 604800#u64)) : Prop := u.now.1 = 9680400 ∧ (∃ m, u.clients 0 = some (C, m)) ∧
  (∃ j, u.jobs 1 = some j ∧ j.owner = 0 ∧ j.op = 3#u8 ∧ j.began = 9680400 ∧ j.shelf = 2 ∧ j.phase = p ∧ (p = .clear → j.fresh .wallet)) ∧
  ∃ y, u.jobs 0 = some y ∧ y.owner = 0 ∧ y.op = 1#u8 ∧ y.began = 9680400 ∧ y.shelf = 2 ∧ y.phase = .mark ∧ y.fresh .marks

variable {M Leak one} in
theorem Both.step {p p' u} (σ) (a : Both p u) (h : p = .bar ∧ p' = .read ∨ p = .read ∧ p' = .clear ∨ p = .clear ∧ p' = .idle) :
    ∃ u' j, Moves F lim 3000 86400 K (sim M Leak one) (u, σ) (.go 1 (reply yes)) (u', σ) ∧ Writes 86400 u (.go 1 (reply yes)) 1 j ∧
      j.phase = p ∧ j.owner = 0 ∧ j.shelf = 2 ∧ Both p' u' := by
  obtain ⟨t, ⟨m, g⟩, ⟨j, e, ow, op, bg, sh, rfl, f⟩, y, e', ow', op', bg', sh', ph', f'⟩ := a
  obtain ⟨a, w⟩ := forget_step (M := M) (Leak := Leak) (one := one) σ t e g ow op bg (h.imp_right (.imp_right fun z => ⟨z.1, z.2, f z.1⟩))
  obtain ⟨nw, jh, jo, κ, -, cl⟩ := wf_fin (s := u) (P := 86400) (k := K) (h := 1) (j := j) (c := (C, m)) (x := reply yes) (p' := p') (key := none)
  refine ⟨_, j, a, w, rfl, ow, sh, nw ▸ t, ⟨_, by rw [cl, if_pos ow.symm]; rfl⟩, ⟨_, jh, ow, op, bg, sh, rfl, ?_⟩,
    y.stale j (Wrote 86400 m j u.now.1 (reply yes)), by rw [jo 0 (by decide), e']; rfl, ow', op', bg', sh', ph', ?_⟩ <;>
  rcases h with h | h | h <;> simp [h, Job.stale, f', Phase.reads, Phase.writes]

/-- The last clause of `Forgets`: a refill is past `unbar`, its shelf is barred and emptied, and the refill writes again. -/
theorem forgets_met : let Y := sim M Leak one
    ∃ s q s' h j g x s₁ q₁ j₁ s₂ q₃ y, Reached F lim 3000 86400 K Y s ∧ Moves F lim 3000 86400 K Y s q s' ∧ s.1.jobs g = some x ∧
      Writes 86400 s.1 q h j ∧ j.phase = .bar ∧ x.owner = j.owner ∧ Phase.unbar.ctorIdx < x.phase.ctorIdx ∧ Later F lim 3000 86400 K Y s' s₁ ∧
      Writes 86400 s₁.1 q₁ h j₁ ∧ j₁.phase = .clear ∧ j₁.owner = j.owner ∧ j₁.shelf = x.shelf ∧ Moves F lim 3000 86400 K Y s₁ q₁ s₂ ∧
      Writes 86400 s₂.1 q₃ g y := by
  obtain ⟨⟨s, σ⟩, r, t, -, no, x, m, e, g, ow, op, bg, -, sh, ph, w⟩ := at_mark M Leak one
  dsimp only at *
  have fr : x.fresh .marks := w.2.2.2.1 (by decide)
  let j₀ : Job := { owner := 0, op := 3#u8, site := .new _ }
  let j : Job := { j₀ with used := true, phase := .bar, began := 9680400, shelf := 2 }
  have m₁ : Moves F lim 3000 86400 K (sim M Leak one) (s, σ) (.make 0 1 3#u8 (.new _)) (s.set 1 j₀, σ) :=
    ⟨true, by simp only [ideal, no, g, Ideal.set, j₀]; rw [if_pos (by simp)]; exact .pure _⟩
  have m₂ : Moves F lim 3000 86400 K (sim M Leak one) (s.set 1 j₀, σ) (.start 1 (vec [2#u8]).deref 0) ((s.set 1 j₀).set 1 j, σ) := by
    have a : (vec [2#u8]).deref.length = 1 := by decide +kernel
    have b : ((Engine.bv (vec [2#u8]).deref).headD 0).toNat = 2 := by decide +kernel
    have w : Within lim 3000 9680400 := by unfold Within; decide
    refine ⟨some (.put 5), ?_⟩
    simp only [ideal, j, j₀, Ideal.set, Function.update_self, Option.bind_some, Option.map_some, Job.start, a, b, g, t, w]
    rw [if_pos (by decide)]; exact .pure _
  have b : Both .bar ((s.set 1 j₀).set 1 j) := ⟨congrArg (·.1) t, ⟨m, g⟩, ⟨j, by simp [Ideal.set], rfl, rfl, rfl, rfl, rfl, nofun⟩,
    x, by simp [Ideal.set, e], ow, op, bg, sh, ph, fr⟩
  obtain ⟨u₁, j₁, a₁, w₁, p₁, o₁, -, b₁⟩ := b.step (M := M) (Leak := Leak) (one := one) σ (.inl ⟨rfl, rfl⟩)
  obtain ⟨u₂, -, a₂, -, -, -, -, b₂⟩ := b₁.step (M := M) (Leak := Leak) (one := one) σ (.inr (.inl ⟨rfl, rfl⟩))
  obtain ⟨u₃, j₃, a₃, w₃, p₃, o₃, s₃, t₃, ⟨m₃, g₃⟩, -, y, e', ow', op', bg', -, ph', f'⟩ :=
    b₂.step (M := M) (Leak := Leak) (one := one) σ (.inr (.inr ⟨rfl, rfl⟩))
  exact ⟨_, _, _, 1, j₁, 0, x, _, _, j₃, _, .go 0 (reply yes), y, (r.moves m₁).moves m₂, a₁, by simp [Ideal.set, e], w₁, p₁, ow.trans o₁.symm,
    by rw [ph]; decide, .single ⟨_, a₂⟩, w₃, p₃, o₃.trans o₁.symm, s₃.trans sh.symm, a₃,
    _, _, rfl, e', ow' ▸ g₃, by decide, by simp [t₃, bg', reply], by simp [reply], fun _ => by simp [bit, ph', f']⟩

/-- The clause of `Forgets` on what stays, at a step that empties a shelf. -/
theorem forgets_keeps (f : Forgets F lim 3000 86400 K (sim M Leak one)) : let Y := sim M Leak one
    ∃ s q s' h j c c', Reached F lim 3000 86400 K Y s ∧ Moves F lim 3000 86400 K Y s q s' ∧ Writes 86400 s.1 q h j ∧ j.phase = .clear ∧
      s.1.clients j.owner = some c ∧ s'.1.clients j.owner = some c' ∧ c'.2.tried = c.2.tried ∧ c'.2.kept = c.2.kept ∧ c'.2.lease = c.2.lease := by
  obtain ⟨_, _, _, h, _, _, _, s, q, j, s', _, _, r, m, -, -, -, -, -, l, w, p, -, -, m', -⟩ := forgets_met M Leak one
  have r := (r.moves m).later l
  obtain ⟨x, c, e, a, b, -⟩ := id w
  obtain ⟨_, -, y⟩ := (r.wf le_rfl).sane _ _ a
  obtain ⟨_, z⟩ := (f s r q s' m').2.2.1 h x j a e (y.drops (.inr (.inr p))).1 c b
  exact ⟨s, q, s', h, j, c, _, r, m', w, p, b, z, rfl, rfl, rfl⟩

/-- `Lasts` at a client that is left with an open refill while two days pass, one at a time. -/
theorem lasts_met (f : Lasts F lim 3000 86400 K (sim M Leak one)) : let Y := sim M Leak one
    ∃ s s₁ s₂ m κ, Reached F lim 3000 86400 K Y s ∧ s.1.clients 0 = some (C, m) ∧ Moves F lim 3000 86400 K Y s (.ask (.inl 9766800)) s₁ ∧
      Moves F lim 3000 86400 K Y s₁ (.ask (.inl 9853200)) s₂ ∧ s₂.1.clients 0 = some (C, { lead := m.lead, kept := κ }) := by
  obtain ⟨s, r, t, -, -, -, m, -, g, -⟩ := at_mark M Leak one
  have mv (s : Scene _ (sim M Leak one)) (t) : ∃ s', Moves F lim 3000 86400 K (sim M Leak one) s (.ask (.inl t)) s' ∧
      s'.1.now = F.pass (.inl t) s.1.now := ⟨_, ⟨_, .pure _⟩, rfl⟩
  obtain ⟨s₁, m₁, t₁⟩ := mv s 9766800
  obtain ⟨s₂, m₂, t₂⟩ := mv s₁ 9853200
  have no (s : Ideal (Keys.fixed 604800#u64)) (t h j) (w : Writes 86400 s (.ask t) h j) : j.owner ≠ 0 := let ⟨_, _, x, _⟩ := w; nomatch x
  obtain ⟨κ, -, e⟩ := f 0 s s₂ (.tail (.single ⟨_, m₁, no _ _⟩) ⟨_, m₂, no _ _⟩) (by
    rw [t₂, t₁, t]; simp [Feed.pass, era]) _ g
  exact ⟨s, s₁, s₂, m, κ, r, g, m₁, m₂, e⟩

/-- `LeadShows` in a period of a day, two and three hours before its end. -/
theorem lead_shows (f : LeadShows 86400) (field u) : let j : Job := { owner := 0, op := 1#u8, site := .new _ }
    (j.start 86400 C field u 79199).1 ≠ (j.start 86400 C field u 79200).1 ∧
      desk.opens C 75599#u64 75599#u64 ≠ desk.opens C 75600#u64 75600#u64 := by
  intro j
  obtain ⟨-, a, b, -⟩ := f.2.1 j C field u rfl rfl
  obtain ⟨c, d, -⟩ := f.2.2 C 75599#u64 75600#u64 rfl (by decide) rfl rfl
  exact ⟨fun e => a (e.trans b), by rw [c, d]; exact fun e => nomatch ok_injective e⟩

end Ideal

/-! ### Adversaries within the counts -/

section Game
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Λ : Lists} {G : Type} {RG : G → Type}

/-- Before each call of the list, one hash call. -/
noncomputable def script (x : Q) : List G → M.Adv G RG Bool
  | [] => pure true
  | q :: l => alone (hon (Comp.ask x)) >>= fun _ => call (RG := RG) q >>= fun _ => script x l

theorem script_cost (x : Q) {u : M.E ⊕ Q → ℕ} {w : G → ℕ} {n} (h : ∀ q, w q ≤ n) (l) :
    (script (M := M) (RG := RG) x l).Cost (Sum.elim u w) ((u (.inr x) + n) * l.length) := by
  induction l with
  | nil => exact .pure ..
  | cons q l ih =>
    exact Comp.Cost.bind' (Comp.Cost.ask (w := Sum.elim u w) (.inl (.inr x))) (fun _ =>
      Comp.Cost.bind' ((Comp.Cost.ask (w := Sum.elim u w) (.inr q)).mono (h q)) (fun _ => ih) le_rfl) (by simp [mul_add]; omega)

theorem call_cost {u : M.E ⊕ Q → ℕ} (a) (q : Query Λ) : (call (M := M) (RG := Query.Ans) q).Cost (Sum.elim u (a * cost ·)) (a * cost q) :=
  Comp.Cost.ask (w := Sum.elim u (a * cost ·)) (.inr q)

theorem cost_le (q : Query Λ) : cost q ≤ 18 := by cases q <;> simp [cost]

theorem veil_cost {u : M.E ⊕ Q → ℕ} (a D P b q z) : (veil (M := M) Λ D P b q z).Cost (Sum.elim u (a * cost ·)) (a * 18) := by
  rcases q with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [veil] <;> repeat' first
    | exact .pure .. | exact ((call_cost a _).mono (Nat.mul_le_mul_left _ (cost_le _))).map _
    | exact Comp.Cost.bind' (n := 0) (m := 0) (call_cost a _) (fun _ => Comp.Cost.bind' (n := 0) (m := 0) (call_cost a _) (fun _ => .pure ..) le_rfl)
        (Nat.zero_le _) | split

theorem picked_cost {u : M.E ⊕ Q → ℕ} (a D P b q z) : (picked (M := M) Λ D P b q z).Cost (Sum.elim u (a * cost ·)) (a * 18) := by
  have c (q : Query Λ) := (call_cost (u := u) a q).mono (Nat.mul_le_mul_left _ (cost_le _))
  rcases q with (_ | _ | _ | _ | _ | _) | ⟨_, _, _, _⟩ <;> rcases z with _ | ⟨_, _⟩ <;> simp only [picked] <;> repeat' first
    | exact .pure .. | exact (c _).map _ | refine Comp.Cost.bind' (n := 0) (m := a * 18) (call_cost a _) (fun _ => ?_) (Nat.zero_add _).le | split

/-- A year of 2^20 stores, 2^64 hash calls and steps worth 2^48 calls of engine.rs. -/
abbrev Year (A : Game M Λ Bool) : Prop := Impl.Tok.Sized cost ⟨2 ^ 20, 8, 0, 381, 3600⟩ 1 (2 ^ 14) A (2 ^ 64, 2 ^ 48, 2 ^ 89)

theorem year {A : Game M Λ Bool} {n} (l : n ≤ 2 ^ 43) (h : A.Cost (Sum.elim (Sum.elim M.cost fun _ => 1) (0 * cost ·)) ((1 + 0 * 18) * n))
    (c : A.Cost (Sum.elim (fun _ => 0) (1 * cost ·)) ((0 + 1 * 18) * n)) : Year A :=
  ⟨(h.mono_weight (by rintro (_ | _) <;> simp)).mono (by dsimp only; omega), (c.mono_weight (by rintro (_ | _) <;> simp)).mono (by dsimp only; omega), by decide, by decide⟩

/-- `Indistinct`: in any model, up to 2^43 calls of any kinds, each after a hash call, fit the counts of all its games. -/
theorem games_met (x : Q) (D P k) :
    (∀ l : List (Query Λ), l.length ≤ 2 ^ 43 → Year (M := M) (script x l)) ∧
    (∀ l : List (Swap Λ), l.length ≤ 2 ^ 43 → ∀ b, Year (M := M) (exchanged Λ D P b (script x l))) ∧
    (∀ l : List (Pick Λ), l.length ≤ 2 ^ 43 → ∀ b, Year (M := M) (single Λ D P b (script x l))) ∧
    ∀ l : List (Query Λ), l.length ≤ 2 ^ 43 → ∀ y, Year (M := M) (spread D P k ((fun _ => y) <$> script x l)) := by
  have s (l : List (Query Λ)) (u : M.E ⊕ Q → ℕ) (a) := script_cost (M := M) (RG := Query.Ans) x (u := u) (w := (a * cost ·))
    (fun q => Nat.mul_le_mul_left a (cost_le q)) l
  refine ⟨fun l n => year n (s ..) (s ..), fun l n b => ?_, fun l n b => ?_, fun l n y => ?_⟩
  · exact year n ((Tok.cost_wrap (veil_cost 0 D P b) (script_cost x (fun _ => le_rfl) l) _).map _)
      ((Tok.cost_wrap (veil_cost 1 D P b) (script_cost x (fun _ => le_rfl) l) _).map _)
  · exact year n ((Tok.cost_wrap (picked_cost 0 D P b) (script_cost x (fun _ => le_rfl) l) _).map _)
      ((Tok.cost_wrap (picked_cost 1 D P b) (script_cost x (fun _ => le_rfl) l) _).map _)
  have looks (u : M.E ⊕ Q → ℕ) (a) (ns : List ℕ) : (ns.mapM fun n => call (M := M) (RG := Query.Ans (Λ := Λ)) (.look n)).Cost (Sum.elim u (a * cost ·)) 0 := by
    induction ns with
    | nil => exact .pure ..
    | cons n ns ih =>
      rw [List.mapM_cons]
      exact Comp.Cost.bind' (n := 0) (m := 0) (call_cost a _) (fun _ => Comp.Cost.bind' (m := 0) ih (fun _ => .pure ..) le_rfl) le_rfl
  have e (u : M.E ⊕ Q → ℕ) (a) : (spread D P k ((fun _ => y) <$> script (M := M) x l)).Cost (Sum.elim u (a * cost ·)) ((u (.inr x) + a * 18) * l.length) :=
    Comp.Cost.bind' (m := 0) ((s l u a).map _) (fun _ => Comp.Cost.bind' (n := 0) (m := 0) (call_cost a _)
      (fun _ => Comp.Cost.bind' (m := 0) (looks u a _) (fun _ => .pure ..) le_rfl) le_rfl) le_rfl
  exact year n (e ..) (e ..)

theorem carried_cost {u : M.E ⊕ Q → ℕ} (a P w) (φ : Feed Λ) {A : Game M Λ Bool} {n} (h : A.Cost (Sum.elim u (a * cost ·)) n) :
    (carried P φ w A).Cost (Sum.elim u (a * cost ·)) n := by
  refine (Tok.cost_wrap (fun q z => ?_) h _).map _
  rcases q with _ | _ | _ | _ | _ | _ <;> simp only [carry] <;> first
    | exact (call_cost a _).map _
    | exact Comp.Cost.bind' (n := 0) (call_cost a _) (fun _ => (call_cost a _).map _) (Nat.zero_add _).le

/-- The games `exchanged` and `single` at the bit `true` also fit the counts when the list goes with the client. -/
theorem builds_met (x : Q) (D P w) (φ : Feed Λ) :
    (∀ l : List (Swap Λ), l.length ≤ 2 ^ 43 → Year (M := M) (carried P φ w (exchanged Λ D P true (script x l)))) ∧
    ∀ l : List (Pick Λ), l.length ≤ 2 ^ 43 → Year (M := M) (carried P φ w (single Λ D P true (script x l))) :=
  ⟨fun l n => year n (carried_cost 0 P w φ ((Tok.cost_wrap (veil_cost 0 D P _) (script_cost x (fun _ => le_rfl) l) _).map _))
      (carried_cost 1 P w φ ((Tok.cost_wrap (veil_cost 1 D P _) (script_cost x (fun _ => le_rfl) l) _).map _)),
    fun l n => year n (carried_cost 0 P w φ ((Tok.cost_wrap (picked_cost 0 D P _) (script_cost x (fun _ => le_rfl) l) _).map _))
      (carried_cost 1 P w φ ((Tok.cost_wrap (picked_cost 1 D P _) (script_cost x (fun _ => le_rfl) l) _).map _))⟩

end Game

end Sylvanite.Tok.Desk.Met
