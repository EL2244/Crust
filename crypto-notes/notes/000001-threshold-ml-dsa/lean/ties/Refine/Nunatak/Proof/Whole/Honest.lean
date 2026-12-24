import Refine.Nunatak.Proof.Whole.HonestTurns
import Refine.Nunatak.Proof.Signer.Codes
import Refine.Nunatak.Statement.Completes
/-! # An honest batch completes, and a changed body is refused -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Delivery
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

open Refine.Nunatak.Code (Alive)
variable {Y : Scene} {plan : nunatak.engine.Plan} {rq : Request} {B : Books} {u : U} {α β : Type}

theorem slice_spec {y : Bytes} (h : y.length < 2 ^ 30) : bytes (slice y).val = y ∧ (slice y).val.length < 2 ^ 30 := by
  have room : 2 ^ 32 - 1 ≤ Usize.max := by rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
  obtain ⟨s, e, hs⟩ := the_holds (P := fun s : Slice U8 => bytes s.val = y)
    ⟨.from (y.map fun b => ⟨BitVec.ofFin b⟩) (by rw [List.length_map]; omega), by
      simp only [Slice.from_val, bytes, List.map_map]; exact List.map_id' y⟩
  rw [slice, e]
  exact ⟨hs, by rw [← hs, bytes, List.length_map] at h; exact h⟩
/-- A changed body that passes the link is no body of the other signer. -/
theorem unwrap_changed (ok : rq.plan.Ok) {k : ℕ} (hk : k < 1024) {x : Bytes}
    (h : Y.unwrap (Y.receiver rq k) x = some ((Y.ex rq).body Y.T.1 k)) : x = Y.wire rq k := by
  have e := Y.ends' (rq := rq) hk
  have me : 1 - (Y.receiver rq k).me = who k := sub_sub_cancel _ _
  unfold Scene.unwrap unwrapV at h
  split at h
  swap
  · cases h
  rename_i fit
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i mac
  rw [Wire.transcript_mirror _ e.plan e.me e.gs e.mine e.theirs, me] at mac h
  have c := ((codes rq.plan ⟨_, _, levelCount rq.plan⟩ ok.1 ok.2.2.1 (levelCount_all ok _)).2.1 _ _ h).2
  refine (Wire.addPad_addPad fit.2.2 _).symm.trans (congrArg (Wire.addPad · _) ?_)
  refine (List.take_append_drop (x.length - 32) _).symm.trans ((congrArg₂ (· ++ ·) rfl mac).trans ?_)
  exact congrArg (fun m => m ++ List.ofFn (Y.T.2 (.mac _ (who k) ((crateCode Y.h).transcript (Y.sender rq k) ++ m)))) c.symm
variable (hp : IsPlan plan rq.plan) (ok : rq.plan.Ok) (old : rq.plan.old = []) (hc : ∀ r, ¬ Y.c.At rq.plan.roles r)
include hp ok old hc in
theorem refuses_changed (h : Mid Y plan rq 1 B u) {x : Bytes} (ne : x ≠ Y.wire rq 1) :
    Leaves (fun r => r.1.2.notes.forged = false ∧ ∀ a, r.1.1 = .ok a → Off r.2) (semA Y (Batch.exchange (signer rq 0) x) B u) := by
  have T := (Y.ex rq).T_cases
  have hr : u.1.1.runs[0]? = some ((Y.ex rq).runs Y.T.1 (some (Y.gs rq)) 1 0) := by rw [h.runs]; rfl
  have key := host_bytes Y (rq := rq) (sd := Y.name' rq) hr (Ex.run_request ..) rfl (Ex.stAt_part ..) rfl
    ⟨Ex.stAt_failed .., show decide ((0 : Signer) = 0 ∧ 1 = (Y.ex rq).T + 11) = false from decide_eq_false fun x => by omega⟩ x
  have view : (⟨Y.name' rq, 0, rq.plan, Y.gs rq, ((Y.ex rq).stAt Y.T.1 1 0).mine, ((Y.ex rq).stAt Y.T.1 1 0).theirs, true⟩ :
      View gfField) = Y.receiver rq 1 := by
    rw [show (Y.ex rq).stAt Y.T.1 1 0 = _ from Ex.stAt_receiver _ _ 1]; rfl
  have refused {u'} (e : Y.host (.inr (.bytes (0 : Signer).val x)) u = pure (none, u')) : Leaves (fun r => r.1.2.notes.forged = false ∧
      ∀ a, r.1.1 = .ok a → Off r.2) (semA Y (Batch.exchange (signer rq 0) x) B u) := by
    unfold Batch.exchange
    rw [semA_bind_ok Y B u _ (semA_get ..)]
    simp only [(h.stage 0 fun x => by omega).1]
    rw [semA_bind_ok Y B u _ (semA_enter ..), semA_bind, semA_tryCatch, semA_bind_ok Y _ u _ (by rw [semA_asks, e]; rfl),
      semA_bind_error Y _ _ _ (semA_given_none ..), pure_bind]
    dsimp only
    rw [semA_bind_ok Y _ _ _ (semA_note ..), semA_throw]
    exact ⟨h.calm, nofun⟩
  change match Y.unwrap ⟨Y.name' rq, 0, rq.plan, Y.gs rq, ((Y.ex rq).stAt Y.T.1 1 0).mine, ((Y.ex rq).stAt Y.T.1 1 0).theirs, true⟩ x with
    | none => _ | some b => _ at key
  split at key
  · obtain ⟨_, e, -⟩ := key; exact refused e
  rename_i b hb
  split at key
  · obtain ⟨_, e, -⟩ := key; exact refused e
  rename_i out d st _
  obtain ⟨u', e, -, s, sent⟩ := key
  have off : Off u' := by
    by_contra no
    obtain ⟨r, hr', v, hv, -, me, -, last⟩ := sent no (hc _)
    rw [h.runs] at hr'
    obtain ⟨j, rfl⟩ := (pair_mem.1 hr').resolve_left List.not_mem_nil
    cases hv
    obtain rfl : j = 1 := (show j = 1 - 0 from me).trans (sub_zero 1)
    change ((Y.ex rq).stAt Y.T.1 1 1).mine[((Y.ex rq).stAt Y.T.1 1 0).theirs.length]? = _ at last
    rw [show (Y.ex rq).stAt Y.T.1 1 1 = _ from Ex.stAt_sender _ _ 1, show (Y.ex rq).stAt Y.T.1 1 0 = _ from Ex.stAt_receiver _ _ 1,
      Ex.tr_succ] at last
    obtain rfl : (Y.ex rq).body Y.T.1 1 = b := Option.some.inj ((List.getElem?_concat_length ..).symm.trans last)
    exact ne (unwrap_changed ok (by omega) (view ▸ hb))
  have lt : 0 < u.1.1.runs.length := (List.getElem?_eq_some_iff.1 hr).1
  have runs : u'.1.1.runs = u.1.1.runs.set 0 { (Y.ex rq).runs Y.T.1 (some (Y.gs rq)) 1 0 with st := st, done := d } := by
    split at s
    · exact s.1.runs.trans (Y.delivery_runs' ..)
    · exact s.1.runs
  refine leaves_mono (P := fun r => ∃ a, r.1.1 = .ok a ∧ r.1.2.notes.forged = false ∧ Off r.2) ?_
    fun _ ⟨_, _, f, o⟩ => ⟨f, fun _ _ => o⟩
  change Passes Y _ B u fun _ B u => B.notes.forged = false ∧ Off u
  unfold Batch.exchange
  refine .get ?_
  simp only [(h.stage 0 fun x => by omega).1]
  exact .step (semA_enter ..) (.bind (.try (.ask e (.step (semA_given_some ..) (passes_after (D := []) hp old
    ((congrArg (·[_]?) runs).trans (List.getElem?_set_self lt)) (Ex.run_request ..) rfl
      fun _ _ _ o _ f _ _ _ => .step (semA_note ..) (.ret ⟨f.trans h.calm, o off⟩))))))

/-! ## Moves -/

/-- Each run of the network against the byte game's parties meets Φ. -/
def Goes (Y : Scene) (p : Net α) (B : Books) (u : U) (Φ : α → Books → U → Prop) : Prop := Leaves (fun r => Φ r.1.1 r.1.2 r.2)
  ((p.serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u)
theorem Goes.move {m : Move} {f : m.Reply → Net α} {Φ}
    (h : Leaves (fun r => Goes Y (f r.1.1) r.1.2 r.2 Φ) (Y.above m B u)) : Goes Y (play' m >>= f) B u Φ := by
  rw [Goes, serve_seq, play', serve_call, serve_seq, leaves_bind]; exact h
variable (alive : Alive Y.K) (idle : Y.c.active = false)
include alive idle in
theorem leaves_play' {p len} {prog : Act α} {Φ : Option (Except (Option nunatak.Abort) α) → Books → U → Prop} (l : len < 2 ^ 30)
    (h : Leaves (fun r => Φ (some r.1.1) r.1.2 r.2) (semA Y prog B u)) :
    Leaves (fun r => Φ r.1.1 r.1.2 r.2) ((play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u) := by
  rw [serve_play, if_pos ⟨l, alive, fun x => by rw [idle] at x; cases x.1⟩, leaves_map]; exact h
theorem leaves_spare' {x : α × Books} {P : (α × Books) × U → Prop} (h : P (x, u)) : Leaves P ((spare B x).serve Y.host u) := by
  unfold spare; split
  · exact fun _ => h
  · exact h
include alive idle in
theorem leaves_said {p len} {prog : Act Bytes} {Ψ : Code.Said Bytes → Books → U → Prop} (l : len < 2 ^ 30)
    (h : Passes Y prog B u fun a B u => Ψ (some (.ok a)) B u) :
    Leaves (fun r => Ψ r.1.1 r.1.2 r.2) ((shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u) := by
  rw [serve_map, leaves_map]
  exact leaves_play' alive idle (Φ := fun a B u => Ψ (shown (a, B)).1 B u) l
    (leaves_mono h fun ⟨⟨_, _⟩, _⟩ ⟨_, e, h⟩ => by subst e; exact h)
include alive idle in
theorem leaves_drawn {p len} {prog : Act Bytes} {Ψ : Code.Said Bytes → Books → U → Prop} (l : len < 2 ^ 30)
    (h : Passes Y prog B u fun a B u => Ψ (some (.ok a)) B u) : Leaves (fun r => Ψ r.1.1 r.1.2 r.2)
      ((shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog >>= spare B).serve Y.host u) := by
  rw [serve_seq, leaves_bind]
  exact leaves_mono (leaves_said alive idle l h) fun _ h => leaves_spare' h
include alive idle in
theorem Goes.hidden {p len} {prog : Act β} {f : Option (Option β) → Net α} {Φ} (l : len < 2 ^ 30)
    (h : Leaves (fun r => Goes Y (f (some r.1.1.toOption)) r.1.2 r.2 Φ) (semA Y prog B u)) :
    Leaves (fun r => Goes Y (f r.1.1) r.1.2 r.2 Φ) ((hide <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u) := by
  rw [serve_map, leaves_map]
  exact leaves_play' alive idle (Φ := fun a B u => Goes Y (f (hide (a, B)).1) B u Φ) l h
theorem Passes.shown {prog : Act β} {f : Option (Option β) → Net α} {Φ}
    (h : Passes Y prog B u fun a B u => Goes Y (f (some (some a))) B u Φ) :
    Leaves (fun r => Goes Y (f (some r.1.1.toOption)) r.1.2 r.2 Φ) (semA Y prog B u) :=
  leaves_mono h fun ⟨⟨_, _⟩, _⟩ ⟨_, e, h⟩ => by subst e; exact h
include alive idle in
theorem Goes.exchange {p x} {f : Option (Option (Option Bytes)) → Net α} {Φ} (l : x.length < 2 ^ 30)
    (h : Leaves (fun r => Goes Y (f (some r.1.1.toOption)) r.1.2 r.2 Φ) (semA Y (Batch.exchange p x) B u)) :
    Goes Y (play' (.exchange p (slice x)) >>= f) B u Φ :=
  .move (Goes.hidden alive idle (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
section
variable {Φ : α → Books → U → Prop} {p : Party} {x : Bytes} (l : x.length < 2 ^ 30)
include alive idle l
theorem Goes.takes {f : Option (Option (Option Bytes)) → Net α}
    (h : Passes Y (Batch.exchange p x) B u fun a B u => Goes Y (f (some (some a))) B u Φ) :
    Goes Y (play' (.exchange p (slice x)) >>= f) B u Φ := .exchange alive idle l h.shown
theorem Goes.dealt {f : Option (Option Bytes) → Net α} (h : Passes Y (Batch.dealt p x) B u fun a B u => Goes Y (f (some (some a))) B u Φ) :
    Goes Y (play' (.dealt p (slice x)) >>= f) B u Φ :=
  .move (Goes.hidden (f := f) alive idle (slice_spec l).2 (by rw [(slice_spec l).1]; exact h.shown))
variable {f : Code.Said Bytes → Net α}
theorem Goes.join {roles} (h : Passes Y (Batch.join p roles x) B u fun a B u => Goes Y (f (some (.ok a))) B u Φ) :
    Goes Y (play' (.join p roles (slice x)) >>= f) B u Φ :=
  .move (leaves_drawn (Ψ := fun a B u => Goes Y (f a) B u Φ) alive idle (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
theorem Goes.ask (h : Passes Y (Batch.ask Y.tr p x) B u fun a B u => Goes Y (f (some (.ok a))) B u Φ) :
    Goes Y (play' (.ask p (slice x)) >>= f) B u Φ :=
  .move (leaves_said (Ψ := fun a B u => Goes Y (f a) B u Φ) alive idle (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
theorem Goes.deal {roles} (h : Passes Y (Batch.deal Y.tr p roles x) B u fun a B u => Goes Y (f (some (.ok a))) B u Φ) :
    Goes Y (play' (.deal p roles (slice x)) >>= f) B u Φ :=
  .move (leaves_said (Ψ := fun a B u => Goes Y (f a) B u Φ) alive idle (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
omit l in
theorem Goes.begin (l : plan.old.val = []) (h : Passes Y (Batch.begin p plan) B u fun a B u => Goes Y (f (some (.ok a))) B u Φ) :
    Goes Y (play' (.begin p plan) >>= f) B u Φ := .move (leaves_drawn (Ψ := fun a B u => Goes Y (f a) B u Φ) alive idle (by rw [l]; norm_num) h)
end
include hp ok old alive idle in
theorem goes_turns (n : ℕ) : ∀ k B u, k ≤ (Y.ex rq).T + 11 → (Y.ex rq).T + 11 < k + n → Mid Y plan rq k B u →
    Goes Y (turns n (signer rq (who (k + 1))) (signer rq (who k)) (Y.wire rq k)) B u fun a B u => a = true ∧ Over Y plan rq B u := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro k B u hk hn h
    refine .takes alive idle ((Y.wire_length ok k).2.trans_lt (by norm_num))
      (.mono (passes_running hp ok old hk h) fun a B u x => ?_)
    unfold Next at x
    split at x
    · rw [x.1, show who k = who (k + 1 + 1) from (sub_sub_cancel 1 _).symm]
      exact ih (k + 1) B u (by omega) (by omega) x.2
    · rw [x.1]; exact ⟨rfl, x.2⟩
theorem planBytes_length {m : Plan} (ok : m.Ok) (old : m.old = []) : (planBytes m).length ≤ 68 := by
  have := ok.2.2.1
  simp [planBytes, old, cap] at this ⊢; omega
theorem tr_length : Y.tr.length = 64 := by simp [Scene.tr, trOf, Fips204.Xof.h]
include hp ok old alive idle in
theorem goes_asking {next : Bytes → Net Bool} {Φ} (a : Joined' Y plan rq B u) (h : ∀ B u, Dealt' Y plan rq B u →
      Goes Y (next (le 4 (partTwo Y rq).length ++ partTwo Y rq ++ Y.wire rq 0)) B u Φ) :
    Goes Y (requesting plan rq.plan.roles next (answer' Y rq)) B u Φ := by
  have lp := planBytes_length ok old
  refine .ask alive idle (by rw [answer', List.length_append, b32Bytes_length, b32Bytes_length]; omega) (.mono (passes_ask old a) ?_)
  rintro _ B u ⟨rfl, a⟩
  refine .deal alive idle (by
    simp only [tagged, requestBytes, List.length_append, b32Bytes_length, tr_length, show (lab "request").length = 15 from rfl]
    omega) (.mono (passes_deal hp ok old (not_at' idle _) a) ?_)
  rintro _ B u ⟨rfl, a⟩
  have l := twoLen_lt ok
  refine .dealt alive idle (by simp only [List.length_append, le_length, partOne_length, partTwo_length]; omega)
    (.mono (passes_dealt hp ok old a) ?_)
  rintro _ B u ⟨rfl, a⟩
  exact h B u a
theorem calm_first (p) : Calm' noBooks p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem clean_first (rq) : Clean Y rq [] firstU := ⟨⟨rfl, nofun, rfl, nofun, .inl ⟨rfl, rfl⟩, fun _ => nofun⟩, id⟩
include alive idle in
theorem goes_opening {m : Plan} (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = []) {next : Bytes → Net Bool} {Φ}
    (h : ∀ rq B u, rq.plan = m → Joined' Y plan rq B u → Goes Y (requesting plan m.roles next (answer' Y rq)) B u Φ) :
    Goes Y (opening plan m.roles next) noBooks firstU Φ := by
  have lp := planBytes_length ok old
  refine .begin alive idle (no_old hp old)
    (.mono (passes_begin hp ok old (fun a _ => not_at' idle _ a) (fun _ => rfl) rfl calm_first rfl clean_first) ?_)
  rintro _ B u ⟨n₁, rfl, s₁, s₂, n, c, z, w⟩
  obtain ⟨B', F, e, j⟩ := join_eq hp ok old (fun a _ => not_at' idle _ a) s₁ s₂ n c z w
  refine .join alive idle (by rw [List.length_append, b32Bytes_length]; omega) ?_
  rw [Passes, e]
  exact fun n₂ => ⟨_, rfl, h _ _ _ rfl (j n₂)⟩
include hp ok old alive idle in
theorem goes_first {f : Option (Option (Option Bytes)) → Net α} {Φ} (a : Dealt' Y plan rq B u)
    (h : ∀ B u, Mid Y plan rq 1 B u → Goes Y (f (some (some (some (Y.wire rq 1))))) B u Φ) :
    Goes Y (play' (.exchange (rq.plan.roles 2) (slice (le 4 (partTwo Y rq).length ++ partTwo Y rq ++ Y.wire rq 0))) >>= f) B u Φ := by
  have l := twoLen_lt ok
  have w := (Y.wire_length ok 0).2
  refine .takes alive idle (by simp only [List.length_append, le_length, partTwo_length]; omega)
    (.mono (passes_joined hp ok old a) fun a B u x => ?_)
  rw [Next, if_pos (Nat.zero_le _)] at x
  rw [x.1]; exact h B u x.2

/-! ## The claims -/

include hp ok old alive idle in
theorem goes_rest (a : Joined' Y plan rq B u) : Goes Y (requesting plan rq.plan.roles (turns 43 (rq.plan.roles 2) (rq.plan.roles 1))
    (answer' Y rq)) B u fun a B u => a = true ∧ Over Y plan rq B u := by
  have T := (Y.ex rq).T_cases
  exact goes_asking hp ok old alive idle a fun B u a => goes_first hp ok old alive idle a fun B u h =>
    goes_turns hp ok old alive idle 42 1 B u (by omega) (by omega) h
variable {m : Plan}
include alive idle in
theorem goes_inTurn (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = []) : Goes Y (inTurn plan m.roles) noBooks firstU
    fun a B u => a = true ∧ ∃ rq, rq.plan = m ∧ Over Y plan rq B u := by
  refine goes_opening alive idle hp ok old ?_
  rintro rq B u rfl a
  exact leaves_mono (goes_rest hp ok old alive idle a) fun _ x => ⟨x.1, rq, rfl, x.2⟩
include alive idle in
theorem goes_bending {bend : Bytes → Bytes} (hb : Bends bend) (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = []) :
    Goes Y (bending bend plan m.roles) noBooks firstU fun a B u => (a = false → Off u) ∧ B.notes.forged = false := by
  refine goes_opening alive idle hp ok old ?_
  rintro rq B u rfl a
  have b := hb (Y.wire rq 1) (Y.wire_length ok 1).2
  refine goes_asking hp ok old alive idle a fun B u a => goes_first hp ok old alive idle a fun B u h =>
    .exchange alive idle b.1 (leaves_mono (refuses_changed hp ok old (not_at' idle _) h b.2) ?_)
  rintro ⟨⟨_ | a, B⟩, u⟩ ⟨f, o⟩
  · exact ⟨nofun, f⟩
  · exact ⟨fun _ => o a rfl, f⟩
theorem goes_dead {next : Bytes → Net Bool} {roles} (dead : ¬ Alive Y.K) :
    Goes Y (opening plan roles next) noBooks u fun a B _ => a = false ∧ B.notes.forged = false := by
  refine .move ?_
  change Leaves _ ((shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) _ _ noBooks _ >>= spare noBooks).serve Y.host u)
  rw [serve_seq, serve_map, serve_play, if_neg fun x => dead x.2.1, map_pure, pure_bind]
  exact leaves_spare' ⟨rfl, rfl⟩
/-- What holds of each run of the network on the tables. -/
theorem leaves_tableRun (h : Coded) (C : Outside) (T : Tables) (p : Party) (named keys) (net : Net Bool)
    {Φ : Prop → Bool → Prop → Prop → Prop} (H : ∀ Y : Scene, Y.c.active = false →
      Goes Y net noBooks firstU fun a B u => Φ (Alive Y.K) a (B.notes.forged = true) (Off u)) :
    Leaves (fun r => Φ r.1.1 r.1.2 r.2.1 r.2.2) (tableRun C T ⟨p, false⟩ h (network named keys net)) := by
  simp only [tableRun, wireRun, network, leaves_bind, via_pure, pure_bind, serve_map, leaves_map]
  intro k rho s
  have := H ⟨C, T, ⟨p, false⟩, Code.keysOf ⟨p, false⟩ (fun _ => [])
    (rho, Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))) s named, k, keys, h⟩ rfl
  exact this
variable {o : Move → Bool}
theorem turns_calls {w : ℕ} (hw : ∀ p x, (o (.exchange p x)).toNat ≤ w) (n : ℕ) : ∀ p q x, (turns n p q x).Calls o (w * n) := by
  induction n with
  | zero => exact fun _ _ _ => trivial
  | succ n ih =>
    refine fun p q x => Prog.Calls.bind_le (b := w * n) ((Prog.Calls.call _).mono (hw ..)) (fun r => ?_) (by ring_nf; omega)
    rcases r with _ | _ | _ | y
    exacts [trivial, trivial, trivial, ih ..]
theorem opening_calls {roles} {next : Bytes → Net Bool} {n a b : ℕ} (h : ∀ x, (next x).Calls o n)
    (ha : (∀ p x, (o (.begin p x)).toNat ≤ a) ∧ ∀ p r x, (o (.join p r x)).toNat ≤ a)
    (hb : (∀ p x, (o (.ask p x)).toNat ≤ b) ∧ (∀ p r x, (o (.deal p r x)).toNat ≤ b) ∧ ∀ p x, (o (.dealt p x)).toNat ≤ b) :
    (opening plan roles next).Calls o (a + (a + (b + (b + (b + n))))) := by
  refine .bind ((Prog.Calls.call _).mono (ha.1 ..)) fun r => ?_
  rcases r with _ | _ | _; exact trivial; exact trivial
  refine .bind ((Prog.Calls.call _).mono (ha.2 ..)) fun r => ?_
  rcases r with _ | _ | _; exact trivial; exact trivial
  refine .bind ((Prog.Calls.call _).mono (hb.1 ..)) fun r => ?_
  rcases r with _ | _ | _; exact trivial; exact trivial
  refine .bind ((Prog.Calls.call _).mono (hb.2.1 ..)) fun r => ?_
  rcases r with _ | _ | _; exact trivial; exact trivial
  refine .bind ((Prog.Calls.call _).mono (hb.2.2 ..)) fun r => ?_
  rcases r with _ | _ | _; exact trivial; exact trivial
  exact h _
section
variable {roles : Roles} {a b : ℕ} (ha : (∀ p x, (o (.begin p x)).toNat ≤ a) ∧ ∀ p r x, (o (.join p r x)).toNat ≤ a)
  (hb : (∀ p x, (o (.ask p x)).toNat ≤ b) ∧ (∀ p r x, (o (.deal p r x)).toNat ≤ b) ∧ ∀ p x, (o (.dealt p x)).toNat ≤ b)
  (hw : ∀ p x, (o (.exchange p x)).toNat ≤ b)
include ha hb hw
theorem inTurn_calls : (inTurn plan roles).Calls o (2 * a + 46 * b) :=
  (opening_calls (n := b * 43) (fun _ => turns_calls hw 43 ..) ha hb).mono (by omega)
theorem bending_calls {bend} : (bending bend plan roles).Calls o (2 * a + 5 * b) :=
  (opening_calls (n := b + (b + 0)) (fun _ => by
    refine .bind ((Prog.Calls.call _).mono (hw ..)) fun r => ?_
    rcases r with _ | _ | _ | y; exact trivial; exact trivial; exact trivial
    refine .bind ((Prog.Calls.call _).mono (hw ..)) fun r => ?_
    rcases r with _ | _ | _ <;> exact trivial) ha hb).mono (by omega)
end
theorem short_of {named keys} {net : Net Bool} {n : ℕ} (h : net.Calls Move.calls n) (l : n ≤ 2 ^ 20 - 1) :
    (network named keys net).Short := fun _ => (h.mono l).map
/-- An event that only a loss allows has at most the chance of a loss. -/
theorem pr_lost {p : world.Prog (β × Prop × Prop)} {E : β → Prop} (h : Leaves (fun r => (E r.1 → r.2.2) ∧ ¬ r.2.1) p) :
    world.Pr ((fun r => E r.1 ∨ r.2.2) <$> p) + world.Pr ((·.2.1) <$> p) ≤ world.Pr ((·.2.2) <$> p) := by
  rw [Code.pr_zero (leaves_mono h fun _ x => x.2), add_zero]
  refine Env.pr_mono_map _ _ fun a ha x => ?_
  obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  exact x.elim (lawWith_leaves h _ r hr).1 id
theorem refuses_of (S : Simulates) : Refuses := by
  intro W h C T p plan m named keys bend hp ok old hb A
  have short : A.Short := short_of (net := bending bend plan m.roles)
    (bending_calls (a := 1) (b := 1) (by simp [Move.calls]) (by simp [Move.calls]) (by simp [Move.calls])) (by norm_num)
  refine le_trans ((S W h C T ⟨p, false⟩ _ A short).2 fun r => r.1 ∧ r.2 = false)
    (pr_lost (E := fun r : Prop × Bool => r.1 ∧ r.2 = false) ?_)
  refine leaves_tableRun h C T p named keys (bending bend plan m.roles) (Φ := fun a b f o => (a ∧ b = false → o) ∧ ¬ f) fun Y idle => ?_
  by_cases alive : Alive Y.K
  · exact leaves_mono (goes_bending alive idle hb hp ok old) fun _ x => ⟨fun y => x.1 y.2, by simp [x.2]⟩
  · exact leaves_mono (goes_dead alive) fun _ x => ⟨fun y => absurd y.1 alive, by simp [x.2]⟩

end Refine.Nunatak.Whole
