import Graupel.Turns.Whole.Proof.MirLastTests
import Graupel.Turns.Whole.Proof.MirRight
open Common.Hop Graupel.Proof
/-! Graupel with tokens: a message that the record holds as finished counts as signed, unless a member was barred. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under host_on)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
open Graupel.Mirror (yields_then yields_loop fixed_inl)
open Graupel.Proof.Two.Whole.Wide.Tokens (Watched Tracks waveOf Last SigningRun)

/-! ## Approvals -/
/-- The event barred, for the list μ of messages with their digests. -/
def Barred (w : Log (scheme F Z)) (μ : List (Bytes × Bytes)) : Prop :=
  ∃ c run cmd S msg rid I view A masked gates o x earlier, asked cmd = some (S, msg, rid, I) ∧
    .step c run (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events ∧
    .step c run (.inr (Input.openers o)) (Output.valueShares x) [] :: earlier <:+ w.events ∧ ∃ j ∈ S \ A, ¬ w.Corrupt j ∧
    ∀ m d, (msg, d) ∈ μ → (m, d) ∈ μ →
      ¬ Approved F Z ⟨w.pub, earlier⟩ rid j ⟨holding Z.toSizes w.pub.pk, S, m, .opening rid I⟩
/-- If no member was barred, each honest approver of a run that passed its openers approved a message with the same μ. -/
theorem approved_of {w : Log (scheme F Z)} {μ : Bytes → Bytes} (free : ¬ Barred w ((named F Z w).map fun m => (m, μ m)))
    {c run cmd S msg rid I view A masked gates o x} (ask : asked cmd = some (S, msg, rid, I))
    (first : .step c run (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events)
    (second : .step c run (.inr (Input.openers o)) (Output.valueShares x) [] ∈ w.events) {j} (mem : j ∈ S \ A)
    (hon : ¬ w.Corrupt j) : ∃ m ∈ named F Z w, μ m = μ msg ∧
      Approved F Z w rid j ⟨holding Z.toSizes w.pub.pk, S, m, .opening rid I⟩ := by
  obtain ⟨later, earlier, e⟩ := List.append_of_mem second
  by_contra no
  refine free ⟨c, run, cmd, S, msg, rid, I, view, A, masked, gates, o, x, earlier, ask, first, ⟨later, e.symm⟩, j, mem, hon,
    fun m d a b ⟨r, aux, y, u, v, z⟩ => no ?_⟩
  obtain ⟨_, -, a⟩ := List.mem_map.1 a
  obtain ⟨_, named, same⟩ := List.mem_map.1 b
  cases a; obtain ⟨rfl, same'⟩ := Prod.mk.inj same
  exact ⟨_, named, same', r, aux, y, u, v, e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ z)⟩

variable (F) in
/-- The view on which a signing run opens its commitments. -/
def viewOf (w : SigningRun) : Digest := F.hash (.inr (.request (F.hash (.inl (.bodies w.rid w.reply))) w.tries w.signers w.mu))
namespace Ground
/-- The lock d stands for steps R1, R2 and R3 of one run in the log. -/
def Shown (G : Ground F Z C) (events : List (Event (scheme F Z))) (d : Party × Last) : Prop := ∃ run cmd msg k k' z z',
  Event.step (S := scheme F Z) d.1 run (.inl cmd) (Output.openers (viewOf F d.2.1) d.2.1.task.set k k') [] ∈ events ∧
  input Z (G.secrets d.1) (.inl cmd) = some (.opening d.2.1.signers d.2.1.rid d.2.1.tries msg) ∧ Z.Takes d.2.1.signers ∧
  G.mu msg = d.2.1.mu ∧
  Event.step (S := scheme F Z) d.1 run (.inr (Input.openers d.2.2.1)) (Output.valueShares z) [] ∈ events ∧
  Event.step (S := scheme F Z) d.1 run (.inr (Input.values d.2.2.2.1)) (Output.locks z') [] ∈ events
structure Late (G : Ground F Z C) (c : Config (scheme F Z)) (l : Seen E) (H : Holding F Z) (s : Watched)
    (w : Under E Z C) : Prop where
  (rel : G.Rel c l H w) (began : Began (shakeAt G.cells) c l) (tracks : Tracks G.low.R G.low.N G.mu s w.mem)
  shown : ∀ d ∈ s.closed, G.Shown c.log.events d
variable {G : Ground F Z C} {c : Config (scheme F Z)} {l : Seen E} {H H' : Holding F Z} {s : Watched} {w : Under E Z C}
theorem Shown.mono {a b d} (h : G.Shown a d) (sub : a ⊆ b) : G.Shown b d :=
  let ⟨run, cmd, msg, k, k', z, z', u, v, v', v'', x, y⟩ := h; ⟨run, cmd, msg, k, k', z, z', sub u, v, v', v'', sub x, sub y⟩
theorem Late.added (h : G.Late c l H s w) (apart : Apart F l) (sub : H.log.events ⊆ H'.log.events) {d} (a : Added H H' s d) :
    G.Shown H'.log.events d := by
  obtain ⟨i, run, v', z, t, rid, v, live, a, e, hon, told, alive, lv, ev, wv, rfl⟩ := a
  rw [h.rel.log] at hon sub
  obtain ⟨bare, m⟩ := h.rel.members i fun m => hon ((h.rel.corrupt i).2 m)
  rw [bare] at told alive
  replace told : (State.run (c.state i) run).bare = .told t rid v live := told
  obtain ⟨live₀, was, rfl⟩ : ∃ y, State.run (c.state i) run = .told t rid v y ∧
      live = fun a => (y a).map fun v => (v.1.shown, v.2) := by
    cases q : State.run (c.state i) run <;> rw [q] at told <;> cases told
    exact ⟨_, rfl, rfl⟩
  rcases m with m | m
  swap; · cases (m.2.2.2.1 run).symm.trans was
  have tie := m.runs run
  rw [was] at tie
  obtain q | ⟨-, W, o, waved, view, listed, tries⟩ := tie
  · obtain ⟨_, _, _, _, u⟩ := alive
    cases (congrArg (Option.map Batch.bare) q).symm.trans u
  obtain ⟨y, hy⟩ : ∃ y, live₀ a = some y := by cases q : live₀ a; exacts [by simp [q] at lv, ⟨_, rfl⟩]
  have try' := (tries a y hy).1
  cases wv.symm.trans (h.tracks.wave _ _ _ W (by rw [try']; rfl)).1
  rw [h.tracks.seeds _ _ o (by rw [try']; rfl)]
  obtain ⟨v₁, o', z', ⟨cmd, S, I, msg, v₀, k, k', first, ask, takes, hv₁, seen⟩, second, hv, seen'⟩ := h.began.told _ _ _ _ _ _ was
  rw [m.secrets] at ask hv₁ seen
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (Sum.inl.inj (apart _ seen' _ listed (hv.symm.trans view)))
  obtain ⟨-, rfl, rfl, mu⟩ := Named.request.inj (Sum.inr.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm))
  have task : W.task.set = t.signers := congrArg Wide.Tokens.Task.set waved.2.1.task
  refine ⟨run, cmd, msg, k, k', z', z, sub ?_, waved.2.1.2.1 ▸ ask, takes, mu, sub second, ev⟩
  exact task ▸ first
theorem Late.unfinished (h : G.Late c l H s w) (apart : Apart F l) {f : Forgery types}
    (origin : f.origin = holding Z.toSizes G.table.pk) (new : Unsigned F Z .answered c.log f)
    (free : ¬ Barred c.log ((named F Z c.log).map fun m => (m, G.mu m)))
    (strict : G.mu f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map G.mu) : ¬ s.Finished G.low.R (G.mu f.msg) := by
  rintro ⟨e, m, mu, d, md, rid, mem, all⟩
  have only {msg} (m : msg ∈ named F Z c.log) (u : G.mu msg = G.mu f.msg) : msg = f.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filter.2 ⟨m, decide_eq_true ne⟩, u⟩)
  rw [h.tracks.opened] at m
  obtain ⟨⟨j, W⟩, hj, rfl⟩ := List.mem_map.1 m
  obtain ⟨t, cmd, msg, run, o, k, ev, ask, mu', b, -⟩ := h.rel.logged _ hj
  obtain rfl := only (named_asked ev ask) (mu'.symm.trans mu)
  obtain ⟨value, W', m', wave, mem'⟩ := h.tracks.closed d md
  obtain ⟨t', -, -, -, -, -, -, -, -, b', -⟩ := h.rel.logged _ m'
  have task : W.task = d.2.1.task := by
    rw [wave] at rid ⊢
    exact congrArg Wide.Tokens.Fixed.task (b.inj apart ((show W'.rid (links F Z C) = W.rid (links F Z C) from rid) ▸ b'))
  have mine := h.shown _ (all j (task ▸ h.tracks.logged _ hj))
  have own : d.2.1.mu = G.mu f.msg := by
    obtain ⟨_, _, msg', _, _, _, _, u, v, -, v', -⟩ := mine
    obtain ⟨_, e, v, -⟩ := input_opening v
    cases e
    rw [show d.2.1.rid = W.rid (links F Z C) from rid] at v
    rw [← v', h.began.once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev ask u v _ mem (wave ▸ mem')]
  let r : Request types := ⟨holding Z.toSizes G.table.pk, d.2.1.signers, f.msg, .opening d.2.1.rid d.2.1.tries⟩
  let y : Crew.Inputs := (viewOf F d.2.1, d.2.1.task.set, d.2.2.1, d.2.2.2.1)
  have member {i} (a : G.Shown c.log.events (i, d.2)) : Finished F Z c.log d.2.1.rid y r.signers r.msg i ∧
      (i ∈ r.signers → Approved F Z c.log d.2.1.rid i r) := by
    obtain ⟨run, _, msg, k, k', z, z', u, v, -, v', x, y⟩ := a
    obtain ⟨cmd, e, v, sign⟩ := input_opening v
    cases e
    obtain rfl := only (named_asked u v) (v'.trans own)
    exact ⟨⟨run, _, _, k, k', z, z', v, u, x, y⟩, fun m => ⟨run, _, .openers .., nofun, .inl ⟨_, rfl⟩, sign m ▸ u⟩⟩
  have shown (i) (a : i ∈ d.2.1.task.set) (b : i ∉ C) := h.shown _ (all i (mem_sdiff.2 ⟨a, b⟩))
  have answered : Answered F Z c.log d.2.1.rid y r.signers r.msg := ⟨⟨_, value⟩, ⟨j, (member mine).1⟩,
    fun i a b => (member (shown i a (mt (h.rel.corrupt i).2 b))).1⟩
  have approved (i) (a : i ∈ r.signers) (b : i ∉ C) : Approved F Z c.log d.2.1.rid i r := by
    by_cases u : i ∈ d.2.1.task.set
    · exact (member (shown i u b)).2 a
    obtain ⟨run, cmd, I, k, k', z, -, v, first, second, -⟩ := (member mine).1
    obtain ⟨m, named, same, yes⟩ := approved_of free v first second (mem_sdiff.2 ⟨a, u⟩) (mt (h.rel.corrupt i).1 b)
    obtain rfl := only named same
    rw [h.rel.pub] at yes
    exact yes
  have did (i) (a : i ∈ r.signers) (b : (model F Z).Honest c.log f.origin i) := And.intro (approved i a (h.rel.honest b)) answered
  obtain ⟨_, _, _, _, _, _, _, -, -, takes, -⟩ := mine
  exact new d.2.1.rid y f.origin .first ⟨r, ⟨origin.symm, rfl⟩, enough_of origin takes did, did, nofun⟩

/-! ## The last step -/
def Wins (G : Ground F Z C) (c : Config (scheme F Z)) (l : Seen E) (f : Forgery types) : Prop :=
  let μ := muOf (hashOf G.low.top) c.log.pub.pk
  ((((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ Common.weight f.sig.h ≤ 55) ∧
    (model F Z).Protects c.log (strictAt 4) f.origin) ∧ Unsigned F Z .answered c.log f) ∧
    ¬ Barred c.log ((named F Z c.log).map fun m => (m, μ m))) ∧
  Apart F l ∧ μ f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map μ
set_option maxHeartbeats 400000 in
theorem left_fin (f : Forgery types) : G.leftGame.fin f (c, l) = PMF.pure (decide (G.Wins c l f)) true := by
  have ora {δ : Type} (y) : Yields (fixed G.ora : Prog _ _ δ → _) (call (Sum.inl (Graupel.Oracle.H y))) (hashOf G.low.top y) :=
    fun _ => rfl
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Sum.inl (Graupel.Oracle.H y))))
    (hashOf G.low.top y) := fun _ => rfl
  have test : fixed G.cells ((clean F Z f c).via fun z => call (Sum.inl z)) = .pure
      ((((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ Common.weight f.sig.h ≤ 55) ∧
        (model F Z).Protects c.log (strictAt 4) f.origin) ∧ Unsigned F Z .answered c.log f) ∧
        ¬ Barred c.log ((named F Z c.log).map fun m => (m, muOf (hashOf G.low.top) c.log.pub.pk m))) :=
    (fixed_inl ..).trans (Yields.fixed (((yields_then (yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _) _).map _).bind
      ((yields_then (yields_loop (fun _ => (Sign.yields_digest ora _ _).map _) _ []) _).map _)))
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed (((Yields.of_fixed test).map _).bind
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _)))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
/-- A forgery that wins the ideal game passes the record and wins the game below. -/
theorem late_last (d : G.Dealt) (h : G.Late c l H s w) (f : Forgery types) :
    G.leftGame.fin f (c, l) ≤ G.rightLate.fin f (H, (G.pk, s), G.low.up w) := by
  rw [left_fin]
  by_cases win : G.Wins c l f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, free⟩, apart, strict⟩ := win
  have origin := h.rel.origin prot
  rw [h.rel.pub] at strict free
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ?_))
  rw [if_pos light]
  refine (gives_mu G.pk f.msg _ _ _ _).trans ((val_pure ..).trans ?_)
  refine (congrArg (G.low.beneath.fin · _) (if_neg (h.unfinished apart origin new free strict))).trans ((G.low.fin_eq w _
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig)) [] = true :=
    decide_eq_true ⟨valid, List.not_mem_nil⟩
  rw [yes]
  simp
end Ground
end Graupel.Turns.Whole.Mirror
