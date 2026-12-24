import Graupel.Proof.TwoUpFitSum
import Graupel.Turns.Whole.Proof.Pass.MirrorRight
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel with tokens: a message that passed below counts as signed above, unless a member was barred -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Does onLeft)
open Graupel.Mirror (Makes yields_then yields_loop fixed_inl)
open Graupel.Turns.Whole.Pass (Closing Entry closings entries freed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type}

namespace Ground
variable (G : Ground F Z C)
/-- The input of the pad of a lock. -/
def padOf (d : Closing (setup E Z C)) : Context := let n := (d.lock G.low.T).name (links F Z C); ⟨n.2.1, n.2.2.1, n.2.2.2⟩
/-- The lock d stands for steps R1, R2 and R3 of one run of an honest member in the log. If its ciphertexts hold the
reported value and an accepting bit, the record k lists it. -/
def Entered (events : List (Event (scheme F Z))) (k : List Entry) (d : Closing (setup E Z C)) : Prop :=
  Z.Takes d.W.signers ∧ (d.ls d.a.i).isSome ∧ d.a.party ∈ d.W.task.set \ C ∧ ∃ run cmd msg o o' z z',
    Event.step (S := scheme F Z) d.a.party run (.inl cmd)
      (Output.openers ((links F Z C).hash (d.W.requestIn (links F Z C))) d.W.task.set o o') [] ∈ events ∧
    input Z (G.secrets d.a.party) (.inl cmd) = some (.opening d.W.signers (d.W.rid (links F Z C)) d.W.tries msg) ∧
    G.mu msg = d.W.mu ∧ Event.step (S := scheme F Z) d.a.party run (.inr (Input.openers d.r)) (Output.valueShares z) [] ∈ events ∧
    Event.step (S := scheme F Z) d.a.party run (.inr (Input.values d.ls)) (Output.locks z') [] ∈ events ∧
    (d.Holds G.keys G.low.T → (d.a.party, run, G.padOf d) ∈ k)
/-- All parties hold the dealer's shares of the opening key. -/
def TrueShares (c : Config (scheme F Z)) : Prop := ∃ a, ∀ j, (State.secrets (c.state j)).id = j ∧
  (State.secrets (c.state j)).share = (setup E Z C).share ((setup E Z C).whole G.keys) a j
structure Freeing (c : Config (scheme F Z)) (l : Seen E) (k : List Entry) (H : Holding F Z) (cl : Closings E Z C)
    (w : Under E Z C) : Prop where
  (rel : G.Rel c l H w) (began : Began (shakeAt G.cells) c l) (shares : G.TrueShares c)
  entered : ∀ d ∈ cl, G.Entered c.log.events k d
variable {G} {c : Config (scheme F Z)} {l : Seen E} {k k' : List Entry} {H H' : Holding F Z} {cl : Closings E Z C}
  {w : Under E Z C}
theorem Entered.mono {a b d} (h : G.Entered a k d) (sub : a ⊆ b) (sub' : k ⊆ k') : G.Entered b k' d :=
  let ⟨p, q, q', run, cmd, msg, o, o', z, z', u, v, v', x, y, e⟩ := h
  ⟨p, q, q', run, cmd, msg, o, o', z, z', sub u, v, v', sub x, sub y, fun t => sub' (e t)⟩
theorem TrueShares.phase (h : G.TrueShares c) (fits : (setup E Z C).Fits) {t : Task} (takes : Takes Z t) (ct) :
    ∑ j ∈ t.signers, phaseShare (State.secrets (c.state j)) t.signers ct = (setup E Z C).phase G.keys ct := by
  obtain ⟨a, e⟩ := h
  refine (sum_congr rfl fun j _ => ?_).trans (Two.Up.Setup.Fits.phase fits ⟨takes.2.2, takes.1⟩ G.keys a ct)
  rw [phaseShare, (e j).1, (e j).2]; rfl
theorem Freeing.added (h : G.Freeing c l k H cl w) (fits : (setup E Z C).Fits) (apart : Apart F l)
    (sub : H.log.events ⊆ H'.log.events) {x r d} (a : Closes H H' w.mem x r d) :
    G.Entered H'.log.events (entries F Z c x r ++ k) d := by
  obtain ⟨A, W', o', pk, ls, l'⟩ := d
  obtain ⟨i, run, z, t, rid, v, live, a, e, hon, told, alive, lv, ev, mem, value⟩ := a
  cases e
  rw [h.rel.log] at hon sub
  have out : i ∉ C := fun m => hon ((h.rel.corrupt i).2 m)
  obtain ⟨bare, m⟩ := h.rel.members i out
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
  obtain ⟨t', _, _, _, ready⟩ := (bare_alive ..).1 alive
  obtain q | ⟨-, W, o, waved, view, listed, tries⟩ := tie
  · cases q.symm.trans ready
  obtain ⟨y, hy⟩ : ∃ y, live₀ a = some y := by cases q : live₀ a; exacts [by simp [q] at lv, ⟨_, rfl⟩]
  cases mem.symm.trans (tries a y hy).1
  obtain ⟨started, B, -, batched, -⟩ := m.batches rid _ ready
  have task : W'.task.set = t.signers := congrArg Wide.Tokens.Task.set waved.2.1.task
  have takes : Takes Z t := by
    have := started.2.2.1
    unfold Takes at this ⊢
    rwa [← task, congrArg (·.task.set) (waved.2.1.inj apart batched), congrArg Wide.Tokens.Task.set batched.task]
  obtain ⟨v₁, o', z', ⟨cmd, S, I, msg, v₀, u, u', first, ask, takes', hv₁, seen⟩, second, hv, seen'⟩ :=
    h.began.told _ _ _ _ _ _ was
  rw [m.secrets] at ask hv₁ seen
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (Sum.inl.inj (apart _ seen' _ listed (hv.symm.trans view)))
  obtain ⟨-, rfl, rfl, mu⟩ := Named.request.inj (Sum.inr.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm))
  refine ⟨takes', Option.isSome_iff_exists.2 ⟨l', value⟩, mem_sdiff.2 ⟨task ▸ waved.1, out⟩, run, cmd, msg, u, u', z', z,
    sub (task ▸ first), waved.2.1.2.1 ▸ ask, mu, sub second, ev, fun holds => List.mem_append_left _ ?_⟩
  have opens : Pass.Opens c.state t.signers (G.secrets i) a y l' := by
    unfold Pass.Opens Pass.plaintext
    rw [h.shares.phase fits takes, h.shares.phase fits takes]
    exact holds
  simp only [entries, Pass.meeting, was, m.secrets]
  refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
  rw [hy, show ls a = some l' from value, view]
  exact if_pos opens
/-- No request for the message was approved by its honest signers and passed. -/
def _root_.Graupel.Turns.Whole.Mirror.Unpassed (k : List Entry) (w : Log (scheme F Z)) (f : Forgery types) : Prop := ∀ rid y z,
  (model F Z).New w (fun c r => Approved F Z w rid c r ∧ Pass.Passed F Z k w rid y z r.signers r.msg) false 4 f
theorem Freeing.unfreed (h : G.Freeing c l k H cl w) {f : Forgery types} (origin : f.origin = holding Z.toSizes G.table.pk)
    (new : Unpassed k c.log f) (free : ¬ Barred c.log ((named F Z c.log).map fun m => (m, G.mu m)))
    (strict : G.mu f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map G.mu) :
    G.mu f.msg ∉ freed G.low.R G.keys G.low.T cl := fun m => by
  have only {msg} (m : msg ∈ named F Z c.log) (u : G.mu msg = G.mu f.msg) : msg = f.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filter.2 ⟨m, decide_eq_true ne⟩, u⟩)
  obtain ⟨d, u, mu⟩ := List.mem_map.1 m
  obtain ⟨md, all⟩ := List.mem_filter.1 u
  obtain ⟨takes, value, own, -⟩ := h.entered d md
  let rid := d.W.rid (links F Z C)
  let r : Request types := ⟨holding Z.toSizes G.table.pk, d.W.signers, f.msg, .opening rid d.W.tries⟩
  let y : Crew.Inputs := ((links F Z C).hash (d.W.requestIn (links F Z C)), d.W.task.set, d.r, d.ls)
  have member (j) (mem : j ∈ d.W.task.set \ C) : Pass.Locked F Z k c.log rid y (G.padOf d) r.signers r.msg j ∧
      (j ∈ r.signers → Approved F Z c.log rid j r) := by
    obtain ⟨e, me, rfl, lock, holds⟩ := of_decide_eq_true all j mem
    obtain ⟨-, -, -, run, _, msg, o, o', z₁, z₂, first, ask, v, second, third, entry⟩ := h.entered e me
    obtain ⟨eW, er, els, -⟩ := Wide.Tokens.Input.lock.inj lock
    have pad : G.padOf e = G.padOf d := by rw [padOf, padOf, lock]
    rw [eW] at first ask v; rw [er] at second; rw [els] at third
    obtain ⟨cmd, e', ask, sign⟩ := input_opening ask
    cases e'
    obtain rfl := only (named_asked first ask) (v.trans mu)
    exact ⟨⟨run, _, _, o, o', z₁, z₂, ask, first, second, third, pad ▸ entry holds⟩,
      fun m => ⟨run, _, .openers .., nofun, .inl ⟨_, rfl⟩, sign m ▸ first⟩⟩
  have passed : Pass.Passed F Z k c.log rid y (G.padOf d) r.signers r.msg := ⟨value, ⟨_, (member _ own).1⟩,
    fun i a b => (member i (mem_sdiff.2 ⟨a, mt (h.rel.corrupt i).2 b⟩)).1⟩
  have approved (i) (a : i ∈ r.signers) (b : i ∉ C) : Approved F Z c.log rid i r := by
    by_cases u : i ∈ d.W.task.set
    · exact (member i (mem_sdiff.2 ⟨u, b⟩)).2 a
    obtain ⟨run, cmd, I, o, o', z, -, v, first, second, -⟩ := (member _ own).1
    obtain ⟨m, named, same, yes⟩ := approved_of free v first second (mem_sdiff.2 ⟨a, u⟩) (mt (h.rel.corrupt i).1 b)
    obtain rfl := only named same
    rw [h.rel.pub] at yes
    exact yes
  have did (i) (a : i ∈ r.signers) (b : (model F Z).Honest c.log f.origin i) := And.intro (approved i a (h.rel.honest b)) passed
  exact new rid y _ f.origin .first ⟨r, ⟨origin.symm, rfl⟩, enough_of origin takes did, did, nofun⟩

/-! ## The last step -/
variable (G) in
def leftFree := (Pass.ideal F Z C true).fix G.cells
variable (G) in
def rightFree := G.low.freeing.under (toWide F Z C) G.side
variable (G) in
/-- What a win of the ideal game means. -/
def WinsFree (c : Config (scheme F Z)) (l : Seen E) (k : List Entry) (f : Forgery types) : Prop :=
  let μ := muOf (hashOf G.low.top) c.log.pub.pk
  ((((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ Common.weight f.sig.h ≤ 55) ∧
    (model F Z).Protects c.log (strictAt 4) f.origin) ∧ Unpassed k c.log f) ∧
    ¬ Barred c.log ((named F Z c.log).map fun m => (m, μ m))) ∧
  Apart F l ∧ μ f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map μ
set_option maxHeartbeats 400000 in
theorem free_fin (f : Forgery types) : G.leftFree.fin f ((c, l), k) = PMF.pure (decide (G.WinsFree c l k f)) true := by
  have ora {δ : Type} (y) : Yields (fixed G.ora : Prog _ _ δ → _) (call (Sum.inl (Graupel.Oracle.H y))) (hashOf G.low.top y) :=
    fun _ => rfl
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Sum.inl (Graupel.Oracle.H y))))
    (hashOf G.low.top y) := fun _ => rfl
  have test : fixed G.cells ((Pass.clean F Z k f c).via fun z => call (Sum.inl z)) = .pure
      ((((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ Common.weight f.sig.h ≤ 55) ∧
        (model F Z).Protects c.log (strictAt 4) f.origin) ∧ Unpassed k c.log f) ∧
        ¬ Barred c.log ((named F Z c.log).map fun m => (m, muOf (hashOf G.low.top) c.log.pub.pk m))) :=
    (fixed_inl ..).trans (Yields.fixed (((yields_then (yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _) _).map _).bind
      ((yields_then (yields_loop (fun _ => (Sign.yields_digest ora _ _).map _) _ []) _).map _)))
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed (((Yields.of_fixed test).map _).bind
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _)))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
/-- A forgery that wins the ideal game wins the game below. -/
theorem free_last (d : G.Dealt) (h : G.Freeing c l k H cl w) (f : Forgery types) :
    G.leftFree.fin f ((c, l), k) ≤ G.rightFree.fin f (H, G.low.beside (G.low.up w) cl) := by
  rw [free_fin]
  by_cases win : G.WinsFree c l k f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, free⟩, apart, strict⟩ := win
  have origin := h.rel.origin prot
  rw [h.rel.pub] at strict free
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.freeing_fin w _ cl
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig))
      (freed G.low.R G.low.keys G.low.T cl) = true := decide_eq_true ⟨valid, h.unfreed origin new free strict⟩
  rw [yes]
  simp
end Ground
end Graupel.Turns.Whole.Mirror
