import Graupel.Proof.Release.MirrorRight
import Graupel.Proof.TwoUpFitSum
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel: a message that is released below is released in the log and the record above -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.LastMessage (Does onLeft)
open Graupel.Release (Closing Entry closings entries freed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}

namespace Ground
variable (G : Ground F T N C)
/-- The inputs of the two pads of a last message. -/
def padsOf (d : Closing (setup E T N C)) : Context × Context :=
  let f (x : Wide.Input (setup E T N C)) : Context := let n := x.name (links F T N C); ⟨n.2.1, n.2.2.1, n.2.2.2⟩
  (f (d.lock G.low.T), f (d.z G.low.T))
/-- The last message d stands for steps W1, W2 and W3 of one run in the log. If its ciphertexts hold the reported value
and an accepting bit, the record k lists it. -/
def Entered (events : List (Event (scheme F T N))) (k : List Entry) (d : Closing (setup E T N C)) : Prop :=
  let view := (links F T N C).hash (d.W.requestIn (links F T N C))
  (T ≤ #d.W.task.set ∧ ∀ j ∈ d.W.task.set, j.val < N) ∧ (d.ls d.a.i).isSome ∧ ∃ run msg o o' z z',
    Event.step (S := scheme F T N) d.a.party run (.inl (.sign ⟨⟨G.table.pk, committee T N⟩, d.W.task.set, msg,
      .inr (d.W.rid (links F T N C), d.W.tries)⟩)) (Output.openers view o o') [.release view] ∈ events ∧ G.mu msg = d.W.mu ∧
    Event.step (S := scheme F T N) d.a.party run (.inr (Input.openers d.r)) (Output.valueShares z) [] ∈ events ∧
    Event.step (S := scheme F T N) d.a.party run (.inr (Input.values d.ls)) (Output.responseShares z') [] ∈ events ∧
    (d.Holds G.keys G.low.T → (d.a.party, run, G.padsOf d) ∈ k)
/-- All parties hold the dealer's shares of the opening key. -/
def TrueShares (c : Config (scheme F T N)) : Prop := ∃ a, ∀ j, (State.secrets (c.state j)).id = j ∧
  (State.secrets (c.state j)).share = (setup E T N C).share ((setup E T N C).whole G.keys) a j
structure Freeing (c : Config (scheme F T N)) (l : Seen E) (k : List Entry) (H : Holding F T N) (cl : Closings E T N C)
    (w : Under E T N C) : Prop where
  (rel : G.Rel c l H w) (began : G.Began c l) (shares : G.TrueShares c) (entered : ∀ d ∈ cl, G.Entered c.log.events k d)
variable {G} {c : Config (scheme F T N)} {l : Seen E} {k k' : List Entry} {H H' : Holding F T N} {cl : Closings E T N C}
  {w : Under E T N C}
theorem Entered.mono {a b d} (h : G.Entered a k d) (sub : a ⊆ b) (sub' : k ⊆ k') : G.Entered b k' d :=
  let ⟨p, q, run, msg, o, o', z, z', u, v, x, y, e⟩ := h
  ⟨p, q, run, msg, o, o', z, z', sub u, v, sub x, sub y, fun t => sub' (e t)⟩
theorem TrueShares.phase (h : G.TrueShares c) (fits : (setup E T N C).Fits) {t : Task} (takes : Takes T N t) (ct) :
    ∑ j ∈ t.signers, phaseShare (State.secrets (c.state j)) t.signers ct = (setup E T N C).phase G.keys ct := by
  obtain ⟨a, e⟩ := h
  refine (sum_congr rfl fun j _ => ?_).trans (Two.Up.Setup.Fits.phase fits ⟨takes.2, takes.1⟩ G.keys a ct)
  rw [phaseShare, (e j).1, (e j).2]; rfl
theorem Batched.same (apart : Apart F l) {t t' rid B B'} (b : G.Batched l t rid B) (b' : G.Batched l t' rid B') :
    t.signers = t'.signers := by
  obtain ⟨⟨L, coin, rfl⟩, r, p₁, p₂, p₃⟩ := b; obtain ⟨⟨L', coin', rfl⟩, r', q₁, q₂, q₃⟩ := b'
  exact congrArg (·.task.set) (batch_inj apart p₁ q₁
    (apart _ p₂ _ q₂ (HashInput.blocks.inj (apart _ p₃ _ q₃ (r.symm.trans r'))).1))
theorem Freeing.added (h : G.Freeing c l k H cl w) (fits : (setup E T N C).Fits) (apart : Apart F l)
    (sub : H.log.events ⊆ H'.log.events) {x r d} (a : Closes H H' w.mem x r d) :
    G.Entered H'.log.events (entries F T N c x r ++ k) d := by
  obtain ⟨A, W', o', pk, ls, l'⟩ := d
  obtain ⟨i, run, z, t, rid, v, live, a, e, hon, told, alive, lv, ev, mem, value⟩ := a
  cases e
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
  obtain ⟨t', _, _, _, ready⟩ := (bare_alive ..).1 alive
  obtain q | ⟨-, W, o, waved, view, listed, tries⟩ := tie
  · cases q.symm.trans ready
  obtain ⟨y, hy⟩ : ∃ y, live₀ a = some y := by cases q : live₀ a; exacts [by simp [q] at lv, ⟨_, rfl⟩]
  cases mem.symm.trans (tries a y hy).1
  obtain ⟨started, B, -, batched, -⟩ := m.batches rid _ ready
  have takes : Takes T N t := by
    have := started.2.2.1
    unfold Takes at this ⊢
    rwa [waved.2.1.same apart batched]
  obtain ⟨v₁, o', z', ⟨I, msg, v₀, u, u', first, hv₁, seen⟩, second, hv, seen'⟩ := h.began.told _ _ _ _ _ _ was
  rw [m.secrets] at first hv₁ seen
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (apart _ seen' _ listed (hv.symm.trans view))
  obtain ⟨-, rfl, mu⟩ := HashInput.request.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm)
  have task : W'.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  refine ⟨by rw [Takes, ← task] at takes; exact takes, Option.isSome_iff_exists.2 ⟨l', value⟩, run, msg, u, u', z', z, sub ?_, mu, sub second, ev,
    fun holds => List.mem_append_left _ ?_⟩
  · show Event.step i run (.inl (.sign ⟨_, W'.task.set, msg, .inr (W'.rid (links F T N C), W'.tries)⟩)) _ _ ∈ _
    rw [task, ← waved.2.1.2.1]
    exact first
  · have opens : Release.Opens c.state t.signers (G.secrets i) a y l' := by
      unfold Release.Opens Release.plaintext
      rw [h.shares.phase fits takes, h.shares.phase fits takes]
      exact holds
    simp only [entries, was, m.secrets]
    refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
    rw [hy, show ls a = some l' from value, view]
    exact if_pos opens
theorem Freeing.unfreed (h : G.Freeing c l k H cl w) {f : Forgery types} (origin : f.origin = ⟨G.table.pk, committee T N⟩)
    (new : ∀ y z, (model F T N).New c.log (Release.Released F T N k c.log y z) true 4 f)
    (strict : G.mu f.msg ∉ (others c f.msg).map G.mu) : G.mu f.msg ∉ freed G.low.R G.keys G.low.T cl := fun m => by
  obtain ⟨d, u, mu⟩ := List.mem_map.1 m
  obtain ⟨md, all⟩ := List.mem_filter.1 u
  obtain ⟨takes, value, -⟩ := h.entered d md
  let r : Request types := ⟨⟨G.table.pk, committee T N⟩, d.W.task.set, f.msg, .inr (d.W.rid (links F T N C), d.W.tries)⟩
  have did (j : Party) (mem : j ∈ d.W.task.set) (hon : j ∉ C) : Release.Released F T N k c.log
      ((links F T N C).hash (d.W.requestIn (links F T N C)), d.r, d.ls) (G.padsOf d) j r := by
    obtain ⟨e, me, rfl, lock, z, holds⟩ := of_decide_eq_true all j (mem_sdiff.2 ⟨mem, hon⟩)
    obtain ⟨-, -, run, msg, o, o', z₁, z₂, first, v, second, third, entry⟩ := h.entered e me
    obtain ⟨eW, er, els, -⟩ := Wide.Input.z.inj z
    have pads : G.padsOf e = G.padsOf d := by rw [padsOf, padsOf, lock, z]
    rw [eW] at first v; rw [er] at second; rw [els] at third
    obtain rfl : msg = f.msg := by_contra fun ne =>
      strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, first, if_neg ne⟩, v.trans mu⟩)
    exact ⟨⟨⟨_, value⟩, run, z₁, z₂, ⟨_, _, first⟩, ⟨_, _, _, first, List.mem_singleton_self _⟩, second, third⟩,
      run, ⟨_, _, first⟩, pads ▸ entry holds⟩
  have bad (j : Party) (mem : j ∈ C) : ¬ (model F T N).Honest c.log f.origin j :=
    fun z => z.2 ⟨j, rfl, (h.rel.corrupt j).2 mem, fun y => y.1⟩
  refine new _ _ f.origin .first ⟨r, ⟨origin.symm, rfl⟩, ?_, fun j mem hon => did j mem fun z => bad j z hon,
    fun _ j _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
  swap
  · obtain rfl : _ = j := e
    obtain ⟨r', rfl, mem⟩ := h.rel.released _ _ _ _ _ _ ev m
    cases h.rel.once _ _ _ _ st ⟨_, _, ev⟩
    exact mem
  unfold Model.Enough
  refine le_trans (b := #d.W.task.set) (by rw [origin]; exact takes.1) (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
  · rw [origin]; exact mem_filter.2 ⟨mem_univ _, takes.2 j mem⟩
  · by_cases z : j ∈ C
    exacts [.inr (bad j z), .inl (did j mem z)]

/-! ## The last step -/
variable (G) in
def leftFree := (Release.ideal F T N C true).fix G.cells
variable (G) in
def rightFree := G.low.freeing.under (toWide F T N C) G.side
variable (G) in
/-- What a win of the ideal game means. -/
def WinsFree (c : Config (scheme F T N)) (l : Seen E) (k : List Entry) (f : Forgery types) : Prop :=
  let μ := Hops.Core.muOf (hashOf G.low.top) c.log.pub.pk
  (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧ (model F T N).Protects c.log (strictAt 4) f.origin) ∧
    ∀ y z, (model F T N).New c.log (Release.Released F T N k c.log y z) true 4 f) ∧ Apart F l ∧ μ f.msg ∉ (others c f.msg).map μ
theorem free_fin (f : Forgery types) : G.leftFree.fin f ((c, l), k) = PMF.pure (decide (G.WinsFree c l k f)) true := by
  have ora {δ : Type} (y) : Yields (fixed G.ora : Prog _ _ δ → _) (call (Oracle.H y)) (hashOf G.low.top y) := fun _ => rfl
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Oracle.H y))) (hashOf G.low.top y) := fun _ => rfl
  have test : fixed G.cells ((Release.goal F T N k f c).via fun z => call (Sum.inl z)) = .pure
      (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
        (model F T N).Protects c.log (strictAt 4) f.origin) ∧
        ∀ y z, (model F T N).New c.log (Release.Released F T N k c.log y z) true 4 f) :=
    (fixed_inl ..).trans (Yields.fixed (yields_then (yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _) _))
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed ((Yields.of_fixed test).bind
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
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, apart, strict⟩ := win
  have origin := h.rel.origin prot
  rw [h.rel.pub] at strict
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.freeing_fin w _ cl
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig))
      (freed G.low.R G.low.keys G.low.T cl) = true := decide_eq_true ⟨valid, h.unfreed origin new strict⟩
  rw [yes]
  simp
end Ground
end Graupel.Mirror
