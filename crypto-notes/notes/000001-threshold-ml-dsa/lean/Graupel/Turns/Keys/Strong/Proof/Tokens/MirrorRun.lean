import Graupel.Turns.Keys.Proof.Tokens.MirrorRun
import Graupel.Turns.Keys.Strong.Proof.Tokens.MirrorPicks
import Graupel.Turns.Keys.Strong.Proof.Tokens.MirrorRight
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, the strong forms with tokens: the simulation from the change on -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Booked
open Classical Finset Function Common Common.Threshold
open Graupel.Turns.Whole.Mirror.Ground hiding noting
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (hashOf avg_under)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Mirror (openVal yields_loop)
open Graupel.OneMore (unpack)
open Graupel.Release.Marks (Outruns)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Whole.Pass (Entry Closing)
export Graupel.Turns.Keys.WithTokens (noting)
export Graupel.Turns.Keys.Strong.Tokens (Book freed)
export Picked (pick conf hold log event back reply plain Agrees mem_log conf_pub cells_plain)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {κ : Graupel.Keys} {l : Seen E} {k : List Entry}
  {cl : Book (setup E Z C)} {w : Under E Z C} {c : Config (scheme F Z)} {H H' : Holding F Z}

/-! ## A move keeps the relation -/
section
variable {G : Ground F Z C}
/-- The log gives the bodies of the lock d, with a commitment of each member. -/
def Bodied (c : Config (scheme F Z)) (d : Closing (setup E Z C)) : Prop :=
  bodiesOf F Z c.log d.a.party (d.W.rid (links F Z C)) = some d.W.reply ∧ ∀ j ∈ d.W.task.set, ((d.W.reply d.a.i).2 j).isSome
structure Listing (G : Ground F Z C) (c : Config (scheme F Z)) (l : Seen E) (k : List Entry) (H : Holding F Z)
    (cl : Book (setup E Z C)) (w : Under E Z C) : Prop extends Picked.Freeing G c l k H cl.1 w where
  (traced : Traced c l) (fair : G.low.Fair (G.low.up w) cl.2) (bodied : ∀ d ∈ cl.1, Bodied c d)
theorem Listing.body (h : Listing G c l k H cl w) (apart : Apart F l) {x r d} (a : Closes H H' w.mem x r d) : Bodied c d := by
  obtain ⟨A, W', o', pk, ls, l'⟩ := d
  obtain ⟨i, run, z, t, rid, v, live, a, e, hon, told, alive, lv, ev, mem, value⟩ := a
  cases e
  rw [h.rel.log] at hon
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
  have task : W'.task.set = t.signers := congrArg Wide.Tokens.Task.set waved.2.1.task
  obtain ⟨has, _, _, ⟨b, I, S, μ, body, a₁, rfl, a₂⟩, hv, a₃⟩ := h.traced.told _ _ _ _ _ _ was
  have e₁ := (HashInput.openers.inj (Sum.inl.inj (apart _ a₃ _ listed (hv.symm.trans view)))).1
  have e₂ := (Named.request.inj (Sum.inr.inj (apart _ a₂ _ waved.2.2.2.2 e₁))).1
  obtain ⟨e₃, rfl⟩ := HashInput.bodies.inj (Sum.inl.inj (apart _ a₁ _ waved.2.2.2.1 e₂))
  exact ⟨(congrArg (bodiesOf F Z c.log i) e₃.symm).trans body, fun j u => (waved.2.2.1 a j).2 ⟨task ▸ u, has a (by rw [hy]; rfl)⟩⟩
variable (F) in
abbrev above (L : Low caps (setup E Z C)) (side) := L.ledger.under (toWide F Z C) side
theorem Listing.move (h : Listing G c l k H cl w) (d : G.Sound) (ok : κ.ok = G.keys.x') (x : Move (scheme F Z))
    (Φ : x.Reply × (Config (scheme F Z) × Seen E) × List Entry → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l' k', ¬ Apart F l' → Φ (r, (c', l'), k') = 0)
    (next : ∀ r c' l' k' H' cl' w', Listing G c' l' k' H' cl' w' → Φ (r, (c', l'), k') ≤ Φ' (r, H', G.low.booked (G.low.up w') cl')) :
    (avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, r.2, noting F Z Opens κ c x r.1 ++ k)) ≤
      avg ((above F G.low G.side).host x (H, G.low.booked (G.low.up w) cl)) Φ' := by
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x _ fun r c' l' u => dead r c' l' _ u).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if Began (shakeAt G.cells) r.2.1 r.2.2 ∧ Traced r.2.1 r.2.2 ∧
      Stable c r.2.1 then Φ (r.1, r.2, noting F Z Opens κ c x r.1 ++ k) else 0)
    (avg_le_avg fun r m => (if_pos ⟨h.began.move G.cells x r m, h.traced.move G.cells x r m⟩).ge) ((move_le G.keeps d h.rel x _
      (fun r => ⨅ cl' : Book (setup E Z C), ⨅ _ : (H.log.events ⊆ r.2.1.log.events ∧
        ∀ d ∈ cl'.1, d ∈ cl.1 ∨ Closes H r.2.1 w.mem x r.1 d) ∧ G.low.Fair r.2.2 cl'.2, Φ' (r.1, r.2.1, G.low.booked r.2.2 cl'))
      (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' _ u)).trans (ite_self 0)) fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun cl' ⟨⟨sub, new⟩, f⟩ => next _ _ _ _ _ _ _ ⟨⟨h', b.1, fun e m => h'.log ▸ ?_⟩, b.2.1, f, fun e m =>
      ((new e m).elim (h.bodied e) (h.body apart)).imp_left (b.2.2 _ _ _)⟩
    exact (new e m).elim (fun m => (h.entered e m).mono (h.rel.log ▸ sub) (List.subset_append_right ..))
      (h.toFreeing.added ok apart sub)
  · refine le_of_le_of_eq ?_ (avg_under G.low.ledger (toWide F Z C) G.side x H _ Φ').symm
    exact (avg_under G.low.beneath (toWide F Z C) G.side x H _ _).trans_le
      (thinning_books x H (fun (r : x.Reply × Holding F Z) t => Φ' (r.1, r.2, t)) _ cl h.fair)
variable (F Z C) in
/-- The ideal game with the keys and the record, before the stages are added. -/
def recording (strict : Bool) : Game (Given E) (Moves F Z) (Forgery types) := let Γ := ideal F Z C strict
  let up (z : Crew.Oracle) : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) z.Ans := call (Sum.inr (Sum.inl z))
  (Keys.WithTokens.dealt F Z C).keeping C Γ.ν up [] Γ.host (noting F Z Opens) fun f l g => do
    let b ← (fun b => decide b) <$> (beyond F Z l f g.1).via up
    let μ (m : Bytes) := digest (fun x => up (.inl (.H x))) g.1.log.pub.pk m
    let own ← μ f.msg
    let others ← ((named F Z g.1.log).filter (· ≠ f.msg)).mapM μ
    pure (b && decide (Apart F g.2 ∧ (strict → own ∉ others)))
abbrev left (G : Ground F Z C) := (recording F Z C true).fix G.cells
theorem left_ask (x Φ) : avg ((left G).host x ((κ, c, l), k)) Φ =
    avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, (κ, r.2), noting F Z Opens κ c x r.1 ++ k) :=
  (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ ((congrArg _ (raise_map ..)).trans
    (fixed_map ..)))))).trans ((Hyb.avg_map ..).trans (Hyb.avg_map ..))
/-- What a win of the ideal game means. -/
def Wins (G : Ground F Z C) (c : Config (scheme F Z)) (l : Seen E) (k : List Entry) (f : Forgery types) : Prop :=
  let μ := muOf (hashOf G.low.top) c.log.pub.pk
  Beyond G.ora k c.log f ∧ Apart F l ∧ μ f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map μ
theorem left_fin (f) : (left G).fin f ((κ, c, l), k) = PMF.pure (decide (Wins G c l k f)) true := by
  let ev (p : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) Bool) := fixed G.cells (raise p)
  have cell (y) : Yields ev (call (Sum.inr (Sum.inl (Sum.inl (Graupel.Oracle.H y))))) (hashOf G.low.top y) := fun _ => rfl
  have e : raise ((beyond F Z k f c).via fun z => (call (Sum.inr (Sum.inl z)) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) _)) =
    (beyond F Z k f c).via fun z => call (Sum.inl z) := Common.via_via ..
  have v : fixed G.cells ((beyond F Z k f c).via fun z => call (Sum.inl z)) = .pure (Beyond G.ora k c.log f) :=
    (Graupel.Mirror.fixed_inl (V' := PairCall.Ans) G.cells _).trans (fixed_beyond G.ora k f c)
  have test : Yields ev ((beyond F Z k f c).via fun z => call (Sum.inr (Sum.inl z))) (Beyond G.ora k c.log f) := fun n =>
    (congrArg (fixed G.cells) (raise_bind ..)).trans (Yields.of_fixed ((congrArg _ e).trans v) fun a => raise (n a))
  refine congrArg (· true) ((test.map _ _).trans ?_)
  refine (Sign.yields_digest cell _ _ _).trans ?_
  refine (yields_loop (Sign.yields_digest cell _) _ [] _).trans ?_
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact congrArg PMF.pure (join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩))
theorem left_dead (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l k, ¬ Apart F l → Hop.val (left G).host (left G).fin p ((κ, c, l), k) = 0 := by
  induction p with
  | ret a => exact fun c l k u => (val_ret ..).trans ((left_fin a).trans (by simp [show ¬ Wins G c l k a from fun v => u v.2.1]))
  | draw q f ih => exact fun c l k u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l k u)).trans (avg_const ..))
  | ask x f ih => exact fun c l k u => (val_ask ..).trans ((left_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' _ v))
theorem point_eq {A W x a z} (full : ∀ j ∈ W.task.set, ((W.reply a).2 j).isSome) (h : G.low.Noted A (W, x, a, z)) :
    pointVal (fun z => G.ora (.inl z)) A W.mu W.task.set (W.rid (links F Z C)) W.reply x a = some z := by
  unfold pointVal openVal
  dsimp only
  rw [if_pos fun j m => ?_]
  · refine Eq.trans (congrArg (fun t => Release.Marks.spotOf G.low.top A W.mu (widen _ ((W.reply a).1 - t))) (sum_congr rfl fun j m => ?_) :) h.2
    exact congrArg (fun y : Option (Digest × Rounded) => (y.map (·.2)).getD 0) (if_pos m)
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (full j m)
    have u := h.1 j m
    rw [e] at u
    rw [if_pos m, e]
    exact congrArg some u
end

/-! ## The run with a picked handle -/
theorem bodies_log {F' : Primitives E} (w : Log (scheme F Z)) (i rid) : bodiesOf F' Z (log F' w) i rid = bodiesOf F Z w i rid := by
  have a : commitAt i rid ∘ event F' = commitAt (F := F) (Z := Z) i rid := funext fun e => by
    rcases e with ⟨_, _, _, o, _⟩ | _
    exacts [by cases o <;> rfl, rfl]
  have b (run) : doneAt i run ∘ event F' = doneAt (F := F) (Z := Z) i run := funext fun e => by
    rcases e with ⟨_, _, _ | x, o, _⟩ | _
    · rfl
    · cases x
      case bodies => cases o <;> rfl
      all_goals rfl
    · rfl
  exact (bodiesOf_eq ..).trans (congrArg₂ Option.bind (List.findSome?_map.trans (congrArg (List.findSome? · w.events) a))
    (funext fun run => List.findSome?_map.trans (congrArg (List.findSome? · w.events) (b run))))
variable {n : Digest} {G : Ground (pick F n) Z C}
/-- An attempt that passed below excuses above, and the least honest member picked its point. -/
theorem Listing.excuses (h : Listing G (conf _ c) l k (hold _ H) cl w) {f : Forgery types}
    (origin : f.origin = holding Z.toSizes G.table.pk) (free : ¬ Barred c.log ((named F Z c.log).map fun m => (m, G.mu m)))
    (strict : G.mu f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map G.mu) {τ s}
    (m : (G.mu f.msg, τ, s) ∈ freed G.low.R G.low.N G.keys G.low.T cl) :
    (∃ y z S, z.attempt = τ.2 ∧ Excuses F Z k c.log f.origin f.msg τ.1 y z S) ∧ s ∈ pickedVal G.ora k c.log f.origin f.msg := by
  have only {msg} (m : msg ∈ named F Z c.log) (u : G.mu msg = G.mu f.msg) : msg = f.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filter.2 ⟨m, decide_eq_true ne⟩, u⟩)
  have corrupt := h.toFreeing.corrupt
  have pub := (conf_pub c).symm.trans h.rel.pub
  obtain ⟨d, md, _, note, all, same⟩ := mem_freed _ _ m
  obtain ⟨mu, rfl, rfl⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
  obtain ⟨takes, value, own, -⟩ := h.entered d md
  let N := links (pick F n) Z C
  let rid := d.W.rid N
  let r : Request types := ⟨holding Z.toSizes G.table.pk, d.W.signers, f.msg, .opening rid d.W.tries⟩
  let y : Crew.Inputs := (N.hash (d.W.requestIn N), d.W.task.set, d.r, d.ls)
  have member (j) (mem : j ∈ d.W.task.set \ C) : Pass.Locked F Z k c.log rid y (G.padOf d) r.signers r.msg j ∧
      (j ∈ r.signers → Approved F Z c.log rid j r) := by
    obtain ⟨e, me, rfl, lock, holds⟩ := all j mem
    obtain ⟨-, -, -, run, _, msg, o, o', z₁, z₂, first, ask, v, second, third, entry⟩ := h.entered e me
    replace first := (mem_log (w := c.log) (.step ..)).1 first
    replace second := (mem_log (w := c.log) (.step ..)).1 second
    replace third := (mem_log (w := c.log) (.step ..)).1 third
    obtain ⟨eW, er, els, -⟩ := Wide.Tokens.Input.lock.inj lock
    have pad : G.padOf e = G.padOf d := by rw [Ground.padOf, Ground.padOf, lock]
    rw [eW] at first ask v; rw [er] at second; rw [els] at third
    obtain ⟨cmd, e', ask, sign⟩ := input_opening ask
    cases e'
    obtain rfl := only (named_asked first ask) (v.trans mu)
    exact ⟨⟨run, _, _, o, o', z₁, z₂, ask, first, second, third, pad ▸ entry holds⟩,
      fun m => ⟨run, _, .openers .., nofun, .inl ⟨_, rfl⟩, sign m ▸ first⟩⟩
  have passed : Pass.Passed F Z k c.log rid y (G.padOf d) r.signers r.msg := ⟨value, ⟨_, (member _ own).1⟩,
    fun i a b => (member i (mem_sdiff.2 ⟨a, mt (corrupt i).2 b⟩)).1⟩
  have approved (i) (a : i ∈ r.signers) (b : i ∉ C) : Approved F Z c.log rid i r := by
    by_cases u : i ∈ d.W.task.set
    · exact (member i (mem_sdiff.2 ⟨u, b⟩)).2 a
    obtain ⟨run, cmd, I, o, o', z, -, v, first, second, -⟩ := (member _ own).1
    obtain ⟨m, named, same, yes⟩ := approved_of free v first second (mem_sdiff.2 ⟨a, u⟩) (mt (corrupt i).1 b)
    obtain rfl := only named same
    rw [pub] at yes
    exact yes
  have did (i) (a : i ∈ r.signers) (b : (model F Z).Honest c.log f.origin i) := And.intro (rfl : r.signers = d.W.signers)
    (And.intro (approved i a fun z => b.2 ⟨i, rfl, (corrupt i).2 z, fun y => y.1⟩) passed)
  have excuse : Excuses F Z k c.log f.origin f.msg rid y (G.padOf d) d.W.signers :=
    ⟨r, ⟨origin.symm, rfl⟩, enough_of origin takes did, did, nofun⟩
  refine ⟨⟨y, _, _, rfl, excuse⟩, ?_⟩
  have low := min'_mem _ (⟨_, own⟩ : (d.W.task.set \ C).Nonempty)
  obtain ⟨run, cmd, I, o, o', z, -, v, first, second, -⟩ := (member _ low).1
  obtain ⟨e, me, least, lock, -⟩ := all _ low
  obtain ⟨eW, -, -, ei, -⟩ := Wide.Tokens.Input.lock.inj lock
  obtain ⟨body, full⟩ := h.bodied e me
  rw [eW, least] at body; rw [eW, ei] at full
  have once : Once c.log := fun _ _ _ _ _ _ _ _ a b =>
    h.traced.once _ _ _ _ _ _ _ _ ((mem_log (w := c.log) (.step ..)).2 a) ((mem_log (w := c.log) (.step ..)).2 b)
  refine mem_picked (a := d.a.i) second (openedAt_eq once first v) ((bodies_log ..).symm.trans body)
    ⟨(mem_sdiff.1 low).imp_right (mt (corrupt _).1), fun j u => min'_le _ _ (mem_sdiff.2 (u.imp_right (mt (corrupt _).2)))⟩
    ⟨_, _, rfl, excuse⟩ ?_
  rw [pub, show muOf (fun y => G.ora (.inl (.H y))) G.table.pk f.msg = d.W.mu from mu.symm]
  exact point_eq full (h.fair _ note)
/-- A list that wins the ideal game wins the game below. -/
theorem Listing.last (h : Listing G (conf _ c) l k (hold _ H) cl w) (d : G.Dealt) (a : Agrees F n l) (f : Forgery types)
    (light : Common.weight f.sig.h ≤ 55) :
    (left (plain G)).fin f ((κ, c, l), k) ≤ (above F G.low G.side).fin f (H, G.low.booked (G.low.up w) cl) := by
  rw [left_fin]
  by_cases win : Wins (plain G) c l k f
  swap
  · simp [win]
  obtain ⟨won, apart, strict⟩ := win
  rw [show (plain G).ora = G.ora from funext fun z => congrFun cells_plain (.inl z)] at won
  obtain ⟨prot, free, new⟩ := won
  have pub := (conf_pub c).symm.trans h.rel.pub
  have origin : f.origin = holding Z.toSizes G.table.pk := by
    rcases prot.1 with e | ⟨_, -, i, -, run, aux, -, x, o, n, ev, m⟩
    · exact e.trans (congrArg (fun T : Graupel.Table => holding Z.toSizes T.pk) pub)
    · rw [h.rel.quiet _ _ _ _ _ ((mem_log (w := c.log) (.step ..)).2 ev)] at m; cases m
  replace apart := a.apart.2 apart
  rw [pub] at strict free new
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.ledger_fin w _ cl
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Outruns (freed G.low.R G.low.N G.keys G.low.T cl) (G.mu f.msg) (unpack f.sig.ct) :=
    new.imp (fun ⟨e, a, b⟩ => ⟨e, a, fun τ u => b (h.excuses origin free strict u).2⟩)
      (Set.ncard_le_ncard (fun τ u => u.elim fun s u => (h.excuses origin free strict u).1) (Set.toFinite _)).trans_lt
  exact (congrArg (PMF.pure · true) (decide_eq_true ⟨_, rfl, yes⟩)).trans (PMF.pure_apply_self _)
theorem list_run (d : G.Dealt) (ok : κ.ok = G.keys.x') (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types))
    (light : Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) p) :
    ∀ c l k H cl w, Listing G (conf _ c) l k (hold _ H) cl w → Agrees F n l →
      Hop.val (left (plain G)).host (left (plain G)).fin p ((κ, c, l), k) ≤
      Hop.val (above F G.low G.side).host (above F G.low G.side).fin p (H, G.low.booked (G.low.up w) cl) := by
  induction p with
  | ret f => exact fun c l k H cl w h a => (val_ret ..).trans_le ((h.last d a f light).trans_eq (val_ret ..).symm)
  | draw q f ih =>
    exact fun c l k H cl w h a => (val_draw ..).trans_le
      ((avg_le_avg fun b _ => ih b (light b) c l k H cl w h a).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro c l k H cl w h a
    refine ((val_ask ..).trans (left_ask ..)).trans_le (le_trans ?_ ((h.move d.sound ok (Picked.move _ x)
      (fun r => if Agrees F n r.2.1.2 then Hop.val (left (plain G)).host (left (plain G)).fin (f (back _ x r.1))
        ((κ, conf F r.2.1.1, r.2.1.2), r.2.2) else 0)
      (fun r => Hop.val (above F G.low G.side).host (above F G.low G.side).fin (f (back _ x r.1)) (hold F r.2.1, r.2.2))
      (fun r c' l' k' v => ?_) fun r c' l' k' H' cl' w' h' => ?_).trans_eq ?_))
    · have e : G.leftGame.host (Picked.move _ x) (conf _ c, l) = ((plain G).leftGame.host x (c, l)).map
          fun r => (reply _ x r.1, conf _ r.2.1, r.2.2) := by
        unfold Ground.leftGame; rw [cells_plain]; exact Picked.ideal_pick ..
      refine le_of_le_of_eq (avg_le_avg fun r m => ?_) ((congrArg (avg · _) e).trans (Hyb.avg_map ..)).symm
      refine le_of_eq_of_le ?_ (if_pos (a.move _ x c r m)).ge
      dsimp only
      rw [Picked.back_reply, Picked.conf_conf, Picked.noting_pick]; rfl
    · dsimp only; split_ifs with b
      exacts [left_dead _ _ _ _ (mt b.apart.2 v), rfl]
    · dsimp only; split_ifs with b
      exacts [ih _ (light _) _ _ _ _ _ _ (by rwa [Picked.conf_conf, Picked.hold_hold]) b, zero_le]
    · refine (avg_under ..).trans ((congrArg (Hop.val _ _ · _) (Picked.thinning_pick x H)).trans ((val_map ..).trans
        (Eq.symm ((val_ask ..).trans ((avg_under ..).trans ?_)))))
      simp only [Picked.back_reply, Picked.hold_hold]
      rfl
end Graupel.Turns.Whole.Mirror.Booked
