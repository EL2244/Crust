import Graupel.Turns.Keys.Proof.Tokens.MirrorHandle
import Graupel.Turns.Keys.Proof.Tokens.Plan
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, Graupel with tokens: the simulation from the change on -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Picked
open Classical Finset Function Common Common.Threshold
open Graupel.Turns.Whole.Mirror.Ground hiding noting
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (hashOf avg_under)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Whole.Pass (Entry freed)
open Graupel.Turns.Keys.WithTokens (noting)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {κ : Graupel.Keys} {l : Seen E} {k : List Entry}
  {cl : Closings E Z C} {w : Under E Z C} {c : Config (scheme F Z)} {H H' : Holding F Z}

/-! ## A move keeps the relation -/
section
variable {G : Ground F Z C}
structure Freeing (G : Ground F Z C) (c : Config (scheme F Z)) (l : Seen E) (k : List Entry) (H : Holding F Z) (cl : Closings E Z C)
    (w : Under E Z C) : Prop where
  (rel : G.Rel c l H w) (began : Began (shakeAt G.cells) c l) (entered : ∀ d ∈ cl, G.Entered c.log.events k d)
theorem Freeing.added (h : Freeing G c l k H cl w) (ok : κ.ok = G.keys.x') (apart : Apart F l)
    (sub : H.log.events ⊆ H'.log.events) {x r d} (a : Closes H H' w.mem x r d) :
    G.Entered H'.log.events (noting F Z Opens κ c x r ++ k) d := by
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
  have task : W'.task.set = t.signers := congrArg Wide.Tokens.Task.set waved.2.1.task
  obtain ⟨v₁, o', z', ⟨cmd, S, I, msg, v₀, u, u', first, ask, takes', hv₁, seen⟩, second, hv, seen'⟩ :=
    h.began.told _ _ _ _ _ _ was
  rw [m.secrets] at ask hv₁ seen
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (Sum.inl.inj (apart _ seen' _ listed (hv.symm.trans view)))
  obtain ⟨-, rfl, rfl, mu⟩ := Named.request.inj (Sum.inr.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm))
  refine ⟨takes', Option.isSome_iff_exists.2 ⟨l', value⟩, mem_sdiff.2 ⟨task ▸ waved.1, out⟩, run, cmd, msg, u, u', z', z,
    sub (task ▸ first), waved.2.1.2.1 ▸ ask, mu, sub second, ev, fun holds => List.mem_append_left _ ?_⟩
  have opens : Opens κ (G.secrets i) a y l' := by
    unfold Opens
    rw [ok]
    exact holds
  simp only [noting, Pass.meeting, was, m.secrets]
  refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
  rw [hy, show ls a = some l' from value, view]
  exact if_pos opens
theorem Freeing.move (h : Freeing G c l k H cl w) (d : G.Sound) (ok : κ.ok = G.keys.x') (x : Move (scheme F Z))
    (Φ : x.Reply × (Config (scheme F Z) × Seen E) × List Entry → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l' k', ¬ Apart F l' → Φ (r, (c', l'), k') = 0)
    (next : ∀ r c' l' k' H' cl' w', Freeing G c' l' k' H' cl' w' → Φ (r, (c', l'), k') ≤ Φ' (r, H', G.low.beside (G.low.up w') cl')) :
    (avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, r.2, noting F Z Opens κ c x r.1 ++ k)) ≤
      avg (G.rightFree.host x (H, G.low.beside (G.low.up w) cl)) Φ' := by
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x _ fun r c' l' u => dead r c' l' _ u).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if Began (shakeAt G.cells) r.2.1 r.2.2 then
      Φ (r.1, r.2, noting F Z Opens κ c x r.1 ++ k) else 0)
    (avg_le_avg fun r m => (if_pos (h.began.move G.cells x r m)).ge) ((move_le G.keeps d h.rel x _
      (fun r => ⨅ cl', ⨅ _ : H.log.events ⊆ r.2.1.log.events ∧ ∀ d ∈ cl', d ∈ cl ∨ Closes H r.2.1 w.mem x r.1 d,
      Φ' (r.1, r.2.1, G.low.beside r.2.2 cl')) (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' _ u)).trans (ite_self 0))
      fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun cl' ⟨sub, new⟩ => next _ _ _ _ _ _ _ ⟨h', b, fun e m => h'.log ▸ ?_⟩
    exact (new e m).elim (fun m => (h.entered e m).mono (h.rel.log ▸ sub) (List.subset_append_right ..)) (h.added ok apart sub)
  · refine le_of_le_of_eq ?_ (avg_under G.low.freeing (toWide F Z C) G.side x H _ Φ').symm
    exact (avg_under G.low.beneath (toWide F Z C) G.side x H _ _).trans_le
      (thinning_ge x H (fun (r : x.Reply × Holding F Z) t => Φ' (r.1, r.2, t)) _ cl)
variable (F Z C) in
/-- The ideal game with the keys and the record, before the stages are added. -/
def recording : Game (Given E) (Moves F Z) (Forgery types) := let Γ := ideal F Z C true
  (Keys.WithTokens.dealt F Z C).keeping C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host (noting F Z Opens)
    fun f l g => (Pass.ideal F Z C true).last f (g, l)
abbrev left (G : Ground F Z C) := (recording F Z C).fix G.cells
theorem left_ask (x Φ) : avg ((left G).host x ((κ, c, l), k)) Φ =
    avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, (κ, r.2), noting F Z Opens κ c x r.1 ++ k) :=
  (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ ((congrArg _ (raise_map ..)).trans
    (fixed_map ..)))))).trans ((Hyb.avg_map ..).trans (Hyb.avg_map ..))
theorem left_fin (f) : (left G).fin f ((κ, c, l), k) = G.leftFree.fin f ((c, l), k) := rfl
theorem left_dead (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l k, ¬ Apart F l → Hop.val (left G).host (left G).fin p ((κ, c, l), k) = 0 := by
  induction p with
  | ret a => exact fun c l k u => (val_ret ..).trans ((left_fin a).trans ((free_fin a).trans
      (by simp [show ¬ G.WinsFree c l k a from fun v => u v.2.1])))
  | draw q f ih => exact fun c l k u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l k u)).trans (avg_const ..))
  | ask x f ih => exact fun c l k u => (val_ask ..).trans ((left_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' _ v))
end

/-! ## The run with a picked handle -/
variable {n : Digest} {G : Ground (pick F n) Z C}
theorem conf_pub : ∀ c : Config (scheme F Z), (conf (pick F n) c).log.pub = c.log.pub | ⟨⟨_, _⟩, _, _⟩ => rfl
theorem Freeing.corrupt (h : Freeing G (conf _ c) l k (hold _ H) cl w) (i) : c.log.Corrupt i ↔ i ∈ C :=
  (mem_log (w := c.log) (.corrupt i)).symm.trans (h.rel.corrupt i)
theorem Freeing.unfreed (h : Freeing G (conf _ c) l k (hold _ H) cl w) {f : Forgery types}
    (origin : f.origin = holding Z.toSizes G.table.pk) (new : Unpassed k c.log f)
    (free : ¬ Barred c.log ((named F Z c.log).map fun m => (m, G.mu m)))
    (strict : G.mu f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map G.mu) :
    G.mu f.msg ∉ freed G.low.R G.keys G.low.T cl := fun m => by
  have only {msg} (m : msg ∈ named F Z c.log) (u : G.mu msg = G.mu f.msg) : msg = f.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filter.2 ⟨m, decide_eq_true ne⟩, u⟩)
  obtain ⟨d, u, mu⟩ := List.mem_map.1 m
  obtain ⟨md, all⟩ := List.mem_filter.1 u
  obtain ⟨takes, value, own, -⟩ := h.entered d md
  let N := links (pick F n) Z C
  let rid := d.W.rid N
  let r : Request types := ⟨holding Z.toSizes G.table.pk, d.W.signers, f.msg, .opening rid d.W.tries⟩
  let y : Crew.Inputs := (N.hash (d.W.requestIn N), d.W.task.set, d.r, d.ls)
  have member (j) (mem : j ∈ d.W.task.set \ C) : Pass.Locked F Z k c.log rid y (G.padOf d) r.signers r.msg j ∧
      (j ∈ r.signers → Approved F Z c.log rid j r) := by
    obtain ⟨e, me, rfl, lock, holds⟩ := of_decide_eq_true all j mem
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
    fun i a b => (member i (mem_sdiff.2 ⟨a, mt (h.corrupt i).2 b⟩)).1⟩
  have approved (i) (a : i ∈ r.signers) (b : i ∉ C) : Approved F Z c.log rid i r := by
    by_cases u : i ∈ d.W.task.set
    · exact (member i (mem_sdiff.2 ⟨u, b⟩)).2 a
    obtain ⟨run, cmd, I, o, o', z, -, v, first, second, -⟩ := (member _ own).1
    obtain ⟨m, named, same, yes⟩ := approved_of free v first second (mem_sdiff.2 ⟨a, u⟩) (mt (h.corrupt i).1 b)
    obtain rfl := only named same
    rw [(conf_pub c).symm.trans h.rel.pub] at yes
    exact yes
  have did (i) (a : i ∈ r.signers) (b : (model F Z).Honest c.log f.origin i) :=
    And.intro (approved i a fun z => b.2 ⟨i, rfl, (h.corrupt i).2 z, fun y => y.1⟩) passed
  exact new rid y _ f.origin .first ⟨r, ⟨origin.symm, rfl⟩, enough_of origin takes did, did, nofun⟩
variable (G) in
/-- The same tables for the scheme's own hash. -/
def plain : Ground F Z C := ⟨G.below, G.spot, G.stream, G.side, G.keys, G.store, G.pairs, G.offset⟩
theorem cells_plain : (plain G).cells = G.cells := by
  funext z; rcases z with (z | _) | ⟨_, z | z⟩ <;> first | (cases z <;> rfl) | rfl
variable (F) in
abbrev above (L : Low caps (setup E Z C)) (side) := L.freeing.under (toWide F Z C) side
/-- A forgery that wins the ideal game wins the game below. -/
theorem Freeing.last (h : Freeing G (conf _ c) l k (hold _ H) cl w) (d : G.Dealt) (a : Agrees F n l) (f : Forgery types) :
    (plain G).leftFree.fin f ((c, l), k) ≤ (above F G.low G.side).fin f (H, G.low.beside (G.low.up w) cl) := by
  rw [free_fin]
  by_cases win : (plain G).WinsFree c l k f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, free⟩, apart, strict⟩ := win
  have pub := (conf_pub c).symm.trans h.rel.pub
  have origin : f.origin = holding Z.toSizes G.table.pk := by
    rcases prot.1 with e | ⟨_, -, i, -, run, aux, -, x, o, n, ev, m⟩
    · exact e.trans (congrArg (fun T : Graupel.Table => holding Z.toSizes T.pk) pub)
    · rw [h.rel.quiet _ _ _ _ _ ((mem_log (w := c.log) (.step ..)).2 ev)] at m; cases m
  replace apart := a.apart.2 apart
  rw [pub] at strict free
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.freeing_fin w _ cl
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig))
      (freed G.low.R G.low.keys G.low.T cl) = true := decide_eq_true ⟨valid, h.unfreed origin new free strict⟩
  rw [yes]
  simp
theorem noting_pick (x : Move (scheme F Z)) (r) :
    noting (pick F n) Z Opens κ (conf _ c) (move _ x) (reply _ x r) = noting F Z Opens κ c x r := by
  obtain ⟨w, s, _⟩ := c
  rcases x with _ | ⟨i, run, _ | x⟩ | _ | _ <;> try rfl
  cases x <;> try rfl
  rcases r with _ | ⟨o, _⟩
  exacts [rfl, by cases o <;> rfl]
theorem free_run (d : G.Dealt) (ok : κ.ok = G.keys.x') (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l k H cl w, Freeing G (conf _ c) l k (hold _ H) cl w → Agrees F n l →
      Hop.val (left (plain G)).host (left (plain G)).fin p ((κ, c, l), k) ≤
      Hop.val (above F G.low G.side).host (above F G.low G.side).fin p (H, G.low.beside (G.low.up w) cl) := by
  induction p with
  | ret f => exact fun c l k H cl w h a => (val_ret ..).trans_le ((left_fin f).trans_le ((h.last d a f).trans_eq (val_ret ..).symm))
  | draw q f ih =>
    exact fun c l k H cl w h a => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l k H cl w h a).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro c l k H cl w h a
    refine ((val_ask ..).trans (left_ask ..)).trans_le (le_trans ?_ ((h.move d.sound ok (move _ x)
      (fun r => if Agrees F n r.2.1.2 then Hop.val (left (plain G)).host (left (plain G)).fin (f (back _ x r.1))
        ((κ, conf F r.2.1.1, r.2.1.2), r.2.2) else 0)
      (fun r => Hop.val (above F G.low G.side).host (above F G.low G.side).fin (f (back _ x r.1)) (hold F r.2.1, r.2.2))
      (fun r c' l' k' v => ?_) fun r c' l' k' H' cl' w' h' => ?_).trans_eq ?_))
    · have e : G.leftGame.host (move _ x) (conf _ c, l) = ((plain G).leftGame.host x (c, l)).map
          fun r => (reply _ x r.1, conf _ r.2.1, r.2.2) := by
        unfold Ground.leftGame; rw [cells_plain]; exact ideal_pick ..
      refine le_of_le_of_eq (avg_le_avg fun r m => ?_) ((congrArg (avg · _) e).trans (Hyb.avg_map ..)).symm
      refine le_of_eq_of_le ?_ (if_pos (a.move _ x c r m)).ge
      dsimp only
      rw [back_reply, conf_conf, noting_pick]; rfl
    · dsimp only; split_ifs with b
      exacts [left_dead _ _ _ _ (mt b.apart.2 v), rfl]
    · dsimp only; split_ifs with b
      exacts [ih _ _ _ _ _ _ _ (by rwa [conf_conf, hold_hold]) b, zero_le]
    · refine (avg_under ..).trans ((congrArg (Hop.val _ _ · _) (thinning_pick x H)).trans ((val_map ..).trans
        (Eq.symm ((val_ask ..).trans ((avg_under ..).trans ?_)))))
      simp only [back_reply, hold_hold]
      rfl
end Graupel.Turns.Whole.Mirror.Picked
