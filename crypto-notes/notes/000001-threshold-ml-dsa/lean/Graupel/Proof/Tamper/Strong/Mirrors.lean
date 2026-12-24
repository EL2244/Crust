import Graupel.Proof.Strong.Release.Mirror
import Graupel.Proof.Tamper.Phases
import Graupel.Proof.Tamper.Release.Mirrors
import Graupel.Proof.Tamper.Strong.Plan
open Common Common.Hop Graupel.Proof Graupel.LastMessage
/-! # Graupel after a tampered key generation: the simulation for the strong form by points -/
noncomputable section
namespace Graupel.Tamper.Strong.Mirrored
open Classical Finset Function Common.Threshold Graupel.Mirror Graupel.Mirror.Ground
open Common (Game Layer)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (first_under avg_under fix_comp val_call hashOf)
open Graupel.Proof.Two.Up (start)
open Graupel.Release (Entry closings)
open Graupel.Release.Marks (Book freed mem_freed Outruns releases ReleasedOn answering)
open Graupel.Release.Marks.Up (pickedVal mem_points)
open Graupel.Tamper.Release (Opens entries)
open Graupel.OneMore (unpack)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

/-! ## The store keeps the draws -/
abbrev kept := Graupel.Release.Marks.store (rosters E T N C) (links F T N C) caps 0
def storing := late (kept F T N C) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1.1, (d.low s.1.1, d.store E T N C s.1.1 s.1.2.1, s.1.2.2), s.2)
open Graupel.Proof.Two.Whole.Routed in
theorem streamed (B) : (streams' (setup E T N C) false).chance ((storing F T N C).run B) ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run B) := by
  have := left_countable (C := caps) (S := setup E T N C)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans (setup E T N C)) _ Up.Draws.dist Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := shares F T N C
  let M := Graupel.Release.Marks.shares (rosters E T N C) (links F T N C) caps 0
  let mv (d : Change) (s : M.σ) : Prog (_ ⊕ M.Z) (Two (Commit.Call.Reply (Up.seals caps engine.toEngine)) M.V) (Bool × M.σ) :=
    pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2.1, s.2.2)
  have e : play ((storing F T N C).first ()) (storing F T N C).host (storing F T N C).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 := by
    refine Eq.symm ((play_nest _ _ _ _ _ (fun r => pure r.1) B).symm.trans (play_abs
      (fun s : (storing F T N C).σ => ((s.1, s.2.1), s.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) B))
    · refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ((mm ..).trans ?_))); exact mm ..
    · obtain ⟨b, s, u⟩ := s
      rcases x with x | d
      · by_cases h : b.isSome ∨ x.isOra
        · refine (congrArg (fun p => _ <$> Prog.serve _ p _) (host_live M Wide.Op.isOra any false mv x (b, s) h)).trans
            ((congrArg _ (Common.serve_map ..)).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
          refine (mm ..).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
        · refine (congrArg (fun p => _ <$> Prog.serve _ p _) (host_refused M Wide.Op.isOra any false mv x (b, s) h)).trans (Eq.symm ?_)
          exact congrArg (_ <$> ·) (if_neg h)
      · cases b <;> rfl
    · obtain ⟨_ | b, s, u⟩ := s
      · rfl
      refine (congrArg (· >>= _) (Common.serve_map ..)).trans ((bm ..).trans (Eq.symm ?_))
      exact mm ..
  rw [e]
  have k := served_le g (play (L.first ()) L.host L.last B) indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)

/-! ## All layers over the store, as one game -/
abbrev under := (Graupel.Release.Marks.control (rosters E T N C) (links F T N C) caps).comp
  ((kept F T N C).comp (streams' (setup E T N C) true))
def sent (d : Change) (s : ((silent F T N C).comp (under F T N C)).σ) :=
  (fun r => (d.passes s.2.2.1.1.1, r.1, r.2)) <$> ((fun _ => d.holding F T N C s.1) <$> call (Sum.inl (Wide.Call.pass (.add 0)))).serve
    ((under F T N C).inner Cell.Ans) (((d.below s.2.1.1.1, s.2.1.1.2), s.2.1.2),
      ((d.low s.2.2.1.1.1, d.store E T N C s.2.2.1.1.1 s.2.2.1.1.2.1, s.2.2.1.1.2.2), s.2.2.1.2), s.2.2.2)
def stored : Game (Given E) (Named (Moves F T N) Change) (Forgery types) :=
  late ((silent F T N C).comp (under F T N C)) Move.isOracle (refusal F T N) false (sent F T N C)
theorem stored_eq (A : Adversary F T N) : (stored F T N C).chance A =
    (streams' (setup E T N C) true).chance ((storing F T N C).run ((listing F T N C).run ((toWide F T N C).run A))) := by
  suffices e : (streams' (setup E T N C) true).run ((storing F T N C).run ((listing F T N C).run ((toWide F T N C).run A))) =
    (stored F T N C).run A by unfold Game.chance; rw [e]
  unfold storing listing toWide
  refine (run_late (kept F T N C) (streams' (setup E T N C) true) Wide.Op.isOra any false false
    (fun b m => b && decide (Rename.Matched m)) (fun _ _ => rfl) (fun _ => rfl) _ _).trans ?_
  refine (run_passing (Graupel.Release.Marks.control (rosters E T N C) (links F T N C) caps) _ Wide.Call.isOra Wide.Op.isOra any any
    ((none, [], []), []) false (Graupel.Release.Marks.counts_control ..).profile (fun _ => trivial) id _ _ _).trans ?_
  exact run_passing (silent F T N C) (under F T N C) Move.isOracle Wide.Call.isOra (refusal F T N) any none false profile_toWide
    (only_silent F T N C) id _ _ A

/-! ## An attempt that is released below is released in the log and the record above, with the same point -/
variable {F T N C}
section
variable {G : Ground F T N C} {κ : Keys} {c : Config (scheme F T N)} {l : Seen E} {k : List Entry} {H H' : Holding F T N}
  {cl : Book (setup E T N C)} {w : Under E T N C}
variable (G) in
structure Listing (c : Config (scheme F T N)) (l : Seen E) (k : List Entry) (H : Holding F T N) (cl : Book (setup E T N C))
    (w : Under E T N C) : Prop where
  (free : Release.Mirrored.Freeing G c l k H cl.1 w) (kept : G.Kept c l) (fair : G.low.Fair (G.low.up w) cl.2)
  bodied : ∀ d ∈ cl.1, G.Bodied c d
theorem Listing.added (h : Listing G c l k H cl w) (apart : Apart F l) {x r d} (a : Closes H H' w.mem x r d) : G.Bodied c d := by
  obtain ⟨A, W', o', pk, ls, l'⟩ := d
  obtain ⟨i, run, z, t, rid, v, live, a, e, hon, told, alive, lv, -, mem, -⟩ := a
  rw [h.free.rel.log] at hon
  obtain ⟨bare, m⟩ := h.free.rel.members i fun m => hon ((h.free.rel.corrupt i).2 m)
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
  obtain ⟨-, B, below, -⟩ := m.batches rid _ ready
  obtain ⟨_, _, root⟩ := h.fair.1.2 _ _ _ _ (congrArg signing mem)
  cases below.symm.trans root
  have task : W'.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  have body := h.kept.ready _ _ _ _ _ _ ready
  obtain ⟨_, _, _, _, _, body', a₁, a₂, a₃, pick⟩ := h.kept.told _ _ _ _ _ _ was
  cases body.symm.trans body'
  obtain ⟨e₁, rfl⟩ := HashInput.openers.inj (apart _ a₃ _ listed (a₂.symm.trans view))
  obtain ⟨-, -, rfl⟩ := HashInput.request.inj (apart _ a₁ _ waved.2.2.2.2 e₁)
  rw [m.secrets] at pick
  unfold Bodied
  rw [task, ← waved.2.1.2.1]
  exact ⟨body, Option.isSome_iff_exists.2 ⟨_, pick a y hy⟩⟩
theorem Listing.released (h : Listing G c l k H cl w) (fits : (setup E T N C).Fits) {f : Forgery types}
    (origin : f.origin = ⟨G.table.pk, committee T N⟩) (strict : G.mu f.msg ∉ (others c f.msg).map G.mu) {τ s}
    (m : (G.mu f.msg, τ, s) ∈ freed G.low.R G.low.N G.keys G.low.T cl) :
    τ ∈ Prod.fst '' releases F T N (blank k) c.log f.origin f.msg ∧ s ∈ pickedVal F T N G.ora c.log f.msg (blank k) f.origin := by
  obtain ⟨d, md, _, note, all, own, same⟩ := mem_freed.1 m
  obtain ⟨mu, rfl, rfl⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
  obtain ⟨takes, value, -⟩ := h.free.entered d md
  let r : Request types := ⟨⟨G.table.pk, committee T N⟩, d.W.task.set, f.msg, .inr (d.W.rid (links F T N C), d.W.tries)⟩
  have one {e} (me : e ∈ cl.1) (lock : e.lock G.low.T = d.lock G.low.T) (z : e.z G.low.T = d.z G.low.T) (holds : e.Holds G.keys G.low.T) :
      Finished F T N c.log ((links F T N C).hash (d.W.requestIn (links F T N C)), d.r, d.ls) e.a.party r ∧
        ∃ run, c.log.Started e.a.party run (.sign r) ∧ ((e.a.party, run, G.padsOf d), some 0) ∈ blank k := by
    obtain ⟨-, -, run, msg, o, o', z₁, z₂, first, v, second, third, entry⟩ := h.free.entered e me
    obtain ⟨eW, er, els, -⟩ := Wide.Input.z.inj z
    have pads : G.padsOf e = G.padsOf d := by rw [padsOf, padsOf, lock, z]
    rw [eW] at first v; rw [er] at second; rw [els] at third
    obtain rfl : msg = f.msg := by_contra fun ne =>
      strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, first, if_neg ne⟩, v.trans mu⟩)
    exact ⟨⟨⟨_, value⟩, run, z₁, z₂, ⟨_, _, first⟩, ⟨_, _, _, first, List.mem_singleton_self _⟩, second, third⟩,
      run, ⟨_, _, first⟩, List.mem_map_of_mem (pads ▸ entry holds)⟩
  have did (j : Party) (mem : j ∈ d.W.task.set) (hon : j ∉ C) : Graupel.Release.Released F T N ((blank k).map (·.1)) c.log
      ((links F T N C).hash (d.W.requestIn (links F T N C)), d.r, d.ls) (G.padsOf d) j r := by
    obtain ⟨e, me, rfl, lock, z, holds⟩ := all j (mem_sdiff.2 ⟨mem, hon⟩)
    obtain ⟨a, run, b, c⟩ := one me lock z holds
    exact ⟨a, run, b, List.mem_map_of_mem c⟩
  have good (j : Party) : (model F T N).Honest c.log f.origin j ↔ j ∉ C := by
    simp [Model.Honest, Log.Party, scheme, model, ← h.free.rel.corrupt]
  have enough : (model F T N).Enough c.log f.origin (Graupel.Release.Released F T N ((blank k).map (·.1)) c.log
      ((links F T N C).hash (d.W.requestIn (links F T N C)), d.r, d.ls) (G.padsOf d) · r) := by
    unfold Model.Enough
    refine le_trans (b := #d.W.task.set) (by rw [origin]; exact takes.1) (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
    · rw [origin]; exact mem_filter.2 ⟨mem_univ _, takes.2 j mem⟩
    · by_cases z : j ∈ C
      exacts [.inr fun y => (good j).1 y z, .inl (did j mem z)]
  refine ⟨⟨(_, 0), ⟨_, G.padsOf d, r, _, origin.symm, rfl, rfl, rfl, enough, fun j mem hon => did j mem ((good j).1 hon),
    _, (one md rfl rfl own).2⟩, rfl⟩, ?_⟩
  have some : (d.W.task.set \ C).Nonempty := Proof.Up.Setup.Fits.nonempty fits ⟨takes.2, takes.1⟩
  obtain ⟨e, me, least, lock, z, holds⟩ := all _ (min'_mem _ some)
  obtain ⟨⟨-, run, _, _, began, -, second, -⟩, -⟩ := one me lock z holds
  obtain ⟨eW, er, -, ei, -⟩ := Wide.Input.z.inj z
  obtain ⟨body, pick⟩ := h.bodied e me
  rw [eW] at body; rw [eW, er, ei] at pick
  have free : ReleasedOn F T N (blank k) c.log r d.r d.a.i := ⟨_, _, G.padsOf d, rfl, by rw [origin] at enough; exact enough,
    fun j mem hon => did j mem ((good j).1 (by rw [origin]; exact hon))⟩
  refine mem_points (a := d.a.i) h.free.rel.once began rfl second body ⟨origin.symm, rfl, free,
    least ▸ ⟨?_, fun j u => min'_le _ _ ?_⟩⟩ ?_
  · exact (mem_sdiff.1 (min'_mem _ some)).imp_right (good _).2
  · exact mem_sdiff.2 (u.imp_right (good _).1)
  · rw [h.free.rel.pub, show Hops.Core.muOf (fun y => G.ora (.H y)) G.table.pk f.msg = d.W.mu from mu.symm]
    have right := h.fair.2 _ note
    rw [show (G.low.up w).1.1.A = G.table.A from rfl] at right
    exact (G.point_eq pick).trans right
/-- The weight of the output's hint is at most 55. -/
abbrev Light (f : Forgery types) : Prop := weight f.sig.h ≤ 55
/-- A list that wins the ideal game wins the game below. -/
theorem list_last (d : G.Dealt) (fits : (setup E T N C).Fits) (h : Listing G c l k H cl w) (f : Forgery types) (light : Light f) :
    G.leftList.fin f ((c, l), blank k) ≤ G.rightList.fin f (H, G.low.booked (G.low.up w) cl) := by
  rw [list_fin]
  by_cases win : G.WinsList c l (blank k) f
  swap
  · simp [win]
  obtain ⟨⟨prot, new⟩, apart, strict⟩ := win
  have origin := h.free.rel.origin prot
  rw [h.free.rel.pub] at strict new
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.listing_fin w _ cl
    (fun x a y b => no_clash apart (h.free.rel.global.inputs x a) (h.free.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.free.rel.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Outruns (freed G.low.R G.low.N G.keys G.low.T cl) (G.mu f.msg) (unpack f.sig.ct) :=
    new.imp (fun ⟨e, a, b⟩ => ⟨e, a, fun τ u => b (h.released fits origin strict u).2⟩)
      (Set.ncard_le_ncard (fun τ u => u.elim fun s u => (h.released fits origin strict u).1) (Set.toFinite _)).trans_lt
  exact (congrArg (PMF.pure · true) (decide_eq_true ⟨_, rfl, yes⟩)).trans (PMF.pure_apply_self _)

/-! ## The run after the change -/
variable (G) in
abbrev left := (recording F T N C true).fix G.cells
variable (G) in
abbrev right := G.low.listing.under (silent F T N C) G.side
theorem left_ask (x Φ) : avg ((left G).host x ((κ, c, l), k)) Φ =
    avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, (κ, r.2), entries F T N Opens κ c x r.1 ++ k) :=
  (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (Tamper.left_host G x κ (c, l)))))).trans
    ((Hyb.avg_map ..).trans (Hyb.avg_map ..))
theorem left_fin (f) : (left G).fin f ((κ, c, l), k) = G.leftList.fin f ((c, l), blank k) := rfl
theorem list_move (d : G.Sound) (ok : κ.ok = G.keys.x') (h : Listing G c l k H cl w) (x : Move (scheme F T N))
    (Φ : x.Reply × (Keys × Config (scheme F T N) × Seen E) × List Entry → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l' k', ¬ Apart F l' → Φ (r, (κ, c', l'), k') = 0)
    (next : ∀ r c' l' k' H' cl' w', Listing G c' l' k' H' cl' w' →
      Φ (r, (κ, c', l'), k') ≤ Φ' (r, H', G.low.booked (G.low.up w') cl')) :
    avg ((left G).host x ((κ, c, l), k)) Φ ≤ avg (G.rightList.host x (H, G.low.booked (G.low.up w) cl)) Φ' := by
  refine (left_ask ..).trans_le ?_
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x _ fun r c' l' u => dead r c' l' _ u).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if G.Began r.2.1 r.2.2 ∧ G.Kept r.2.1 r.2.2 ∧ Stable c r.2.1 then
      Φ (r.1, (κ, r.2), entries F T N Opens κ c x r.1 ++ k) else 0)
    (avg_le_avg fun r m => (if_pos ⟨h.free.began.move x r m, h.kept.move x r m⟩).ge) ((move_le d h.free.rel x _
      (fun r => ⨅ cl' : Book (setup E T N C), ⨅ _ : (H.log.events ⊆ r.2.1.log.events ∧
        ∀ d ∈ cl'.1, d ∈ cl.1 ∨ Closes H r.2.1 w.mem x r.1 d) ∧ G.low.Fair r.2.2 cl'.2, Φ' (r.1, r.2.1, G.low.booked r.2.2 cl'))
      (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' _ u)).trans (ite_self 0)) fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun cl' ⟨⟨sub, new⟩, f⟩ => next _ _ _ _ _ _ _ ⟨⟨h', b.1, fun e m => h'.log ▸ ?_⟩, b.2.1, f, fun e m => ?_⟩
    · exact (new e m).elim (fun m => (h.free.entered e m).mono (h.free.rel.log ▸ sub) (List.subset_append_right ..))
        (h.free.added ok apart sub)
    · exact ((new e m).elim (h.bodied e) (h.added apart)).imp_left (b.2.2 _ _ _)
  · refine le_of_le_of_eq ?_ (avg_under G.low.listing (Graupel.toWide F T N C) G.side x H _ Φ').symm
    exact (avg_under G.low.beneath (Graupel.toWide F T N C) G.side x H _ _).trans_le
      (thinning_lists x H (fun (r : x.Reply × Holding F T N) t => Φ' (r.1, r.2, t)) _ cl h.fair)
theorem list_dead (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l k, ¬ Apart F l → Hop.val (left G).host (left G).fin p ((κ, c, l), k) = 0 := by
  induction p with
  | ret a => exact fun c l k u => (val_ret ..).trans ((left_fin a).trans ((list_fin a).trans
      (by simp [show ¬ G.WinsList c l (blank k) a from fun v => u v.2.1])))
  | draw q f ih => exact fun c l k u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l k u)).trans (avg_const ..))
  | ask x f ih => exact fun c l k u => (val_ask ..).trans ((left_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' _ v))
theorem list_run (d : G.Dealt) (fits : (setup E T N C).Fits) (ok : κ.ok = G.keys.x')
    (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) (light : Leaves Light p) :
    ∀ c l k H cl w, Listing G c l k H cl w → Hop.val (left G).host (left G).fin p ((κ, c, l), k) ≤
      Hop.val G.rightList.host G.rightList.fin p (H, G.low.booked (G.low.up w) cl) := by
  induction p with
  | ret a => exact fun c l k H cl w h => (val_ret ..).trans_le ((left_fin a).trans_le
      ((list_last d fits h a light).trans_eq (val_ret ..).symm))
  | draw q f ih =>
    exact fun c l k H cl w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (light b) c l k H cl w h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    exact fun c l k H cl w h => (val_ask ..).trans_le ((list_move d.sound ok h x _ _
      (fun r c' l' k' v => list_dead (f r) c' l' k' v) fun r c' l' k' H' cl' w' h' => ih r (light r) c' l' k' H' cl' w' h').trans_eq
        (val_ask ..).symm)
end

/-! ## The two games at one family of tables -/
theorem listing_ask {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {G : Mirror.Low C S} (y)
    (quiet : ∀ T m, answering G.R G.N T y m = (·, []) <$> Wide.answer G.R G.N T y m) (u l Φ) :
    avg (G.listing.host y (G.booked u l)) Φ =
      avg (G.beneath.host y u) fun r => Φ (r.1, G.booked r.2 (closings u.1.2 y ++ l.1, l.2)) :=
  (avg_under ..).trans ((val_map ..).trans ((congrArg (val _ _ · _) (quiet ..)).trans ((val_map ..).trans
    ((avg_under G.ops _ _ y u.1 u.2 fun r => Φ (r.1, G.booked r.2 (closings u.1.2 y ++ l.1, l.2))).trans (val_map ..)).symm)))
variable (G : Ground F T N C)
theorem left_start (X) : avg (left G).first X = avg (Tamper.left G).first fun y => X (y.1, y.2, []) :=
  (congrArg (avg · X) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem list_relay (z : Oracle) (Y) (u l) :
    Hop.val (Up.beside G.side G.low.listing.host) Y (relay T N C z) (G.low.booked u l) = Y (G.ora z) (G.low.booked u l) := by
  have top (z Y) : Hop.val (Up.beside G.side G.low.listing.host) Y (call (Sum.inl (Wide.Call.ora z))) (G.low.booked u l) =
      Y (G.below z) (G.low.booked u l) := (val_call (Up.beside G.side G.low.listing.host) (Sum.inl (Wide.Call.ora z)) ..).trans
    ((listing_ask _ (fun _ _ => rfl) ..).trans (below_ora ..))
  cases z
  case coinCommit tid i o => exact (val_map ..).trans (top (.inr (.coin tid i, o)) _)
  case wCommit rid a i o => exact (val_map ..).trans (top (.inr (.w rid a i, o)) _)
  case gate => exact (val_call (Up.beside G.side G.low.listing.host) (Sum.inr _) ..).trans (avg_pure ..)
  all_goals exact top ..
theorem right_first (Y) : avg (right G).first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    avg (unif (Party × Party → Key)) fun K =>
      let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a
      let t := Table.above ⟨κ.table.toPublic, G.ora (.expandA κ.table.rho), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩
      let s := dealt F T N t z.1 K
      Y ((t, fun i => if i ∈ C then some (s i) else none), ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩,
        G.low.booked (waiting G κ z.2) ([], [])) := by
  refine (first_under ..).trans ((Mirror.Low.listing_first ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((list_relay G _ _ ((κ.table, _), _) ([], [])).trans ((val_bind ..).trans
    ((list_relay G _ _ ((κ.table, _), _) ([], [])).trans ((val_bind ..).trans ((list_relay G _ _ ((κ.table, _), _) ([], [])).trans ?_)))))
  exact (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => val_pure ..)))
theorem val_right (q) (s : Holding F T N × G.low.listing.σ) : val G.rightList.host G.rightList.fin q s = val (right G).host (right G).fin q s :=
  val_first _ (Graupel.toWide F T N C) _ _ q s
theorem left_ora (z s) : (left G).host (.oracle z) s = .pure (G.ora z, s) := by
  obtain ⟨⟨κ, c, l⟩, k⟩ := s
  exact pure_of_avg fun Φ => (left_ask ..).trans ((congrArg (avg · _) (Up.host_on ..)).trans (avg_pure ..))
theorem right_ora (z H u l) : (right G).host (.oracle z) (H, G.low.booked u l) = .pure (G.ora z, H, G.low.booked u l) :=
  pure_of_avg fun _ => (avg_under ..).trans ((val_map _ _ (relay T N C z) (·, _) _).trans (list_relay ..))
abbrev leftMove (d : Change) (s : (left G).σ) : PMF (Bool × (left G).σ) :=
  .pure (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, s.1.2.2), s.2)
/-- What the move mv of the game below does at the change. -/
def Carries (mv : Change → (right G).σ → PMF (Bool × (right G).σ)) : Prop :=
  ∀ d H κ z (Φ : Bool × (right G).σ → ℝ≥0∞), avg (mv d (H, G.low.booked (waiting G κ z) ([], []))) Φ = Φ (d.passes κ,
    d.holding F T N C H, (((d.low κ).table, (floor E T N C).mem), [], []),
    ((d.low κ, (Mirror.held E T N C, d.records E T N C κ z), []), fun _ => .new, fun _ => none), [])
variable {G} {mv : Change → (right G).σ → PMF (Bool × (right G).σ)} (fits : (setup E T N C).Fits) (move : Carries G mv)
include fits move
theorem changed_le (κ : Keys) (a K d q) (light : Leaves Light q) :
    let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    avg (leftMove G d ((κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩, []), []))
        (after (left G) q) ≤
      avg (mv d (⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table z.1 K, fun _ => ⟨0, 0⟩⟩,
        G.low.booked (waiting G κ.below z.2) ([], []))) (after (right G) q) := by
  intro z
  refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (move ..).symm)
  by_cases ok : Short (d.moved κ)
  swap; · exact (if_neg (by simpa using ok)).trans_le zero_le
  refine (if_pos (decide_eq_true ok)).trans_le (le_of_le_of_eq ?_ (if_pos (decide_eq_true ok)).symm)
  have sound : (changed G d κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2
    ⟨_, congrArg (Option.map (d.share C (ringElement κ.ok) j)) (if_pos ⟨rfl, rfl, a, b⟩)⟩, Ground.held_e.2,
    (changed_T G d κ a K).symm ▸ Short.low T N C (κ := d.low κ.below) ok⟩
  have cells : (changed G d κ a K).cells = G.cells := by funext z; rcases z with z | ⟨_, z⟩ <;> cases z <;> rfl
  have low : (changed G d κ a K).low.cells = G.low.cells := by funext z; cases z <;> rfl
  have start : Listing (changed G d κ a K) (d.config F T N C κ ⟨⟨κ.table, C.toList.map .corrupt⟩,
      dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩) [] [] (d.holding F T N C ⟨⟨κ.table, C.toList.map .corrupt⟩,
      dealt F T N κ.table z.1 K, fun _ => ⟨0, 0⟩⟩) ([], []) (floor E T N C) := by
    refine ⟨⟨rel_changed G d κ a K, ⟨nofun, nofun, fun _ _ _ _ _ _ _ _ _ _ _ m => ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => ?_⟩, nofun⟩,
      ⟨fun _ _ u => (u rfl).elim, fun _ _ _ _ _ _ m => ?_, fun _ _ _ _ m => ?_, nofun, nofun, nofun, nofun⟩,
      ⟨⟨fun _ _ => rfl, nofun⟩, nofun⟩, nofun⟩
    all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  refine le_of_eq_of_le (congrArg (fun g => val ((recording F T N C true).fix g).host ((recording F T N C true).fix g).fin _ _)
    cells.symm) ((list_run (κ := κ) sound fits rfl q light _ _ _ _ _ _ start).trans_eq ?_)
  refine (congrArg (fun g =>
    let M := (Mirror.Low.listingOn (rosters E T N C) (links F T N C) 0 G.stream g).under (Graupel.toWide F T N C) G.side
    val M.host M.fin _ (_, ((_, _), _), (_, _), _)) low).trans ?_
  exact val_right G ..
/-- From states that agree with the first ones once a change is made. -/
theorem early_le (κ : Keys) (a K g H) :
    let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    (∀ d : Change, d.config F T N C κ g =
      d.config F T N C κ ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩) →
    (∀ d : Change, d.holding F T N C H =
      d.holding F T N C ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table z.1 K, fun _ => ⟨0, 0⟩⟩) → ∀ q, Leaves Light q →
    let M := (left G).late Move.isOracle (refusal F T N) (leftMove G); let M' := (right G).late Move.isOracle (refusal F T N) mv
    val M.host M.fin q (none, (κ, g, []), []) ≤ val M'.host M'.fin q (none, H, G.low.booked (waiting G κ.below z.2) ([], [])) := by
  intro z e e' q light
  refine (Tamper.early_le Move.isOracle (refusal F T N) (M := left G) (M' := right G) (c := 1) (e := 0)
    (fun s u => s = ((κ, g, []), []) ∧ u = (H, G.low.booked (waiting G κ.below z.2) ([], []))) (Leaves Light) (fun x s u hx h => ?_)
    (fun d s u q h light => le_of_le_of_eq ?_ ((add_zero _).trans (one_mul _)).symm) (Leaves Light) (fun _ _ _ h b _ => h b)
    (fun _ _ h => h) (fun _ => Phase.leaves_erase) q light ⟨rfl, rfl⟩).trans_eq ((add_zero _).trans (one_mul _))
  · obtain ⟨rfl, rfl⟩ := h
    rcases x with y | _ | _ | _ <;> try cases hx
    exact ⟨G.ora y, left_ora G y _, right_ora G y _ _ _⟩
  · obtain ⟨rfl, rfl⟩ := h
    refine le_of_eq_of_le (congrArg (fun c => avg (PMF.pure (decide (Short (d.moved κ)), (κ, c, []), [])) (after (left G) q)) (e d))
      ((changed_le fits move κ a K d q light).trans_eq ((move ..).trans (Eq.trans ?_ (move d H κ.below z.2 _).symm)))
    exact congrArg (fun h => after (right G) q (_, h, _)) (e' d).symm
theorem worth_le (A : Adversary F T N) (light : ∀ x, Leaves Light (A x)) :
    ((left G).late Move.isOracle (refusal F T N) (leftMove G)).worth A ≤ ((right G).late Move.isOracle (refusal F T N) mv).worth A := by
  refine ((worth_late ..).trans ((left_start G _).trans (left_first G _))).trans_le
    (le_of_le_of_eq ?_ ((worth_late ..).trans (right_first G _)).symm)
  rw [← G.keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => avg_le_avg fun K _ => ?_
  have e : (fun i => if i ∈ C then some (dealt F T N κ.table (Mirror.shares T κ a) K i) else none) = fun i => if i ∈ C then
      some (dealt (E := E) F T N κ.table ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none := by
    funext i
    split_ifs with u
    · exact congrArg (fun x : RQ => some (dealt F T N κ.table (fun _ => x) K i)) (if_pos u).symm
    · rfl
  refine (early_le fits move κ a K _ _ (fun _ => rfl) (fun _ => rfl) _ (light _)).trans_eq ?_
  rw [e]
  exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    let M := (right G).late Move.isOracle (refusal F T N) mv
    val M.host M.fin (A (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))
      (none, ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, G.low.booked (waiting G κ.below z.2) ([], [])))
    (G.keyGen_table m).symm
omit fits move
variable (g : (z : Joint F T N C) → (Graupel.stored F T N C).V z) (κ₀ : Up.Keys engine)
theorem under_fix : Game.fix (under F T N C) (fun z => g (.inr z)) = (ground g κ₀).low.listing :=
  (fix_comp ..).trans (congrArg₂ (fun X h => Up.Fix.under X (Graupel.Release.Marks.control (rosters E T N C) (links F T N C) caps) h)
    ((fix_comp ..).trans (congrArg (Up.Fix.under _ (kept F T N C)) (funext fun z => by cases z <;> rfl))) (funext fun e => e.elim))
theorem stored_fix (A : Adversary F T N) : ((stored F T N C).fix g).worth A =
    ((right (ground g κ₀)).late Move.isOracle (refusal F T N) fun d s => fixed g (raise (sent F T N C d s))).worth A :=
  (congrArg (Up.Fix.worth · A) (fix_late ((silent F T N C).comp (under F T N C)) Move.isOracle (refusal F T N)
    (sent F T N C) g)).trans (late_of_eq ((fix_comp (silent F T N C) (under F T N C) g).trans
    (congrArg (fun X => Up.Fix.under X (silent F T N C) _) (under_fix g κ₀))) _ _ _ _ HEq.rfl A)
theorem sent_fix : Carries (ground g κ₀) fun d s => fixed g (raise (sent F T N C d s)) := fun d H κ z Φ => by
  refine (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_bind ..)).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (Up.fixed_right ..)).trans ((host_of_eq (under_fix g κ₀) (.pass (.add 0)) _
    ((ground g κ₀).low.booked (waiting (ground g κ₀) (d.low κ) (d.records E T N C κ z)) ([], [])) HEq.rfl _ _ HEq.rfl).trans ?_)
  exact (listing_ask _ (fun _ _ => rfl) ..).trans (((ground g κ₀).below_add (d.low κ) (d.records E T N C κ z) _).trans (avg_pure ..))
omit g κ₀
variable (G) in
theorem ideal_fix (A : Adversary F T N) :
    ((ideal F T N C true).fix G.cells).worth A = ((left G).late Move.isOracle (refusal F T N) (leftMove G)).worth A :=
  (congrArg (Up.Fix.worth · A) (fix_late (recording F T N C true) Move.isOracle (refusal F T N) (fun (d : Change) s =>
    pure (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, s.1.2.2), s.2)) G.cells)).trans
      (late_of_eq rfl _ _ _ _ HEq.rfl A)
end Graupel.Tamper.Strong.Mirrored
namespace Graupel.Tamper.Strong
open Graupel.Mirror Graupel.Proof.Two
theorem mirrors : Mirrors := fun E F T N C A tn most few light => by
  have := countable_joint F T N C
  refine le_trans ?_ ((Mirrored.stored_eq F T N C A).trans_le ((Moment.renames.1 ..).symm.trans_le (Mirrored.streamed F T N C _)))
  refine Up.compare' (ν := (Graupel.stored F T N C).ν) (Γ := ideal F T N C true)
    ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩ (.self (Mirrored.stored F T N C)) A A fun g => ?_
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Up.start engine)).support_nonempty
  have a := (Mirrored.ideal_fix (ground g κ) A).trans_le ((Mirrored.worth_le (Two.Actual.fits _ _ _ E.host T N C tn most few)
    (Mirrored.sent_fix g κ) A light).trans_eq (Mirrored.stored_fix g κ A).symm)
  rw [← left_fix g κ] at a
  exact a
end Graupel.Tamper.Strong
