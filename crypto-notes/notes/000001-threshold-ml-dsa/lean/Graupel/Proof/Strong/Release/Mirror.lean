import Graupel.Proof.Release.Mirror
import Graupel.Proof.Strong.Release.MirrorRight
import Graupel.Proof.Strong.Release.Picks
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel: an attempt that is released below is released in the log and the record above, with the same point -/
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
open Graupel.Release (Closing Entry closings entries)
open Graupel.Release.Marks (Mark Book marked freed mem_freed Outruns releases ReleasedOn)
open Graupel.Release.Marks.Up (Beyond pointVal pickedVal mem_points fixed_beyond)
open Graupel.OneMore (unpack)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}

namespace Ground
variable (G : Ground F T N C)
/-- The last message d stands for steps W1, W2 and W3 of one run in the log. If its ciphertexts hold the reported value
and an accepting bit, the record k lists it with its hash. -/
def Listed (events : List (Event (scheme F T N))) (k : List Mark) (d : Closing (setup E T N C)) : Prop :=
  let view := (links F T N C).hash (d.W.requestIn (links F T N C))
  (T ≤ #d.W.task.set ∧ ∀ j ∈ d.W.task.set, j.val < N) ∧ (d.ls d.a.i).isSome ∧ ∃ run msg o o' z z',
    Event.step (S := scheme F T N) d.a.party run (.inl (.sign ⟨⟨G.table.pk, committee T N⟩, d.W.task.set, msg,
      .inr (d.W.rid (links F T N C), d.W.tries)⟩)) (Output.openers view o o') [.release view] ∈ events ∧ G.mu msg = d.W.mu ∧
    Event.step (S := scheme F T N) d.a.party run (.inr (Input.openers d.r)) (Output.valueShares z) [] ∈ events ∧
    Event.step (S := scheme F T N) d.a.party run (.inr (Input.values d.ls)) (Output.responseShares z') [] ∈ events ∧
    (d.Holds G.keys G.low.T → ((d.a.party, run, G.padsOf d), some d.o.1) ∈ k)
/-- The log gives the bodies of the last message d, and its openers pass their tests. -/
def Bodied (c : Config (scheme F T N)) (d : Closing (setup E T N C)) : Prop :=
  bodiesOf F T N c.log d.a.party (d.W.rid (links F T N C)) = some d.W.reply ∧
    (pickVal G.ora G.table.A d.W.mu d.W.task.set (d.W.rid (links F T N C)) d.W.reply d.r d.a.i).isSome
structure Listing (c : Config (scheme F T N)) (l : Seen E) (k : List Mark) (H : Holding F T N) (cl : Book (setup E T N C))
    (w : Under E T N C) : Prop where
  (rel : G.Rel c l H w) (began : G.Began c l) (shares : G.TrueShares c) (kept : G.Kept c l) (fair : G.low.Fair (G.low.up w) cl.2)
  entered : ∀ d ∈ cl.1, G.Listed c.log.events k d ∧ G.Bodied c d
theorem point_eq {A W x a} (h : (pickVal G.ora A W.mu W.task.set (W.rid (links F T N C)) W.reply x a).isSome) :
    pointVal G.ora A W.mu W.task.set (W.rid (links F T N C)) W.reply x a = G.low.pointAt A W x a := by
  unfold pickVal openVal at h
  unfold pointVal openVal
  dsimp only at h ⊢
  split_ifs at h ⊢
  · refine (congrArg (fun t => Release.Marks.spotOf G.low.top A W.mu ((W.reply a).1 - t)) (sum_congr rfl fun j m => ?_) :)
    exact congrArg (fun y : Option (Digest × Rounded) => (y.map (·.2)).getD 0) (if_pos m)
  · cases h
variable {G} {c : Config (scheme F T N)} {l : Seen E} {k k' : List Mark} {H H' : Holding F T N} {cl : Book (setup E T N C)}
  {w : Under E T N C}
theorem Listed.mono {a b d} (h : G.Listed a k d) (sub : a ⊆ b) (sub' : k ⊆ k') : G.Listed b k' d :=
  let ⟨p, q, run, msg, o, o', z, z', u, v, x, y, e⟩ := h
  ⟨p, q, run, msg, o, o', z, z', sub u, v, sub x, sub y, fun t => sub' (e t)⟩
theorem Listing.added (h : G.Listing c l k H cl w) (fits : (setup E T N C).Fits) (apart : Apart F l)
    (sub : H.log.events ⊆ H'.log.events) {x r d} (a : Closes H H' w.mem x r d) :
    G.Listed H'.log.events (marked F T N c (entries F T N c x r) ++ k) d ∧ G.Bodied c d := by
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
  obtain ⟨started, B, below, batched, -⟩ := m.batches rid _ ready
  obtain ⟨_, _, root⟩ := h.fair.1.2 _ _ _ _ (congrArg signing mem)
  cases below.symm.trans root
  have takes : Takes T N t := by
    have := started.2.2.1
    unfold Takes at this ⊢
    rwa [waved.2.1.same apart batched]
  obtain ⟨v₁, o', z', ⟨I, msg, v₀, u, u', first, hv₁, seen⟩, second, hv, seen'⟩ := h.began.told _ _ _ _ _ _ was
  rw [m.secrets] at first hv₁ seen
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (apart _ seen' _ listed (hv.symm.trans view))
  obtain ⟨-, rfl, mu⟩ := HashInput.request.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm)
  have task : W'.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  refine ⟨⟨by rw [Takes, ← task] at takes; exact takes, Option.isSome_iff_exists.2 ⟨l', value⟩, run, msg, u, u', z', z, sub ?_, mu,
    sub second, ev, fun holds => List.mem_append_left _ ?_⟩, ?_⟩
  · show Event.step i run (.inl (.sign ⟨_, W'.task.set, msg, .inr (W'.rid (links F T N C), W'.tries)⟩)) _ _ ∈ _
    rw [task, ← waved.2.1.2.1]
    exact first
  · have opens : Release.Opens c.state t.signers (G.secrets i) a y l' := by
      unfold Release.Opens Release.plaintext
      rw [h.shares.phase fits takes, h.shares.phase fits takes]
      exact holds
    refine List.mem_map.2 ⟨_, ?_, Prod.ext rfl ?_⟩
    · simp only [entries, was, m.secrets]
      refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
      rw [hy, show ls a = some l' from value, view]
      exact if_pos opens
    · show Release.Marks.hashAt (c.state i) run a = _
      simp only [Release.Marks.hashAt, was, hy, Option.map_some]
  · have body := h.kept.ready _ _ _ _ _ _ ready
    obtain ⟨_, _, _, _, _, body', a₁, a₂, a₃, pick⟩ := h.kept.told _ _ _ _ _ _ was
    cases body.symm.trans body'
    obtain ⟨e₁, rfl⟩ := HashInput.openers.inj (apart _ a₃ _ listed (a₂.symm.trans view))
    obtain ⟨-, -, rfl⟩ := HashInput.request.inj (apart _ a₁ _ waved.2.2.2.2 e₁)
    rw [m.secrets] at pick
    unfold Bodied
    rw [task, ← waved.2.1.2.1]
    exact ⟨body, Option.isSome_iff_exists.2 ⟨_, pick a y hy⟩⟩
theorem Listing.released (h : G.Listing c l k H cl w) (fits : (setup E T N C).Fits) {f : Forgery types}
    (origin : f.origin = ⟨G.table.pk, committee T N⟩) (strict : G.mu f.msg ∉ (others c f.msg).map G.mu) {τ s}
    (m : (G.mu f.msg, τ, s) ∈ freed G.low.R G.low.N G.keys G.low.T cl) :
    τ ∈ Prod.fst '' releases F T N k c.log f.origin f.msg ∧ s ∈ pickedVal F T N G.ora c.log f.msg k f.origin := by
  obtain ⟨d, md, _, note, all, own, same⟩ := mem_freed.1 m
  obtain ⟨mu, rfl, rfl⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
  obtain ⟨⟨takes, value, -⟩, -⟩ := h.entered d md
  let r : Request types := ⟨⟨G.table.pk, committee T N⟩, d.W.task.set, f.msg, .inr (d.W.rid (links F T N C), d.W.tries)⟩
  have one {e} (me : e ∈ cl.1) (lock : e.lock G.low.T = d.lock G.low.T) (z : e.z G.low.T = d.z G.low.T) (holds : e.Holds G.keys G.low.T) :
      Finished F T N c.log ((links F T N C).hash (d.W.requestIn (links F T N C)), d.r, d.ls) e.a.party r ∧
        ∃ run, c.log.Started e.a.party run (.sign r) ∧ ((e.a.party, run, G.padsOf d), some e.o.1) ∈ k := by
    obtain ⟨-, -, run, msg, o, o', z₁, z₂, first, v, second, third, entry⟩ := (h.entered e me).1
    obtain ⟨eW, er, els, -⟩ := Wide.Input.z.inj z
    have pads : G.padsOf e = G.padsOf d := by rw [padsOf, padsOf, lock, z]
    rw [eW] at first v; rw [er] at second; rw [els] at third
    obtain rfl : msg = f.msg := by_contra fun ne =>
      strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, first, if_neg ne⟩, v.trans mu⟩)
    exact ⟨⟨⟨_, value⟩, run, z₁, z₂, ⟨_, _, first⟩, ⟨_, _, _, first, List.mem_singleton_self _⟩, second, third⟩,
      run, ⟨_, _, first⟩, pads ▸ entry holds⟩
  have did (j : Party) (mem : j ∈ d.W.task.set) (hon : j ∉ C) : Release.Released F T N (k.map (·.1)) c.log
      ((links F T N C).hash (d.W.requestIn (links F T N C)), d.r, d.ls) (G.padsOf d) j r := by
    obtain ⟨e, me, rfl, lock, z, holds⟩ := all j (mem_sdiff.2 ⟨mem, hon⟩)
    obtain ⟨a, run, b, c⟩ := one me lock z holds
    exact ⟨a, run, b, List.mem_map_of_mem c⟩
  have good (j : Party) : (model F T N).Honest c.log f.origin j ↔ j ∉ C := by
    simp [Model.Honest, Log.Party, scheme, model, ← h.rel.corrupt]
  have enough : (model F T N).Enough c.log f.origin (Release.Released F T N (k.map (·.1)) c.log
      ((links F T N C).hash (d.W.requestIn (links F T N C)), d.r, d.ls) (G.padsOf d) · r) := by
    unfold Model.Enough
    refine le_trans (b := #d.W.task.set) (by rw [origin]; exact takes.1) (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
    · rw [origin]; exact mem_filter.2 ⟨mem_univ _, takes.2 j mem⟩
    · by_cases z : j ∈ C
      exacts [.inr fun y => (good j).1 y z, .inl (did j mem z)]
  refine ⟨⟨(_, d.o.1), ⟨_, G.padsOf d, r, _, origin.symm, rfl, rfl, rfl, enough, fun j mem hon => did j mem ((good j).1 hon),
    _, (one md rfl rfl own).2⟩, rfl⟩, ?_⟩
  have some : (d.W.task.set \ C).Nonempty := Up.Setup.Fits.nonempty fits ⟨takes.2, takes.1⟩
  obtain ⟨e, me, least, lock, z, holds⟩ := all _ (min'_mem _ some)
  obtain ⟨⟨-, run, _, _, began, -, second, -⟩, -⟩ := one me lock z holds
  obtain ⟨eW, er, -, ei, -⟩ := Wide.Input.z.inj z
  obtain ⟨body, pick⟩ := (h.entered e me).2
  rw [eW] at body; rw [eW, er, ei] at pick
  have free : ReleasedOn F T N k c.log r d.r d.a.i := ⟨_, _, G.padsOf d, rfl, by rw [origin] at enough; exact enough,
    fun j mem hon => did j mem ((good j).1 (by rw [origin]; exact hon))⟩
  refine mem_points (a := d.a.i) h.rel.once began rfl second body ⟨origin.symm, rfl, free,
    least ▸ ⟨?_, fun j u => min'_le _ _ ?_⟩⟩ ?_
  · exact (mem_sdiff.1 (min'_mem _ some)).imp_right (good _).2
  · exact mem_sdiff.2 (u.imp_right (good _).1)
  · rw [h.rel.pub, show Hops.Core.muOf (fun y => G.ora (.H y)) G.table.pk f.msg = d.W.mu from mu.symm]
    have right := h.fair.2 _ note
    rw [show (G.low.up w).1.1.A = G.table.A from rfl] at right
    exact (G.point_eq pick).trans right

/-! ## The last step -/
variable (G) in
def leftList := (Release.Marks.ideal F T N C true).fix G.cells
variable (G) in
def rightList := G.low.listing.under (toWide F T N C) G.side
variable (G) in
/-- What a win of the ideal game means. -/
def WinsList (c : Config (scheme F T N)) (l : Seen E) (k : List Mark) (f : Forgery types) : Prop :=
  let μ := Hops.Core.muOf (hashOf G.low.top) c.log.pub.pk
  Beyond F T N G.ora c.log k f ∧ Apart F l ∧ μ f.msg ∉ (others c f.msg).map μ
theorem list_fin (f : Forgery types) : G.leftList.fin f ((c, l), k) = PMF.pure (decide (G.WinsList c l k f)) true := by
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Oracle.H y))) (hashOf G.low.top y) := fun _ => rfl
  have test : fixed G.cells ((Release.Marks.beyondGoal F T N k f c).via fun z => call (Sum.inl z)) =
      .pure (Beyond F T N G.ora c.log k f) := (fixed_inl ..).trans (fixed_beyond ..)
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed ((Yields.of_fixed test).bind
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _)))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
/-- A list that wins the ideal game wins the game below. -/
theorem list_last (d : G.Dealt) (fits : (setup E T N C).Fits) (h : G.Listing c l k H cl w) (f : Forgery types)
    (light : weight f.sig.h ≤ 55) :
    G.leftList.fin f ((c, l), k) ≤ G.rightList.fin f (H, G.low.booked (G.low.up w) cl) := by
  rw [list_fin]
  by_cases win : G.WinsList c l k f
  swap
  · simp [win]
  obtain ⟨⟨prot, new⟩, apart, strict⟩ := win
  have origin := h.rel.origin prot
  rw [h.rel.pub] at strict new
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.listing_fin w _ cl
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Outruns (freed G.low.R G.low.N G.keys G.low.T cl) (G.mu f.msg) (unpack f.sig.ct) :=
    new.imp (fun ⟨e, a, b⟩ => ⟨e, a, fun τ u => b (h.released fits origin strict u).2⟩)
      (Set.ncard_le_ncard (fun τ u => u.elim fun s u => (h.released fits origin strict u).1) (Set.toFinite _)).trans_lt
  exact (congrArg (PMF.pure · true) (decide_eq_true ⟨_, rfl, yes⟩)).trans (PMF.pure_apply_self _)

open Graupel.Proof.Two.Up (start)
/-! ## The run of the adversary -/
theorem list_ask (x Φ) : avg (G.leftList.host x ((c, l), k)) Φ =
    avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, r.2, marked F T N c (entries F T N c x r.1) ++ k) := by
  refine Eq.trans ?_ (congrArg (avg · _) (Up.host_on ..)).symm
  exact (congrArg (avg · Φ) ((Up.host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem list_move (d : G.Sound) (fits : (setup E T N C).Fits) (h : G.Listing c l k H cl w) (x : Move (scheme F T N))
    (Φ : x.Reply × (Config (scheme F T N) × Seen E) × List Mark → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l' k', ¬ Apart F l' → Φ (r, (c', l'), k') = 0)
    (next : ∀ r c' l' k' H' cl' w', G.Listing c' l' k' H' cl' w' → Φ (r, (c', l'), k') ≤ Φ' (r, H', G.low.booked (G.low.up w') cl')) :
    avg (G.leftList.host x ((c, l), k)) Φ ≤ avg (G.rightList.host x (H, G.low.booked (G.low.up w) cl)) Φ' := by
  refine (list_ask ..).trans_le ?_
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x _ fun r c' l' u => dead r c' l' _ u).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if (G.Began r.2.1 r.2.2 ∧ G.TrueShares r.2.1) ∧
      G.Kept r.2.1 r.2.2 ∧ Stable c r.2.1 then Φ (r.1, r.2, marked F T N c (entries F T N c x r.1) ++ k) else 0)
    (avg_le_avg fun r m => (if_pos ⟨⟨h.began.move x r m, h.shares.move x r m⟩, h.kept.move x r m⟩).ge) ((move_le d h.rel x _
      (fun r => ⨅ cl' : Book (setup E T N C), ⨅ _ : (H.log.events ⊆ r.2.1.log.events ∧
        ∀ d ∈ cl'.1, d ∈ cl.1 ∨ Closes H r.2.1 w.mem x r.1 d) ∧ G.low.Fair r.2.2 cl'.2, Φ' (r.1, r.2.1, G.low.booked r.2.2 cl'))
      (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' _ u)).trans (ite_self 0)) fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun cl' ⟨⟨sub, new⟩, f⟩ => next _ _ _ _ _ _ _ ⟨h', b.1.1, b.1.2, b.2.1, f, fun e m => ?_⟩
    refine And.imp (fun u => h'.log ▸ u) (fun u => ⟨b.2.2 _ _ _ u.1, u.2⟩) ((new e m).elim (fun m => (h.entered e m).imp_left
      fun u => u.mono (h.rel.log ▸ sub) (List.subset_append_right ..)) (h.added fits apart sub))
  · refine le_of_le_of_eq ?_ (avg_under G.low.listing (toWide F T N C) G.side x H _ Φ').symm
    exact (avg_under G.low.beneath (toWide F T N C) G.side x H _ _).trans_le
      (thinning_lists x H (fun (r : x.Reply × Holding F T N) t => Φ' (r.1, r.2, t)) _ cl h.fair)
theorem list_dead (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l k, ¬ Apart F l → Hop.val G.leftList.host G.leftList.fin p ((c, l), k) = 0 := by
  induction p with
  | ret a => exact fun c l k u => (val_ret ..).trans ((list_fin a).trans (by simp [show ¬ G.WinsList c l k a from fun v => u v.2.1]))
  | draw q f ih => exact fun c l k u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l k u)).trans (avg_const ..))
  | ask x f ih => exact fun c l k u => (val_ask ..).trans ((list_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' _ v))
theorem list_run (d : G.Dealt) (fits : (setup E T N C).Fits) (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types))
    (light : Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) p) : ∀ c l k H cl w, G.Listing c l k H cl w → Hop.val G.leftList.host G.leftList.fin p ((c, l), k) ≤
      Hop.val G.rightList.host G.rightList.fin p (H, G.low.booked (G.low.up w) cl) := by
  induction p with
  | ret a => exact fun c l k H cl w h => (val_ret ..).trans_le ((list_last d fits h a light).trans_eq (val_ret ..).symm)
  | draw q f ih =>
    exact fun c l k H cl w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (light b) c l k H cl w h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    exact fun c l k H cl w h => (val_ask ..).trans_le ((list_move d.sound fits h x _ _
      (fun r c' l' k' v => list_dead (f r) c' l' k' v) fun r c' l' k' H' cl' w' h' => ih r (light r) c' l' k' H' cl' w' h').trans_eq
        (val_ask ..).symm)

/-! ## The first step -/
variable (G)
theorem list_left_start (X) : avg G.leftList.first X = avg G.leftGame.first fun y => X (y.1, y.2, []) := by
  refine (congrArg (avg · X) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (Eq.symm ?_))
  refine (congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ?_
  exact Hyb.avg_map ..
theorem list_right_start (Y) :
    (avg G.rightGame.first fun y => Y (y.1, y.2.1, G.low.booked y.2.2 ([], []))) ≤ avg G.rightList.first Y := by
  refine (first_under ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => ?_) ((first_under ..).trans (Low.listing_first ..)).symm)
  have r (z) : Makes (onLeft fun y => (∃ x, y = .ora x) ∨ ∃ x, y = .pass x) (fun _ => True) (relay (E := E) T N C z) := by
    cases z <;> first | exact ⟨.inl ⟨_, rfl⟩, fun _ _ => trivial⟩ | exact ⟨trivial, fun _ _ => trivial⟩
  refine le_trans (avg_le_avg fun _ _ => le_iInf₂ fun _ e => ?_) (listing_ge (Q := fun _ _ l => l = ([], [])) (P := fun _ => True)
    (c := fun y => (∃ x, y = .ora x) ∨ ∃ x, y = .pass x) (J := fun _ l => l = ([], [])) (p := (toWide F T N C).first y.1) ?_ ?_
    (fun _ _ _ _ => id) (fun (r : Given E × Holding F T N) t => Y (r.1, r.2, t)) y.2 _ rfl)
  · cases e; exact le_rfl
  · exact (r _).then fun _ => (r _).then fun _ => (r _).then fun _ _ => ⟨.inr ⟨_, rfl⟩, fun _ _ => trivial⟩
  · rintro _ _ _ _ _ _ (⟨_, rfl⟩ | ⟨_, rfl⟩) rfl m <;> rw [m.2.2.2 nofun] <;> rfl
theorem list_start (κ a K) : let G' := G.again κ a K
    G'.Listing ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (shares T κ a) K, ()⟩ [] []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table
        ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K, fun _ => ⟨0, 0⟩⟩ ([], []) (floor E T N C) := by
  refine ⟨G.rel_first κ a K, ⟨nofun, nofun, fun _ _ _ _ _ _ _ _ _ _ _ m => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => ?_⟩, ⟨a, fun _ => ⟨rfl, rfl⟩⟩,
    ⟨fun _ _ u => (u rfl).elim, fun _ _ _ _ _ _ m => ?_, fun _ _ _ _ m => ?_, nofun, nofun, nofun, nofun⟩,
    ⟨⟨fun _ _ => rfl, nofun⟩, nofun⟩, nofun⟩
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem list_worth (fits : (setup E T N C).Fits) (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types))
    (light : ∀ x, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (A x)) :
    G.leftList.worth A ≤ G.rightList.worth A + avg (fixed G.low.top (start engine)) fun κ =>
      indB (decide (¬ (rosters E T N C).Short κ κ.table)) := by
  refine ((G.list_left_start _).trans (G.left_first _)).trans_le (le_trans ?_ (add_le_add_left ((G.right_first _).ge.trans
    (G.list_right_start _)) _))
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E T N C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => ?_)
  have d : (G.again κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2 ⟨_, if_pos ⟨rfl, rfl, a, b⟩⟩, held_e.2,
    (G.again_T κ a K).symm ▸ short⟩
  have e : (fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none) = fun i => if i ∈ C then
      some (dealt (E := E) F T N κ.table ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none := by
    funext i
    split_ifs with u
    · exact congrArg (fun x : RQ => some (dealt F T N κ.table (fun _ => x) K i)) (if_pos u).symm
    · rfl
  have k := list_run d fits (A (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none))
    (light _) _ _ _ _ _ _ (G.list_start κ a K)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((Release.Marks.ideal F T N C true).fix g).host
    ((Release.Marks.ideal F T N C true).fix g).fin _ _) (G.again_cells κ a K).symm) (k.trans_eq ?_)
  rw [e]
  refine (congrArg (fun g => let M := (Low.listingOn (rosters E T N C) (links F T N C) 0 G.stream g).under (toWide F T N C) G.side
    Hop.val M.host M.fin _ (_, ((_, _), _), (_, _), _)) (G.again_low κ a K)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    Hop.val G.rightList.host G.rightList.fin (A (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, ((κ.below.table, (floor E T N C).mem), [], []),
        ((κ.below, (held E T N C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## One family of tables for both games -/
open Graupel.Proof.Two.Whole.Routed Graupel.Proof.Hops.Tool.Hyb Graupel.Proof.Games in
/-- The store gives the adversary no more than the real commitments. -/
theorem streamed_list {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (N C H B) :
    (streams' S false).chance ((Release.Marks.store R N C H).run B) ≤ (Commit.real (seals C E)).chance ((Release.Marks.shares R N C H).run B) := by
  have := left_countable (C := C) (S := S)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans S) _ Up.Draws.dist Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := Release.Marks.shares R N C H
  have e : play ((Release.Marks.store R N C H).first ()) (Release.Marks.store R N C H).host (Release.Marks.store R N C H).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    play_nest (L.first ()) L.host L.last serving' _ (fun r => pure r.1) B
  rw [e]
  have k := served_le g (play (L.first ()) L.host L.last B) indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)
variable (F T N C)
/-- All layers over the store and its table of streams. -/
def storedList : Game (Given E) (Moves F T N) (Forgery types) :=
  (toWide F T N C).comp ((Release.Marks.control (rosters E T N C) (links F T N C) caps).comp
    ((Release.Marks.store (rosters E T N C) (links F T N C) caps 0).comp (streams' (setup E T N C) true)))
theorem list_ge (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) : (storedList F T N C).chance A ≤
    (Release.Marks.wide (rosters E T N C) (links F T N C) caps 0).chance ((toWide F T N C).run A) := by
  rw [storedList, chance_comp, chance_comp, chance_comp, Release.Marks.wide, chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed_list ..)
def leftPartList : Up.Part (Release.Marks.ideal F T N C true) (stored F T N C).ν :=
  ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩
def rightPartList : Up.Part (storedList F T N C) (stored F T N C).ν := ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
variable {F T N C} (g : (z : Joint F T N C) → (stored F T N C).V z)
theorem list_left (κ) : (leftPartList F T N C).pull g = (ground g κ).cells := funext fun z => by
  show reading F T N C z (g (place F T N C z)) = _
  exact congrFun (left_fix g κ) z
theorem list_fix (κ) : (storedList F T N C).fix ((rightPartList F T N C).pull g) = (ground g κ).rightList := by
  refine (fix_comp (toWide F T N C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F T N C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Release.Marks.control (rosters E T N C) (links F T N C) caps) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Release.Marks.store (rosters E T N C) (links F T N C) caps 0))
        (funext fun z => ?_))) (funext fun e => e.elim))))
  cases z <;> rfl
end Graupel.Mirror
namespace Graupel.Release.Marks
open Graupel.Mirror Common
theorem mirrors : Mirrors := fun E F T N C A tn most few light => by
  have := countable_joint F T N C
  refine (Up.compare (leftPartList F T N C) (rightPartList F T N C) A A (longRows F T N C) fun g => ?_).trans
    (add_le_add (list_ge F T N C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F T N C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [list_fix g κ, long_fix g κ]
  exact (congrArg (fun h => ((ideal F T N C true).fix h).worth A) (list_left g κ)).trans_le
    ((ground g κ).list_worth (Two.Actual.fits _ _ _ E.host T N C tn most few) A light)
end Graupel.Release.Marks
