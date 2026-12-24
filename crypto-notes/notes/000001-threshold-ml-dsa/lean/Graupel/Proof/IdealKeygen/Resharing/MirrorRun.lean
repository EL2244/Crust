import Graupel.Proof.IdealKeygen.Resharing.Plan
import Graupel.Proof.Resharing.HandAll
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel across resharing after the ideal key generation: the simulation from the change on -/
noncomputable section
namespace Graupel.Reshare.Mirror.Keyed
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (avg_under hashOf host_on fin_on)
open Graupel.Reshare.Runs hiding Entry
open Graupel.Mirror (Under floor)
open Graupel.Release (Closing freed)
open Graupel.Reshare.Release (Entry Released)
open Graupel.Reshare.AfterKeygen (entries)
open Graupel.Tamper.Release (Opens)
open Graupel.Reshare.Mirror.Tables
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : Tables F C} {κ : Up.Keys engine}
  {κ₀ : Graupel.Keys}
attribute [local irreducible] rings

/-! ## The record above and the list below -/
variable (g κ) in
structure Freeing (f : Flags L) (a : Players F) (v : Vault L kem.CT) (H : Holding F) (d : Deep E C) (site : Digest → ℕ × Digest × ℕ)
    (w : Under E (L.t 0) (L.n 0) (bad C 0)) (P : Past L) (k : List (Entry L)) (cl : List (Closing (setup E C))) : Prop where
  (rel : g.Rel κ f a v H d site w P) (shows : Shows (g.muAt κ a.log.pub.1) a.log a.core a.trace.base)
  (entered : ∀ e ∈ cl, g.Entered κ a.log k e)
variable {f : Flags L} {a : Players F} {v : Vault L kem.CT} {H H' : Holding F} {d : Deep E C} {site : Digest → ℕ × Digest × ℕ}
  {w : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L} {k : List (Entry L)} {cl : List (Closing (setup E C))}
theorem Freeing.added (h : Freeing g κ f a v H d site w P k cl) (ok : κ₀.ok = κ.x') (apart : Graupel.Apart F.base a.trace.base)
    (grows : Grows H.log H'.log) {x r e} (c : Closes H H' w.mem x r e) :
    g.Entered κ H'.log (entries F Opens κ₀ a.core x r ++ k) e := by
  obtain ⟨A, W', o', pk, ls, l'⟩ := e
  obtain ⟨i, run, z, st', t, rid, view', live, at', e, hon, holds, held, told, alive, lv, ev, wv, value⟩ := c
  cases e
  rw [h.rel.log] at hon grows
  have hi : i ∉ C := fun m => hon ((h.rel.facts.corrupt i).2 m)
  have seat : (H.core i).seat = i := by rw [h.rel.core i hi]; exact h.rel.tidy.seat i
  rw [seat] at holds wv
  rw [h.rel.flags] at holds
  rw [h.rel.core i hi] at held
  obtain ⟨st, mem, rfl⟩ := Option.map_eq_some_iff.1 held
  rw [h.rel.tidy.seat i, if_pos holds] at told alive
  replace told : (st.run run).bare = .told t rid view' live := told
  obtain ⟨live₀, was, rfl⟩ : ∃ y, st.run run = .told t rid view' y ∧ live = fun a => (y a).map fun v => (v.1.shown, v.2) := by
    cases q : st.run run <;> rw [q] at told <;> cases told
    exact ⟨_, rfl, rfl⟩
  obtain ⟨place, m | m⟩ := h.rel.ties.members i hi st mem holds
  swap; · cases (m.2.2.2.2.1 run).symm.trans was
  have tie := m.2.runs run
  rw [was] at tie
  obtain q | ⟨-, W, o, waved, view, listed, tries⟩ := tie
  · obtain ⟨_, _, _, _, u⟩ := alive
    cases (congrArg (Option.map Batch.bare) q).symm.trans u
  obtain ⟨y, hy⟩ : ∃ y, live₀ at' = some y := by cases q : live₀ at'; exacts [by simp [q] at lv, ⟨_, rfl⟩]
  cases wv.symm.trans (tries at' y hy).1
  obtain ⟨v₁, o₁, z', ⟨I, msg, v₀, n, n', first, hv₁, seen⟩, second, hv, seen'⟩ := h.shows.told _ _ mem _ _ _ _ _ was
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (apart _ seen' _ listed (hv.symm.trans view))
  obtain ⟨-, rfl, mu⟩ := HashInput.request.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm)
  have task : W'.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  have here : (site st.secrets.handle).1 = i.1.val := congrArg (·.1) place
  have pub : H'.log.pub = a.log.pub := by obtain e | ⟨_, e⟩ := grows <;> exact e ▸ rfl
  have sub : a.log.events ⊆ H'.log.events := by
    obtain e | ⟨_, e⟩ := grows <;> rewrite [e]; exacts [List.Subset.refl _, List.subset_cons_self ..]
  have line : (model F).Line H'.log true (holding H'.log 0) (holding H'.log i.1) := by
    obtain e | ⟨_, e⟩ := grows <;> rw [e]; exacts [h.rel.lined.line holds, Out.line_add (h.rel.lined.line holds)]
  refine ⟨i.1, (congrArg Wide.Task.target waved.2.1.task).trans here, line,
    ⟨(congrArg L.t here).symm.trans_le (waved.1.2.1.trans_eq (congrArg card task.symm)),
      fun j u => (waved.1.2.2 j (task ▸ u)).trans_eq (congrArg L.n here)⟩, Option.isSome_iff_exists.2 ⟨l', value⟩, run, msg, n, n', z', z,
    sub ?_, pub ▸ mu, sub second, ev, fun holds => List.mem_append_left _ ?_⟩
  · show Event.step (S := scheme F) i run (signs H'.log.pub.1.pk i W'.task.set msg (W'.rid (links F C)) W'.tries) _ _ ∈ _
    rw [task, ← waved.2.1.2.1, pub]
    exact waved.2.1.2.1 ▸ first
  · rw [pub, h.rel.pub] at holds ⊢
    have opens : Opens κ₀ st.secrets at' y l' := by
      unfold Opens
      rw [ok, m.2.secrets]
      exact holds
    simp only [entries, show (a.core i).held = some st from mem, Option.elim, was]
    refine List.mem_filterMap.2 ⟨at', List.mem_finRange at', ?_⟩
    rw [hy, show ls at' = some l' from value, view]
    refine (if_pos opens).trans ?_
    rw [m.2.secrets]
    rfl
theorem Freeing.unfreed (h : Freeing g κ f a v H d site w P k cl) {o : Forgery (types L kem.EK)} (origin : o.origin = holding a.log 0)
    (new : Release.Unsigned F k a.log o) (strict : g.muAt κ a.log.pub.1 o.msg ∉ (others a.log o.msg).map (g.muAt κ a.log.pub.1)) :
    g.muAt κ a.log.pub.1 o.msg ∉ freed (rosters E C) κ a.log.pub.1.below cl := fun m => by
  obtain ⟨c, u, mu⟩ := List.mem_map.1 m
  obtain ⟨md, all⟩ := List.mem_filter.1 u
  obtain ⟨p, target, line, takes, value, -⟩ := h.entered c md
  let r : Threshold.Request (types L kem.EK) :=
    ⟨holding a.log p, c.W.task.set.image (p, ·), o.msg, .inl (.inr (c.W.rid (links F C), c.W.tries))⟩
  have did (j : Party) (mem : j ∈ c.W.task.set) (hon : (p, j) ∉ C) : Released k a.log
      ((links F C).hash (c.W.requestIn (links F C)), c.r, c.ls) (padsOf F C a.log.pub.1.below c) (p, j) r := by
    obtain ⟨e, me, rfl, lock, z, holds⟩ := of_decide_eq_true all j (mem_sdiff.2 ⟨mem, by rw [target]; exact mt kept_bad hon⟩)
    obtain ⟨q, tq, -, -, -, run, msg, n, n', z₁, z₂, first, v, second, third, entry⟩ := h.entered e me
    obtain ⟨eW, er, els, -⟩ := Wide.Input.z.inj z
    have pads : padsOf F C a.log.pub.1.below e = padsOf F C a.log.pub.1.below c := by rw [padsOf, padsOf, lock, z]
    rw [eW] at first v tq; rw [er] at second; rw [els] at third
    obtain rfl : q = p := Fin.ext (tq.symm.trans target)
    obtain rfl : msg = o.msg := by_contra fun ne =>
      strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, first, if_neg ne⟩, v.trans mu⟩)
    exact ⟨⟨⟨_, value⟩, run, z₁, z₂, ⟨_, _, first⟩, ⟨_, _, _, first, List.mem_singleton_self _⟩, second, third⟩,
      run, ⟨_, _, first⟩, pads ▸ entry holds⟩
  have bad (s : Seat L) (mem : s ∈ C) : ¬ (model F).Honest a.log r.share s :=
    fun z => z.2 ⟨s, rfl, (h.rel.facts.corrupt s).2 mem, fun y => y.1⟩
  refine new ((links F C).hash (c.W.requestIn (links F C)), c.r, c.ls) (padsOf F C a.log.pub.1.below c) (holding a.log p) (origin ▸ line)
    ⟨r, ⟨rfl, rfl⟩, ?_, fun s mem hon => ?_, fun _ s _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
  rotate_left
  · obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
    exact did j mj fun z => bad _ z hon
  · obtain rfl : _ = s := e
    obtain ⟨_, _, _, rfl⟩ := release_opens (h.rel.facts.noted _ _ _ _ _ ev ▸ m)
    obtain ⟨r', rfl, mem⟩ := h.rel.facts.released _ _ _ _ _ _ _ ev
    cases h.rel.facts.once _ _ _ _ st ⟨_, _, ev⟩
    exact mem
  unfold Model.Enough
  have inj : Injective fun j : Party => (p, j) := fun _ _ e => congrArg Prod.snd e
  refine le_trans (b := #(c.W.task.set.image (p, ·))) (by rw [card_image_of_injective _ inj]; exact takes.1) (card_le_card fun s mem => ?_)
  obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, takes.2 j mj⟩, ?_⟩
  by_cases z : (p, j) ∈ C
  exacts [.inr (bad _ z), .inl (did j mj z)]
theorem free_last {n : Lasting L kem} (h : Freeing g κ f a v H d site w P k cl) (o : Forgery (types L kem.EK)) :
    (g.leftFree κ).fin o ((a, (n, v), f), k) ≤ (g.rightFree κ).fin o ((n, H), (g.bare κ).low.beside (g.up κ d w) cl) := by
  refine (free_fin o _).trans ?_
  by_cases win : g.WinsFree κ a k o
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new, both⟩, strict⟩ := win
  have origin := h.rel.facts.origin prot
  have key := (congrArg (·.key) origin).trans (congrArg Table.pk h.rel.pub)
  have apart := apart_base both
  have out := h.unfreed origin new strict
  rw [h.rel.pub] at out
  rw [key] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans (((g.at' κ d site).low.freeing_fin w _ cl
    (fun x a y b => Base.no_clash apart (h.rel.ties.global.inputs x a) (h.rel.ties.global.inputs y b))
    ⟨h.rel.ties.short, ((Nat.le_add_right ..).trans h.rel.ties.handed.lists).trans (h.rel.ties.handed.next.trans h.rel.facts.cap),
      (Base.opened_le (A := attempts a.log) apart fun e m => ?_).trans h.rel.facts.count⟩ (h.rel.ties.matched both.1)).trans ?_)))
  · obtain ⟨p, k, t, msg, run, o, z, -, ev, -, -, b, -⟩ := h.rel.logged e m
    exact ⟨b.2.2.2.2, fun x mem => ⟨_, run, _, _, ⟨_, _, ev⟩, rfl, mem⟩⟩
  rw [if_pos light]
  have yes : Sign.forgesOf (hashOf (g.at' κ d site).low.top) (g.at' κ d site).low.keys.table.pk (some (o.msg, o.sig))
      (freed (g.at' κ d site).low.R (g.at' κ d site).low.keys (g.at' κ d site).low.T cl) = true := decide_eq_true ⟨valid, out⟩
  rw [yes]
  simp

/-! ## The run of the adversary -/
variable (g κ κ₀) in
/-- The host of the ideal game, with the record under the opening key of κ₀. -/
def leftHost (x : Move (scheme F)) (s : (g.leftFree κ).σ) : PMF (x.Reply × (g.leftFree κ).σ) :=
  fixed (g.cells κ) (AfterKeygen.noted F C Out.cell (sorting F C) κ₀ x s)
theorem left_ask (x s Φ) : avg (leftHost g κ κ₀ x (s, k)) Φ =
    avg ((g.leftGame .opened κ).host x s) fun r => Φ (r.1, r.2, entries F Opens κ₀ s.1.core x r.1 ++ k) := by
  have host : sortedHost F C x s = flagging F C Out.cell (sorting F C) x s := by cases x <;> rfl
  refine Eq.trans ?_ (congrArg (avg · _) ((host_on ..).trans (congrArg _ host))).symm
  exact (congrArg (avg · Φ) (fixed_map ..)).trans (Hyb.avg_map ..)
theorem free_move {n : Setting L kem} (fits : Fits C) (ok : κ₀.ok = κ.x') (h : Freeing g κ n.2 a v H d site w P k cl)
    (x : Move (scheme F)) (Φ Φ') (dead : ∀ r (a' : Players F) u k', Tables.Over C a' → Φ (r, (a', u), k') = 0)
    (next : ∀ r f' a' v' H' d' site' w' P' k' cl', Freeing g κ f' a' v' H' d' site' w' P' k' cl' →
      Φ (r, (a', (n.1, v'), f'), k') ≤ Φ' (r, (n.1, H'), (g.bare κ).low.beside (g.up κ d' w') cl')) :
    avg (leftHost g κ κ₀ x ((a, (n.1, v), n.2), k)) Φ ≤
      avg ((g.rightFree κ).host x ((n.1, H), (g.bare κ).low.beside (g.up κ d w) cl)) Φ' := by
  refine (left_ask ..).trans_le ?_
  by_cases both : Both F a.trace
  swap; · exact (move_dead (.inl both) x _ fun r a' u o => dead r a' u _ o).trans_le zero_le
  refine (h.rel.shows h.shows x _).trans ((move_le hands fits h.rel x _ (fun r => ⨅ cl', ⨅ _ :
      Grows H.log r.2.1.2.log ∧ ∀ e ∈ cl', e ∈ cl ∨ Closes H r.2.1.2 w.mem x r.1 e, Φ' (r.1, r.2.1, (g.bare κ).low.beside r.2.2 cl'))
    (fun r a' u o => by simp only [dead r a' u _ o, ite_self]) fun r f' a' v' H' d' site' w' P' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun cl' ⟨sub, new⟩ => next _ _ _ _ _ _ _ _ _ _ _ ⟨h', b, fun e m => h'.log ▸ ?_⟩
    exact (new e m).elim (fun m => (h.entered e m).mono (h.rel.log ▸ sub) (List.subset_append_right ..)) (h.added ok (apart_base both) sub)
  · refine le_of_le_of_eq ?_ (avg_under (g.bare κ).low.freeing (toWide F C) g.side x (n.1, H) _ Φ').symm
    exact (avg_under (g.bare κ).low.beneath (toWide F C) g.side x (n.1, H) _ _).trans_le
      (layer_ge x n.1 H (fun (r : x.Reply × (toWide F C).σ) t => Φ' (r.1, r.2, t)) _ cl)
theorem free_dead (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) : ∀ (a : Players F) u k, Tables.Over C a →
    Hop.val (leftHost g κ κ₀) (g.leftFree κ).fin p ((a, u), k) = 0 := by
  induction p with
  | ret o => exact fun a u k n => (val_ret ..).trans ((val_ret ..).symm.trans (Tables.free_dead (.ret o) a u k n))
  | draw q f ih => exact fun a u k n => (val_draw ..).trans ((congrArg _ (funext fun b => ih b a u k n)).trans (avg_const ..))
  | ask x f ih => exact fun a u k n => (val_ask ..).trans ((left_ask ..).trans (move_dead (k := (u.1.1, u.2)) n x _ fun r a' u' n' => ih r a' u' _ n'))
theorem free_run (fits : Fits C) (ok : κ₀.ok = κ.x') (n : Lasting L kem) (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) :
    ∀ f a v H d site w P k cl, Freeing g κ f a v H d site w P k cl → Hop.val (leftHost g κ κ₀) (g.leftFree κ).fin p ((a, (n, v), f), k) ≤
      Hop.val (g.rightFree κ).host (g.rightFree κ).fin p ((n, H), (g.bare κ).low.beside (g.up κ d w) cl) := by
  induction p with
  | ret o => exact fun _ a v H d site w P k cl h => (val_ret ..).trans_le ((free_last h o).trans_eq (val_ret ..).symm)
  | draw q f ih => exact fun _ a v H d site w P k cl h =>
      (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b _ a v H d site w P k cl h).trans_eq (val_draw ..).symm)
  | ask x f ih => exact fun fl a v H d site w P k cl h => (val_ask ..).trans_le ((free_move (n := (n, fl)) fits ok h x _ _
      (fun r a' u k' o => free_dead (f r) a' u k' o) fun r f' a' v' H' d' site' w' P' k' cl' h' =>
        ih r f' a' v' H' d' site' w' P' k' cl' h').trans_eq (val_ask ..).symm)

/-! ## The start of all runs -/
variable (g κ₀) in
/-- The relation holds at the start for any shares x, if the layer holds 0 at honest parties. -/
theorem rel_start (x x' : Party → RQ) (k : Lasting L kem) (short : (rosters E C).Short κ₀.below κ₀.below.table)
    (zero : ∀ i, (0, i) ∉ C → x' i = 0) :
    g.Rel κ₀.below ⟨[], [], []⟩ ⟨⟨(κ₀.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ₀.table x, .first k.1 κ₀.table⟩ (.start C 6 k.2)
      ⟨⟨(κ₀.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ₀.table x', ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩
      ⟨(added E C, ⟨0, fun _ => .gone, fun r name i =>
        if r = 0 ∧ name = 0 ∧ (rosters E C).targets.Honest 0 i then some (x i) else none, fun _ => none⟩), []⟩
      (fun _ => (0, 0, 0)) (floor E (L.t 0) (L.n 0) (bad C 0)) ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩ := by
  have table {z} : (g.at' κ₀.below ⟨(added E C, z), []⟩ fun _ => (0, 0, 0)).table = κ₀.table := congrArg Table.above (g.first_T ..)
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  have book := book_start (ek := k.1) (F := F) (C := C) (table := κ₀.table) x k.2
  refine ⟨rfl, rfl, rfl, fun s hs => ?_, table.symm, ⟨fun s => ?_, fun _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ ⟨_, _, m⟩ => (empty m).elim,
    fun _ _ _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ _ m => (empty m).elim, ?_, ?_⟩, Nat.zero_le _,
    Out.tidy_begun (issued C k) (κ₀.table, _), ⟨nofun, nofun, nofun⟩, fun s st e => ?_,
    ⟨table.symm ▸ { book with begun := nofun }, ⟨congrArg some added_e.1.symm, Nat.zero_le _,
      fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, nofun, nofun, nofun⟩, (g.first_T ..).symm ▸ short,
      fun s hs st e _ => ?_, ⟨Nat.zero_le _, nofun, nofun, nofun, fun _ _ => trivial, nofun, added_e.2.le, nofun, fun s hs e name => ?_⟩,
      alive_start ..⟩,
    nofun⟩
  · unfold cores Core.veil
    dsimp only
    by_cases c : s.1 = 0
    · have : x' s.2 = 0 := zero _ fun m => hs (by rwa [show s = (0, s.2) from Prod.ext c rfl])
      rw [if_pos c, if_pos c, Option.map_some, if_pos (show Flags.Holds _ s from .inl c), this]
      exact congrArg (Core.mk _ _ _ _) (funext fun _ => (if_neg id).symm)
    · rw [if_neg c, if_neg c]
      exact congrArg (Core.mk _ _ _ _) (funext fun _ => (if_neg id).symm)
  · exact ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact mem_toList.1 a, fun m => List.mem_map.2 ⟨s, mem_toList.2 m, rfl⟩⟩
  · refine (congrArg _ (Set.eq_empty_of_forall_notMem ?_)).trans_le (Set.ncard_empty _ ▸ Nat.zero_le _)
    rintro _ ⟨_, _, _, _, ⟨_, _, m⟩, -⟩
    exact empty m
  · refine le_trans (le_of_eq (List.sum_eq_zero fun n m => ?_)) (Nat.zero_le _)
    obtain ⟨_, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m'
    rfl
  · simp only [cores] at e
    split_ifs at e <;> cases e
    constructor <;> simp
  · simp only [cores] at e
    split_ifs at e with c <;> cases e
    refine ⟨by rw [table, c]; exact congrArg (0, 0, ·) (if_pos rfl).symm, ?_⟩
    by_cases lt : s.2.val < L.n 0
    · have e : (if 0 = 0 ∧ 0 = 0 ∧ (rosters E C).targets.Honest 0 s.2 then some (x s.2) else none) = some (x s.2) :=
        if_pos ⟨rfl, rfl, lt, fun m => hs (by rw [show s = (0, s.2) from Prod.ext c rfl]; exact kept_bad (p := 0) m)⟩
      refine .inl ⟨Option.isSome_iff_exists.2 ⟨_, e⟩, ?_, fun _ => trivial, nofun, fun _ _ => False.elim, fun _ _ _ _ => False.elim⟩
      unfold Ground.secrets
      rw [show (g.holder κ₀.below s _ _ _ _).table = κ₀.table from table]
      exact congrArg (fun y : Option RQ => (⟨s.2, _, _, _, _, y.getD 0, 0⟩ : Secrets)) e.symm
    · exact .inr ⟨c, Nat.not_lt.1 lt, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · simp only [cores] at e
    split_ifs at e with c
    exact if_neg fun u => c (Fin.ext u.1)
variable (g κ κ₀) in
theorem left_run (x : Party → RQ) (k : Lasting L kem) (q) : fixed (g.cells κ) (AfterKeygen.run F C Out.cell (sorting F C) κ₀ k.1 x
      (k, .start C 6 k.2) q >>= Release.judged F (Release.strictly F)) true = Hop.val (leftHost g κ κ₀) (g.leftFree κ).fin q
      ((⟨⟨(κ₀.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ₀.table x, .first k.1 κ₀.table⟩, (k, .start C 6 k.2), ⟨[], [], []⟩), []) := by
  have fin : (g.leftFree κ).fin = fun f w => fixed (g.cells κ) (Release.judged F (Release.strictly F) (f, w)) true :=
    funext₂ fun _ _ => fin_on ..
  rw [fin, AfterKeygen.run]
  exact fixed_run (g.cells κ) (AfterKeygen.noted F C Out.cell (sorting F C) κ₀) (fun f w => Release.judged F (Release.strictly F) (f, w)) q _
end Graupel.Reshare.Mirror.Keyed
namespace Graupel.Reshare.AfterKeygen
open Common.Threshold Graupel.Reshare.Mirror.Keyed
attribute [local irreducible] rings
theorem simulated : Simulated := fun E L kem F C g κ x x' k q fits short zero => by
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  have idle (s st) (m : st ∈ (cores F k.1 κ.table x s).held) (r) : st.run r = .idle := by
    simp only [cores] at m
    split_ifs at m <;> cases m
    rfl
  exact (left_run g κ.below κ x k q).trans_le (free_run (κ := κ.below) (κ₀ := κ) fits rfl k q _ _ _ _ _ _ _ _ [] []
    ⟨rel_start g κ x x' k short zero, ⟨fun s st m r _ _ _ _ _ _ u => (nomatch (idle s st m r).symm.trans u),
      fun s st m r _ _ _ _ u => (nomatch (idle s st m r).symm.trans u), fun _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim⟩, nofun⟩)
end Graupel.Reshare.AfterKeygen
