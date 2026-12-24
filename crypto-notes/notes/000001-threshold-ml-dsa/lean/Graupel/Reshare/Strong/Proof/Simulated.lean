import Graupel.Proof.IdealKeygen.Resharing.MirrorRun
import Graupel.Reshare.Strong.Proof.Kept
import Graupel.Reshare.Strong.Proof.Plan
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel across resharing: an attempt that is released below is released in the log and the record above, with the same point -/
noncomputable section
namespace Graupel.Reshare.Strong.Simulation
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (avg_under hashOf)
open Graupel.Proof.Sign (Yields)
open Graupel.Reshare.Runs hiding Entry
open Graupel.Mirror (Under Makes pickVal openVal step_made step_did yields_then yields_loop)
open Graupel.LastMessage (Does onLeft)
open Graupel.Release (Closing closings)
open Graupel.Release.Marks (Book freed mem_freed Outruns)
open Graupel.Release.Marks.Up (pointVal)
open Graupel.Reshare.Release (Entry Released)
open Graupel.Reshare.AfterKeygen (entries)
open Graupel.Tamper.Release (Opens)
open Graupel.Reshare.Mirror Graupel.Reshare.Mirror.Tables
open Graupel.Reshare.Mirror.Keyed (leftHost)
open Graupel.OneMore (unpack)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : Tables F C} {κ : Up.Keys engine}
  {κ₀ : Graupel.Keys} {α : Type}
attribute [local irreducible] rings

/-! ## The games below, with the last messages and the picked points -/
theorem listing_ge {c : Below E C → Prop} {P : α → Prop} {J : (g.bare κ).low.beneath.σ → Book (setup E C) → Prop}
    {Q : α → (g.bare κ).low.beneath.σ → Book (setup E C) → Prop} {p : Lower E L kem C α} (h : Makes (onLeft c) P p)
    (keep : ∀ y u l r u' l', c y → J u l → (g.bare κ).low.Moves y u r u' l' → J u' (closings u.1.2 y ++ l.1, l' ++ l.2))
    (fin : ∀ a u l, P a → J u l → Q a u l) (X) : ∀ u l, J u l →
    val (Up.beside g.side (g.bare κ).low.beneath.host) (fun a u => ⨅ l, ⨅ _ : Q a u l, X a ((g.bare κ).low.booked u l)) p u ≤
      val (Up.beside g.side (g.bare κ).low.listing.host) X p ((g.bare κ).low.booked u l) := by
  induction p with
  | ret a => exact fun u l j => (val_ret ..).trans_le ((iInf₂_le l (fin _ _ _ h j)).trans_eq (val_ret ..).symm)
  | draw q k ih => exact fun u l j => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) u l j).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun u l j => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact Graupel.Mirror.Low.listing_step y u l fun r u' l' m => ih r (h.2 _ trivial) u' _ (keep y u l r u' l' h.1 j m)
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ (h.2 _ trivial) u l j
theorem layer_lists (x : Move (scheme F)) (k : Mirror.Lasting L kem) (H : Holding F) (X u) (l : Book (setup E C))
    (f : (g.bare κ).low.Fair u l.2) :
    val (Up.beside g.side (g.bare κ).low.beneath.host) (fun r u' => ⨅ l' : Book (setup E C), ⨅ _ : (Grows H.log r.2.2.log ∧
      ∀ d ∈ l'.1, d ∈ l.1 ∨ Closes H r.2.2 u.1.2 x r.1 d) ∧ (g.bare κ).low.Fair u' l'.2, X r ((g.bare κ).low.booked u' l'))
      ((toWide F C).host x (k, H)) u ≤
      val (Up.beside g.side (g.bare κ).low.listing.host) X ((toWide F C).host x (k, H)) ((g.bare κ).low.booked u l) := by
  suffices Makes (onLeft fun y => Open (kem := kem) (.inr y)) (fun r => Grows H.log r.2.2.log) ((toWide F C).host x (k, H)) ∨ _ from
    this.elim (fun h => listing_ge (J := fun u' l' => l'.1 = l.1 ∧ (g.bare κ).low.Fair u' l'.2) h
      (fun y _ _ _ _ _ c j m => ⟨by cases y <;> first | exact j.1 | exact c.elim, j.2.next m⟩)
      (fun _ _ _ p j => ⟨⟨p, fun _ m => .inl (j.1 ▸ m)⟩, j.2⟩) X u l ⟨rfl, f⟩) id
  cases x with
  | oracle z => exact .inl ((makes_relay (fun _ => trivial) z).over fun _ => .inl rfl)
  | corrupt i => exact .inl (.inl rfl)
  | ideal _ x => exact x.elim
  | step i run x =>
    by_cases ok : Allowed F H.log i run x
    swap
    · rw [show (toWide F C).host (.step i run x) (k, H) = pure (none, k, H) from if_neg ok]; exact .inl (.inl rfl)
    have e : (toWide F C).host (.step i run x) (k, H) = _ <$> Prog.serve (answering F C (k, H.flags) i) _ _ := if_pos ok
    rw [e]
    obtain h | ⟨st, t, rid, v, live, v', holds, held, a, rfl, b, h⟩ :=
      steer_closes (F := F) (C := C) H.flags (H.core i) (H.vault.ring i) H.ghost run x
    · refine .inl (Does.over (makes_serve h ?_ _) fun _ => .inr ⟨_, rfl⟩)
      rintro ((z | z | z) | y) w c
      exacts [Does.over (makes_relay (fun _ => trivial) z) fun _ => trivial, trivial, makes_key .., ⟨c, fun _ _ => trivial⟩]
    let n := (H.ghost.numbers (H.core i).seat).batch rid
    refine .inr (listing_ge (c := fun y => ∃ a, (live a).isSome ∧ y = .close n a v')
      (P := fun r => ∃ z, r.1 = some (.inl (Output.responseShares z), []) ∧ r.2.2.log = H.log.add
        (.step i run (.inr (.inl (Input.values v'))) (.inl (Output.responseShares z)) []))
      (J := fun w l' => ((∀ a A W r o, w.1.2.tries n a = .told A W r o → u.1.2.tries n a = .told A W r o) ∧ ∀ d ∈ l'.1, d ∈ l.1 ∨
        d.ls = v' ∧ ∃ a, (live a).isSome ∧ u.1.2.tries n a = .told d.a d.W d.r d.o ∧ d.ls a = some d.l') ∧ (g.bare κ).low.Fair w l'.2)
      (Does.map (makes_serve h ?_ _) ?_) ?_ ?_ X u l ⟨⟨fun _ _ _ _ _ => id, fun _ => .inl⟩, f⟩)
    · rintro _ w ⟨a, c, rfl⟩; exact ⟨⟨a, c, rfl⟩, fun _ _ => trivial⟩
    · rintro y ⟨z, out⟩; exact ⟨z, by rw [out]; rfl, by rw [out]; rfl⟩
    · rintro _ w l' r w' _ ⟨a, c, rfl⟩ ⟨⟨old, j⟩, f⟩ m
      refine ⟨⟨fun b A W q o z => old b A W q o ?_, fun d hd => (List.mem_append.1 hd).elim (fun hd => .inr ?_) (j d)⟩, f.next m⟩
      · obtain ⟨-, y, -⟩ | ⟨_, _, _, _, _, -, -, -, y⟩ := m.2.1 <;> rw [y] at z
        · exact z
        by_cases q : b = a
        · subst q; cases (LastMessage.put_same ..).symm.trans z
        · exact (LastMessage.put_ne _ fun y => q y.2).symm.trans z
      · simp only [closings] at hd
        split at hd
        · next A W q o l₁ y z => obtain rfl := List.mem_singleton.1 hd; exact ⟨rfl, a, c, old _ _ _ _ _ y, z⟩
        · cases hd
    · rintro r _ l' ⟨z, out, ev⟩ ⟨⟨-, j⟩, f⟩
      refine ⟨⟨.inr ⟨_, ev⟩, fun d m => (j d m).imp_right fun ⟨same, n, c, w, q⟩ =>
        ⟨i, run, z, st, t, rid, v, live, n, by rw [same, out]; rfl, ok.1, holds, held, a, b, c, ?_, w, q⟩⟩, f⟩
      rw [same, ev]; exact List.mem_cons_self

/-! ## The log above -/
variable {f : Flags L} {a : Players F} {v : Vault L kem.CT} {H H' : Holding F} {d : Deep E C} {site : Digest → ℕ × Digest × ℕ}
  {w : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L} {k : List (Entry L)} {cl : Book (setup E C)}
theorem val_trod {n : Setting L kem} {s} (c : Core E L) (r) (x : In L kem) (X l v) : val (g.leftAsk κ n s) X (c.step r x) (l, v) ≤
    val (g.leftAsk κ n s) (fun y u => if Trod F (g.bare κ).ora c r x y u.1.base then X y u else 0) (c.step r x) (l, v) := by
  by_cases sign : ∃ y st, action c x = some (.sign y) ∧ c.held = some st
  · obtain ⟨y, st, e, held⟩ := sign
    simp only [Core.step, e, held, Option.elim]
    refine (Hyb.val_map ..).trans_le (((val_stays _ _ l v (step_did ..)).trans ((val_stays _ _ l v (step_made ..)).trans
      (val_le fun z u => ?_))).trans_eq (Hyb.val_map ..).symm)
    split_ifs with a b c
    exacts [le_rfl, (c (.inl ⟨st, y, z, held, e, rfl, b.others, a⟩)).elim, zero_le, zero_le, zero_le, le_rfl]
  · refine (val_leaves (step_still c r x fun y st e held => sign ⟨y, st, e, held⟩) ..).trans (val_le fun z u => ?_)
    split_ifs with a b
    exacts [le_rfl, (b (.inr a)).elim, zero_le, le_rfl]
/-- Each move of the ideal game keeps the bodies and the picks in the log. -/
theorem move_kept {n : Setting L kem} (h : g.Rel κ n.2 a v H d site w P) (u : Kept (g.bare κ).ora a.log a.core a.trace.base)
    (x : Move (scheme F)) (Φ) : avg ((g.leftGame .opened κ).host x (a, (n.1, v), n.2)) Φ ≤
      avg ((g.leftGame .opened κ).host x (a, (n.1, v), n.2)) fun r =>
        if Kept (g.bare κ).ora r.2.1.log r.2.1.core r.2.1.trace.base ∧ Stable a.log r.2.1.log then Φ r else 0 := by
  have same : Kept (g.bare κ).ora a.log a.core a.trace.base ∧ Stable a.log a.log := ⟨u, fun _ _ _ => id⟩
  cases x with
  | oracle z => refine (left_oracle ..).trans_le (le_of_le_of_eq ?_ (left_oracle ..).symm); exact (if_pos same).ge
  | corrupt i => refine (left_corrupt ..).trans_le (le_of_le_of_eq ?_ (left_corrupt ..).symm); exact (if_pos same).ge
  | ideal _ x => exact x.elim
  | step s r x =>
    rw [left_step, left_step]
    split_ifs with ok
    swap; · rfl
    have hs : s ∉ C := fun m => ok.1 ((h.facts.corrupt s).2 m)
    refine (val_grown _ _ a.trace _ (.refl _)).trans ((val_trod ..).trans (val_le fun z t => ?_))
    split_ifs with b c e
    · rfl
    · exact (e (u.after c.1 ok.2.2 (fun st m => (h.ties.book.held s hs st m).2.2.2.1.trans h.pub.symm) b)).elim
    all_goals exact zero_le

/-! ## The record above and the list below -/
variable (g κ) in
/-- The log gives the bodies of the last message e, and its openers pass their tests. -/
def Bodied (w : Log (scheme F)) (e : Closing (setup E C)) : Prop := ∀ p : L.Place, e.W.task.target = p.val →
  bodiesOf w (p, e.a.party) (e.W.rid (links F C)) = some e.W.reply ∧
    (pickVal (g.bare κ).ora κ.table.A e.W.mu e.W.task.set (e.W.rid (links F C)) e.W.reply e.r e.a.i).isSome
variable (g κ f a v H d site w P k cl) in
structure Listing : Prop where
  (free : Keyed.Freeing g κ f a v H d site w P k cl.1) (kept : Kept (g.bare κ).ora a.log a.core a.trace.base)
  (fair : (g.bare κ).low.Fair (g.up κ d w) cl.2) (bodied : ∀ e ∈ cl.1, Bodied g κ a.log e)
theorem Listing.added (h : Listing g κ f a v H d site w P k cl) (apart : Graupel.Apart F.base a.trace.base) {x r e}
    (c : Closes H H' w.mem x r e) : Bodied g κ a.log e := by
  obtain ⟨A, W', o', pk, ls, l'⟩ := e
  obtain ⟨i, run, z, st', t, rid, view', live, at', e, hon, holds, held, told, alive, lv, ev, wv, value⟩ := c
  have rel := h.free.rel
  rw [rel.log] at hon
  have hi : i ∉ C := fun m => hon ((rel.facts.corrupt i).2 m)
  have seat : (H.core i).seat = i := by rw [rel.core i hi]; exact rel.tidy.seat i
  rw [seat] at holds wv
  rw [rel.flags] at holds
  rw [rel.core i hi] at held
  obtain ⟨st, mem, rfl⟩ := Option.map_eq_some_iff.1 held
  rw [rel.tidy.seat i, if_pos holds] at told alive
  replace told : (st.run run).bare = .told t rid view' live := told
  obtain ⟨live₀, was, rfl⟩ : ∃ y, st.run run = .told t rid view' y ∧ live = fun a => (y a).map fun v => (v.1.shown, v.2) := by
    cases q : st.run run <;> rw [q] at told <;> cases told
    exact ⟨_, rfl, rfl⟩
  obtain ⟨place, m | m⟩ := rel.ties.members i hi st mem holds
  swap; · cases (m.2.2.2.2.1 run).symm.trans was
  have tie := m.2.runs run
  rw [was] at tie
  obtain ⟨t', _, _, _, ready⟩ := (bare_alive ..).1 alive
  obtain q | ⟨-, W, o, waved, view, listed, tries⟩ := tie
  · cases q.symm.trans ready
  obtain ⟨y, hy⟩ : ∃ y, live₀ at' = some y := by cases q : live₀ at'; exacts [by simp [q] at lv, ⟨_, rfl⟩]
  cases wv.symm.trans (tries at' y hy).1
  obtain ⟨-, B, below, -⟩ := m.2.batches rid _ ready
  obtain ⟨_, _, root⟩ := h.fair.1.2 _ _ _ _ (congrArg LastMessage.signing wv)
  cases below.symm.trans root
  have mem' : (a.core i).held = some st := mem
  have body := h.kept.ready i rid _ _ _ _ (by unfold batches; rw [mem']; exact ready)
  obtain ⟨_, _, _, _, _, body', a₁, a₂, a₃, pick⟩ := h.kept.told i run _ _ _ _ (by unfold runs; rw [mem']; exact was)
  cases body.symm.trans body'
  obtain ⟨e₁, rfl⟩ := HashInput.openers.inj (apart _ a₃ _ listed (a₂.symm.trans view))
  obtain ⟨-, -, rfl⟩ := HashInput.request.inj (apart _ a₁ _ waved.2.2.2.2 e₁)
  have task : W'.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  intro p target
  obtain rfl : p = i.1 := Fin.ext (target.symm.trans ((congrArg Wide.Task.target waved.2.1.task).trans (congrArg (·.1) place)))
  rw [rel.pub] at pick
  dsimp only
  rw [task, ← waved.2.1.2.1]
  exact ⟨body, Option.isSome_iff_exists.2 ⟨_, pick at' y hy⟩⟩
theorem point_eq {A W x b} (h : (pickVal (g.bare κ).ora A W.mu W.task.set (W.rid (links F C)) W.reply x b).isSome) :
    pointVal (g.bare κ).ora A W.mu W.task.set (W.rid (links F C)) W.reply x b = (g.bare κ).low.pointAt A W x b := by
  unfold pickVal openVal at h
  unfold pointVal openVal
  dsimp only at h ⊢
  split_ifs at h ⊢
  · refine (congrArg (fun t => Graupel.Release.Marks.spotOf (g.bare κ).low.top A W.mu ((W.reply b).1 - t)) (sum_congr rfl fun j m => ?_) :)
    exact congrArg (fun y : Option (Digest × Rounded) => (y.map (·.2)).getD 0) (if_pos m)
  · cases h
theorem Listing.released (h : Listing g κ f a v H d site w P k cl) {o : Forgery (types L kem.EK)}
    (prot : (model F).Protects a.log true o.origin) (strict : g.muAt κ a.log.pub.1 o.msg ∉ (others a.log o.msg).map (g.muAt κ a.log.pub.1)) {τ s}
    (m : (g.muAt κ a.log.pub.1 o.msg, τ, s) ∈ freed (rosters E C) (links F C) κ a.log.pub.1.below cl) :
    s ∈ pickedVal (g.bare κ).ora k a.log o.msg o.origin := by
  obtain ⟨c, md, _, note, all, -, same⟩ := mem_freed.1 m
  obtain ⟨mu, -, rfl⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
  have rel := h.free.rel
  have origin := rel.facts.origin prot
  obtain ⟨p, target, line, takes, value, -⟩ := h.free.entered c md
  let r : Threshold.Request (types L kem.EK) :=
    ⟨holding a.log p, c.W.task.set.image (p, ·), o.msg, .inl (.inr (c.W.rid (links F C), c.W.tries))⟩
  have good (j : Party) : (model F).Honest a.log r.share (p, j) ↔ (p, j) ∉ C := Out.honest_iff.trans (not_congr (rel.facts.corrupt _))
  have one (j : Party) (mem : j ∈ c.W.task.set) (hon : (p, j) ∉ C) : Released k a.log
      ((links F C).hash (c.W.requestIn (links F C)), c.r, c.ls) (padsOf F C a.log.pub.1.below c) (p, j) r ∧
      bodiesOf a.log (p, j) (c.W.rid (links F C)) = some c.W.reply ∧
      (pickVal (g.bare κ).ora κ.table.A c.W.mu c.W.task.set (c.W.rid (links F C)) c.W.reply c.r c.a.i).isSome := by
    obtain ⟨e, me, rfl, lock, z, holds⟩ := all j (mem_sdiff.2 ⟨mem, by rw [target]; exact mt kept_bad hon⟩)
    obtain ⟨q, tq, -, -, -, run, msg, n, n', z₁, z₂, first, v, second, third, entry⟩ := h.free.entered e me
    have body := h.bodied e me q tq
    obtain ⟨eW, er, els, ei, -⟩ := Wide.Input.z.inj z
    have pads : padsOf F C a.log.pub.1.below e = padsOf F C a.log.pub.1.below c := by rw [padsOf, padsOf, lock, z]
    rw [eW] at first v tq; rw [er] at second; rw [els] at third; rw [eW, er, ei] at body
    obtain rfl : q = p := Fin.ext (tq.symm.trans target)
    obtain rfl : msg = o.msg := by_contra fun ne =>
      strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, first, if_neg ne⟩, v.trans mu⟩)
    exact ⟨⟨⟨⟨_, value⟩, run, z₁, z₂, ⟨_, _, first⟩, ⟨_, _, _, first, List.mem_singleton_self _⟩, second, third⟩,
      run, ⟨_, _, first⟩, pads ▸ entry holds⟩, body⟩
  have inj : Injective fun j : Party => (p, j) := fun _ _ e => congrArg Prod.snd e
  have free : ReleasedOn k a.log r c.r c.a.i := by
    refine ⟨(links F C).hash (c.W.requestIn (links F C)), c.ls, padsOf F C a.log.pub.1.below c, rfl, ?_, fun s mem hon => ?_⟩
    · unfold Model.Enough
      refine le_trans (b := #(c.W.task.set.image (p, ·))) (by rw [card_image_of_injective _ inj]; exact takes.1) (card_le_card fun s mem => ?_)
      obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, takes.2 j mj⟩, ?_⟩
      by_cases z : (p, j) ∈ C
      exacts [.inr fun y => (good j).1 y z, .inl (one j mj z).1]
    · obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
      exact (one j mj ((good j).1 hon)).1
  let S := c.W.task.set.filter fun j => (p, j) ∉ C
  have some : S.Nonempty := by
    have fit : (model F).Fit a.log (holding a.log p) := prot.2 _ (origin ▸ line_reach line)
    refine by_contra fun no => (lt_of_lt_of_le fit (takes.1.trans_eq (card_image_of_injective _ inj).symm)).not_ge (card_le_card fun s mem => ?_)
    obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, takes.2 j mj⟩, fun y => no ⟨j, mem_filter.2 ⟨mj, (good j).1 y⟩⟩⟩
  obtain ⟨mj, hj⟩ := mem_filter.1 (min'_mem S some)
  obtain ⟨⟨⟨-, run, _, _, began, -, second, -⟩, -⟩, body, pick⟩ := one _ mj hj
  refine mem_points (a := c.a.i) rel.facts.once began rfl second body ⟨origin ▸ line, rfl, free,
    ⟨mem_image_of_mem _ mj, (good _).2 hj⟩, fun s u => ?_⟩ ?_
  · obtain ⟨j, nj, rfl⟩ := mem_image.1 u.1
    exact ⟨le_rfl, min'_le _ _ (mem_filter.2 ⟨nj, (good j).1 u.2⟩)⟩
  · have back : r.signers.image (·.2) = c.W.task.set := (image_image ..).trans image_id
    rw [back, show Hops.Core.muOf (fun y => (g.bare κ).ora (.H y)) a.log.pub.1.pk o.msg = c.W.mu from mu.symm,
      show a.log.pub.1.A = κ.table.A from congrArg Table.A rel.pub]
    have right := h.fair.2 _ note
    rw [show (g.up κ d w).1.1.A = κ.table.A from rfl] at right
    exact (point_eq pick).trans right

/-! ## The last step -/
variable (g κ) in
/-- The last step of the ideal game, and what a win of it means. -/
def leftFin (o : Forgery (types L kem.EK)) (s : (g.leftFree κ).σ) : ℝ≥0∞ := fixed (g.cells κ) (Release.judged F (strictly F) (o, s)) true
variable (g κ a k) in
def Wins (o : Forgery (types L kem.EK)) : Prop := (Beyond (g.bare κ).ora k a.log o ∧ Both F a.trace) ∧
  g.muAt κ a.log.pub.1 o.msg ∉ (others a.log o.msg).map (g.muAt κ a.log.pub.1)
theorem left_fin (o : Forgery (types L kem.EK)) (u) : leftFin g κ o ((a, u), k) ≤ PMF.pure (decide (Wins g κ a k o)) true := by
  let t (z : Oracles) : z.Ans := g.cells κ (.inl z)
  have ora {δ : Type} (z) : Yields (fixed t : Prog _ _ δ → _) (Strong.baseOracle z) ((g.bare κ).ora z) := fun _ => rfl
  have test : fixed t (strictly F o a k) = .pure (decide (Wins g κ a k o)) := by
    refine (Yields.fixed (((yields_beyond k a.log ora o).map _).bind ((Sign.yields_digest (fun y => ora (.H y)) _ _).bind
      (yields_then (yields_loop (Sign.yields_digest (fun y => ora (.H y)) _) _ []) _)))).trans (congrArg PMF.pure ?_)
    have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
        (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
    exact join Iff.rfl
  refine (congrArg (· true) ((fixed_map ..).trans ((congrArg (PMF.map _) ((Out.fixed_cell _ _).trans test)).trans
    (PMF.pure_map ..)))).trans_le ?_
  show PMF.pure (sound _ u.1.2) true ≤ _
  cases decide (Wins g κ a k o)
  exacts [le_rfl, (PMF.coe_le_one ..).trans_eq (by simp)]
/-- A list that wins the ideal game wins the game below. -/
theorem list_last {n : Mirror.Lasting L kem} (h : Listing g κ f a v H d site w P k cl) (o : Forgery (types L kem.EK)) :
    leftFin g κ o ((a, (n, v), f), k) ≤ (rightList g κ).fin o ((n, H), (g.bare κ).low.booked (g.up κ d w) cl) := by
  refine (left_fin o _).trans ?_
  by_cases win : Wins g κ a k o
  swap
  · simp [win]
  obtain ⟨⟨⟨prot, light, e, me, new⟩, both⟩, strict⟩ := win
  have rel := h.free.rel
  have apart := apart_base both
  have out (τ) (u) := new (h.released prot strict (τ := τ) u)
  unfold muAt at out
  rw [rel.pub] at out
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans (((g.at' κ d site).low.listing_fin w _ cl
    (fun x a y b => Base.no_clash apart (rel.ties.global.inputs x a) (rel.ties.global.inputs y b))
    ⟨rel.ties.short, ((Nat.le_add_right ..).trans rel.ties.handed.lists).trans (rel.ties.handed.next.trans rel.facts.cap),
      (Base.opened_le (A := attempts a.log) apart fun e m => ?_).trans rel.facts.count⟩ (rel.ties.matched both.1)).trans ?_)))
  · obtain ⟨p, k, t, msg, run, o, z, -, ev, -, -, b, -⟩ := rel.logged e m
    exact ⟨b.2.2.2.2, fun x mem => ⟨_, run, _, _, ⟨_, _, ev⟩, rfl, mem⟩⟩
  rw [if_pos light]
  exact (congrArg (PMF.pure · true) (decide_eq_true ⟨_, rfl, .inl ⟨e, me, out⟩⟩)).trans (PMF.pure_apply_self _)

/-! ## The run of the adversary -/
theorem list_move {n : Setting L kem} (fits : Fits C) (ok : κ₀.ok = κ.x') (h : Listing g κ n.2 a v H d site w P k cl)
    (x : Move (scheme F)) (Φ Φ') (dead : ∀ r (a' : Players F) u k', Tables.Over C a' → Φ (r, (a', u), k') = 0)
    (next : ∀ r f' a' v' H' d' site' w' P' k' cl', Listing g κ f' a' v' H' d' site' w' P' k' cl' →
      Φ (r, (a', (n.1, v'), f'), k') ≤ Φ' (r, (n.1, H'), (g.bare κ).low.booked (g.up κ d' w') cl')) :
    avg (leftHost g κ κ₀ x ((a, (n.1, v), n.2), k)) Φ ≤
      avg ((rightList g κ).host x ((n.1, H), (g.bare κ).low.booked (g.up κ d w) cl)) Φ' := by
  refine (Keyed.left_ask ..).trans_le ?_
  by_cases both : Both F a.trace
  swap; · exact (move_dead (.inl both) x _ fun r a' u o => dead r a' u _ o).trans_le zero_le
  have rel := h.free.rel
  refine (move_kept rel h.kept x _).trans ((rel.shows h.free.shows x _).trans ((move_le hands fits rel x _ (fun r =>
      ⨅ cl' : Book (setup E C), ⨅ _ : (Grows H.log r.2.1.2.log ∧ ∀ e ∈ cl'.1, e ∈ cl.1 ∨ Closes H r.2.1.2 w.mem x r.1 e) ∧
        (g.bare κ).low.Fair r.2.2 cl'.2, Φ' (r.1, r.2.1, (g.bare κ).low.booked r.2.2 cl'))
    (fun r a' u o => by simp only [dead r a' u _ o, ite_self]) fun r f' a' v' H' d' site' w' P' h' => ?_).trans ?_))
  · split_ifs with b c
    rotate_left; · exact zero_le
    · exact zero_le
    refine le_iInf₂ fun cl' ⟨⟨sub, new⟩, fair⟩ => next _ _ _ _ _ _ _ _ _ _ _ ⟨⟨h', b, fun e m => h'.log ▸ ?_⟩, c.1, fair, fun e m p t => ?_⟩
    · exact (new e m).elim (fun m => (h.free.entered e m).mono (rel.log ▸ sub) (List.subset_append_right ..))
        (h.free.added ok (apart_base both) sub)
    · exact ((new e m).elim (h.bodied e) (h.added (apart_base both)) p t).imp_left (c.2 _ _ _)
  · refine le_of_le_of_eq ?_ (avg_under (g.bare κ).low.listing (toWide F C) g.side x (n.1, H) _ Φ').symm
    exact (avg_under (g.bare κ).low.beneath (toWide F C) g.side x (n.1, H) _ _).trans_le
      (layer_lists x n.1 H (fun (r : x.Reply × (toWide F C).σ) t => Φ' (r.1, r.2, t)) _ cl h.fair)
theorem list_dead (p : AfterKeygen.Player F) : ∀ (a : Players F) u k, Tables.Over C a →
    val (leftHost g κ κ₀) (leftFin g κ) p ((a, u), k) = 0 := by
  induction p with
  | ret o =>
    refine fun a u k n => (val_ret ..).trans (le_antisymm ((left_fin o u).trans_eq ?_) zero_le)
    rw [decide_eq_false fun z : Wins g κ a k o => n.elim (· z.1.2) fun l => l.1.exposed (l.2.origin z.1.1.1.1 ▸ z.1.1.1 :)]
    exact (PMF.pure_apply ..).trans (if_neg nofun)
  | draw q f ih => exact fun a u k n => (val_draw ..).trans ((congrArg _ (funext fun b => ih b a u k n)).trans (avg_const ..))
  | ask x f ih => exact fun a u k n => (val_ask ..).trans ((Keyed.left_ask ..).trans (move_dead (k := (u.1.1, u.2)) n x _ fun r a' u' n' => ih r a' u' _ n'))
theorem list_run (fits : Fits C) (ok : κ₀.ok = κ.x') (n : Mirror.Lasting L kem) (p : AfterKeygen.Player F) :
    ∀ f a v H d site w P k cl, Listing g κ f a v H d site w P k cl → val (leftHost g κ κ₀) (leftFin g κ) p ((a, (n, v), f), k) ≤
      val (rightList g κ).host (rightList g κ).fin p ((n, H), (g.bare κ).low.booked (g.up κ d w) cl) := by
  induction p with
  | ret o => exact fun _ a v H d site w P k cl h => (val_ret ..).trans_le ((list_last h o).trans_eq (val_ret ..).symm)
  | draw q f ih => exact fun _ a v H d site w P k cl h =>
      (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b _ a v H d site w P k cl h).trans_eq (val_draw ..).symm)
  | ask x f ih => exact fun fl a v H d site w P k cl h => (val_ask ..).trans_le ((list_move (n := (n, fl)) fits ok h x _ _
      (fun r a' u k' o => list_dead (f r) a' u k' o) fun r f' a' v' H' d' site' w' P' k' cl' h' =>
        ih r f' a' v' H' d' site' w' P' k' cl' h').trans_eq (val_ask ..).symm)
end Graupel.Reshare.Strong.Simulation
namespace Graupel.Reshare.Strong
open Common Common.Threshold Simulation
attribute [local irreducible] rings
theorem simulated : Simulated := fun E L kem F C g κ x x' k q fits short zero => by
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := by simp
  have idle (s st) (m : st ∈ (cores F k.1 κ.table x s).held) (r) : st.run r = .idle := by
    simp only [cores] at m
    split_ifs at m <;> cases m
    rfl
  exact (fixed_run (g.cells κ.below) (AfterKeygen.noted F C Out.cell (Runs.sorting F C) κ)
    (fun f w => Release.judged F (strictly F) (f, w)) q _).trans_le (list_run (κ := κ.below) (κ₀ := κ) fits rfl k q _ _ _ _ _ _ _ _ [] ([], [])
    ⟨⟨Mirror.Keyed.rel_start g κ x x' k short zero, ⟨fun s st m r _ _ _ _ _ _ u => (nomatch (idle s st m r).symm.trans u),
      fun s st m r _ _ _ _ u => (nomatch (idle s st m r).symm.trans u), fun _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim⟩, nofun⟩, .start .., ⟨⟨fun _ _ => rfl, nofun⟩, nofun⟩, nofun⟩)
end Graupel.Reshare.Strong
