import Graupel.Proof.Release.Mirror
import Graupel.Proof.Resharing.LastMessageRight
import Graupel.Proof.Resharing.Release.Outer
import Graupel.Proof.Resharing.TopAll
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel across resharing at a true release: the simulation -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under hashOf val_call first_under first_on fix_comp host_on)
open Graupel.Proof.Two.Up (start)
open Graupel.Proof.Sign (Yields)
open Graupel.Reshare.Runs hiding Entry
open Graupel.Mirror (Under Makes shares floor yields_then yields_loop)
open Graupel.LastMessage (Does onLeft)
open Graupel.Release (Closing closings freed)
open Graupel.Reshare.Release (Entry entries Released)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α : Type}
attribute [local irreducible] rings
/-- The log stays or gains one event. -/
def Grows (w w' : Log (scheme F)) : Prop := w' = w ∨ ∃ e, w' = w.add e
/-- A last message that the move x with the reply r adds to the list, from the memory m below. -/
def Closes (H H' : Holding F) (m : Wide.Memory (setup E C)) (x : Move (scheme F)) (r : x.Reply) (d : Closing (setup E C)) : Prop :=
  ∃ i run z st t rid v live a, (⟨x, r⟩ : (x : Move (scheme F)) × x.Reply) =
    ⟨.step i run (.inr (.inl (.values d.ls))), some (.inl (.responseShares z), [])⟩ ∧
  ¬ H.log.Corrupt i ∧ H.flags.Holds (H.core i).seat ∧ (H.core i).held = some st ∧ st.run run = .told t rid v live ∧ st.Alive rid ∧
  (live a).isSome ∧ Event.step (S := scheme F) i run (.inr (.inl (Input.values d.ls))) (Sum.inl (Output.responseShares z)) [] ∈ H'.log.events ∧
  m.tries ((H.ghost.numbers (H.core i).seat).batch rid) a = .told d.a d.W d.r d.o ∧ d.ls a = some d.l'
namespace Tables
variable (g : Tables F C) (κ : Up.Keys engine)
def leftFree := (Release.sorted F C).fix (g.cells κ)
def rightFree := (g.bare κ).low.freeing.under (toWide F C) g.side
variable {g κ}

/-! ## The games below, with the list of last messages -/
theorem freeing_ge {c : Below E C → Prop} {P : α → Prop} {J : Wide.Memory (setup E C) → List (Closing (setup E C)) → Prop}
    {Q : α → List (Closing (setup E C)) → Prop} {p : Lower E L kem C α} (h : Makes (onLeft c) P p)
    (keep : ∀ y (u : (g.bare κ).low.beneath.σ) l, c y → J u.1.2 l → ∀ r ∈ ((g.bare κ).low.beneath.host y u).support, J r.2.1.2 (closings u.1.2 y ++ l))
    (fin : ∀ a m l, P a → J m l → Q a l) (X) : ∀ u l, J u.1.2 l →
    Hop.val (Up.beside g.side (g.bare κ).low.beneath.host) (fun a u => ⨅ l, ⨅ _ : Q a l, X a ((g.bare κ).low.beside u l)) p u ≤
      Hop.val (Up.beside g.side (g.bare κ).low.freeing.host) X p ((g.bare κ).low.beside u l) := by
  induction p with
  | ret a => exact fun u l j => (val_ret ..).trans_le ((iInf₂_le l (fin _ _ _ h j)).trans_eq (val_ret ..).symm)
  | draw q k ih => exact fun u l j => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) u l j).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun u l j => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact (avg_le_avg fun r m => ih r.1 (h.2 _ trivial) r.2 _ (keep y u l h.1 j r m)).trans_eq (Graupel.Mirror.Low.freeing_ask ..).symm
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ (h.2 _ trivial) u l j
theorem freeing_open {P : α → Prop} {Q : α → List (Closing (setup E C)) → Prop} {p : Lower E L kem C α}
    (h : Makes (onLeft fun y => Open (kem := kem) (.inr y)) P p) (X u l) (fin : ∀ a, P a → Q a l) :
    Hop.val (Up.beside g.side (g.bare κ).low.beneath.host) (fun a u => ⨅ l, ⨅ _ : Q a l, X a ((g.bare κ).low.beside u l)) p u ≤
      Hop.val (Up.beside g.side (g.bare κ).low.freeing.host) X p ((g.bare κ).low.beside u l) :=
  freeing_ge (J := fun _ l' => l' = l) h (fun y _ _ c j _ _ => by cases y <;> first | exact j | exact c.elim)
    (fun a _ _ p j => j ▸ fin a p) X u l rfl
theorem layer_ge (x : Move (scheme F)) (k : Lasting L kem) (H : Holding F) (X u l) :
    Hop.val (Up.beside g.side (g.bare κ).low.beneath.host) (fun r u' => ⨅ l', ⨅ _ : Grows H.log r.2.2.log ∧
      ∀ d ∈ l', d ∈ l ∨ Closes H r.2.2 u.1.2 x r.1 d, X r ((g.bare κ).low.beside u' l')) ((toWide F C).host x (k, H)) u ≤
      Hop.val (Up.beside g.side (g.bare κ).low.freeing.host) X ((toWide F C).host x (k, H)) ((g.bare κ).low.beside u l) := by
  suffices Makes (onLeft fun y => Open (kem := kem) (.inr y)) (fun r => Grows H.log r.2.2.log) ((toWide F C).host x (k, H)) ∨ _ from
    this.elim (fun h => freeing_open h X u l fun _ p => ⟨p, fun _ => .inl⟩) id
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
    refine .inr (freeing_ge (c := fun y => ∃ a, (live a).isSome ∧ y = .close n a v')
      (P := fun r => ∃ z, r.1 = some (.inl (Output.responseShares z), []) ∧ r.2.2.log = H.log.add
        (.step i run (.inr (.inl (Input.values v'))) (.inl (Output.responseShares z)) []))
      (J := fun m l' => (∀ a A W r o, m.tries n a = .told A W r o → u.1.2.tries n a = .told A W r o) ∧ ∀ d ∈ l', d ∈ l ∨
        d.ls = v' ∧ ∃ a, (live a).isSome ∧ u.1.2.tries n a = .told d.a d.W d.r d.o ∧ d.ls a = some d.l')
      (Does.map (makes_serve h ?_ _) ?_) ?_ ?_ X u l ⟨fun _ _ _ _ _ => id, fun _ => .inl⟩)
    · rintro _ w ⟨a, c, rfl⟩; exact ⟨⟨a, c, rfl⟩, fun _ _ => trivial⟩
    · rintro y ⟨z, out⟩; exact ⟨z, by rw [out]; rfl, by rw [out]; rfl⟩
    · rintro _ w l' ⟨a, c, rfl⟩ ⟨old, j⟩ r m
      refine ⟨fun b A W q o z => old b A W q o ?_, fun d hd => (List.mem_append.1 hd).elim (fun hd => .inr ?_) (j d)⟩
      · obtain y | y := Graupel.Mirror.Low.close_over _ _ _ _ r m <;> rw [y] at z
        · exact z
        by_cases q : b = a
        · subst q; cases (LastMessage.put_same ..).symm.trans z
        · exact (LastMessage.put_ne _ fun y => q y.2).symm.trans z
      · simp only [closings] at hd
        split at hd
        · next A W q o l₁ y z => obtain rfl := List.mem_singleton.1 hd; exact ⟨rfl, a, c, old _ _ _ _ _ y, z⟩
        · cases hd
    · rintro r - l' ⟨z, out, ev⟩ ⟨-, j⟩
      refine ⟨.inr ⟨_, ev⟩, fun d m => (j d m).imp_right fun ⟨same, n, c, w, q⟩ =>
        ⟨i, run, z, st, t, rid, v, live, n, by rw [same, out]; rfl, ok.1, holds, held, a, b, c, ?_, w, q⟩⟩
      rw [same, ev]; exact List.mem_cons_self

/-! ## The record above and the list below -/
variable (F C) in
/-- The inputs of the two pads of a last message. -/
def _root_.Graupel.Reshare.Mirror.padsOf (T : Up.Table engine) (d : Closing (setup E C)) : Context × Context :=
  let f (x : Wide.Input (setup E C)) : Context := let n := x.name (links F C); ⟨n.2.1, n.2.2.1, n.2.2.2⟩
  (f (d.lock T), f (d.z T))
variable (g κ) in
def Entered (w : Log (scheme F)) (k : List (Entry L)) (d : Closing (setup E C)) : Prop :=
  let view := (links F C).hash (d.W.requestIn (links F C))
  ∃ p : L.Place, d.W.task.target = p.val ∧ (model F).Line w true (holding w 0) (holding w p) ∧
    (L.t p ≤ #d.W.task.set ∧ ∀ j ∈ d.W.task.set, j.val < L.n p) ∧ (d.ls d.a.i).isSome ∧ ∃ run msg o o' z z',
    Event.step (S := scheme F) (p, d.a.party) run (signs w.pub.1.pk (p, d.a.party) d.W.task.set msg (d.W.rid (links F C)) d.W.tries)
      (Sum.inl (Output.openers view o o')) [.release view] ∈ w.events ∧ g.muAt κ w.pub.1 msg = d.W.mu ∧
    Event.step (S := scheme F) (p, d.a.party) run (.inr (.inl (Input.openers d.r))) (Sum.inl (Output.valueShares z)) [] ∈ w.events ∧
    Event.step (S := scheme F) (p, d.a.party) run (.inr (.inl (Input.values d.ls))) (Sum.inl (Output.responseShares z')) [] ∈ w.events ∧
    (d.Holds κ w.pub.1.below → ((p, d.a.party), run, padsOf F C w.pub.1.below d) ∈ k)
variable (κ) in
/-- The machines of committee 0 hold the dealer's shares of the opening key. -/
def _root_.Graupel.Reshare.Mirror.TrueShares (C : Finset (Seat L)) (core : Seat L → Core E L) : Prop := ∃ c, ∀ j, ∃ st, (core (0, j)).held = some st ∧
  st.secrets.id = j ∧ st.secrets.share = (setup E C).share ((setup E C).whole κ) c j
variable (g κ) in
structure Freeing (f : Flags L) (a : Players F) (v : Vault L kem.CT) (H : Holding F) (d : Deep E C) (site : Digest → ℕ × Digest × ℕ)
    (w : Under E (L.t 0) (L.n 0) (bad C 0)) (P : Past L) (k : List (Entry L)) (cl : List (Closing (setup E C))) : Prop where
  (rel : g.Rel κ f a v H d site w P) (shows : Shows (g.muAt κ a.log.pub.1) a.log a.core a.trace.base)
  (shares : TrueShares κ C a.core) (entered : ∀ e ∈ cl, g.Entered κ a.log k e)
variable {f : Flags L} {a : Players F} {v : Vault L kem.CT} {H H' : Holding F} {d : Deep E C} {site : Digest → ℕ × Digest × ℕ}
  {w : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L} {k k' : List (Entry L)} {cl : List (Closing (setup E C))}
theorem Entered.mono {w w' e} (h : g.Entered κ w k e) (grows : Grows w w') (sub' : k ⊆ k') : g.Entered κ w' k' e := by
  obtain ⟨p, t, line, q, s, run, msg, o, o', z, z', u, m, x, y, i⟩ := h
  obtain rfl | ⟨ev, rfl⟩ := grows
  · exact ⟨p, t, line, q, s, run, msg, o, o', z, z', u, m, x, y, fun t => sub' (i t)⟩
  · exact ⟨p, t, Out.line_add line, q, s, run, msg, o, o', z, z', List.mem_cons_of_mem _ u, m, List.mem_cons_of_mem _ x,
      List.mem_cons_of_mem _ y, fun t => sub' (i t)⟩
theorem phase {core : Seat L → Core E L} (h : TrueShares κ C core) (fits : Fits C) (s : State E) (ct) :
    ∑ j ∈ ({j | j.val < L.t 0} : Finset Party), phaseShare ((core (0, j)).held.getD s).secrets {j | j.val < L.t 0} ct = (setup E C).phase κ ct := by
  obtain ⟨c, e⟩ := h
  have most := (fits.2 0).2
  refine (sum_congr rfl fun j _ => ?_).trans (Two.Up.Setup.Fits.phase (Two.Actual.fits _ _ _ E.host _ _ _ most.1 most.2 fits.1)
    ⟨fun j m => (mem_filter.1 m).2.trans_le most.1, (Fin.card_filter_val_lt.trans (min_eq_right (most.1.trans most.2))).ge⟩ κ c ct)
  obtain ⟨st, a, b, e⟩ := e j
  rw [a, Option.getD_some, phaseShare, b, e]; rfl
theorem Freeing.added (h : g.Freeing κ f a v H d site w P k cl) (fits : Fits C) (apart : Graupel.Apart F.base a.trace.base)
    (grows : Grows H.log H'.log) {x r e} (c : Closes H H' w.mem x r e) : g.Entered κ H'.log (entries F a.core x r ++ k) e := by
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
  have pub : H'.log.pub = a.log.pub := by obtain e | ⟨_, e⟩ := grows <;> rw [e] <;> rfl
  have sub : a.log.events ⊆ H'.log.events := by
    obtain e | ⟨_, e⟩ := grows <;> rewrite [e]; exacts [List.Subset.refl _, List.subset_cons_self ..]
  have line : (model F).Line H'.log true (holding H'.log 0) (holding H'.log i.1) := by
    obtain e | ⟨_, e⟩ := grows <;> rw [e]; exacts [h.rel.lined.line holds, Out.line_add (h.rel.lined.line holds)]
  refine ⟨i.1, (congrArg Wide.Task.target waved.2.1.task).trans here, line, ⟨(congrArg L.t here).symm.trans_le (waved.1.2.1.trans_eq (congrArg card task.symm)),
    fun j u => (waved.1.2.2 j (task ▸ u)).trans_eq (congrArg L.n here)⟩, Option.isSome_iff_exists.2 ⟨l', value⟩, run, msg, n, n', z', z, sub ?_,
    pub ▸ mu, sub second, ev, fun holds => List.mem_append_left _ ?_⟩
  · show Event.step (S := scheme F) i run (signs H'.log.pub.1.pk i W'.task.set msg (W'.rid (links F C)) W'.tries) _ _ ∈ _
    rw [task, ← waved.2.1.2.1, pub]
    exact waved.2.1.2.1 ▸ first
  · rw [pub, h.rel.pub] at holds ⊢
    have opens : Graupel.Release.Opens (fun j => (a.core (0, j)).held.getD st) {j | j.val < L.t 0} st.secrets at' y l' := by
      unfold Graupel.Release.Opens Graupel.Release.plaintext
      rw [phase h.shares fits, phase h.shares fits, m.2.secrets]
      exact holds
    simp only [entries, show (a.core i).held = some st from mem, Option.elim, was]
    refine List.mem_filterMap.2 ⟨at', List.mem_finRange at', ?_⟩
    rw [hy, show ls at' = some l' from value, view]
    refine (if_pos opens).trans ?_
    rw [m.2.secrets]
    rfl
theorem Freeing.unfreed (h : g.Freeing κ f a v H d site w P k cl) {o : Forgery (types L kem.EK)} (origin : o.origin = holding a.log 0)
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
  refine new ((links F C).hash (c.W.requestIn (links F C)), c.r, c.ls) (padsOf F C a.log.pub.1.below c) (holding a.log p) (origin ▸ line) ⟨r, ⟨rfl, rfl⟩, ?_, fun s mem hon => ?_,
    fun _ s _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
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

/-! ## The last step -/
variable (g κ) in
def WinsFree (a : Players F) (k : List (Entry L)) (f : Forgery (types L kem.EK)) : Prop :=
  let μ := Hops.Core.muOf (hashOf (g.bare κ).low.top) a.log.pub.1.pk
  (((Sign.Valid (hashOf (g.bare κ).low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
    (model F).Protects a.log (strictAt 4) f.origin) ∧ Release.Unsigned F k a.log f ∧ Both F a.trace) ∧ μ f.msg ∉ (others a.log f.msg).map μ
theorem free_fin (o : Forgery (types L kem.EK)) (u) : (g.leftFree κ).fin o ((a, u), k) ≤ PMF.pure (decide (g.WinsFree κ a k o)) true := by
  let t (z : Oracles) : z.Ans := g.cells κ (.inl z)
  have ora {δ : Type} (y) : Yields (fixed t : Prog _ _ δ → _) (call (Sum.inl (Oracle.H y))) (hashOf (g.bare κ).low.top y) := fun _ => rfl
  have test : fixed t (Release.strictly F o a k) = .pure (decide (g.WinsFree κ a k o)) := by
    refine (Yields.fixed (((yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _).map _).bind
      ((Sign.yields_digest ora _ _).bind (yields_then (yields_loop (Sign.yields_digest ora _) _ []) _)))).trans (congrArg PMF.pure ?_)
    have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
        (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
    exact join Iff.rfl
  refine (Up.fin_on ..).trans_le ((congrArg (· true) ((fixed_map ..).trans ((congrArg (PMF.map _)
    ((Out.fixed_cell _ _).trans test)).trans (PMF.pure_map ..)))).trans_le ?_)
  show PMF.pure (sound _ u.1.2) true ≤ _
  cases decide (g.WinsFree κ a k o)
  exacts [le_rfl, (PMF.coe_le_one ..).trans_eq (by simp)]
theorem free_last {n : Lasting L kem} (h : g.Freeing κ f a v H d site w P k cl) (o : Forgery (types L kem.EK)) :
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
theorem left_ask (x s Φ) : avg ((g.leftFree κ).host x (s, k)) Φ =
    avg ((g.leftGame .opened κ).host x s) fun r => Φ (r.1, r.2, entries F s.1.core x r.1 ++ k) := by
  refine Eq.trans ?_ (congrArg (avg · _) (host_on ..)).symm
  exact (congrArg (avg · Φ) ((host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem shares_kept {n : Setting L kem} (u : TrueShares κ C a.core) (x : Move (scheme F)) (Φ) :
    avg ((g.leftGame .opened κ).host x (a, (n.1, v), n.2)) Φ ≤
      avg ((g.leftGame .opened κ).host x (a, (n.1, v), n.2)) fun r => if TrueShares κ C r.2.1.core then Φ r else 0 := by
  cases x with
  | oracle z => refine (left_oracle ..).trans_le (le_of_le_of_eq ?_ (left_oracle ..).symm); exact (if_pos u).ge
  | corrupt i => refine (left_corrupt ..).trans_le (le_of_le_of_eq ?_ (left_corrupt ..).symm); exact (if_pos u).ge
  | ideal _ x => exact x.elim
  | step s r x =>
    rw [left_step, left_step]
    split_ifs with ok
    swap; · rfl
    refine (val_turned ..).trans (val_le fun z t => ?_)
    split_ifs with b e
    · rfl
    · refine (e (u.imp fun c all j => ?_)).elim
      obtain ⟨st, held, rest⟩ := all j
      by_cases q : (0, j) = s
      swap; · exact ⟨st, (congrArg Core.held (update_of_ne q ..)).trans held, rest⟩
      subst q
      have self (c : Core E L) : update a.core (0, j) c (0, j) = c := update_self ..
      rcases b with ⟨st₀, x', y, c, -, rfl, did⟩ | ⟨-, c | c⟩
      · cases c.symm.trans held
        exact ⟨y.2, congrArg Core.held (self _), did.secrets ▸ rest⟩
      · exact ⟨st, (congrArg Core.held (self _)).trans (c.trans held), rest⟩
      · cases c.1.symm.trans held
    all_goals exact zero_le
theorem free_move {n : Setting L kem} (hands : Hands) (fits : Fits C) (h : g.Freeing κ n.2 a v H d site w P k cl) (x : Move (scheme F)) (Φ Φ')
    (dead : ∀ r (a' : Players F) u k', Over C a' → Φ (r, (a', u), k') = 0)
    (next : ∀ r f' a' v' H' d' site' w' P' k' cl', g.Freeing κ f' a' v' H' d' site' w' P' k' cl' →
      Φ (r, (a', (n.1, v'), f'), k') ≤ Φ' (r, (n.1, H'), (g.bare κ).low.beside (g.up κ d' w') cl')) :
    avg ((g.leftFree κ).host x ((a, (n.1, v), n.2), k)) Φ ≤
      avg ((g.rightFree κ).host x ((n.1, H), (g.bare κ).low.beside (g.up κ d w) cl)) Φ' := by
  refine (left_ask ..).trans_le ?_
  by_cases both : Both F a.trace
  swap; · exact (move_dead (.inl both) x _ fun r a' u o => dead r a' u _ o).trans_le zero_le
  refine (shares_kept h.shares x _).trans ((h.rel.shows h.shows x _).trans ((move_le hands fits h.rel x _ (fun r => ⨅ cl', ⨅ _ :
      Grows H.log r.2.1.2.log ∧ ∀ e ∈ cl', e ∈ cl ∨ Closes H r.2.1.2 w.mem x r.1 e, Φ' (r.1, r.2.1, (g.bare κ).low.beside r.2.2 cl'))
    (fun r a' u o => by simp only [dead r a' u _ o, ite_self]) fun r f' a' v' H' d' site' w' P' h' => ?_).trans ?_))
  · split_ifs with b c
    rotate_left; · exact zero_le
    · exact zero_le
    refine le_iInf₂ fun cl' ⟨sub, new⟩ => next _ _ _ _ _ _ _ _ _ _ _ ⟨h', b, c, fun e m => h'.log ▸ ?_⟩
    exact (new e m).elim (fun m => (h.entered e m).mono (h.rel.log ▸ sub) (List.subset_append_right ..)) (h.added fits (apart_base both) sub)
  · refine le_of_le_of_eq ?_ (avg_under (g.bare κ).low.freeing (toWide F C) g.side x (n.1, H) _ Φ').symm
    exact (avg_under (g.bare κ).low.beneath (toWide F C) g.side x (n.1, H) _ _).trans_le
      (layer_ge x n.1 H (fun (r : x.Reply × (toWide F C).σ) t => Φ' (r.1, r.2, t)) _ cl)
theorem free_dead (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) : ∀ (a : Players F) u k, Over C a →
    Hop.val (g.leftFree κ).host (g.leftFree κ).fin p ((a, u), k) = 0 := by
  induction p with
  | ret o =>
    refine fun a u k n => (val_ret ..).trans (le_antisymm ((free_fin o u).trans_eq ?_) zero_le)
    rw [decide_eq_false fun z : g.WinsFree κ a k o => n.elim (· z.1.2.2) fun l => l.1.exposed (l.2.origin z.1.1.2.1 ▸ z.1.1.2 :)]
    exact (PMF.pure_apply ..).trans (if_neg nofun)
  | draw q f ih => exact fun a u k n => (val_draw ..).trans ((congrArg _ (funext fun b => ih b a u k n)).trans (avg_const ..))
  | ask x f ih => exact fun a u k n => (val_ask ..).trans ((left_ask ..).trans (move_dead (k := (u.1.1, u.2)) n x _ fun r a' u' n' => ih r a' u' _ n'))
theorem free_run (hands : Hands) (fits : Fits C) (n : Lasting L kem) (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) :
    ∀ f a v H d site w P k cl, g.Freeing κ f a v H d site w P k cl → Hop.val (g.leftFree κ).host (g.leftFree κ).fin p ((a, (n, v), f), k) ≤
      Hop.val (g.rightFree κ).host (g.rightFree κ).fin p ((n, H), (g.bare κ).low.beside (g.up κ d w) cl) := by
  induction p with
  | ret o => exact fun _ a v H d site w P k cl h => (val_ret ..).trans_le ((free_last h o).trans_eq (val_ret ..).symm)
  | draw q f ih => exact fun _ a v H d site w P k cl h =>
      (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b _ a v H d site w P k cl h).trans_eq (val_draw ..).symm)
  | ask x f ih => exact fun fl a v H d site w P k cl h => (val_ask ..).trans_le ((free_move (n := (n, fl)) hands fits h x _ _
      (fun r a' u k' o => free_dead (f r) a' u k' o) fun r f' a' v' H' d' site' w' P' k' cl' h' =>
        ih r f' a' v' H' d' site' w' P' k' cl' h').trans_eq (val_ask ..).symm)

/-! ## The first step -/
variable (g κ)
theorem left_start (X) : avg (g.leftFree κ).first X = avg (g.leftGame .opened κ).first fun y => X (y.1, y.2, []) := by
  refine (congrArg (avg · X) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (Eq.symm ?_))
  exact (congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem right_start (Y) : (avg (g.rightGame κ).first fun y => Y (y.1, y.2.1, (g.bare κ).low.beside y.2.2 [])) ≤ avg (g.rightFree κ).first Y := by
  refine (first_under ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => ?_) ((first_under ..).trans (Graupel.Mirror.Low.freeing_first _)).symm)
  refine le_trans (avg_le_avg fun _ _ => le_iInf₂ fun _ e => ?_) (freeing_open (Q := fun _ l => l = []) (P := fun _ => True)
    (p := (toWide F C).first y.1) ?_ (fun (r : Given F × (toWide F C).σ) t => Y (r.1, r.2, t)) y.2 [] fun _ _ => rfl)
  · cases e; exact le_rfl
  have relay (z) := makes_relay (E := E) (kem := kem) (C := C) (c := fun y => Open (kem := kem) (.inr y)) (fun _ => trivial) z
  exact Does.then (Does.via (fun e => e.elim) _) fun _ => (relay _).then fun _ => (relay _).then fun _ => (relay _).then fun _ =>
    ⟨trivial, fun _ _ => trivial⟩
theorem free_worth (hands : Hands) (fits : Fits C) (A : Adversary F) : (g.leftFree κ).worth A ≤ (g.rightFree κ).worth A +
    avg (fixed (g.bare κ).low.top (start engine)) fun κ => indB (decide (¬ (rosters E C).Short κ κ.table)) := by
  refine ((g.left_start κ _).trans (g.left_first κ _)).trans_le (le_trans ?_ (add_le_add_left ((g.right_first κ _).ge.trans (g.right_start κ _)) _))
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ₀ m => ?_
  by_cases short : (rosters E C).Short κ₀.below κ₀.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun k _ => ?_)
  have e : given F C κ₀.table ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 k =
      given F C κ₀.table (shares (L.t 0) κ₀ a) k := by
    refine Prod.ext rfl (funext fun s => ?_)
    simp only [given, issued, cores]
    split_ifs with c u
    · have : ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 s.2 = shares (L.t 0) κ₀ a s.2 :=
        if_pos ((if_pos rfl : kept C 0 = _).ge ((bad_iff (p := 0)).2 (by rwa [show s = (0, s.2) from Prod.ext c rfl] at u)))
      rw [this]
    all_goals rfl
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  have idle (s st) (m : st ∈ (cores F k.1 κ₀.table (shares (L.t 0) κ₀ a) s).held) (r) : st.run r = .idle := by
    simp only [cores] at m
    split_ifs at m <;> cases m
    rfl
  have run := free_run hands fits k (A (given F C κ₀.table (shares (L.t 0) κ₀ a) k)) _ _ _ _ _ _ _ _ [] []
    ⟨g.rel_first κ₀ a k short, ⟨fun s st m r _ _ _ _ _ _ u => (nomatch (idle s st m r).symm.trans u),
      fun s st m r _ _ _ _ u => (nomatch (idle s st m r).symm.trans u), fun _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim⟩, ⟨a, fun j => ⟨_, by simp only [cores]; exact if_pos trivial, rfl, rfl⟩⟩, nofun⟩
  dsimp only
  rw [g.keyGen_table κ m, e]
  exact le_of_eq_of_le (congrArg (fun c : (z : Side L kem.CT) → z.Ans =>
    let M := (Release.sorted F C).fix c
    Hop.val M.host M.fin _ _) (g.cells_keys κ κ₀.below)) run
end Tables

/-! ## One family of tables for both games -/
variable (F C)
def storedFree : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  (toWide F C).comp ((Graupel.Release.control (rosters E C) (links F C) caps).comp
    ((Graupel.Release.store (rosters E C) (links F C) caps (2 ^ 32)).comp (streams' (setup E C) true)))
theorem free_mirrors (hands : Hands) (fits : Fits C) (A : Adversary F) : (Release.sorted F C).chance A ≤
    (Graupel.Release.wide (rosters E C) (links F C) caps (2 ^ 32)).chance ((toWide F C).run A) + 2 ^ (-1248 : ℝ) := by
  have := countable_joint F C
  have ge : (storedFree F C).chance A ≤ (Graupel.Release.wide (rosters E C) (links F C) caps (2 ^ 32)).chance ((toWide F C).run A) := by
    rw [storedFree, chance_comp, chance_comp, chance_comp, Graupel.Release.wide, chance_comp, composes]
    exact (Moment.renames.1 ..).symm.trans_le (Graupel.Mirror.streamed_free ..)
  let left : Up.Part (Release.sorted F C) (stored F C).ν := ⟨place F C, reading F C, place_inj F C, place_law F C .opened⟩
  let right : Up.Part (storedFree F C) (stored F C).ν := ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
  refine (Up.compare left right A A (longRows F C) fun g => ?_).trans
    (add_le_add ge (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (start engine)).support_nonempty
  have fix : (storedFree F C).fix (right.pull g) = (tables g).rightFree κ := by
    refine (fix_comp (toWide F C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F C) _) ((fix_comp ..).trans
      (congrArg₂ (fun X h => Up.Fix.under X (Graupel.Release.control (rosters E C) (links F C) caps) h)
        ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Graupel.Release.store (rosters E C) (links F C) caps (2 ^ 32)))
          (funext fun z => ?_))) (funext fun e => e.elim))))
    cases z <;> rfl
  rw [fix, long_fix g κ]
  exact (congrArg (fun h => ((Release.sorted F C).fix h).worth A) (left_fix (moment := .opened) g κ)).trans_le ((tables g).free_worth κ hands fits A)
end Graupel.Reshare.Mirror
