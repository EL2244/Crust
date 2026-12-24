import Graupel.Proof.LastMessage.MirLast
import Graupel.Proof.Resharing.LastMessageRight
import Graupel.Proof.Resharing.TopLast
open Graupel.Proof
/-! # Graupel across resharing: a message that the record holds as finished counts as signed -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under hashOf val_call)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Reshare.Runs
open Graupel.Mirror (Under)
open Graupel.Mirror (viewOf lift)
open Graupel.LastMessage (Watched Tracks waveOf)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
/-- The last message d stands for steps W1, W2 and W3 of one run in the log. -/
def Shown (μ : Bytes → Bytes) (pk : PK) (events : List (Event (scheme F))) (d : Party × LastMessage.Last) : Prop :=
  ∃ (p : L.Place) (run : ℕ) (msg : Bytes) (k : _) (k' : _) (z : _) (z' : _), d.2.1.task.target = p.val ∧
  Event.step (S := scheme F) (p, d.1) run (signs pk (p, d.1) d.2.1.task.set msg d.2.1.rid d.2.1.tries)
    (Sum.inl (Output.openers (viewOf F.base d.2.1) k k')) [.release (viewOf F.base d.2.1)] ∈ events ∧ μ msg = d.2.1.mu ∧
  Event.step (S := scheme F) (p, d.1) run (.inr (.inl (Input.openers d.2.2.1))) (Sum.inl (Output.valueShares z)) [] ∈ events ∧
  Event.step (S := scheme F) (p, d.1) run (.inr (.inl (Input.values d.2.2.2.1))) (Sum.inl (Output.responseShares z')) [] ∈ events
theorem Shown.mono {μ pk} {a b : List (Event (scheme F))} {d} (h : Shown μ pk a d) (sub : a ⊆ b) : Shown μ pk b d :=
  let ⟨p, run, msg, k, k', z, z', t, u, v, x, y⟩ := h; ⟨p, run, msg, k, k', z, z', t, sub u, v, sub x, sub y⟩
namespace Tables
variable (g : Tables F C) (κ : Up.Keys engine)
structure Late (f : Flags L) (a : Players F) (v : Vault L kem.CT) (H : Holding F) (d : Deep E C) (site : Digest → ℕ × Digest × ℕ)
    (w : Under E (L.t 0) (L.n 0) (bad C 0)) (P : Past L) (s : Watched) : Prop where
  (rel : g.Rel κ f a v H d site w P) (shows : Shows (g.muAt κ a.log.pub.1) a.log a.core a.trace.base)
  (tracks : Tracks (rosters E C) (links F C) (g.mu κ) s w.mem) (shown : ∀ e ∈ s.closed, Shown (g.mu κ) a.log.pub.1.pk a.log.events e)
variable {g κ} {f : Flags L} {a : Players F} {v : Vault L kem.CT} {H H' : Holding F} {d : Deep E C} {site : Digest → ℕ × Digest × ℕ}
  {w : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L} {s : Watched} {k : Lasting L kem}
theorem Rel.mu (h : g.Rel κ f a v H d site w P) : g.muAt κ a.log.pub.1 = g.mu κ := by rw [h.pub]; rfl
theorem Rel.key (h : g.Rel κ f a v H d site w P) : a.log.pub.1.pk = κ.table.pk := by rw [h.pub]; rfl
theorem Late.added (h : g.Late κ f a v H d site w P s) (apart : Graupel.Apart F.base a.trace.base)
    (sub : H.log.events ⊆ H'.log.events) {e} (x : Added H H' s e) : Shown (g.mu κ) a.log.pub.1.pk H'.log.events e := by
  obtain ⟨i, run, v', z, st', t, rid, view', live, at', e, hon, holds, held, told, alive, lv, ev, wv, rfl⟩ := x
  rw [h.rel.log] at hon sub
  have hi : i ∉ C := fun m => hon ((h.rel.facts.corrupt i).2 m)
  have seat : (H.core i).seat = i := by rw [h.rel.core i hi]; exact h.rel.tidy.seat i
  rw [seat] at holds wv ⊢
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
  have try' := (tries at' y hy).1
  cases wv.symm.trans (h.tracks.wave _ _ _ W (by rw [try']; rfl)).1
  rw [h.tracks.seeds _ _ o (by rw [try']; rfl)]
  obtain ⟨v₁, o', z', ⟨I, msg, v₀, n, n', first, hv₁, seen⟩, second, hv, seen'⟩ := h.shows.told _ _ mem _ _ _ _ _ was
  rw [h.rel.mu] at hv₁ seen
  obtain ⟨rfl, rfl⟩ := HashInput.openers.inj (apart _ seen' _ listed (hv.symm.trans view))
  obtain ⟨-, rfl, mu⟩ := HashInput.request.inj (apart _ seen _ waved.2.2.2.2 hv₁.symm)
  refine ⟨i.1, run, msg, n, n', z', z, (congrArg Wide.Task.target waved.2.1.task).trans (congrArg (·.1) place), sub ?_, mu,
    sub second, ev⟩
  have task : W.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  show Event.step (S := scheme F) i run (signs a.log.pub.1.pk i W.task.set msg (W.rid (links F C)) W.tries) _ _ ∈ _
  rw [task, ← waved.2.1.2.1]
  exact waved.2.1.2.1 ▸ first
theorem Late.unfinished (h : g.Late κ f a v H d site w P s) (apart : Graupel.Apart F.base a.trace.base)
    {o : Forgery (types L kem.EK)} (origin : o.origin = holding a.log 0) (new : Unsigned F .answered a.log o)
    (strict : g.mu κ o.msg ∉ (others a.log o.msg).map (g.mu κ)) : ¬ s.Finished (rosters E C) (g.mu κ o.msg) := by
  rintro ⟨e, m, mu, c, mc, rid, mem, all⟩
  have named {j run hd S msg x y k k' n} (ev : Event.step (S := scheme F) j run (.inl (.sign ⟨hd, S, msg, x⟩))
      (Sum.inl (Output.openers y k k')) n ∈ a.log.events) (u : g.mu κ msg = g.mu κ o.msg) : msg = o.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, ev, if_neg ne⟩, u⟩)
  rw [h.tracks.opened] at m
  obtain ⟨⟨j, W⟩, hj, rfl⟩ := List.mem_map.1 m
  obtain ⟨p, k, t, msg, run, _, _, place, ev, -, mu', b, -⟩ := h.rel.logged _ hj
  obtain rfl := named ev (mu'.symm.trans mu)
  obtain ⟨value, W', m', wave, mem'⟩ := h.tracks.closed c mc
  obtain ⟨p', k', t', -, -, -, -, place', -, line, -, b', takes⟩ := h.rel.logged _ m'
  have task : W.task = c.2.1.task := by
    rw [wave] at rid ⊢
    obtain ⟨⟨l, coin, x⟩, -, p₁, p₂, p₃⟩ := b; obtain ⟨⟨l', coin', y⟩, -, q₁, q₂, q₃⟩ := b'
    have := apart _ p₂ _ q₂ (HashInput.blocks.inj (apart _ p₃ _ q₃ rid.symm)).1
    dsimp only at x y this
    rw [x, y] at this
    exact congrArg Wide.Fixed.task (x.trans ((Base.batch_inj apart p₁ q₁ this).trans y.symm))
  have set : c.2.1.task.set = t'.signers := by rw [wave]; exact congrArg Wide.Task.set b'.task
  have target : c.2.1.task.target = p'.val := by rw [wave]; exact (congrArg Wide.Task.target b'.task).trans place'
  obtain rfl : p = p' := Fin.ext (place.symm.trans ((congrArg Wide.Task.target b.task).symm.trans
    ((congrArg Wide.Task.target task).trans target)))
  have own : c.2.1.mu = g.mu κ o.msg := by
    obtain ⟨q, _, msg', _, _, _, _, tq, u, x, -⟩ := h.shown _ (all j (task ▸ h.tracks.logged _ hj))
    obtain rfl : q = p := Fin.ext (tq.symm.trans target)
    rw [show c.2.1.rid = W.rid (links F C) from rid] at u
    rw [← x, h.shows.once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev u _ mem (wave ▸ mem')]
  let r : Threshold.Request (types L kem.EK) :=
    ⟨holding a.log p, c.2.1.task.set.image (p, ·), o.msg, .inl (.inr (c.2.1.rid, c.2.1.tries))⟩
  have did (j : Party) (mem : j ∈ c.2.1.task.set) (hon : (p, j) ∉ C) :
      Finished a.log (viewOf F.base c.2.1, c.2.2.1, c.2.2.2.1) (p, j) r := by
    obtain ⟨q, run, msg, k, k', z, z', tq, u, x, y, y'⟩ := h.shown _ (all j (mem_sdiff.2 ⟨mem, by
      rw [show c.2.1.task.target = _ from target]; exact mt kept_bad hon⟩))
    obtain rfl : q = p := Fin.ext (tq.symm.trans target)
    obtain rfl := named u (x.trans own)
    exact ⟨⟨_, value⟩, run, z, z', ⟨_, _, u⟩, ⟨_, _, _, u, List.mem_singleton_self _⟩, y, y'⟩
  have bad (s : Seat L) (mem : s ∈ C) : ¬ (model F).Honest a.log r.share s :=
    fun z => z.2 ⟨s, rfl, (h.rel.facts.corrupt s).2 mem, fun y => y.1⟩
  refine new (viewOf F.base c.2.1, c.2.2.1, c.2.2.2.1) (holding a.log p) (origin ▸ line) ⟨r, ⟨rfl, rfl⟩, ?_, fun s mem hon => ?_,
    fun _ s _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
  · unfold Model.Enough
    have inj : Injective fun j : Party => (p, j) := fun _ _ e => congrArg Prod.snd e
    refine le_trans (b := #(c.2.1.task.set.image (p, ·))) (by
      rw [card_image_of_injective _ inj, set]; exact (congrArg L.t place').symm.trans_le takes.1) (card_le_card fun s mem => ?_)
    obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (takes.2 j (set ▸ mj)).trans_eq (congrArg L.n place')⟩, ?_⟩
    by_cases z : (p, j) ∈ C
    exacts [.inr (bad _ z), .inl (did j mj z)]
  · obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
    exact did j mj fun z => bad _ z hon
  · obtain rfl : _ = s := e
    obtain ⟨_, _, _, rfl⟩ := release_opens (h.rel.facts.noted _ _ _ _ _ ev ▸ m)
    obtain ⟨r', rfl, mem⟩ := h.rel.facts.released _ _ _ _ _ _ _ ev
    cases h.rel.facts.once _ _ _ _ st ⟨_, _, ev⟩
    exact mem
/-- A forgery that wins the ideal game passes the record and wins the game below. -/
theorem late_last (h : g.Late κ f a v H d site w P s) (o : Forgery (types L kem.EK)) :
    (g.leftGame .answered κ).fin o (a, (k, v), f) ≤ (g.rightLate κ).fin o ((k, H), (pk κ, s), g.up κ d w) := by
  refine (left_fin o _).trans ?_
  by_cases win : g.Wins .answered κ a o
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new, both⟩, strict⟩ := win
  have origin := h.rel.facts.origin prot
  have key := (congrArg (·.key) origin).trans (congrArg Table.pk h.rel.pub)
  have apart := apart_base both
  rw [h.rel.pub] at strict
  rw [key] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ?_))
  rw [if_pos light]
  refine (gives_mu (pk κ) o.msg _ _ _ _).trans ((val_pure ..).trans ?_)
  refine (congrArg ((g.at' κ d site).low.blind.fin · _) (if_neg (h.unfinished apart origin new strict))).trans
    (((g.at' κ d site).low.blind_fin w _
    (fun x a y b => Base.no_clash apart (h.rel.ties.global.inputs x a) (h.rel.ties.global.inputs y b))
    ⟨h.rel.ties.short, ((Nat.le_add_right ..).trans h.rel.ties.handed.lists).trans (h.rel.ties.handed.next.trans h.rel.facts.cap),
      (Base.opened_le (A := attempts a.log) apart fun e m => ?_).trans h.rel.facts.count⟩ (h.rel.ties.matched both.1)).trans ?_)
  · obtain ⟨p, k, t, msg, run, o, z, -, ev, -, -, b, -⟩ := h.rel.logged e m
    exact ⟨b.2.2.2.2, fun x mem => ⟨_, run, _, _, ⟨_, _, ev⟩, rfl, mem⟩⟩
  have yes : Sign.forgesOf (hashOf (g.at' κ d site).low.top) (g.at' κ d site).low.keys.table.pk (some (o.msg, o.sig)) [] = true :=
    decide_eq_true ⟨valid, List.not_mem_nil⟩
  rw [yes]
  simp
end Tables
end Graupel.Reshare.Mirror
