import Graupel.Proof.Resharing.SigLast
import Graupel.Proof.Resharing.TopMove
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the last step -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Up (hashOf)
open Graupel.Mirror (yields_then yields_loop)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
/-- The other messages on which an honest party ran W1. -/
def others (w : Log (scheme F)) (msg : Bytes) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.inl (.openers ..)) _ => if r.msg = msg then none else some r.msg | _ => none
theorem key_stored {pk k : PK} {o : Output ⊕ Reply kem.CT} (m : Note.key k ∈ notes (L := L) (EK := kem.EK) pk o) :
    ∃ t, o = .inr (.stored t) := by
  rcases o with o | o <;> cases o <;> first | exact ⟨_, rfl⟩ | simp [notes] at m
theorem release_opens {pk : PK} {y} {o : Output ⊕ Reply kem.CT} (m : Note.release y ∈ notes (L := L) (EK := kem.EK) pk o) :
    ∃ v a k, o = .inl (.openers v a k) := by
  rcases o with o | o <;> cases o <;> first | exact ⟨_, _, _, rfl⟩ | simp [notes] at m
/-- A protected key is the dealer's. -/
theorem Facts.origin {w : Log (scheme F)} (h : Facts C w) {f : Forgery (types L kem.EK)}
    (p : (model F).Protects w (strictAt 4) f.origin) : f.origin = holding w 0 := by
  rcases p.1 with e | ⟨_, -, i, -, run, aux, st, x, o, n, ev, m⟩
  · exact e
  · obtain ⟨t, rfl⟩ := key_stored (h.noted _ _ _ _ _ ev ▸ m)
    obtain ⟨_, _, _, st'⟩ := h.stored _ _ _ _ _ ev
    cases h.once _ _ _ _ st st'
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Lasting L kem} {fl : Flags L} {a : Players F} {v : Vault L kem.CT} {H : Holding F}
  {d : Deep E C} {site : Digest → ℕ × Digest × ℕ} {w : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L}
/-- The names of the streams that were read match their places. -/
theorem Ties.matched {core l u B n} (h : g.Ties κ fl P core l v u d site w B n) (ap : Apart F l) : Rename.Matched d.reads := by
  intro x mx y my _
  obtain ⟨s, r, o, rid, near, j, i, jn, rfl⟩ := h.handed.reads x mx
  obtain ⟨s', r', o', rid', near', j', i', jn', rfl⟩ := h.handed.reads y my
  refine ⟨fun e => ?_, fun e => congrArg Whole.under e⟩
  simp only [under_key, streamName, Sum.inl.injEq, Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨-, ⟨z, ran, -⟩, -⟩ := h.book.joined _ _ _ _ jn
  have q := h.book.request ap jn jn'
  simp only [boxName, h.handed.named _ _ _ _ jn z ran, h.handed.named _ _ _ _ jn' z (q ▸ ran), q]
theorem Rel.unsigned (h : g.Rel κ fl a v H d site w P) {f : Forgery (types L kem.EK)} (origin : f.origin = holding a.log 0)
    (new : Unsigned F .opened a.log f)
    (strict : (g.at' κ d site).mu f.msg ∉ (others a.log f.msg).map (g.at' κ d site).mu) :
    (g.at' κ d site).mu f.msg ∉ Wide.signedMus (rosters E C) w.mem.log := fun m => by
  have key : f.origin.key = (g.at' κ d site).table.pk := (congrArg (·.key) origin).trans (congrArg Table.pk h.pub)
  obtain ⟨e, u, mu⟩ := List.mem_map.1 m
  obtain ⟨m, all⟩ := List.mem_filter.1 u
  obtain ⟨p, k, t, -, -, -, -, place, -, line, -, b, takes⟩ := h.logged e m
  have target : e.2.task.target = p.val := (congrArg Wide.Task.target b.task).trans place
  let r : Threshold.Request (types L kem.EK) :=
    ⟨⟨f.origin.key, committee p⟩, t.signers.image (p, ·), f.msg, .inl (.inr (e.2.rid (links F C), e.2.tries))⟩
  have did (j : Party) (mem : j ∈ t.signers) (hon : (p, j) ∉ C) :
      a.log.Released ((links F C).hash (e.2.requestIn (links F C))) (p, j) r := by
    obtain ⟨p', k', t', msg, run, o, z, place', ev, -, mu', b', -⟩ := h.logged (j, e.2) (of_decide_eq_true all j (mem_sdiff.2
      ⟨by rw [show e.2.task = _ from b.task]; exact mem, by rw [show e.2.task.target = _ from target]; exact mt kept_bad hon⟩))
    have same : t'.signers = t.signers := congrArg Wide.Task.set (b'.task.symm.trans b.task)
    obtain rfl : p' = p := Fin.ext (place'.symm.trans ((congrArg Wide.Task.target b'.task).symm.trans target))
    obtain rfl : msg = f.msg := by
      by_contra ne
      exact strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, ev, if_neg ne⟩, mu'.symm.trans mu⟩)
    rw [same, ← key] at ev
    exact ⟨_, rfl, run, ⟨_, _, ev⟩, _, _, _, ev, List.mem_singleton_self _⟩
  have bad (s : Seat L) (mem : s ∈ C) : ¬ (model F).Honest a.log r.share s :=
    fun z => z.2 ⟨s, rfl, (h.facts.corrupt s).2 mem, fun y => y.1⟩
  refine new ((links F C).hash (e.2.requestIn (links F C))) ⟨f.origin.key, committee p⟩
    (by rw [origin]; exact line) ⟨r, ⟨rfl, rfl⟩, ?_, fun s mem hon => ?_, fun _ s _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
  · unfold Model.Enough
    have inj : Injective fun j : Party => (p, j) := fun _ _ e => congrArg Prod.snd e
    refine le_trans (b := #(t.signers.image (p, ·))) (by
      rw [card_image_of_injective _ inj]; exact (congrArg L.t place).symm.trans_le takes.1) (card_le_card fun s mem => ?_)
    obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (takes.2 j mj).trans_eq (congrArg L.n place)⟩, ?_⟩
    by_cases z : (p, j) ∈ C
    exacts [.inr (bad _ z), .inl (did j mj z)]
  · obtain ⟨j, mj, rfl⟩ := mem_image.1 mem
    exact did j mj fun z => bad _ z hon
  · obtain rfl : _ = s := e
    obtain ⟨_, _, _, rfl⟩ := release_opens (h.facts.noted _ _ _ _ _ ev ▸ m)
    obtain ⟨r', rfl, mem⟩ := h.facts.released _ _ _ _ _ _ _ ev
    cases h.facts.once _ _ _ _ st ⟨_, _, ev⟩
    exact mem
variable (g κ moment) in
/-- What a win of the ideal game means. -/
def Wins (a : Players F) (f : Forgery (types L kem.EK)) : Prop :=
  let μ := Hops.Core.muOf (hashOf (g.bare κ).low.top) a.log.pub.1.pk
  (((Sign.Valid (hashOf (g.bare κ).low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
    (model F).Protects a.log (strictAt 4) f.origin) ∧ Unsigned F moment a.log f ∧ Both F a.trace) ∧
    μ f.msg ∉ (others a.log f.msg).map μ
theorem left_fin (f : Forgery (types L kem.EK)) (u) :
    (g.leftGame moment κ).fin f (a, u) ≤ PMF.pure (decide (g.Wins moment κ a f)) true := by
  let t (z : Oracles) : z.Ans := g.cells κ (.inl z)
  have ora {δ : Type} (y) : Yields (fixed t : Prog _ _ δ → _) (call (Sum.inl (Oracle.H y))) (hashOf (g.bare κ).low.top y) :=
    fun _ => rfl
  have test : fixed t (strictly F moment (Both F) f a) = .pure (decide (g.Wins moment κ a f)) := by
    refine (Yields.fixed (((yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _).map _).bind
      ((Sign.yields_digest ora _ _).bind (yields_then (yields_loop (Sign.yields_digest ora _) _ []) _)))).trans
        (congrArg PMF.pure ?_)
    have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
        (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
    exact join Iff.rfl
  have cell {γ : Type} (p : Prog Oracles Oracles.Ans γ) : fixed (g.cells κ) (p.via Out.cell) = fixed t p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask z k ih => exact ih _
  refine (Up.fin_on ..).trans_le ((congrArg (· true) ((fixed_map ..).trans ((congrArg (PMF.map _)
    ((cell _).trans test)).trans (PMF.pure_map ..)))).trans_le ?_)
  show PMF.pure (sound _ u.1.2) true ≤ _
  cases decide (g.Wins moment κ a f)
  exacts [le_rfl, (PMF.coe_le_one ..).trans_eq (by simp)]
theorem fin_dead (f : Forgery (types L kem.EK)) (u) (dead : Over C a) :
    (g.leftGame moment κ).fin f (a, u) = 0 := by
  refine le_antisymm ((left_fin f u).trans_eq ?_) zero_le
  rw [decide_eq_false fun z : g.Wins moment κ a f => dead.elim (· z.1.2.2) fun l => l.1.exposed (l.2.origin z.1.1.2.1 ▸ z.1.1.2 :)]
  exact (PMF.pure_apply ..).trans (if_neg nofun)
/-- A forgery that wins the ideal game wins the game below. -/
theorem last_le (h : g.Rel κ fl a v H d site w P) (f : Forgery (types L kem.EK)) :
    (g.leftGame .opened κ).fin f (a, (k, v), fl) ≤ (g.rightGame κ).fin f ((k, H), g.up κ d w) := by
  refine (left_fin f _).trans ?_
  by_cases win : g.Wins .opened κ a f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new, both⟩, strict⟩ := win
  have key := (congrArg (·.key) (h.facts.origin prot)).trans (congrArg Table.pk h.pub)
  have apart := apart_base both
  rw [h.pub] at strict
  rw [key] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans (((g.at' κ d site).low.fin_eq w _
    (fun x a y b => Base.no_clash apart (h.ties.global.inputs x a) (h.ties.global.inputs y b))
    ⟨h.ties.short, ((Nat.le_add_right ..).trans h.ties.handed.lists).trans (h.ties.handed.next.trans h.facts.cap),
      (Base.opened_le (A := attempts a.log) apart fun e m => ?_).trans h.facts.count⟩ (h.ties.matched both.1)).trans ?_)))
  · obtain ⟨p, k, t, msg, run, o, z, -, ev, -, -, b, -⟩ := h.logged e m
    exact ⟨b.2.2.2.2, fun x mem => ⟨_, run, _, _, ⟨_, _, ev⟩, rfl, mem⟩⟩
  rw [if_pos light]
  have yes : Sign.forgesOf (hashOf (g.at' κ d site).low.top) (g.at' κ d site).low.keys.table.pk (some (f.msg, f.sig))
      (Wide.signedMus (g.at' κ d site).low.R w.mem.log) = true := decide_eq_true ⟨valid, h.unsigned (h.facts.origin prot) new strict⟩
  rw [yes]
  simp
end Tables
end Graupel.Reshare.Mirror
