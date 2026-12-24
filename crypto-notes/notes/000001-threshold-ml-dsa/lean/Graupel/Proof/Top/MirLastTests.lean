import Graupel.Proof.Top.MirFrame
import Graupel.Proof.Top.MirLogic
import Graupel.Proof.Top.MirTopRel
/-! # Graupel: what the last step below tests, from what the ideal game tests -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
namespace Ground
variable {G : Ground F T N C} {l : Seen E}

/-! ## Two inputs below with one hash are equal -/
/-- The forms of the inputs that the name of a pad hashes. -/
inductive Formed (G : Ground F T N C) (l : Seen E) : Wide.HashIn (setup E T N C) → Prop
  | task (t) : Formed G l (.task (G.task t))
  | sid (t L coin) : .task G.name t ∈ l → Formed G l ((G.batch t L coin).sidIn (links F T N C))
  | rid (t L coin) : .task G.name t ∈ l → lift F ((G.batch t L coin).sidIn (links F T N C)) ∈ l →
      Formed G l ((G.batch t L coin).ridIn (links F T N C))
  | ready (d x) : Formed G l (.ready d x)
  | wave (d I μ) : Formed G l (.request d I μ)
  | seeds (d x) : Formed G l (.seeds d x)
  | told (d x) : Formed G l (.told d x)
  | cts (ct) : Formed G l (.cts [ct])
  | half (c) : Formed G l (.half c)
  | halves (d h) : Formed G l (.halves d h)
theorem Fit.formed {x} (h : G.Fit l x) : ∀ a ∈ x.hashed (links F T N C), G.Formed l a := by
  obtain ⟨⟨t, L, coin, e⟩, listed⟩ := h
  have task : HashInput.task G.name t ∈ l := by
    have := listed _ List.mem_cons_self
    rw [e] at this; exact this
  have sid := listed _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro a m
  rcases List.mem_cons.1 m with rfl | m
  · rw [e]; exact .task t
  rcases List.mem_cons.1 m with rfl | m
  · rw [e]; exact .sid t L coin task
  rcases List.mem_cons.1 m with rfl | m
  · rw [e] at sid ⊢; exact .rid t L coin task sid
  cases x <;> simp only [Wide.Content.chain, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at m
  case lock => rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, -, rfl⟩ <;> constructor
  all_goals rcases m with rfl | rfl | rfl | rfl | rfl <;> constructor
theorem batch_inj (apart : Apart F l) {t t' L L' coin coin'} (a : .task G.name t ∈ l) (b : .task G.name t' ∈ l)
    (e : lift F ((G.batch t L coin).sidIn (links F T N C)) = lift F ((G.batch t' L' coin').sidIn (links F T N C))) :
    G.batch t L coin = G.batch t' L' coin' := by
  obtain ⟨e1, e2, e3⟩ := HashInput.batch.inj e
  obtain rfl : t = t' := (HashInput.task.inj (apart _ a _ b e1)).2
  obtain rfl : L = L' := e2
  obtain rfl : coin = coin' := e3
  rfl
theorem Formed.inj (apart : Apart F l) {a b} (x : G.Formed l a) (y : G.Formed l b) (e : lift F a = lift F b) : a = b := by
  cases x <;> cases y <;> first | (cases e <;> rfl) | skip
  · rename_i t t'
    obtain rfl : t = t' := (HashInput.task.inj e).2
    rfl
  · rename_i u _ _ _ v
    rw [batch_inj apart u v e]
  · rename_i u u' _ _ _ v v'
    rw [batch_inj apart u v (apart _ u' _ v' (HashInput.blocks.inj e).1)]
theorem no_clash (apart : Apart F l) {x y} (a : G.Fit l x) (b : G.Fit l y) : ¬ Wide.Clash (links F T N C) x y := by
  rintro ⟨u, m, v, m', ne, e⟩
  have f := a.formed u m; have f' := b.formed v m'
  rw [hash_lift u, hash_lift v] at e
  exact ne (f.inj apart f' (apart _ (a.2 u m) _ (b.2 v m') e))

/-! ## The cap on attempts -/
variable {c : Config (scheme F T N)} {H : Holding F T N} {w : Under E T N C}
variable (F) in
/-- The digest of the coin toss that a listed input of the batch identifier rid holds. -/
def _root_.Graupel.Mirror.sidOf (l : Seen E) (rid : Digest) : Digest :=
  if u : ∃ s L, HashInput.blocks s L ∈ l ∧ F.hash (.blocks s L) = rid then u.choose else 0
theorem sidOf_eq (apart : Apart F l) {s L} (m : HashInput.blocks s L ∈ l) : sidOf F l (F.hash (.blocks s L)) = s := by
  have u : ∃ s' L', HashInput.blocks s' L' ∈ l ∧ F.hash (.blocks s' L') = F.hash (.blocks s L) := ⟨s, L, m, rfl⟩
  obtain ⟨L', p, q⟩ := u.choose_spec
  rw [sidOf, dif_pos u]
  exact (HashInput.blocks.inj (apart _ p _ m q)).1
theorem Rel.opened_le (h : G.Rel c l H w) (apart : Apart F l) : (Wide.opened (links F T N C) w.mem.log).ncard ≤ 2 ^ 60 := by
  refine le_trans (le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    (Set.ncard_image_le (f := Prod.map (sidOf F l) id) (Set.toFinite _))) h.count
  rintro ⟨s, a⟩ ⟨e, m, rfl, mem⟩
  obtain ⟨t, msg, run, o, k, ev, -, b, -⟩ := h.logged e m
  exact ⟨(e.2.rid (links F T N C), a), ⟨e.1, run, _, _, ⟨_, _, ev⟩, rfl, mem⟩, congrArg (·, a) (sidOf_eq apart b.2.2.2.2)⟩

/-! ## The forged message was not signed -/
theorem Rel.origin (h : G.Rel c l H w) {f : Forgery types} (p : (model F T N).Protects c.log (strictAt 4) f.origin) :
    f.origin = ⟨G.table.pk, committee T N⟩ := by
  rcases p.1 with e | ⟨_, -, i, -, run, aux, -, x, o, n, ev, m⟩
  · exact e.trans (congrArg (fun T' : Table => (⟨T'.pk, committee T N⟩ : Threshold.Holding types)) h.pub)
  · have none (o : Output) (k : PK) : Note.key k ∉ notes o := by cases o <;> simp [notes]
    exact (none o _ (h.noted _ _ _ _ _ ev ▸ m)).elim
/-- The other messages on which an honest party ran W1. -/
def others (c : Config (scheme F T N)) (msg : Bytes) : List Bytes := c.log.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = msg then none else some r.msg | _ => none
theorem Rel.unsigned (h : G.Rel c l H w) {f : Forgery types} (origin : f.origin = ⟨G.table.pk, committee T N⟩)
    (new : ∀ y, (model F T N).New c.log (c.log.Released y) true 4 f) (strict : G.mu f.msg ∉ (others c f.msg).map G.mu) :
    G.mu f.msg ∉ Wide.signedMus (rosters E T N C) w.mem.log := fun m => by
  obtain ⟨e, u, mu⟩ := List.mem_map.1 m
  obtain ⟨m, all⟩ := List.mem_filter.1 u
  obtain ⟨t, -, -, -, -, -, -, b, takes⟩ := h.logged e m
  let r : Request types := ⟨⟨G.table.pk, committee T N⟩, t.signers, f.msg, .inr (e.2.rid (links F T N C), e.2.tries)⟩
  have did (j : Party) (mem : j ∈ t.signers) (hon : j ∉ C) :
      c.log.Released ((links F T N C).hash (e.2.requestIn (links F T N C))) j r := by
    obtain ⟨t', msg, run, o, k, ev, mu', b', -⟩ := h.logged (j, e.2)
      (of_decide_eq_true all j (by rw [b.task]; exact mem_sdiff.2 ⟨mem, hon⟩))
    have same : t'.signers = t.signers := congrArg Wide.Task.set (b'.task.symm.trans b.task)
    obtain rfl : msg = f.msg := by
      by_contra ne
      exact strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, ev, if_neg ne⟩, mu'.symm.trans mu⟩)
    rw [same] at ev
    exact ⟨j, rfl, run, ⟨_, _, ev⟩, _, _, _, ev, List.mem_singleton_self _⟩
  have bad (j : Party) (mem : j ∈ C) : ¬ (model F T N).Honest c.log f.origin j :=
    fun z => z.2 ⟨j, rfl, (h.corrupt j).2 mem, fun y => y.1⟩
  refine new _ f.origin .first ⟨r, ⟨origin.symm, rfl⟩, ?_, fun j mem hon => did j mem fun z => bad j z hon,
    fun _ j _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
  swap
  · obtain rfl : _ = j := e
    obtain ⟨r', rfl, mem⟩ := h.released _ _ _ _ _ _ ev m
    cases h.once _ _ _ _ st ⟨_, _, ev⟩
    exact mem
  unfold Model.Enough
  refine le_trans (b := #t.signers) (by rw [origin]; exact takes.1) (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
  · rw [origin]; exact mem_filter.2 ⟨mem_univ _, takes.2 j mem⟩
  · by_cases z : j ∈ C
    exacts [.inr (bad j z), .inl (did j mem z)]
end Ground
end Graupel.Mirror
