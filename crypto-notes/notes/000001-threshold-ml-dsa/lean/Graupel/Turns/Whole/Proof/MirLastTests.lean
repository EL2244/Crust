import Graupel.Proof.Top.MirLastAll
import Graupel.Turns.Whole.Proof.MirFrame
import Graupel.Turns.Whole.Proof.MirTopRel
open Common.Hop Graupel.Proof
/-! Graupel with tokens: what the last step below tests, from what the ideal game tests. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under host_on)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
namespace Ground
variable {G : Ground F Z C} {l : Seen E}

/-! ## Two inputs below with one hash are equal -/
/-- The forms of the inputs that the name of a pad hashes. -/
inductive Formed (G : Ground F Z C) (l : Seen E) : Wide.Tokens.HashIn (setup E Z C) → Prop
  | task (t) : Formed G l (.task (G.task t))
  | sid (t L coin) : .inl (.task G.name t) ∈ l → Formed G l ((G.batch t L coin).sidIn (links F Z C))
  | rid (t L coin) : .inl (.task G.name t) ∈ l → hashed F Z C ((G.batch t L coin).sidIn (links F Z C)) ∈ l →
      Formed G l ((G.batch t L coin).ridIn (links F Z C))
  | ready (d x) : Formed G l (.ready d x)
  | wave (d I S μ) : Formed G l (.request d I S μ)
  | seeds (d x) : Formed G l (.seeds d x)
  | told (d x) : Formed G l (.told d x)
  | cts (ct) : Formed G l (.cts [ct])
  | half (c) : Formed G l (.half c)
  | halves (d h) : Formed G l (.halves d h)
  | weights (w) : Formed G l (.weights w)
theorem Fit.formed {x} (h : G.Fit l x) : ∀ a ∈ x.hashed (links F Z C), G.Formed l a := by
  obtain ⟨⟨t, L, coin, e⟩, listed⟩ := h
  have task : Sum.inl (HashInput.task G.name t) ∈ l := by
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
  cases x <;> simp only [Wide.Tokens.Content.chain, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at m
  case lock => rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, -, rfl⟩ <;> constructor
  all_goals rcases m with rfl | rfl | rfl | rfl | rfl <;> constructor
theorem batch_inj (apart : Apart F l) {t t' L L' coin coin'} (a : .inl (.task G.name t) ∈ l) (b : .inl (.task G.name t') ∈ l)
    (e : hashed F Z C ((G.batch t L coin).sidIn (links F Z C)) = hashed F Z C ((G.batch t' L' coin').sidIn (links F Z C))) :
    G.batch t L coin = G.batch t' L' coin' := by
  obtain ⟨e1, e2, e3⟩ := HashInput.batch.inj (Sum.inl.inj e)
  obtain rfl : t = t' := (HashInput.task.inj (Sum.inl.inj (apart _ a _ b e1))).2
  obtain rfl : L = L' := e2
  obtain rfl : coin = coin' := e3
  rfl
theorem Formed.inj (apart : Apart F l) {a b} (x : G.Formed l a) (y : G.Formed l b) (e : hashed F Z C a = hashed F Z C b) : a = b := by
  cases x <;> cases y <;> first | (cases e <;> rfl) | skip
  · rename_i t t'
    obtain rfl : t = t' := (HashInput.task.inj (Sum.inl.inj e)).2
    rfl
  · rename_i u _ _ _ v
    rw [batch_inj apart u v e]
  · rename_i u u' _ _ _ v v'
    rw [batch_inj apart u v (apart _ u' _ v' (HashInput.blocks.inj (Sum.inl.inj e)).1)]
theorem no_clash (apart : Apart F l) {x y} (a : G.Fit l x) (b : G.Fit l y) : ¬ Wide.Tokens.Clash (links F Z C) x y := by
  rintro ⟨u, m, v, m', ne, e⟩
  exact ne ((a.formed u m).inj apart (b.formed v m') (apart _ (a.2 u m) _ (b.2 v m') e))
/-- Two batches below with one identifier are equal. -/
theorem Batched.inj (apart : Apart F l) {t t' rid B B'} (a : G.Batched l t rid B) (b : G.Batched l t' rid B') : B = B' := by
  obtain ⟨⟨L, coin, rfl⟩, p₀, p₁, p₂, p₃⟩ := a; obtain ⟨⟨L', coin', rfl⟩, q₀, q₁, q₂, q₃⟩ := b
  exact batch_inj apart p₁ q₁ (apart _ p₂ _ q₂ (HashInput.blocks.inj (Sum.inl.inj (apart _ p₃ _ q₃ (p₀.symm.trans q₀)))).1)

/-! ## The cap on attempts -/
variable {c : Config (scheme F Z)} {H : Holding F Z} {w : Under E Z C}
variable (F) in
/-- The digest of the coin toss that a listed input of the batch identifier rid holds. -/
def _root_.Graupel.Turns.Whole.Mirror.sidOf (l : Seen E) (rid : Digest) : Digest :=
  if u : ∃ s L, Sum.inl (HashInput.blocks s L) ∈ l ∧ F.hash (.inl (.blocks s L)) = rid then u.choose else 0
theorem sidOf_eq (apart : Apart F l) {s L} (m : Sum.inl (HashInput.blocks s L) ∈ l) :
    sidOf F l (F.hash (.inl (.blocks s L))) = s := by
  have u : ∃ s' L', Sum.inl (HashInput.blocks s' L') ∈ l ∧ F.hash (.inl (.blocks s' L')) = F.hash (.inl (.blocks s L)) :=
    ⟨s, L, m, rfl⟩
  obtain ⟨L', p, q⟩ := u.choose_spec
  rw [sidOf, dif_pos u]
  exact (HashInput.blocks.inj (Sum.inl.inj (apart _ p _ m q))).1
theorem Rel.opened_le (h : G.Rel c l H w) (apart : Apart F l) : (Wide.Tokens.opened (links F Z C) w.mem.log).ncard ≤ 2 ^ 60 := by
  refine le_trans (le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    (Set.ncard_image_le (f := Prod.map (sidOf F l) id) (Set.toFinite _))) h.count
  rintro ⟨s, a⟩ ⟨e, m, rfl, mem⟩
  obtain ⟨t, cmd, msg, run, o, k, ev, ask, -, b, -⟩ := h.logged e m
  exact ⟨(e.2.rid (links F Z C), a), ⟨e.1, run, cmd, _, _, _, ⟨_, _, ev⟩, ask, mem⟩, congrArg (·, a) (sidOf_eq apart b.2.2.2.2)⟩
theorem Rel.origin (h : G.Rel c l H w) {f : Forgery types} (p : (model F Z).Protects c.log (strictAt 4) f.origin) :
    f.origin = holding Z.toSizes G.table.pk := by
  rcases p.1 with e | ⟨_, -, i, -, run, aux, -, x, o, n, ev, m⟩
  · exact e.trans (congrArg (fun T : Table => holding Z.toSizes T.pk) h.pub)
  · rw [h.quiet _ _ _ _ _ ev] at m; cases m
theorem Rel.honest (h : G.Rel c l H w) {k} {j : Party} (u : (model F Z).Honest c.log k j) : j ∉ C :=
  fun z => u.2 ⟨j, rfl, (h.corrupt j).2 z, fun y => y.1⟩
end Ground
theorem enough_of {w : Log (scheme F Z)} {k pk} {S : Finset Party} {P : Party → Prop} (origin : k = holding Z.toSizes pk)
    (takes : Z.Takes S) (did : ∀ j ∈ S, (model F Z).Honest w k j → P j) : (model F Z).Enough w k P := by
  subst origin
  exact takes.1.trans (card_le_card fun j m => mem_filter.2
    ⟨mem_filter.2 ⟨mem_univ _, takes.2 j m⟩, (Classical.em _).imp_left (did j m)⟩)

/-! ## The last step below -/
theorem Low.fin_eq {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S) (w : Floor C S) (o)
    (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Tokens.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.Tokens.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Hop.Rename.Matched G.reads) :
    G.beneath.fin o (G.up w) = PMF.pure (Sign.forgesOf (hashOf G.top) G.keys.table.pk o []) true := by
  have reads : Up.Reads G.top G.inner fun z => Wide.Tokens.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  have value (pk mus) : fixed G.top (Up.Held.forging o pk mus) = .pure (Sign.forgesOf (hashOf G.top) pk o mus) := by
    have hash (y) : Yields (fixed G.top : Prog _ _ Bool → _) (Up.hashing call y) (hashOf G.top y) := fun _ => rfl
    refine Yields.fixed ?_
    cases o
    exacts [.pure _, (Sign.yields_verify hash _ _ _).bind (Graupel.Mirror.yields_then (Sign.yields_digest hash _ _) _)]
  refine Eq.trans (val_pure ..) (Eq.trans (val_map ..) (Eq.trans (val_serve ..) (Eq.trans (val_map ..)
    (Eq.trans (val_map ..) (Eq.trans (Up.val_via reads ..) ?_)))))
  refine (congrArg (avg · _) (value ..)).trans ((avg_pure ..).trans ((Up.fin_on ..).trans ?_))
  have yes {y : Bool} {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (a : p) (b : q) (c : r) :
      ((y && decide p && decide q) && decide r) = y := by simp [a, b, c]
  exact congrArg (PMF.pure · true) (yes fine apart matched)
end Graupel.Turns.Whole.Mirror
