import Refine.Freshet.Proof.Carry.Frame
/-! # The model's steps for spares and columns -/
noncomputable section
namespace Refine.Freshet.Whole.Spares
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatten_get flatten_length cut_flatten)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
open Frame

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {m : Dealing.State Y.G} {d : Dealing.Deal Y.G}
/-- Steps in turn keep an invariant, and what each gives stays true along a relation. -/
theorem below_each {α : Type} {Inv : Dealing.State Y.G → Prop} {Le : Dealing.State Y.G → Dealing.State Y.G → Prop} (refl : ∀ m, Le m m)
    (trans : ∀ {m m' m''}, Le m m' → Le m' m'' → Le m m'') {n : ℕ} {f : Fin n → Below Y α} {Post : Fin n → α → Dealing.State Y.G → Prop}
    (step : ∀ i m, Inv m → ∀ r ∈ (below T a k (f i) m).support, Inv r.2 ∧ Le m r.2 ∧ Post i r.1 r.2)
    (mono : ∀ i x m m', Post i x m → Le m m' → Post i x m') (h : Inv m) :
    ∀ r ∈ (below T a k (each n f) m).support, Inv r.2 ∧ Le m r.2 ∧ ∀ i, Post i (r.1 i) r.2 := by
  induction n generalizing m with
  | zero =>
    intro r hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨h, refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, below_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    rw [below_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, hv, hr⟩ := hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    obtain ⟨a1, a2, a3⟩ := step 0 m h u hu
    obtain ⟨b1, b2, b3⟩ := ih (Post := fun i => Post i.succ) (fun i => step i.succ) (fun i => mono i.succ) a1 v hv
    exact ⟨b1, trans a2 b2, Fin.cases (mono _ _ _ _ a3 b2) b3⟩
variable (T κ) in
/-- What the model shows of the spares of honest dealers. -/
def spareVals (d : Dealing.Deal Y.G) (i : Party Y) (b : Lot Y) : Option (Pair × Op × Op) :=
  if i ∉ Y.C ∧ d.Spare i b then some (Y.drawn b (drawOf T κ i b).1, (drawOf T κ i b).2, ((coinsOf T κ i).seed b).1) else none
theorem act_spares (h : m.HoldsDeal κ l d) : Common.fixed T (Dealing.act m κ l a .spares) = PMF.pure (some (spareVals T κ d), m) := by
  rw [Dealing.act, h.1]
  dsimp only
  rw [if_pos h, Fix.then (Fix.each_pure (v := spareVals T κ d) fun i => Fix.each_pure fun b => ?_)]
  · rfl
  · unfold spareVals; split <;> rfl
/-- The column of l at the party j. -/
def columnAt (p : Dealing.Process Y.G) (d : Dealing.Deal Y.G) (j : Party Y) (v : Fin Y.G.V) (c : Fin 4) : F := p.column d v c (Y.G.x j)
theorem act_columns (h : m.HoldsDeal κ l d) {j : Party Y} (hj : j ∉ d.base) : Common.fixed T (Dealing.act m κ l a (.columns j)) =
    PMF.pure (if j ∈ Y.C then (some (some (columnAt (m.proc κ l) d j)), m) else
      (some none, m.put κ j { m.proc κ j with inbox := update (m.proc κ j).inbox l (some (columnAt (m.proc κ l) d j)) })) := by
  rw [Dealing.act]
  simp only [h.1]
  rw [if_pos ⟨h, hj⟩]
  split <;> rfl
/-- The columns go out, one party after the other. The string for party j is F j of the model's reply. -/
theorem below_columns (hl : l ∉ Y.C) (h : m.HoldsDeal κ l d) {skip : Party Y → Prop} [DecidablePred skip] (hs : ∀ j, skip j ↔ j = l ∨ j ∈ d.base)
    (F : Party Y → Option (Option (Fin Y.G.V → Fin 4 → Lock.F)) → Bytes) :
    ∀ r ∈ (below T a k (each Y.s.n fun j => if skip j then pure [] else ask κ l (.columns j) >>= fun w => pure (F j w)) m).support,
      ModelAt κ l m r.2 ∧ r.2.proc κ l = m.proc κ l ∧ ∀ j,
        r.1 j = (if skip j then [] else F j (some (if j ∈ Y.C then some (columnAt (m.proc κ l) d j) else none))) ∧
        (¬ skip j → j ∉ Y.C → (r.2.proc κ j).inbox l = some (columnAt (m.proc κ l) d j)) := by
  intro r hr
  refine (fun h : (_ ∧ _) ∧ _ ∧ _ => ⟨h.1.1, h.1.2, h.2.2⟩) (below_each (T := T) (a := a) (k := k) (Inv := fun m' => ModelAt κ l m m' ∧ m'.proc κ l = m.proc κ l)
    (Le := fun m₁ m₂ => ∀ j, (m₁.proc κ j).inbox l = some (columnAt (m.proc κ l) d j) → (m₂.proc κ j).inbox l = some (columnAt (m.proc κ l) d j))
    (Post := fun j x m' => x = (if skip j then [] else F j (some (if j ∈ Y.C then some (columnAt (m.proc κ l) d j) else none))) ∧
        (¬ skip j → j ∉ Y.C → (m'.proc κ j).inbox l = some (columnAt (m.proc κ l) d j)))
    (fun _ _ => id) (fun h h' j c => h' j (h j c)) (fun j m' ⟨i1, i2⟩ r hr => ?_)
    (fun j x m₁ m₂ hp le => ⟨hp.1, fun c c' => le j (hp.2 c c')⟩) ⟨ModelAt.refl, rfl⟩ r hr)
  by_cases c : skip j
  · rw [if_pos c, below_pure] at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨⟨i1, i2⟩, fun _ => id, (if_pos c).symm, fun c' => absurd c c'⟩
  · have hj := not_or.1 (mt (hs j).2 c)
    have act := ModelAt.act (T := T) (a := a) (κ := κ) (l := l) (m := m') (.columns j)
    rw [if_neg c, below_bind, below_ask T a k κ hl, act_columns (i1.holdsDeal h) hj.2, PMF.pure_bind, below_pure] at hr
    rw [act_columns (i1.holdsDeal h) hj.2] at act
    have act := i1.trans (act _ ((PMF.mem_support_pure_iff ..).2 rfl))
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    rw [i2] at act ⊢
    by_cases cj : j ∈ Y.C
    · simp only [if_pos cj, if_neg c]
      exact ⟨⟨i1, i2⟩, fun _ => id, trivial, fun _ c' => absurd cj c'⟩
    · simp only [if_neg cj, if_neg c] at act ⊢
      refine ⟨⟨act, ?_⟩, fun j' e => ?_, trivial, fun _ _ => ?_⟩
      · simp only [Dealing.State.put, update_self, update_of_ne (Ne.symm hj.1), i2]
      · by_cases e' : j' = j
        · subst e'; simp only [Dealing.State.put, update_self]
        · simpa only [Dealing.State.put, update_self, update_of_ne e'] using e
      · simp only [Dealing.State.put, update_self]
/-- Fresh values with shifted pads. -/
def shift (δ : Party Y → Fin (36 * Y.G.V) → Fq) (R : Fresh Y) : Fresh Y := { R with pad := δ + R.pad }
theorem law_shift (δ : Party Y → Fin (36 * Y.G.V) → Fq) : (Fresh.law Y).map (shift δ) = Fresh.law Y := by
  simp only [Fresh.law, Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))))
  conv_rhs => rw [← unif_map_add δ, PMF.bind_map]
  rfl

end Refine.Freshet.Whole.Spares
