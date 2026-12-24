import Gyre.Party.Bridge.Proof.Defs
import Gyre.Party.Bridge.Proof.Codec
/-! # A uniform table on bytes is a uniform typed table beside a uniform private table -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Classical Finset Function MeasureTheory
open scoped ENNReal
open Gyre.Engine (Setup)
open Gyre.Keyed (Key)
open Gyre.Keyed.Typed (In)

/-- A uniform part put into a uniform whole leaves the whole uniform. -/
theorem mean_put {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (get : B → A) (put : A → B → B)
    (h₁ : ∀ a b, get (put a b) = a) (h₂ : ∀ a b, put (get b) (put a b) = b) (G : B → ℝ≥0∞) :
    (mean (unif A) fun a => mean (unif B) fun b => G (put a b)) = mean (unif B) G := by
  have inv : Involutive fun y : A × B => (get y.2, put y.1 y.2) := fun y => Prod.ext (h₁ ..) (h₂ ..)
  have := mean_unif_equiv inv.toPerm fun y => G y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (mean_const _ (mean (unif B) G))
theorem mean_update (x : Label × Input) (G : Table → ℝ≥0∞) :
    (mean (unif x.1.Out) fun v => mean (unif Table) fun g => G (update g x v)) = mean (unif Table) G :=
  mean_put (fun g : Table => g x) (fun v g => update g x v) (fun _ _ => update_self ..) (fun _ _ => by simp) G

theorem bytesOf_bitsOf (b : Seed32) : bytesOf (bitsOf b) = List.ofFn b := by
  have one : ∀ n : Fin 256, byte (∑ t : Fin 8, ((n.val / 2 ^ t.val : ℕ) : ZMod 2).val * 2 ^ t.val) = n := by decide +kernel
  refine congrArg List.ofFn (funext fun i => .trans (congrArg byte (sum_congr rfl fun t _ => ?_)) (one (b i)))
  simp only [bitsOf, show (8 * i.val + t.val) / 8 = i.val by omega, show (8 * i.val + t.val) % 8 = t.val by omega]
theorem keyOf_bytesOf (k : Key) : keyOf (bytesOf k) = k := by
  refine bytesOf_inj.1 ((bytesOf_bitsOf _).trans (List.ext_getElem (by simp) fun i h _ => ?_))
  rw [List.getElem_ofFn, List.getD_eq_getElem]

variable {p : Setup} {κ : Fixed} {wide : Bool}
theorem decode_some {b y} (h : decode (p := p) κ wide b = some y) : encode κ wide y = some b := by
  unfold decode at h
  split_ifs at h with e
  cases h; exact e.choose_spec
/-- A typed value from its law, in front of uniform bytes, gives uniform bytes. -/
theorem mean_lift {y : In p (prims κ)} {l b} (h : raw κ wide y = some (l, b)) (G : l.Out → ℝ≥0∞) :
    (mean y.law fun v => mean (unif l.Out) fun r => G (lift κ y l v r)) = mean (unif l.Out) G := by
  have key (G : (Fin 64 → Fin 256) → ℝ≥0∞) : (mean (unif Key) fun v => mean (unif (Fin 64 → Fin 256)) fun r =>
      G fun i => if i.val < 32 then (bytesOf v).getD i.val 0 else r i) = mean (unif _) G :=
    mean_put (fun r : Fin 64 → Fin 256 => bitsOf fun i => r ⟨i.val, by omega⟩)
      (fun v r i => if i.val < 32 then (bytesOf v).getD i.val 0 else r i)
      (fun v r => by simpa only [if_pos (Fin.isLt _), keyOf] using keyOf_bytesOf v)
      (fun v r => funext fun i => by
        by_cases c : i.val < 32
        · rw [if_pos c, bytesOf_bitsOf, List.getD_eq_getElem _ _ (by simpa), List.getElem_ofFn]
        · simp only [if_neg c]) G
  have coin (G : (Fin (2 ^ 25) → Fq) → ℝ≥0∞) : (mean (unif (Engine.Ext Fq)) fun v => mean (unif (Fin (2 ^ 25) → Fq)) fun r =>
      G fun k => if h : k.val < 16 then v ⟨k.val, h⟩ else r k) = mean (unif _) G :=
    mean_put (fun (r : Fin (2 ^ 25) → Fq) (k : Fin 16) => r ⟨k.val, by omega⟩) (fun v r k => if h : k.val < 16 then v ⟨k.val, h⟩ else r k)
      (fun v r => funext fun k => dif_pos k.isLt) (fun v r => funext fun k => by by_cases c : k.val < 16 <;> simp [c]) G
  have whole {A : Type} [Fintype A] [Nonempty A] (G : A → ℝ≥0∞) : (mean (unif A) fun v => mean (unif A) fun _ => G v) = mean (unif A) G := by
    simp only [mean_const]
  have hash : ∀ x, y = .hash x → l = .digest ∨ l = .view := by
    rintro x rfl
    cases x
    case task j _ k => rcases j with _ | _ <;> rcases k with _ | _ <;> cases h <;> exact .inl rfl
    case parcel w => cases w <;> cases h <;> exact .inl rfl
    case first => simp only [raw, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h; exact .inr h.2.1.symm
    case next V e => cases e <;> cases h <;> exact .inr rfl
    all_goals cases h; exact .inl rfl
  rcases y with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | x | _
  case hash => rcases hash x rfl with rfl | rfl <;> exact whole G
  case coin => cases h; exact coin G
  case kappa => cases h; exact whole G
  case stream => cases h; exact whole G
  case pad => cases h; exact whole G
  all_goals cases h <;> exact key G

variable (κ wide)
/-- The cells L filled from the typed oracle, as a program and as a mean. -/
def fill : List (Label × Input) → Table → Prog (In p (prims κ)) In.Out Table
  | [], g => pure g
  | x :: L, g => match decode (p := p) κ wide (x.1, x.2.1) with
    | some y => .ask y fun v => fill L (update g x (lift κ y x.1 v (g x)))
    | none => fill L g
def filled (p : Setup) (F : Table → ℝ≥0∞) : List (Label × Input) → Table → ℝ≥0∞
  | [], g => F g
  | x :: L, g => match decode (p := p) κ wide (x.1, x.2.1) with
    | some y => mean y.law fun v => filled p F L (update g x (lift κ y x.1 v (g x)))
    | none => filled p F L g
variable {κ wide} (F : Table → ℝ≥0∞)
theorem mean_filled (L) : mean (unif Table) (filled κ wide p F L) = mean (unif Table) F := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [← ih]
    rcases e : decode (p := p) κ wide (x.1, x.2.1) with _ | y
    · simp only [filled, e]
    simp only [filled, e]
    rw [← mean_update x, ← mean_update x (filled κ wide p F L), mean_comm, mean_comm (unif x.1.Out)]
    refine congrArg _ (funext fun g => ?_)
    simp only [update_idem, update_self]
    rw [mean_comm]
    exact mean_lift (Option.filter_eq_some_iff.1 (decode_some e)).1 fun u => filled κ wide p F L (update g x u)
theorem lazy_fill {L : List (Label × Input)} (nd : L.Nodup) (g) (T : Tab (In.Out (p := p) (π := prims κ)))
    (new : ∀ x ∈ L, ∀ y ∈ decode κ wide (x.1, x.2.1), T y = none) : mean (lazy In.law (fill κ wide L g) T) F = filled κ wide p F L g := by
  induction L generalizing g T with
  | nil => exact mean_pure _ _
  | cons x L ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.1 nd
    rcases e : decode (p := p) κ wide (x.1, x.2.1) with _ | y
    · simpa only [fill, filled, e] using ih nd g T fun z hz => new z (List.mem_cons_of_mem _ hz)
    simp only [fill, filled, e, lazy, new x List.mem_cons_self y e, mean_bind]
    refine congrArg _ (funext fun v => ih nd _ _ fun z hz y' e' => ?_)
    rw [update_of_ne, new z (List.mem_cons_of_mem _ hz) y' e']
    rintro rfl
    obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj ((decode_some e).symm.trans (decode_some e')))
    exact fresh (Prod.ext a (Subtype.ext b) ▸ hz)
theorem fixed_fill {L : List (Label × Input)} (nd : L.Nodup) (gt : (x : In p (prims κ)) → x.Out) (g : Table) :
    fixed gt (fill κ wide L g) = .pure fun x => if x ∈ L then glued κ wide gt g x else g x := by
  induction L generalizing g with
  | nil => simp only [List.not_mem_nil, if_false]; rfl
  | cons x L ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.1 nd
    rcases e : decode (p := p) κ wide (x.1, x.2.1) with _ | y <;> simp only [fill, e, fixed, ih nd] <;> congr 1 <;> funext z <;>
      by_cases hz : z = x
    · subst hz; simp [fresh, glued, e]
    · simp [hz]
    · subst hz; simp [fresh, glued, e]
    · simp [hz, glued]

theorem tables : Tables := by
  intro p κ wide F _
  have _ : ∀ x : In p (prims κ), DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : In p (prims κ), Countable x.Out := fun x => by cases x <;> infer_instance
  have nd := Finset.nodup_toList (univ : Finset (Label × Input))
  have := lazy_eq_integral In.law (Prog.draw (unif Table) (fill (p := p) κ wide univ.toList)) F fun _ => none
  simp only [avg_eq_mean, lazy, fixed, mean_bind, lazy_fill F nd _ _ fun _ _ _ _ => rfl, fixed_fill nd, mean_pure, mem_toList,
    mem_univ, if_true] at this
  exact (mean_filled F _).symm.trans this
end Gyre.Party.Bridge
