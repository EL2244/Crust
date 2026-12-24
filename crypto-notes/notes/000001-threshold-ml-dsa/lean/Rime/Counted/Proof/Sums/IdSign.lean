import Rime.Counted.Proof.Library.Programs.BoxHash
import Rime.Counted.Proof.Sums.IdBind
import Rime.Counted.Proof.Sums.Law
open Cost Rime.Constants Rime.Core.Many Rime.Counted.Library.Programs Rime.Counted.Steering
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Core Rime.Core.Many
open Rime.Counted.Library.Programs (atop)
open Rime.Counted.Steering (light slim)
open Common (scale modq)
variable {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' d d' : Code} {a b j j' k m m' n N : ℕ} {ρ : Row} {W : World ρ.n} {x : Caps} {φ : Fees}

theorem over_made (ρ : Row) : Made 1200 fun c => ∀ E (e : Pair) w, pairs 20 e w → Ev E w ((ρ.L : Fq)⁻¹ • modq e.1) five' c 4330000 := by
  apply Exists.intro; refine ⟨fun E e w h => ?_, ?_⟩
  · have l : ((ρ.L : Fq)⁻¹).val < 2 ^ 23 := (ZMod.val_lt _).trans (by decide)
    have h0 (v : Val) : Ev E v ((ρ.L : Fq)⁻¹) (sized 24) (cst 23 ((ρ.L : Fq)⁻¹).val) 24 :=
      (ev_cst le_rfl l).as fun _ g => ⟨g.1, g.1 ▸ fq_size _⟩
    have h1 : Ev E w (modq e.1) five' _ _ := useCode (r' := five') (ev_fst (r := exact) (by rw [h.1]; rfl))
      (modq5_made.spec E e.1 ⟨rfl, slim_mono (by decide) h.2.1⟩)
    exact (Ev.out' (Ev.once (f := fun z : Fq × Vec 5 Fq => fun i => z.1 * z.2 i) (bothOf (h0 w) (Box.loadVec h1))
      fun z => Ev.want (r := table (sized (wd Common.q)))) fun _ => fq_size _).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem answer_made : Made 2500 fun c => ∀ E (z : Challenge × Pair × Vec 5 Fq) w, both light (both (pairs 40) five') z w →
    Ev E w (modq z.2.1.1 + scale z.1 z.2.2) five' c 10640000 := by
  apply Exists.intro; refine ⟨fun E z w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have h1 : Ev E w (modq z.2.1.1) five' _ _ := useCode (withFact (P := fun y => ∀ i, |y i| < 2 ^ 40) (Ev.want (r := slim 40))).1
      (modq5_made.spec E _ ⟨rfl, h.2.1.2.1⟩)
    have h2 : Ev E w (scale z.1 z.2.2) five' _ _ := Ev.want
    exact (evAddVec (h := h1) (h' := h2)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1300) evAnswer {y : Challenge} {Z : Pair} {u : Vec 5 Fq} [h : Ev E v (y, Z, u) (both light (both (pairs 40) five')) c m] :
    Ev E v (modq Z.1 + scale y u) five' (.comp answer_made.code c) (m + 10640000 + 1) := h.comp (answer_made.spec E (y, Z, u))
theorem rank_made (x : Caps) : Made 300 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E (y : Content x.ρ x.W × Fin x.ρ.n) w,
    both content (sized 4) y w → Ev E w (y.1.rank y.2) (upto 4) c 800 := by
  apply Exists.intro; refine ⟨fun E y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have e : y.1.rank y.2 = #{j | j ∈ y.1.honest ∧ j < y.2} := by unfold Content.rank; congr 1; ext; simp
    have l : y.1.rank y.2 ≤ 4 := by
      have : y.1.rank y.2 ≤ #(Iio y.2) := card_le_card fun j => by simp
      have := y.2.isLt; have := (row_facts _ ‹Fact (x.ρ ∈ Rime.rows)›.out).1; simp only [Fin.card_Iio] at *; omega
    exact (((Ev.want : Ev E w #{j | j ∈ y.1.honest ∧ j < y.2} (upto 5) _ _).as fun _ g => ⟨e ▸ g.1, l⟩)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev told : _root_.Cost.Rep (Option Pick × Bool × Option (Vec 5 Fq)) := both (maybe pick) (both (sized 2) (maybe five'))
abbrev signed : _root_.Cost.Rep (Option (Fin ρ.K → Option Pick × Bool × Option (Vec 5 Fq))) := coded fun r => ∀ f ∈ r, ∀ j, ∀ p ∈ (f j).1, Fine p
theorem signed_made (ρ : Row) : Made 400 fun c => ∀ [Fact (ρ ∈ Rime.rows)] E (f : Fin ρ.K → _) w, table told f w → Ev E w (some f) signed c 56000 := by
  apply Exists.intro; refine ⟨fun E f w h => ?_, ?_⟩
  · have g := codeSome (h := evOut (h := ev_id (E := E) h))
    exact (g.as fun _ e => ⟨e.1, fun _ e' j p q => by cases e'; exact (maybe_mem (h j).1 q).2⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev Plan (ρ : Row) := Fin ρ.K → Option Pick × List Bool × Option (Vec 5 Fq)
def peeked (x : Caps) (z : Plan x.ρ × ℕ × ℕ × Vec 5 Fq) : Below x (Option (Fin x.ρ.K → Option Pick × Bool × Option (Vec 5 Fq))) :=
  (fun r => some fun k => ((z.1 k).1, ((r k).map (·.1)).getD false, (z.1 k).1.bind fun y => ((r k).bind (·.2)).map
    fun Z => modq Z.1 + scale y.c z.2.2.2)) <$> each x.ρ.K fun k => Common.call (Sum.inl (Core.Call.peek (z.2.1 + k) z.2.2.1))
instance [h : Fact (ρ ∈ Rime.rows)] : Library.Programs.Le ρ.K 244 := ⟨(row_facts ρ h.out).2.2.2.1⟩
theorem peeked_made (x : Caps) : Made 4000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E φ δ j [Fact (j < 2 ^ 290)] z w,
    both (table (both (maybe pick) any)) (both (ctr j) (both (upto 4) five')) z w →
    _root_.Cost.Ex E δ (atop E (corePort x φ)) w (peeked x z) signed c (x.ρ.K * (φ.op + 10641300) + 60000) := by
  apply Exists.intro; refine ⟨fun E φ δ j _ z w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have h1 : _root_.Cost.Ex E δ (atop E (corePort x φ)) w (each x.ρ.K fun k => (Common.call (Sum.inl (Core.Call.peek (z.2.1 + k) z.2.2.1)) : Below x _)) _ _ _ :=
      eachK fun _ => inferInstance
    refine (Ex.map (s := fun _ => signed) (e := ⟨rfl⟩) (h := h1) (h' := fun r =>
      (tableK (r := told) fun _ => Ev.into inferInstance).comp ((signed_made x.ρ).spec E _))).mono (fun _ _ => id) ?_
    norm_num only [wd_eq, sz, mul_add, if_false, max_def, if_true]; omega
  · exact Sized.out.trans (by decide +kernel)

def tossed (x : Caps) (c₀ : Fin x.ρ.K → Option Out) : Below x (Option (Fin x.ρ.K → Option Pick × Bool × Option (Vec 5 Fq))) :=
  (fun f => some fun k => (none, f k, none)) <$> sample (each x.ρ.K fun k => (Many.steered c₀ k).elim (pure false) fun _ => coin (1 / rowM x.ρ))
theorem tossed_made (x : Caps) : Made 8000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E [Dice E] φ δ [Gauss E x δ φ] c₀ w,
    table (maybe (sized 2050)) c₀ w → _root_.Cost.Ex E δ (atop E (corePort x φ)) w (tossed x c₀) signed c (x.ρ.K * 3640000 + 100000) := by
  apply Exists.intro; refine ⟨fun E _ φ δ _ c₀ w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have (i : Turn x.ρ) : Ev E (pair w i.w) (Many.steered c₀ i.a) (maybe light) _ _ :=
      (Ev.want : Ev E _ (((c₀ i.a).map sampleInBall).filter admissible) _ _ _)
    have h1 : _root_.Cost.Ex E δ (atop E (corePort x φ)) w (each x.ρ.K fun k => (sample ((Many.steered c₀ k).elim (pure false) fun _ =>
      coin (1 / rowM x.ρ)) : Below x _)) _ _ _ := eachK fun _ => inferInstance
    refine (Ex.map (s := fun _ => signed) (e := ⟨rfl⟩) (h := h1.alike (alike_each _ _)) (h' := fun r =>
      (evTable (s := fun _ => told) (h := fun _ => Ev.into inferInstance)).comp ((signed_made x.ρ).spec E _))).mono (fun _ _ => id) ?_
    norm_num only [wd_eq, sz, mul_add, show Nat.size 244 = 8 by decide, if_false, max_def, if_true]; omega
  · exact Sized.out.trans (by decide +kernel)
def signOn (y : Scene x) (n : ℕ) (c₀ : Fin x.ρ.K → Option Out) :
    Below x (Option (Fin x.ρ.K → Option Pick × Bool × Option (Vec 5 Fq)) × Many.Relay x.ρ x.W) :=
  if (y.2.2.2.w y.2.2.1).isSome ∧ y.2.2.1 ∉ y.2.2.2.signed then
    (·, stored y.1 y.2.1 ⟨y.2.2.2.S, y.2.2.2.mu, y.2.2.2.w, y.2.2.2.plan, y.2.2.2.plan.isNone, insert y.2.2.1 y.2.2.2.signed⟩ n y.1.next) <$>
      y.2.2.2.plan.elim (tossed x c₀) fun p =>
        peeked x (p, n, y.2.2.2.rank y.2.2.1, (x.ρ.L : Fq)⁻¹ • modq (rest (W := x.W) x.U y.2.2.2 y.1.shares).1)
  else pure (none, y.1)
theorem host_sign (s : Many.Relay x.ρ x.W) (m i c₀) : (toIdeal (W := x.W) x.U).host (.sign m i c₀) s =
    s.contents[m]?.elim (pure (none, s)) fun y => signOn (s, m, i, y.1) y.2 c₀ := by
  dsimp only [toIdeal]
  rcases s.contents[m]? with _ | ⟨⟨S, mu, w, _ | p, sp, sg⟩, n⟩ <;> rfl
theorem signOn_made (x : Caps) : Made 25000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Dice E] φ δ [Gauss E x δ φ] j [Fact (j < 2 ^ 290)]
    y (z : ℕ × _) t u, scene j y t → both (ctr j) (table (maybe (sized 2050))) z u →
    _root_.Cost.Ex E δ (atop E (corePort x φ)) (pair t u) (signOn y z.1 z.2) (both signed (relay (j + 1))) c
                  (180900000 + x.ρ.K * (φ.op + 10641300)) := by
  apply Exists.intro; refine ⟨fun E _ φ δ _ j _ y z t u h g => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ u := ⟨g⟩
    have h1 := Ex.caseOption (E := E) (δ := δ) (v := pair t u) (o := y.2.2.2.plan) (fun o => o.elim (tossed x z.2) fun p =>
        peeked x (p, z.1, y.2.2.2.rank y.2.2.1, (x.ρ.L : Fq)⁻¹ • modq (rest (W := x.W) x.U y.2.2.2 y.1.shares).1))
      inferInstance (Ex.from inferInstance ((tossed_made x).spec E φ δ z.2)) fun p => Ex.from (bothOf inferInstance (bothOf inferInstance
        (bothOf (Ev.comp (e := (y.2.2.2, y.2.2.1)) inferInstance ((rank_made x).spec E _))
          (Ev.comp inferInstance ((over_made x.ρ).spec E _))))) ((peeked_made x).spec E φ δ j (p.a, z.1, _, _))
    refine (branch inferInstance (Ex.map (s := fun _ => both signed (relay (j + 1))) (e := ⟨rfl⟩) (h := h1) (h' := fun r => inferInstance))
      (Ex.pure (h := bothOf (c := .num 0) ⟨_, 1, rfl, ⟨rfl, fun _ e => by cases e⟩, le_rfl⟩ (Ev.into inferInstance)))).mono (fun _ _ => id) ?_
    norm_num only [wd_eq, sz, mul_add, if_false, if_true, Nat.size_zero]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
