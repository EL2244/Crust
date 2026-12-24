import Rime.Counted.Proof.Sums.IdPure
open Cost Rime.Core.Many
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
open Function (update)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' d d' : Code} {a b j j' k m m' n N : ℕ} {ρ : Row} {W : World ρ.n} {x : Caps} {φ : Fees}

theorem upK [h : Fact (ρ ∈ Rime.rows)] : Up E v ρ.K ρ.K (cst 8 ρ.K) 9 := ⟨ev_cst le_rfl (by have := (row_facts ρ h.out).2.2.2.1; omega)⟩
theorem sizeK [h : Fact (ρ ∈ Rime.rows)] : ρ.K.size ≤ 8 := Nat.size_le.2 (by have := (row_facts ρ h.out).2.2.2.1; omega)
abbrev Turn (ρ : Row) := _root_.Cost.Held (sized 9 : _root_.Cost.Rep (Fin ρ.K))
theorem eachK [Fact (ρ ∈ Rime.rows)] {Q : Type} {R : Q → Type} {J : Port Q R} {f : Fin ρ.K → Prog Q R β} {r}
    (h : ∀ i : Turn ρ, _root_.Cost.Ex E δ J (pair v i.w) (f i.a) r c n) :
    _root_.Cost.Ex E δ J v (each ρ.K f) (table r) (_root_.Cost.times (cst 8 ρ.K) (.num 0) (eachBody c)) (ρ.K * (n + 60) + 21) :=
  have := sizeK (ρ := ρ)
  (Ex.each (hk := upK) (s := fun _ => r) (h := fun i => h ⟨i.a, i.w, sized_le (by rw [wd_eq]; omega) i.ok⟩)).mono (fun _ _ => id)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show _ ≤ n + 60 by omega)) 9) 12)
theorem tableK [Fact (ρ ∈ Rime.rows)] {f : Fin ρ.K → β} {r} (h : ∀ i : Turn ρ, Ev E (pair v i.w) (f i.a) r c n) :
    Ev E v f (table r) (upToBy (cst 8 ρ.K) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))) (ρ.K * (n + 60) + 19) :=
  have := sizeK (ρ := ρ)
  (evTable (hn := upK) (s := fun _ => r) (h := fun i => h ⟨i.a, i.w, sized_le (by rw [wd_eq]; omega) i.ok⟩)).le
    (by have := Nat.mul_le_mul_left ρ.K (show n + 2 * ρ.K.size + 11 + 2 * ρ.K.size + 17 ≤ n + 60 by omega); omega)
def draws (x : Caps) (y : Content x.ρ x.W × Fin x.ρ.n × Masked.Wraps x.ρ × ℕ × Pair) : Below x (Fin x.ρ.K → Option (High × Option Pick)) :=
  each x.ρ.K fun k => call (Sum.inl (Core.Call.draw ⟨y.1.mu, y.2.2.1 k, y.2.2.2.1, x.ρ.V, x.ρ.L, rowM x.ρ, y.2.2.2.2, 0, others y.1 y.2.1 k⟩))
abbrev drawn : _root_.Cost.Rep (Fin ρ.K → Option (High × Option Pick)) := table (maybe (both highs (maybe pick)))
theorem draws_made (x : Caps) : Made 2500 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E φ δ y w,
    both content (both (sized 4) (both (table wrapped) (both (upto 5) (pairs 20)))) y w →
    _root_.Cost.Ex E δ (atop E (corePort x φ)) w (draws x y) drawn c (x.ρ.K * (φ.op + 3512800) + 21) := by
  apply Exists.intro; refine ⟨fun E φ δ y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    exact eachK (n := φ.op + 3512740) fun i => Ex.mono inferInstance (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev Scene (x : Caps) := Many.Relay x.ρ x.W × ℕ × Fin x.ρ.n × Content x.ρ x.W
abbrev scene (j : ℕ) : _root_.Cost.Rep (Scene x) := both (relay j) (both cnt (both (sized 4) content))
def filled (y : Content ρ W) (i : Fin ρ.n) (w : Fin ρ.K → Vec 6 Fq)
    (p : Option (Fin ρ.K → Option Pick × List Bool × Option (Vec 5 Fq))) : Content ρ W := ⟨y.S, y.mu, update y.w i (some w), p, y.spoilt, y.signed⟩
theorem filled_made (x : Caps) : Made 300 fun c => ∀ E (y : Content x.ρ x.W × Fin x.ρ.n × _ × _) t,
    both content (both (sized 4) (both (table six) (maybe (table (both (maybe pick) any))))) y t →
    Ev E t (filled y.1 y.2.1 y.2.2.1 y.2.2.2) content c 200 := by
  apply Exists.intro; refine ⟨fun E y t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    exact (Ev.into (by unfold filled; infer_instance)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evFilled {y : Content x.ρ x.W} {i w p r} [h : Ev E v (y, i, w, p) r c m]
    [s : _root_.Cost.Sub r (both content (both (sized 4) (both (table six) (maybe (table (both (maybe pick) any))))))] :
    Ev E v (filled y i w p) content (.comp (filled_made x).code c) (m + 200 + 1) := h.useAs s ((filled_made x).spec E (y, i, w, p))
def stored (s : Many.Relay ρ W) (m : ℕ) (y : Content ρ W) (n n' : ℕ) : Many.Relay ρ W := ⟨s.A, s.r, s.asked, s.dealt, s.shares, s.contents.set m (y, n), n'⟩
theorem stored_made (x : Caps) : Made 400 fun c => ∀ E j [Fact (j < 2 ^ 290)] (y : Many.Relay x.ρ x.W × ℕ × Content x.ρ x.W × ℕ × ℕ) t,
    both (relay j) (both cnt (both content (both (ctr j) (ctr (j + 1))))) y t →
    Ev E t (stored y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (relay (j + 1)) c 1400 := by
  apply Exists.intro; refine ⟨fun E j _ y t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    exact (Ev.into (by unfold stored; infer_instance)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evStored [Fact (j < 2 ^ 290)] {s : Many.Relay x.ρ x.W} {i y n n' r r₁ r₂ c₁ c₂ m₁ m₂} [h : Ev E v s (relay j) c m] [h' : Ev E v (i, y) r c' m']
    [t : _root_.Cost.Sub r (both cnt content)] [h₁ : Ev E v n r₁ c₁ m₁] [t₁ : _root_.Cost.Sub r₁ (ctr j)] [h₂ : Ev E v n' r₂ c₂ m₂] [t₂ : _root_.Cost.Sub r₂ (ctr (j + 1))] :
    Ev E v (stored s i y n n') (relay (j + 1)) (.comp (stored_made x).code (.pair c (.comp (.pair (.comp .fst .fst)
      (.pair (.comp .snd .fst) .snd)) (.pair c' (.pair c₁ c₂))))) (m + m' + m₁ + m₂ + 1500) :=
  (Ev.via h (Ev.via (g := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (k := 9) (e := (i, y, n, n'))
      (r'' := both cnt (both content (both (ctr j) (ctr (j + 1))))) h' (h₁.two h₂)
      fun u _ p ⟨_, _, e, q, q'⟩ => ⟨_, _, rfl, e ▸ ⟨(t.out _ _ p).1, (t.out _ _ p).2, t₁.out _ _ q, t₂.out _ _ q'⟩, le_rfl⟩)
    fun u w p q => (stored_made x).spec E j (s, i, y, n, n') (pair u w) ⟨p, q⟩).le (by omega)
theorem zeros_made (ρ : Row) : Made 300 fun c => ∀ [Fact (ρ ∈ Rime.rows)] E v, Ev E v (0 : Fin ρ.K → Vec 6 Fq) (table six) c 156000 := by
  apply Exists.intro; refine ⟨fun E v => ?_, ?_⟩
  · exact (Ev.once (f := fun z (_ : Fin ρ.K) => z) (evZeroVec (n := 6)) fun z => evTable (s := fun _ => six) (h := fun _ => inferInstance)).le
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def completed (y : Scene x) (d : Fin x.ρ.K → Option (High × Option Pick)) : Option (Fin x.ρ.K → High) × Many.Relay x.ρ x.W :=
  (some (out fun k => ((d k).map (·.1)).getD 0),
    stored y.1 y.2.1 (filled y.2.2.2 y.2.2.1 0 (some fun k => ((d k).bind (·.2), [], none))) y.1.next (y.1.next + x.ρ.K))
theorem completed_made (x : Caps) : Made 5000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E j [Fact (j < 2 ^ 290)] y d t u, scene j y t → drawn d u →
    Ev E (pair t u) (completed (x := x) y d) (after j) c 1200000 := by
  apply Exists.intro; refine ⟨fun E j _ y d t u h g => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ u := ⟨g⟩
    have h0 : Ev E (pair t u) (fun k => ((d k).map (·.1)).getD 0) (table highs) _ _ := evTable (s := fun _ => highs) (h := fun _ => Ev.into inferInstance)
    have h1 := (zeros_made x.ρ).spec E (pair t u)
    have h2 : Ev E (pair t u) (fun k => ((d k).bind (·.2), ([] : List Bool), (none : Option (Vec 5 Fq)))) (table (both (maybe pick) any)) _ _ :=
      evTable (s := fun _ => both (maybe pick) any) (h := fun _ => Ev.into inferInstance)
    exact (Ev.once (f := fun z : Scene x × _ × _ × _ => (some (out z.2.1),
        stored z.1.1 z.1.2.1 (filled z.1.2.2.2 z.1.2.2.1 z.2.2.1 (some z.2.2.2)) z.1.1.next (z.1.1.next + x.ρ.K)))
      (bothOf (ev_fst (v := pair t u) h) (bothOf h0 (bothOf h1 h2))) fun z => Ev.into inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def shown (y : Scene x) (w : Fin x.ρ.K → Vec 6 Fq) : Option (Fin x.ρ.K → High) × Many.Relay x.ρ x.W :=
  (some (out fun k => cellOf (w k)), stored y.1 y.2.1 (filled y.2.2.2 y.2.2.1 w y.2.2.2.plan) 0 y.1.next)
theorem shown_made (x : Caps) : Made 5000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E j [Fact (j < 2 ^ 290)] y w t u, scene j y t →
    table six w u → Ev E (pair t u) (shown (x := x) y w) (after j) c (x.ρ.K * 330200 + 60000) := by
  apply Exists.intro; refine ⟨fun E j _ y w t u h g => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ u := ⟨g⟩
    have : Ev E (pair t u) (fun k => cellOf (w k)) (table highs) _ _ := tableK fun _ => Ev.want
    refine (Ev.into (by unfold shown; infer_instance)).le ?_
    conv_lhs => norm_num [wd_eq, sz, show Nat.size 244 = 8 by decide]
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem six_made : Made 300 fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    _root_.Cost.Ex E δ J v (sample (unif (Vec 6 Fq))) six c 430000 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · exact (Ex.recode (r := vec 6) inferInstance fun z => Ev.out' (ev_id z.ok) fun _ => fq_size _).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem unifK [Fact (ρ ∈ Rime.rows)] {Q : Type} {R : Q → Type} {J : Port Q R} [Fintype β] [Nonempty β] {_ : Fintype (Fin ρ.K → β)}
    {_ : Nonempty (Fin ρ.K → β)} {r} (h : ∀ v, _root_.Cost.Ex E δ J v (sample (unif β)) r c n) :
    _root_.Cost.Ex E δ J v (sample (unif (Fin ρ.K → β))) (table r) (_root_.Cost.times (cst 8 ρ.K) (.num 0) (eachBody c)) (ρ.K * (n + 60) + 21) := by
  have := (eachK (v := v) (f := fun _ : Fin ρ.K => sample (unif β)) fun _ => h _).alike (alike_each ρ.K fun _ => unif _)
  rw [← unif_pi] at this
  convert this

def bindOn (y : Scene x) (off : Masked.Wraps x.ρ) : Below x (Option (Fin x.ρ.K → High) × Many.Relay x.ρ x.W) :=
  if y.2.2.1 ∈ y.2.2.2.honest ∧ y.2.2.2.w y.2.2.1 = none then
    if ¬ y.2.2.2.spoilt ∧ ∀ j ∈ y.2.2.2.honest.erase y.2.2.1, (y.2.2.2.w j).isSome then
      completed y <$> draws x (y.2.2.2, y.2.2.1, off, #y.2.2.2.honest, rest (W := x.W) x.U y.2.2.2 y.1.shares)
    else shown y <$> sample (unif _)
  else pure (none, y.1)
theorem host_bind (s : Many.Relay x.ρ x.W) (m i off) : (toIdeal (W := x.W) x.U).host (.bind m i off) s =
    s.contents[m]?.elim (pure (none, s)) fun y => bindOn (s, m, i, y.1) off := by
  dsimp only [toIdeal]; cases s.contents[m]? <;> rfl
theorem bindOn_made (x : Caps) : Made 20000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Dice E] φ δ j [Fact (j < 2 ^ 290)] y off t u,
    scene j y t → exact off u → _root_.Cost.Ex E δ (atop E (corePort x φ)) (pair t u) (bindOn y off) (after j) c
      (178000000 + x.ρ.K * (φ.op + 3512800)) := by
  apply Exists.intro; refine ⟨fun E _ φ δ j _ y off t u h g => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ u := ⟨g⟩
    have h1 : Ev E (pair t u) (y.2.2.2, y.2.2.1, off, #y.2.2.2.honest, rest (W := x.W) x.U y.2.2.2 y.1.shares) _ _ _ :=
      bothOf inferInstance (bothOf inferInstance (bothOf (r := table wrapped) Ev.want (bothOf (r := upto 5) Ev.want inferInstance)))
    refine (branch inferInstance (branch inferInstance
      (Ex.map (s := fun _ => after j) (e := ⟨rfl⟩) (h := Ex.from h1 ((draws_made x).spec E φ δ _)) (h' := fun z =>
        Ev.via (ev_fst (v := pair t u) h).inRound (ev_snd z.ok) ((completed_made x).spec E j y z.a)))
      (Ex.map (s := fun _ => after j) (e := ⟨rfl⟩) (h := unifK (six_made.spec E δ _ _ _)) (h' := fun z =>
        Ev.via (ev_fst (v := pair t u) h).inRound (ev_snd z.ok) ((shown_made x).spec E j y z.a))))
      (Ex.pure (h := Ev.into inferInstance))).mono (fun _ _ => id) ?_
    norm_num [wd_eq, sz, show Nat.size 244 = 8 by decide, show Nat.size 5 = 3 by decide, mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
