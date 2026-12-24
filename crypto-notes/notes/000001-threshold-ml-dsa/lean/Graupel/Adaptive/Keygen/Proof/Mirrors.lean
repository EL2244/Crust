import Graupel.Adaptive.Keygen.Proof.Mirrors.Step
import Adaptive.Main
/-! # The run on stand-ins mirrors the real run while the returned coins are true

The runs are split by the set of parties that have fallen at the end. For each such set the first points of the real party
are the first points of the stand-in plus a value that this set fixes, so both are uniform. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold _root_.Graupel.Adaptive.Keygen.One
open Graupel.Keygen.Whole (Held Names Point View Coin Public Lead Others Same)
open Graupel.Keygen.Whole.Mirror (with_left of_left map_same)
open Graupel.Release (Entry)
open Tamper (away)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
namespace Mirror
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {P : Public} {K : Party × Party → Key}

variable (h P) in
/-- The order of a run, with a table that holds the drawn answers. -/
def Kept (w : Held) (u : Stage T N F × Answers) : Prop := Good T N h F w u ∧ Grows (planted P) u.2
section
variable {w : Held} {x : Solo.Call T N F ⊕ Names} {u : Stage T N F × Answers} (hO : Orders) (fit : Fit T N h) (k : Kept h P w u)
include hO fit k
theorem kept_step : ∀ r ∈ (served T N h F w K x u).support, Kept h P w r.2 ∧ Later T N F u r.2 := fun r hr =>
  have ⟨a, b⟩ := (hO T N h E F fit).2.1 w K x u k.1 r hr
  ⟨⟨a, k.2.trans b.table⟩, b⟩
theorem doomed_stays (d : Doomed P u.1.2.1) : ∀ r ∈ (served T N h F w K x u).support, Doomed P r.2.1.2.1 := by
  intro r hr
  obtain ⟨ι, v, a, d⟩ | d := d
  · exact .inl ⟨ι, v, (kept_step hO fit k r hr).2.sent _ _ a, d⟩
  have m := (moved k.1.empty hr).1
  generalize r.2.1 = s at m
  refine .inr ?_
  cases m with
  | still => exact d
  | named σ e => have := k.1.waits e; omega
  | step x y e =>
    cases e with
    | ignored => exact d
    | failed => rfl
    | sent v e => have := e.range; rw [holding_round] at this; omega
  | sign => exact d
  | change => exact d
end

variable {L L' : Lead} {φ ε : Party → Point} {C : Finset Party} {ω : Fin 4 → Coin} {R : Others}
variable (P L L' φ ε) in
/-- One stage under the two leads. -/
def Twin (u u' : Stage T N F × Answers) : Prop :=
  ∃ n s g t, Sounds P s ∧ u = ((n, left L φ ε s 0, g), t) ∧ u' = ((n, right L' φ s 0, g), t)
theorem twin {β : Type} {b b' : β} (e : b = b') (n) {s : Solo} (a : Sounds P s) (g : Config (scheme F T N) × List Entry) (t : Answers) :
    (fun r r' : (β × Stage T N F) × Answers => Doomed P r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Twin P L L' φ ε (r.1.2, r.2) (r'.1.2, r'.2))
      ((b, n, left L φ ε s 0, g), t) ((b', n, right L' φ s 0, g), t) := .inr ⟨e, n, s, g, t, a, rfl, rfl⟩
theorem answer_twin (fit : Fit T N h) (hS : Same P L L') (hs : Shift T N h P C L.draw.dealt L'.draw.dealt φ ε)
    (x : Solo.Call T N F ⊕ Names) {u u' : Stage T N F × Answers} (k : Kept h P (L.whole ω R) u) (sub : fallen T N F u.1.2.2.1 ⊆ C)
    (e : Twin P L L' φ ε u u') :
    Coupled (fun r r' => Doomed P r.2.1.2.1 ∨ r.1 = r'.1 ∧ Twin P L L' φ ε r.2 r'.2) 1 0
      (served T N h F (L.whole ω R) K x u) (served T N h F (L'.whole ω R) K x u') := by
  obtain ⟨n, s, g, t, a, rfl, rfl⟩ := e
  have lt := fit.2.2.2.trans_le fit.2.1
  let X := Keygen.Whole.handed N (others N h) (n.getD 0) 0 h
  have held : (left L φ ε s 0).holding N h n (L.whole ω R) = left L φ ε s (L.whole ω R + X) :=
    congrArg (left L φ ε s) (handed_eq lt ..)
  have held' : (right L' φ s 0).holding N h n (L'.whole ω R) = right L' φ s (L'.whole ω R + X) :=
    congrArg (right L' φ s) (handed_eq lt ..)
  have order := held ▸ k.1.order
  refine Coupled.map ?_
  dsimp only
  rcases x with (x | z | x | i | i | d) | σ
  · have same : (left L φ ε s 0).Open T N h F x ↔ (right L' φ s 0).Open T N h F x := by cases x <;> rfl
    rw [fixed_move, fixed_move]
    by_cases o : (left L φ ε s 0).Open T N h F x
    · rw [if_pos o, if_pos (same.1 o), lawWith_map, lawWith_map]
      exact map_same _ fun y _ => twin rfl n a _ _
    · rw [if_neg o, if_neg (mt same.2 o)]
      exact Coupled.pure (twin rfl n a _ _)
  · rw [fixed_stream, fixed_stream, lawWith_map, lawWith_map]
    exact map_same _ fun y _ => twin rfl n a _ _
  · rw [fixed_reply, fixed_reply, held, held', lawWith_map, lawWith_map]
    refine Coupled.map ((step_alike hS hs sub a X x order k.2).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨o, r⟩, t⟩ ⟨⟨o', r'⟩, t'⟩ (d | ⟨e1, e2, s', a', e3, e4⟩)
    · exact .inl d
    dsimp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    exact twin rfl n a' g t
  · rw [fixed_list, fixed_list]
    exact Coupled.pure (twin (list_same hs a 0 0 i) n a _ _)
  · rw [fixed_point, fixed_point]
    exact Coupled.pure (twin (ite_congr rfl (fun m => congrArg some (point_same hs 0 0 (sub m))) fun _ => rfl) n a _ _)
  · have same := ready_same (N := N) (h := h) (φ := φ) (ε := ε) (ω := ω) (R := R) (s := s) hS X (view_sound (s := left ..) order a)
    have seated : (left L φ ε s 0).seated T N F K d g.1 = (right L' φ s 0).seated T N F K d g.1 := by
      unfold Solo.seated
      simp only [share_eq hs 0 0]
      rfl
    rw [fixed_change, fixed_change, held, held', seated]
    by_cases o : (left L φ ε s (L.whole ω R + X)).Ready N h
    · rw [if_pos o, if_pos (same.1 o)]
      exact Coupled.pure (twin rfl n (s := { s with changed := true }) a _ _)
    · rw [if_neg o, if_neg (mt same.2 o)]
      exact Coupled.pure (twin rfl n a _ _)
  · rw [fixed_name, fixed_name]
    cases n with
    | none => exact Coupled.pure (twin rfl _ (s := { s with round := 22 }) a _ _)
    | some _ => exact Coupled.pure (twin rfl _ a _ _)

/-! ## Whole runs -/
variable {c : Count} (B : (solo T N h F c).Adversary)
variable (c) in
/-- The chance that the forgery counts at a last stage whose view meets G. -/
def counts (G : View → Prop) (r : Forgery types × Stage T N F × Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) (onQuery ((model F T N).forged 4 (c.new T N F r.2.1.2.2.2) r.1 r.2.1.2.2.1)) r.2.2) fun y =>
    ind ((r.2.1.2.1.changed ∧ y.1) ∧ G r.2.1.2.1.view)
def opening (L : Lead) (y : Party → Point) (t : Answers) (x : Party → Party → Point) : Stage T N F × Answers :=
  ((none, .start L.draw (x h) y, first T N F, []), t)
theorem mean_outcome (t L ω R y) (G : View → Prop) : mean (outcome T N h F c B t L ω R y) (fun r => ind (r.1 ∧ G r.2.view)) =
    mean (lawWith (served T N h F (L.whole ω R) R.keys) (B ()) (opening (h := h) L y t R.streams)) (counts c G) := by
  rw [outcome, mean_map, program, mean_lawWith_seq]
  refine (mean_lawWith_serve ..).trans (mean_congr _ fun r _ => (mean_lawWith_seq ..).trans ?_)
  exact (mean_lawWith_map ..).trans (mean_congr _ fun _ _ => mean_pure ..)
theorem cells (hO : Orders) (fit : Fit T N h) (hS : Same P L L') {ok : Coefficients}
    (hk : ∀ k, L.value (.ok k) = L'.value (.ok k) + ok k) {x : Party → RQ} (hx : x ∈ (sharing T ok).support) (G : View → Prop) :
    (mean (unif _) fun y => mean (lawWith (served T N h F (L.whole ω R) K) (B ()) (opening (h := h) L 0 (planted P) y))
      (counts c fun v => v.coin = P.coin ∧ G v)) ≤
    mean (unif _) fun y => mean (lawWith (served T N h F (L'.whole ω R) K) (B ()) (opening (h := h) L' (unlisted P ∘ x) (planted P) y))
      (counts c G) := by
  have start (y) : Kept h P (L.whole ω R) (opening (F := F) (h := h) L 0 (planted P) y) := ⟨(hO T N h E F fit).1 .., .refl _⟩
  have := Adaptive.cells _ _ _ _ _ _ (served T N h F (L.whole ω R) K) (served T N h F (L'.whole ω R) K)
    ((unif _).map (opening (h := h) L 0 (planted P))) ((unif _).map (opening (h := h) L' (unlisted P ∘ x) (planted P)))
    (fun u => fallen T N F u.1.2.2.1) (fun u => fallen T N F u.1.2.2.1)
    (fun C u => Kept h P (L.whole ω R) u → fallen T N F u.1.2.2.1 ⊆ C ∧ #C < T ∧ ¬ Doomed P u.1.2.1)
    (fun C u u' => Kept h P (L.whole ω R) u ∧ Twin P L L' (unlisted P ∘ x) (fun j => away C j • gap P L L' ok) u u')
    (counts c fun v => v.coin = P.coin ∧ G v) (counts c G) ?_ ?_ ?_ ?_ (fun _ => mean_ind_le_one ..) ?_ (B ())
  · simpa only [mean_bind, mean_map] using this
  · refine fun r ne k => ⟨subset_rfl, k.1.few.2, fun d => ne (le_antisymm (mean_le _ fun y _ => (ind_neg fun e => ?_).le) zero_le)⟩
    have l := (k.1.order.changed e.1.1).1
    exact doomed_coin k.1.order l ((hO T N h E F fit).2.2 _ _ k.1.order l) d e.2.1
  · intro C z u shut r hr opens
    rw [Classical.not_imp] at shut
    obtain ⟨k, later⟩ := kept_step hO fit shut.1 r hr
    obtain ⟨a, b, d⟩ := opens k
    exact shut.2 ⟨later.fallen.trans a, b, fun e => d (doomed_stays hO fit shut.1 e r hr)⟩
  · intro C
    by_cases few : #C < T
    · intro f f' _ le
      rw [mean_map, mean_map, one_mul, add_zero,
        ← mean_unif_equiv (Equiv.addRight fun _ j => unlisted P (x j) + away C j • gap P L L' ok)]
      exact mean_mono _ fun y _ => le _ _ (.inr ⟨start _, none, .start L'.draw (y h) 0, _, _, nofun, rfl, rfl⟩)
    · refine of_left _ fun u hu _ => .inl fun opens => ?_
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      exact few (opens (start y)).2.1
  · intro C z u u' opens ⟨k, e⟩
    obtain ⟨a, b, -⟩ := opens k
    exact (with_left (answer_twin fit hS (shift fit hS hk b hx) z k a e) fun r hr => (kept_step hO fit k r hr).1).mono
      (fun _ _ e => e.2.imp (fun d opens => (opens e.1).2.2 d) fun d => ⟨d.1, e.1, d.2⟩) le_rfl le_rfl
  · rintro a u u' ⟨-, e⟩ -
    generalize (fun j => away (fallen T N F u.1.2.2.1) j • gap P L L' ok) = ε at e
    obtain ⟨n, s, g, t, -, rfl, rfl⟩ := e
    exact ⟨rfl, mean_mono _ fun y _ => ind_mono fun e => ⟨e.1, e.2.2⟩⟩
/-- The points may be drawn again. -/
theorem mean_others (ψ : Others → ℝ≥0∞) :
    mean Others.law ψ = mean Others.law fun R => mean (unif _) fun y => ψ { R with streams := y } := by
  simp only [Others.law, mean_bind', mean_pure', mean_const]
  refine congrArg _ (funext fun _ => ?_)
  simp only [mean_comm _ (unif (Party → Party → Point))]
end Mirror
open Mirror

theorem mirrors (hO : Orders) : Mirrors := fun T N h E F c B fit P κ f G bit same => by
  rw [mean_others, mean_others fun R => mean (sharing T κ.ok) _]
  refine mean_mono _ fun R _ => le_trans (le_mean (sharing T κ.ok) fun x hx => ?_) (mean_comm ..).le
  simp only [same, mean_outcome B _ _ _ _ _ fun v => v.coin = P.coin ∧ G R v, mean_outcome B _ _ _ _ _ (G R)]
  exact cells B hO fit (Keygen.Whole.standsIn P κ f bit) (fun _ => (zero_add _).symm) hx (G R)
end Graupel.Adaptive.Keygen
