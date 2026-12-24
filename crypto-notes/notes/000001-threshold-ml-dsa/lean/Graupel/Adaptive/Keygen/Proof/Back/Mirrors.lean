import Graupel.Adaptive.Keygen.Proof.Back.Mirrors.Step
import Graupel.Adaptive.Keygen.Proof.Front
import Graupel.Adaptive.Keygen.Proof.Mirrors
/-! # The way back: the true code of h with its offset mirrors the run on stand-ins

The runs are split by the set of parties that have fallen at the end. For each such set the first points of the true code are
the first points of the stand-in plus a value that this set fixes, so both are uniform. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold _root_.Graupel.Adaptive.Keygen.One
open Graupel.Keygen.Whole (Names Made Bare Point Padded View Halves Public Lead Others)
open Graupel.Keygen.Whole.Mirror (Sound with_left of_left map_same)
open _root_.Graupel.Adaptive.Keygen.Mirror (Sounds point_same share_eq list_same)
open Tamper (away)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
namespace Mirror
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {P : Public} {U : Under T N F} {κ : Made} {b : Halves}

variable (U h P κ b) in
abbrev served (w : Keygen.Whole.Held) (o : Padded) (Γ : View → Gamma) := under (low U) (alone T N h F P κ b w o Γ)
/-- The order of a run. -/
structure Kept (u : Lone × Low U) : Prop where
  fallen : u.1.2.2 = U.fallen u.2.2
  few : #u.1.2.2 < T
  waits : u.1.1 = false → u.1.2.1.round = 21
  now : 23 ≤ u.1.2.1.round → (u.1.2.1.sent u.1.2.1.round).isSome
  changed : u.1.2.1.changed → u.1.2.1.round = 31
variable {G : Solo → Prop}
/-- A step of h keeps the order, and a lost state stays lost. -/
theorem step_kept {s : Solo} {C : Finset Party} {x w} (now : 23 ≤ s.round → (s.sent s.round).isSome) (changed : s.changed → s.round = 31) :
    ∀ r ∈ (lawWith (low U) ((s.step T N h C x).via (relay T N F P)) w).support, (s.round = 21 → r.1.2.round = 21) ∧
      (23 ≤ r.1.2.round → (r.1.2.sent r.1.2.round).isSome) ∧ (r.1.2.changed → r.1.2.round = 31) ∧ (Doomed P G s → Doomed P G r.1.2) := by
  intro r hr
  by_cases l : s.round = 31
  · rw [step_last l, via_pure, mem_lawWith_pure] at hr; rw [hr]; exact ⟨id, now, changed, id⟩
  rcases a : s.view.take s.round x with _ | p
  · rw [step_none a, via_pure, mem_lawWith_pure] at hr; rw [hr]; exact ⟨id, now, changed, id⟩
  rw [step_some l a, via_map] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have m := lawWith_leaves (leaves_take (T := T) (N := N) (F := F) (P := P) a) w y hy
  have := m.range
  unfold One.after
  split_ifs
  · refine ⟨by omega, fun _ => by simp, fun c => (l (changed (by simpa using c))).elim, ?_⟩
    rintro (d | d | d)
    · exact .inl (by rw [send_view]; exact mt m.back d)
    · omega
    · exact (l (changed d.1)).elim
  · exact ⟨by omega, fun c => absurd c (by simp), fun c => (l (changed c)).elim, fun _ => .inr (.inl rfl)⟩
theorem kept_step {w o Γ} (x) {u : Lone × Low U} (k : Kept u) : ∀ r ∈ (served h P U κ b w o Γ x u).support,
    Kept r.2 ∧ u.1.2.2 ⊆ r.2.1.2.2 ∧ (Doomed P G u.1.2.1 → Doomed P G r.2.1.2.1) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨n, s, C⟩, z⟩ := u
  have still {z' : Low U} (e : U.fallen z'.2 = U.fallen z.2) : Kept ((n, s, C), z') ∧ C ⊆ C ∧ (Doomed P G s → Doomed P G s) :=
    ⟨⟨k.fallen.trans e.symm, k.few, k.waits, k.now, k.changed⟩, subset_rfl, id⟩
  rcases x with ((q | ⟨i, run, q⟩ | i | ⟨_, q⟩) | q | x | i | i | d) | σ
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    exact still (call_keeps U (.inl (.inl (.inl (.oracle q)))) nofun z a ha)
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    exact still (call_keeps U (.inl (.inl (.inl (.step i run q)))) nofun z a ha)
  · simp only [alone] at hy
    by_cases own : i = h
    · rw [if_pos own] at hy; rw [mem_lawWith_pure.1 hy]; exact still rfl
    rw [if_neg own] at hy
    obtain ⟨⟨a, z'⟩, ha, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨few, e⟩ := low_falls U i z _ ha
    cases a with
    | none => exact still e
    | some a =>
      have c : C = U.fallen z.2 := k.fallen
      exact ⟨⟨(congrArg (insert i) c).trans e.symm, (card_insert_le ..).trans_lt (c ▸ few rfl), k.waits, k.now, k.changed⟩,
        subset_insert .., id⟩
  · exact q.elim
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    exact still (z' := a.2) (relay_keeps U (.inr q) z a ha)
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨e1, e2, e3, e4⟩ := step_kept (G := G) k.now k.changed a ha
    exact ⟨⟨k.fallen.trans (via_keeps U _ z a ha).symm, k.few, fun c => e1 (k.waits c), e2, e3⟩, subset_rfl, e4⟩
  · rw [mem_lawWith_pure.1 hy]; exact still rfl
  · rw [mem_lawWith_pure.1 hy]; exact still rfl
  · simp only [alone] at hy
    split_ifs at hy with c
    · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
      refine ⟨⟨k.fallen.trans (call_keeps U (.inl (.inl (.inr _))) nofun z a ha).symm, k.few, k.waits, k.now, fun _ => c.2.1⟩,
        subset_rfl, fun d => d.imp_right fun d => d.imp_right fun d => (c.1 d.1).elim⟩
    · rw [mem_lawWith_pure.1 hy]; exact still rfl
  · rw [mem_lawWith_pure.1 hy]
    cases n with
    | true => exact still rfl
    | false =>
      have r : s.round = 21 := k.waits rfl
      have no (c : s.changed) : False := by have : s.round = 31 := k.changed c; omega
      refine ⟨⟨k.fallen, k.few, nofun, fun c => absurd c (by simp), fun c => (no c).elim⟩, subset_rfl, fun (d : Doomed P G s) => ?_⟩
      obtain d | d | d := d
      · exact (d ⟨⟨by omega, by omega, by omega⟩, by omega⟩).elim
      · omega
      · exact (no d.1).elim

variable {L L' : Lead} {W W' : Keygen.Whole.Held} {o : Padded} {φ ε : Party → Point} {C : Finset Party} {Γ Γ' : View → Gamma}
variable (P L L' W W' φ ε) in
/-- One state under the stand-in and under the true code. -/
def Twin (u u' : Lone × Low U) : Prop := ∃ n s H H' B z, Sounds P s ∧ (n = true → ∃ X, H = W + X ∧ H' = W' + X) ∧
  u = ((n, Keygen.Mirror.right L' φ s H', B), z) ∧ u' = ((n, Keygen.Mirror.left L φ ε s H, B), z)
theorem answer_twin (lt : h.val < N) (hM : Match P L L' W W' o) (hs : Keygen.Mirror.Shift T N h P C L.draw.dealt L'.draw.dealt φ ε)
    (total : ∀ s, G s → Γ' s.view = Γ s.view) (x : Solo.Call T N F ⊕ Names) {u u' : Lone × Low U} (k : Kept u) (sub : u.1.2.2 ⊆ C)
    (e : Twin P L L' W W' φ ε u u') :
    Coupled (fun r r' => Doomed P G r.2.1.2.1 ∨ r.1 = r'.1 ∧ Twin P L L' W W' φ ε r.2 r'.2) 1 0
      (served h P U κ b W' 0 Γ' x u) (served h P U κ b W o Γ x u') := by
  obtain ⟨n, s, H, H', B, z, a, held, rfl, rfl⟩ := e
  have twin {β : Type} {y y' : β} (e : y = y') (B z) : (fun r r' : (β × Lone) × Low U =>
      Doomed P G r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Twin P L L' W W' φ ε (r.1.2, r.2) (r'.1.2, r'.2))
      ((y, n, Keygen.Mirror.right L' φ s H', B), z) ((y', n, Keygen.Mirror.left L φ ε s H, B), z) :=
    .inr ⟨e, n, s, H, H', B, z, a, held, rfl, rfl⟩
  have early (c : n = false) : s.round = 21 := k.waits c
  refine Coupled.map ?_
  dsimp only
  rcases x with ((q | ⟨i, run, q⟩ | i | ⟨_, q⟩) | q | x | i | i | d) | σ
  · simp only [alone, lawWith_map]; exact map_same _ fun y _ => twin rfl _ _
  · simp only [alone, lawWith_map]; exact map_same _ fun y _ => twin rfl _ _
  · simp only [alone]
    split_ifs
    · exact Coupled.pure (twin rfl _ _)
    all_goals
      rw [lawWith_map, lawWith_map]
      refine map_same _ ?_
      rintro ⟨_ | y, z'⟩ -
      all_goals exact twin rfl _ _
  · exact q.elim
  · simp only [alone, lawWith_map]; exact map_same _ fun y _ => twin rfl _ _
  · simp only [alone, lawWith_map]
    cases n with
    | false =>
      have none (v : View) : v.take s.round x = none := by rw [early rfl]; rfl
      rw [step_none (s := Keygen.Mirror.left ..) (none _), step_none (s := Keygen.Mirror.right ..) (none _)]
      exact Coupled.map (Coupled.pure (twin rfl _ _))
    | true =>
      obtain ⟨X, rfl, rfl⟩ := held rfl
      refine Coupled.map ((step_alike (G := G) U hM hs sub a k.now X x z).mono ?_ le_rfl le_rfl)
      rintro ⟨⟨m, r⟩, t⟩ ⟨⟨m', r'⟩, t'⟩ (d | ⟨e1, e2, s', a', e3, e4⟩)
      · exact .inl d
      dsimp only at e1 e2 e3 e4
      subst e2 e3 e4
      exact .inr ⟨(plus_zero _).trans e1, true, s', _, _, B, t, a', fun _ => ⟨X, rfl, rfl⟩, rfl, rfl⟩
  · exact Coupled.pure (twin (list_same hs a _ _ i).symm _ _)
  · exact Coupled.pure (twin (ite_congr rfl (fun m => congrArg some (point_same hs _ _ (sub m)).symm) fun _ => rfl) _ _)
  · have same : (Keygen.Mirror.left L φ ε s H).Ready N h ↔ (Keygen.Mirror.right L' φ s H').Ready N h := by
      cases n with
      | false =>
        have no (c : s.round = 31) : False := by have := early rfl; omega
        exact iff_of_false (fun c => no c.2.1) fun c => no c.2.1
      | true => obtain ⟨X, rfl, rfl⟩ := held rfl; exact ready_same hM X (view_sound k.now a)
    rw [alone, alone]
    by_cases c : (Keygen.Mirror.right L' φ s H').Ready N h
    swap
    · rw [if_neg c, if_neg (mt same.1 c)]; exact Coupled.pure (twin rfl _ _)
    rw [if_pos c, if_pos (same.2 c), lawWith_map, lawWith_map]
    by_cases g : G { Keygen.Mirror.right L' φ s H' with changed := true }
    · have e : Γ' (Keygen.Mirror.right L' φ s H').view = Γ (Keygen.Mirror.left L φ ε s H).view := total { Keygen.Mirror.right L' φ s H' with changed := true } g
      have named : settle κ b (Keygen.Mirror.right L' φ s H').view (Γ' (Keygen.Mirror.right L' φ s H').view)
          (fun j => coefficientElement ((Keygen.Mirror.right L' φ s H').point j).1 + d.shares j) d.keys (some d.handle) =
          settle κ b (Keygen.Mirror.left L φ ε s H).view (Γ (Keygen.Mirror.left L φ ε s H).view)
          (fun j => coefficientElement ((Keygen.Mirror.left L φ ε s H).point j).1 + d.shares j) d.keys (some d.handle) := by
        simp only [e, share_eq hs H H']
        rfl
      rw [named]
      exact map_same _ fun y _ => .inr ⟨rfl, n, { s with changed := true }, H, H', B, _, a, held, rfl, rfl⟩
    · refine of_left _ fun r hr _ => ?_
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inl (.inr (.inr ⟨rfl, g⟩))
  · cases n with
    | true => exact Coupled.pure (twin rfl _ _)
    | false => exact Coupled.pure (.inr ⟨rfl, true, { s with round := 22 }, _, _, B, z, a,
        fun _ => ⟨_, handed_eq lt σ W, handed_eq lt σ W'⟩, rfl, rfl⟩)

/-! ## Whole runs -/
variable {c : Count} (B : (solo T N h F c).Adversary)
variable (U) in
def counts (G : Solo → Prop) (r : Forgery types × Lone × Low U) : ℝ≥0∞ :=
  U.wins (if G r.2.1.2.1 then r.1 else { r.1 with sig := ⟨[], 0, fun _ => false⟩ }) r.2.2.2
/-- The choice that starts each run. -/
abbrev choice (κ : Made) : Below T N F (Option Halves) := (rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inr x))
theorem worth_played (w o Γ s G u) : U.worth (played T N h F c B P κ w o Γ s G) u =
    mean (lawWith (low U) (choice κ) (fun _ => none, u)) fun y =>
      mean (lawWith (served h P U κ (y.1.getD 0) w o Γ) (B ()) ((false, s, ∅), y.2)) (counts U G) := by
  rw [Under.worth, played, aside, mean_lawWith_map]
  refine (mean_lawWith_serve ..).trans ((mean_lawWith_seq ..).trans (mean_congr _ fun y _ => ?_))
  exact (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
theorem choice_keeps (u : U.σ) : ∀ y ∈ (lawWith (low U) (choice κ) (fun _ => none, u)).support, U.fallen y.2.2 = U.fallen u := by
  intro y hy
  unfold choice at hy
  cases e : rounding κ.s <;> rw [e] at hy
  exacts [by rw [mem_lawWith_pure.1 hy], call_keeps U (.inl (.inr _)) nofun _ y hy]
theorem cells (fit : Fit T N h) (hM : Match P L L' W W' o) {δ : Point}
    (hs : ∀ C : Finset Party, #C < T → Keygen.Mirror.Shift T N h P C L.draw.dealt L'.draw.dealt φ fun j => away C j • δ)
    (total : ∀ s, G s → Γ' s.view = Γ s.view) (good : ∀ s, G s → s.changed ∧ True' P 31 s.view) {z : Low U} (none : U.fallen z.2 = ∅) :
    (mean (unif _) fun y => mean (lawWith (served h P U κ b W' 0 Γ') (B ()) ((false, .start L'.draw y φ, ∅), z)) (counts U G)) ≤
    mean (unif _) fun y => mean (lawWith (served h P U κ b W o Γ) (B ()) ((false, .start L.draw y 0, ∅), z)) (counts U fun _ => True) := by
  have start (y) : Kept (U := U) ((false, .start L'.draw y φ, ∅), z) :=
    ⟨none.symm, by have := fit.1; simp; omega, fun _ => rfl, fun c => absurd c (by simp [Solo.start]), nofun⟩
  have won {r : Forgery types × Lone × Low U} (ne : counts U G r ≠ 0) : G r.2.1.2.1 := by
    by_contra g
    exact ne (by rw [counts, if_neg g, U.spoilt])
  have := Adaptive.cells _ _ _ _ _ _ (served h P U κ b W' 0 Γ') (served h P U κ b W o Γ)
    ((unif _).map fun y => ((false, .start L'.draw y φ, ∅), z)) ((unif _).map fun y => ((false, .start L.draw y 0, ∅), z))
    (fun u => u.1.2.2) (fun u => u.1.2.2) (fun C u => Kept u → u.1.2.2 ⊆ C ∧ #C < T ∧ ¬ Doomed P G u.1.2.1)
    (fun C u u' => Kept u ∧ Twin P L L' W W' φ (fun j => away C j • δ) u u')
    (counts U G) (counts U fun _ => True) ?_ ?_ ?_ ?_ (fun _ => U.le_one ..) ?_ (B ())
  · simpa only [mean_bind, mean_map] using this
  · refine fun r ne k => ⟨subset_rfl, k.few, ?_⟩
    obtain ⟨a, b⟩ := good _ (won ne)
    have l := k.changed a
    rintro (d | d | d)
    exacts [d (l ▸ b), by omega, d.2 (won ne)]
  · intro C x u shut r hr opens
    rw [Classical.not_imp] at shut
    obtain ⟨k, sub, stays⟩ := kept_step (G := G) x shut.1 r hr
    obtain ⟨a, b, d⟩ := opens k
    exact shut.2 ⟨sub.trans a, b, mt stays d⟩
  · intro C f f' _ le
    rw [mean_map, mean_map, one_mul, add_zero, ← mean_unif_equiv (Equiv.addRight fun j => φ j + away C j • δ) fun y => f' _]
    exact mean_mono _ fun y _ => le _ _ (.inr ⟨start _, false, .start L'.draw y 0, 0, 0, _, _, nofun, nofun, rfl, rfl⟩)
  · intro C x u u' opens ⟨k, e⟩
    obtain ⟨a, b, -⟩ := opens k
    exact (with_left (answer_twin (fit.2.2.2.trans_le fit.2.1) hM (hs C b) total x k a e)
      fun r hr => (kept_step (G := G) x k r hr).1).mono
      (fun _ _ e => e.2.imp (fun d opens => (opens e.1).2.2 d) fun d => ⟨d.1, e.1, d.2⟩) le_rfl le_rfl
  · rintro a u u' ⟨-, e⟩ ne
    have g := won ne
    generalize (fun j => away u.1.2.2 j • δ) = ε at e
    obtain ⟨n, s, H, H', B, z, -, -, rfl, rfl⟩ := e
    exact ⟨rfl, by rw [counts, counts, if_pos g, if_pos trivial]⟩
theorem whole_eq (f : Keygen.Whole.Draw) (ω) (R : Others) : (Keygen.Whole.real κ f).whole ω R =
    Keygen.Whole.Drawn.whole ⟨κ, fun y => R.bare y + f.own (.bare y), ω, R.key, R.small⟩ := by
  have e : ((Keygen.Whole.real κ f).whole ω R).1 =
      Keygen.Whole.Drawn.value ⟨κ, fun y => R.bare y + f.own (.bare y), ω, R.key, R.small⟩ := funext fun c => by
    cases c <;> simp only [Keygen.Whole.Lead.whole, Keygen.Whole.Drawn.value, Keygen.Whole.real]
  exact Prod.ext e (Prod.ext (Prod.ext rfl (funext fun c => congrArg (· • R.key) (congrFun e c))) rfl)
theorem publics_matrix {t : Table} (m : P ∈ (publics t).support) : P.A = t.A := by
  simp only [publics, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  rfl
end Mirror
open _root_.Graupel.Adaptive.Keygen.Back.Mirror

theorem mirrors : Mirrors := fun T N h E F c B κ fit _ bit bounded U u t P f none m => by
  have hS := same_target κ f (publics_matrix m)
  let add : Bare → Moulin.Fp := fun y => (raised P (moved t.A t.t κ.s) ⟨fun _ => f, 0, 0, 0, 0, 0⟩).bare y + f.own (.bare y)
  have raise (β : Bare → Moulin.Fp) (R : Others) (e : R.bare = β) : β + add = fun y => (raised P (moved t.A t.t κ.s) R).bare y + f.own (.bare y) := by
    subst e; funext y
    rcases y with _ | _ | _ | _ | _ <;> simp only [add, raised, Pi.add_apply, Pi.zero_apply, zero_add, add_assoc]
  have e : (mean (unif _) fun β => mean (unif _) fun k => mean (unif _) fun k' => mean (unif _) fun y =>
      U.worth (trueRun T N h F c B t P κ ⟨κ, β, P.coin, k, k'⟩ f y) u) = mean Others.law fun R => mean (unif _) fun y =>
      U.worth (trueRun T N h F c B t P κ ⟨κ, R.bare + add, P.coin, R.key, R.small⟩ f y) u := by
    rw [← mean_unif_equiv (Equiv.addRight add)]
    simp only [Others.law, mean_bind', mean_pure', mean_const]
    rfl
  rw [e, Keygen.Mirror.mean_others]
  refine mean_mono _ fun R _ => (mean_comm ..).trans_le (mean_le _ fun x hx => ?_)
  rw [raise _ R rfl]
  simp only [standRun, trueRun, worth_played]
  rw [mean_comm, mean_comm (unif (Party → Point))]
  refine mean_mono _ fun y hy => ?_
  have total := total_eq (P := P) (δ := moved t.A t.t κ.s) κ f bounded (target t κ) R P.coin R.key R.small
  have shift (C : Finset Party) (few : #C < T) :=
    Keygen.Mirror.shift fit hS (ok := κ.ok) (fun _ => (add_zero _).trans (zero_add _).symm) few hx
  rw [show (Back.Mirror.shifted P (moved t.A t.t κ.s) κ f).draw.dealt = (Keygen.Whole.real κ f).draw.dealt from dealt_lessened f (moved_only _ _ _)] at shift
  have same := matched κ f (moved_only t.A t.t κ.s) bit hS P.coin R
  rw [whole_eq] at same
  have none := (choice_keeps u y hy).trans none
  generalize Keygen.Whole.tuple P (target t κ) (lessened P (moved t.A t.t κ.s) f) = X at *
  generalize Keygen.Whole.standIn P X.toSeen (Keygen.Whole.rowsOf P X (target t κ)) t.t = L' at *
  have := cells (b := y.1.getD 0) (κ := κ) (G := fun s => s.changed ∧ s.view.coin = P.coin ∧ s.view.table.A = P.A ∧
      (s.view.table.halvesSk, s.view.table.halvesOk) = P.halves ∧
      ∑ k, ((X.gamma + Keygen.Whole.drift X.toSeen R s.view) k - round (gammaCentre κ.s k)) ^ 2 ≤ 11900 ^ 2)
    (Γ' := fun v => X.gamma + Keygen.Whole.drift X.toSeen R v) B fit same shift (fun s g => total _ g.2.2.2.2)
    (fun s g => ⟨g.1, ⟨fun _ => congrFun g.2.1 0, fun _ => congrFun g.2.1 1, fun _ => congrFun g.2.1 2⟩,
      fun _ => ⟨g.2.2.1, congrArg Prod.fst g.2.2.2.1, congrArg Prod.snd g.2.2.2.1⟩⟩) none
  rw [Early.mean_at (h := h)] at this
  exact this
end Graupel.Adaptive.Keygen.Back
