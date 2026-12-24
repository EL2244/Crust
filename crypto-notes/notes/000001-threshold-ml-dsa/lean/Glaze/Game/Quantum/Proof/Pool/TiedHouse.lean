import Glaze.Game.Quantum.Proof.Pool.TiedHouseUp
/-! # The game around the clerk over one table is the layered game -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (BaseSt flat mid ro_peek peek)
open Hybrid.Lay (Runs)
namespace House
theorem law_keeps {σ : Type} (μ : (z : Z) → PMF (V z)) (h : Host Q R σ) (z : Z) (T : Tab V) (s : σ) :
    lawWith h (keeps μ (.inr z) T) s = (ro μ z T).map (·, s) := by
  rcases e : T z with _ | v
  · simp only [keeps, e, ro_none μ e, lawWith_map, lawWith_sample, PMF.map_comp, comp_def]
  · simp only [keeps, e, ro_some μ e, lawWith_pure, PMF.pure_map]
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (ν : (z : Z) → PMF (V z)) (K : Party Γ.ρ → Party Γ.ρ → B32)
  (tz : Tab (Two V (Mine₂.Ans (Γ := Γ))))
def topL := under (ro (fullLaws (Γ := Γ) ν)) (storey C Qa Qr K)
def topR := under (flat C Qa Qr true false false) (keeps fun _ : Bytes => Common.unif Out)
def Topped (a : Over Γ × Tab (Full (Γ := Γ) V)) (b : (Bytes → Option Out) × Up Γ × CoinSt Γ × BaseSt Γ) : Prop :=
  Off a.1.1 b.2.1 ∧ Lowed K tz b.1 (a.1.2.1, a.1.2.2, a.2) b.2.2
variable {K tz}
theorem top_step (y : Mid Γ ⊕ Bytes) (a b) (_ : True) (e : Topped K tz a b) :
    Hybrid.Lay.Sim (topL C Qa Qr ν K) (topR C Qa Qr) (call y) a (call y) b fun r s r' t => r = r' ∧ Topped K tz s t := by
  obtain ⟨⟨u, c, T₀⟩, T⟩ := a; obtain ⟨th, u', b⟩ := b
  refine .under_left (.under_right ?_)
  rcases y with x | y
  · exact .map_left (.serve_left (.serve_left (.map_right (.under_right
      ((par_upper Qa Qr x e.1 (c, T₀, T) b e.2).mono fun _ _ _ _ m => ⟨m.1, m.2.1, m.2.2⟩)))))
  · obtain ⟨o, e₁, e₂, e₃, e₄⟩ := e
    refine .of_laws (lawWith_map ..) (law_keeps ..) ?_
    dsimp only at e₃
    simp only [floor, lawWith_call, ro_peek, PMF.map_comp, e₃]
    exact Cp.maps _ fun v _ => ⟨rfl, o, e₁, e₂, (see_h ..).symm, e₄⟩
variable (K) (k : Public)
def hallL := under (ro (fullLaws (Γ := Γ) ν)) (hall C Qa Qs Qr K k)
def hallR := under (under (topR C Qa Qr) (calling C Qa Qs Qr k)) (keeps (both ν (Mine₂.law (Γ := Γ))))
def Halled (a : Hall Γ × Tab (Full (Γ := Γ) V)) (b : Tab (Two V (Mine₂.Ans (Γ := Γ))) × (Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) ×
    (Bytes → Option Out) × Up Γ × CoinSt Γ × BaseSt Γ) : Prop := b.2.1 = a.1.1 ∧ Topped K b.1 (a.1.2, a.2) b.2.2
variable {K}
theorem hall_step (y : Move (scheme₂ Γ) ⊕ Z ⊕ Mine₂ Γ) (a b) (_ : True) (e : Halled K a b) :
    Hybrid.Lay.Sim (hallL C Qa Qs Qr ν K k) (hallR C Qa Qs Qr ν k) (call y) a (call y) b fun r s r' t => r = r' ∧ Halled K s t := by
  obtain ⟨⟨g, s⟩, T⟩ := a; obtain ⟨tz, g', b⟩ := b
  obtain ⟨rfl, e⟩ : g' = g ∧ _ := e
  refine .under_left (.under_right ?_)
  rcases y with x | z
  · exact .map_left (.serve_left (.map_right (.under_right ((Hybrid.Lay.Sim.run (top_step C Qa Qr ν) (Runs.all _) e).mono
      fun _ _ _ _ m => ⟨congrArg Prod.fst m.1, (congrArg Prod.snd m.1).symm, m.2.2⟩))))
  · obtain ⟨o, e₁, e₂, e₃, e₄⟩ := e
    refine .of_laws (lawWith_map ..) (law_keeps ..) ?_
    have l : fullLaws ν (.inl (.inl (.inr z))) = both ν Mine₂.law z := by cases z <;> rfl
    dsimp only at e₃
    simp only [floor, lawWith_call, ro_peek, PMF.map_comp, e₃, l]
    exact Cp.maps _ fun v _ => ⟨rfl, rfl, o, e₁, e₂, (see_z ..).symm, e₄⟩
theorem see_none : (fun _ => none) = see (Γ := Γ) (V := V) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => none) fun _ => none := by
  funext y
  rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> simp only [see, ite_self]
theorem start_sim (K : Party Γ.ρ → Party Γ.ρ → B32) (k : Public) (p : Prog _ (Beneath (Γ := Γ) V) α) (g) :
    Hybrid.Lay.Sim (ro (fullLaws ν)) (topR C Qa Qr) (p.serve (hall C Qa Qs Qr K k) (g, {}, {}, fun _ => none)) (fun _ => none)
      ((aside (both ν Mine₂.law) p).serve (calling C Qa Qs Qr k) g) (fun _ => none, {}, {}, { K := K }, {}, {})
      fun r s r' t => r.1 = r'.1 ∧ r'.2 = r.2.1 ∧ ∃ tz, Topped K tz (r.2.2, s) t := by
  have e : Halled (V := V) K ((g, {}, {}, fun _ => none), fun _ => none) (fun _ => none, g, fun _ => none, {}, {}, { K := K }, {}, {}) :=
    ⟨rfl, ⟨_, rfl⟩, rfl, rfl, see_none, rfl, rfl⟩
  have := Hybrid.Lay.Sim.run (hall_step C Qa Qs Qr ν k) (Runs.all p) e
  unfold aside
  refine .serve_left (.serve_right (.map_right (.serve_right ?_)))
  exact this.mono fun _ _ _ _ m => ⟨m.1, m.2.2.1, _, m.2.2.2⟩
theorem dealt_le (𝒜 : Quantal (scheme₂ Γ) V) (u : Setup Γ) :
    mean (lawWith (ro (fullLaws ν)) (clerkGame C Qa Qs Qr 𝒜 u) fun _ => none) (fun r => ind r.1) ≤
      mean (lawWith (topR C Qa Qr) (Hybrid.playing C Qa Qs Qr ((clerked C 𝒜).plays (both ν Mine₂.law)) u.1 u.2.1)
        (fun _ => none, {}, {}, { K := u.2.2 }, {}, {})) fun r => ind r.1 := by
  have keys : lawWith (topR C Qa Qr) (each _ fun i => each _ fun l => mid (.key i l)) (fun _ => none, {}, {}, { K := u.2.2 }, {}, {}) =
      .pure (fun i l => if i ∈ C ∨ l ∈ C then pairKey u.2.2 i l else 0, fun _ => none, {}, {}, { K := u.2.2 }, {}, {}) :=
    Hybrid.lawWith_each_pure fun i => Hybrid.lawWith_each_pure fun l => by
      simp only [mid, lawWith_call, topR, flat, Hybrid.lower, under, keeps, upper, Hybrid.keyed, coinLayer, Hybrid.base, Hybrid.keyHost,
        lawWith_map, PMF.pure_map]
      rfl
  have given : ((u.key, u.2.1.estimate ∅), fun i => if i ∈ C then some ((u.key, {},
      ({ key := u.2.1.heldBy i, pair := fun l => if i ∈ C ∨ l ∈ C then pairKey u.2.2 i l else 0 } : Vault Γ)), fun _ => none) else none) = handed C u := by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases c : i ∈ C <;> simp only [handed, c, if_true, if_false, true_or]
    rfl
  suffices s : Hybrid.Lay.Sim (ro (fullLaws ν)) (topR C Qa Qr) (clerkGame C Qa Qs Qr 𝒜 u) (fun _ => none)
      (Hybrid.playing C Qa Qs Qr ((clerked C 𝒜).plays (both ν Mine₂.law)) u.1 u.2.1) (fun _ => none, {}, {}, { K := u.2.2 }, {}, {})
      fun a _ b _ => a → b from Cp.event s fun _ _ r => r
  refine .right_pure keys (.seq (P := fun r s r' t => r.1 = r'.1 ∧ r'.2 = r.2.1 ∧ ∃ tz, Topped u.2.2 tz (r.2.2, s) t) ?_ ?_)
  · have := start_sim C Qa Qs Qr ν u.2.2 u.key ((clerked C 𝒜).shadow (handed C u)) (Hall.start C u).1
    exact (congrArg (fun x => Hybrid.Lay.Sim _ _ _ _ ((aside (both ν Mine₂.law) ((clerked C 𝒜).shadow x)).serve (calling C Qa Qs Qr u.key)
      (Hall.start C u).1) _ _) given).mpr this
  · rintro ⟨f, g, s⟩ T ⟨f', g'⟩ t ⟨e₁, e₂, tz, e⟩
    obtain rfl : f = f' := e₁
    obtain rfl : g' = g := e₂
    exact .map_left (.serve_left ((Hybrid.Lay.Sim.run (top_step C Qa Qr ν) (Runs.all _) e).mono fun _ _ _ _ m => m.1.mp))
end House
theorem housed : Housed := by
  intro Γ C Qa Qs Qr Z V ν 𝒜
  rw [Hybrid.mean_run]
  simp only [Hybrid.caller, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq, setup, mean_bind', mean_pure']
  rw [mean_comm (Common.unif (Party Γ.ρ → Party Γ.ρ → B32))]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm (Common.unif (Party Γ.ρ → Party Γ.ρ → B32))]
  exact mean_mono _ fun d _ => mean_mono _ fun K _ => House.dealt_le C Qa Qs Qr ν 𝒜 (a, d, K)
end Glaze.Game.Quantum.Pool
