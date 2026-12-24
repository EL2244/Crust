import Model.PF2.BlkEasy
import Model.Lighter.StPlantA
/-! Values of H that meet, in the functionality with phases. -/
namespace Lighter.Layer.Sc
open Skel Sig E2E Classical Skel.Dist Skel.Prog
open E2E.PF2.Bk (lazy_facts)
attribute [local irreducible] unifNat draws prodF sumTo unif
variable {K : Layer} {sb : Ball} {A : Mat} {k : Lighter.Key}
def costH : CallS → Nat | .base c => c.isHash | .phase .. => 640 | _ => 0
/-- A step is a call of H, an answered phase, or leaves table and list alone. -/
theorem step_cases {σ : StS} (hb : σ.low.blocks = []) (q : CallS) : (∃ x, q = .base (.hash x)) ∨
    (∃ μ l ws, ∃ φ : List (Y × Option Two) × Table Bytes Y → StS, q = .phase μ l ∧ ws.length ≤ 20 ∧
      (∀ r, (φ r).low = { σ.low with tbl := r.2, used := μ :: σ.low.used }) ∧ K.stepS sb A k σ q =
      ((K.choose sb A μ ws).run (lazy (MM.univ Y)) σ.low.tbl).map fun r => (.offsets (r.1.map (·.1)), φ r)) ∨
    ∀ r, (K.stepS sb A k σ q).Supp r → r.2.low.tbl = σ.low.tbl ∧ r.2.low.used = σ.low.used ∧ r.2.low.blocks = [] := by
  have g : ∀ i a, St.get σ.low i a = .done := fun i a => by unfold St.get; rw [hb]; split <;> rfl
  cases q with
  | base c =>
    cases c with
    | hash x => exact .inl ⟨x, rfl⟩
    | sample row f xa void =>
      refine .inr (.inr fun r hr => ?_)
      simp only [stepS] at hr
      split at hr
      · split at hr
        · obtain ⟨_, _, hr⟩ := supp_bind hr
          obtain ⟨_, _, rfl⟩ := supp_map hr; exact ⟨rfl, rfl, hb⟩
        · rw [supp_pure hr]; exact ⟨rfl, rfl, hb⟩
      · rw [supp_pure hr]; exact ⟨rfl, rfl, hb⟩
    | key => exact .inr (.inr fun r hr => by obtain ⟨u, hu, rfl⟩ := supp_map hr; rw [supp_pure hu]; split <;> exact ⟨rfl, rfl, hb⟩)
    | convert V => exact .inr (.inr fun r hr => by obtain ⟨u, hu, rfl⟩ := supp_map hr; rw [supp_pure hu]; split <;> exact ⟨rfl, rfl, hb⟩)
    | _ => exact .inr (.inr fun r hr => by
        obtain ⟨u, hu, rfl⟩ := supp_map hr
        simp only [step, g] at hu; rw [supp_pure hu]; exact ⟨rfl, rfl, hb⟩)
  | phase μ l =>
    simp only [stepS]
    split
    · split
      · rename_i h
        exact .inr (.inl ⟨μ, l, _, _, rfl, by simp only [List.length_map, List.length_zip]; omega, fun _ => rfl, rfl⟩)
      · exact .inr (.inr fun r hr => by rw [supp_pure hr]; exact ⟨rfl, rfl, hb⟩)
    · exact .inr (.inr fun r hr => by rw [supp_pure hr]; exact ⟨rfl, rfl, hb⟩)
  | test p =>
    refine .inr (.inr fun r hr => ?_)
    simp only [stepS] at hr
    split at hr
    · obtain ⟨_, _, rfl⟩ := supp_map hr; exact ⟨rfl, rfl, hb⟩
    · rw [supp_pure hr]; exact ⟨rfl, rfl, hb⟩
  | release p =>
    refine .inr (.inr fun r hr => ?_)
    simp only [stepS] at hr
    split at hr <;> (rw [supp_pure hr]; exact ⟨rfl, rfl, hb⟩)
theorem step_ext {σ : StS} (hb : σ.low.blocks = []) (q : CallS) {r : AnsS × StS} (hr : (K.stepS sb A k σ q).Supp r) :
    r.2.low.blocks = [] ∧ Ext σ.low.tbl r.2.low.tbl ∧
    (r.2.low.used = σ.low.used ∨ ∃ μ l d, q = .phase μ l ∧ r.1 = .offsets d ∧ r.2.low.used = μ :: σ.low.used) := by
  rcases step_cases (K := K) (sb := sb) (A := A) (k := k) hb q with ⟨x, rfl⟩ | ⟨μ, l, ws, φ, rfl, _, e, h⟩ | h
  · obtain ⟨u, hu, rfl⟩ := supp_map hr
    obtain ⟨v, hv, rfl⟩ := supp_map hu
    exact ⟨hb, (lazy_facts hv).2, .inl rfl⟩
  · rw [h] at hr
    obtain ⟨u, hu, rfl⟩ := supp_map hr
    simp only [e]
    exact ⟨hb, fun z v hz => PF.run_look _ _ _ hz hu, .inr ⟨μ, l, _, rfl, rfl, rfl⟩⟩
  · obtain ⟨a, b, c⟩ := h r hr
    exact ⟨c, fun _ _ hz => a ▸ hz, .inl b⟩
theorem pot_inv {Q A α σ : Type} {st : Step σ Q A} (I : σ → Prop) (c : Q → Nat) (Φ : σ → Nat → Rat) (h0 : ∀ s n, 0 ≤ Φ s n)
    (hm : ∀ s n m, n ≤ m → Φ s n ≤ Φ s m) (hi : ∀ s q r, I s → (st s q).Supp r → I r.2)
    (h : ∀ s q n, I s → (st s q).E (fun r => Φ r.2 n) ≤ Φ s (n + c q)) (T : Prog Q A α) (N n : Nat) (hT : Prog.Budget c T n) (s : σ) (hs : I s) :
    (T.run st s).E (fun r => Φ r.2 N) ≤ Φ s (N + n) := by
  induction T generalizing n s with
  | ret x => simp only [Prog.run, E_pure]; exact hm _ _ _ (Nat.le_add_right ..)
  | ask q k ih =>
    simp only [Prog.run, E_bind]
    refine Rat.le_trans (E_mono_supp fun r hr => ih r.1 _ (hT.2 r.1) r.2 (hi s q r hs hr)) (Rat.le_trans (h s q _ hs) (hm _ _ _ ?_))
    have := hT.1; omega
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_le_const _ (h0 _ _) fun b hb => ih b n (hT b hb) s hs
theorem pot_step (hK : K.Fit) (σ : StS) (q : CallS) (n : Nat) (hb : σ.low.blocks = []) :
    (K.stepS sb A k σ q).E (fun r => pot r.2.low.tbl n) ≤ pot σ.low.tbl (n + costH q) := by
  rcases step_cases (K := K) (sb := sb) (A := A) (k := k) hb q with ⟨x, rfl⟩ | ⟨μ, l, ws, φ, rfl, h1, e, h⟩ | h
  · simp only [stepS, step, E_map]; exact pot_lazy ..
  · simp only [h, E_map, e]
    exact Rat.le_trans (pot_run (fun _ => 1) pot pot_nonneg (fun s _ _ => pot_mono s) (fun s q n => pot_lazy s q n) _ n _
      (Sp.choose_budget hK μ ws) σ.low.tbl) (pot_mono _ (by simp only [costH]; omega))
  · exact E_le_const _ (pot_nonneg ..) fun r hr => by rw [(h r hr).1]; exact pot_mono _ (Nat.le_add_right ..)
theorem coll_le (hK : K.Fit) {α : Type} {T : Prog CallS AnsS α} {n : Nat} (hT : Prog.Budget costH T n) :
    (T.run (K.stepS sb A k) ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩).E (fun r => ind (decide (Coll r.2.low.tbl))) ≤ (n * n : Nat) * (1 / 2 ^ 512) := by
  have a := pot_inv (st := K.stepS sb A k) (fun s => s.low.blocks = []) costH (fun s n => pot s.low.tbl n) (fun _ _ => pot_nonneg ..)
    (fun s _ _ => pot_mono s.low.tbl) (fun _ q _ hs hr => (step_ext hs q hr).1) (pot_step hK) T 0 n hT ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩ rfl
  have b : tri 0 (0 + n) ≤ n * n := by
    have u := tri_eq (0 + n) 0
    rw [Nat.zero_add] at *
    omega
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 b) p512
  have d : ¬ Coll [] := fun ⟨_, _, _, _, h, _⟩ => nomatch h
  simp only [pot, tri, decide_eq_false d, List.length_nil] at a
  refine Rat.le_trans (le_of_eq' (E_congr _ fun r => ?_)) (Rat.le_trans a (Rat.le_trans ?_ c))
  · simp
  · simp [ind]
end Lighter.Layer.Sc
namespace E2E.PF2.Bk
open MM Fields Classical Skel Skel.Dist Skel.Prog Lighter.Layer.Sc
theorem bud_map' {Q A α β : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) (g : α → β) :
    Budget c (T.map g) n := h.bind (m := 0) fun _ => trivial
theorem b_ret {Q A α : Type} {c : Q → Nat} {x : α} {n : Nat} : Budget c (.ret x : Prog Q A α) n := trivial
theorem b_coin {Q A α β : Type} {c : Q → Nat} {d : Dist β} {g : β → Prog Q A α} {n : Nat} (h : ∀ b, Budget c (g b) n) :
    Budget c (.coin d g) n := fun b _ => h b
theorem b_ask {Q A α : Type} {c : Q → Nat} {q : Q} {g : A → Prog Q A α} {n : Nat} (h0 : c q ≤ n) (h : ∀ a, Budget c (g a) 0) :
    Budget c (.ask q g) n := ⟨h0, fun a => (h a).mono (Nat.zero_le _)⟩
macro "bud" : tactic => `(tactic| repeat' first | with_reducible exact b_ret | with_reducible exact budget_fail _ _ | (with_reducible refine b_coin fun _ => ?_) |
  ((with_reducible refine b_ask ?_ fun _ => ?_); exact Nat.zero_le _) | split | dsimp only)
theorem upH_bud {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget costH (upH T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask x c ih =>
    simp only [upH]
    refine ⟨h.1, fun a => ?_⟩
    dsimp only
    split
    · exact ih _ (h.2 _)
    · exact budget_fail _ _
  | coin d c ih => exact fun x hx => ih x (h x hx)
theorem ask_bud (x : Bytes) : Budget (fun _ => 1) (askH x) 1 := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem mu_bud (k : Key) (M : Bytes) : Budget (fun _ => 1) (muProg k M) 2 := (ask_bud _).bind (m := 1) fun _ => ask_bud _
theorem try_bud (p : Nat) : Budget costH (tryPhase p) 0 := by unfold tryPhase; bud
theorem funW_bud (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) (q : Q2) :
    Budget costH (funW A ρ t n s q) (q.isHash + 642 * q.isMsg) := by
  cases q with
  | hash x =>
    simp only [funW]; split
    · trivial
    · exact bud_map' (upH_bud (ask_bud x)) _
  | kg q => cases q <;> simp only [funW] <;> bud
  | sample f K H xk => simp only [funW]; bud
  | psi b I M kn ts =>
    simp only [funW]; split
    · split
      · exact budget_fail _ _
      · refine Budget.mono (n := 2 + 640) ((upH_bud (mu_bud _ M)).bind fun μ => b_ask (Nat.le_refl 640) fun a => ?_) (Nat.le_refl 642)
        try dsimp only
        split
        · refine (try_bud _).bind (m := 0) fun _ => ?_
          bud
        · exact budget_fail _ _
    · exact budget_fail _ _
  | test b I => simp only [funW]; bud
  | chalIx b I g => simp only [funW]; bud
  | encResp b I i j => simp only [funW]; bud
  | key b I i j y => simp only [funW]; bud
theorem advW_bud (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) {A : Adv2} {qH qM : Nat} (a : Budget Q2.isHash A qH) (b : Budget Q2.isMsg A qM) :
    Budget costH (advW E ρ t n A) (qH + 642 * qM + 2) := by
  refine (Budget.via (funW_bud _ ρ t n) (a.add (b.scale 642)) _).bind fun r => ?_
  simp only [finW]
  repeat' first | with_reducible exact budget_fail _ _ | with_reducible exact bud_map' (upH_bud (mu_bud _ _)) _ | split
end E2E.PF2.Bk
