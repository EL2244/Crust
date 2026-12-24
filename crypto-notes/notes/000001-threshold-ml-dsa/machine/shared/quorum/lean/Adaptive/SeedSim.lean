import Adaptive.SeedRel
/-! The reductions with coins are the plain ones on the patched adversary; their budgets. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG E2E.AN Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat}

variable {E : Env} {pad : Orc.Pad} (Ω : Pt → Big) {C : Clock}
section
variable {α β : Type}
theorem unS_bind (T : RCA α) (f : α → RCA β) : unS Ω (T.bind f) = (unS Ω T).bind fun a => unS Ω (f a) := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg _ (funext fun a => ih _)
  | coin d k ih => exact congrArg _ (funext ih)
theorem unS_map (T : RCA α) (f : α → β) : unS Ω (T.map f) = (unS Ω T).map f := unS_bind Ω T _
theorem unS_upA (T : RC α) : unS Ω (upA T) = upA T := by
  induction T with
  | ret x => rfl
  | ask q k ih =>
    rw [upA]
    refine congrArg (Prog.ask (RCmdA.c q)) (funext fun a => ?_)
    cases a with
    | a y => exact ih y
    | opened o => exact congrArg (Prog.coin _) (funext nofun)
  | coin d k ih => exact congrArg _ (funext ih)
theorem unS_upC (T : RC α) : unS Ω (upC T) = upC T := by
  induction T with
  | ret x => rfl
  | ask q k ih =>
    rw [upC]
    refine congrArg (Prog.ask (RCmdA.c q)) (funext fun a => ?_)
    cases a with
    | a y => exact ih y
    | opened o => exact congrArg (Prog.coin _) (funext nofun)
  | coin d k ih => exact congrArg _ (funext ih)
theorem tap_upA (T : RC α) (c : Bytes) : (upA T).via tap c = (upA T).map (·, c) := by
  induction T with
  | ret x => rfl
  | ask q k ih =>
    rw [upA]
    refine congrArg (Prog.ask (RCmdA.c q)) (funext fun a => ?_)
    match a with
    | .a y => exact ih y
    | .opened none => exact congrArg (Prog.coin _) (funext nofun)
    | .opened (some y) => exact congrArg (Prog.coin _) (funext nofun)
  | coin d k ih => exact congrArg _ (funext ih)
theorem coinsAt_len (p : Party) : (coinsAt Ω p).length = 128 := by simp only [coinsAt, List.length_append, length_bytesOf]
theorem unS_tap (p : Party) (k : RAnsA K → RCA α) (c : Bytes) : unS Ω ((Prog.ask (.corrupt p) k).via tap c) =
    .ask (.corrupt p) fun a => unS Ω ((k a).via tap (match a with | .opened (some _) => coinsAt Ω p | _ => c)) := by
  refine congrArg _ (funext fun a => ?_)
  match a with
  | .a y => rfl
  | .opened none => rfl
  | .opened (some y) =>
    show unS Ω ((k (.opened (some (y.1, y.2.1, (coinsAt Ω p ++ y.2.2).drop 128)))).via tap ((coinsAt Ω p ++ y.2.2).take 128)) = _
    rw [List.drop_left' (coinsAt_len Ω p), List.take_left' (coinsAt_len Ω p)]
theorem unS_redFS (x : Shade) (p : Id) : unS Ω (redFS code E pad x p) =
    (redF code E pad x p).map fun r => (r.1.map id (Loot.pre (coinsAt Ω (party p))), r.2) := by
  rw [redFS, unS_map]
  unfold redF
  split
  · rw [unS_tap]
    refine congrArg (Prog.ask (RCmdA.corrupt (party p))) (funext fun a => ?_)
    match a with
    | .a y => exact congrArg (Prog.coin _) (funext nofun)
    | .opened none => rfl
    | .opened (some y) =>
      simp only [Prog.map, via_bind, tap_upA, bind_bind, unS_bind, unS_upA]
      refine congrArg _ (funext fun v => ?_)
      first
        | rfl
        | (simp only [Prog.bind, unS]
           split
           · rw [unS_tap]
             refine congrArg (Prog.ask (RCmdA.corrupt (party p))) (funext fun a => ?_)
             rcases a with _ | _ | _ <;> rfl
           · rfl)
  · rfl
theorem unS_redC (x : Shade) (c : Cmd XQ) : unS Ω (redC code room E pad x c) = redC code room E pad x c := by rw [redC, unS_map, unS_upA]
attribute [local irreducible] redC redF redFS in
theorem unS_via (A : AdvA (Cmd XQ) α) (x : Shade) : unS Ω (A.via (redS code room E pad) x) = (patch Ω A).via (redA code room E pad) x := by
  induction A generalizing x with
  | ret a => rfl
  | coin d k ih => exact congrArg _ (funext fun b => ih b x)
  | ask q k ih =>
    rw [patch, via, via, unS_bind]
    cases q with
    | base c =>
      have e : unS Ω (redS code room E pad x (.base c)) = redA code room E pad x (.base c) := by
        show unS Ω (redA code room E pad x (.base c)) = _
        rw [redA]
        split
        · rw [unS_map, unS_redC]
        · rfl
      rw [e]; exact congrArg _ (funext fun r => ih _ _)
    | corrupt p => rw [redS, unS_redFS, map_bind', redA]; exact congrArg _ (funext fun r => ih _ _)
/-- unS above the clock. -/
noncomputable def unC (Ω : Pt → Big) : CCA α → CCA α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => unC Ω (k (match q with | .corrupt p => withCoins Ω p a | _ => a))
  | .coin d k => .coin d fun b => unC Ω (k b)
theorem unC_bind (T : CCA α) (f : α → CCA β) : unC Ω (T.bind f) = (unC Ω T).bind fun a => unC Ω (f a) := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg _ (funext fun a => ih _)
  | coin d k ih => exact congrArg _ (funext ih)
theorem unC_map (T : CCA α) (f : α → β) : unC Ω (T.map f) = (unC Ω T).map f := unC_bind Ω T _
theorem unC_below (T : RCA α) : unC Ω (belowA T) = belowA (unS Ω T) := by
  induction T with
  | ret x => rfl
  | ask q k ih => cases q <;> exact congrArg _ (funext fun a => ih _)
  | coin d k ih => exact congrArg _ (funext ih)
theorem unS_clk (D) (T : CCA α) (c : CS) : unS Ω (T.via (clkA D) c) = (unC Ω T).via (clkA D) c := by
  induction T generalizing c with
  | ret a => rfl
  | coin d k ih => exact congrArg _ (funext fun b => ih b c)
  | ask q k ih =>
    rw [unC, via, via, unS_bind]
    cases q with
    | c y =>
      have e : unS Ω (clkA D c (.c y)) = clkA D c (.c y) := by
        rw [clkA]
        split
        · rfl
        · rw [unS_map, unS_upC]
      rw [e]; exact congrArg _ (funext fun r => ih _ _)
    | corrupt p =>
      refine congrArg (Prog.ask (RCmdA.corrupt p)) (funext fun a => ?_)
      match a with
      | .a y => exact ih _ _
      | .opened none => exact ih _ _
      | .opened (some y) => exact ih _ _
attribute [local irreducible] redC redF redFS in
theorem unC_via (A : AdvA (Timed XQ) α) (s : Shade × Time) :
    unC Ω (A.via (redTS code room C E pad) s) = (patch Ω A).via (redTA code room C E pad) s := by
  induction A generalizing s with
  | ret a => rfl
  | coin d k ih => exact congrArg _ (funext fun b => ih b s)
  | ask q k ih =>
    rw [patch, via, via, unC_bind]
    cases q with
    | base c =>
      have e : unC Ω (redTS code room C E pad s (.base c)) = redTA code room C E pad s (.base c) := by
        show unC Ω (redTA code room C E pad s (.base c)) = _
        rw [redTA]
        split
        · rw [unC_map]
          unfold redTC
          split
          · rfl
          · rw [unC_map, unC_below, unS_redC]
        · rfl
      rw [e]; exact congrArg _ (funext fun r => ih _ _)
    | corrupt p =>
      rw [redTS, unC_map, unC_below, unS_redFS, belowA_map, map_bind', map_bind', redTA, map_bind']; exact congrArg _ (funext fun r => ih _ _)
end
theorem unS_padS (A : AdvA (Cmd XQ) Forgery) : unS Ω (padS code room W A pad E) =
    ((patch Ω A).via (redA code room E pad) { W := W, W0 := W }).bind fun r => .ret (forgery r.1 r.2.s) := by
  rw [padS, unS_map, unS_via]; rfl
theorem unS_padTS (A : AdvA (Timed XQ) Forgery) : unS Ω (timedA C.model (padTS code room C W A pad) E) =
    timedA C.model (padTA code room C W (patch Ω A) (fun o x => forgery o x.s) pad) E := by
  rw [timedA, timedA, unS_clk, padTS, unC_map, unC_via, padTA]

/-- A wrapper that only changes answers. -/
def retell {Q A S : Type} (g : S → A → A × S) (s : S) (q : Q) : Prog Q A (A × S) := .ask q fun a => .ret (g s a)
theorem Pays.retell {Q A S α : Type} {c : Q → Nat} {φ : α → Nat} {T : Prog Q A α} {n : Nat} (h : Pays c φ T n) (g : S → A → A × S) (s : S) :
    Pays c (fun r => φ r.1) (T.via (retell g) s) n := fun β f j H => by
  replace h := fun f => h β f j
  generalize n + j = m at h ⊢
  induction T generalizing m s with
  | ret x => exact h (fun r => f (r, s)) fun r => H (r, s)
  | ask q k ih => exact ⟨(h (fun r => f (r, s)) fun r => H (r, s)).1, fun a => ih _ _ _ fun f' H' => (h f' H').2 _⟩
  | coin d k ih => exact fun b hb => ih b _ _ fun f' H' => h f' H' b hb
theorem below_retell {S α : Type} (g : S → RAnsA K → RAnsA K × S) (T : RCA α) (s : S) : belowA (T.via (retell g) s) = (belowA T).via (retell g) s := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih => exact congrArg _ (funext fun a => ih _ _)
  | coin d k ih => exact congrArg _ (funext fun b => ih b s)
theorem tap_retell : ∃ g, tap = retell g := ⟨_, rfl⟩
section
variable {c : RCmd K → Nat} {a m k N : Nat} (h : Costs c a m) (hC : ∀ e, ∃ n, n < N ∧ (code e).cost = some n)
include h hC
theorem via_budgetS {α : Type} (hk : 2 * k ≤ m) (A : AdvA (Cmd XQ) α) (q n : Nat) (hq : A.Budget (·.cost Cmd.isXof 0) q)
    (hn : A.Budget (·.cost Cmd.isCall 1) n) (x : Shade) :
    Budget (RCmdA.cost c k) (A.via (redS code room E pad) x) (a * q + (2 * a * N + m) * n + a * N * x.acts.length) := by
  refine Pays.via (ψ := fun x : Shade => a * N * x.acts.length) (fun s y => ?_) ((hq.scale a).add (hn.scale (2 * a * N + m))) x
  cases y with
  | base y =>
    show Pays _ _ (redA code room E pad s (.base y)) _
    rw [redA]
    split
    · exact Pays.map (redC_pays h hC s y)
    · exact .ret (Nat.le_add_left ..)
  | corrupt p =>
    obtain ⟨g, e⟩ := tap_retell
    rw [redS, redFS, e]
    exact Pays.map (((redF_pays h hC s p).retell g []).mono (by simp only [Adaptive.cost]; omega))
theorem via_budgetTS {α : Type} (hk : 2 * k ≤ m) (A : AdvA (Timed XQ) α) (q n : Nat) (hq : A.Budget ((overT (σ := Bytes × Nat) C).cost Cmd.isXof 0) q)
    (hn : A.Budget ((overT (σ := Bytes × Nat) C).cost Cmd.isCall 1) n) (x : Shade × Time) :
    Budget (CCmdA.cost c k) (A.via (redTS code room C E pad) x) (a * q + (2 * a * N + m) * n + a * N * x.1.acts.length) := by
  refine Pays.via (ψ := fun x : Shade × Time => a * N * x.1.acts.length) (fun s y => ?_) ((hq.scale a).add (hn.scale (2 * a * N + m))) x
  cases y with
  | base y =>
    show Pays _ _ (redTA code room C E pad s (.base y)) _
    rw [redTA]
    split
    · refine Pays.map ?_
      unfold redTC
      split
      · exact fun β f j H => ⟨Nat.zero_le _, fun _ => (H _).mono (by simp only [CCmdA.cost, CCmd.cost]; omega)⟩
      · next v e =>
        obtain ⟨v', e1, -, e2, e3, -⟩ := (overT C).alike _ _ _ _ e
        simp only [Over.cost, Adaptive.cost, e1, Option.map_some, Option.getD_some, e2, e3]
        exact Pays.map (redC_paysT h hC s.1 v)
    · exact .ret (Nat.le_add_left ..)
  | corrupt p =>
    obtain ⟨g, e⟩ := tap_retell
    rw [redTS, redFS, e, belowA_map, below_retell]
    exact Pays.map (Pays.map (((redF_paysT h hC s.1 p).retell g []).mono (by simp only [Over.cost, Adaptive.cost]; omega)))
end
theorem padS_within (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n) {A : AdvA (Cmd XQ) Forgery} (h : Within some W A Z ν γ) (pad : Orc.Pad) :
    WithinA (padS code room W A pad) (Z.q + 2 ^ 32 * Z.n) (Z.q + 2 ^ 32 * Z.n) (2 * Z.n) Z.n := fun _ =>
  have hq := h.2.2.2.2.1; have hn := h.2.2.2.2.2.1
  ⟨budget_map ((via_budgetS costs_all.1 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _,
   budget_map ((via_budgetS costs_all.2.1 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _,
   budget_map ((via_budgetS costs_all.2.2.1 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _,
   budget_map ((via_budgetS costs_all.2.2.2 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _⟩
theorem padTS_within (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n) {A : AdvA (Timed XQ) Forgery} (h : Within Timed.cmd W A Z ν γ) (pad : Orc.Pad) :
    CWithinA (padTS code room C W A pad) (Z.q + 2 ^ 32 * Z.n) (Z.q + 2 ^ 32 * Z.n) (2 * Z.n) Z.n := fun _ =>
  have hq := h.2.2.2.2.1; have hn := h.2.2.2.2.2.1
  ⟨budget_map ((via_budgetTS costs_all.1 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _,
   budget_map ((via_budgetTS costs_all.2.1 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _,
   budget_map ((via_budgetTS costs_all.2.2.1 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _,
   budget_map ((via_budgetTS costs_all.2.2.2 hC (by omega) A _ _ hq hn _).mono (by simp only [List.length_nil]; omega)) _⟩
end Threshold.Moulin
