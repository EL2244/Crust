import Signer.Mid
import Quant.Tools
import Quant.Seeds
/-! Values of games, compared on each oracle function. -/
namespace MlDsa.Signer.Join
open Skel Skel.Q Skel.Dist Classical
open Problems (Y)
open Cover (Rets)

theorem full_uY : Full uY := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
theorem uY_ne : uY ≠ [] := List.ne_nil_of_mem (full_uY.all fun _ => 0)
/-- The chance of true over lazily drawn oracles. -/
noncomputable def V (P : Orc Bool) : Rat := (P.run (lazy uY) []).Pr (·.1)
theorem wins_eq {C R W F : Type} (st : W → C → Orc (R × W)) (w : W) (won : F → W → Orc Bool) (A : Prog C R F) :
    Processor.wins st w won A = V ((A.via st w).bind fun r => won r.1 r.2) := rfl

section cover
variable {X Z α : Type}
theorem pcov_mono {zs zs' : List X} (h : ∀ x ∈ zs, x ∈ zs') {P : Prog X Z α} (c : Br.PCov zs P) : Br.PCov zs' P := by
  induction P with
  | ret x => trivial
  | ask x k ih => exact ⟨h x c.1, fun y => ih y (c.2 y)⟩
  | coin d k ih => exact fun b hb => ih b (c b hb)
theorem pcov_some {u : List Z} (hY : Full u) (P : Prog X Z α) : ∃ zs : List X, Br.PCov zs P := by
  induction P with
  | ret x => exact ⟨[], trivial⟩
  | ask x k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨x :: u.flatMap f, List.mem_cons_self, fun y =>
      pcov_mono (fun z hz => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨y, hY.all y, hz⟩)) (hf y)⟩
  | coin d k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨d.atoms.flatMap fun p => f p.1, fun b hb =>
      pcov_mono (fun z hz => hb.elim fun w hw => List.mem_flatMap.2 ⟨(b, w), hw.1, hz⟩) (hf b)⟩
end cover

theorem V_le_sum {ι : Type} (l : List ι) (P : Orc Bool) (F : ι → Orc Bool)
    (h : ∀ O, pv O ind P ≤ lsum l fun i => pv O ind (F i)) : V P ≤ lsum l fun i => V (F i) := by
  obtain ⟨z, hz⟩ := pcov_some full_uY P
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun i => pcov_some full_uY (F i)
  obtain ⟨zs, hn, hm⟩ := exists_cover (z ++ l.flatMap f)
  have e : ∀ Q : Orc Bool, Br.PCov zs Q → V Q = (tabs uY (fun _ => 0) zs).E fun h => pv (over [] h) ind Q := fun Q c =>
    Br.run_pv full_uY _ hn ind Q c []
  rw [e P (pcov_mono (fun x hx => hm x (List.mem_append_left _ hx)) hz), lsum_congr fun i hi => e (F i)
    (pcov_mono (fun x hx => hm x (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, hx⟩))) (hf i)), ← E_lsum]
  exact E_mono _ fun O => h _
theorem V_le {P Q : Orc Bool} (h : ∀ O, pv O ind P ≤ pv O ind Q) : V P ≤ V Q := by
  have := V_le_sum [()] P (fun _ => Q) fun O => by rw [lsum_cons, lsum_nil, Rat.add_zero]; exact h O
  rwa [lsum_cons, lsum_nil, Rat.add_zero] at this
theorem V_le₃ {P A B C : Orc Bool} (h : ∀ O, pv O ind P ≤ pv O ind A + pv O ind B + pv O ind C) : V P ≤ V A + V B + V C := by
  have := V_le_sum [0, 1, 2] P (fun | 0 => A | 1 => B | _ => C) fun O => by
    have := h O
    simp only [lsum_cons, lsum_nil]
    grind
  simp only [lsum_cons, lsum_nil] at this
  generalize V P = p, V A = a, V B = b, V C = c at this ⊢
  grind

section pv
variable {X Z α β : Type} [DecidableEq X] (O : X → Z)
theorem pv_nonneg {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (P : Prog X Z α) : 0 ≤ pv O g P := by
  induction P with
  | ret x => exact hg x
  | ask x k ih => exact ih _
  | coin d k ih => exact E_nonneg _ ih
theorem pv_gives {P : Prog X Z α} {a : α} (h : Gives O P a) (g : α → Rat) : pv O g P = g a := by
  induction P with
  | ret x => cases h; rfl
  | ask x k ih => exact ih _ h
  | coin d k ih => exact h.elim
theorem pv_add (g g' : α → Rat) (P : Prog X Z α) : pv O (fun x => g x + g' x) P = pv O g P + pv O g' P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact (E_congr _ ih).trans (E_add ..)
theorem pv_lsum {ι : Type} (l : List ι) (g : ι → α → Rat) (P : Prog X Z α) :
    pv O (fun x => lsum l fun i => g i x) P = lsum l fun i => pv O (g i) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact (E_congr _ ih).trans (E_lsum ..)

theorem pv_zero (P : Prog X Z α) : pv O (fun _ => 0) P = 0 := by
  have := pv_mul O 0 (fun _ => 0) P
  simpa only [Rat.zero_mul] using this

variable {C R C' R' W W' τ F : Type}
/-- A game against a game with a wrapper around the adversary. Commands of cost 0 keep the relation, or lead to a state from which
the first game is lost. -/
theorem pv_via_le {st : W → C → Prog X Z (R × W)} {st' : W' → C' → Prog X Z (R' × W')} {impl : τ → C → Prog C' R' (R × τ)}
    (c : C → Nat) (Rel : W → τ → W' → Prop) (dead : W → Prop) (hd : ∀ w q, dead w → Rets (fun r => dead r.2) (st w q))
    (hs : ∀ w t w' q g g', c q = 0 → Rel w t w' → (∀ a u, dead u → g (a, u) ≤ 0) →
      (∀ a u s u', Rel u s u' → g (a, u) ≤ g' ((a, s), u')) → pv O g (st w q) ≤ pv O g' ((impl t q).via st' w'))
    {g : F × W → Rat} {g' : (F × τ) × W' → Rat} (hz : ∀ a w, dead w → g (a, w) ≤ 0)
    (hg : ∀ a w t w', Rel w t w' → g (a, w) ≤ g' ((a, t), w'))
    (A : Prog C R F) (hA : A.Budget c 0) {w t w'} (h : Rel w t w') : pv O g (A.via st w) ≤ pv O g' ((A.via impl t).via st' w') := by
  induction A generalizing w t w' with
  | ret x => exact hg x w t w' h
  | ask q k ih =>
    simp only [Prog.via, Quant.pvia_bind, pv_bind]
    refine hs w t w' q _ _ (Nat.le_zero.1 hA.1) h (fun a u hu => ?_) fun a u s u' r => ih a ((hA.2 a).mono (Nat.sub_le ..)) r
    exact Rat.le_trans (Quant.pv_rets (Rets.via hd (Cover.rets_true (k a)) hu) O _ (fun _ => 0) fun r hr => hz r.1 r.2 hr.2)
      (le_of_eq' (pv_zero O _))
  | coin d k ih => exact E_mono_supp fun b hb => ih b (hA b hb) h
end pv

theorem budget_zero {C R F : Type} (A : Prog C R F) : A.Budget (fun _ => 0) 0 := by
  induction A with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun b _ => ih b
theorem pvia_map {C R Q A α β τ : Type} (f : τ → C → Prog Q A (R × τ)) (T : Prog C R α) (g : α → β) (t : τ) :
    (T.map g).via f t = (T.via f t).map fun r => (g r.1, r.2) := Quant.pvia_bind ..
/-- Calls of the oracles pass through a game that answers them. -/
theorem lift_via {W α : Type} {st : W → Cmd → Orc (Ans × W)} (w : W) (hx : ∀ p, st w (.xof p) = .ask p fun y => .ret (.y y, w))
    (U : Orc α) : (lift U).via st w = U.map (·, w) := by
  induction U with
  | ret a => rfl
  | ask p k ih =>
    simp only [lift, Prog.via, hx, Prog.bind, Prog.map] at ih ⊢
    simp only [ih]
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem lift_budget {α : Type} {c : Cmd → Nat} {k n : Nat} (hc : ∀ p, c (.xof p) ≤ k) {U : Orc α} (h : U.Budget (fun _ => 1) n) :
    (lift U).Budget c (k * n) := by
  induction U generalizing n with
  | ret a => trivial
  | ask p f ih =>
    have a : 1 ≤ n := h.1
    have b := hc p
    have e : k * n = k * (n - 1) + k := by rw [← Nat.mul_succ]; congr 1; omega
    rw [lift]
    refine And.intro (by omega) fun x => ?_
    cases x with
    | y y => exact (ih y (n := n - 1) (h.2 y)).mono (by omega)
    | seen l => exact budget_fail _ _
  | coin d f ih => exact fun b hb => ih b (h b hb)
theorem lift_free {α : Type} {c : Cmd → Nat} (hc : ∀ p, c (.xof p) = 0) (U : Orc α) : (lift U).Budget c 0 := by
  induction U with
  | ret a => trivial
  | ask p f ih =>
    rw [lift]
    refine And.intro (Nat.le_of_eq (hc p)) fun x => ?_
    cases x with
    | y y => exact (ih y).mono (Nat.zero_le _)
    | seen l => exact budget_fail _ _
  | coin d f ih => exact fun b _ => ih b
end MlDsa.Signer.Join
