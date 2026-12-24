import Model.Ideal
import Model.Fun
namespace E2E.PE
open MM Skel Skel.Dist Classical

theorem lsum_ind {α : Type} (l : List α) (p : α → Prop) :
    Skel.lsum l (fun a => ind (decide (p a))) = (l.countP fun a => decide (p a) : Nat) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Skel.lsum_cons, ih, List.countP_cons]
    by_cases h : p a <;> simp [h, Rat.add_comm]
theorem unifT_E {α : Type} [FinT α] (g : α → Rat) : (unifT α).E g = Skel.lsum (univ α) g / (card α : Nat) := by
  unfold unifT card; rw [E_unif]; grind
theorem unifT_Pr {α : Type} [FinT α] (p : α → Prop) : (unifT α).Pr (fun a => decide (p a)) = (cnt p : Nat) / (card α : Nat) := by
  unfold Pr; rw [unifT_E, lsum_ind]; rfl
theorem unifT_mass (α : Type) [FinT α] [h : Nonempty α] : (unifT α).mass = 1 :=
  mass_unif fun e => by obtain ⟨a⟩ := h; have := mem_univ a; rw [e] at this; cases this
theorem pr_of_prLe {α : Type} [FinT α] [Nonempty α] {p : α → Prop} {a b : Nat} (hb : 0 < b) (h : PrLe p a b) :
    (unifT α).Pr (fun x => decide (p x)) ≤ (a : Rat) / b := by
  rw [unifT_Pr]
  have hc : (0 : Rat) < (card α : Nat) := by exact_mod_cast card_pos
  have hb' : (0 : Rat) < (b : Nat) := by exact_mod_cast hb
  have h' : ((cnt p : Nat) : Rat) * b ≤ a * (card α : Nat) := by exact_mod_cast h
  have k := Rat.mul_le_mul_of_nonneg_right h' (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hc)) (inv_nonneg' (Rat.le_of_lt hb')))
  have c0 : ((card α : Nat) : Rat) ≠ 0 := by grind
  have b0 : ((b : Nat) : Rat) ≠ 0 := by grind
  have e1 : ((cnt p : Nat) : Rat) * b * (((card α : Nat) : Rat)⁻¹ * (b : Rat)⁻¹) = (cnt p : Nat) / (card α : Nat) := by grind
  have e2 : (a : Rat) * (card α : Nat) * (((card α : Nat) : Rat)⁻¹ * (b : Rat)⁻¹) = a / b := by grind
  rwa [e1, e2] at k
theorem pr_le_of_inj {α : Type} [FinT α] {p q : α → Prop} (f : α → α) (hpq : ∀ a, p a → q (f a))
    (hf : ∀ a b, p a → p b → f a = f b → a = b) :
    (unifT α).Pr (fun x => decide (p x)) ≤ (unifT α).Pr fun x => decide (q x) := by
  rw [unifT_Pr, unifT_Pr, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast cnt_le_of_inj f hpq hf) (inv_nonneg' (by exact_mod_cast Nat.zero_le _))
theorem lsum_pairs {α β : Type} (l : List α) (m : List β) (g : α × β → Rat) :
    Skel.lsum (pairs l m) g = Skel.lsum l fun a => Skel.lsum m fun b => g (a, b) := by
  unfold pairs; rw [Skel.lsum_flatMap]; exact Skel.lsum_congr fun a _ => Skel.lsum_map _ _ _
theorem unifT_prod {α β : Type} [FinT α] [FinT β] (g : α × β → Rat) :
    (unifT (α × β)).E g = (unifT α).E fun a => (unifT β).E fun b => g (a, b) := by
  simp only [unifT_E, card_prod, Rat.div_def]
  rw [show univ (α × β) = pairs (univ α) (univ β) from rfl, lsum_pairs, Skel.lsum_mul_right, Rat.natCast_mul, Rat.inv_mul_rev]
  grind

structure PMach (Ω σ Q A : Type) where
  s0 : σ
  step : Ω → σ → Q → Option (A × σ)
structure Mach (Ω σ Q A : Type) where
  s0 : σ
  step : Ω → σ → Q → A × σ
variable {Ω Ω' σ σ' Q A α : Type}

namespace PMach
variable (M : PMach Ω σ Q A)
def stepD : Step (Ω × σ) Q A := fun s q => match M.step s.1 s.2 q with
  | some r => .pure (r.1, (s.1, r.2)) | none => .zero
noncomputable def sys [FinT Ω] : Sys Q A := ⟨Ω × σ, (unifT Ω).map fun ω => (ω, M.s0), M.stepD⟩
noncomputable def at' (ω : Ω) : Hist Q A → Option σ
  | [] => some M.s0
  | x :: h => (at' ω h).bind fun s => (M.step ω s x.1).bind fun r => if r.1 = x.2 then some r.2 else none
def Agrees (ω : Ω) (h : Hist Q A) : Prop := (M.at' ω h).isSome
noncomputable def val (g : α → Rat) (T : Prog Q A α) (h : Hist Q A) (ω : Ω) : Rat :=
  match M.at' ω h with | some s => (T.run M.stepD (ω, s)).E (fun r => g r.1) | none => 0
theorem val_nonneg {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (T : Prog Q A α) (h ω) : 0 ≤ M.val g T h ω := by
  unfold val; split
  · exact E_nonneg _ fun _ => hg _
  · exact Rat.le_refl
theorem val_ret (g : α → Rat) (x : α) (h ω) : M.val g (.ret x) h ω = g x * ind (decide (M.Agrees ω h)) := by
  unfold val Agrees; cases M.at' ω h <;> simp [Prog.run]
theorem val_coin (g : α → Rat) {β : Type} (d : Dist β) (k : β → Prog Q A α) (h ω) :
    M.val g (.coin d k) h ω = d.E fun b => M.val g (k b) h ω := by
  unfold val; cases M.at' ω h <;> simp [Prog.run, E_zero]
noncomputable def ans (ω : Ω) (h : Hist Q A) (q : Q) : Option A := (M.at' ω h).bind fun s => (M.step ω s q).map (·.1)
theorem val_ask (g : α → Rat) (q : Q) (k : A → Prog Q A α) (h ω) {U : List A} (hn : U.Nodup)
    (hU : ∀ a, M.ans ω h q = some a → a ∈ U) :
    M.val g (.ask q k) h ω = Skel.lsum U fun a => M.val g (k a) ((q, a) :: h) ω := by
  unfold ans at hU
  unfold val; simp only [at']
  cases e : M.at' ω h with
  | none => simp [Skel.lsum_zero]
  | some s =>
    simp only [e, Option.bind_some, Prog.run, E_bind, stepD] at hU ⊢
    cases e2 : M.step ω s q with
    | none => simp [Skel.lsum_zero]
    | some r =>
      simp only [e2, Option.bind_some, E_pure, Option.map_some, Option.some.injEq, forall_eq'] at hU ⊢
      rw [← lsum_ite_eq hn hU fun a => ((k a).run M.stepD (ω, r.2)).E fun r => g r.1]
      exact Skel.lsum_congr fun a _ => by by_cases c : r.1 = a <;> simp [c]
theorem out_eq [FinT Ω] (g : α → Rat) (T : Prog Q A α) : (T.out M.sys).E g = (unifT Ω).E (M.val g T []) := by
  simp only [Prog.out, sys, E_map, E_bind]; rfl
theorem exists_ans [FinT Ω] (h : Hist Q A) (q : Q) : ∃ U : List A, ∀ ω a, M.ans ω h q = some a → a ∈ U :=
  ⟨(univ Ω).filterMap fun ω => M.ans ω h q, fun ω _ e => List.mem_filterMap.2 ⟨ω, mem_univ ω, e⟩⟩

theorem dom_of_pr [FinT Ω] [FinT Ω'] (M : PMach Ω σ Q A) (M' : PMach Ω' σ' Q A)
    (H : ∀ h, (unifT Ω).Pr (fun ω => decide (M.Agrees ω h)) ≤ (unifT Ω').Pr fun ω => decide (M'.Agrees ω h)) :
    SysDom 1 M.sys M'.sys := by
  intro α T g hg
  rw [Rat.one_mul, out_eq, out_eq]
  generalize ([] : Hist Q A) = h
  induction T generalizing h with
  | ret x =>
    simp only [funext (M.val_ret g x h), funext (M'.val_ret g x h), E_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (H h) (hg x)
  | coin d k ih =>
    simp only [funext (M.val_coin g d k h), funext (M'.val_coin g d k h)]
    rw [E_comm, E_comm (unifT Ω')]
    exact E_mono _ fun b => ih b h
  | ask q k ih =>
    obtain ⟨U, h1⟩ := M.exists_ans h q
    obtain ⟨U', h2⟩ := M'.exists_ans h q
    obtain ⟨V, hn, hV⟩ := exists_cover (U ++ U')
    rw [E_congr _ fun ω => M.val_ask g q k h ω hn fun a e => hV a (List.mem_append_left _ (h1 ω a e)),
      E_congr _ fun ω => M'.val_ask g q k h ω hn fun a e => hV a (List.mem_append_right _ (h2 ω a e)), E_lsum, E_lsum]
    exact Skel.lsum_le fun a _ => ih a _
theorem dom_of_inj [FinT Ω] (M : PMach Ω σ Q A) (M' : PMach Ω σ' Q A)
    (H : ∀ h, ∃ f : Ω → Ω, (∀ ω, M.Agrees ω h → M'.Agrees (f ω) h) ∧
      ∀ a b, M.Agrees a h → M.Agrees b h → f a = f b → a = b) : SysDom 1 M.sys M'.sys :=
  dom_of_pr M M' fun h => let ⟨f, h1, h2⟩ := H h; pr_le_of_inj f h1 h2
def ignore (Φ : Type) : PMach (Ω × Φ) σ Q A := ⟨M.s0, fun ω => M.step ω.1⟩
theorem at'_ignore {Φ : Type} (ω : Ω × Φ) (h : Hist Q A) : (M.ignore Φ).at' ω h = M.at' ω.1 h := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [at', ih]; rfl
theorem dom_ignore [FinT Ω] (Φ : Type) [FinT Φ] [Nonempty Φ] : SysDom 1 M.sys (M.ignore Φ).sys :=
  dom_of_pr _ _ fun h => by
    unfold Pr Agrees; rw [unifT_prod]
    exact E_mono _ fun ω => by simp only [at'_ignore]; rw [E_const, unifT_mass, Rat.one_mul]; exact le_of_eq' (by congr)
end PMach

theorem SysDom.close {P S : Sys Q A} (h : SysDom 1 P S) : SysClose 0 P S := fun α T g hg => by
  have := h α T g fun x => (hg x).1
  rw [Rat.add_zero]; rwa [Rat.one_mul] at this
theorem SysClose.trans' {δ δ' : Rat} {P S U : Sys Q A} (h : SysClose δ P S) (h' : SysClose δ' S U) :
    SysClose (δ + δ') P U := fun α T => (h α T).trans (h' α T)

end E2E.PE
