import SeedEngine.Specified.Statement.CipherSized
import SeedEngine.Specified.Proof.CipherBase
import SeedEngine.Keyed.Proof.PartsBase
import Common.Tools.OracleTable
/-! Labels with a mark that does not change, and a run that gives up after a clash of names. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open Keyed (every)
open scoped ENNReal

theorem up_self {ι : Type} {β : ι → Type} (f : (i : ι) → β i) (a : ι) (v : β a) : update f a v a = v := update_self ..
theorem up_ne {ι : Type} {β : ι → Type} {a b : ι} (h : a ≠ b) (f : (i : ι) → β i) (v : β b) : update f b v a = f a := update_of_ne h ..

theorem mean_two {β : Type} (p : PMF β) {f g h : β → ℝ≥0∞} (e : ∀ x ∈ p.support, f x ≤ g x + h x) : mean p f ≤ mean p g + mean p h :=
  mean_add p g h ▸ mean_mono p e

section Marks
variable {O L H α : Type} {RO : O → Type} {Y : L → Type}

/-- On each path a label comes with one mark only. The map f holds the marks so far. -/
def Stable : Prog (O ⊕ L × H) (Two RO fun l => Y l.1) α → (L → Option H) → Prop
  | .ret _, _ => True
  | .draw _ k, f => ∀ b, Stable (k b) f
  | .ask (.inl _) k, f => ∀ r, Stable (k r) f
  | .ask (.inr l) k, f => (∀ h, f l.1 = some h → h = l.2) ∧ ∀ r, Stable (k r) (update f l.1 (some l.2))

/-- Drops the mark. -/
def unmark : (c : O ⊕ L × H) → Prog (O ⊕ L) (Two RO Y) (Two RO (fun l : L × H => Y l.1) c)
  | .inl y => call (R := Two RO Y) (.inl y)
  | .inr l => call (R := Two RO Y) (.inr l.1)

theorem keeps_unmark (ν : (l : L) → PMF (Y l)) (D : Prog (O ⊕ L × H) (Two RO fun l => Y l.1) α) {f : L → Option H} (hD : Stable D f)
    (T : (l : L) → Option (Y l)) (T' : (l : L × H) → Option (Y l.1)) (h₁ : ∀ l h, f l = none → T l = none ∧ T' (l, h) = none)
    (h₂ : ∀ l h, f l = some h → T' (l, h) = T l) :
    Prod.fst <$> D.serve (keeps fun l : L × H => ν l.1) T' = Prod.fst <$> (D.via unmark).serve (keeps ν) T := by
  induction D using Prog.induction_do generalizing f T T' with
  | hp a => rfl
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, map_bind]
    exact congrArg _ (funext fun b => ih b (hD b) T T' h₁ h₂)
  | hc x k ih =>
    rcases x with y | ⟨l, h⟩
    · simp only [via_bind, via_call, unmark, serve_seq, serve_call, keeps, bind_map_left, map_bind]
      exact congrArg _ (funext fun r => ih r (hD r) T T' h₁ h₂)
    · have e : T' (l, h) = T l := by
        rcases c : f l with _ | h'
        · exact (h₁ l h c).2.trans (h₁ l h c).1.symm
        · obtain rfl : h' = h := hD.1 h' c
          exact h₂ l h' c
      simp only [via_bind, via_call, unmark, serve_seq, serve_call, keeps, e]
      rcases c : T l with _ | v
      · simp only [bind_map_left, map_bind]
        refine congrArg _ (funext fun v => ih v (hD.2 v) _ _ (fun l' h' a => ?_) fun l' h' a => ?_)
        · have n : l' ≠ l := by rintro rfl; simp at a
          rw [update_of_ne n] at a
          rw [update_of_ne n, up_ne (by simp [n])]
          exact h₁ l' h' a
        · by_cases n : l' = l
          · subst n
            obtain rfl : h = h' := by simpa using a
            rw [up_self, up_self]
          · rw [update_of_ne n] at a
            rw [update_of_ne n, up_ne (by simp [n])]
            exact h₂ l' h' a
      · simp only [pure_bind]
        refine ih v (hD.2 v) _ _ (fun l' h' a => ?_) fun l' h' a => ?_
        · have n : l' ≠ l := by rintro rfl; simp at a
          exact h₁ l' h' (by rwa [update_of_ne n] at a)
        · by_cases n : l' = l
          · subst n
            obtain rfl : h = h' := by simpa using a
            exact e
          · exact h₂ l' h' (by rwa [update_of_ne n] at a)

theorem still {σ : Type} {h : (x : O) → σ → PMF (RO x × σ)} {p : Prog O RO α} (hp : p.Calls (fun _ => true) 0) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, r.2 = s := by
  induction p with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) r hb
  | ask x k ih => exact absurd hp.1 (by simp)
end Marks

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (X : E.Profile) (L : Form S P) {α : Type}

omit [E.Chosen] in
theorem clash_stays (p : Prog Y.Raw Y.Ans α) {T : Y.Table} (h : T.Clash) : ∀ r ∈ (lawWith (ro Y.law) p T).support, Hashing.Table.Clash r.2 := by
  refine lawWith_inv (Inv := Hashing.Table.Clash) (fun z T ⟨x, x', n, ne, a, b⟩ r hr => ⟨x, x', n, ne, ?_, ?_⟩) p h
  all_goals
    obtain ⟨e, k⟩ := mem_ro Y.law hr
    rw [e]
  · by_cases c : Sum.inl x = z
    · subst c; rw [up_self, k n a]
    · rwa [up_ne c]
  · by_cases c : Sum.inl x' = z
    · subst c; rw [up_self, k n b]
    · rwa [up_ne c]

omit [E.Chosen] in
theorem clash_rare {p : Prog Y.Raw Y.Ans α} {h : ℕ} (hp : p.Calls (fun _ => true) h) :
    mean (lawWith (ro Y.law) p fun _ => none) (fun r => ind (Hashing.Table.Clash r.2)) ≤ h ^ 2 / Fintype.card E.Dg := by
  let f : (z : Y.Raw) → Y.Ans z → E.Dg ⊕ Y.Other := fun | .inl _, v => .inl v | .inr z, _ => .inr z
  have := ro_birthday Y.law f (γ := (Fintype.card E.Dg : ℝ≥0∞)⁻¹) (fun x z w ne => ?_) p (s₀ := 0) hp.law (fun _ => none)
    (by simp [Tab.size, Tab.dom])
  · refine (mean_mono _ fun r _ => ind_mono fun ⟨x, x', n, ne, a, b⟩ => ⟨.inl x, .inl x', n, n, by simpa using ne, a, b, rfl⟩).trans
      (this.trans (le_of_eq ?_))
    rw [ind_neg (by simp)]
    simp [div_eq_mul_inv, sq, mul_assoc]
  · rcases x with x | x <;> rcases z with z | z
    · exact ((mean_congr _ fun v _ => ind_congr Sum.inl.inj_iff).trans ((mean_ind_eq _ _).trans (unif_apply _))).le
    all_goals refine (mean_le _ fun v _ => (ind_neg ?_).le).trans zero_le
    exacts [nofun, nofun, fun e => ne (congrArg _ (Sum.inr.inj e))]

/-- The run with the table and the marks is the plain run until two inputs have one name. -/
theorem sizing_until (ν : (b : L.π.B) → PMF (L.π.Z b)) (D : Solving S P α) (T : Y.Table) (t : (b : L.π.B) → Option (L.π.Z b))
    {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    let a := lawWith (ro Y.law) ((D.via L.π.asking).serve (keeps ν) t) T
    let b := lawWith (ro Y.law) (((D.serve (L.sizing X) T).via unmark).serve (keeps ν) t) T
    mean a (fun r => φ r.1.1) ≤ mean b (fun r => φ r.1.1.1) + mean a (fun r => ind (Hashing.Table.Clash r.2)) ∧
      mean b (fun r => φ r.1.1.1) ≤ mean a (fun r => φ r.1.1) + mean a fun r => ind (Hashing.Table.Clash r.2) := by
  induction D using Prog.induction_do generalizing T t with
  | hp a =>
    simp only [via_pure, serve_pure, mean_lawWith_pure]
    exact ⟨le_self_add, le_self_add⟩
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
    exact ⟨mean_two _ fun b _ => (ih b T t).1, mean_two _ fun b _ => (ih b T t).2⟩
  | hc x k ih =>
    rcases x with y | z
    · rcases c : T y with _ | v
      · simp only [via_bind, via_call, Keyed.Parts.asking, serve_seq, serve_call, Form.sizing, noting, c, via_map, unmark, serve_map, keeps, bind_map_left,
          mean_lawWith_call_seq, ro_none Y.law c, mean_map]
        exact ⟨mean_two _ fun v _ => (ih v _ t).1, mean_two _ fun v _ => (ih v _ t).2⟩
      · simp only [via_bind, via_call, Keyed.Parts.asking, serve_seq, serve_call, Form.sizing, noting, c, pure_bind, keeps, bind_map_left,
          mean_lawWith_call_seq, ro_some Y.law c, mean_pure]
        exact ih v T t
    · by_cases c : T.Clash
      · intro a b
        have one : mean a (fun r => ind (Hashing.Table.Clash r.2)) = 1 :=
          (mean_congr _ fun r hr => ind_pos (clash_stays _ c r hr)).trans (mean_const _ _)
        rw [one]
        exact ⟨(mean_le_one _ fun _ => hφ _).trans le_add_self, (mean_le_one _ fun _ => hφ _).trans le_add_self⟩
      · have none' : ((every (L.π.count z) fun i => call (R := Two Y.Ans L.π.Z) (.inr (L.π.part z i))).serve (keeps ν) t).Calls
            (fun _ => true) 0 := by
          refine Prog.Calls.serve (k := 1) (o := Sum.isLeft) (m := 0) (fun x s => ?_)
            ((Keyed.Proof.calls_every (a := 0) _ fun i => Prog.Calls.call_zero rfl _).mono (by simp)) t
          rcases x with y | b
          · exact (Prog.Calls.call_one _).map
          · simp only [keeps]
            split
            · trivial
            · exact (Prog.Calls.sample _ _).map
        simp only [via_bind, via_call, Keyed.Parts.asking, serve_seq, serve_call, Form.sizing, if_neg c, via_map, Keyed.Proof.via_every, unmark,
          serve_map, bind_map_left, mean_lawWith_seq]
        exact ⟨mean_two _ fun r hr => by rw [still none' T r hr]; exact (ih _ T _).1,
          mean_two _ fun r hr => by rw [still none' T r hr]; exact (ih _ T _).2⟩

end SeedEngine.Specified.Proof
