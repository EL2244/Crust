import Adaptive.Records.Statement.Signing
import Common.Tools.Law
/-! # The step to logged signatures -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Scheme
open scoped ENNReal
variable {G β : Type} {RG : G → Type} {Γ : Scheme} {n : ℕ} {E : Env G RG}
abbrev Over (RG : G → Type) (Γ : Scheme) (n : ℕ) := Prog (G ⊕ Γ.Call n) (Two RG (Call.Reply Γ n))

def Hit (j : Fin n) (b : Γ.Book n) : G ⊕ Γ.Call n → Prop
  | .inr (.check i m t) => i = j ∧ b.Forged j m t
  | _ => False
/-- The chance that the logged run meets a forgery under the key of j. -/
def meets (E : Env G RG) (j : Fin n) : Over RG Γ n β → Γ.Book n × E.σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw l k, u => mean l fun b => meets E j (k b) u
  | .ask x k, u => if Hit j u.1 x then 1 else mean ((Γ.beside n True E).answer x u) fun r => meets E j (k r.1) r.2
theorem plain_le (p : Over RG Γ n Prop) (u : Γ.Book n × E.σ) :
    mean (lawWith (Γ.beside n False E).answer p u) (fun r => ind r.1) ≤
      mean (lawWith (Γ.beside n True E).answer p u) (fun r => ind r.1) + ∑ j, meets E j p u := by
  induction p generalizing u with
  | ret a => exact le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind, meets]
    rw [← mean_sum, ← mean_add]; exact mean_mono _ fun b _ => ih b u
  | ask x k ih =>
    by_cases h : ∃ j, Hit j u.1 x
    · obtain ⟨j, h⟩ := h
      refine (mean_ind_le_one ..).trans (le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))))
      rw [meets, if_pos h]
    · have e : (Γ.beside n False E).answer x u = (Γ.beside n True E).answer x u := by
        rcases x with y | _ | _ | ⟨i, m, t⟩ | _ <;> try rfl
        have : ¬ u.1.Forged i m t := fun f => h ⟨i, rfl, f⟩
        simp only [beside, serve, serveBy, this, and_false]
      simp only [lawWith, meets, if_neg (fun a => h ⟨_, a⟩), e]
      refine (mean_bind ..).trans_le (le_trans ?_ (add_le_add_left (mean_bind ..).ge _))
      rw [← mean_sum, ← mean_add]; exact mean_mono _ fun r _ => ih r.1 r.2
theorem meets_shown (j : Fin n) (p : Over RG Γ n β) (u : Γ.Book n × E.σ) (h : j ∈ u.1.shown) : meets E j p u = 0 := by
  induction p generalizing u with
  | ret a => rfl
  | draw l k ih => exact (mean_congr _ fun b _ => ih b u h).trans (mean_const ..)
  | ask x k ih =>
    rw [meets, if_neg (by rcases x with y | _ | _ | _ | _ <;> first | exact id | exact fun a => a.2.2.1 h)]
    refine (mean_congr _ fun r m => ih r.1 r.2 ?_).trans (mean_const ..)
    rcases x with y | x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h
    · obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      rcases x with _ | _ | _ | _
      · rw [mem_lawWith_pure.1 m']; exact h
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m'; exact h
      · rw [mem_lawWith_pure.1 m']; exact h
      · rw [mem_lawWith_pure.1 m']; exact .inr h

abbrev Log (Γ : Scheme) := List (Bytes × Option Γ.Sig)
/-- The forger's host above the signing oracle. -/
abbrev above (E : Env G RG) (j : Fin n) (sk : Γ.SK) := under (under E.answer ((Γ.scheme RG).oracle sk)) (planted (RG := RG) j)
def Won (vk : Γ.PK) (u : (Γ.Book n × Option (Bytes × Γ.Sig)) × Log Γ × E.σ) : Prop :=
  ∃ y, u.1.2 = some y ∧ Γ.checks vk y.1 y.2 ∧ y.1 ∉ u.2.1.map Prod.fst
theorem won_stays (j : Fin n) (vk sk) (p : Over RG Γ n β) (u) (h : Won (E := E) vk u) :
    ∀ r ∈ (lawWith (above E j sk) p u).support, Won vk r.2 := by
  refine lawWith_inv (fun x u h r m => ?_) p h
  obtain ⟨⟨b, o⟩, log, e⟩ := u
  obtain ⟨y, rfl, w⟩ := h
  obtain ⟨z, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases x with x | x
  · obtain ⟨z, m₁, rfl⟩ := mem_lawWith_map.1 m'
    rw [lawWith_call] at m₁
    obtain ⟨z, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 m₂
    exact ⟨y, rfl, w⟩
  · obtain ⟨z, m₁, rfl⟩ := mem_lawWith_map.1 m'
    refine ⟨y, rfl, w.1, ?_⟩
    have : z.2.1 = log := by
      rcases x with _ | ⟨i, t⟩ | _ | _
      case sign =>
        obtain ⟨z, m₂, rfl⟩ := mem_lawWith_map.1 m₁
        simp only [Option.isSome_some, if_true] at m₂
        split at m₂
        · rw [(mem_lawWith_sample.1 m₂).2]
        · rw [mem_lawWith_pure.1 m₂]
      all_goals rw [mem_lawWith_pure.1 m₁]
    rw [this]; exact w.2
theorem meets_le (j : Fin n) (k : Γ.PK × Γ.SK) (sk : Γ.SK) (p : Over RG Γ n β) (b : Γ.Book n) (e : E.σ) (log : Log Γ)
    (hk : b.key j = k) (hl : ∀ m ∈ log.map Prod.fst, (j, m) ∈ b.signed) :
    meets E j p (b, e) ≤ mean (lawWith (above E j k.2) p (({ b with key := update b.key j (k.1, sk) }, none), log, e))
      fun r => ind (Won k.1 r.2) := by
  induction p generalizing b e log with
  | ret a => exact zero_le
  | draw l f ih => exact (mean_mono _ fun a _ => ih a b e log hk hl).trans (mean_bind ..).ge
  | ask x f ih =>
    have pk (i) : (update b.key j (k.1, sk) i).1 = (b.key i).1 := by
      by_cases h : i = j
      · subst h; rw [update_self, hk]
      · rw [update_of_ne h]
    have forged (i m t) : Book.Forged { b with key := update b.key j (k.1, sk) } i m t ↔ b.Forged i m t := by
      simp only [Book.Forged, pk]
    simp only [meets, lawWith, mean_bind, above, under, mean_map]
    rcases x with y | _ | ⟨i, m⟩ | ⟨i, m, t⟩ | i
    · simp only [Hit, if_false, beside, planted, mean_map, mean_lawWith_map, lawWith_call, under, SigScheme.oracle]
      refine mean_mono _ fun r _ => ?_; exact ih r.1 b r.2 log hk hl
    · simp only [Hit, if_false, beside, planted, Book.spot, serve, serveBy, mean_map, mean_lawWith_map, mean_lawWith_pure, pk]
      exact ih _ b e log hk hl
    · simp only [Hit, if_false, beside, planted, Book.spot, serve, serveBy, mean_map, mean_lawWith_map, mean_lawWith_sample]
      by_cases h : i = j
      · subst h
        simp only [ne_eq, not_true, if_false, Option.isSome_none, Bool.false_eq_true, lawWith_call, under, SigScheme.oracle, mean_map,
          mean_lawWith_map, scheme, mean_lawWith_sample, hk]
        exact mean_mono _ fun s _ => ih s { b with signed := (i, m) :: b.signed } e _ hk fun m' a =>
          (List.mem_cons.1 a).elim (fun a => a ▸ List.mem_cons_self) fun a => List.mem_cons_of_mem _ (hl m' a)
      · simp only [if_pos h, ne_eq, mean_lawWith_sample, update_of_ne h]
        exact mean_mono _ fun s _ => ih s { b with signed := (i, m) :: b.signed } e log hk fun m' a => List.mem_cons_of_mem _ (hl m' a)
    · simp only [Hit, beside, planted, Book.spot, serve, serveBy, mean_map, mean_lawWith_map, mean_lawWith_pure, pk, forged]
      split
      · next h =>
        exact le_mean _ fun r a => (ind_pos (won_stays j k.1 k.2 _ _ ⟨(m, t), rfl, hk ▸ h.2.1, fun a => h.2.2.2 (hl m a)⟩ r a)).ge
      · exact ih _ b e log hk hl
    · simp only [Hit, if_false, beside, planted, Book.spot, serve, serveBy, mean_map, mean_lawWith_map, mean_lawWith_pure]
      by_cases h : i = j
      · subst h; exact (meets_shown i _ _ (Set.mem_insert ..)).trans_le zero_le
      · rw [update_of_ne h]; exact ih _ { b with shown := insert i b.shown } e log hk hl
theorem logged : Logged := by
  intro G RG Γ n E
  refine ⟨fun B => ?_, fun a j x s hx => ?_⟩
  · have one (j : Fin n) : mean (Γ.beside n True E).start (meets E j B) ≤ .ofReal ((Γ.scheme RG).euf E (forger B j)) := by
      rw [SigScheme.euf, Env.ofReal_pr, Env.law_true]
      simp only [beside, start, mean_bind, mean_map, scheme, forger, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_serve,
        mean_lawWith_pure, PMF.monad_map_eq_map]
      rw [mean_comm]
      refine mean_mono _ fun e _ => ?_
      rw [mean_each_update _ j]
      refine mean_mono _ fun k _ => mean_mono _ fun v _ => ?_
      refine (meets_le j k (v j).2 B ⟨update v j k, [], ∅⟩ e [] (update_self ..) (by simp)).trans ?_
      simp only [update_idem]
      refine mean_mono _ fun r _ => ind_mono ?_
      rintro ⟨y, a, w⟩; simpa [a] using w
    have key : (Γ.beside n False E).law B True ≤ (Γ.beside n True E).law B True + .ofReal (∑ j, (Γ.scheme RG).euf E (forger B j)) := by
      rw [Env.law_true, Env.law_true, ENNReal.ofReal_sum_of_nonneg (f := fun j => (Γ.scheme RG).euf E (forger B j)) fun j _ => Env.pr_nonneg ..]
      refine (mean_mono _ fun u _ => plain_le B u).trans ?_
      exact (mean_add ..).trans_le (add_le_add le_rfl ((mean_sum ..).trans_le (Finset.sum_le_sum fun j _ => one j)))
    exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (Finset.sum_nonneg fun j _ => Env.pr_nonneg ..) key
  · rcases x with y | x
    · exact ⟨call (Sum.inl y), ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩
    · cases hx
end Adaptive.Records
