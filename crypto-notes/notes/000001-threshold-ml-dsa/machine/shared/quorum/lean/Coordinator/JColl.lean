import Coordinator.JRun
import Moulin.PtCollA
import Moulin.JBlocks
/-! The chance that answers start alike. -/
namespace Threshold.Moulin.Out
open Skel Skel.Dist Skel.Prog E2E E2E.RO Fields MM Classical
attribute [local irreducible] unifT

def Twin (l : List (Pt × Big)) : Prop := ∃ x ∈ l, x.2.take 32 = List.replicate 32 0 ∨ ∃ y ∈ l, x.1 ≠ y.1 ∧ Alike x.2 y.2
theorem Twin.mono {l l' : List (Pt × Big)} (h : Twin l) (s : l ⊆ l') : Twin l' :=
  let ⟨x, a, b⟩ := h; ⟨x, s a, b.imp_right fun ⟨y, c, d⟩ => ⟨y, s c, d⟩⟩
/-- The program asks the points of G and tells whether they clash. -/
noncomputable def probe {α : Type} : PP α → List (Pt × Big) → PP Bool
  | .ask x k, l => .ask x fun b => probe (k b) ((x, b) :: l)
  | _, l => .ret (decide (Twin l))
theorem probe_all {α : Type} (Ω : Pt → Big) (G : PP α) (l : List Pt) :
    Gives Ω (probe G (l.map fun x => (x, Ω x))) (decide (Clash Ω (l ++ asks Ω G))) := by
  have e : ∀ l : List Pt, decide (Clash Ω (l ++ [])) = decide (Twin (l.map fun x => (x, Ω x))) := fun l => by
    refine decide_eq_decide.2 ?_
    simp only [Clash, Twin, List.append_nil, List.mem_map]; grind
  induction G generalizing l with
  | ret a => exact e l
  | coin d k ih => exact e l
  | ask x k ih =>
    have := ih (Ω x) (x :: l)
    rwa [show decide (Clash Ω (x :: l ++ asks Ω (k (Ω x)))) = decide (Clash Ω (l ++ asks Ω (.ask x k))) from decide_eq_decide.2
      ⟨fun c => c.mono (by simp [asks]), fun c => c.mono (by simp [asks])⟩] at this
theorem probe_gives {α : Type} (Ω : Pt → Big) (G : PP α) : Gives Ω (probe G []) (decide (Clash Ω (asks Ω G))) := probe_all Ω G []
theorem probe_budget {α : Type} {G : PP α} {n : Nat} (h : G.Budget (fun _ => 1) n) (l) : (probe G l).Budget (fun _ => 1) n := by
  induction G generalizing l n with
  | ret a => trivial
  | coin d k ih => trivial
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b) _⟩
theorem look_mem {τ : Table Pt Big} {x : Pt} {b : Big} (h : look τ x = some b) : (x, b) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨y, a⟩ := e
    rw [look] at h
    split at h
    · next e => subst e; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem probe_twin {α : Type} {u : List Big} (G : PP α) (l : List (Pt × Big)) (τ : Table Pt Big) (s : l ⊆ τ) :
    ((probe G l).run (lazy u) τ).E (fun r => ind r.1) ≤ ((probe G l).run (lazy u) τ).E fun r => SB.I (Twin r.2) := by
  have e : ∀ l τ : List (Pt × Big), l ⊆ τ → ind (decide (Twin l)) ≤ SB.I (Twin τ) := fun l τ s => by
    by_cases c : Twin l
    · rw [SB.I_pos (c.mono s)]; exact ind_le_one _
    · rw [decide_eq_false c]; exact SB.I_nonneg _
  induction G generalizing l τ with
  | ret a => simp only [probe, run, E_pure]; exact e l τ s
  | coin d k ih => simp only [probe, run, E_pure]; exact e l τ s
  | ask x k ih =>
    simp only [probe, run, E_bind]
    cases hx : look τ x with
    | some a => rw [E_lazy_some hx, E_lazy_some hx]; exact ih a _ _ (List.cons_subset.2 ⟨look_mem hx, s⟩)
    | none => rw [E_lazy_none hx, E_lazy_none hx]; exact E_mono _ fun a => ih a _ _ (List.cons_subset_cons _ s)

theorem tip_point (z : List Nat) : SB.P (unifT Big) (fun b => tip b = z) ≤ 1 / 2 ^ 512 := by
  let pos : Fin 16 → Fin (2 ^ 22) := fun i => ⟨269884 + i.val, by omega⟩
  have inj : ∀ i j, pos i = pos j → i = j := fun i j e => Fin.ext (by have := congrArg Fin.val e; simp only [pos] at this; omega)
  by_cases h : ∃ a : Big, tip a = z
  case neg => rw [SB.P_false _ fun y e => h ⟨y, e⟩]; exact SB.w_nonneg _
  obtain ⟨a, rfl⟩ := h
  refine Rat.le_trans (SB.P_mono _ (q := fun b : Big => b.2.1 ∘ pos = a.2.1 ∘ pos) fun b e => funext fun i => ?_) ?_
  · have := congrArg (·[i.val]?) e
    have l : 269884 + i.val < 2 ^ 22 := by omega
    simp only [tip, tab, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.some.injEq, bigP, dif_pos l] at this
    exact Fin.ext this
  have g : ∀ (b : Big) (z : Fin 16 → FP), (Blk.fput pos b.2.1 z) ∘ pos = z := fun b z => Blk.fput_get inj _ _
  unfold SB.P
  rw [Blk.resample (fun b : Big => b.2.1 ∘ pos) (fun b z => (b.1, Blk.fput pos b.2.1 z, b.2.2))
    (fun b z => Prod.ext rfl (Prod.ext (Blk.fput_put ..) rfl)) g]
  simp only [g]
  rw [PF.E_one SB.big_mass]
  have := PF.Pr_unifT (α := Fin 16 → FP) (fun y => y = a.2.1 ∘ pos)
  rw [cnt_eq_one, card_fun, card_fin, show card FP = P from card_Zp P] at this
  rw [E_congr _ fun y => @SB.I_eq (y = a.2.1 ∘ pos) (propDecidable _)]
  exact Rat.le_trans (le_of_eq' this) (by decide +kernel)
theorem twin_sum {x y z m w v : Rat} (hw : 0 ≤ w) (a : x ≤ y + z) (b : y ≤ v) (c : z ≤ m * (w + w)) : x ≤ (2 * m + 1) * w + v := by grind
def Fresh (τ : Table Pt Big) (a : Big) : Prop := a.take 32 = List.replicate 32 0 ∨ ∃ y ∈ τ, Alike a y.2
theorem fresh_le (τ : Table Pt Big) : SB.P (unifT Big) (Fresh τ) ≤ (2 * τ.length + 1) * (1 / 2 ^ 512) + 1 / 2 ^ 256 := by
  have a := SB.P_or (unifT Big) (fun a => a.take 32 = List.replicate 32 0) fun a => ∃ y ∈ τ, Alike a y.2
  have b := SB.P_exists (unifT Big) τ (fun y a => Alike a y.2) (w := 1 / 2 ^ 512 + 1 / 2 ^ 512) fun y _ =>
    Rat.le_trans (SB.P_or _ _ _) (Rat.le_trans (Rat.add_le_add_right.2 (SB.take_point 64 (by decide) _)) (Rat.add_le_add_left.2 (tip_point _)))
  have c : SB.P (unifT Big) (fun a => a.take 32 = List.replicate 32 0) ≤ 1 / 2 ^ 256 := SB.take_point 32 (by decide) _
  exact twin_sum (SB.w_nonneg 512) a c b
theorem twin_new (τ : Table Pt Big) (x : Pt) (a : Big) : SB.I (Twin ((x, a) :: τ)) ≤ SB.I (Twin τ) + SB.I (Fresh τ a) := by
  by_cases c : Twin ((x, a) :: τ)
  case neg => rw [SB.I_neg c]; exact Rat.add_nonneg (SB.I_nonneg _) (SB.I_nonneg _)
  have : Twin τ ∨ Fresh τ a := by
    obtain ⟨y, m, h⟩ := c
    rcases List.mem_cons.1 m with rfl | m
    · refine .inr (h.imp_right fun ⟨z, n, e, f⟩ => ⟨z, (List.mem_cons.1 n).resolve_left fun g => e (by rw [g]), f⟩)
    · rcases h with h | ⟨z, n, e, f⟩
      · exact .inl ⟨y, m, .inl h⟩
      · rcases List.mem_cons.1 n with rfl | n
        · exact .inr (.inr ⟨y, m, f.imp Eq.symm Eq.symm⟩)
        · exact .inl ⟨y, m, .inr ⟨z, n, e, f⟩⟩
  rw [SB.I_pos c]
  rcases this with d | d <;> rw [SB.I_pos d]
  · exact le_add_nn (SB.I_nonneg _)
  · exact le_add_nn' (SB.I_nonneg _)
theorem twin_old {w v m n x y : Rat} (hw : 0 ≤ w) (hv : 0 ≤ v) (hn : 0 ≤ n) (hm : 0 ≤ m) (h : x ≤ y + ((2 * n * m + n * n) * w + n * v)) :
    x ≤ y + ((2 * (n + 1) * m + (n + 1) * (n + 1)) * w + (n + 1) * v) := by
  have a := Rat.mul_nonneg hn hw
  have b := Rat.mul_nonneg hm hw
  grind
theorem twin_add {w v m n x y p : Rat} (hp : p ≤ (2 * m + 1) * w + v) (h : x ≤ y + ((2 * n * (m + 1) + n * n) * w + n * v) + p) :
    x ≤ y + ((2 * (n + 1) * m + (n + 1) * (n + 1)) * w + (n + 1) * v) := by grind
theorem twin_run {α : Type} {u : List Big} {w v : Rat} (hw : 0 ≤ w) (hv : 0 ≤ v) (h1 : (unif u).mass = 1)
    (hu : ∀ τ : Table Pt Big, (unif u).E (fun b => SB.I (Fresh τ b)) ≤ (2 * τ.length + 1) * w + v) (T : PP α) (n : Nat) (hT : T.Budget (fun _ => 1) n)
    (τ : Table Pt Big) : (T.run (lazy u) τ).E (fun r => SB.I (Twin r.2)) ≤ SB.I (Twin τ) + ((2 * (n : Rat) * τ.length + n * n) * w + n * v) := by
  have nn : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have pos : ∀ n m : Nat, 0 ≤ (2 * (n : Rat) * m + n * n) * w + n * v := fun n m => Rat.add_nonneg
    (Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (nn n)) (nn m)) (Rat.mul_nonneg (nn n) (nn n))) hw) (Rat.mul_nonneg (nn n) hv)
  induction T generalizing n τ with
  | ret a => rw [run, E_pure]; exact le_add_nn (pos _ _)
  | coin d k ih =>
    rw [run, E_bind]
    exact E_le_const _ (Rat.add_nonneg (SB.I_nonneg _) (pos _ _)) fun b hb => ih b n (hT b hb) τ
  | ask x k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := hT.1; omega⟩
    have hk : ∀ a, (k a).Budget (fun _ => 1) j := hT.2
    rw [run, E_bind, Rat.natCast_add]
    cases hx : look τ x with
    | some a => rw [E_lazy_some hx]; exact twin_old hw hv (nn _) (nn _) (ih a j (hk a) τ)
    | none =>
      rw [E_lazy_none hx]
      refine twin_add (hu τ) (Rat.le_trans (E_mono _ fun a => num_one (ih a j (hk a) _) (twin_new τ x a)) ?_)
      simp only [List.length_cons, Rat.natCast_add]
      rw [E_add, E_const, h1, Rat.one_mul]
      exact Rat.le_refl
theorem twin_end (n w v : Rat) : 0 + ((2 * n * ((0 : Nat) : Rat) + n * n) * (1 / w) + n * (1 / v)) = n / v + n ^ 2 / w := by
  simp only [Rat.div_def]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
theorem probe_le {α β : Type} (T : PP α) (G : α → PP β) {n m : Nat} (hT : T.Budget (fun _ => 1) n) (hG : ∀ a, (G a).Budget (fun _ => 1) m) :
    runP (T.bind fun a => probe (G a) []) ind ≤ ((n + m : Nat) : Rat) / 2 ^ 256 + ((n + m : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have c := twin_run (SB.w_nonneg 512) (SB.w_nonneg 256) (big_unif ▸ SB.big_mass) (fun τ => by rw [← big_unif]; exact fresh_le τ)
    (T.bind fun a => probe (G a) []) _ (hT.bind fun a => probe_budget (hG a) []) []
  rw [SB.I_neg (p := Twin []) fun ⟨_, h, _⟩ => nomatch h] at c
  refine Rat.le_trans ?_ (Rat.le_trans c (le_of_eq' (twin_end _ _ _)))
  unfold runP
  rw [E_run_bind, E_run_bind]
  exact E_mono _ fun r => probe_twin _ _ _ (List.nil_subset _)
end Threshold.Moulin.Out
