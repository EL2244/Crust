import LowerBounds.Rounds.Statement.SameHopErrors
import LowerBounds.Rounds.Proof.Covering
import LowerBounds.Rounds.Proof.Answers
/-! The adversary that drops a last vote, and Theorem 15 with both errors. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

theorem pr_or_add {α : Type} [Fintype α] {P E F : α → Prop} (h : ∀ x, P x → ¬F x → E x) : pr P ≤ pr E + pr F := by
  rw [pr_eq, pr_eq, pr_eq, ← avg_add]
  exact avg_mono fun x => ind_le_add (h x)

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)
  (own : Key → W → Finset (Fin n)) (f : ℕ) (μ : M) (ω : Ω) (R : W → Y)

theorem tick_st (acts : Fin n → Prop) (x : Config n St Msg) (a : Fin n) : ((N.tick μ acts x).run R).st a =
    (if acts a ∧ N.wakes x a then (N.step μ a (x.st a) (N.inbox x a)).run R else (x.st a, fun _ => none)).1 := by
  rw [tick, Tree.run_map, Tree.run_all]
  split_ifs with h
  · simp only [if_pos h, Tree.run_relabel]; rfl
  · simp only [if_neg h]; rfl

/-- Dropping the last vote of `h` gives the other parties the run in which `h` is silent. -/
theorem deaf_out {B : Finset (Fin n)} {h a : Fin n} (hh : h ∈ B) (ha : a ∉ B) :
    (N.hop μ ω ∅ B a).run R = N.out (((N.deaf μ ω B h).run R).st a) := by
  set A : ℕ → Fin n → Prop := fun r g => Speaks ∅ B r g ∧ (r ≤ 2 ∨ g = a) with hA
  set A' : ℕ → Fin n → Prop := Speaks ∅ (B.erase h) with hA'
  have e2 : N.cfg μ R A (N.init ω) 2 = N.cfg μ R A' (N.init ω) 2 := N.cfg_congr μ R _ 2 fun r hr g => by
    have h1 : ¬2 ≤ r := by omega
    have h2 : r ≤ 2 := by omega
    simp only [hA, hA', Speaks, h1, h2, and_false, not_false_eq_true, true_or, and_true]
  have t : ∀ g, g ≠ h → N.turn μ R A (N.init ω) 2 g = N.turn μ R A' (N.init ω) 2 g := fun g hg => by
    have : A 2 g ↔ A' 2 g := by simp [hA, hA', Speaks, hg]
    simp only [turn, e2, this]
  have th : (N.turn μ R A (N.init ω) 2 h).2 = fun _ => none := by
    rw [turn, if_neg fun c => c.1.1.2 ⟨hh, le_rfl⟩]
  have hah : a ≠ h := fun e => ha (e ▸ hh)
  have c : N.cfg μ R A (N.init ω) 3 = _ := N.cfg_succ μ R A (N.init ω) 2
  have c' : N.cfg μ R A' (N.init ω) 3 = _ := N.cfg_succ μ R A' (N.init ω) 2
  set x := N.cfg μ R A (N.init ω) 3 with hx
  set y := N.cfg μ R A' (N.init ω) 3 with hy
  set x' : Config n St Msg := ⟨y.st, y.awake, fun g b => if g = h then none else y.sent g b⟩ with hx'
  have s1 : x.st a = x'.st a := by rw [hx', c, c']; exact congrArg Prod.fst (t a hah)
  have s2 : x.awake = x'.awake := by rw [hx', c, c', e2]
  have s3 : x.sent = x'.sent := by
    rw [hx', c, c']
    funext g b
    by_cases hg : g = h
    · simp only [hg, if_true, th]
    · simp only [hg, if_false, t g hg]
  have i : N.inbox x a = N.inbox x' a := by unfold inbox; rw [s3]
  have w : N.wakes x a ↔ N.wakes x' a := by unfold wakes; rw [s2, i]
  have a3 : A 3 a ↔ A' 3 a := by simp [hA, hA', Speaks, ha]
  rw [hop, Tree.run_map, deaf, Tree.run_bind, Tree.run_map]
  change N.out ((N.cfg μ R A (N.init ω) 4).st a) = N.out (((N.tick μ (A' 3) x').run R).st a)
  rw [tick_st, cfg_succ]
  simp only [turn, ← hx, s1, i, w, a3]

/-- A certificate forms at a point that an owner other than the assembler does not answer. -/
def Missed (B₀ B₁ : Finset (Fin n)) : Prop := ∃ a w, N.Forms own f μ B₀ B₁ ω R a w ∧
  ∃ h ∈ own (N.key ω) w, h ≠ a ∧ ¬N.AnswersHop μ ω R B₀ B₁ a h w

theorem missed_le [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y] {q : ℕ} {η : ℝ}
    (hq : ∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ q) (hη0 : 0 ≤ η)
    (hη : ∀ B₀ B₁ a h, a ≠ h → N.bypass own μ q B₀ B₁ a h ≤ η) (B₀ B₁ : Finset (Fin n)) :
    pr (fun x : Ω × (W → Y) => N.Missed own f μ x.1 x.2 B₀ B₁) ≤ n ^ 2 * η := by
  let E : Fin n → Fin n → Ω × (W → Y) → Prop := fun a h x => a ≠ h ∧ ∃ w,
    ((N.fmt (N.key x.1)).owned (own (N.key x.1)) h).Lands x.2 ((N.hop μ x.1 B₀ B₁ a).run x.2) w ∧
      ∀ l, l = h → ¬N.AnswersHop μ x.1 x.2 B₀ B₁ a l w
  have hE : ∀ a h, pr (E a h) ≤ η := fun a h => by
    by_cases hne : a ≠ h
    swap
    · rw [pr_eq]; exact avg_le fun x => (ind_neg fun e => hne e.1).trans_le hη0
    refine le_trans ?_ (hη B₀ B₁ a h hne)
    simp only [Network.bypass, pr_eq, avg_prod (α := Ω)]
    rw [← avg_sum]
    refine avg_mono fun ω => ?_
    have om := omitted_answer_proof n Ω Key St Msg M W Y C Z N ((N.fmt (N.key ω)).owned (own (N.key ω)) h) μ
      (fun r h => Speaks B₀ B₁ r h ∧ (r ≤ 2 ∨ h = a)) (N.init ω) 4 q (· = h) a hne
      fun R => List.countP_le_length.trans (hq ω R B₀ B₁ a)
    simp only [pr_eq] at om
    exact (avg_mono fun R => ind_mono fun e => e.2).trans om
  calc _ ≤ pr fun x => ∃ a ∈ univ, ∃ h ∈ univ, E a h x := by
        refine pr_mono ?_
        rintro x ⟨a, w, hF, h, hh, hne, hm⟩
        obtain ⟨z, h1, h2⟩ := hF.2.2.1
        exact ⟨a, mem_univ _, h, mem_univ _, hne.symm, w, ⟨z, h1, by simp [Format.owned, h2, hh]⟩, fun l hl => hl ▸ hm⟩
    _ ≤ ∑ _a : Fin n, ∑ _h : Fin n, η := (pr_exists_le _ _).trans
        (sum_le_sum fun a _ => (pr_exists_le _ _).trans (sum_le_sum fun h _ => hE a h))
    _ = _ := by simp; ring

variable [Fintype W]
/-- A certificate whose owners all answer its point lies in the set `ready`. -/
theorem mem_ready {B₁ : Finset (Fin n)} {a : Fin n} {w : W} (hF : N.Forms own f μ ∅ B₁ ω R a w)
    (hq : ∀ h ∈ own (N.key ω) w, h ≠ a → N.AnswersHop μ ω R ∅ B₁ a h w) :
    w ∈ N.ready own f μ ω R := by
  refine mem_filter.2 ⟨mem_univ _, hF.2.2.2, a, fun h hh hne => ?_⟩
  obtain ⟨r, -, h1, -, hm⟩ := N.answers_mono μ _ R w (hq h hh hne)
  have hr : r ≤ 2 := h1.2.resolve_right hne
  refine mem_filter.2 ⟨mem_univ _, N.answers_le μ _ _ R w (by omega) (hm _ (fun r' hr' h' => ?_) (by simp [Speaks]))⟩
  have : ¬2 ≤ r' := by omega
  have : r' ≤ 2 := by omega
  simp [Speaks, *]

/-- For one silent set: a certificate, but for the two errors, lies at a point of `ready` whose owners avoid the set. -/
theorem forms_le [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y] {q j : ℕ} {η εb : ℝ}
    (hq : ∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ q) (hη0 : 0 ≤ η)
    (hη : ∀ B₀ B₁ a h, a ≠ h → N.bypass own μ q B₀ B₁ a h ≤ η) {B₁ : Finset (Fin n)} (hc : B₁.card = j)
    (hs : pr (fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w ∧ ¬Disjoint (own (N.key x.1) w) B₁) ≤
      ∑ h ∈ B₁, N.unheard own μ B₁ h) (hε : ∀ h ∈ B₁, N.unheard own μ B₁ h ≤ εb) :
    pr (fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w) ≤
      pr (fun x : Ω × (W → Y) => ∃ w ∈ N.ready own f μ x.1 x.2, Disjoint (own (N.key x.1) w) B₁) + j * εb + n ^ 2 * η := by
  refine (pr_or_add (E := fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w ∧
      ∀ h ∈ own (N.key x.1) w, h ≠ a → N.AnswersHop μ x.1 x.2 ∅ B₁ a h w)
    (F := fun x => N.Missed own f μ x.1 x.2 ∅ B₁) ?_).trans (add_le_add ?_ (N.missed_le own f μ hq hη0 hη ∅ B₁))
  · rintro x ⟨a, w, hF⟩ hn
    exact ⟨a, w, hF, fun h hh hne => by_contra fun hm => hn ⟨a, w, hF, h, hh, hne, hm⟩⟩
  refine (pr_or_add (F := fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w ∧
      ¬Disjoint (own (N.key x.1) w) B₁) ?_).trans (add_le_add le_rfl (hs.trans ?_))
  · rintro x ⟨a, w, hF, hall⟩ hn
    have hd : Disjoint (own (N.key x.1) w) B₁ := by_contra fun hd => hn ⟨a, w, hF, hd⟩
    exact ⟨w, N.mem_ready own f μ x.1 x.2 hF hall, hd⟩
  · exact (sum_le_sum hε).trans (by rw [sum_const, hc, nsmul_eq_mul])
end Network

theorem silent_owner_proof : SilentOwner := by
  intro n Ω Key St Msg M W Y C Z _ _ _ N own f μ B₁
  refine le_trans (pr_mono ?_) (pr_exists_le B₁ _)
  rintro x ⟨a, w, ⟨-, ha, ⟨z, h1, h2⟩, -⟩, hd⟩
  obtain ⟨h, ho, hB⟩ := not_disjoint_iff.1 hd
  exact ⟨h, hB, a, fun e => ha (e ▸ hB), ha, w, z, (N.deaf_out μ x.1 x.2 hB ha).symm.trans h1,
    by simp [Format.owned, h2, ho]⟩

theorem silence_mean_proof : SilenceMean := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N own f j q μ η εb hj hq hη0 hη hε
  have c0 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have pt : ∀ x : Ω × (W → Y), ∑ B₁ ∈ powersetCard j (univ : Finset (Fin n)),
      ind (∃ w ∈ N.ready own f μ x.1 x.2, Disjoint (own (N.key x.1) w) B₁) ≤
        ((N.ready own f μ x.1 x.2).card : ℝ) * f.choose j := fun x => by
    rw [sum_ind_card]
    have := avoid_count univ (N.ready own f μ x.1 x.2) (own (N.key x.1)) j f fun w hw => by
      have := (mem_filter.1 hw).2.1
      rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]; omega
    convert (Nat.cast_le (α := ℝ)).2 this using 1 <;> push_cast <;> congr
  rw [div_le_iff₀ c0]
  calc _ ≤ ∑ B₁ ∈ powersetCard j (univ : Finset (Fin n)), (pr (fun x : Ω × (W → Y) =>
        ∃ w ∈ N.ready own f μ x.1 x.2, Disjoint (own (N.key x.1) w) B₁) + (j * εb + n ^ 2 * η)) :=
        sum_le_sum fun B₁ hB => (N.forms_le own f μ hq hη0 hη (mem_powersetCard.1 hB).2
          (silent_owner_proof n Ω Key St Msg M W Y C Z N own f μ B₁) (hε B₁ hB)).trans_eq (add_assoc ..)
    _ ≤ avg (fun x : Ω × (W → Y) => ((N.ready own f μ x.1 x.2).card : ℝ) * f.choose j) +
        n.choose j * (j * εb + n ^ 2 * η) := by
        rw [sum_add_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        refine add_le_add ?_ le_rfl
        simp only [pr_eq]
        rw [← avg_sum]
        exact avg_mono pt
    _ = _ := by rw [avg_mul_right, avg]; field_simp; ring

end LowerBounds.Rounds
