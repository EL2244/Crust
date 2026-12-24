import Model.Ideal
import Model.Fun
namespace E2E.PR
open MM Skel Classical

structure Mach (Ω σ Q A : Type) where
  s0 : σ
  step : Ω → σ → Q → A × σ
inductive Det (Q A : Type) where
  | stop
  | ask (q : Q) (k : A → Det Q A)

namespace Mach
variable {Ω σ σ' Q A : Type} (M : Mach Ω σ Q A)
def after (ω : Ω) : σ → List Q → σ
  | s, [] => s
  | s, q :: l => after ω (M.step ω s q).2 l
def ans (ω : Ω) : σ → List Q → List A
  | _, [] => []
  | s, q :: l => (M.step ω s q).1 :: ans ω (M.step ω s q).2 l
def path (ω : Ω) : Det Q A → σ → List Q
  | .stop, _ => []
  | .ask q k, s => q :: path ω (k (M.step ω s q).1) (M.step ω s q).2
def Hit (bad : Ω → σ → Q → Prop) (ω : Ω) (s : σ) (qs : List Q) : Prop :=
  ∃ l q r, qs = l ++ q :: r ∧ bad ω (M.after ω s l) q

theorem after_append (ω : Ω) (s : σ) (l l' : List Q) : M.after ω s (l ++ l') = M.after ω (M.after ω s l) l' := by
  induction l generalizing s with
  | nil => rfl
  | cons q l ih => exact ih _
theorem ans_append (ω : Ω) (s : σ) (l l' : List Q) : M.ans ω s (l ++ l') = M.ans ω s l ++ M.ans ω (M.after ω s l) l' := by
  induction l generalizing s with
  | nil => rfl
  | cons q l ih => exact congrArg (_ :: ·) (ih _)
theorem path_congr {ω ω' : Ω} {D : Det Q A} {s : σ} {l : List Q} {q : Q} {r : List Q} (h : M.path ω D s = l ++ q :: r)
    (he : ∀ l₁ x l₂, l = l₁ ++ x :: l₂ → M.step ω' (M.after ω s l₁) x = M.step ω (M.after ω s l₁) x) :
    (∃ r', M.path ω' D s = l ++ q :: r') ∧ M.after ω' s l = M.after ω s l := by
  induction l generalizing D s with
  | nil =>
    cases D with
    | stop => simp [path] at h
    | ask q' k =>
      simp only [path, List.nil_append, List.cons.injEq] at h
      exact ⟨⟨_, by simp only [path, List.nil_append, h.1]; rfl⟩, rfl⟩
  | cons x l ih =>
    cases D with
    | stop => simp [path] at h
    | ask q' k =>
      simp only [path, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have e : M.step ω' s q' = M.step ω s q' := he [] q' l rfl
      obtain ⟨⟨r', h3⟩, h4⟩ := ih h2 fun l₁ y l₂ hl => he (q' :: l₁) y l₂ (by rw [hl]; rfl)
      refine ⟨⟨r', ?_⟩, ?_⟩
      · simp only [path, e, h3, List.cons_append]
      · simp only [after, e, h4]

theorem hit_nil (bad : Ω → σ → Q → Prop) (ω : Ω) (s : σ) : ¬ M.Hit bad ω s [] := by
  rintro ⟨l, q, r, h, _⟩; simp at h
theorem hit_cons (bad : Ω → σ → Q → Prop) (ω : Ω) (s : σ) (q : Q) (l : List Q) :
    M.Hit bad ω s (q :: l) ↔ bad ω s q ∨ M.Hit bad ω (M.step ω s q).2 l := by
  constructor
  · rintro ⟨l₁, x, r, h, hb⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl (h.1 ▸ hb)
    | cons y l₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      exact Or.inr ⟨l₁, x, r, h2, hb⟩
  · rintro (hb | ⟨l₁, x, r, h, hb⟩)
    · exact ⟨[], q, l, rfl, hb⟩
    · exact ⟨q :: l₁, x, r, by rw [h]; rfl, hb⟩
theorem hit_snoc (bad : Ω → σ → Q → Prop) (ω : Ω) (s : σ) (l : List Q) (q : Q) :
    M.Hit bad ω s (l ++ [q]) ↔ M.Hit bad ω s l ∨ bad ω (M.after ω s l) q := by
  induction l generalizing s with
  | nil => simp [hit_cons, hit_nil, after]
  | cons x l ih => simp only [List.cons_append, hit_cons, ih, after, or_assoc]

variable [FinT Ω]
noncomputable def sys : Sys Q A :=
  ⟨Ω × σ, (unifT Ω).map fun ω => (ω, M.s0), fun s x => .pure ((M.step s.1 s.2 x).1, (s.1, (M.step s.1 s.2 x).2))⟩
noncomputable def guard (bad : Ω → σ → Q → Prop) : Sys Q A :=
  ⟨Ω × σ, (unifT Ω).map fun ω => (ω, M.s0),
   fun s x => if bad s.1 s.2 x then .zero else .pure ((M.step s.1 s.2 x).1, (s.1, (M.step s.1 s.2 x).2))⟩

theorem lsum_ite_cnt (p : Ω → Prop) (c : Rat) :
    Skel.lsum (univ Ω) (fun ω => if p ω then c else 0) = (cnt p : Rat) * c := by
  unfold cnt
  generalize univ Ω = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [Skel.lsum_cons, List.countP_cons, ih, Rat.natCast_add]
    by_cases h : p a <;> simp [h] <;> grind

noncomputable def gv {α : Type} (bad : Ω → σ → Q → Prop) (T : Prog Q A α) (g : α → Rat) (ω : Ω) (s : σ) : Rat :=
  (T.run (M.guard bad).step (ω, s)).E fun r => g r.1
noncomputable def sv {α : Type} (T : Prog Q A α) (g : α → Rat) (ω : Ω) (s : σ) : Rat :=
  (T.run M.sys.step (ω, s)).E fun r => g r.1

section val
variable {α : Type} (bad : Ω → σ → Q → Prop) (g : α → Rat)
theorem gv_ret (x : α) (ω : Ω) (s : σ) : M.gv bad (.ret x) g ω s = g x := by simp [gv, Prog.run]
theorem gv_ask (q : Q) (k : A → Prog Q A α) (ω : Ω) (s : σ) : M.gv bad (.ask q k) g ω s
    = if bad ω s q then 0 else M.gv bad (k (M.step ω s q).1) g ω (M.step ω s q).2 := by
  unfold gv
  simp only [Prog.run, Dist.E_bind]
  by_cases h : bad ω s q
  · have e : (M.guard bad).step (ω, s) q = Dist.zero := if_pos h
    rw [e, if_pos h]; exact Dist.E_zero_dist _
  · have e : (M.guard bad).step (ω, s) q = .pure ((M.step ω s q).1, (ω, (M.step ω s q).2)) := if_neg h
    rw [e, if_neg h]; exact Dist.E_pure _ _
theorem gv_coin {β : Type} (d : Dist β) (k : β → Prog Q A α) (ω : Ω) (s : σ) :
    M.gv bad (.coin d k) g ω s = d.E fun b => M.gv bad (k b) g ω s := by
  unfold gv; simp only [Prog.run, Dist.E_bind]
theorem sv_ret (x : α) (ω : Ω) (s : σ) : M.sv (.ret x) g ω s = g x := by simp [sv, Prog.run]
theorem sv_ask (q : Q) (k : A → Prog Q A α) (ω : Ω) (s : σ) :
    M.sv (.ask q k) g ω s = M.sv (k (M.step ω s q).1) g ω (M.step ω s q).2 := by
  unfold sv
  simp only [Prog.run, Dist.E_bind]
  exact Dist.E_pure _ _
theorem sv_coin {β : Type} (d : Dist β) (k : β → Prog Q A α) (ω : Ω) (s : σ) :
    M.sv (.coin d k) g ω s = d.E fun b => M.sv (k b) g ω s := by
  unfold sv; simp only [Prog.run, Dist.E_bind]
theorem out_guard (T : Prog Q A α) : (T.out (M.guard bad)).E g
    = (card Ω : Rat)⁻¹ * Skel.lsum (univ Ω) fun ω => M.gv bad T g ω M.s0 := by
  unfold Prog.out
  rw [Dist.E_map, Dist.E_bind]
  exact (Dist.E_map (fun ω => (ω, M.s0)) (unifT Ω) _).trans (Dist.E_unif _ _)
theorem out_sys (T : Prog Q A α) : (T.out M.sys).E g
    = (card Ω : Rat)⁻¹ * Skel.lsum (univ Ω) fun ω => M.sv T g ω M.s0 := by
  unfold Prog.out
  rw [Dist.E_map, Dist.E_bind]
  exact (Dist.E_map (fun ω => (ω, M.s0)) (unifT Ω) _).trans (Dist.E_unif _ _)

def Agree (qs : List Q) (as : List A) (ω : Ω) : Prop := M.ans ω M.s0 qs = as ∧ ¬ M.Hit bad ω M.s0 qs
omit [FinT Ω] in
theorem agree_snoc (qs : List Q) (as : List A) (q : Q) (a : A) (ω : Ω) : M.Agree bad (qs ++ [q]) (as ++ [a]) ω ↔
    (M.Agree bad qs as ω ∧ ¬ bad ω (M.after ω M.s0 qs) q) ∧ (M.step ω (M.after ω M.s0 qs) q).1 = a := by
  unfold Agree
  rw [ans_append, hit_snoc]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := List.append_inj' h1 rfl
    exact ⟨⟨⟨h3.1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, (List.cons.inj h3.2).1⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨by rw [h1, ← h4]; rfl, fun h => h.elim h2 h3⟩
noncomputable def val (T : Prog Q A α) (qs : List Q) (as : List A) : Rat :=
  Skel.lsum (univ Ω) fun ω => if M.Agree bad qs as ω then M.gv bad T g ω (M.after ω M.s0 qs) else 0
theorem val_ask (q : Q) (k : A → Prog Q A α) (qs : List Q) (as : List A) {u : List A} (hn : u.Nodup)
    (hu : ∀ ω, (M.step ω (M.after ω M.s0 qs) q).1 ∈ u) :
    M.val bad g (.ask q k) qs as = Skel.lsum u fun a => M.val bad g (k a) (qs ++ [q]) (as ++ [a]) := by
  unfold val
  rw [Skel.lsum_comm]
  refine Skel.lsum_congr fun ω _ => ?_
  rw [gv_ask]
  by_cases h : M.Agree bad qs as ω ∧ ¬ bad ω (M.after ω M.s0 qs) q
  · rw [if_pos h.1, if_neg h.2,
      ← Skel.lsum_ite_eq hn (hu ω) fun a => M.gv bad (k a) g ω (M.step ω (M.after ω M.s0 qs) q).2]
    refine Skel.lsum_congr fun a _ => ?_
    by_cases e : (M.step ω (M.after ω M.s0 qs) q).1 = a
    · rw [if_pos e, if_pos ((M.agree_snoc bad qs as q a ω).2 ⟨h, e⟩), after_append]; rfl
    · rw [if_neg e, if_neg fun h' => e ((M.agree_snoc bad qs as q a ω).1 h').2]
  · rw [Skel.lsum_congr (g := fun _ => 0) fun a _ => if_neg fun h' => h ((M.agree_snoc bad qs as q a ω).1 h').1,
      Skel.lsum_zero]
    by_cases h1 : M.Agree bad qs as ω
    · rw [if_pos h1, if_pos (Classical.byContradiction fun h2 => h ⟨h1, h2⟩)]
    · rw [if_neg h1]
theorem val_coin {β : Type} (d : Dist β) (k : β → Prog Q A α) (qs : List Q) (as : List A) :
    M.val bad g (.coin d k) qs as = d.E fun b => M.val bad g (k b) qs as := by
  unfold val
  rw [Dist.E_lsum]
  refine Skel.lsum_congr fun ω _ => ?_
  by_cases h : M.Agree bad qs as ω
  · simp only [if_pos h, gv_coin]
  · simp only [if_neg h, Dist.E_zero]

noncomputable def badP : Prog Q A α → Ω → σ → Rat
  | .ret _, _, _ => 0
  | .ask q k, ω, s => if bad ω s q then 1 else badP (k (M.step ω s q).1) ω (M.step ω s q).2
  | .coin d k, ω, s => d.E fun b => badP (k b) ω s
theorem sv_le (hg : Test g) (T : Prog Q A α) (ω : Ω) (s : σ) : M.sv T g ω s ≤ M.gv bad T g ω s + M.badP bad T ω s := by
  induction T generalizing s with
  | ret x => rw [sv_ret, gv_ret]; simp [badP]
  | ask q k ih =>
    rw [gv_ask]
    by_cases h : bad ω s q
    · have : M.sv (.ask q k) g ω s ≤ 1 := Dist.E_test_le_one _ fun r => hg r.1
      simp only [badP, if_pos h]; grind
    · simp only [badP, if_neg h, sv_ask]; exact ih _ _
  | coin d k ih =>
    rw [sv_coin, gv_coin]
    simp only [badP]
    rw [← Dist.E_add]
    exact Dist.E_mono _ fun b => ih b s

theorem exists_best {β : Type} (l : List β) (f : β → Det Q A) (V : Det Q A → Rat) : ∃ D, ∀ b ∈ l, V (f b) ≤ V D := by
  induction l with
  | nil => exact ⟨.stop, by simp⟩
  | cons b l ih =>
    obtain ⟨D, hD⟩ := ih
    by_cases h : V (f b) ≤ V D
    · exact ⟨D, fun x hx => (List.mem_cons.1 hx).elim (· ▸ h) (hD x)⟩
    · exact ⟨f b, fun x hx => (List.mem_cons.1 hx).elim (· ▸ Rat.le_refl) fun hx => by have := hD x hx; grind⟩

noncomputable def onP (p : Prop) (c : Rat) : Rat := if p then c else 0
theorem onP_pos {p : Prop} (h : p) (c : Rat) : onP p c = c := if_pos h
theorem onP_neg {p : Prop} (h : ¬ p) (c : Rat) : onP p c = 0 := if_neg h
theorem onP_nonneg (p : Prop) : 0 ≤ onP p 1 := by unfold onP; split <;> decide

theorem exists_det (T : Prog Q A α) (p : Ω → Prop) (st : Ω → σ) : ∃ D : Det Q A,
    Skel.lsum (univ Ω) (fun ω => onP (p ω) (M.badP bad T ω (st ω)))
      ≤ Skel.lsum (univ Ω) fun ω => onP (p ω ∧ M.Hit bad ω (st ω) (M.path ω D (st ω))) 1 := by
  induction T generalizing p st with
  | ret x =>
    refine ⟨.stop, Skel.lsum_le fun ω _ => ?_⟩
    have : onP (p ω) (M.badP bad (.ret x : Prog Q A α) ω (st ω)) = 0 := by unfold onP badP; split <;> rfl
    rw [this]; exact onP_nonneg _
  | coin d k ih =>
    obtain ⟨D, hD⟩ := exists_best (d.atoms.map Prod.fst) (fun b => choose (ih b p st)) fun D =>
      Skel.lsum (univ Ω) fun ω => onP (p ω ∧ M.Hit bad ω (st ω) (M.path ω D (st ω))) 1
    refine ⟨D, ?_⟩
    have e : Skel.lsum (univ Ω) (fun ω => onP (p ω) (M.badP bad (.coin d k) ω (st ω)))
        = d.E fun b => Skel.lsum (univ Ω) fun ω => onP (p ω) (M.badP bad (k b) ω (st ω)) := by
      rw [Dist.E_lsum]
      refine Skel.lsum_congr fun ω _ => ?_
      by_cases h : p ω
      · simp only [onP_pos h, badP]
      · simp only [onP_neg h, Dist.E_zero]
    rw [e]
    exact d.E_le_const (Skel.lsum_nonneg fun ω _ => onP_nonneg _) fun b ⟨w, hw, _⟩ =>
      Rat.le_trans (choose_spec (ih b p st)) (hD b (List.mem_map.2 ⟨_, hw, rfl⟩))
  | ask q k ih =>
    let pa : A → Ω → Prop := fun a ω => (p ω ∧ ¬ bad ω (st ω) q) ∧ (M.step ω (st ω) q).1 = a
    let st' : Ω → σ := fun ω => (M.step ω (st ω) q).2
    let Da : A → Det Q A := fun a => choose (ih a (pa a) st')
    obtain ⟨u, hn, hu⟩ := exists_cover ((univ Ω).map fun ω => (M.step ω (st ω) q).1)
    have hu' : ∀ ω, (M.step ω (st ω) q).1 ∈ u := fun ω => hu _ (List.mem_map.2 ⟨ω, mem_univ ω, rfl⟩)
    have split : ∀ (c : A → Prop) (F : A → Rat) (ω : Ω), Skel.lsum u (fun a => onP (pa a ω ∧ c a) (F a))
        = onP ((p ω ∧ ¬ bad ω (st ω) q) ∧ c (M.step ω (st ω) q).1) (F (M.step ω (st ω) q).1) := by
      intro c F ω
      rw [← Skel.lsum_ite_eq hn (hu' ω) fun a => onP ((p ω ∧ ¬ bad ω (st ω) q) ∧ c a) (F a)]
      refine Skel.lsum_congr fun a _ => ?_
      by_cases e : (M.step ω (st ω) q).1 = a
      · rw [if_pos e]
        by_cases h : (p ω ∧ ¬ bad ω (st ω) q) ∧ c a
        · rw [onP_pos h, onP_pos ⟨⟨h.1, e⟩, h.2⟩]
        · rw [onP_neg h, onP_neg fun h' => h ⟨h'.1.1, h'.2⟩]
      · rw [if_neg e, onP_neg fun h' => e h'.1.2]
    refine ⟨.ask q Da, ?_⟩
    have h1 : Skel.lsum (univ Ω) (fun ω => onP (p ω) (M.badP bad (.ask q k) ω (st ω)))
        = Skel.lsum (univ Ω) (fun ω => onP (p ω ∧ bad ω (st ω) q) 1) +
          Skel.lsum u fun a => Skel.lsum (univ Ω) fun ω => onP (pa a ω) (M.badP bad (k a) ω (st' ω)) := by
      rw [Skel.lsum_comm u, ← Skel.lsum_add]
      refine Skel.lsum_congr fun ω _ => ?_
      have := split (fun _ => True) (fun a => M.badP bad (k a) ω (st' ω)) ω
      simp only [and_true] at this
      rw [this]
      by_cases hp : p ω
      · by_cases hb : bad ω (st ω) q
        · rw [onP_pos hp, onP_pos ⟨hp, hb⟩, onP_neg fun h => h.2 hb, Rat.add_zero]; simp only [badP, if_pos hb]
        · rw [onP_pos hp, onP_neg fun h => hb h.2, onP_pos ⟨hp, hb⟩, Rat.zero_add]; simp only [badP, if_neg hb]; rfl
      · rw [onP_neg hp, onP_neg fun h => hp h.1, onP_neg fun h => hp h.1, Rat.add_zero]
    have h2 : Skel.lsum u (fun a => Skel.lsum (univ Ω) fun ω => onP (pa a ω) (M.badP bad (k a) ω (st' ω)))
        ≤ Skel.lsum u fun a => Skel.lsum (univ Ω) fun ω =>
          onP (pa a ω ∧ M.Hit bad ω (st' ω) (M.path ω (Da a) (st' ω))) 1 :=
      Skel.lsum_le fun a _ => choose_spec (ih a (pa a) st')
    have h3 : Skel.lsum (univ Ω) (fun ω => onP (p ω ∧ bad ω (st ω) q) 1) +
          Skel.lsum u (fun a => Skel.lsum (univ Ω) fun ω =>
            onP (pa a ω ∧ M.Hit bad ω (st' ω) (M.path ω (Da a) (st' ω))) 1)
        ≤ Skel.lsum (univ Ω) fun ω => onP (p ω ∧ M.Hit bad ω (st ω) (M.path ω (.ask q Da) (st ω))) 1 := by
      rw [Skel.lsum_comm u, ← Skel.lsum_add]
      refine Skel.lsum_le fun ω _ => ?_
      rw [split (fun a => M.Hit bad ω (st' ω) (M.path ω (Da a) (st' ω))) (fun _ => 1) ω]
      have hc := M.hit_cons bad ω (st ω) q (M.path ω (Da (M.step ω (st ω) q).1) (st' ω))
      by_cases hb : p ω ∧ bad ω (st ω) q
      · rw [onP_pos hb, onP_neg fun h => h.1.2 hb.2, onP_pos ⟨hb.1, hc.2 (Or.inl hb.2)⟩, Rat.add_zero]
        exact Rat.le_refl
      · rw [onP_neg hb, Rat.zero_add]
        by_cases hh : (p ω ∧ ¬ bad ω (st ω) q) ∧ M.Hit bad ω (st' ω) (M.path ω (Da (M.step ω (st ω) q).1) (st' ω))
        · rw [onP_pos hh, onP_pos ⟨hh.1.1, hc.2 (Or.inr hh.2)⟩]; exact Rat.le_refl
        · rw [onP_neg hh]; exact onP_nonneg _
    rw [h1]
    exact Rat.le_trans (Rat.add_le_add_left.2 h2) h3
end val

theorem close_of_cnt (M' : Mach Ω σ' Q A) (bad : Ω → σ → Q → Prop) (bad' : Ω → σ' → Q → Prop)
    (h : ∀ qs as, cnt (fun ω => M.ans ω M.s0 qs = as ∧ ¬ M.Hit bad ω M.s0 qs)
      ≤ cnt (fun ω => M'.ans ω M'.s0 qs = as ∧ ¬ M'.Hit bad' ω M'.s0 qs)) :
    SysClose 0 (M.guard bad) (M'.guard bad') := by
  intro α T g hg
  have key : ∀ (T : Prog Q A α) qs as, M.val bad g T qs as ≤ M'.val bad' g T qs as := by
    intro T
    induction T with
    | ret x =>
      intro qs as
      unfold val
      simp only [gv_ret]
      rw [lsum_ite_cnt, lsum_ite_cnt]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (h qs as)) (hg x).1
    | ask q k ih =>
      intro qs as
      obtain ⟨u, hn, hu⟩ := exists_cover (((univ Ω).map fun ω => (M.step ω (M.after ω M.s0 qs) q).1) ++
        (univ Ω).map fun ω => (M'.step ω (M'.after ω M'.s0 qs) q).1)
      rw [M.val_ask bad g q k qs as hn fun ω => hu _ (List.mem_append_left _ (List.mem_map.2 ⟨ω, mem_univ ω, rfl⟩)),
        M'.val_ask bad' g q k qs as hn fun ω => hu _ (List.mem_append_right _ (List.mem_map.2 ⟨ω, mem_univ ω, rfl⟩))]
      exact Skel.lsum_le fun a _ => ih a _ _
    | coin d k ih =>
      intro qs as
      rw [val_coin, val_coin]
      exact Dist.E_mono _ fun b => ih b qs as
  have e : ∀ {τ : Type} (N : Mach Ω τ Q A) (b : Ω → τ → Q → Prop),
      Skel.lsum (univ Ω) (fun ω => N.gv b T g ω N.s0) = N.val b g T [] [] := fun N b =>
    Skel.lsum_congr fun ω _ => (if_pos ⟨rfl, N.hit_nil b ω _⟩).symm
  rw [out_guard, out_guard, e, e, Rat.add_zero]
  exact Rat.mul_le_mul_of_nonneg_left (key T [] []) (inv_nonneg' Rat.natCast_nonneg)

theorem close_guard [Nonempty Ω] (bad : Ω → σ → Q → Prop) {a b : Nat} (hb : 0 < b)
    (h : ∀ D : Det Q A, PrLe (fun ω => M.Hit bad ω M.s0 (M.path ω D M.s0)) a b) :
    SysClose ((a : Rat) / b) M.sys (M.guard bad) := by
  intro α T g hg
  obtain ⟨D, hD⟩ := M.exists_det bad T (fun _ => True) fun _ => M.s0
  simp only [onP_pos trivial, true_and] at hD
  rw [show Skel.lsum (univ Ω) (fun ω => onP (M.Hit bad ω M.s0 (M.path ω D M.s0)) 1) = _ from lsum_ite_cnt _ 1,
    Rat.mul_one] at hD
  have h1 : Skel.lsum (univ Ω) (fun ω => M.sv T g ω M.s0)
      ≤ Skel.lsum (univ Ω) (fun ω => M.gv bad T g ω M.s0) + Skel.lsum (univ Ω) fun ω => M.badP bad T ω M.s0 := by
    rw [← Skel.lsum_add]; exact Skel.lsum_le fun ω _ => M.sv_le bad g hg T ω _
  have h2 : (cnt (fun ω => M.Hit bad ω M.s0 (M.path ω D M.s0)) : Rat) * b ≤ a * (card Ω : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 (h D)
  have hc : (card Ω : Rat) ≠ 0 := fun e => by
    have := Rat.natCast_eq_zero_iff.1 e; have := card_pos (α := Ω); omega
  have hb' : (b : Rat) ≠ 0 := fun e => by have := Rat.natCast_eq_zero_iff.1 e; omega
  have i1 : 0 ≤ (card Ω : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  have i2 : 0 ≤ (b : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg i1 i2)
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 (Rat.add_le_add_left.2 hD)) i1
  have c1 := Rat.mul_inv_cancel _ hc
  have c2 := Rat.mul_inv_cancel _ hb'
  rw [out_sys, out_guard, Rat.div_def]
  generalize (cnt (fun ω => M.Hit bad ω M.s0 (M.path ω D M.s0)) : Rat) = n at h3 h4
  have e1 : n * b * ((card Ω : Rat)⁻¹ * (b : Rat)⁻¹) = (card Ω : Rat)⁻¹ * n := by
    rw [show n * b * ((card Ω : Rat)⁻¹ * (b : Rat)⁻¹) = (card Ω : Rat)⁻¹ * n * (b * (b : Rat)⁻¹) by grind, c2, Rat.mul_one]
  have e2 : a * (card Ω : Rat) * ((card Ω : Rat)⁻¹ * (b : Rat)⁻¹) = a * (b : Rat)⁻¹ := by
    rw [show a * (card Ω : Rat) * ((card Ω : Rat)⁻¹ * (b : Rat)⁻¹) = a * (b : Rat)⁻¹ * (card Ω * (card Ω : Rat)⁻¹) by grind,
      c1, Rat.mul_one]
  rw [e1, e2] at h3
  rw [Rat.mul_add] at h4
  exact Rat.le_trans h4 (Rat.add_le_add_left.2 h3)
end Mach
end E2E.PR
