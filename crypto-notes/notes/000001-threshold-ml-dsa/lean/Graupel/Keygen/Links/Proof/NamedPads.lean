import Graupel.Keygen.Links.Proof.Parts
import Common.Channels.Proof.Pads
/-! # Pads under named keys

The pads under names are the plain pads of each round, with a uniform value added for a party whose name differs from that of an
earlier peer. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common
open Common.Channels
open MoulinUnaided.EngineWire (value)
open scoped ENNReal

/-- A bound for one instance holds for instances side by side. -/
theorem par_le {Q σ τ ι : Type} {R : Q → Type} {h : Hosting R σ} {h' : Hosting R τ} {s : σ} {t : τ}
    (one : ∀ A, win h A s ≤ win h' A t) (A : Prog (ι × Q) (fun x => R x.2) Prop) :
    win (par h) A (fun _ => s) ≤ win (par h') A fun _ => t := by
  let g : Hosting R (σ ⊕ τ) := fun x => Sum.elim (fun a => (h x a).map fun r => (r.1, .inl r.2)) fun a => (h' x a).map fun r => (r.1, .inr r.2)
  have abs {ρ : Type} (k : Hosting R ρ) (e : ρ → σ ⊕ τ) (he : ∀ x a, g x (e a) = (k x a).map fun r => (r.1, e r.2)) (a : ι → ρ) :
      win (par k) A a = win (par g) A (e ∘ a) := by
    rw [win, win, ← lawWith_abs (h := par k) (e ∘ ·) (fun x a => ?_) A a, mean_map]
    simp only [par, comp_apply, he, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => by simp [comp_update])
  rw [abs h .inl fun _ _ => rfl, abs h' .inr fun _ _ => rfl]
  simpa using par_switch g (Sum.inl ∘ fun _ => s) (Sum.inr ∘ fun _ => t) (fun _ => 0) 0 0 (fun _ _ _ => .inr rfl)
    (fun i B u _ _ _ => by
      rw [add_zero, comp_apply, comp_apply, win_alone g i call h .inl fun x a => by rw [lawWith_call]; rfl,
        win_alone g i call h' .inr fun x a => by rw [lawWith_call]; rfl]
      exact one _) A le_rfl (spent_zero A)
theorem win_par_round {Q σ : Type} {R : Q → Type} (h : Hosting R σ) (x : ℕ × Q) (k : R x.2 → Prog (ℕ × Q) (fun x => R x.2) Prop)
    (s : ℕ → σ) : win (par h) (.ask x k) s = mean (h x.2 (s x.1)) fun r => win (par h) (k r.1) (update s x.1 r.2) := by
  convert win_par_ask h x k s
theorem mean_read {X Y : Type} [DecidableEq X] (μ : PMF Y) (T : X → Option Y) (x : X) (F : Y × (X → Option Y) → ℝ≥0∞) :
    mean (value μ T x) F = mean ((T x).elim μ .pure) fun y => F (y, update T x (some y)) := by
  rw [value, mean_map]; congr!

namespace Named
variable {Id Nm M : Type} [LinearOrder Id] [AddCommGroup M] [Fintype M] (H : Finset Id)
def extra (M : Type) [AddCommGroup M] [Fintype M] (P : Prop) : PMF M := if P then unif M else .pure 0
def Ideal.put (s : Ideal Id Nm M) (ι : ℕ) (i : Id) (n : Id → Nm) (x u : M) : Ideal Id Nm M :=
  ⟨update s.said ι (update (s.said ι) i n), update s.fixed ι (update (s.fixed ι) i x), update s.more ι (update (s.more ι) i u), s.shown⟩
/-- The program over the plain pads of each round. It keeps the names and draws the added values. -/
def plain : Prog (Call Id Nm M) (fun _ => M) Prop → Ideal Id Nm M → Prog (ℕ × Pads.Call Id M) (fun _ => M) Prop
  | .ret a, _ => .ret a
  | .draw p k, w => .draw p fun b => plain (k b) w
  | .ask (.fix ι i n x) k, w => if i ∈ H ∧ w.fixed ι i = none then .draw (extra M (w.Split H ι i n)) fun u =>
      .ask (ι, .fix i x) fun _ => plain (k 0) (w.put ι i n x u) else plain (k 0) w
  | .ask (.reveal ι i) k, w => if w.fixed ι i = none then plain (k 0) w else .ask (ι, .reveal i) fun m => plain (k (m + w.more ι i)) w

theorem plain_ideal (A : Prog (Call Id Nm M) (fun _ => M) Prop) (w : Ideal Id Nm M) (sh : ℕ → Id → Option M) :
    win (par (Pads.ideal H)) (plain H A w) (fun ι => (w.fixed ι, sh ι)) = win (ideal H) A { w with shown := sh } := by
  induction A generalizing w sh with
  | ret a => simp only [plain, win_ret]
  | draw p k ih => simp only [plain, win_draw, ih]
  | ask c k ih =>
    cases c with
    | fix ι i n x =>
      simp only [plain, win_ask, ideal]
      by_cases c : i ∈ H ∧ w.fixed ι i = none
      · simp only [if_pos c, win_draw, mean_map, win_par_round, Pads.ideal, mean_pure]
        refine mean_congr _ fun u _ => (congrArg _ (funext fun j => ?_)).trans (ih 0 (w.put ι i n x u) sh)
        by_cases e : j = ι
        · subst e; simp [Ideal.put]
        · simp [Ideal.put, update_of_ne e]
      · simp only [if_neg c, mean_pure, ih]
    | reveal ι i =>
      simp only [plain, win_ask, ideal]
      by_cases c : w.fixed ι i = none
      · simp only [if_pos c, mean_pure, ih]
      simp only [if_neg c, win_par_round, Pads.ideal]
      cases e : sh ι i with
      | some m => simpa using ih _ w sh
      | none =>
        simp only [c, Option.isSome_none, false_or, Bool.false_eq_true, if_false, mean_map]
        refine mean_congr _ fun m _ => (congrArg _ (funext fun j => ?_)).trans (ih _ w (update sh ι (update (sh ι) i m)))
        by_cases e : j = ι
        · subst e; simp
        · simp [update_of_ne e]

theorem pair_cases {a b i j : Id} (h : (min a b, max a b) = (min i j, max i j)) : a = i ∧ b = j ∨ a = j ∧ b = i := by
  rcases le_total a b with c | c <;> rcases le_total i j with d | d <;> simp_all
theorem pair_inj {i j k : Id} (h : (min i j, max i j) = (min i k, max i k)) : j = k :=
  (pair_cases h).elim And.right fun e => e.2.trans e.1
/-- The streams under names give the sum of the plain streams, with a uniform value added if one of them is new in place of a
plain one. -/
theorem share_le (ι : ℕ) (i : Id) (n : Id → Nm) (D : Id → Prop) : ∀ (l : List Id) (_ : l.Nodup) (t : ℕ × Id × Id × Nm → Option M)
    (T : Id × Id → Option M) (_ : ∀ j ∈ l, t (ι, min i j, max i j, n j) = if D j then none else T (min i j, max i j))
    (F : M × _ → ℝ≥0∞) (G : M → M × _ → ℝ≥0∞) (_ : ∀ u m t' T', (∀ e, (∀ j ∈ l, e ≠ (ι, min i j, max i j, n j)) → t' e = t e) →
      (∀ e, (∀ j ∈ l, e ≠ (min i j, max i j)) → T' e = T e) →
      (∀ j ∈ l, ¬ D j → t' (ι, min i j, max i j, n j) = T' (min i j, max i j)) → F (m + u, t') ≤ G u (m, T')),
    mean (share ι i n l t) F ≤ mean (extra M (∃ j ∈ l, D j)) fun u => mean (Pads.share i l T) (G u)
  | [], _, t, T, _, F, G, h => by simpa [share, Pads.share, extra] using h 0 0 t T (by simp) (by simp) (by simp)
  | j :: l, hl, t, T, ht, F, G, h => by
    have ⟨hj, hl⟩ := List.nodup_cons.1 hl
    have ne {k} (hk : k ∈ l) : (min i k, max i k) ≠ (min i j, max i j) := fun e => hj (pair_inj e ▸ hk)
    have ne' {k} (hk : k ∈ l) : (ι, min i k, max i k, n k) ≠ (ι, min i j, max i j, n j) := fun e =>
      ne hk (congrArg (fun z => (z.2.1, z.2.2.1)) e)
    let sg (y : M) : M := if i < j then y else -y
    have step (y y' : M) (e : ¬ D j → y = y') := share_le ι i n D l hl (update t (ι, min i j, max i j, n j) (some y))
      (update T (min i j, max i j) (some y')) (fun k hk => by
        rw [update_of_ne (ne hk), update_of_ne (ne' hk)]; exact ht k (List.mem_cons_of_mem _ hk))
      (fun r => F (sg y + r.1, r.2)) (fun u r => G (sg y - sg y' + u) (sg y' + r.1, r.2)) fun u m t' T' a b c => by
        refine (congrArg (fun z => F (z, t')) (by dsimp only; abel)).trans_le (h _ _ t' T' (fun e he => ?_) (fun e he => ?_) fun k hk d => ?_)
        · rw [a e fun k hk => he k (List.mem_cons_of_mem _ hk), update_of_ne (he j List.mem_cons_self)]
        · rw [b e fun k hk => he k (List.mem_cons_of_mem _ hk), update_of_ne (he j List.mem_cons_self)]
        · rcases List.mem_cons.1 hk with rfl | hk
          · rw [a _ fun k hk => (ne' hk).symm, b _ fun k hk => (ne hk).symm, update_self, update_self, e d]
          · exact c k hk d
    simp only [share, Pads.share, mean_read, mean_bind, mean_map, Prod.map, id, ht j List.mem_cons_self]
    refine le_of_le_of_eq ?_ (mean_comm ..)
    by_cases d : D j
    · rw [if_pos d, extra, if_pos ⟨j, List.mem_cons_self, d⟩]
      refine le_mean _ fun y' _ => (mean_mono _ fun y _ => step y y' (absurd d)).trans ?_
      rw [mean_comm]
      refine mean_le _ fun u _ => le_of_eq ?_
      by_cases s : i < j
      · simp only [sg, if_pos s]
        exact mean_unif_equiv ((Equiv.subRight y').trans (Equiv.addRight u)) fun v => mean _ fun r : M × _ => G v (y' + r.1, r.2)
      · simp only [sg, if_neg s]
        exact mean_unif_equiv (((Equiv.neg M).trans (Equiv.subRight (-y'))).trans (Equiv.addRight u)) fun v =>
          mean _ fun r : M × _ => G v (-y' + r.1, r.2)
    · have e : (∃ k ∈ j :: l, D k) ↔ ∃ k ∈ l, D k := by simp [d]
      simp only [if_neg d, e]
      cases T (min i j, max i j) <;> exact mean_mono _ fun y _ => by simpa [sg] using step y y fun _ => rfl

/-- How the streams under names and the padded messages stand to the plain ones. -/
structure Rel (s : Real Id Nm M) (w : Ideal Id Nm M) (p : ℕ → (Id × Id → Option M) × (Id → Option M)) : Prop where
  sent : ∀ ι i, s.2 ι i = ((p ι).2 i).map (· + w.more ι i)
  fixed : ∀ ι i, (p ι).2 i = none ↔ w.fixed ι i = none
  said : ∀ ι i, w.fixed ι i = none → w.said ι i = none
  fresh : ∀ ι a b, w.fixed ι a = none → w.fixed ι b = none → (p ι).1 (min a b, max a b) = none
  same : ∀ ι, ∀ a ∈ H, ∀ b, a ≠ b → w.fixed ι a = none → ∀ nm, s.1 (ι, min a b, max a b, nm) =
    if ∃ n' ∈ w.said ι b, n' a ≠ nm then none else (p ι).1 (min a b, max a b)
variable {H}
omit [Fintype M] in
theorem Rel.put {s : Real Id Nm M} {w : Ideal Id Nm M} {p} (h : Rel H s w p) {ι : ℕ} {i : Id} {n : Id → Nm} (x u m : M)
    (hi : w.fixed ι i = none) {t' T'} (a : ∀ e, (∀ j ∈ H.erase i, e ≠ (ι, min i j, max i j, n j)) → t' e = s.1 e)
    (b : ∀ e, (∀ j ∈ H.erase i, e ≠ (min i j, max i j)) → T' e = (p ι).1 e)
    (c : ∀ j ∈ H.erase i, ¬ (∃ n' ∈ w.said ι j, n' i ≠ n j) → t' (ι, min i j, max i j, n j) = T' (min i j, max i j)) :
    Rel H (t', update s.2 ι (update (s.2 ι) i (some (x + (m + u))))) (w.put ι i n x u)
      (update p ι (T', update (p ι).2 i (some (x + m)))) := by
  have old {κ j} (f : (w.put ι i n x u).fixed κ j = none) : w.fixed κ j = none ∧ (κ = ι → j ≠ i) := by
    by_cases e : κ = ι
    · subst e
      by_cases e : j = i
      · subst e; simp [Ideal.put] at f
      · simpa [Ideal.put, update_of_ne e, e] using f
    · simpa [Ideal.put, update_of_ne e, e] using f
  have far {a b : Id} (ha : a ≠ i) (hb : b ≠ i) (j : Id) : (min a b, max a b) ≠ (min i j, max i j) := fun e =>
    (pair_cases e).elim (fun e => ha e.1) fun e => hb e.2
  refine ⟨fun κ j => ?_, fun κ j => ?_, fun κ j f => ?_, fun κ a' b' f g => ?_, fun κ a' ha b' ne f nm => ?_⟩
  iterate 2
    by_cases e : κ = ι
    · subst e
      by_cases e : j = i
      · subst e; simp [Ideal.put, add_assoc]
      · simp [Ideal.put, update_of_ne e, h.sent, h.fixed]
    · simp [Ideal.put, update_of_ne e, h.sent, h.fixed]
  · have := h.said κ j (old f).1
    by_cases e : κ = ι
    · subst e; simpa [Ideal.put, update_of_ne ((old f).2 rfl)] using this
    · simpa [Ideal.put, update_of_ne e] using this
  · have := h.fresh κ a' b' (old f).1 (old g).1
    by_cases e : κ = ι
    · subst e; rw [update_self, ← this]; exact b _ fun j _ => far ((old f).2 rfl) ((old g).2 rfl) j
    · rwa [update_of_ne e]
  have o := h.same κ a' ha b' ne (old f).1 nm
  by_cases e : κ = ι
  swap
  · simp only [Ideal.put, update_of_ne e, ← o]
    exact a _ fun j _ z => e (congrArg Prod.fst z)
  subst e
  have na := (old f).2 rfl
  by_cases e : b' = i
  · subst e
    simp only [Ideal.put, update_self, Option.mem_def, Option.some.injEq, exists_eq_left']
    rw [min_comm, max_comm] at o ⊢
    split_ifs with d
    · rw [a _ fun j _ z => d ?_, o, h.fresh κ b' a' hi (old f).1, ite_self]
      obtain rfl : a' = j := pair_inj (congrArg (fun z => (z.2.1, z.2.2.1)) z)
      exact (congrArg (·.2.2.2) z).symm
    · rw [← not_not.1 d]
      exact c a' (mem_erase.2 ⟨na, ha⟩) (by simp [h.said κ a' (old f).1])
  · simp only [Ideal.put, update_self, update_of_ne e]
    rw [a _ fun j _ z => far na e j (congrArg (fun z => (z.2.1, z.2.2.1)) z), b _ fun j _ => far na e j, o]

theorem real_plain (A : Prog (Call Id Nm M) (fun _ => M) Prop) {s : Real Id Nm M} {w : Ideal Id Nm M} {p} (h : Rel H s w p) :
    win (real H) A s ≤ win (par (Pads.real H)) (plain H A w) p := by
  induction A generalizing s w p with
  | ret a => simp only [plain, win_ret, le_refl]
  | draw q k ih => simp only [plain, win_draw]; exact mean_mono _ fun b _ => ih b h
  | ask c k ih =>
    have e (ι i) : s.2 ι i = none ↔ w.fixed ι i = none := by rw [h.sent, Option.map_eq_none_iff, h.fixed]
    cases c with
    | fix ι i n x =>
      simp only [plain, win_ask, real, e]
      by_cases c : i ∈ H ∧ w.fixed ι i = none
      swap
      · simp only [if_neg c, mean_pure, ih 0 h]
      simp only [if_pos c, win_draw, mean_map, win_par_round, Pads.real, h.fixed]
      have := share_le ι i n (fun j => ∃ n' ∈ w.said ι j, n' i ≠ n j) _ ((H.erase i).sort_nodup (· ≤ ·)) s.1 (p ι).1
        (fun j hj => by convert h.same ι i c.1 j (ne_of_mem_erase ((mem_sort _).1 hj)).symm c.2 (n j))
        (fun r => win (real H) (k 0) (r.2, update s.2 ι (update (s.2 ι) i (some (x + r.1)))))
        (fun u r => win (par (Pads.real H)) (plain H (k 0) (w.put ι i n x u)) (update p ι (r.2, update (p ι).2 i (some (x + r.1)))))
        fun u m t' T' a b d => ih 0 (h.put x u m c.2 (by simpa only [mem_sort] using a) (by simpa only [mem_sort] using b)
          (by simpa only [mem_sort] using d))
      simpa only [mem_sort, Ideal.Split] using this
    | reveal ι i =>
      simp only [plain, win_ask, real, mean_pure]
      split_ifs with c
      · rw [(e ι i).2 c]; exact ih 0 h
      · obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (mt (h.fixed ι i).1 c)
        simp only [win_par_round, Pads.real, mean_pure, update_eq_self, h.sent, hm]
        exact ih _ h
theorem claim : Claim := fun Id Nm M _ _ _ H A =>
  (real_plain A (w := .init) (p := fun _ => (fun _ => none, fun _ => none)) (by constructor <;> simp [Ideal.init])).trans <|
    (par_le (h := Pads.real H) (h' := Pads.ideal H) (fun B => le_of_eq <| by
      unfold win; rw [← Pads.real_eager _ _ ind, Pads.starts, Pads.ideal_eager _ _ ind (by simp)]) _).trans
      (plain_ideal H A .init fun _ _ => none).le
end Named
end Graupel.Keygen.Links
