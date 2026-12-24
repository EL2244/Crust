import Gyre.Party.Proof.SeedProject
import Gyre.Party.Proof.SeedLazyTop
/-! # Project: early draws as fresh ones, and the lazy table as a whole one -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {α σ : Type}

theorem both_ext {f f' : (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h h' : Move → σ → PMF (Except Abort Bytes × σ)} {u : σ}
    (e : ∀ y, f y u = f' y u) (e' : ∀ x, h x u = h' x u) (x : Move) : both f h x u = both f' h' x u := by
  cases x <;> simp only [both, e, e']
theorem both_bind {β : Type} (l : PMF β) {f : β → (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h : β → Move → σ → PMF (Except Abort Bytes × σ)}
    (x : Move) (u : σ) : (l.bind fun b => both (f b) (h b) x u) = both (fun y u => l.bind fun b => f b y u) (fun x u => l.bind fun b => h b x u) x u := by
  cases x <;> simp only [both]
theorem both_supp {f : (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h : Move → σ → PMF (Except Abort Bytes × σ)} {u : σ} {P Q : σ → Prop}
    (e : ∀ y, ∀ r ∈ (f y u).support, P r.2) (e' : ∀ x, ∀ r ∈ (h x u).support, Q r.2) (x : Move) :
    ∀ r ∈ (both f h x u).support, (∃ y, x = .hash y) ∧ P r.2 ∨ Q r.2 := by
  cases x with
  | hash y => exact fun r hr => .inl ⟨⟨y, rfl⟩, e y r hr⟩
  | _ => exact fun r hr => .inr (e' _ r hr)
/-- The draws of early moves may be drawn at the start, for any host with a count of moves. -/
theorem early_late {a : ℕ} (f : (x : Label × Input) → σ → PMF (x.1.Out × σ)) (F : Move → σ → Seed × Draw p → Except Abort Bytes × σ)
    (m : σ → ℕ) (hf : ∀ y u, ∀ r ∈ (f y u).support, m r.2 = m u) (hF : ∀ x u w, m (F x u w).2 = m u + 1)
    (𝒜 : Prog Move Move.Reply α) (u : σ) (Φ : α × σ → ℝ≥0∞) :
    mean (lawWith (both f fun x u => (unif (Seed × Draw p)).map (F x u)) 𝒜 u) Φ = mean (unif (Early p a)) fun k =>
      mean (lawWith (both f fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w)) 𝒜 u) Φ := by
  have sp (k : Early p a) (x u) := both_supp (f := f) (h := fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w)) (u := u)
    (P := fun t => m t = m u) (Q := fun t => m t = m u + 1) (hf · u)
    (fun x r hr => by obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hF ..) x
  have agree (k k' : Early p a) (x u) (h : ∀ i : Fin a, m u = i.val → k i = k' i) :
      both f (fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w)) x u =
        both f (fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k' (m u) w)) x u := by
    have e : timed k (m u) = timed k' (m u) := by
      funext w; unfold timed; split
      · exact h _ rfl
      · rfl
    exact both_ext (fun _ => rfl) (fun x => by simp only [e]) x
  refine Gyre.Links.drawn_late (fun k : Early p a => both f fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w))
    (fun u => {i : Fin a | i.val < m u}) _ (fun k x s r hr i hi => ?_) (fun k k' x s e => agree k k' x s fun i hi => e i (by simp [hi]))
    (fun k k' x s r e => ?_) (fun x s => ?_) Φ 𝒜 u
  · have := sp k x s r hr; simp only [Set.mem_ofPred_eq] at hi ⊢; omega
  · by_cases hx : ∃ y, x = .hash y
    · obtain ⟨y, rfl⟩ := hx; simp only [both]
    by_cases h : ∀ i : Fin a, m s = i.val → k i = k' i
    · rw [agree k k' x s h]
    push Not at h; obtain ⟨i, hi, ne⟩ := h
    by_contra c
    have z (k : Early p a) (h0) : m r.2 = m s + 1 := (sp k x s r ((PMF.mem_support_iff ..).2 h0)).elim (fun h => absurd h.1 hx) id
    have : m r.2 = m s + 1 := by
      by_contra n
      exact c ((not_not.1 fun h => n (z k h)).trans (not_not.1 fun h => n (z k' h)).symm)
    exact ne (e i (by simp [this, ← hi]))
  · rw [both_bind]
    refine both_ext (fun _ => (PMF.bind_const _ _).symm) (fun x => ext_mean fun φ => ?_) x
    simp only [mean_map, mean_bind]
    by_cases hm : m s < a
    · simp only [timed, dif_pos hm, mean_const]
      exact (mean_unif_eval (P := Fin a) (V := Seed × Draw p) ⟨m s, hm⟩ fun w => φ (F x s w)).symm
    · simp only [timed, dif_neg hm, mean_const]
variable (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids : Fin p.N → Seed)
def dFresh (x : Move) (t : DS p) := (unif (Seed × Draw p)).map fun w => dMove κ g H E Ends wide ids x t w.2
def dRead (s : Pt → Seed32) (x : Label × Input) (t : DS p) : x.1.Out × DS p :=
  (reply (merge g (fill t.2.1 s)) t.1 x, (t.1, touch t.2.1 (fill t.2.1 s) x, t.2.2))
/-- The game with drawn secrets on the whole table, with all coins of links drawn at the record. -/
def whole' (s : Pt → Seed32) := both (σ := Drawn.State p) (fun x u => .pure (reply (merge g s) u x, u)) fun x u =>
  (unif (Seed × Draw p)).map fun w => apply κ g H E Ends wide ids x u w.2
theorem reply_congr {G G' : Table} (u : Drawn.State p) (x) (h : G x = G' x) : reply G u x = reply G' u x := by
  obtain ⟨l, b⟩ := x; cases l <;> simp only [reply, h]
theorem read_agree {s s' : Pt → Seed32} {x} {t : DS p} {r} (hr : dRead g s x t = r) (h : Agree (dom r.2.2.1) s s') : dRead g s' x t = r := by
  subst hr
  have a : Agree (dom (touch t.2.1 (fill t.2.1 s) x)) (fill t.2.1 s) (fill t.2.1 s') := fun y hy => by
    simp only [fill]; cases e : t.2.1 y; exact h y hy; rfl
  unfold dRead; rw [reply_congr _ x (merge_congr g x a), touch_congr x a]
theorem table_late (𝒜 : Prog Move Move.Reply α) (t : DS p) (Φ : α × DS p → ℝ≥0∞) :
    mean (lawWith (both (dHash g) (dFresh κ g H E Ends wide ids)) 𝒜 t) Φ = mean (unif (Pt → Seed32)) fun s =>
      mean (lawWith (both (fun x t => .pure (dRead g s x t)) (dFresh κ g H E Ends wide ids)) 𝒜 t) Φ := by
  refine Gyre.Links.drawn_late (fun s => both (fun x t => .pure (dRead g s x t)) (dFresh κ g H E Ends wide ids)) (fun t => dom t.2.1) _
    (fun s x v r hr => ?_) (fun s s' x v e => ?_) (fun s s' x v r e => ?_) (fun x v => ?_) Φ 𝒜 t
  · refine (both_supp (P := fun t => dom v.2.1 ⊆ dom t.2.1) (Q := fun t => dom v.2.1 ⊆ dom t.2.1) (fun y r hr => ?_) (fun x r hr => ?_) x r hr).elim (·.2) id
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact keep_dom_touch _ _ _
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact fun _ h => h
  · have f : fill v.2.1 s = fill v.2.1 s' := funext fun y => by
      simp only [fill]; cases h : v.2.1 y; exact e y (by simp [dom, h]); rfl
    exact both_ext (fun y => by simp only [dRead, f]) (fun _ => rfl) x
  · cases x with
    | hash y =>
      simp only [both, PMF.pure_apply]
      congr 1; exact propext ⟨fun h => (read_agree g h.symm e).symm, fun h => (read_agree g h.symm fun y hy => (e y hy).symm).symm⟩
    | _ => simp only [both]
  · rw [both_bind]; exact both_ext (fun y => (PMF.bind_pure_comp _ _).symm) (fun _ => (PMF.bind_const _ _).symm) x
theorem read_whole (s : Pt → Seed32) (𝒜 : Prog Move Move.Reply α) (t : DS p) (c : Cons s t.2.1) (φ : α → Drawn.State p → Prop) :
    mean (lawWith (both (fun x t => .pure (dRead g s x t)) (dFresh κ g H E Ends wide ids)) 𝒜 t) (fun r => ind (φ r.1 r.2.1)) ≤
      mean (lawWith (whole' κ g H E Ends wide ids s) 𝒜 t.1) fun r => ind (φ r.1 r.2) := by
  refine mean_le_of_coupled (runs_rel (Inv := fun (t : DS p) (u : Drawn.State p) => t.1 = u ∧ Cons s t.2.1) (fun x t u h => ?_) 𝒜 ⟨rfl, c⟩)
    (fun _ => ind_le_one _) fun a b h => by rw [h.1, h.2.1]
  obtain ⟨rfl, c⟩ := h
  cases x with
  | hash y => simp only [whole', both, dRead, fill_cons c]; exact Coupled.pure ⟨rfl, rfl, cons_touch c y⟩
  | _ =>
    simp only [whole', both, dFresh]
    refine Coupled.map ((Coupled.refl _).mono (fun a b e => ?_) le_rfl le_rfl)
    subst e; exact ⟨rfl, rfl, c⟩
/-- The right game, on the mean over early draws, against the game on whole tables. -/
theorem right_whole {a : ℕ} (ha : a < 2 ^ 64) {𝒜 : Prog Move Move.Reply α} (hc : 𝒜.Calls (fun x => !(x matches .hash _)) a)
    (kem : Fin p.N → Seed) (φ : α → Drawn.State p → Prop) (hφ : ∀ y s, φ y (reseed 0 s) → φ y s) :
    mean (unif (Early p a)) (fun k => mean (lawWith (right κ g H E Ends wide ids k) 𝒜 (.start kem)) fun r => ind (φ r.1 r.2.st)) ≤
      mean (unif (Pt → Seed32)) fun s => mean (lawWith (whole' κ g H E Ends wide ids s) 𝒜 (blank kem)) fun r => ind (φ r.1 r.2) := by
  refine (mean_mono _ fun k _ => right_dk κ g H E Ends wide ids ha k hc kem φ hφ).trans ?_
  have e := early_late (a := a) (dHash g) (fun x t w => dMove κ g H E Ends wide ids x t w.2) (fun t : DS p => t.2.2)
    (fun y u r hr => by obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl) (fun _ _ _ => rfl) 𝒜 (blank kem, fun _ => none, 0)
    fun r => ind (φ r.1 r.2.1)
  refine e.symm.le.trans ((table_late κ g H E Ends wide ids 𝒜 _ _).le.trans (mean_mono _ fun s _ => ?_))
  exact read_whole κ g H E Ends wide ids s 𝒜 (blank kem, fun _ => none, 0) (fun _ _ h => by cases h) φ
end Gyre.Party.Seeds
