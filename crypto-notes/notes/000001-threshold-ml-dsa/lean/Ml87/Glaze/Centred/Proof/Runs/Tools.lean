import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Centred.Proof.Keys.Algebra
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
-- A copy of `Glaze.Centred.Proof.Runs.Tools` at the constants of ML-DSA-87.
/-! # Honest key generation: what all results of a run meet, loops, early draws and fixed oracles -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open Gyre.Links (closed Nil)
open scoped ENNReal
variable {Q Q' α β γ σ τ ι : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

/-- Each result of the run meets `P`, with the last state of the host. -/
def Sat (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop :=
  ∀ r ∈ (lawWith h p s).support, P r.1 r.2
section Sat
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {p : Prog Q R α} {P P' : α → σ → Prop}
theorem Sat.mono (a : Sat h p s P) (i : ∀ a s, P a s → P' a s) : Sat h p s P' := fun r hr => i _ _ (a r hr)
theorem sat_true : Sat h p s fun _ _ => True := fun _ _ => trivial
theorem sat_pure {a : α} : Sat h (pure a) s P ↔ P a s := by simp [Sat]
theorem sat_bind {f : α → Prog Q R β} {P : β → σ → Prop} : Sat h (p >>= f) s P ↔ Sat h p s fun a t => Sat h (f a) t P := by
  simp only [Sat, mem_lawWith_seq]
  exact ⟨fun a x hx r hr => a r ⟨x, hx, hr⟩, fun a r ⟨x, hx, hr⟩ => a x hx r hr⟩
theorem sat_map {f : α → β} {P : β → σ → Prop} : Sat h (f <$> p) s P ↔ Sat h p s fun a t => P (f a) t := by
  simp only [Sat, mem_lawWith_map]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem sat_sample {l : PMF α} (a : ∀ x, P x s) : Sat h (sample l) s P := fun r hr => (mem_lawWith_sample.1 hr).2 ▸ a r.1
theorem Sat.bind {f : α → Prog Q R β} {P' : β → σ → Prop} (a : Sat h p s P) (b : ∀ x t, P x t → Sat h (f x) t P') :
    Sat h (p >>= f) s P' := sat_bind.2 (a.mono b)
theorem sat_call {x : Q} {P : R x → σ → Prop} : Sat h (call x) s P ↔ ∀ r ∈ (h x s).support, P r.1 r.2 := by rw [Sat, lawWith_call]
theorem sat_serve {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {t : τ} {P : α × σ → τ → Prop} :
    Sat g (p.serve k s) t P ↔ Sat (Common.under g k) p (s, t) fun a u => P (a, u.1) u.2 := by
  simp only [Sat, lawWith_serve, PMF.mem_support_map_iff]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem sat_under {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Q} {t : τ}
    {P : R x → σ × τ → Prop} : Sat (Common.under g k) (call x) (s, t) P ↔ Sat g (k x s) t fun a u => P a.1 (a.2, u) := by
  simp only [Sat, lawWith_call, Common.under, PMF.mem_support_map_iff]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem sat_via {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → Prog Q' R' (R x)} {t : τ} {P : α → τ → Prop} :
    Sat g (p.via k) t P ↔ Sat (fun x t => lawWith g (k x) t) p t P := by rw [Sat, lawWith_via, Sat]
/-- A loop: step `k` gives `P k`, and the other steps keep it. -/
theorem sat_each {f : Fin n → Prog Q R β} (I : σ → Prop) (P : Fin n → β → σ → Prop)
    (step : ∀ k s, I s → Sat h (f k) s fun b t => I t ∧ P k b t ∧ ∀ j ≠ k, ∀ c, P j c s → P j c t) (hs : I s) :
    Sat h (each n f) s fun v t => I t ∧ ∀ k, P k (v k) t := by
  induction n generalizing I s with
  | zero => exact sat_pure.2 ⟨hs, fun k => k.elim0⟩
  | succ n ih =>
    refine (step 0 s hs).bind fun b t ⟨a, c, _⟩ => sat_bind.2 ((ih (fun t => I t ∧ P 0 b t) (fun k => P k.succ) (fun k s i =>
      (step k.succ s i.1).mono fun _ _ e => ⟨⟨e.1, e.2.2 0 (Fin.succ_ne_zero k).symm _ i.2⟩, e.2.1,
        fun j ne => e.2.2 _ fun c => ne (Fin.succ_injective _ c)⟩) ⟨a, c⟩).mono fun v t e => sat_pure.2 ⟨e.1.1, fun k => ?_⟩)
    exact Fin.cases e.1.2 e.2 k
theorem sat_across [Fintype ι] {f : ι → Prog Q R β} (I : σ → Prop) (P : ι → β → σ → Prop)
    (step : ∀ k s, I s → Sat h (f k) s fun b t => I t ∧ P k b t ∧ ∀ j ≠ k, ∀ c, P j c s → P j c t) (hs : I s) :
    Sat h (across f) s fun v t => I t ∧ ∀ k, P k (v k) t := by
  refine sat_map.2 ((sat_each I (fun k => P ((Fintype.equivFin ι).symm k)) (fun k s i => (step _ s i).mono fun _ _ e =>
    ⟨e.1, e.2.1, fun j ne => e.2.2 _ fun c => ne ((Fintype.equivFin ι).symm.injective c)⟩) hs).mono fun v t e => ⟨e.1, fun k => ?_⟩)
  simpa using e.2 (Fintype.equivFin ι k)
/-- The run gives `a` and leaves the state. -/
abbrev Gives (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (a : α) : Prop := Sat h p s fun b t => b = a ∧ t = s
theorem Gives.sat {a : α} (g : Gives h p s a) (e : P a s) : Sat h p s P := g.mono fun _ _ c => c.1 ▸ c.2 ▸ e
theorem gives_each {f : Fin n → Prog Q R β} {v : Fin n → β} (a : ∀ k, Gives h (f k) s (v k)) : Gives h (each n f) s v :=
  (sat_each (· = s) (fun k b _ => b = v k) (fun k _ e => by subst e; exact (a k).sat ⟨rfl, rfl, fun _ _ _ => id⟩) rfl).mono fun _ _ e => ⟨funext e.2, e.1⟩
theorem gives_across [Fintype ι] {f : ι → Prog Q R β} {v : ι → β} (a : ∀ k, Gives h (f k) s (v k)) : Gives h (across f) s v :=
  (sat_across (· = s) (fun k b _ => b = v k) (fun k _ e => by subst e; exact (a k).sat ⟨rfl, rfl, fun _ _ _ => id⟩) rfl).mono fun _ _ e => ⟨funext e.2, e.1⟩
/-- A preorder that each allowed call keeps holds across the run. -/
theorem sat_only {ok : Q → Prop} {G : σ → σ → Prop} (rf : ∀ s, G s s) (tr : ∀ a b c, G a b → G b c → G a c)
    (one : ∀ x s, ok x → ∀ r ∈ (h x s).support, G s r.2) (hp : Only ok p) : Sat h p s fun _ t => G s t := by
  induction p generalizing s with
  | ret a => exact sat_pure.2 (rf s)
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b hb) r hr
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact tr _ _ _ (one x s hp.1 y hy) (ih y.1 (hp.2 _) r hr)
end Sat

/-- The run lies beside a draw from `L`, and `P` ties the drawn value to the result and the last state. -/
def Via (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (L : PMF γ) (P : γ → α → σ → Prop) : Prop :=
  ∀ (φ : α × σ → ℝ≥0∞) (g : γ → ℝ≥0∞), (∀ a r, P a r.1 r.2 → φ r ≤ g a) → mean (lawWith h p s) φ ≤ mean L g
section Via
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {p : Prog Q R α} {L : PMF γ} {P P' : γ → α → σ → Prop} {S : α → σ → Prop}
theorem Via.mono (v : Via h p s L P) (i : ∀ a x t, P a x t → P' a x t) : Via h p s L P' := fun φ g e => v φ g fun a r c => e a r (i _ _ _ c)
theorem Via.and (v : Via h p s L P) (b : Sat h p s S) : Via h p s L fun a x t => P a x t ∧ S x t := fun φ g e =>
  (mean_congr (g' := fun r => if S r.1 r.2 then φ r else 0) _ fun r hr => (if_pos (b r hr)).symm).trans_le <| v _ g fun a r c => by
    split
    exacts [e a r ⟨c, ‹_›⟩, zero_le]
theorem Via.sat (v : Via h p s L P) : Sat h p s fun x t => ∃ a, P a x t := fun r hr => by
  by_contra no
  have := v (fun x => ind (x = r)) (fun _ => 0) fun a x c => (ind_neg fun e : x = r => no ⟨a, e ▸ c⟩).le
  rw [mean_ind_eq] at this
  exact hr (by simpa using this)
theorem Sat.via (a : Sat h p s S) : Via h p s L fun _ => S := fun _ _ e => mean_le _ fun r hr => le_mean _ fun c _ => e c r (a r hr)
theorem Sat.bind_via {f : α → Prog Q R β} {P : γ → β → σ → Prop} (a : Sat h p s S) (b : ∀ x t, S x t → Via h (f x) t L P) :
    Via h (p >>= f) s L P := fun φ g e => (mean_lawWith_seq ..).trans_le (mean_le _ fun r hr => b _ _ (a r hr) φ g e)
theorem Via.bind {f : α → Prog Q R β} {P' : γ → β → σ → Prop} (v : Via h p s L P) (b : ∀ a x t, P a x t → Sat h (f x) t (P' a)) :
    Via h (p >>= f) s L P' := fun φ g e => (mean_lawWith_seq ..).trans_le (v _ g fun a r c => mean_le _ fun y hy => e a y (b _ _ _ c y hy))
theorem via_draw {f : γ → Prog Q R α} (a : ∀ c, Sat h (f c) s (P c)) : Via h (sample L >>= f) s L P := fun _ _ e =>
  (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun c _ => mean_le _ fun r hr => e c r (a c r hr))
theorem via_fmap {f : α → β} {P : γ → β → σ → Prop} (v : Via h p s L fun a x t => P a (f x) t) : Via h (f <$> p) s L P := fun φ g e =>
  (mean_lawWith_map ..).trans_le (v _ g fun a r c => e a (f r.1, r.2) c)
theorem via_served {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {t : τ} {P : γ → α × σ → τ → Prop}
    (v : Via (Common.under g k) p (s, t) L fun c a u => P c (a, u.1) u.2) : Via g (p.serve k s) t L P := fun φ g e =>
  (mean_lawWith_serve ..).trans_le (v _ g fun a r c => e a ((r.1, r.2.1), r.2.2) c)
theorem via_pure {a : α} (e : ∀ c, P c a s) : Via h (pure a) s L P := fun _ _ i => (mean_pure ..).trans_le (le_mean _ fun c _ => i c (a, s) (e c))
theorem via_under {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Q} {t : τ} {P : γ → R x → σ × τ → Prop}
    (v : Via g (k x s) t L fun c a u => P c a.1 (a.2, u)) : Via (Common.under g k) (call x) (s, t) L P := fun φ f e => by
  rw [lawWith_call, Common.under, mean_map]; exact v _ f fun a r c => e a (r.1.1, r.1.2, r.2) c
end Via
/-- Draws for the indices of a list, in turn. -/
def turns (L : PMF γ) : List (Fin n) → (Fin n → γ) → PMF (Fin n → γ)
  | [], a => .pure a | i :: l, a => L.bind fun b => turns L l (update a i b)
theorem mean_turns (L : PMF γ) {l : List (Fin n)} (nd : l.Nodup) (a g) :
    mean (turns L l a) g = mean (each n fun _ => L) fun v => g fun i => if i ∈ l then v i else a i := by
  induction l generalizing a with
  | nil => simp [turns]
  | cons i l ih =>
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    rw [turns, mean_bind, mean_each_update _ i]
    refine congrArg _ (funext fun b => (ih nd _).trans (congrArg _ (funext fun v => congrArg g (funext fun j => ?_))))
    by_cases e : j = i
    · subst e; simp [ni]
    · simp [e]
theorem pmf_eq {p q : PMF α} (le : ∀ a, p a ≤ q a) : p = q := PMF.ext fun a => le_antisymm (le a) (not_lt.1 fun lt => by
  simpa using ENNReal.tsum_lt_tsum (by simp) le lt)
theorem le_of_not {p : PMF α} {q : PMF β} {E : α → Prop} {E' : β → Prop}
    (h : mean p (fun a => ind ¬ E a) ≤ mean q fun b => ind ¬ E' b) : mean q (fun b => ind (E' b)) ≤ mean p fun a => ind (E a) := by
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top q fun b => ¬ E' b)).1 ?_
  rw [mean_ind_add_not, ← mean_ind_add_not p E]
  gcongr

section Only
variable {P : Q → Prop} {p : Prog Q R α}
theorem only_pure {a : α} : Only P (pure a : Prog Q R α) := trivial
theorem only_sample {l : PMF α} : Only P (sample l : Prog Q R α) := fun _ _ => trivial
theorem only_call {x : Q} (h : P x) : Only P (call (R := R) x) := ⟨h, fun _ => trivial⟩
theorem only_bind {f : α → Prog Q R β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {f : α → β} (h : Only P p) : Only P (f <$> p) := only_bind h fun _ => trivial
theorem only_all (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_each {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_across [Fintype ι] {f : ι → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (across f) := only_map (only_each fun _ => h _)
theorem only_ite {c : Prop} {_ : Decidable c} {p' : Prog Q R α} (h : Only P p) (h' : Only P p') : Only P (if c then p else p') := by
  split; exacts [h, h']
theorem only_elim {o : Option β} {f : β → Prog Q R α} (h : Only P p) (h' : ∀ x, Only P (f x)) : Only P (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem only_serve {P' : Q' → Prop} (h : Only P p) {f : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s, P x → Only P' (f x s)) (s : σ) : Only P' (p.serve f s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact only_bind (e x s h.1) fun r => ih r.1 (h.2 r.1) r.2
theorem only_mono {P' : Q → Prop} (h : Only P p) (e : ∀ x, P x → P' x) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem only_via {P' : Q' → Prop} (h : Only P p) {f : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, P x → Only P' (f x)) : Only P' (p.via f) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact only_bind (e x h.1) fun r => ih r (h.2 r)
end Only

/-! ## Tables -/
section Tables
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {T : Tab V}
/-- `T'` keeps the values of `T`. -/
def Keeps (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem ro_keeps {z : Z} {r} (hr : r ∈ (ro ν z T).support) : Keeps T r.2 ∧ r.2 z = some r.1 ∧ ∀ y ≠ z, r.2 y = T y := by
  obtain ⟨a, b⟩ := mem_ro _ hr
  refine ⟨fun y v e => ?_, by rw [a, update_self], fun y ne => by rw [a, update_of_ne ne]⟩
  rw [a]; by_cases c : y = z
  · subst c; rw [update_self, b v e]
  · rwa [update_of_ne c]
theorem keeps_run (p : Prog Z V α) : Sat (ro ν) p T fun _ T' => Keeps T T' :=
  sat_only (fun _ _ _ => id) (fun _ _ _ a b z v e => b z v (a z v e)) (fun _ _ _ _ hr => (ro_keeps hr).1) (only_all p)
/-- **Early draws.** A program that runs first does not change what a later program returns. -/
theorem early (q : Prog Z V β) (p : Prog Z V α) (φ : α → ℝ≥0∞) (T : Tab V) : mean (lawWith (ro ν) p T) (fun r => φ r.1) =
    mean (lawWith (ro ν) q T) fun b => mean (lawWith (ro ν) p b.2) fun r => φ r.1 := by
  induction q generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind, ← ih, mean_const]
  | ask z k ih =>
    simp only [lawWith, mean_bind, ← ih]
    rcases e : T z with _ | v
    · rw [ro_none _ e, mean_map]; exact ro_early ν z p T e fun _ _ _ => rfl
    · rw [ro_some _ e, mean_pure]
/-- A loop whose steps read new points of the table gives independent draws. -/
theorem law_each {f : Fin n → Prog Z V β} {L : Fin n → PMF β} (New : Fin n → Tab V → Prop)
    (law : ∀ k T φ, New k T → mean (lawWith (ro ν) (f k) T) (fun r => φ r.1) = mean (L k) φ)
    (keep : ∀ j k T, j ≠ k → New k T → Sat (ro ν) (f j) T fun _ T' => New k T') (hT : ∀ k, New k T) (φ) :
    mean (lawWith (ro ν) (each n f) T) (fun r => φ r.1) = mean (each n L) φ := by
  induction n generalizing T with
  | zero => exact (mean_pure ..).trans (mean_pure ..).symm
  | succ n ih =>
    simp only [each_succ, mean_lawWith_seq, mean_lawWith_pure, mean_bind', mean_pure']
    refine .trans (mean_congr _ fun r hr => ?_) (law 0 T (fun a => mean (each n fun k => L k.succ) fun v => φ (Fin.cons a v)) (hT 0))
    exact ih (fun k => New k.succ) (fun k => law k.succ) (fun j k T ne => keep _ _ T fun c => ne (Fin.succ_injective _ c))
      (fun k => keep 0 k.succ T (Fin.succ_ne_zero k).symm (hT _) r hr) fun v => φ (Fin.cons r.1 v)
theorem law_across [Fintype ι] {f : ι → Prog Z V β} {L : ι → PMF β} (New : ι → Tab V → Prop)
    (law : ∀ k T φ, New k T → mean (lawWith (ro ν) (f k) T) (fun r => φ r.1) = mean (L k) φ)
    (keep : ∀ j k T, j ≠ k → New k T → Sat (ro ν) (f j) T fun _ T' => New k T') (hT : ∀ k, New k T) (φ) :
    mean (lawWith (ro ν) (across f) T) (fun r => φ r.1) = mean (indep L) φ := by
  rw [across, mean_lawWith_map, indep, mean_map]
  exact law_each (fun k => New ((Fintype.equivFin ι).symm k)) (fun k => law _)
    (fun j k T ne => keep _ _ T fun c => ne ((Fintype.equivFin ι).symm.injective c)) (fun k => hT _) fun v => φ (v ∘ Fintype.equivFin ι)
/-- A program that does not call the points of `P` leaves them empty. -/
theorem sat_off {p : Prog Z V α} (P : Z → Prop) (hp : Only (¬ P ·) p) (hT : ∀ z, P z → T z = none) :
    Sat (ro ν) p T fun _ T' => ∀ z, P z → T' z = none :=
  (sat_only (G := fun T T' : Tab V => (∀ z, P z → T z = none) → ∀ z, P z → T' z = none) (fun _ => id) (fun _ _ _ a b c => b (a c))
    (fun _ _ n _ hr f z d => ((ro_keeps hr).2.2 z fun e => n (e ▸ d)).trans (f z d)) hp).mono fun _ _ a => a hT
theorem mean_sat {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {f : α → Prog Q R β} {s φ y} {P : α → σ → Prop}
    (a : Sat h p s P) (b : ∀ x t, P x t → mean (lawWith h (f x) t) φ = y) : mean (lawWith h (p >>= f) s) φ = y := by
  rw [mean_lawWith_seq]; exact (mean_congr _ fun r hr => b _ _ (a r hr)).trans (mean_const ..)
theorem mean_call {z : Z} (h : T z = none) (φ) : mean (lawWith (ro ν) (call z) T) (fun r => φ r.1) = mean (ν z) φ := by
  rw [lawWith_call, ro_none _ h, mean_map]

/-! ## Fixed oracles that fit a table -/
/-- The host of the fixed oracles `g`. -/
def fix (g : (z : Z) → V z) (z : Z) (_ : Unit) : PMF (V z × Unit) := .pure (g z, ())
/-- `P` holds for all oracles that have the values of the table. -/
def Ever (T : Tab V) (P : ((z : Z) → V z) → Prop) : Prop := ∀ g : (z : Z) → V z, (∀ z v, T z = some v → g z = v) → P g
variable {T' : Tab V} {P P' : ((z : Z) → V z) → Prop}
theorem Ever.keep (e : Ever T P) (k : Keeps T T') : Ever T' P := fun g f => e g fun z v c => f z v (k z v c)
theorem Ever.and (e : Ever T P) (e' : Ever T P') : Ever T fun g => P g ∧ P' g := fun g f => ⟨e g f, e' g f⟩
theorem Ever.mono (e : Ever T P) (i : ∀ g, P g → P' g) : Ever T P' := fun g f => i g (e g f)
theorem Ever.some (ν : (z : Z) → PMF (V z)) (e : Ever T P) : ∃ g, P g :=
  ⟨fun z => (T z).getD (ν z).support_nonempty.some, e _ fun z v c => by rw [c]; rfl⟩
theorem Keeps.trans {T'' : Tab V} (a : Keeps T T') (b : Keeps T' T'') : Keeps T T'' := fun z v e => b z v (a z v e)
theorem gives_fix (g : (z : Z) → V z) (z : Z) : Gives (fix g) (call z) () (g z) := sat_call.2 fun r hr => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
theorem sat_fit {p : Prog Z V α} (g) {S : α → Prop} (h : Sat (fix g) p () fun a _ => S a) :
    Sat (ro ν) p T fun a T' => (∀ z v, T' z = some v → g z = v) → S a := by
  induction p generalizing T with
  | ret a => exact sat_pure.2 fun _ => sat_pure.1 h
  | draw l k ih =>
    intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (fun y hy => h y ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hy⟩)) r hr
  | ask z k ih =>
    intro r hr f; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have e : g z = y.1 := f z _ (keeps_run _ r hr z _ (ro_keeps hy).2.1)
    exact ih y.1 (fun x hx => h x ((PMF.mem_support_bind_iff ..).2 ⟨(g z, ()), (PMF.mem_support_pure_iff ..).2 rfl, e ▸ hx⟩)) r hr f
/-- **What holds under all fixed oracles holds under random oracles**, for the oracles that fit the last table. -/
theorem sat_ever {p : Prog Z V α} {S : ((z : Z) → V z) → α → Prop} (pre : Ever T P) (h : ∀ g, P g → Sat (fix g) p () fun a _ => S g a) :
    Sat (ro ν) p T fun a T' => Keeps T T' ∧ Ever T' fun g => P g ∧ S g a :=
  fun r hr => have k := keeps_run p r hr; ⟨k, fun g f => have a := pre.keep k g f; ⟨a, sat_fit g (h g a) r hr f⟩⟩
end Tables

/-! ## Programs with no calls -/
section Closed
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ}
theorem lawWith_closed (p : Prog Empty Nil α) : lawWith h (closed p) s = (Env.closed.law p).map (·, s) := by
  rw [Env.closed, Env.law_fixed]
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih =>
    show l.bind (fun b => lawWith h (closed (k b)) s) = (l.bind fun b => fixed _ (k b)).map _
    rw [PMF.map_bind]; exact congrArg _ (funext ih)
  | ask x k ih => exact x.elim
theorem sat_closed {p : Prog Empty Nil α} {P} (a : ∀ x ∈ (Env.closed.law p).support, P x s) : Sat h (closed p) s P := fun r hr => by
  rw [lawWith_closed, PMF.mem_support_map_iff] at hr
  obtain ⟨x, m, rfl⟩ := hr
  exact a x m
theorem via_closed (p : Prog Empty Nil α) (g : (x : Q) → Prog Q' R' (R x)) : (closed p : Prog Q R α).via g = closed p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact x.elim
theorem only_closed {P : Q → Prop} (p : Prog Empty Nil α) : Only P (closed p : Prog Q R α) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact x.elim
theorem closed_bind (p : Prog Empty Nil α) (f : α → Prog Empty Nil β) :
    Env.closed.law (p >>= f) = (Env.closed.law p).bind fun a => Env.closed.law (f a) := by
  simp only [Env.closed, Env.law_fixed]
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed _ (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact x.elim
theorem each_closed (p : Prog Empty Nil α) : (each n fun _ => closed p : Prog Q R _) = closed (each n fun _ => p) := (Common.via_each ..).symm
theorem mean_closed_seq (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Empty Nil α) (f : α → Prog Q R β) (s φ) :
    mean (lawWith h (closed p >>= f) s) φ = mean (Env.closed.law p) fun a => mean (lawWith h (f a) s) φ := by
  rw [mean_lawWith_seq, lawWith_closed, mean_map]
theorem each_support {p : Prog Empty Nil α} {v} (m : v ∈ (Env.closed.law (each n fun _ => p)).support) (i) : v i ∈ (Env.closed.law p).support :=
  (sat_each (h := fun x : Empty => (x.elim : Unit → PMF (Nil x × Unit))) (s := ()) (f := fun _ => closed p) (fun _ => True) (fun _ b _ => b ∈ (Env.closed.law p).support)
    (fun _ _ _ => sat_closed fun _ m => ⟨trivial, m, fun _ _ _ => id⟩) trivial (v, ())
    (by rw [each_closed, lawWith_closed]; exact (PMF.mem_support_map_iff ..).2 ⟨v, m, rfl⟩)).2 i
end Closed

end Glaze.Game.Generated.Runs
