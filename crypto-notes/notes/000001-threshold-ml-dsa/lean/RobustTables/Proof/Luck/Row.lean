import RobustTables.Proof.Luck.RarePlan
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Luck.RowMass
import RobustTables.Proof.Luck.RowStays
import RobustTables.Proof.Luck.RowCalls
import RobustTables.Proof.Sound.Paths

/-! # False sums pass the weights of a dispute with a small chance -/
noncomputable section
namespace RobustTables.Luck.Row
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p}

/-- All cells but the weights of disputes are fixed. -/
def Apart (z : Cell X) : Prop := ∀ d, z ≠ aft (.weights d)
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : X.Fixed)
/-- The table holds weights under which errors that are not zero have the sum zero. -/
def Hit (s : X.State) (T : Tabs X) : Prop := ∃ (d : X.Dispute) (ω : X.Weights), T (aft (.weights d)) = some ω ∧ Proper d.view ∧
  errors C' key s.1 s.2.2 (g.secrets d.view.list) d ≠ 0 ∧ dot ω (errors C' key s.1 s.2.2 (g.secrets d.view.list) d) = 0
variable {ε : ℝ} (H : Bytes → Out) (ν : Shares → PMF Pair)
/-- One call of a cell. -/
theorem cell_le (ok : X.R.Ok ε) (s : X.State) (z : Cell X) (T : Tabs X) : mean (mixed (cellLaw H ν) Apart g z T) (fun r => ind (Hit C' key g s r.2)) ≤
    ind (Hit C' key g s T) + (decide (¬ Apart z)).toNat * ENNReal.ofReal ε := by
  by_cases a : Apart z
  · rw [mixed_fixed _ _ _ a, mean_pure]; exact le_self_add
  rcases e : T z with _ | v; swap
  · rw [mixed_some _ _ _ a e, mean_pure]; exact le_self_add
  obtain ⟨d, rfl⟩ : ∃ d, z = aft (.weights d) := by simpa [Apart] using a
  rw [mixed_none _ _ _ a e, mean_map, decide_eq_true a, Bool.toNat_true, Nat.cast_one, one_mul]
  let u := errors C' key s.1 s.2.2 (g.secrets d.view.list) d
  refine (mean_mono (g' := fun ω : X.Weights => ind (Hit C' key g s T) + ind (u ≠ 0 ∧ dot ω u = 0)) _ fun ω _ => ?_).trans ?_
  · refine (ind_mono fun ⟨d', ω', h, h'⟩ => ?_).trans (ind_or_le _ _)
    dsimp only at h
    by_cases c : d' = d
    · subst c; rw [@update_self _ _ fun _ _ => propDecidable _] at h; cases h; exact .inr h'.2
    · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using c)] at h; exact .inl ⟨d', ω', h, h'⟩
  rw [mean_add, mean_const]
  refine add_le_add le_rfl ?_
  by_cases c : u = 0
  · exact (mean_le _ fun _ _ => (ind_neg fun h => h.1 c).le).trans zero_le
  · exact (mean_ind_mono _ fun _ _ h => h.2).trans (mass ok c)

/-- The host of `timed`. -/
def flagged (x : Bytes ⊕ X.Move) (s : X.State × Prop) : X.Whole (Two (fun _ => Out) Firm.Move.Reply x × X.State × Prop) :=
  (fun r => (r.1, r.2, s.2 ∧ s.1.1.InTime x)) <$> host C C' Q key x s.1
theorem timed_eq {α : Type} (A : X.Player α) : timed C C' key Q A = A.serve (flagged C C' Q key) (({}, {}, {}), True) := by
  unfold timed; congr 1; funext x s; cases x <;> rfl
theorem played_timed {α : Type} (A : X.Player α) : played C C' Q key A = (fun r => (r.1, r.2.1)) <$> timed C C' key Q A := by
  rw [played_eq, timed_eq]
  exact (serve_abs Prod.fst (h := flagged C C' Q key) (h' := host C C' Q key) (fun x s => by simp [flagged]) A (({}, {}, {}), True)).symm
/-- While all calls came in time, the weights in the table are those of named lists. -/
def Inv (u : (X.State × Prop) × Tabs X) : Prop := Sane C key u.1.1 ∧ (u.1.2 → ∀ d, u.2 (aft (.weights d)) ≠ none → u.1.1.1.Set d.view.list)
def cost (u : (X.State × Prop) × Tabs X) : ℝ≥0∞ := ind (u.1.2 ∧ Hit C' key g u.1.1 u.2)
variable {C C' Q key g H ν}
theorem may_set {x : Bytes ⊕ X.Move} {s : X.State} (hs : Sane C key s) (ht : s.1.InTime x) {y d} (e : x = .inr (.late y)) (h : May s.2.1 y d) :
    s.1.Set d.view.list := by
  subst e
  cases y with
  | ask z => cases z <;> first | exact h.elim | (cases h; exact ht)
  | judge j c => cases c <;> first | exact h.elim | (cases h; exact ht)
  | dispute j n _ _ _ =>
    obtain ⟨a, e, e'⟩ := h
    have l := (hs.called j _ (hs.seen j n a e).2.1).1
    have names {y} (h : s.2.1.desk.named y ≠ none) : s.1.names y ≠ none := by
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h; rw [hs.desk y m e]; simp
    rw [e']; exact ⟨names l.1, fun y hy => names (l.2 y hy)⟩
  | _ => exact h.elim
theorem new_set {x : Bytes ⊕ X.Move} {s : X.State} {T : Tabs X} (hs : Sane C key s) (ht : s.1.InTime x)
    (hT : ∀ d, T (aft (.weights d)) ≠ none → s.1.Set d.view.list) {r} (hr : r ∈ (lawWith (mixed (cellLaw H ν) Apart g) (host C C' Q key x s) T).support) :
    ∀ d, r.2 (aft (.weights d)) ≠ none → s.1.Set d.view.list := fun d hd => by
  by_contra c
  have := new_mixed (K := fun z => ∃ d : X.Dispute, z = aft (.weights d) ∧ ¬ s.1.Set d.view.list) (Prog.Calls.law
    (host_calls C C' Q key (fun z h => (of_decide_eq_true h).imp fun _ h => h.1) x s fun y d e h => by
      rw [decide_eq_false]; · rfl
      rintro ⟨d', e', n⟩; cases e'; exact n (may_set hs ht e h))) hr _ ⟨d, rfl, c⟩
  exact c (hT d (this ▸ hd))
section
variable (keeps : Sound.Keeps) (fine : X.Fine C C' ε)
include keeps fine
theorem kept {x : Bytes ⊕ X.Move} {s : X.State} {T : Tabs X} (hs : Sane C key s) {r}
    (hr : r ∈ (lawWith (mixed (cellLaw H ν) Apart g) (host C C' Q key x s) T).support) : Sane C key r.1.2 ∧ Later s r.1.2 :=
  (keeps p X C C' Q ε key _ fine).2 x s r.1.1 r.1.2 (mem_fixed_laid hr (Grown.refl _)) hs
theorem inv_step (x : Bytes ⊕ X.Move) (u : (X.State × Prop) × Tabs X) (hu : Inv C key u) :
    ∀ r ∈ (under (mixed (cellLaw H ν) Apart g) (flagged C C' Q key) x u).support, Inv C key r.2 := by
  intro r hr
  obtain ⟨_, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
  have k := kept keeps fine hu.1 hy
  exact ⟨k.1, fun f d hd => set_later k.2 (new_set hu.1 f.2 (hu.2 f.1) hy d hd)⟩
theorem cost_step (x : Bytes ⊕ X.Move) (u : (X.State × Prop) × Tabs X) (hu : Inv C key u) :
    mean (under (mixed (cellLaw H ν) Apart g) (flagged C C' Q key) x u) (fun r => cost C' key g r.2) ≤
      cost C' key g u + (tries x).toNat * ENNReal.ofReal ε + (others x).toNat * ENNReal.ofReal ε := by
  rw [under, mean_map, flagged, mean_lawWith_map]
  by_cases f : u.1.2 ∧ u.1.1.1.InTime x; swap
  · exact (mean_le _ fun _ _ => (ind_neg fun h => f h.1).le).trans zero_le
  have n : Law.Calls (fun z : Cell X => decide (¬ Apart z)) (host C C' Q key x u.1.1) ((tries x).toNat + (others x).toNat) :=
    Prog.Calls.law (host_calls C C' Q key (fun z h => by simpa [Apart] using h) x _ fun y d e _ => by
      subst e; refine (Bool.toNat_le _).trans ?_; simp only [tries, others]; cases Firm.Move.Tries (.late y) <;> simp)
  have b := mean_lawWith_le_calls (h := mixed (cellLaw H ν) Apart g) (Ψ := fun T => ind (Hit C' key g u.1.1 T)) (Inv := fun _ _ => True)
    (c := fun _ => false) (n := 0) (fun _ _ _ _ _ _ _ => trivial) (fun z T _ _ _ => cell_le C' key g H ν fine.ok.rings u.1.1 z T) n
    (Prog.Calls.none _ _).law (s := u.2) trivial
  refine (mean_mono _ fun r hr => ind_mono fun h => ?_).trans (b.trans ?_)
  · obtain ⟨d, ω, e, v, h⟩ := h.2
    have k := kept keeps fine hu.1 hr
    rw [errors_eq C' hu.1 k.2 (new_set hu.1 f.2 (hu.2 f.1) hr d fun c => by cases e.symm.trans c) v] at h
    exact ⟨d, ω, e, v, h⟩
  · rw [Nat.cast_add, add_mul, ← add_assoc]
    exact add_le_add (add_le_add (ind_mono fun h => ⟨f.1, h⟩) le_rfl) le_rfl
end

theorem any_true {β : Type} {g : X.Fixed} {l : List β} {t : β → X.Whole Prop} {y : Prop} (h : y ∈ (fixed g (anyOf l t)).support) (hy : y) :
    ∃ b ∈ l, ∃ a ∈ (fixed g (t b)).support, a := by
  obtain ⟨v, hv, rfl⟩ := mem_fixed_map.1 h
  obtain ⟨a, ha, e⟩ := hy
  rw [mem_fixed_mapM] at hv; clear h
  induction hv with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, _, h, e⟩
    · obtain ⟨b, hb, r⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩
theorem secrets_eq {g : X.Fixed} {v : View p} {u} (h : u ∈ (fixed (fun z => g (.inl z)) (secrets (X := X) v)).support) : u = g.secrets v.list := by
  simp only [secrets, fixed_lift, secretsOf, look, mem_fixed_bind, mem_fixed_call, mem_fixed_pure, mem_fixed_each] at h
  obtain ⟨_, rfl, k, hk, rfl⟩ := h
  exact Prod.ext rfl (funext hk)
/-- The test holds only on a hit in the table. -/
theorem hit_of_luck {L : X.Log} {s : X.State} {T : Tabs X} (hL : Read C Apart L T) {r}
    (hr : r ∈ (lawWith (mixed (cellLaw H ν) Apart g) (rowLuck C C' key L s) T).support) (h : r.1) : Hit C' key g s T := by
  have G := grown_mixed hr
  obtain ⟨b, hb, a, ha, t⟩ := any_true (mem_fixed_laid hr (Grown.refl _)) h
  split at ha
  next S c =>
    obtain ⟨j, hj, a, ha, t⟩ := any_true ha t
    split at ha
    next d mine ψ e =>
      simp only [fixed_lift, mem_fixed_bind, mem_fixed_pure, asked, mem_fixed_own] at ha
      obtain ⟨u, hu, _, rfl, rfl⟩ := ha
      obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 ((hL.row S c hb j (mem_toList.1 hj) d mine ψ e).resolve_left fun h => h d rfl)
      have e1 : laid Apart g r.2 (aft (.weights d)) = ω := by simp only [laid, if_neg (fun h : Apart (aft (.weights d)) => h d rfl), G _ _ hω, Option.getD_some]
      have e2 : Fixed.secrets (laid Apart g r.2) d.view.list = g.secrets d.view.list := by
        have (z : Table X.R) : Fixed.table (laid Apart g r.2) z = g.table z := if_pos fun _ h => by cases h
        simp only [Fixed.secrets, this]
      rw [secrets_eq hu, e2, e1] at t
      exact ⟨d, ω, hω, t⟩
    next => exact (mem_fixed_pure.1 ha ▸ t).elim
  next => exact (mem_fixed_pure.1 ha ▸ t).elim
end RobustTables.Luck.Row

namespace RobustTables.Luck
open Common Common.KeyOnly MoulinTables Firm Row
theorem rareRow_of (keeps : Sound.Keeps) (timely : Sound.Timely) (logged : Logged) : Sound.RareRow := by
  intro p X C C' Z Q ε H ν key next n h h' m fine calls
  have ε0 : 0 ≤ ε := le_trans (by unfold MoulinCores.bits; positivity) fine.ok.salts
  rw [chance, flat, ← mean_ind_true]
  refine lazy_le_mixed _ Row.Apart _ _ fun g => ?_
  rw [mean_lawWith_seq]
  have lg := logged p X C C' Z Q key next n h h' m (cellLaw H ν) Row.Apart g calls
  rw [played_timed] at lg ⊢
  rw [mean_lawWith_map]
  refine (mean_mono (g' := fun r => cost C' key g (r.1.2, r.2)) _ fun r hr => ?_).trans ?_
  · have f := timely p X C C' Z Q ε _ key next n fine _ (mem_fixed_laid hr (Grown.refl _))
    exact mean_le _ fun y hy => ind_mono fun t => ⟨f, hit_of_luck (lg _ (mem_lawWith_map.2 ⟨r, hr, rfl⟩)).1 hy t⟩
  · rw [timed_eq, mean_lawWith_serve]
    refine (mean_le_two (Ψ := cost C' key g) (inv_step keeps fine) (cost_step keeps fine) (calls_tries calls) (calls_others calls)
      ⟨(keeps p X C C' Q ε key g fine).1, fun _ _ h => (h rfl).elim⟩).trans (le_of_eq ?_)
    rw [cost, ind_neg (fun ⟨_, _, _, h, _⟩ => by cases h), zero_add, ← add_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ← Nat.cast_add,
      ENNReal.ofReal_natCast]
end RobustTables.Luck
