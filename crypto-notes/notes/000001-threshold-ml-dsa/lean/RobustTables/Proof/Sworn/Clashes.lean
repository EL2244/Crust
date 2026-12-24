import RobustTables.Proof.Sworn.Counts

/-! # Digests rarely collide -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal Costs costs_iff)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Clashing
variable (C' : Finset p.Party) (Q : ℕ) (ν : Laws) (key : Key)

/-- The record of calls, the state of the game below and the table of all oracles. -/
abbrev St (Y : X.Ledger) (C : Finset p.Party) := Note Y C × X.State × Tab (Oracle.Val (Y := Y) (C := C))
/-- The host of the calls of the simulator, under random oracles. -/
def drawing : (z : Y.Inner C) → St Y C → PMF (Inner.Val z × St Y C) := under (under (ro (laws Y C ν)) (playing C' Q key)) noting
theorem mean_simRun {α : Type} (A : Y.Player C α) (test : X.Look α) (φ : Note Y C → ℝ≥0∞) : mean (drawn ν (simRun C' Q key A test)) (fun r => φ r.2) =
    mean (lawWith (drawing C' Q ν key) (core C' A) ([], ({}, {}, {}), fun _ => none)) fun r => φ r.2.1 := by
  rw [drawn, MoulinCores.Blur.lazy_ro, mean_map, simRun, mean_lawWith_seq]
  simp only [mean_lawWith_map, mean_const]
  rw [mean_lawWith_serve, mean_lawWith_serve]
  rfl
/-- Code of the game below leaves the further oracles as they are. -/
theorem lift_keeps {α : Type} (c : X.Whole α) (T : Tab (Oracle.Val (Y := Y) (C := C))) :
    ∀ r ∈ (lawWith (ro (laws Y C ν)) (lift c) T).support, ∀ z, r.2 (.inr z) = T (.inr z) := by
  rw [lift, lawWith_via]
  refine lawWith_inv (Inv := fun U : Tab (Oracle.Val (Y := Y) (C := C)) => ∀ z, U (.inr z) = T (.inr z)) (fun x U h r hr z => ?_) c fun _ => rfl
  rw [lawWith_call] at hr
  rw [(mem_ro _ hr).1, update_of_ne (by simp), h]
theorem drawing_more (z : Y.More C) (N s T) : drawing C' Q ν key (.inr (.inl z)) (N, s, T) =
    (ro (laws Y C ν) (.inr (.inl z)) T).map fun r => (r.1, noted z r.1 N, s, r.2) := by
  simp only [drawing, under, noting, playing, Ledger.extra, own, lawWith_map, lawWith_call, PMF.map_comp]; rfl
/-- All other calls keep the record and these oracles. -/
theorem drawing_rest {x : Y.Inner C} (hx : ∀ z, x ≠ .inr (.inl z)) (N s T) : ∀ r ∈ (drawing C' Q ν key x (N, s, T)).support,
    r.2.1 = N ∧ ∀ z, r.2.2.2 (.inr (.inl z)) = T (.inr (.inl z)) := by
  intro r hr
  rcases x with (z | x) | z | u
  · simp only [drawing, under, noting, playing, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => by show y.2 _ = _; rw [(mem_ro _ hy).1, update_of_ne (by simp)]⟩
  · simp only [drawing, under, noting, playing, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => lift_keeps ν _ T y hy _⟩
  · exact (hx z rfl).elim
  · simp only [drawing, under, noting, playing, Ledger.extra, own, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => by show y.2 _ = _; rw [(mem_ro _ hy).1, update_of_ne (by simp)]⟩

section Marks
variable {D : Type} (f : (z : Y.More C) × z.Val → Option D) (mark : Y.More C → Bool) (γ : ℝ≥0∞)
/-- The calls that `mark` marks. -/
def marked : Y.Inner C → Bool | .inr (.inl z) => mark z | _ => false
/-- Only marked oracles give digests, their calls are recorded, and a new digest meets a given one with a chance of at most `γ`. -/
structure Marks : Prop where
  off : ∀ z v, mark z = false → f ⟨z, v⟩ = none
  kept : ∀ z v N, mark z = true → noted z v N = ⟨z, v⟩ :: N
  rare : ∀ z y, mark z = true → mean (laws Y C ν (.inr (.inl z))) (fun v => ind (f ⟨z, v⟩ = some y)) ≤ γ
theorem noted_cases (z : Y.More C) (v N) : noted z v N = N ∨ noted z v N = ⟨z, v⟩ :: N := by cases z <;> first | exact .inr rfl | exact .inl rfl
/-- The marked entries are counted, and each drawn value of a marked oracle is recorded. -/
def Counted (n k : ℕ) (s : St Y C) : Prop :=
  (s.1.filter fun x => mark x.1).length + k ≤ n ∧ ∀ z v, mark z = true → s.2.2 (.inr (.inl z)) = some v → ⟨z, v⟩ ∈ s.1
variable {f mark γ ν}
theorem clash_cons {x} {N : Note Y C} (h : Clash f (x :: N)) : Clash f N ∨ x ∉ N ∧ ∃ y ∈ N, f x ≠ none ∧ f x = f y := by
  by_cases m : x ∈ N
  · obtain ⟨a, ha, b, hb, e⟩ := h
    exact .inl ⟨a, (List.mem_cons.1 ha).elim (· ▸ m) id, b, (List.mem_cons.1 hb).elim (· ▸ m) id, e⟩
  obtain ⟨a, ha, b, hb, ne, s, e⟩ := h
  rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
  exacts [(ne rfl).elim, .inr ⟨m, b, hb', s, e⟩, .inr ⟨m, a, ha', e ▸ s, e.symm⟩, .inl ⟨a, ha', b, hb', ne, s, e⟩]
theorem counted_step (h : Marks ν f mark γ) (n : ℕ) (x : Y.Inner C) (s : St Y C) (k : ℕ) (l : (marked mark x).toNat ≤ k) (i : Counted mark n k s) :
    ∀ r ∈ (drawing C' Q ν key x s).support, Counted mark n (k - (marked mark x).toNat) r.2 := by
  obtain ⟨N, s, T⟩ := s
  intro r hr
  by_cases e : ∃ z, x = .inr (.inl z)
  · obtain ⟨z, rfl⟩ := e
    rw [drawing_more] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have a := i.1
    have sub {w} (hw : w ∈ N) : w ∈ noted z y.1 N := by rcases noted_cases z y.1 N with c | c <;> simp [c, hw]
    refine ⟨?_, fun w v m e => ?_⟩
    · simp only [marked] at l a ⊢
      rcases noted_cases z y.1 N with c | c <;> rw [c]
      · omega
      · rw [List.filter_cons]
        revert l
        cases mark z <;> simp <;> omega
    · simp only [(mem_ro _ hy).1] at e
      by_cases c : w = z
      · subst c
        rw [update_self] at e
        rw [h.kept _ _ _ m, Option.some.inj e]
        exact List.mem_cons_self
      · rw [update_of_ne (by simpa using c)] at e
        exact sub (i.2 w v m e)
  · obtain ⟨a, b⟩ := drawing_rest C' Q ν key (fun z c => e ⟨z, c⟩) N s T r hr
    exact ⟨by rw [a]; have := i.1; dsimp only at this; omega, fun z v m c => a ▸ i.2 z v m ((b z).symm.trans c)⟩
theorem list_union {α β : Type} (μ : PMF α) (L : List β) (P : β → α → Prop) (h : ∀ y ∈ L, mean μ (fun v => ind (P y v)) ≤ γ) :
    mean μ (fun v => ind (∃ y ∈ L, P y v)) ≤ L.length * γ := by
  induction L with
  | nil => simp
  | cons y L ih =>
    calc _ ≤ mean μ (fun v => ind (P y v) + ind (∃ y ∈ L, P y v)) := mean_mono _ fun v _ => by
          simp only [List.mem_cons, exists_eq_or_imp]; exact ind_or_le _ _
      _ ≤ γ + L.length * γ := by
          rw [mean_add]; exact add_le_add (h y List.mem_cons_self) (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
      _ = _ := by rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
theorem clash_step (h : Marks ν f mark γ) (n : ℕ) (x : Y.Inner C) (s : St Y C) (k : ℕ) (i : Counted mark n k s) :
    mean (drawing C' Q ν key x s) (fun r => ind (Clash f r.2.1)) ≤ ind (Clash f s.1) + (marked mark x).toNat * (n * γ) := by
  obtain ⟨N, s, T⟩ := s
  by_cases e : ∃ z, x = .inr (.inl z)
  swap
  · exact mean_le _ fun r hr => le_trans (by rw [(drawing_rest C' Q ν key (fun z c => e ⟨z, c⟩) N s T r hr).1]) le_self_add
  obtain ⟨z, rfl⟩ := e
  rw [drawing_more, mean_map]
  dsimp only [marked]
  cases m : mark z with
  | false =>
    refine (mean_le _ fun r _ => ind_mono fun c => ?_).trans le_self_add
    rcases noted_cases z r.1 N with a | a <;> rw [a] at c
    · exact c
    · exact (clash_cons c).resolve_right fun ⟨_, _, _, b, _⟩ => b (h.off _ _ m)
  | true =>
    simp only [h.kept _ _ _ m, Bool.toNat_true, Nat.cast_one, one_mul]
    rcases t : T (.inr (.inl z)) with _ | v
    · rw [ro_none _ t, mean_map]
      calc _ ≤ mean (laws Y C ν (.inr (.inl z))) (fun v => ind (Clash f N) + ind (∃ y ∈ N.filter fun x => mark x.1, ∃ w, f y = some w ∧ f ⟨z, v⟩ = some w)) :=
            mean_mono _ fun v _ => (ind_mono fun c => (clash_cons c).imp_right fun ⟨_, y, hy, a, b⟩ => by
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 a
              refine ⟨y, List.mem_filter.2 ⟨hy, ?_⟩, w, b ▸ hw, hw⟩
              by_contra c
              exact a (b.trans (h.off y.1 y.2 (by simpa using c)))).trans (ind_or_le _ _)
        _ ≤ ind (Clash f N) + (N.filter fun x => mark x.1).length * γ := by
            rw [mean_add, mean_const]
            refine add_le_add le_rfl (list_union _ _ _ fun y _ => ?_)
            rcases e : f y with _ | w
            · simp
            · exact (mean_mono _ fun v _ => ind_mono fun ⟨u, a, b⟩ => Option.some.inj a ▸ b).trans (h.rare z w m)
        _ ≤ _ := by
            have : (N.filter fun x => mark x.1).length ≤ n := le_self_add.trans i.1
            gcongr
    · rw [ro_some _ t, mean_pure]
      exact (ind_mono fun c => (clash_cons c).resolve_right fun a => a.1 (i.2 z v m t)).trans le_self_add
/-- **The birthday bound on recorded calls.** -/
theorem clash_le (h : Marks ν f mark γ) {α : Type} {A : Y.Player C α} {test : X.Look α} {n : ℕ} (hA : Law.Calls (marked mark) (core C' A) n) :
    mean (drawn ν (simRun C' Q key A test)) (fun r => ind (Clash f r.2)) ≤ n * (n * γ) := by
  rw [mean_simRun C' Q ν key A test fun N => ind (Clash f N)]
  have := mean_lawWith_le_calls (h := drawing C' Q ν key) (Ψ := fun s => ind (Clash f s.1)) (Inv := Counted mark n) (counted_step C' Q key h n)
    (fun x s k _ i => clash_step C' Q key h n x s k i) hA hA (s := ([], ({}, {}, {}), fun _ => none)) ⟨by simp, nofun⟩
  simpa [Clash] using this
end Marks

def digests : Y.More C → Bool | .name .. | .sketch .. => true | _ => false
def summaries : Y.More C → Bool | .summary _ => true | _ => false
theorem one_value (D : Type) [Fintype D] [Nonempty D] (y : D) : mean (unif D) (fun v => ind (some v = some y)) ≤ (Fintype.card D : ℝ≥0∞)⁻¹ := by
  simp only [Option.some.injEq]
  rw [mean_ind_eq, unif_apply]
theorem digest_marks : Marks ν (digestOf (Y := Y) (C := C)) digests (Fintype.card Y.Dg : ℝ≥0∞)⁻¹ where
  off z v e := by cases z <;> first | rfl | cases e
  kept z v N e := by cases z <;> first | rfl | cases e
  rare z y e := by cases z <;> first | exact one_value Y.Dg y | cases e
theorem summary_marks : Marks ν (summaryOf (Y := Y) (C := C)) summaries (Fintype.card Y.Sm : ℝ≥0∞)⁻¹ where
  off z v e := by cases z <;> first | rfl | cases e
  kept z v N e := by cases z <;> first | rfl | cases e
  rare z y e := by cases z <;> first | exact one_value Y.Sm y | cases e
open Counting in
/-- Each call of the adversary makes at most one marked call, if `d + e ≤ 1` bounds those for digests and summaries. -/
theorem marked_calls {mark : Y.More C → Bool} {d e : ℕ} (de : d + e ≤ 1) (step : ∀ r g y, mark (.step r g y) = false)
    (name : ∀ j y, (mark (.name j y)).toNat ≤ d) (sketch : ∀ j y, (mark (.sketch j y)).toNat ≤ d) (summary : ∀ z, (mark (.summary z)).toNat ≤ e)
    {α : Type} {A : Y.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) : Law.Calls (marked mark) (core C' A) (h' + m) := by
  refine costs_iff.1 ((costs_core C' (a := 0) (b := 0) (d := d) (e := e) (u := 1)
    ⟨fun _ => Nat.zero_le _, rfl, fun r g y => by simp [marked, step], name, sketch, summary, fun _ => Bool.toNat_le _, Nat.zero_le _⟩
    (fun _ => le_rfl) (fun x => ?_) (weighed hA 1 1)).le (by omega))
  dsimp only
  split_ifs <;> omega
end Clashing
open Clashing

theorem clashes : Clashes := fun p X Y C C' Q ν key α A test h h' m hA => by
  rw [sq, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc]
  exact ⟨clash_le C' Q key (digest_marks ν) (marked_calls C' (d := 1) (e := 0) le_rfl (fun _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) hA),
    clash_le C' Q key (summary_marks ν) (marked_calls C' (d := 0) (e := 1) le_rfl (fun _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) hA)⟩

end RobustTables.Sworn
