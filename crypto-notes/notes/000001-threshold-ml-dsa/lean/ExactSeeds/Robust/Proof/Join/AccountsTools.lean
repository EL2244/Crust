import ExactSeeds.Robust.Proof.Join.AccountsPull
/-! Laws of the host below the parties, the calls of the parties, and two summaries with one digest. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open RobustTools (Extra Checks Accounting)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet quiet_foldlM quiet_via)
open Robust.Proof.Acc (quiet_memory quiet_code front_calls quiet_talk)
open scoped ENNReal

section General
variable {Q α σ τ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {Inv Bad : σ → Prop}
/-- Two hosts that agree under an invariant give one mean, until a mark that stays. -/
theorem upto (same : ∀ x s, Inv s → ¬ Bad s → h x s = h' x s) (keep : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2 ∧ (Bad s → Bad r.2))
    (F : α × σ → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) (p : Prog Q R α) {s : σ} (i : Inv s) :
    mean (lawWith h p s) F ≤ mean (lawWith h' p s) fun r => if Bad r.2 then 1 else F r := by
  by_cases b : Bad s
  · refine (mean_le_one _ hF).trans (le_mean _ fun r hr => ?_)
    rw [if_pos (lawWith_inv (Inv := fun s => Inv s ∧ Bad s) (fun x s k r hr => ⟨(keep x s k.1 r hr).1, (keep x s k.1 r hr).2 k.2⟩) p ⟨i, b⟩ r hr).2]
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [mean_lawWith_pure, if_neg b, le_refl]
  | hs β l k ih => simp only [mean_lawWith_sample_seq]; exact mean_mono _ fun a _ => ih a i b
  | hc x k ih =>
    simp only [mean_lawWith_call_seq, same x s i b]
    refine mean_mono _ fun r hr => ?_
    by_cases b' : Bad r.2
    · refine (mean_le_one _ hF).trans (le_mean _ fun y hy => ?_)
      rw [if_pos (lawWith_inv (Inv := fun s => Inv s ∧ Bad s) (fun x s k r hr => ⟨(keep x s k.1 r hr).1, (keep x s k.1 r hr).2 k.2⟩) _
        ⟨(keep x s i r hr).1, b'⟩ y hy).2]
    · exact ih r.1 (keep x s i r hr).1 b'
/-- A map of states that the steps respect under an invariant. -/
theorem abs_inv (f : σ → τ) {g : (x : Q) → τ → PMF (R x × τ)} (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, f r.2)) = g x (f s))
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (i : Inv s) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith h p s) (fun r => φ (r.1, f r.2)) = mean (lawWith g p (f s)) φ := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [mean_lawWith_pure]
  | hs β l k ih => simp only [mean_lawWith_sample_seq]; exact mean_congr _ fun a _ => ih a i
  | hc x k ih =>
    simp only [mean_lawWith_call_seq, ← e x s i, mean_map]
    exact mean_congr _ fun r hr => ih r.1 (keep x s i r hr)
end General

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {μ hid hid' : G.Streams} {st : J.State}

theorem low_oracle (z : J.Hash) (w : Low J) : lawWith (low J) (oracle' z) w = (ro J.laws (.inr z) w.2).map fun r => (r.1, w.1, r.2) :=
  lawWith_call ..
theorem low_tables (w : Low J) : lawWith (low J) tables w = .pure (w.tables, w) := lawWith_call ..

theorem host_streams {σ σ' : J.State → G.H → G.Streams} (e : ∀ (st : J.State) i, st.store a s σ i = st.store a s σ' i) (x : J.Calls) :
    Setup.host H a s hid σ x st = Setup.host H a s hid σ' x st := by
  have A (st : J.State) (i y) : acts H a s σ st i y = acts H a s σ' st i y := by
    unfold acts side
    rw [e]
  rcases x with (_ | _ | _) | x
  iterate 3 rfl
  cases x
  case approve | reply | closeRun | restart => exact A ..
  case run i r => exact congrArg (Option.elim (own _ r) _) (funext fun x => congrArg (ite _ · _) (A ..))
  case audit | closeAttempt | drop => exact congrArg (Option.elim _ _) (funext fun x => A ..)
  case account j l =>
    have k (σ : J.State → G.H → G.Streams) : Setup.host H a s hid σ (.inr (.account j l)) st =
        (fun y => (y.1.elim .refused .proved, st.put j { st.party j with notes := y.2 })) <$>
          account oracle' (a, image a.2 s) (st.party j).books (st.party j).notes j l fun g S => Checks.prove S (fun r g e => oracle' (.fold r g e))
            (fun c => (st.store a s σ j, Engine.masks j g S c (Engine.cells (hid.mix (st.known.elim hid (·.1))) j c))) g := rfl
    rw [k, k, e]
  all_goals rfl
theorem host_tab (w ω) (x : J.Calls) : Setup.host H a s hid (reads (tab μ w ω)) x st = Setup.host H a s hid (reads μ) x st :=
  host_streams (fun _ _ => store_tab) x
theorem host_hid {streams} {x : J.Calls} (q : ¬ Special x) : Setup.host H a s hid streams x st = Setup.host H a s hid' streams x st := by
  rcases x with (_ | _ | _) | x
  iterate 3 rfl
  cases x <;> first | exact (q trivial).elim | rfl

set_option maxHeartbeats 800000 in
/-- A plain ask reads no streams of batches and calls no oracle of accounts. -/
theorem host_quiet {streams} {o : J.Inner → Bool} (he : ∀ c, o (.inl (.inl c)) = false) (ho : ∀ z, o (.inr (.inl z)) = false) {x : J.Calls}
    (q : ¬ Special x) (q' : ∀ z, x = .inl (.inr (.inr z)) → o (.inr (.inr z)) = false) : (Setup.host H a s hid streams x st).Calls o 0 := by
  have eng (c) : (engine (J := J) c).Calls o 0 := .call_zero (he c) _
  have orc (z) : (oracle (J := J) z).Calls o 0 := .call_zero (ho z) _
  have rul (i r y p) : (rules (J := J) H a s i r y p).Calls o 0 := (quiet_memory ..).map
  have act (i y) : (acts H a s streams st i y).Calls o 0 := .map ((front_calls (side := side H a s streams st i) (k := 0) (fun z => (orc z).mono (Nat.zero_le _))
    (fun _ _ => (rul ..).map) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => .ite (quiet_code (fun z => orc (.tally z)) _).map trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => (quiet_code (fun z => orc (.tally z)) _).map) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) _ _).mono (by simp))
  have fin (i b B out) : (ends H a s st i b B out).Calls o 0 := quiet_bind (quiet_foldlM (fun _ _ => (rul ..).map) _ _) fun _ => trivial
  have opt {β γ : Type} (y : Option β) {p : J.Code γ} {k : β → J.Code γ} (hp : p.Calls o 0) (hk : ∀ b, (k b).Calls o 0) : (y.elim p k).Calls o 0 := by
    cases y; exacts [hp, hk _]
  rcases x with (_ | _ | z) | x
  · exact (eng _).map
  · exact (orc _).map
  · exact .map (.call_zero (q' z rfl) _)
  cases x
  case account | answer => exact (q trivial).elim
  case fix => exact .ite (eng _).map trivial
  case approve | reply | closeRun | restart => exact act ..
  case run => exact opt _ trivial fun _ => .ite (act ..) trivial
  case audit | closeAttempt | drop => exact opt _ trivial fun _ => act ..
  case fail => exact .ite (opt _ trivial fun _ => (fin ..).map) trivial
  case pads | entry => exact opt _ trivial fun _ => (eng _).map
  case draw => exact quiet_bind (eng _) fun y => by cases y <;> first | trivial | (rename_i g; cases g <;> trivial)
  case start =>
    refine opt _ trivial fun _ => quiet_bind (rul ..) fun ⟨y, _⟩ => ?_
    cases y <;> first | trivial | exact quiet_bind (eng _) fun y => by cases y <;> trivial
  case root | list | round =>
    refine .ite (opt _ trivial fun _ => quiet_bind (eng _) fun y => ?_) trivial
    cases y <;> first | trivial | exact (fin ..).map
  case ready =>
    refine .ite (opt _ trivial fun _ => quiet_bind (eng _) fun y => ?_) trivial
    cases y <;> first | trivial | exact quiet_bind (eng _) fun y => by cases y <;> first | trivial | exact (fin ..).map
  case opens =>
    refine opt _ trivial fun _ => quiet_bind (eng _) fun y => ?_
    cases y <;> first | trivial | exact .map (.ite (fin ..) trivial)

/-! ## Two summaries with one digest -/

abbrev Tb (J : Setup Γ G) := Tab (Two (Engine.Hash.Ans (G := G)) (Setup.Hash.Ans (J := J)))
/-- The table gives two summaries one digest. -/
def Clash (T : Tb J) : Prop := ∃ y y' g, y ≠ y' ∧ T (.inr (.summary y)) = some g ∧ T (.inr (.summary y')) = some g
/-- The calls on summaries. -/
def summing : J.Inner → Bool | .inr (.inr (.summary _)) => true | _ => false
def summed (T : Tb J) : Set J.Summary := {y | T (.inr (.summary y)) ≠ none}
theorem update_ne {_ : DecidableEq (G.Hash ⊕ J.Hash)} {y y' : J.Summary} (h : y ≠ y') (T : Tb J) (v) : update T (.inr (.summary y')) v (.inr (.summary y)) = T (.inr (.summary y)) :=
  update_of_ne (fun e => h (Setup.Hash.summary.inj (Sum.inr.inj e))) _ _
theorem low_other {x : J.Inner} (e : summing x = false) (w : Low J) : ∀ r ∈ (low J x w).support, ∀ y,
    r.2.2 (.inr (.summary y)) = w.2 (.inr (.summary y)) := fun r hr y => by
  rcases x with (c | _) | z
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    show v.2 _ = _
    rw [(mem_ro _ hv).1]
    exact @update_of_ne _ _ (_) _ _ (by rintro rfl; cases e) _ _
theorem summary_of {x : J.Inner} (h : summing x = true) : ∃ y, x = .inr (.inr (.summary y)) := by
  rcases x with _ | _ | z <;> first | cases h | (cases z <;> first | exact ⟨_, rfl⟩ | cases h)
/-- With n calls on summaries, a clash has chance at most n² / |Dg|. -/
theorem clash_rare {α : Type} (p : J.Code α) {n : ℕ} (hp : p.Calls summing n) (t) :
    mean (lawWith (low J) p (lowStart J t)) (fun r => ind (Clash r.2.2)) ≤ (n : ℝ≥0∞) ^ 2 / Fintype.card G.Dg := by
  refine (mean_lawWith_le_calls (h := low J) (Ψ := fun w => ind (Clash w.2)) (Inv := fun m w => (summed w.2).encard + m ≤ n)
    (δ := n * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) (fun x w m l i r hr => ?_) (fun x w m l i => ?_) hp.law hp.law (by simp [summed, lowStart])).trans ?_
  · cases e : summing x
    · simpa only [summed, low_other e w r hr, Bool.toNat_false, Nat.sub_zero] using i
    · obtain ⟨y, rfl⟩ := summary_of e
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have k : summed v.2 ⊆ insert y (summed w.2) := fun z hz => by
        by_cases q : z = y
        exacts [.inl q, .inr (by simpa only [summed, Set.mem_setOf_eq, (mem_ro _ hv).1, update_ne q] using hz)]
      rw [e, Bool.toNat_true] at l
      rw [Bool.toNat_true]
      calc _ ≤ (summed w.2).encard + 1 + (m - 1 : ℕ) := by gcongr; exact (Set.encard_le_encard k).trans (Set.encard_insert_le _ _)
        _ = (summed w.2).encard + m := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' l]
        _ ≤ n := i
  · cases e : summing x
    · exact (mean_le _ fun r hr => ind_mono fun ⟨y, y', g, n, b, c⟩ =>
        ⟨y, y', g, n, low_other e w r hr y ▸ b, low_other e w r hr y' ▸ c⟩).trans le_self_add
    obtain ⟨y, rfl⟩ := summary_of e
    rw [low, mean_map]
    rcases h : w.2 (.inr (.summary y)) with _ | v
    swap
    · rw [ro_some _ h, mean_pure]; exact le_self_add
    rw [ro_none _ h, mean_map]
    let D : Set G.Dg := (fun z => (w.2 (.inr (.summary z))).getD (Classical.arbitrary G.Dg)) '' summed w.2
    have mem {z g} (q : w.2 (.inr (.summary z)) = some g) : g ∈ D := ⟨z, by simp [summed, q], by simp [q]⟩
    have few : D.encard ≤ n := (Set.encard_image_le _ _).trans (le_self_add.trans i)
    refine (mean_mono (g' := fun v => ind (Clash w.2) + ind (v ∈ D)) _ fun v _ => ?_).trans ?_
    · by_cases b : v ∈ D
      · rw [ind_pos b]; exact (ind_le_one _).trans le_add_self
      refine (ind_mono fun ⟨z, z', g, ne, q, q'⟩ => ?_).trans le_self_add
      dsimp only at q q'
      by_cases k : z = y
      · subst k
        rw [update_ne ne.symm] at q'
        cases (@update_self _ _ (_) _ _ _).symm.trans q
        exact (b (mem q')).elim
      rw [update_ne k] at q
      by_cases k' : z' = y
      · subst k'
        cases (@update_self _ _ (_) _ _ _).symm.trans q'
        exact (b (mem q)).elim
      · exact ⟨z, z', g, ne, q, update_ne k' w.2 _ ▸ q'⟩
    · rw [mean_add, mean_const, Bool.toNat_true, Nat.cast_one, one_mul]
      gcongr
      exact mean_ind_mem_le (unif G.Dg) (fun a => (unif_apply a).le) D n few
  · rw [ind_neg (by rintro ⟨_, _, _, -, h, -⟩; cases h), zero_add, ← mul_assoc, ← sq, div_eq_mul_inv]
end ExactSeeds.Robust.Join.Proof.Acc
