import LargeTables.Proof.Engine.Luck.Frozen

/-! The chance that the chain is called on all honest notes before the last one is drawn. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {s s' : Pub G} {d : Draw G}

variable (C) in
/-- The calls on notes under names that still wait for a note. -/
def waiting (s : Pub G) : Set (G.Dg × (G.H → G.Mac)) := {u | s.tab (.chain 0 u.1 (.notes u.2)) ≠ none ∧ ¬ Frozen C s u.1}
theorem waiting_same (h : High C s s' d) (b : Base C X s) (c : Clean s') (t : s'.tab = s.tab) : waiting C s' ⊆ waiting C s :=
  fun _ u => ⟨t ▸ u.1, fun f => u.2 (h.frozen b c f)⟩
theorem waiting_hash (h : High C s s' d) (b : Base C X s) (c : Clean s') {z a} (t : s'.tab = update s.tab z (some a)) :
    (waiting C s').encard ≤ (waiting C s).encard + 1 := by
  refine le_trans (Set.encard_le_encard (t := waiting C s ∪ {u | z = .chain 0 u.1 (.notes u.2)}) fun u hu => ?_)
    ((Set.encard_union_le ..).trans (add_le_add le_rfl (Set.encard_le_one_iff.2 fun u v a b => ?_)))
  · by_cases e : z = .chain 0 u.1 (.notes u.2)
    · exact .inr e
    · exact .inl ⟨by have := hu.1; rwa [t, update_of_ne (Ne.symm e)] at this, fun f => hu.2 (h.frozen b c f)⟩
  · have := a.symm.trans b; cases u; cases v; simp_all
theorem mean_note (S : Set (G.Dg × (G.H → G.Mac))) (i : G.H) :
    mean (unif G.Mac) (fun a => ind (∃ u ∈ S, u.2 i = a)) ≤ (S.encard : ℝ≥0∞) * (1 / Fintype.card G.Mac) := by
  by_cases f : S.Finite
  · obtain ⟨k, hk⟩ := f.exists_encard_eq_coe
    rw [hk, mul_one_div]
    exact mean_unif_set ((fun u => u.2 i) '' S) k ((Set.encard_image_le ..).trans hk.le)
  · rw [Set.Infinite.encard_eq f, ENat.toENNReal_top, ENNReal.top_mul (by simp)]; exact le_top

theorem stepEarly : StepEarly := by
  intro G C C' X η g α A N hN
  set δ : ℝ≥0∞ := 1 / Fintype.card G.Mac
  refine avg_le C C' X A (fun _ z => ind (z.early ∧ ¬ z.clash)) fun ω => ?_
  refine (budget (fun m _ (s : Pub G × Log G) => if Reach C C' X s.1 s.2 then
      if s.1.clash then 0 else ind s.1.early + ((waiting C s.1).encard + m) * δ else ⊤)
    (fun s => ind (s.1.early ∧ ¬ s.1.clash)) (fun c s m n hm _ => ?_) (fun m n s => ?_) (calls_hashes hN) (calls_hashes hN) ({}, [])).trans ?_
  · by_cases hs : Reach C C' X s.1 s.2
    swap; · rw [if_neg hs]; exact le_top
    rw [if_pos hs]
    set m' := m - (hashes c).toNat
    by_cases cl : s.1.clash
    · rw [if_pos cl]
      refine mean_host ω c hs (Φ := fun _ => 0) (Ψ := fun s => if Reach C C' X s.1 s.2 then
        if s.1.clash then 0 else ind s.1.early + ((waiting C s.1).encard + m') * δ else ⊤) (fun d s' τ' r st => ?_) ⟨le_rfl, by simp, by simp, by simp⟩
      rw [if_pos r, if_pos (st.1.clash cl)]
    rw [if_neg cl]
    have b := hs.base
    have k := hs.clean cl
    let rid (i : G.H) (n : ℕ) : G.Dg := ((s.1.runs i n).map (·.1.L.rid)).getD (Classical.arbitrary _)
    let mine (i n) := {u ∈ waiting C s.1 | u.1 = rid i n}
    let Last (i n) : Prop := ∀ l ∉ C, l ≠ i → ∃ p, s.1.past (rid i n) l = some p ∧ p.L.prog.depth ≤ p.L.taken
    let Φ : Draw G → ℝ≥0∞ := fun
      | .hash _ _ => ind s.1.early + ((waiting C s.1).encard + 1 + m') * δ
      | .note i n a => if Last i n then ind (s.1.early ∨ ∃ u ∈ mine i n, u.2 i = a) + ((waiting C s.1 \ mine i n).encard + m') * δ
          else ind s.1.early + ((waiting C s.1).encard + m') * δ
      | _ => ind s.1.early + ((waiting C s.1).encard + m') * δ
    have less : ind s.1.early + ((waiting C s.1).encard + m') * δ ≤ ind s.1.early + ((waiting C s.1).encard + m) * δ := by gcongr; omega
    refine mean_host ω c hs (Φ := Φ) (Ψ := fun s => if Reach C C' X s.1 s.2 then
        if s.1.clash then 0 else ind s.1.early + ((waiting C s.1).encard + m') * δ else ⊤) (fun d s' τ' r st => ?_)
      ⟨less, fun hc z => ?_, fun _ => (mean_const _ _).le.trans less, fun _ i n => ?_⟩
    · rw [if_pos r]
      split_ifs with cl'
      · exact zero_le
      have k' := r.clean cl'
      have calm (no : ∀ i n a, d ≠ .note i n a) : ind s'.early ≤ ind s.1.early := ind_mono fun e =>
        (st.2.1.early_iff e).resolve_right fun ⟨_, _, _, _, _, _, _, t, w, _⟩ => no _ _ _ (t.note w)
      cases d with
      | quiet => exact add_le_add (calm nofun) (by gcongr; exact waiting_same st.2.1 b k' st.1.1)
      | salt => exact add_le_add (calm nofun) (by gcongr; exact waiting_same st.2.1 b k' st.1.1)
      | hash z a =>
        refine add_le_add (calm nofun) ?_
        gcongr
        exact_mod_cast waiting_hash st.2.1 b k' st.1.1
      | note i n a =>
        obtain ⟨p, p', v, e, e', t, w⟩ := st.2.1.noted rfl
        have hr : rid i n = p.L.rid := by simp only [rid, e]; rfl
        have e₁ : s'.past p.L.rid i = some p' := t.fixed.2.1 ▸ k'.past e'
        have na : p'.L.note = a := by cases t.note w; rfl
        have sub := waiting_same st.2.1 b k' st.1.1
        have ear (x : s'.early) : s.1.early ∨ s'.Early C p.L.rid := (st.2.1.early_iff x).imp_right fun ⟨i', n', q, q', _, u, _, t', w', y⟩ => by
          cases t'.note w'; cases e.symm.trans u; exact y
        simp only [Φ]
        split_ifs with la
        · have open' : ¬ Frozen C s.1 p.L.rid := fun fr => by
            obtain ⟨q, u, l⟩ := fr i (b.runs _ _ _ _ e).honest
            cases u.symm.trans (k.past e)
            have := t.fixed.2.2.2.2; omega
          refine add_le_add (ind_mono fun x => (ear x).imp_right fun y => ?_) ?_
          · obtain ⟨nn, y₁, y₂⟩ := y
            refine ⟨(p.L.rid, nn), ⟨⟨st.1.1 ▸ y₁, open'⟩, hr.symm⟩, ?_⟩
            obtain ⟨q, u, -, l⟩ := y₂ i (b.runs _ _ _ _ e).honest
            cases e₁.symm.trans u; exact l.trans na
          · gcongr
            refine fun u hu => ⟨sub hu, fun x => hu.2 fun l hl => ?_⟩
            rw [x.2, hr]
            by_cases li : l = i
            · exact li ▸ ⟨p', e₁, by rw [t.fixed.1]; exact w.ge⟩
            · obtain ⟨q, u, y⟩ := la l hl li
              obtain ⟨q', u', kp⟩ := st.2.1.past b k' (hr ▸ u)
              exact ⟨q', u', kp.fixed.1 ▸ y.trans kp.taken⟩
        · refine add_le_add (ind_mono fun x => (ear x).resolve_right fun y₂ => la fun l hl li => ?_) (by gcongr)
          obtain ⟨nn, -, y₂⟩ := y₂
          obtain ⟨q, u, y, -⟩ := y₂ l hl
          rcases st.2.1.late g r.base k u y with z | ⟨_, _, _, _, z, _⟩
          · exact hr ▸ z
          · cases z; exact absurd rfl li
    · have : (hashes c).toNat = 1 := by simp [hc]
      refine (mean_const _ _).le.trans (add_le_add le_rfl ?_)
      rw [add_assoc]; gcongr; exact_mod_cast (by omega : 1 + m' ≤ m)
    · simp only [Φ]
      split_ifs
      · rw [mean_add_const]
        refine le_trans (add_le_add ((mean_ind_or_le _ _ _).trans (add_le_add (mean_const _ _).le (mean_note (mine i n) i))) le_rfl) (le_trans ?_ less)
        rw [add_assoc, ← add_mul, ← add_assoc, ← ENat.toENNReal_add, add_comm (mine i n).encard,
          Set.encard_diff_add_encard_of_subset (Set.sep_subset ..)]
      · exact (mean_const _ _).le.trans less
  · split_ifs with _ cl
    exacts [(ind_neg fun h => h.2 cl).le, (ind_mono And.left).trans le_self_add, le_top]
  · rw [if_pos .start, if_neg id, ind_neg id, show waiting C ({} : Pub G) = ∅ by ext; simp [waiting]]
    simp [δ, div_eq_mul_inv]

end LargeTables.Engine.Luck
