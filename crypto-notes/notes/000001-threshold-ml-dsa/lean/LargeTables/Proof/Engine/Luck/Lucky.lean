import LargeTables.Proof.Engine.Luck.Hot

/-! The chance of lucky weights and coins. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common Setting
open scoped ENNReal Polynomial
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {s : Pub G} {ω : Omega G}

theorem residues_pos (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] : 0 < SeedEngine.residues Λ := by
  have : Finite (IsLocalRing.ResidueField Λ) := Finite.of_surjective _ IsLocalRing.residue_surjective
  exact Nat.card_pos
theorem sum_le {P : G.Program} (h : P.load ≤ η) : ∑ ρ ∈ P.rings, (14 : ℝ≥0∞) / SeedEngine.residues (G.Λ ρ) ≤ .ofReal (14 * η) := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 14)))
  rw [Program.load, mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_one_div, ENNReal.ofReal_div_of_pos (by exact_mod_cast residues_pos _), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
theorem two_le {k : ℕ} : (2 : ℝ≥0∞) / k ≤ 14 / k := ENNReal.div_le_div_right (by norm_num) _
theorem same_pts (b : Base C X s) (k : Clean s) {rid j l p p'} (h : s.past rid j = some p) (h' : s.past rid l = some p') :
    p'.L.prog = p.L.prog ∧ pts C C' ω s p' = pts C C' ω s p := by
  obtain ⟨_, _, -, y⟩ := past_iff.1 h
  obtain ⟨_, _, -, y'⟩ := past_iff.1 h'
  have e := same_prog k.apart (b.runs _ _ _ _ y') (b.runs _ _ _ _ y) ((b.past_rid h').trans (b.past_rid h).symm)
  exact ⟨e, by simp only [pts, Pub.snap, e, b.past_rid h, b.past_rid h']⟩

theorem strike_le (g : Given G C C' X η) (b : Base C X s) (k : Clean s) (z : G.Hash) :
    mean (Hash.law G z) (fun a => ind (Strike C C' ω s z a)) ≤ .ofReal (14 * η) := by
  by_cases ex : ∃ a, Strike C C' ω s z a
  swap
  · exact mean_le _ fun a _ => (ind_neg fun h => ex ⟨a, h⟩).le.trans zero_le
  obtain ⟨a₀, h₀⟩ := ex
  cases z with
  | name x => exact h₀.elim
  | chain r dg e =>
    obtain ⟨rid, j, p, v, hp, ld, rfl, -⟩ := h₀
    obtain ⟨_, _, -, y⟩ := past_iff.1 hp
    obtain ⟨good, load⟩ := good_prog g b y
    show mean (unif (G.Dg × G.Coins)) _ ≤ _
    rw [mean_unif_prod]
    refine mean_le _ fun a _ => le_trans (mean_ind_mono _ (E' := fun c => Hides C p.L.prog (pts C C' ω s p) (v ++ [(e, c)])) fun c _ h => ?_) ?_
    · obtain ⟨rid', j', p', v', hp', ld', l, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ld.unique k.apart ld' rfl (.inl l.symm)
      obtain ⟨e₁, e₂⟩ := same_pts (C' := C') (ω := ω) b k hp hp'
      rwa [e₁, e₂] at h
    refine (mean_ind_exists_le _ _ _).trans ((sum_le_sum fun ρ hρ => ?_).trans (sum_le load))
    cases v using List.reverseRec with
    | nil =>
      by_cases rows : ∃ z : G.Row ρ, p.L.prog.rowValue (through Cᶜ (pts C C' ω s p)) z ≠ 0
      · refine le_trans (mean_ind_mono _ fun c _ h => ?_) ((rows_le good hρ _ e rows).trans two_le)
        rcases h with h | ⟨i, -, h, -⟩
        exacts [h.2.2, by simp at h]
      · refine mean_le _ fun c _ => (ind_neg fun h => ?_).le.trans zero_le
        rcases h with h | ⟨i, -, h, -⟩
        exacts [rows h.2.1, by simp at h]
    | append_singleton u x =>
      have lu : (u ++ [x]).length = u.length + 1 := by simp
      generalize u ++ [x] = v at *
      have key (c) (h : ((v ++ [(e, c)]).length = 1 ∧ (∃ z : G.Row ρ, p.L.prog.rowValue (through Cᶜ (pts C C' ω s p)) z ≠ 0) ∧
          p.L.prog.error (through Cᶜ (pts C C' ω s p)) (v ++ [(e, c)]) ρ 0 = 0) ∨ ∃ i < (p.L.prog.blocks ρ).length, (v ++ [(e, c)]).length = i + 2 ∧
          p.L.prog.error (through Cᶜ (pts C C' ω s p)) (v ++ [(e, c)]) ρ i ≠ 0 ∧ p.L.prog.error (through Cᶜ (pts C C' ω s p)) (v ++ [(e, c)]) ρ (i + 1) = 0) :
          (u.length < (p.L.prog.blocks ρ).length ∧ p.L.prog.error (through Cᶜ (pts C C' ω s p)) v ρ u.length ≠ 0) ∧
            p.L.prog.error (through Cᶜ (pts C C' ω s p)) (v ++ [(e, c)]) ρ (u.length + 1) = 0 := by
        rcases h with h | ⟨i, h₁, h₂, h₃, h₄⟩
        · have := h.1; simp [lu] at this
        · obtain rfl : i = u.length := by simp [lu] at h₂; omega
          exact ⟨⟨h₁, by rwa [error_congr (v' := v) _ _ fun m hm => List.getElem?_append_left (by omega)] at h₃⟩, h₄⟩
      by_cases up : u.length < (p.L.prog.blocks ρ).length ∧ p.L.prog.error (through Cᶜ (pts C C' ω s p)) v ρ u.length ≠ 0
      · exact le_trans (mean_ind_mono _ fun c _ h => (key c h).2) (level_le good hρ _ lu up.1 e up.2)
      · exact mean_le _ fun c _ => (ind_neg fun h => up (key c h).1).le.trans zero_le
  | form dg =>
    obtain ⟨rid, j, p, v, hp, ld, ne, unfit, -⟩ := h₀
    obtain ⟨_, _, -, y⟩ := past_iff.1 hp
    obtain ⟨good, load⟩ := good_prog g b y
    simp only [Program.FitsOn, not_forall] at unfit
    obtain ⟨ρ, x, h₁, h₂, h₃⟩ := unfit
    have hρ := mem_rings good h₁
    have size : G.f' + Fintype.card G.σ ≤ #Cᶜ := by
      have := g.ok.holders; have := card_le_card g.sub; have := g.card
      have : 0 < Fintype.card G.σ := Fintype.card_pos_iff.2 ⟨G.base⟩
      rw [card_compl]; unfold Setting.f' at *; omega
    refine le_trans (mean_ind_mono _ fun c _ h => ?_) ((form_le g.ok good size _ h₁ h₂ h₃).trans (two_le.trans
      ((single_le_sum (f := fun ρ => (14 : ℝ≥0∞) / SeedEngine.residues (G.Λ ρ)) (fun _ _ => zero_le) hρ).trans (sum_le load))))
    obtain ⟨rid', j', p', v', hp', ld', ne', -, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ld.unique k.apart ld' rfl (.inr ⟨ne, ne'⟩)
    obtain ⟨e₁, e₂⟩ := same_pts (C' := C') (ω := ω) b k hp hp'
    rw [e₁, e₂] at h
    simpa only [mem_compl] using h ρ hρ

theorem stepLucky : StepLucky := by
  intro G C C' X η g α A N hN
  set δ : ℝ≥0∞ := .ofReal (14 * η)
  refine avg_le C C' X A (fun ω z => ind (z.Good ∧ Lucky C C' false ω z)) fun ω => ?_
  let Ψ (m : ℕ) (s : Pub G × Log G) : ℝ≥0∞ := if Reach C C' X s.1 s.2 then
    if s.1.clash ∨ s.1.early then 0 else ind (Hot C C' ω s.1) + m * δ else ⊤
  refine (budget (fun m _ s => Ψ m s) (fun s => ind (s.1.Good ∧ Lucky C C' false ω s.1)) (fun c s m n hm _ => ?_) (fun m n s => ?_)
    (calls_hashes hN) (calls_hashes hN) ({}, [])).trans ?_
  · by_cases hs : Reach C C' X s.1 s.2
    swap; · exact le_top.trans_eq (if_neg hs).symm
    set m' := m - (hashes c).toNat
    by_cases cl : s.1.clash ∨ s.1.early
    · refine mean_host ω c hs (Φ := fun _ => 0) (Ψ := Ψ m') (fun d s' τ' r st => ?_) ⟨zero_le, by simp, by simp, by simp⟩
      simp only [Ψ, if_pos r, if_pos (cl.imp st.1.clash st.2.1.early), le_refl]
    have k := hs.clean fun x => cl (.inl x)
    simp only [Ψ, if_pos hs, if_neg cl]
    let Φ : Draw G → ℝ≥0∞ := fun d => ind (Hot C C' ω s.1 ∨ ∃ z a, d = .hash z a ∧ s.1.tab z = none ∧ Strike C C' ω s.1 z a) + m' * δ
    have less (d : Draw G) (no : ∀ z a, d ≠ .hash z a) : Φ d ≤ ind (Hot C C' ω s.1) + m * δ :=
      add_le_add (ind_mono fun h => h.resolve_right fun ⟨_, _, e, _⟩ => no _ _ e) (by gcongr; omega)
    refine mean_host ω c hs (Φ := Φ) (Ψ := Ψ m') (fun d s' τ' r st => ?_)
      ⟨less _ nofun, fun hc z => ?_, fun _ => mean_le _ fun _ _ => less _ nofun, fun _ i n => mean_le _ fun _ _ => less _ nofun⟩
    · simp only [Ψ, if_pos r]
      split_ifs with cl'
      · exact zero_le
      · have nc : ¬ s'.clash := fun x => cl' (.inl x)
        exact add_le_add (ind_mono (hot_step g st hs.base r.base k (r.clean nc) nc fun x => cl' (.inr x))) le_rfl
    · have : (hashes c).toNat = 1 := by simp [hc]
      simp only [Φ]
      rw [mean_add_const, show m = 1 + m' by omega, Nat.cast_add, add_mul, ← add_assoc, Nat.cast_one, one_mul]
      refine add_le_add ((mean_ind_or_le _ _ _).trans (add_le_add (mean_const _ _).le ?_)) le_rfl
      rcases hz : s.1.tab z with _ | a
      · rw [ro_none _ hz, mean_map]
        exact le_trans (mean_ind_mono _ fun a _ ⟨_, _, e, _, h⟩ => by cases e; exact h) (strike_le g hs.base k z)
      · exact mean_le _ fun r _ => (ind_neg fun ⟨_, _, e, h, _⟩ => by cases e; cases hz.symm.trans h).le.trans zero_le
  · simp only [Ψ]
    split_ifs with r cl
    · exact (ind_neg fun h => cl.elim h.1.1 h.1.2.1).le
    · exact (ind_mono fun h => hot_of_lucky r.base (r.clean h.1.1) h.2).trans le_self_add
    · exact le_top
  · simp only [Ψ]
    rw [if_pos .start, if_neg (by simp), ind_neg (by rintro ⟨_, _, _, _, _, h, -⟩; simp [Pub.past] at h), zero_add]

end LargeTables.Engine.Luck
