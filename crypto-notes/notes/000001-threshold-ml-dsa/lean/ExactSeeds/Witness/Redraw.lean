import ExactSeeds.Witness.Batch
import ExactSeeds.Proof.Redraw
import Common.Tools.Given
/-! # A witness for the draw at a spoil -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch ExactSeeds.Proof
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure Plain)
open ExactSeeds.Proof.Batch

theorem keptBefore_all {n l : ℕ} {keep : ℕ → Prop} (h : ∀ l < n, keep l) (hl : l < n) : keptBefore keep l = l :=
  (pick_iff.1 (pick_all h hl)).2.2
/-- Any residues on nonce and digit lines can be drawn. -/
theorem exists_draw {N : ℕ} (G : Program N) (r : BatchReq N) (y : Fin (G.lines r) → Fq) (d : (u : Use) → Fin (G.digits r u) → Fp) :
    ∃ ξ ∈ (draw G r).support, ξ.nonce = spread 0 y ∧ ξ.digit = fun u => spread 0 (d u) := by
  obtain ⟨x, hx⟩ := (many r.attempts.length (unif (Vec 6 Fq)) 0).support_nonempty
  obtain ⟨ζ, hζ⟩ := (law (masks G.slots r)).support_nonempty
  obtain ⟨μ, hμ⟩ := (many r.gates (unif (Vec 6 Fq)) 0).support_nonempty
  obtain ⟨γ, hγ⟩ := (many r.gates (unif Gate) 0).support_nonempty
  refine ⟨⟨spread 0 y, x, fun u => spread 0 (d u), ζ, μ, γ⟩, ?_, rfl, rfl⟩
  simp only [draw_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨_, ?_, x, hx, d, by simp, ζ, hζ, μ, hμ, γ, hγ, rfl⟩
  rw [many_eq, each_unif, PMF.mem_support_map_iff]
  exact ⟨y, by simp, rfl⟩

/-- With 1,620 nonce lines and 40 digit lines for each use, the premises of `Written` hold at openings where a kept part, a fresh
part and an attempt give output. There the first line of each stock follows from known values, and the last one is drawn. -/
theorem writtenMet (N f : ℕ) (A : Mat) : let G := onCodes N f 4 (fun _ => 1620) fun _ _ => 40
    G.Sound ∧ ∃ s : Start G, s.A = A ∧ ∃ o ∈ (openings G s.r).support, ∃ k f' g ζ, (k, f', g, ζ) ∈ (ideal G s.r).support ∧
      let v := o.parts G s.r k f' g
      (∀ P, o.Gives G s.b s.r P 0) ∧ (∃ x, (nonceLine s o v 0 : Plain Fq) = pure x) ∧
      (nonceLine s o v 1619 : Plain Fq) = withTop 8191 1 ∧ ∀ y u, (∃ x, (digitLine s o y u 0 : Plain Fp) = pure x) ∧
        ∃ h, (digitLine s o y u 39 : Plain Fp) = withShown u.bits (some h) := by
  intro G
  have hG : G.Sound := onCodes_sound f (by norm_num) (by norm_num) ..
  let s : Start G := ⟨A, 0, oneAttempt N, 0, fun _ _ => none, fun _ _ _ => 0⟩
  obtain ⟨ξ, hξ, hy, hd⟩ := exists_draw G s.r (fun _ => 1048576) fun _ _ => 100
  have mem : (openedBy s ξ, partsBy s ξ, ξ.mask) ∈ ((draw G s.r).map fun ξ => (openedBy s ξ, partsBy s ξ, ξ.mask)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨ξ, hξ, rfl⟩
  rw [plain_law hG] at mem
  obtain ⟨o, ho, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  obtain ⟨⟨k, f', g, ζ⟩, hv, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  obtain ⟨rfl, e, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 mem) |>.imp_right Prod.mk.inj
  have top (l : ℕ) (hl : l < 1620) : topOf G s.r ξ.nonce l = 1 := by
    rw [topOf, if_pos hl, hy, spread, dif_pos hl]
    show window 8191 1048576 = 1
    decide +kernel
  have kept (l : ℕ) (hl : l < 1620) : topOf G s.r ξ.nonce l ≠ 0 := by rw [top l hl]; exact one_ne_zero
  have sh (u : Use) (l : ℕ) (hl : l < 40) : shownOf G s.r ξ.digit u l = some (103 / 2 ^ u.bits) := by
    rw [shownOf, if_pos hl, show ξ.digit u l = 100 by rw [hd]; exact dif_pos hl]
    exact if_neg (show ¬ ((100 : Fp).val + 3) / 64 = 0 by decide +kernel)
  have shown (u : Use) (l : ℕ) (hl : l < 40) : shownOf G s.r ξ.digit u l ≠ none := by rw [sh u l hl]; nofun
  have slots (P : Part) : (layouts P).slots ≤ 26 := by cases P <;> decide
  have one (P : Part) : made s.r P = 1 := by cases P <;> rfl
  have fills (P : Part) : (openedBy s ξ).Fills G s.r P 0 :=
    fills_first (one P ▸ Nat.one_pos) (show P ≠ .low → first (oneAttempt N) P 0 + P.width * P.height ≤ 1620 by
      cases P <;> simp [first, oneAttempt, Part.width, Part.height]) (fun _ => (slots P).trans (show 26 ≤ 40 by decide)) kept shown
  refine ⟨hG, s, rfl, _, ho, k, f', g, ζ, hv, ?_⟩
  rw [← e]
  refine ⟨fun P => ⟨fills P, fun _ => ⟨fun _ => fills .kept, fun _ => fills .fresh⟩⟩, ?_, ?_, fun y u => ⟨?_, ?_⟩⟩
  · have pin : Pinned s ξ 0 := ⟨.kept, 0, 0, nofun, fills _,
      lineAt_iff.2 ⟨Nat.one_pos, by decide, show 0 < 1620 by decide, kept 0 (by decide), rfl⟩⟩
    exact ⟨_, nonceLine_filled s (o := openedBy s ξ) (kept 0 (by decide))
      ((filled_iff s ξ (show 0 < 1620 by decide) (kept 0 (by decide)) _).2 ⟨pin, rfl⟩)⟩
  · refine (nonceLine_free s fun _ a c => ?_).trans (congrArg (withTop 8191) (top 1619 (by decide)))
    obtain ⟨⟨P, i, t, hP, -, c⟩, -⟩ := (filled_iff s ξ (show 1619 < 1620 by decide) (kept 1619 (by decide)) a).1 c
    obtain ⟨hi, ht, -, -, c⟩ := lineAt_iff.1 c
    rw [keptBefore_all kept (by decide)] at c
    rw [one] at hi
    cases P <;> simp [first, s, oneAttempt, Part.width, Part.height] at hP ht c <;> omega
  · have c : digitAt G s.r (shownOf G s.r ξ.digit) u 0 0 = some 0 :=
      digitAt_iff.2 ⟨one _ ▸ Nat.one_pos, (G.lay u.1).pos, show 0 < 40 by decide, shown u 0 (by decide), rfl⟩
    obtain ⟨θ, eθ⟩ : ∃ θ, thetaBy s ξ.nonce ξ.digit u 0 0 = some θ := ⟨_, by rw [thetaBy, c, Option.map_some]⟩
    exact ⟨_, digitLine_serves s (o := openedBy s ξ) y c (sh u 0 (by decide)) eθ⟩
  · refine ⟨_, (digitLine_free s (o := openedBy s ξ) y fun _ => Option.map_eq_none_iff.2 (if_neg fun c => ?_)).trans
      (congrArg (withShown u.bits) (sh u 39 (by decide)))⟩
    have := c.1
    rw [one, Nat.lt_one_iff, Nat.div_eq_zero_iff_lt (G.lay u.1).pos] at this
    exact absurd (((keptBefore_all (shown u) (by decide)).symm.trans_lt this).trans_le (slots u.1)) (by decide)
/-- Control: on a summand beyond the gates of the request that is not zero, which the functionality never draws, the two rules draw
different coins. -/
theorem rulesDiffer {N : ℕ} {G : Program N} (Δ : Dealing G) (z : Note Δ) (o : Opened) (m : Made) (h : m.gates z.r.gates ≠ 0) :
    Δ.written.coins (z, o) m ≠ Δ.rule.coins (z, o) m := fun same => by
  obtain ⟨ω, a⟩ := (Δ.written.coins (z, o) m).support_nonempty
  have b : ω ∈ (Δ.rule.coins (z, o) m).support := same ▸ a
  obtain ⟨v, -, a⟩ := (PMF.mem_support_bind_iff _ _ _).1 a
  obtain ⟨ξ, hξ, a⟩ := (PMF.mem_support_bind_iff _ _ _).1 a
  obtain ⟨κ, -, a⟩ := (PMF.mem_support_bind_iff _ _ _).1 a
  obtain ⟨v', -, b⟩ := (PMF.mem_support_bind_iff _ _ _).1 b
  obtain ⟨ξ', hξ', b⟩ := (PMF.mem_support_bind_iff _ _ _).1 b
  obtain ⟨κ', -, b⟩ := (PMF.mem_support_bind_iff _ _ _).1 b
  have e : ξ.hidden = ξ'.hidden :=
    congrArg (·.2.2.1.hidden) (((PMF.mem_support_pure_iff _ _).1 a).symm.trans ((PMF.mem_support_pure_iff _ _).1 b))
  replace hξ' := support_given_subset hξ'
  simp only [drawAtSpoil, law_bind, law_pure, draw_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hξ hξ'
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hξ
  obtain ⟨_, -, _, -, _, -, _, -, _, -, g, hg, rfl⟩ := hξ'
  refine h (Eq.trans ?_ ((congrFun e _).trans (many_support hg le_rfl)))
  dsimp only
  split_ifs <;> rfl
end ExactSeeds.Witness
