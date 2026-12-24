import Sylvanite.Spec.Math.Quantum.ZkTwo
import Sylvanite.Proof.Math.Quantum.ZkOne
/-!
Zero knowledge of the simulator that is given the challenge of round 1 and programs two points, that challenge and the
chain value that is its seed, with lemmas on its traces and tapes.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Quantum Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {Z α β : Type}
  {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞} {M : Reg (Q St Msg Leaf D)}

local notation "𝓛" => Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)

open Classical in
theorem Iop.trace_two (hn : 2 ≤ P.n) (st w x) (h₀ : D) (ch : Coins × D) (t' : P.Tape D) :
    let o := (P.body st w ch.1 h₀).trace (P.ans (P.setX (P.setH t' ch.2) x))
    ((P.body st w ch.1 h₀).sim (pin true ch.2 x) []).trace (P.ans t') =
      ((o.1, o.2.filter (fun e => slotOf e.1 = .chain 1 ∨ slotOf e.1 = .chal 1)),
        o.2.filter fun e => ¬ (slotOf e.1 = .chain 1 ∨ slotOf e.1 = .chal 1)) := by
  have hh : at' (P.setX (P.setH t' ch.2) x).2.1 1 = ch.2 := at'_set'_same t'.2.1 (by omega) _
  have hx : at' (P.setX (P.setH t' ch.2) x).2.2.1 1 = x := at'_set'_same t'.2.2.1 hn _
  have := trace_pin true (P.setX (P.setH t' ch.2) x) t' (P.slots_body st w ch.1 h₀) (fun q h1 h2 =>
    ((P.ans_upd_other (P.setH t' ch.2) (.inr (.chal 1 default)) x q h2).trans
      (P.ans_upd_other t' (.inl (.absorb 0 default default)) ch.2 q h1)).symm) []
  simpa only [hh, hx, true_and, List.append_nil, not_or] using this

theorem Iop.ex_two (hn : 2 ≤ P.n) (F : X → Coins → P.Tape D → ℝ≥0∞) :
    (Ex ((U X).bind fun x => (U (Coins × D)).map (x, ·)) fun a => Ex (U (P.Tape D)) fun t =>
      F a.1 a.2.1 (P.setX (P.setH t a.2.2) a.1)) =
      Ex (U (P.Tape D)) fun t => Ex (U Coins) fun c => F (P.x₁ t) c t := by
  rw [Iop.ex_setX hn, ex_bind]
  refine ex_congr _ fun x _ => ?_
  rw [ex_map, Iop.ex_setH hn fun c t => F x c (P.setX t x)]
  simp only [Iop.x₁_setX hn]

theorem Hvzk.pr_body (hv : Hvzk P Rel leak l δ p p₀) {pr : ℝ≥0∞} (h₁ : p₀ ≤ pr)
    (h₂ : (Fintype.card D : ℝ≥0∞)⁻¹ ≤ pr) (st) (w : X → Wit) (h₀ : D) (q) :
    (Ex (U (P.Tape D)) fun t => Pr (U Coins) fun c =>
      ∃ e ∈ ((P.body st (w (P.x₁ t)) c h₀).trace (P.ans t)).2, e.1 = q) ≤ pr := by
  classical
  by_cases h : ∃ x v, q = .inl (.leaf (2 ^ P.logN + x) v)
  · obtain ⟨x, v, rfl⟩ := h
    refine ex_le_of_le _ fun t _ => (Pr_mono _ fun c _ ⟨e, he, hc⟩ => ?_).trans
      ((hv.fresh st (w (P.x₁ t)) x v).trans h₁)
    rcases hc ▸ Iop.mem_body_key _ _ _ _ _ e he with h | ⟨y, hy⟩
    · exact h.elim
    · simp only [Sum.inl.injEq, HQ.leaf.injEq, Nat.add_left_cancel_iff] at hy
      rw [hy.2, hy.1]
  · simp only [pr_eq_ex]
    rw [Hidden.ex_comm]
    refine ex_le_of_le _ fun c _ => ?_
    rw [← pr_eq_ex]
    refine (Pr_mono _ fun t _ ⟨e, he, hc⟩ => ?_).trans ((P.Pr_key q).trans h₂)
    exact (hc ▸ Iop.mem_body_key _ _ _ _ _ e he).resolve_right fun ⟨y, hy⟩ => h ⟨y, _, hy⟩

theorem Hvzk.two_near (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {pr : ℝ≥0∞} (h₁ : p₀ ≤ pr)
    (h₂ : (Fintype.card D : ℝ≥0∞)⁻¹ ≤ pr) {st} {w : X → Wit} (hw : ∀ x, Rel st (w x))
    {T₀ T₁ : ℕ} {L : 𝓛} {ψ : Vec (Bas (Ans St Msg Leaf D X) M)} (hψ : Supp all T₀ L ψ)
    (Dg : Option (Proof Msg Part D) → Game (Ans St Msg Leaf D X) M β) (hD : ∀ π, (Dg π).Cost (wq all) T₁) :
    QClose (δ + 4 * T₁ * rt p +
        4 * rt ((2 * 2 ^ P.logN + 2 * P.n + P.maxNonce : ℕ) * pr * (T₀ + 1 : ℕ)))
      (inGame (Comp.coin (U X) >>= fun x => P.two st x (w x)) >>= Dg)
      (inGame (Comp.coin (U X) >>= fun x => hv.code st x (leak st (w x) x)) >>= Dg) L ψ := by
  classical
  intro g hg
  let f (o : (Option (Proof Msg Part D) × 𝓛) × 𝓛) := cval (Dg o.1.1) g (o.1.2 ++ o.2)
  have hf : ∀ o, Eff (f o) := fun o => eff_cval _ hg _
  let μ := (U X).bind fun x => (U (Coins × D)).map (x, ·)
  let b (h₀ : D) (a : X × Coins × D) := (P.body st (w a.1) a.2.1 h₀).sim (pin true a.2.2 a.1) []
  have e1 : cval (inGame (Comp.coin (U X) >>= fun x => P.two st x (w x)) >>= Dg) g L ψ =
      wp (cread (.inl (.init st)) L) (fun (o : D × 𝓛) φ => Ex μ fun a =>
        wp (readK (b o.1 a) o.2) f φ) ψ := by
    have : ∀ (p : Comp (AP (Ans St Msg Leaf D X)) APR (Option (Proof Msg Part D) × 𝓛)) k,
        inGame (M := M) (p >>= k : Comp _ _ (Option (Proof Msg Part D))) =
          inGame p >>= fun a => inGame (k a) := fun p k => Comp.subst_bind ..
    simp only [μ, ex_bind, ex_map]
    rw [wp_Ex]
    refine tsum_congr fun x => congrArg _ ?_
    refine Eq.trans (show _ = cval (inGame (P.two st x (w x)) >>= Dg) g L ψ from rfl) ?_
    rw [Iop.two, this, bind_assoc, cval_bind', sim_reads]
    refine (congrArg (wp _ · ψ) (?_ : _ = f)).trans (wp_bind _ _ _ _)
    funext o φ
    exact (cval_bind' ..).trans (congrArg (wp · _ φ) (sim_progAll_map _ _ _))
  have e2 : cval (inGame (Comp.coin (U X) >>= fun x => hv.code st x (leak st (w x) x)) >>= Dg)
      g L ψ = wp (cread (.inl (.init st)) L) (fun (o : D × 𝓛) φ => Ex (U X) fun x =>
        Ex (U (P.Tape D)) fun t =>
        Ex (hv.sim st (leak st (w x) x) (P.tapeXs (P.setX t x)) (P.tapePos (P.setX t x))) fun v =>
          cval (Dg (P.assemble st o.1 (P.setX t x) v).1) g
            ((P.assemble st o.1 (P.setX t x) v).2 ++ o.2) φ) ψ := by
    rw [cval_bind', wp_Ex]
    refine tsum_congr fun x => congrArg _ ?_
    refine (wp_bind (cread (.inl (.init st)) L) _ _ _).trans (congrArg (wp _ · ψ) ?_)
    funext o φ
    refine tsum_congr fun t => congrArg _ ?_
    exact tsum_congr fun v => congrArg _ (congrArg (wp · _ φ) (sim_progAll_map _ _ o.2))
  have hs := co_supp all (.inr (.ask (.inl (.init st)))) hψ
  have hsub := co_sub (M := M) (.inr (.ask (R := (Ans St Msg Leaf D X)) (.inl (.init st)))) L
  have ea : (P.tapeLaw (D := D)).ans = P.ans := rfl
  have hb : ∀ h₀ a, Comp.Slots slotOf (b h₀ a) P.slots := fun h₀ a =>
    (slots_pin P _ _ _ (P.slots_body ..) []).mono Set.diff_subset
  have hask : ∀ h₀ q, Pr (μ.bind fun a => Quantum.fresh (b h₀ a))
      (fun o => o.2.get q ≠ none) ≤ pr := fun h₀ q => by
    refine le_trans ?_ (hv.pr_body h₁ h₂ st w h₀ q)
    simp only [pr_eq_ex (U Coins)]
    rw [← Iop.ex_two hn fun x c t => @ite _ (∃ e ∈ ((P.body st (w x) c h₀).trace (P.ans t)).2,
      e.1 = q) (Classical.propDecidable _) 1 0, pr_bind_ex]
    refine ex_mono _ fun a _ => ?_
    rw [fresh_tape P.tapeLaw (hb h₀ a) le_rfl, Pr_map, ← pr_eq_ex]
    refine Pr_mono _ fun t _ ht => ?_
    rw [ea, Iop.trace_two hn] at ht
    obtain ⟨e, he, h⟩ := Log.get_ne_none.1 ht
    exact ⟨e, (List.mem_filter.1 he).1, h⟩
  have k1 := fun (o : D × 𝓛) (φ : Vec (Bas (Ans St Msg Leaf D X) M)) (h : Supp all (T₀ + 1) o.2 φ) =>
    resample_slots μ (b o.1) (hb o.1) (fun a => Comp.Cost.sim (cost_pin _ _ _)
      ((P.runs_body st (w a.1)).cost a.2.1 o.1) []) (hask o.1) h hf
  have k3 := fun (o : D × 𝓛) (φ : Vec (Bas (Ans St Msg Leaf D X) M)) => hv.tape_nearG hn hpos hw o.1 o.2
    (fun t v => Dg (P.assemble st o.1 t v).1) (fun _ _ => hD _) hg φ
  have e3 : ∀ (o : D × 𝓛) φ, (Ex μ fun a =>
      Ex (Quantum.fresh (b o.1 a)) fun r => f (r.1, r.2 ++ o.2) φ) =
      Ex (U (P.Tape D)) fun t => Ex (U Coins) fun c =>
        cval (Dg ((P.body st (w (P.x₁ t)) c o.1).trace (P.ans t)).1) g
          (((P.body st (w (P.x₁ t)) c o.1).trace (P.ans t)).2 ++ o.2) φ := fun o φ => by
    rw [← Iop.ex_two hn fun x c t => cval (Dg ((P.body st (w x) c o.1).trace (P.ans t)).1) g
      (((P.body st (w x) c o.1).trace (P.ans t)).2 ++ o.2) φ]
    refine ex_congr _ fun a _ => ?_
    rw [fresh_tape P.tapeLaw (hb _ a) le_rfl, ex_map]
    refine ex_congr _ fun t _ => ?_
    rw [ea, Iop.trace_two hn]
    refine cval_same _ fun q => ?_
    rw [← List.append_assoc, Log.get_append, Log.get_append _ o.2]
    congr 1
    dsimp only
    have ha := Comp.trace_ans (P.ans (P.setX (P.setH t a.2.2) a.1)) (P.body st (w a.1) a.2.1 o.1)
    have hp := fun e => (List.filter_append_perm (fun e : Σ q, (Ans St Msg Leaf D X) q =>
      decide (slotOf e.1 = .chain 1 ∨ slotOf e.1 = .chal 1))
      ((P.body st (w a.1) a.2.1 o.1).trace (P.ans (P.setX (P.setH t a.2.2) a.1))).2).mem_iff (a := e)
    simp only [← decide_not] at hp
    exact Log.get_of_ans _ (fun e he => ha e ((hp e).1 he)) ha (by simp only [hp])
  simp only [e3] at k1
  simp only [← Iop.body_fst] at k3
  have hq : wq (M := M) all (.inr (.ask (R := (Ans St Msg Leaf D X)) (.inl (.init st)))) = 1 := by simp [wq, weight]
  rw [hq] at hs
  rw [e1, e2]
  refine ⟨wp_le_add_nsq hsub (hs.mono fun o φ h => ?_), wp_le_add_nsq hsub (hs.mono fun o φ h => ?_)⟩
  · exact (k1 o φ h).1.trans ((add_le_add (k3 o φ).1 le_rfl).trans_eq (by ring))
  · exact (k3 o φ).2.trans ((add_le_add (k1 o φ h).2 le_rfl).trans_eq (by ring))

/-- Zero knowledge with two programmed points. -/
theorem Hvzk.qzk_two (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {pr : ℝ≥0∞} (h₁ : p₀ ≤ pr)
    (h₂ : (Fintype.card D : ℝ≥0∞)⁻¹ ≤ pr) {st w} (hw : Rel st w) {fake : X → Z → Wit}
    (hf : ∀ x z, Rel st (fake x z) ∧ leak st (fake x z) x = z) {T₀ T₁ : ℕ} {L : 𝓛}
    {ψ : Vec (Bas (Ans St Msg Leaf D X) M)} (hψ : Supp all T₀ L ψ) (Dg : Option (Proof Msg Part D) → Game (Ans St Msg Leaf D X) M β)
    (hD : ∀ π, (Dg π).Cost (wq all) T₁) :
    QClose (2 * (δ + 4 * T₁ * rt p +
        4 * rt ((2 * 2 ^ P.logN + 2 * P.n + P.maxNonce : ℕ) * pr * (T₀ + 1 : ℕ))))
      (inGame (reads (Comp.coin (U Coins) >>= P.prove romOracle st w)) >>= Dg)
      (inGame (Comp.coin (U X) >>= fun x => P.two st x (fake x (leak st w x))) >>= Dg) L ψ := by
  have h := hv.two_near hn hpos h₁ h₂ (w := fun x => fake x (leak st w x)) (fun x => (hf x _).1)
    hψ Dg hD
  simp only [(hf _ _).2] at h
  rw [two_mul]
  exact (hv.qzk hn hpos h₁ h₂ hw hψ Dg hD).trans_symm h

end Sylvanite.Nizk
