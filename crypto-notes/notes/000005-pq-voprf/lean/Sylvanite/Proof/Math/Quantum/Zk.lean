import Sylvanite.Proof.Math.Quantum.ZkKit
import Sylvanite.Proof.Math.Nizk.RomZkLeak
import Sylvanite.Proof.Math.Oracle.Hidden
/-! Zero knowledge of the compiled proof against quantum adversaries. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Quantum Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {Z β : Type}
  {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞} {M : Reg (Q St Msg Leaf D)}

local notation "𝓛" => Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)

/-- The simulator as a program: one read, then programming. `out` makes the result from the tape,
the messages and the proof. -/
noncomputable def Hvzk.codeG {γ : Type} (hv : Hvzk P Rel leak l δ p p₀)
    (out : P.Tape D → List Msg → Option (Proof Msg Part D) → γ) (st : St) (x₁ : X) (z : Z) :
    Comp (AP (Ans St Msg Leaf D X)) APR γ :=
  askP (R := (Ans St Msg Leaf D X)) (.inl (.init st)) >>= fun h₀ => Comp.coin (U (P.Tape D)) >>= fun t =>
    Comp.coin (hv.sim st z (P.tapeXs (P.setX t x₁)) (P.tapePos (P.setX t x₁))) >>= fun v =>
      (fun _ => out (P.setX t x₁) v.1 (P.assemble st h₀ (P.setX t x₁) v).1) <$>
        progAll (P.assemble st h₀ (P.setX t x₁) v).2

/-- The simulator that returns the proof. -/
noncomputable def Hvzk.code (hv : Hvzk P Rel leak l δ p p₀) (st : St) (x₁ : X) (z : Z) :
    Comp (AP (Ans St Msg Leaf D X)) APR (Option (Proof Msg Part D)) := hv.codeG (fun _ _ π => π) st x₁ z

theorem Hvzk.run_code (hv : Hvzk P Rel leak l δ p p₀) (st x₁ z) (L : 𝓛) :
    (hv.code st x₁ z).run roP L = hv.simulate st x₁ z L := by
  simp only [Hvzk.code, Hvzk.codeG, Hvzk.simulate, askP, Comp.run_bind, Comp.run_ask, roP, Comp.run_coin,
    Comp.run_map, run_progAll, PMF.pure_map, PMF.bind_map, Hvzk.program, PMF.map_bind,
    PMF.map_comp]
  rfl

/-- The leaves that the tape leaves unopened. -/
noncomputable def Iop.unopened (P : Iop St Wit Coins Msg Part Leaf X) (st : St) (w : Wit)
    (t : P.Tape D) (c : Coins) : 𝓛 :=
  ((List.range (2 ^ P.logN)).filter (· ∉ P.tapePos t)).map fun x => P.leafEntry t x (P.leaf st w c x)

theorem Comp.trace_ans {Q : Type} {R : Q → Type} {α : Type} (H : ∀ q, R q) (c : Comp Q R α) :
    ∀ e ∈ (c.trace H).2, e.2 = H e.1 := by
  induction c with
  | pure a => simp [Comp.trace]
  | query q k ih =>
    intro e he
    simp only [Comp.trace, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih _ e he
    · rfl
  | sample p k ih => exact ih _

theorem Iop.get_body (st w c) (h₀ : D) (t : P.Tape D) (hS : P.Opens l (P.tapePos t)) (L : 𝓛) (q) :
    Log.get (((P.body st w c h₀).trace (P.ans t)).2 ++ L) q =
      Log.get (P.unopened st w t c ++
        ((P.assemble st h₀ t (P.view st w (P.tapeXs t) (P.tapePos t) c)).2 ++ L)) q := by
  rw [← List.append_assoc, Log.get_append, Log.get_append _ L]
  congr 1
  refine Log.get_of_ans (P.ans t) (Comp.trace_ans _ _) ?_ ?_
  · intro e he
    simp only [Iop.assemble, Iop.unopened, List.mem_append, List.mem_map] at he
    rcases he with ⟨x, -, rfl⟩ | he | ⟨x, -, rfl⟩
    · rfl
    · exact Comp.trace_ans _ _ e he
    · rfl
  · rw [P.trace_body]
    simp only [Iop.assemble, Iop.unopened, Iop.mid, Iop.view, ← List.map_prod_left_eq_zip,
      List.map_map, List.mem_reverse, List.mem_map, List.mem_range, Function.comp,
      List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, he | ⟨x, h1, rfl⟩, rfl⟩
      · exact ⟨e, .inr (.inl he), rfl⟩
      · by_cases h : x ∈ P.tapePos t
        · exact ⟨_, .inr (.inr ⟨x, h, rfl⟩), rfl⟩
        · exact ⟨_, .inl ⟨x, ⟨h1, h⟩, rfl⟩, rfl⟩
    · rintro ⟨e, ⟨x, h1, rfl⟩ | he | ⟨x, h1, rfl⟩, rfl⟩
      · exact ⟨_, .inr ⟨x, h1.1, rfl⟩, rfl⟩
      · exact ⟨e, .inl he, rfl⟩
      · exact ⟨_, .inr ⟨x, hS.2.2 x h1, rfl⟩, rfl⟩

theorem Hvzk.pr_unopened (hv : Hvzk P Rel leak l δ p p₀) {st w} (hw : Rel st w) (t : P.Tape D)
    (hg : hv.good st (P.tapeXs t)) (hS : P.Opens l (P.tapePos t)) (v q) :
    Pr (U Coins) (fun c => P.view st w (P.tapeXs t) (P.tapePos t) c = v ∧
      (P.unopened st w t c).get q ≠ none) ≤
      p * Pr (U Coins) fun c => P.view st w (P.tapeXs t) (P.tapePos t) c = v := by
  have key : ∀ c, (P.unopened st w t c).get q ≠ none → ∃ i < 2 ^ P.logN, i ∉ P.tapePos t ∧
      q = .inl (.leaf (2 ^ P.logN + i) (P.leaf st w c i)) := fun c h => by
    obtain ⟨e, he, rfl⟩ := Log.get_ne_none.1 h
    simp only [Iop.unopened, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact ⟨i, hi.1, hi.2, rfl⟩
  by_cases h : ∃ i < 2 ^ P.logN, i ∉ P.tapePos t ∧ ∃ ℓ, q = .inl (.leaf (2 ^ P.logN + i) ℓ)
  · obtain ⟨i, h1, h2, ℓ, h3⟩ := h
    refine (Pr_mono _ fun c _ ⟨hc, hy⟩ => ⟨hc, ?_⟩).trans
      (hv.hidden st w _ _ i v ℓ hw (by simp [Iop.tapeXs]) hg hS h1 h2)
    obtain ⟨y, -, -, hy⟩ := key c hy
    rw [h3] at hy
    simp only [Sum.inl.injEq, HQ.leaf.injEq, Nat.add_left_cancel_iff] at hy
    rw [hy.2, hy.1]
  · refine (pr_eq_zero fun c _ ⟨_, hy⟩ => ?_).trans_le zero_le
    obtain ⟨y, h1, h2, hy⟩ := key c hy
    exact h ⟨y, h1, h2, _, hy⟩

/-- The challenge of round 1. -/
def Iop.x₁ (P : Iop St Wit Coins Msg Part Leaf X) (t : P.Tape D) : X := (P.tapeXs t).getD 1 default

theorem Iop.x₁_setX (hn : 2 ≤ P.n) (t : P.Tape D) (x : X) : P.x₁ (P.setX t x) = x := by
  simp [Iop.x₁, Iop.tapeXs, Iop.setX, List.getD, show 1 < P.n from hn]

theorem Iop.ex_setX (hn : 2 ≤ P.n) (F : P.Tape D → ℝ≥0∞) :
    Ex (U (P.Tape D)) F = Ex (U X) fun x => Ex (U (P.Tape D)) fun t => F (P.setX t x) := by
  conv_lhs => rw [← P.resample_setX hn]
  simp only [ex_bind, ex_map]

/-- From the programmed prover to the simulator. The witness may depend on the challenge of
round 1, and the continuation on the tape and the view. -/
theorem Hvzk.tape_nearG (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {st} {w : X → Wit} (hw : ∀ x, Rel st (w x))
    (h₀ : D) (L : 𝓛) (K : P.Tape D → List Msg × List Leaf → Game (Ans St Msg Leaf D X) M β) {T : ℕ}
    (hK : ∀ t v, (K t v).Cost (wq all) T) {g : β → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (ψ : Vec (Bas (Ans St Msg Leaf D X) M)) :
    let A := Ex (U (P.Tape D)) fun t => Ex (U Coins) fun c =>
      cval (K t (P.view st (w (P.x₁ t)) (P.tapeXs t) (P.tapePos t) c)) g
        (((P.body st (w (P.x₁ t)) c h₀).trace (P.ans t)).2 ++ L) ψ
    let B := Ex (U X) fun x => Ex (U (P.Tape D)) fun t =>
      Ex (hv.sim st (leak st (w x) x) (P.tapeXs (P.setX t x)) (P.tapePos (P.setX t x))) fun v =>
        cval (K (P.setX t x) v) g ((P.assemble st h₀ (P.setX t x) v).2 ++ L) ψ
    A ≤ B + (δ + 4 * T * rt p) * nsq ψ ∧ B ≤ A + (δ + 4 * T * rt p) * nsq ψ := by
  intro A B
  have hle : ∀ t v L, cval (K t v) g L ψ ≤ nsq ψ := fun t v L => (eff_cval _ hg L).le ψ
  let a (t : P.Tape D) := Ex (U Coins) fun c =>
    cval (K t (P.view st (w (P.x₁ t)) (P.tapeXs t) (P.tapePos t) c)) g
      (((P.body st (w (P.x₁ t)) c h₀).trace (P.ans t)).2 ++ L) ψ
  let b (t : P.Tape D) :=
    Ex (hv.sim st (leak st (w (P.x₁ t)) (P.x₁ t)) (P.tapeXs t) (P.tapePos t)) fun v =>
      cval (K t v) g ((P.assemble st h₀ t v).2 ++ L) ψ
  have eB : B = Ex (U (P.Tape D)) b := by
    rw [Iop.ex_setX hn]
    simp only [b, Iop.x₁_setX hn]; rfl
  have ha : ∀ t, a t ≤ nsq ψ := fun t => ex_le_of_le _ fun _ _ => hle _ _ _
  have hb : ∀ t, b t ≤ nsq ψ := fun t => ex_le_of_le _ fun _ _ => hle _ _ _
  have hbad := (P.Pr_tape_xs (D := D) fun xs => ¬ hv.good st (List.ofFn xs)).trans_le (hv.rare st)
  have key : ∀ t, ¬ ¬ hv.good st (P.tapeXs t) →
      a t ≤ b t + 4 * T * rt p * nsq ψ ∧ b t ≤ a t + 4 * T * rt p * nsq ψ := fun t ht => by
    have hgd := not_not.1 ht
    have hS := P.opens_tapePos hpos t
    have h := hide_view (U Coins) (P.view st (w (P.x₁ t)) (P.tapeXs t) (P.tapePos t))
      (P.unopened st (w (P.x₁ t)) t) (hv.pr_unopened (hw _) t hgd hS) (K t) (hK t)
      (fun v => (P.assemble st h₀ t v).2 ++ L) g hg ψ
    have e2 : b t = Ex (U Coins) fun c =>
        cval (K t (P.view st (w (P.x₁ t)) (P.tapeXs t) (P.tapePos t) c)) g ((P.assemble st h₀ t
          (P.view st (w (P.x₁ t)) (P.tapeXs t) (P.tapePos t) c)).2 ++ L) ψ := by
      simp only [b, Iop.x₁]
      rw [← hv.same st _ _ _ (hw _) (by simp [Iop.tapeXs]) hgd hS, ex_map]
    rw [← e2, ← ex_congr _ fun c _ => cval_same _ (Iop.get_body st _ c h₀ t hS L)] at h
    have e : (4 : ℝ≥0∞) * T * rt p = 2 * (2 * T * rt p) := by ring
    rw [e]
    exact ⟨le_add_of_rt' h.1 (ha t), le_add_of_rt' h.2 (hb t)⟩
  rw [eB]
  exact ⟨ex_le_of_bad _ _ hbad ha fun t ht => (key t ht).1,
    ex_le_of_bad _ _ hbad hb fun t ht => (key t ht).2⟩

theorem Iop.body_fst (st w c) (h₀ : D) (t : P.Tape D) : ((P.body st w c h₀).trace (P.ans t)).1 =
    (P.assemble st h₀ t (P.view st w (P.tapeXs t) (P.tapePos t) c)).1 := by
  rw [P.trace_body]; rfl

theorem Hvzk.tape_near (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {st w} (hw : Rel st w) (h₀ : D) (L : 𝓛)
    (Dg : Option (Proof Msg Part D) → Game (Ans St Msg Leaf D X) M β) {T : ℕ} (hD : ∀ π, (Dg π).Cost (wq all) T)
    {g : β → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (ψ : Vec (Bas (Ans St Msg Leaf D X) M)) :
    let A := Ex (U Coins) fun c => Ex (U (P.Tape D)) fun t =>
      cval (Dg ((P.body st w c h₀).trace (P.ans t)).1) g
        (((P.body st w c h₀).trace (P.ans t)).2 ++ L) ψ
    let B := Ex (U X) fun x => Ex (hv.program st x (leak st w x) h₀) fun r =>
      cval (Dg r.1) g (r.2 ++ L) ψ
    A ≤ B + (δ + 4 * T * rt p) * nsq ψ ∧ B ≤ A + (δ + 4 * T * rt p) * nsq ψ := by
  have := hv.tape_nearG hn hpos (w := fun _ => w) (fun _ => hw) h₀ L
    (fun t v => Dg (P.assemble st h₀ t v).1) (fun _ _ => hD _) hg ψ
  simp only [Hvzk.program, ex_bind, ex_map, Iop.body_fst]
  rwa [Hidden.ex_comm]

theorem Hvzk.pr_asks (hv : Hvzk P Rel leak l δ p p₀) {pr : ℝ≥0∞} (h₁ : p₀ ≤ pr)
    (h₂ : (Fintype.card D : ℝ≥0∞)⁻¹ ≤ pr) (st w) (h₀ : D) (q) :
    Pr ((U Coins).bind fun c => Quantum.fresh (P.body st w c h₀)) (fun o => o.2.get q ≠ none) ≤ pr := by
  rw [pr_bind_ex]
  simp only [fresh_tape P.tapeLaw (P.slots_body st w _ h₀) le_rfl, Pr_map]
  have key : ∀ c (t : P.Tape D), Log.get ((P.body st w c h₀).trace (P.ans t)).2 q ≠ none →
      P.Key t q ∨ ∃ x, q = .inl (.leaf (2 ^ P.logN + x) (P.leaf st w c x)) := fun c t h => by
    obtain ⟨e, he, rfl⟩ := Log.get_ne_none.1 h
    rw [P.trace_body] at he
    rcases List.mem_append.1 he with he | he
    · exact .inl ((P.mid_key st h₀ t _).1 e he)
    · simp only [List.mem_reverse, List.mem_map] at he
      obtain ⟨x, -, rfl⟩ := he
      exact .inr ⟨x, rfl⟩
  by_cases h : ∃ x v, q = .inl (.leaf (2 ^ P.logN + x) v)
  · classical
    obtain ⟨x, v, rfl⟩ := h
    refine le_trans ?_ ((hv.fresh st w x v).trans h₁)
    rw [pr_eq_ex]
    refine ex_mono _ fun c _ => ?_
    split_ifs with hc
    · exact Pr_le_one _ _
    · refine (pr_eq_zero fun t _ ht => ?_).le
      rcases key c t ht with h | ⟨y, hy⟩
      · exact h
      · simp only [Sum.inl.injEq, HQ.leaf.injEq, Nat.add_left_cancel_iff] at hy
        exact hc (by rw [hy.2, hy.1])
  · refine ex_le_of_le _ fun c _ => le_trans (Pr_mono _ fun t _ ht => ?_) ((P.Pr_key q).trans h₂)
    exact (key c t ht).resolve_right fun ⟨y, hy⟩ => h ⟨y, _, hy⟩

theorem Hvzk.cost_codeG {γ : Type} (hv : Hvzk P Rel leak l δ p p₀)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) (hl : l ≤ 2 ^ P.logN)
    (out : P.Tape D → List Msg → Option (Proof Msg Part D) → γ) (st x₁ z) :
    (hv.codeG out st x₁ z).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) := by
  refine Comp.Cost.query' (n := 2 * 2 ^ P.logN + 2 * P.n + P.maxNonce) (fun h₀ => ?_) (by omega)
  refine .sample _ _ _ fun t => .sample _ _ _ fun v => ((cost_progAll _).map _).mono ?_
  have h2 := (P.mid_key st h₀ (P.setX t x₁) v).2
  have h3 := (P.opens_tapePos hpos (P.setX t x₁)).2.1
  simp only [Iop.assemble, List.length_append, List.length_map, List.length_zip]
  unfold Iop.mid at h2
  omega

theorem Hvzk.cost_code (hv : Hvzk P Rel leak l δ p p₀)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) (hl : l ≤ 2 ^ P.logN) (st x₁ z) :
    (hv.code (D := D) st x₁ z).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) :=
  hv.cost_codeG hpos hl _ st x₁ z

/-- Zero knowledge against quantum adversaries: from any state with at most `T₀` known inputs and
against any continuation of at most `T₁` calls. -/
theorem Hvzk.qzkG {γ : Type} (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {pr : ℝ≥0∞} (h₁ : p₀ ≤ pr)
    (h₂ : (Fintype.card D : ℝ≥0∞)⁻¹ ≤ pr) {st w} (hw : Rel st w) {out}
    {b : Coins → D → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) γ} (hb : P.Runs st w out b) {T₀ T₁ : ℕ} {L : 𝓛}
    {ψ : Vec (Bas (Ans St Msg Leaf D X) M)} (hψ : Supp all T₀ L ψ) (Dg : γ → Game (Ans St Msg Leaf D X) M β)
    (hD : ∀ π, (Dg π).Cost (wq all) T₁) :
    QClose (δ + 4 * T₁ * rt p +
        4 * rt ((2 * 2 ^ P.logN + 2 * P.n + P.maxNonce : ℕ) * pr * (T₀ + 1 : ℕ)))
      (inGame (reads (Comp.coin (U Coins) >>= fun c => romOracle.hash (.init st) >>= b c)) >>= Dg)
      (inGame (Comp.coin (U X) >>= fun x => hv.codeG out st x (leak st w x)) >>= Dg) L ψ := by
  intro g hg
  let f (o : γ × 𝓛) := cval (Dg o.1) g o.2
  have hf : ∀ o, Eff (f o) := fun o => eff_cval _ hg _
  have e1 : cval (inGame (reads (Comp.coin (U Coins) >>= fun c =>
      romOracle.hash (.init st) >>= b c)) >>= Dg) g L ψ =
      wp (cread (.inl (.init st)) L) (fun (o : D × 𝓛) φ => Ex (U Coins) fun c =>
        wp (readK (b c o.1) o.2) f φ) ψ := by
    rw [cval_bind', sim_reads, wp_Ex]
    exact tsum_congr fun c => congrArg _ (wp_bind _ _ _ _)
  have e2 : cval (inGame (Comp.coin (U X) >>= fun x => hv.codeG out st x (leak st w x)) >>= Dg)
      g L ψ = wp (cread (.inl (.init st)) L) (fun (o : D × 𝓛) φ => Ex (U X) fun x =>
        Ex (U (P.Tape D)) fun t =>
        Ex (hv.sim st (leak st w x) (P.tapeXs (P.setX t x)) (P.tapePos (P.setX t x))) fun v =>
          f (out (P.setX t x) v.1 (P.assemble st o.1 (P.setX t x) v).1,
            (P.assemble st o.1 (P.setX t x) v).2 ++ o.2) φ) ψ := by
    rw [cval_bind', wp_Ex]
    refine tsum_congr fun x => congrArg _ ?_
    refine (wp_bind (cread (.inl (.init st)) L) _ _ _).trans (congrArg (wp _ · ψ) ?_)
    funext o φ
    refine tsum_congr fun t => congrArg _ ?_
    exact tsum_congr fun v => congrArg _ (congrArg (wp · _ φ) (sim_progAll_map _ _ o.2))
  have hs := co_supp all (.inr (.ask (.inl (.init st)))) hψ
  have hsub := co_sub (M := M) (.inr (.ask (R := (Ans St Msg Leaf D X)) (.inl (.init st)))) L
  have ea : (P.tapeLaw (D := D)).ans = P.ans := rfl
  have hask : ∀ h₀ q, Pr ((U Coins).bind fun c => Quantum.fresh (b c h₀))
      (fun o => o.2.get q ≠ none) ≤ pr := fun h₀ q => by
    have := hv.pr_asks h₁ h₂ st w h₀ q
    simp only [pr_bind_ex, fresh_tape P.tapeLaw (P.slots_body st w _ _) le_rfl,
      fresh_tape P.tapeLaw (hb.slots _ _) le_rfl, Pr_map, ea, hb.trace] at this ⊢
    exact this
  have key := fun (o : D × 𝓛) (φ : Vec (Bas (Ans St Msg Leaf D X) M)) (h : Supp all (T₀ + 1) o.2 φ) =>
    And.intro (resample_slots (U Coins) (b · o.1) (hb.slots · o.1) (hb.cost · o.1) (hask o.1) h hf)
      (hv.tape_nearG hn hpos (w := fun _ => w) (fun _ => hw) o.1 o.2
        (fun t v => Dg (out t v.1 (P.assemble st o.1 t v).1)) (fun _ _ => hD _) hg φ)
  simp only [fresh_tape P.tapeLaw (hb.slots _ _) le_rfl, ex_map, ea, hb.trace, Iop.body_fst,
    Hidden.ex_comm (U Coins) (U (P.Tape D))] at key
  have hq : wq (M := M) all (.inr (.ask (R := (Ans St Msg Leaf D X)) (.inl (.init st)))) = 1 := by simp [wq, weight]
  rw [hq] at hs
  rw [e1, e2]
  refine ⟨wp_le_add_nsq hsub (hs.mono fun o φ h => ?_), wp_le_add_nsq hsub (hs.mono fun o φ h => ?_)⟩
  · refine (key o φ h).1.1.trans ((add_le_add (key o φ h).2.1 le_rfl).trans_eq ?_)
    rw [add_assoc, ← add_mul]
  · refine (key o φ h).2.2.trans ((add_le_add (key o φ h).1.2 le_rfl).trans_eq ?_)
    rw [add_assoc, ← add_mul, add_comm (4 * rt _)]

theorem Hvzk.qzk (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {pr : ℝ≥0∞} (h₁ : p₀ ≤ pr)
    (h₂ : (Fintype.card D : ℝ≥0∞)⁻¹ ≤ pr) {st w} (hw : Rel st w) {T₀ T₁ : ℕ} {L : 𝓛}
    {ψ : Vec (Bas (Ans St Msg Leaf D X) M)} (hψ : Supp all T₀ L ψ) (Dg : Option (Proof Msg Part D) → Game (Ans St Msg Leaf D X) M β)
    (hD : ∀ π, (Dg π).Cost (wq all) T₁) :
    QClose (δ + 4 * T₁ * rt p +
        4 * rt ((2 * 2 ^ P.logN + 2 * P.n + P.maxNonce : ℕ) * pr * (T₀ + 1 : ℕ)))
      (inGame (reads (Comp.coin (U Coins) >>= P.prove romOracle st w)) >>= Dg)
      (inGame (Comp.coin (U X) >>= fun x => hv.code st x (leak st w x)) >>= Dg) L ψ :=
  hv.qzkG hn hpos h₁ h₂ hw (b := P.body st w)
    (P.runs_body st w) hψ Dg hD

/-- The same for the prover that also returns what it shows. -/
theorem Hvzk.qzkL [DecidableEq (Q St Msg Leaf Digest)] {M : Reg (Q St Msg Leaf Digest)}
    (hv : Hvzk P Rel leak l δ p p₀) (shown : St → List Msg → List X → Words)
    (tried : X → Words) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {pr : ℝ≥0∞} (h₁ : p₀ ≤ pr)
    (h₂ : (Fintype.card Digest : ℝ≥0∞)⁻¹ ≤ pr) {st w} (hw : Rel st w) {T₀ T₁ : ℕ} {L ψ}
    (hψ : Supp all T₀ L ψ)
    (Dg : Words × Option (Proof Msg Part Digest) → Game (Ans St Msg Leaf Digest X) M β)
    (hD : ∀ π, (Dg π).Cost (wq all) T₁) :
    QClose (δ + 4 * T₁ * rt p +
        4 * rt ((2 * 2 ^ P.logN + 2 * P.n + P.maxNonce : ℕ) * pr * (T₀ + 1 : ℕ)))
      (inGame (reads (Comp.coin (U Coins) >>= P.proveL shown tried romOracle st w)) >>= Dg)
      (inGame (Comp.coin (U X) >>= fun x =>
        hv.codeG (fun t ms π => (P.shownBy shown tried st t ms, π)) st x (leak st w x)) >>= Dg) L ψ := by
  rw [funext (P.proveL_eq shown tried st w)]
  exact hv.qzkG hn hpos h₁ h₂ hw (P.runs_bodyL shown tried st w) hψ Dg hD

end Sylvanite.Nizk
