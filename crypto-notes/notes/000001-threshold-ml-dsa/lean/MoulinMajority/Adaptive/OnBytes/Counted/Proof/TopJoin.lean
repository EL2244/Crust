import MoulinMajority.Adaptive.Counted.Proof.TopLaw
import MoulinMajority.Adaptive.Counted.Statement
/-! # Chains of layers whose adversary gets an input

The port U carries the moves alone, and a separate code answers the queries from a view of the state. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Join.Keyed
open Classical Function Common Cost Cost.Val Cost.Circuit Moulin.Proof MoulinMajority.Counted.Programs
open MoulinMajority.Reduction (keyFree oneKey reads_one reads_core)
open Cost.Data (code)
open MoulinMajority.IdealSigner (Call Caller)
open MoulinMajority.Counted.Forgery (Piece oraWay pieceAt pieceOf setAt Since cells hashTo)
open MoulinMajority.Counted.Forgery.Close (keep run_keep seen wrapped)
open MoulinMajority.Counted.Forgery.Lattice (prices)
open MoulinMajority.Counted.Programs.Box (onePrices oneLast innerPrices)
open MoulinMajority.Counted.Programs.Flat (step_comp pieces_limit)
open Quantum (Same)
open scoped ENNReal
variable {I Q α J I' Q' α' I'' Q'' α'' γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {E : Library} {δ : ℝ≥0∞} {M M' : Reduction}
  {o : Q → Bool} {U : Port Q R} {L : Layer I R α I' R' α'} {rI : Rep I} {rα : Rep α} {rI' : Rep I'} {rα' : Rep α'} {f start out next : ℕ}

/-- The certificate of a chain under the port U, with one fee f for all moves. -/
def Top (E : Library) (δ : ℝ≥0∞) (M : Reduction) (o : Q → Bool) (U : Port Q R) (L : Layer I R α I' R' α') (J : Port (Q' ⊕ L.Z) (Two R' L.V))
    (S : ℕ → Rep L.σ) (rI : Rep I) (rα : Rep α) (rI' : Rep I') (rα' : Rep α') (f start out next : ℕ) : Prop :=
  (∀ x u, U.call x u → ¬ o x) ∧ Cert' E δ M o L { U with fee := fun _ => f } J S rI rα rI' rα' start (fun _ => out) fun _ => next
theorem Top.more {J S f' start' out'} (C : Top E δ M o U L J S rI rα rI' rα' f start out next) (h : f ≤ f') (h' : start ≤ start') (h'' : out ≤ out') :
    Top E δ M o U L J S rI rα rI' rα' f' start' out' next := ⟨C.1, C.2.more (fee := fun _ => f') (fun _ => h) h' fun _ => h''⟩
theorem Top.below {L' : Layer I' R' α' I'' R'' α''} {W : Port Q' R'} {W' : Port Q'' R''} {o' e n e' n' m S S' rI'' rα'' start' out' next'}
    (C : Top E δ M o U L (ontoPort E W 64 e n) S rI rα rI' rα' f start out next)
    (C' : Cert' E δ M' o' L' W (ontoPort E W' m e' n') S' rI' rα' rI'' rα'' start' (fun _ => out') fun _ => next') (tag : Tagged W o') (ho : out' ≤ next) :
    Top E δ (Programs.below M M') o U (L.comp L') (ontoPort E W' m (Sum.elim e e') (joint n n')) (twice' S S') rI rα rI'' rα'' (f + 21)
      (start + start' + 12) (out + 12) next' :=
  ⟨C.1, (C.2.comp (C'.more (fee := W.fee) (out' := fun _ => next) (fun _ => le_rfl) le_rfl fun _ => ho) (fits_marker tag)
    fun x _ _ _ _ hx hc _ => absurd hx (C.1 x _ hc)).at join_onto⟩

/-! ## The layers below a simulator -/
abbrev chain (C : Box.Caps) (κ N : ℕ) (T : Layer I R α Unit Call.Reply Box.Output) (first) (out : Chain.Claim → Chain.State → γ) (first') :=
  ((T.comp (limited' (oneKey C κ) Call.isOra N noBox)).comp (coreL (J := J) C N first)).comp
    (limited' (endAt (I' := I') C out first') Reduction.Ask.isOra N noAsk)
theorem ready {C κ N β π h r a₆ a₇ u st} {T : Layer I R α Unit Call.Reply Box.Output} {e₀ n₀ first} {out' : Chain.Claim → Chain.State → γ} {first'}
    {M₀ M₅ M₆ M₇ c} {rJ : Rep J} {rγ : Rep γ} {P : Rep T.σ} (hN : N < 2 ^ 290) (hπ : β ≤ π)
    (h₀ : ∀ u, ∃ S, Top E δ M₀ o U T (ontoPort E (boxPort β (boxFees π h r)) 64 e₀ n₀) S rI rα any (output β) f st (out + u) u ∧
      ∀ j s t, S j s t → P s t)
    (h₅ : ∀ φ u, ∃ S, CertTo' E δ M₅ Call.isOra N (oneKey C κ) (boxPort β (onePrices.at π φ)) (atop E (boxPort β φ)) S any (output β) any (output β)
      (oneLast.at π φ) (fun _ => oneLast.at π φ + u) fun _ => u)
    (h₆ : ∀ u, let φ := coreFees π h r; ∃ S, CertTo' E δ M₆ Call.isOra N (coreAt C first) (boxPort β (innerPrices.at π φ))
      (asking (askPort β φ) (oraPort β φ.ora)) S any (output β) rJ (claimed β) a₆ (fun _ => a₆ + u) (fun _ => u) ∧
      ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1))
    (h₇ : ∃ S, CertTo' E δ M₇ Reduction.Ask.isOra N (endAt C out' first') (askPort β (prices.at π ⟨0, 0, 0, h⟩))
        (atop E (hashTo (big β) h)) S rJ (claimed β) rI' rγ (2 ^ 26) (fun _ => a₇ + u) (fun _ => u) ∧
      ∀ j c x t, S j c x t → setAt (16 * j) x.set (cells t))
    (hr : ∀ f, r ≤ f → Routes E (oraPort β f) oraWay pieceAt pieceOf c) : ∃ S,
    Top E δ (chained N M₀ M₅ M₆ M₇ c) o U (chain C κ N T first out' first') (ontoPort E (hashTo (big β) h) 64 (spots e₀) (values n₀)) S rI rα rI' rγ
      (f + 63) (st + a₆ + 2 ^ 27) (out + a₆ + a₇ + u + 2 ^ 21) u ∧ ∀ j s t, S j s t → P s.1.1.1 t.fst.fst.fst ∧
      t.fst.snd.snd.fst = code (rhoOf s.1.2.2.2.1, s.1.2.2.1) ∧ ∃ i, setAt i s.2.2.set (cells t.snd.snd) := by
  obtain ⟨S₇, K, d₇⟩ := h₇
  obtain ⟨S₆, B₆, d₆⟩ := h₆ (a₇ + u + 6)
  obtain ⟨S₅, B₅⟩ := h₅ (innerFees π h r) (a₆ + (a₇ + u + 6) + 14)
  obtain ⟨S₀, B₀, d₀⟩ := h₀ (a₆ + a₇ + u + 2 ^ 20 + 26)
  rw [show oneLast.at π (innerFees π h r) = 2 ^ 20 by simp only [Price.at, Nat.zero_mul, Nat.add_zero]] at B₅
  have f₆ (x) : (askPort β (askFees π h)).fee x + 2 ^ 29 + 2 ^ 3 * β ≤ (askPort β (coreFees π h r)).fee x := by
    simp only [askPort, port, coreFees]; split_ifs <;> omega
  have r₆ := hr (coreFees π h r).ora (Nat.le_add_left ..)
  have g₅ : ∀ x, _ ≤ (boxPort β (boxFees π h r)).fee x := box_up β (onePrices.at π (innerFees π h r))
  have g₆ : ∀ x, _ ≤ (boxPort β (innerFees π h r)).fee x := box_up β (innerPrices.at π (coreFees π h r))
  have g₇ : ∀ x, _ ≤ (askPort β (askFees π h)).fee x := ask_up β (prices.at π ⟨0, 0, 0, h⟩)
  obtain ⟨ψ₅, ψ₆, φ₆, ψ₇, χ₅, χ₆, χ₇, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ : ∃ a b c d e f g, boxFees π h r = a ∧ innerFees π h r = b ∧ coreFees π h r = c ∧
      askFees π h = d ∧ onePrices.at π b = e ∧ innerPrices.at π c = f ∧ prices.at π ⟨0, 0, 0, h⟩ = g := ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇] at B₀ B₅ B₆ K f₆ r₆ g₅ g₆ g₇
  have B₅' := Programs.counted (U := boxPort β ψ₅) (d := noBox) (fee := (boxPort β χ₅).fee) B₅ hN (no_box.spec E β _)
    fun x => le_trans (by omega) (g₅ x)
  have B₆ := Programs.CertTo.split (L := coreAt C first) (route := oraWay) (ν := Piece.law) (U := askPort β ψ₇) B₆ (Below.resends_ask f₆) r₆
  have B₆' := Programs.counted (U := boxPort β ψ₆) (d := noBox) (fee := fun x => (boxPort β χ₆).fee x + 8) B₆ hN (no_box.spec E β _) g₆
  have B₇' := Programs.counted (U := askPort β ψ₇) (d := noAsk) (fee := (askPort β χ₇).fee) K hN (no_ask.spec E β _)
    fun x => le_trans (by omega) (g₇ x)
  have up := (B₀.below B₅' port_tagged (by omega)).below B₆' port_tagged (by omega)
  refine ⟨_, (up.below B₇' port_tagged le_rfl).more le_rfl (by omega) (by omega), ?_⟩
  rintro j s t ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, g₀, -⟩, g₆⟩, g₇⟩
  exact ⟨d₀ _ _ _ g₀, d₆ _ _ _ _ g₆.2.2, _, d₇ _ _ _ _ g₇.2.2⟩
section
variable {C : Box.Caps} {κ N n : ℕ} {T : Layer I R α Unit Call.Reply Box.Output}
  {first : J → Prog (Reduction.Ask ⊕ Box.Ora) (Two Reduction.Ask.Reply Box.Ora.Ans) (Unit × (keyFree C).σ)} {fin : Chain.Claim → Chain.State → γ}
  {first' : I' → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) (J × Chain.State)}
attribute [local irreducible] Common.Sends
theorem chain_same {D : Caller} {A} (h : Common.Sends Call.isOra D n) (hn : n + 4 ≤ N) (e : ∀ i, Same (D i) (T.run A i))
    (quiet : ∀ i, Law.Spends (onBelow (!Reduction.Ask.isOra ·)) (first i) 1 fun _ _ => True) (i) :
    Same ((endAt C fin first').run ((coreAt C first).run ((oneKey C κ).run D)) i) ((chain C κ N T first fin first').run A i) := by
  have b := (Reduction.profiles C).2.2.2.1
  have s₁ := Shared.Gauss.Top.sends_on Hop.tools (reads_one C κ) ((Reduction.profiles C).1 κ).2.2 h
  have s : (coreAt C first).Steps Call.isOra (onBelow (!Reduction.Ask.isOra ·)) (fun _ => True) 1 := ⟨quiet, b.host, b.last⟩
  have s₂ := Shared.Gauss.Top.sends_on Hop.tools (L := coreAt C first) ⟨(reads_core C).host, (reads_core C).weigh⟩ s s₁
  have a := step_comp (L₁ := limited' (oneKey C κ) Call.isOra N noBox) e (limit_same (sends_more h (by omega)))
  have c := step_comp (L₁ := coreL C N first) a (pieces_limit (L := coreAt C first) Forgery.Laws.pieces_ora (sends_more s₁ (by omega)))
  exact step_comp (L := endAt C fin first') (L₁ := limited' _ Reduction.Ask.isOra N noAsk) c (limit_same (sends_more s₂ (by omega))) i
variable {x : Q} {s : (chain C κ N T first fin first').σ}
theorem chain_h {y} {g : Out → R x} (h : T.host x s.1.1.1 = .ask (.inl (.ora (.h y))) fun r => .ret (g r, s.1.1.1)) :
    (chain C κ N T first fin first').host x s =
      Prog.bind (α := Out) ((s.2.2.set y).elim (call (R := Two _ _) (.inl y)) pure) fun r => .ret (g r, s) := by
  change _ <$> (_ <$> (_ <$> (T.host x s.1.1.1).serve _ _).serve _ _).serve _ _ = _
  rw [h]
  change _ <$> Prog.bind (right (_ <$> Chain.upper (_ <$> (s.2.2.set y).elim _ _))) _ = _
  cases s.2.2.set y <;> rfl
end

/-! ## The closing step -/
/-- The layer L with its answers to queries replaced by ans. -/
@[reducible] def flat (L : Layer I R α I' R' α') (o : Q → Bool) (ans : L.σ → (z : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R z)) :
    Layer I R α I' R' α' := { L with host := fun z s => if o z then (·, s) <$> ans s z else L.host z s }
theorem flat_same {ans} (H : ∀ z s, o z → Programs.Twin (L.host z s) ((·, s) <$> ans s z)) (A : I → Prog Q R α) (i) :
    Same (L.run A i) ((flat L o ans).run A i) := by
  have := twin_same L call (flat L o ans).host (fun z s => ?_) A i
  · simp only [Common.via_self] at this; exact this
  rw [show (call z).serve L.host s = L.host z s from Sim.bind_ret _]
  dsimp only
  split_ifs with h
  exacts [H z s h, .inl rfl]
variable [Data I] [Nonempty I] [Inj I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [∀ x, Inj (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)]
  [Data α'] [Nonempty α'] [Inj Q'] [Inj α'] {e : L.Z → ℕ × Val} {n : (z : L.Z) → Val → L.V z} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ}
  {good : Q → Prop} {ρ b b₀ b' m w ι B T N : ℕ} {v a : Code} {view : Val → Val} {τ : Q → ℕ}
theorem Top.close {ans : L.σ → (z : Q) → Prog _ _ (R z)} {A : I → Prog Q R α} (C : Top E δ M o U L J S rI rα (fun i w => w = code i) (sized b') f start out 0)
    (hJ : Lands J (Port.low E R' ρ e n)) (he : Injective e) (hm : ∀ z, (E.law (e z).1 (e z).2).map (n z) = L.ν z) (hU : Meets o U good w b)
    (hI : ∀ x u, rI x u → sized b x u) (hα : ∀ x, (code x).size ≤ B → rα x (code x)) (hb : b₀ ≤ b)
    (hv : ∀ t, ∃ i ≤ m, run E v t = pure (view t, i))
    (ha : ∀ j s t, S j s t → ∀ z, o z → Sim 0 (Port.low E R' ρ e n) (fun r (u : Val × ℕ) g => sized b₀ r u.1 ∧ u.2 + (code z).size + g + 6 ≤ τ z)
      (ans s z) (run E a (.pair (code z) (view t)))) (H : ∀ z s, o z → Programs.Twin (L.host z s) ((·, s) <$> ans s z))
    (hA : ∀ i, Within o good (fun x => (code x).size ≤ B) (A i) N) (hT : start + m + 10 + ι + N * (f + m + 13 + w) + (out + 6 + B + b') ≤ T) :
    let M' := wrapped M .id v a
    (∀ ok : Val → Prop, (∀ s, M'.Quick R R' E o ρ b₀ τ s → (∀ z, ¬ o z → good z →
      Cost.Ends R' E ρ (fun r _ => ∃ y, U.reply z y r.1.fst) (run E M'.host (.pair (code z) s)) 0) → ok s) → M'.Costs I' α' R' E o ρ b A ι T ok) ∧
    ∀ i : I', (code i).size ≤ ι → Adaptive.Counted.Within ρ (δ * T) (L.run A i) ((M'.layer E o).run A i) := by
  intro M'
  have host (z s t k) (hz : ¬ o z) (hg : good z) (hS : S k s t) : Sim δ (Port.low E R' ρ e n) (fun y (u : Val × ℕ) g => U.reply z y.1 u.1.fst ∧
      ∃ k', seen view S k' y.2 u.1.snd ∧ u.2 + g + k' ≤ f + m + 13 + k) (L.host z s) (run E M'.host (.pair (code z) (.pair t (view t)))) := by
    change Sim _ _ _ _ (Prog.bind (run E (.comp M.host toState) _) _)
    rw [run_state, ← Sim.bind_ret (L.host z s)]
    refine ((Sim.lands hJ (C.2.host z _ s t k hz (hU z hz hg).1 hS)).right' _).bind ?_
    rintro u _ g ⟨r, ⟨g', l, h1, k', h2, h3⟩, rfl⟩
    obtain ⟨i', h7, h8⟩ := hv r.1.snd
    change Sim _ _ _ _ (Prog.bind (run E (keep v) r.1) _)
    rw [run_keep h8]
    exact .ret ⟨h1, k', ⟨_, h2, rfl⟩, by dsimp only at h3 ⊢; omega⟩
  have B : Bounded E δ M' o good (fun x => (code x).size ≤ B) (flat L o ans) (Port.low E R' ρ e n) (seen view S) ι
      (start + m + 10 + ι) b b₀ τ (f + m + 13 + w) (out + 6 + B + b') := by
    refine ⟨hb, fun i hi => ?_, ?_, ?_, ?_⟩
    · change Sim _ _ _ _ (Prog.bind (Prog.bind (run E M.first (code i)) _) _)
      rw [← Sim.bind_ret ((flat L o ans).first i)]
      refine ((Sim.lands hJ (C.2.first i _ rfl)).right' _).bind ?_
      rintro u _ g ⟨z, ⟨g', l, h4, k, h5, h6⟩, rfl⟩
      obtain ⟨i', h7, h8⟩ := hv z.1.snd
      change Sim _ _ _ _ (Prog.bind (run E (keep v) z.1) _)
      rw [run_keep h8]
      exact .ret ⟨hI _ _ h4, k, ⟨_, h5, rfl⟩, by dsimp only; omega⟩
    · rintro z s _ k hz ⟨t, hS, rfl⟩
      dsimp only
      rw [if_pos hz]
      refine (congrArg (Sim 0 _ _ _) (run_toView' E a _ t _)).mpr (((ha k s t hS z hz).right' _).left _ ?_)
      rintro r _ g ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, rfl, by dsimp only; omega⟩
    · rintro z s _ k hz hg ⟨t, hS, rfl⟩
      dsimp only
      rw [if_neg hz]
      exact (host z s t k hz hg hS).mono fun _ _ _ ⟨h1, k', h2, h3⟩ => ⟨(hU z hz hg).2.2 _ _ h1, k', h2, by have := (hU z hz hg).2.1; omega⟩
    · rintro u s _ k hu ⟨t, hS, rfl⟩
      refine (congrArg (Sim δ _ _ _) (run_state E M.last _ t _)).mpr ((Sim.lands hJ (C.2.last u (code u) s t k (hα u hu) hS)).right _ ?_)
      rintro r z g ⟨g', l, h1, h2⟩
      exact ⟨h1.1, by have := h1.2; dsimp only; omega⟩
  have h (ok) := B.sound (ok := ok) Lands.rfl he hm hA hT
  refine ⟨fun ok hok => (h ok).1 ?_, fun i hi σ h' t hρ U => ?_⟩
  · rintro j s _ ⟨t, hS, rfl⟩ hq
    exact hok _ hq fun z hz hg => Ends.mono (fun _ _ ⟨_, _, h, _⟩ => ⟨_, h.1⟩) ((host z s t j hz hg hS).ends low_grounded 0)
  have m (l : PMF (α' × σ)) : l.toOuterMeasure U = avg l (U.indicator 1) := by
    rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun a => by by_cases e : a ∈ U <;> simp [e]
  rw [m, m, flat_same H A i σ h' t]
  exact (h fun _ => True).2 i hi σ h' t hρ _ fun a => by by_cases e : a ∈ U <;> simp [e]
end MoulinMajority.Counted.Join.Keyed
