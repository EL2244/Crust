import Block.Active.Proof.Game.Split
import Block.Active.Proof.Game.Clash
import Block.Active.Proof.Game.Order
import Block.Active.Proof.Lower.Top
/-! # The claims under an active network, from their parts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
set_option linter.unusedSectionVars false
variable [p : Params]
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T) (A : Player Q T L n κ σ X (Forgery τ))

omit [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem read_fits (hF : EngineWire.Forgets) {RX : X → Type} (B : Beside (heard Q T L n) T.suite RX (Forgery τ))
    (hB : ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ) (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) 0) :
    (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).Calls
      (Sum.elim (Sum.elim (fun y => stray (T := T) (.inl (.inl y))) fun _ => false) fun _ => false) 0 := by
  let o : Ora (Z.setup C R) → Bool := fun y => stray (T := T) (.inl (.inl y))
  have inn {β : Type} (p : Prog Oracle Oracle.Answer β) : (inner (G := Z.setup C R) p).Calls o 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine read_calls (τ := τ) (o := o) _ C _ _ ?_ (fun a w => ?_) (fun i k x c s => ?_) (fun bad c y z => ?_) hB
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) (inn _) fun _ => trivial) fun _ => trivial
  · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
  · rcases y with _ | _ | _ | y | _
    rotate_right
    · trivial
    · exact (inn _).map
    · trivial
    · trivial
    · refine .ite trivial (Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x w => ?_) (hF _ _ _ _ _ _ _ y _).2 _))
      rcases x with x | x
      exacts [inn _, ⟨(one_mul _).ge, fun _ => trivial⟩]
attribute [local irreducible] readGame in
theorem no_stray (hR : Readers) (hF : EngineWire.Forgets) :
    (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (declaring party F₀ A)).Calls stray 0 := by
  refine (Prog.Calls.or (read_fits hF (declaring party F₀ A) fun w => ?_) ((hR τ _ _ _ _ _ _ _ _ _ C _).2 _)).of_le (by rintro ((_ | _) | _) <;> simp [stray])
  refine .sample_bind fun v => Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0)
    (o := Sum.elim (realMoves (τ := τ) (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) (fun y U => ?_)
    (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0)) _)
  · rcases y with y | (_ | _ | ⟨j, c, x⟩) | ⟨s, a, u, c⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · trivial
    · trivial
    · simp only [within, dealer, via_map, public_via', MoulinUnaided.KeyChain.publicSide, byOrigin, Suite.lookup]
      cases Channels.slotOf (fun s => (v.2 s).1) j c none; · trivial
      simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
    · simp only [within, dealer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
omit [AddCommGroup (Octets 32)] in
theorem card_octets (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] game collisions MoulinUnaided.Crossed.terms MoulinUnaided.Crossed.faults compileParts MoulinUnaided.Crossed.judged readGame Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr reduce alone declaring in
theorem toScheme (hK : MoulinUnaided.Crossed.Claim) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : OnBoard) (hA : Asking)
    (hE : EngineWire.Apart.Compiles) (hM : EngineWire.Apart.SameMoves) (hN : NetToScheme) : ToScheme := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d₀ b ok inj
  obtain ⟨quiet, bud, asks⟩ := hA Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d₀ b
  have a := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) inj
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
  have c := clash_le party F₀ A
  have d := ((((((judged_same party F₀ ((board Q T L n).bearing.unanswered 4) A).serve MoulinUnaided.Crossed.marking ⟨fun _ => False, fun _ => False, False⟩).map
    fun r => r.1 ∧ ¬ r.2.late).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)).trans_le
    (split_le _ (no_stray party F₀ A hR hF))
  rw [← alone_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (watched Q T L n) _ _ _ _ bud
  have f := (hB Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := hE _ _ (rest Q Z C R) (rules n) T.engine T.wider L _ _ _ (setup_ok ok) (rules_ok layouts_fit n) blind asks
  have y := hN Q Z C R _ n (compileParts L (plainly party F₀ A)) ok (EngineWire.names _ L (setup_ok ok)) (orderly b.order) (joins hM b.blocks)
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {r P c c' k₁ k₂ P₁ P₂ P₃ N Y u u' s m g t : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (h : N ≤ Y) (u₁ : u ≤ u') : r ≤ Y + g + u' + (s + 256 * m) / t + c' + (k₁ + k₂) := by
    rw [add_div]; linarith
  unfold total keyTerms
  rw [← t]
  exact sum a c d e f g y le_rfl
theorem total_mono {s h m q} {x y : ℝ} (le : x ≤ y) : total party F₀ Ψ A s h m q x ≤ total party F₀ Ψ A s h m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left le (Real.exp_pos _).le
  simp only [total, mul_add]; linarith
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] reduced forgery total Law.Calls Sends Block.Refused.forgery reduction in
theorem secure (hS : ToScheme) (hN : Counted) {N l} (hC : Block.Refused.Secure N l) : Secure N l := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d₀ b α ok inj hb ha hQ a1 a2 le
  obtain ⟨c, c'⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d₀ b
  obtain ⟨h₁, h₂⟩ := hC Q C (reduced party F₀ A) α k _ hb ha ⟨hQ, a1, a2, c, c', le⟩
  have e := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d₀ b ok inj
  exact ⟨e.trans (total_mono party F₀ Ψ A h₁), e.trans (total_mono party F₀ Ψ A h₂)⟩
end MoulinBlock.Active
