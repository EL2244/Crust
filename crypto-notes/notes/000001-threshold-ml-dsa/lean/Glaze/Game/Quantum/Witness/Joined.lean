import Glaze.Game.Quantum.Proof.Joined.Lifted
import Glaze.Game.Proof.Closed
import Glaze.Game.Witness.All
import Glaze.Game.Fixed.Main
/-! # The premises of the joined claims are met with a query in superposition, and the game can be won -/
noncomputable section
namespace Glaze.Game.Quantum.Witness.Joined
open Common hiding Vec
open Common.Threshold Classical _root_.Quantum OnEngine
open MoulinUnaided.EngineWire (Suite Bounded)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {C : Finset (Party Γ.ρ)} {R : ℕ}
/-- One slot over two inputs, with answers in the group of 32 bytes. -/
abbrev regs : Regs := { X := Fin 2, V := B32, W := Unit, K := 1 }
/-- A forger that has party `i` approve a message, calls `G` once, queries the stream of the deal at two seeds in equal superposition, and outputs a fixed signature
on another message. -/
def querying (Φ : Suite (setup Γ C R)) (i : Party Γ.ρ) : Networked (All.model D oneKey k n Qr) Φ Nothing :=
  ⟨regs, fun z => if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0, fun x =>
    .ask (.inl (.base (.inl (.step i 0 (.inl (.sign ⟨holding x.1.1.1, Finset.univ, [0], default⟩)))))) fun _ => .ask (.inl (.G (.crs 0))) fun _ =>
    .layer {0} (fun b => .ask (.inl (.base (.inl (.oracle (.inr (.stream fun _ => b.castLE (by decide))))))) fun y => .ret (y.elim 0 (·.2.1)))
      (.ret ⟨holding x.1.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- Both seeds have a nonzero amplitude. The forger makes one query, one move and one call of `G`. The program that it plays does not meet the count of one call
that the classical claims ask for. -/
def Queries : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k n Qr C R (Φ : Suite (setup Γ C R)) i,
  let 𝒜 : Networked (All.model D oneKey k n Qr) Φ Nothing := querying Φ i; let A := 𝒜.plays fun _ => .pure ()
  (∀ x, (querying (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) Φ i).start (x, 0, ()) ≠ 0) ∧ 𝒜.Counts 1 1 0 1 ∧ Bounded A 0 1 ∧ ¬ OnWire.Counted A 1 2
/-- The premises of `Secure` and `SecureInFigures` hold together at the caps, for the written setting of each row and each list of signer sets, with `T - 1` corrupt parties.
The suite of the proof has one key and a constant PRF, so it shows no channels with small advantages. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∀ L, let Γ := ρ.written L
  ∃ (P : Routine Γ.ρ Γ.R) (n : Numbers) (U : PieceSet Γ.ρ) (i : Party Γ.ρ) (Φ : Suite (setup Γ U.1 (2 ^ 72))),
  i ∉ U.1 ∧ P.Meets (2⁻¹ ^ 44) ∧ n.Qa = 2 ^ 72 ∧ n.R ≤ 1.55 ∧ n.spill = 2⁻¹ ^ 272 ∧
  Sized Γ n (Fintype.card Φ.Tag) (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 96) (2 ^ 72) (2 ^ 72) (2 ^ 180) ∧
  ∀ oneKey, let 𝒜 : Networked (All.model P.draws oneKey 256 n (2 ^ 64)) Φ Nothing := querying Φ i
    𝒜.Counts (2 ^ 96) (2 ^ 64) (2 ^ 96) (2 ^ 72) ∧ Bounded (𝒜.plays fun _ => .pure ()) (2 ^ 72) (2 ^ 180)
/-- A control. With no deal, an adversary with three classical calls forges for certain. -/
def Won : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey R n Qr (Φ : Suite (setup Γ ∅ R)) r, Γ.ρ ∈ rows →
  ∃ 𝒜 : Networked (All.model D oneKey 0 n Qr) Φ Nothing, let A := 𝒜.plays fun _ => .pure ()
    𝒜.Counts 0 0 3 0 ∧ Bounded A 0 0 ∧ OnWire.forgery r A = 1
/-- A control. The layer draws at each call of `G`, so it cannot answer such a call in superposition, whatever calls below are allowed. -/
def ClassicalG : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r x s a c,
  ¬ ∃ f, Law.Plain a f c ∧ (overCoins M Φ r).host (.G x) s = (·, s) <$> f

theorem every_calls {Q Z α : Type} {RQ : Q → Type} {V : Z → Type} {S : Regs} {o : Q → Bool} (ν) {f : S.X → Prog (Q ⊕ Z) (Two RQ V) S.V}
    (hf : ∀ x, ∃ (y : Q) (g : RQ y → S.V), o y = false ∧ f x = .ask (.inl y) fun r => .ret (g r)) (a : α) (T) :
    ((_root_.Quantum.every f >>= fun _ => pure a).serve (Common.keeps ν) T).Calls o 0 := by
  have all (m : ℕ) (e : Fin m → S.X) {β : Type} (k : (Fin m → S.V) → β) : ((each m (fun j => f (e j)) >>= fun v => pure (k v)).serve (Common.keeps ν) T).Calls o 0 := by
    induction m with
    | zero => trivial
    | succ m ih =>
      obtain ⟨y, g, hy, e'⟩ := hf (e 0)
      simp only [each, e', LawfulMonad.bind_assoc, pure_bind]
      exact ⟨by simp [hy], fun r => (ih (fun j => e j.succ) fun v => k (Fin.cons (g r) v)).mono (Nat.zero_le _)⟩
  simp only [_root_.Quantum.every, bind_map_left]
  exact all _ _ fun _ => a
theorem two_calls {Q Z α β : Type} {RQ : Q → Type} {V : Z → Type} {o : Q → Bool} (ν) {m : ℕ} (e : m = 2) {f : Fin m → Prog (Q ⊕ Z) (Two RQ V) β}
    (hf : ∀ j, ∃ (y : Q) (g : RQ y → β) (_ : RQ y), o y = true ∧ f j = .ask (.inl y) fun r => .ret (g r)) (c : _ → Prog _ _ α) (T) :
    ¬ Law.Calls o (Prod.fst <$> (each m f >>= c).serve (Common.keeps ν) T) 1 := by
  subst e
  obtain ⟨y, g, r, hy, e⟩ := hf 0
  obtain ⟨y', g', -, hy', e'⟩ := hf (Fin.succ 0)
  simp only [each, e, e']
  exact fun u => absurd (u.2 r).1 (by simp [hy, hy'])
theorem queries : Queries := by
  intro Γ D oneKey k n Qr C R Φ i 𝒜 A
  refine ⟨fun x => ?_, ⟨⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨fun x => ?_, fun x => ?_, Nat.zero_le _⟩, fun h => ?_⟩
  · have r : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by simp
    simp only [querying]
    exact fun e => r ((if_pos (Eq.refl _)).symm.trans e)
  · show ∑ z : regs.Basis, ‖if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1
    have (x : Fin 1 → Fin 2) : ∑ y : (Fin 1 → B32) × Unit, ‖if (x, y).2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1 / 2 := by
      rw [Finset.sum_eq_single (0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => this x]; simp
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => Prog.Calls.map (every_calls _ (fun _ => ⟨_, _, rfl, rfl⟩) _ _)⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => Prog.Calls.map (every_calls _ (fun _ => ⟨_, _, rfl, rfl⟩) _ _)⟩⟩
  · have one := ((h (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).1.2 none).2 0
    replace one : Law.Calls OnWire.isOracle (Prod.fst <$> (_root_.Quantum.every (S := regs) _ >>= fun _ => pure _).serve (Common.keeps _) _) 1 := one
    simp only [_root_.Quantum.every, bind_map_left] at one
    refine two_calls _ (Fintype.card_fin 2) (fun _ => ⟨_, _, ?_, ?_, rfl⟩) _ _ one
    exacts [none, rfl]
theorem allMet : AllMet := fun ρ h L => by
  obtain ⟨x, -, le, sp⟩ := written_specified h L (Qa := 2 ^ 72) (Qs := 2 ^ 64) (q := 0) (qM := 0) le_rfl le_rfl (by norm_num [Numbers.proved, Numbers.total])
  obtain ⟨σ, sharp⟩ := Fixed.Main.sharpExists ρ h
  obtain ⟨hT, hN, -⟩ := rows_sizes _ h
  obtain ⟨U, hU⟩ := Finset.powersetCard_nonempty (n := ρ.T - 1) (s := (Finset.univ : Finset (Party ρ))).2
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  replace hU := (Finset.mem_powersetCard.1 hU).2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := U) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  refine ⟨programs ρ σ, _, ⟨U, hU⟩, i, { K := Unit, Tag := B32, W := Moulin.Engine.Piece, enc := .refl _, hash := 0, F := fun _ _ => default }, hi,
    Fixed.Meets.mono (Fixed.Main.programsMeet ρ h σ sharp) (by positivity) Fixed.finer, rfl, le, rfl,
    ⟨⟨sp, le.trans (by norm_num), by simp⟩, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, fun oneKey => ?_⟩
  obtain ⟨-, c, b, -⟩ := queries (ρ.written L) (programs ρ σ).draws oneKey 256 { Numbers.proved (2 ^ 72) (2 ^ 64) 0 0 with R := x } (2 ^ 64) U (2 ^ 72) _ i
  exact ⟨⟨⟨c.1.1, fun y => (c.1.2 y).mono (fun _ u => u) (by norm_num) (by norm_num) (by norm_num)⟩, fun y => Law.calls_mono (c.2 y) (by norm_num)⟩,
    fun y => (b.messages y).mono (by norm_num), fun y => (b.hashes y).mono (by norm_num), le_rfl⟩
theorem won : Won := fun Γ D oneKey R n Qr Φ r row => by
  obtain ⟨w, b, c⟩ := All.Control.noDeal Γ D oneKey R n Qr Φ r row
  obtain ⟨𝒜, e, u⟩ := Joining.wireCovers Γ _ _ _ R Φ _ 3 0 c
  exact ⟨𝒜, u, e ▸ b, e ▸ w⟩
theorem classicalG : ClassicalG := by
  rintro Γ P M C R Φ r x s a c ⟨f, u, e⟩
  cases f
  · cases e
  · exact u
  · cases e
end Glaze.Game.Quantum.Witness.Joined
