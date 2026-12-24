import Glaze.Game.Quantum.Witness.AllOracles
/-! # The premises of the claims with all oracles in superposition are met with a query of `G` at all totals of a toss -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Quantum.Witness.AllTotals
open Common hiding Vec
open Common.Threshold Classical _root_.Quantum OnEngine Tossing
open Moulin.Engine (Piece)
open MoulinUnaided.EngineWire (Suite Bounded)
open Witness.Joined (every_calls)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {C : Finset (Party Γ.ρ)} {R : ℕ}
/-- One slot over all totals, with answers in the group of the weights that a toss holds for dealt points. -/
abbrev regs : Regs := { X := Piece, V := Moulin.Engine.Coin, W := Unit, K := 1 }
/-- The amplitude `c` at each input beside the answer 0. -/
def flat (S : Regs) (c : ℝ) (z : S.Basis) : ℂ := if z.2.1 = 0 then c else 0
/-- A forger that has party `i` approve a message, queries `G` for a toss at all `2⁵¹²` totals in equal superposition, and outputs a fixed signature on another message. -/
def searching (Φ : Suite (setup Γ C R)) (i : Party Γ.ρ) : Networked (All.model D oneKey k n Qr) Φ Nothing :=
  ⟨regs, flat regs (2⁻¹ ^ 256), fun x =>
    .ask (.inl (.base (.inl (.step i 0 (.inl (.sign ⟨holding x.1.1.1, Finset.univ, [0], default⟩)))))) fun _ =>
    .layer {0} (fun m => .ask (.inl (.G (.toss ((⟨.make 0⟩, fun _ => .inr 0), .four) m))) fun y => .ret y.2)
      (.ret ⟨holding x.1.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- The calls of `G` for a toss at the total `m`. -/
def atTotal {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Φ : Suite G} (m : Piece) : MoulinUnaided.EngineWire.Move F Φ → Bool
  | .G (.toss _ m') => decide (m' = m) | _ => false
/-- Each total has a nonzero amplitude, and the program that the forger plays calls `G` at each total. The forger makes one query and one move. As a control, it meets no counts of
`Statement/Joined`, and its program meets no count of under `2⁵¹²` calls of `G`, so not the cap `2¹⁸⁰` of the claims with classical calls of `G`. -/
def Searches : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k n Qr C R (Φ : Suite (setup Γ C R)) i,
  let 𝒜 : Networked (All.model D oneKey k n Qr) Φ Nothing := searching Φ i; let A := 𝒜.plays fun _ => .pure ()
  (∀ x, (searching (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) Φ i).start (x, 0, ()) ≠ 0) ∧ (∀ m x, ¬ Law.Calls (atTotal m) (A x) 0) ∧
  AllCounts 𝒜 1 1 0 1 ∧ Mailed A 0 ∧ (∀ q d h l, ¬ 𝒜.Counts q d h l) ∧ ∀ m, ∀ g < 2 ^ 512, ¬ Bounded A m g
/-- The premises of `AllSecure`, `AllInFigures`, their forms on points and `ShortSummed` hold together at the caps for this forger, as in `Witness/AllOracles` and with the limits named there. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∀ L, let Γ := ρ.written L
  ∃ (P : Routine Γ.ρ Γ.R) (n : Numbers) (U : PieceSet Γ.ρ) (i : Party Γ.ρ) (Φ : Suite (setup Γ U.1 (2 ^ 72))),
  i ∉ U.1 ∧ P.Meets (2⁻¹ ^ 44) ∧ n.Qa = 2 ^ 72 ∧ n.R ≤ 1.55 ∧ n.spill = 2⁻¹ ^ 272 ∧
  Sized Γ n (Fintype.card Φ.Tag) (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 95 + 520 * 2 ^ 72) (2 ^ 72) (2 ^ 72) 0 ∧
  ∀ oneKey, let 𝒜 : Networked (All.model P.draws oneKey 256 n (2 ^ 64)) Φ Nothing := searching Φ i
    AllCounts 𝒜 (2 ^ 96) (2 ^ 64) (2 ^ 95) (2 ^ 72) ∧ Mailed (𝒜.plays fun _ => .pure ()) (2 ^ 72)

theorem many_calls {Q Z α β : Type} {RQ : Q → Type} {V : Z → Type} {o : Q → Bool} (ν) {m : ℕ} {f : Fin m → Prog (Q ⊕ Z) (Two RQ V) β}
    (hf : ∀ j, ∃ (y : Q) (g : RQ y → β) (_ : RQ y), o y = true ∧ f j = .ask (.inl y) fun r => .ret (g r)) (c : _ → Prog _ _ α) (T) {g : ℕ}
    (u : Law.Calls o (Prod.fst <$> (each m f >>= c).serve (Common.keeps ν) T) g) : m ≤ g := by
  induction m generalizing g with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨y, e, r, hy, eq⟩ := hf 0
    simp only [each, eq, LawfulMonad.bind_assoc, pure_bind] at u
    have a : (o y).toNat ≤ g := u.1
    have b := ih (fun j => hf j.succ) (fun v => c (Fin.cons (e r) v)) (g := g - (o y).toNat) (u.2 r)
    rw [hy] at a b
    simp only [Bool.toNat_true] at a b
    omega
theorem no_call {Q Z α β : Type} {RQ : Q → Type} {V : Z → Type} {o : Q → Bool} (ν) {m : ℕ} {f : Fin m → Prog (Q ⊕ Z) (Two RQ V) β}
    (hf : ∀ j, ∃ (y : Q) (g : RQ y → β) (_ : RQ y), f j = .ask (.inl y) fun r => .ret (g r)) (c : _ → Prog _ _ α) (T)
    (u : Law.Calls o (Prod.fst <$> (each m f >>= c).serve (Common.keeps ν) T) 0) (j) (y : Q) (k) (e : f j = .ask (.inl y) k) : ¬ o y := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    obtain ⟨y', g, r, eq⟩ := hf 0
    simp only [each, eq, LawfulMonad.bind_assoc, pure_bind] at u
    induction j using Fin.cases with
    | zero =>
      obtain rfl : y' = y := by have := eq.symm.trans e; injection this with this; exact Sum.inl.inj this
      have a : (o y').toNat ≤ 0 := u.1
      cases h : o y' <;> simp_all
    | succ j => exact ih (fun j => hf j.succ) (fun v => c (Fin.cons (g r) v)) (Law.calls_mono (u.2 r) (Nat.sub_le ..)) j e
theorem mass_flat {X V : Type} [Fintype X] [Fintype V] [AddCommGroup V] (c : ℝ) :
    mass (flat { X, V, W := Unit, K := 1 } c) = Fintype.card X * c ^ 2 := by
  have (x : Fin 1 → X) : ∑ y : (Fin 1 → V) × Unit, ‖flat { X, V, W := Unit, K := 1 } c (x, y)‖ ^ 2 = c ^ 2 := by
    rw [Finset.sum_eq_single (0, ()) (fun z _ h => by simp [flat, show z.1 ≠ 0 from fun e => h (Prod.ext e rfl)]) (by simp)]; simp [flat]
  rw [mass, Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => this x]; simp
theorem unit_mass : Fintype.card Piece * ((2⁻¹ : ℝ) ^ 256) ^ 2 = 1 := by
  rw [MoulinUnaided.EngineWire.card_piece, ← pow_mul, Nat.cast_pow, ← mul_pow, Nat.cast_ofNat, mul_inv_cancel₀ two_ne_zero, one_pow]
/-- The same forger on any finite set of inputs. -/
def probe (X : Type) [Fintype X] (e : X → Piece) (c : ℝ) (Φ : Suite (setup Γ C R)) (i : Party Γ.ρ) : Networked (All.model D oneKey k n Qr) Φ Nothing :=
  ⟨{ X, V := Moulin.Engine.Coin, W := Unit, K := 1 }, flat _ c, fun x =>
    .ask (.inl (.base (.inl (.step i 0 (.inl (.sign ⟨holding x.1.1.1, Finset.univ, [0], default⟩)))))) fun _ =>
    .layer {0} (fun m => .ask (.inl (.G (.toss ((⟨.make 0⟩, fun _ => .inr 0), .four) (e m)))) fun y => .ret y.2)
      (.ret ⟨holding x.1.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
theorem probes (X : Type) [Fintype X] (x₀ : X) (e : X → Piece) {c : ℝ} (unit : Fintype.card X * c ^ 2 = 1) (Φ : Suite (setup Γ C R)) (i) :
    let 𝒜 : Networked (All.model D oneKey k n Qr) Φ Nothing := probe X e c Φ i; let A := 𝒜.plays fun _ => .pure ()
    (∀ m x, ¬ Law.Calls (atTotal (e m)) (A x) 0) ∧ AllCounts 𝒜 1 1 0 1 ∧ Mailed A 0 ∧ (∀ q d h l, ¬ 𝒜.Counts q d h l) ∧ ∀ m, ∀ g < Fintype.card X, ¬ Bounded A m g := by
  intro 𝒜 A
  refine ⟨fun m x h => ?_, ⟨⟨(mass_flat c).trans unit, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨fun x => ?_, Nat.zero_le _⟩, fun q d h l c => ?_, fun m g hg h => ?_⟩
  · have one : Law.Calls _ (Prod.fst <$> (_root_.Quantum.every (S := { X, V := Moulin.Engine.Coin, W := Unit, K := 1 }) _ >>= fun _ => pure _).serve (Common.keeps _) _) 0 := h.2 none
    simp only [_root_.Quantum.every, bind_map_left] at one
    refine no_call _ (fun _ => ⟨_, _, ?_, rfl⟩) _ _ one (Fintype.equivFin X m) _ _ rfl ?_
    exacts [Φ.plan.μ.support_nonempty.some, by simp [atTotal]]
  · exact ⟨le_rfl, fun _ => Prog.Calls.map (every_calls _ (fun _ => ⟨_, _, rfl, rfl⟩) _ _)⟩
  · exact Bool.false_ne_true (((c.1.2 (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).2 none).1 x₀).1
  · have one := (h.hashes (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).law.2 none
    replace one : Law.Calls _ (Prod.fst <$> (_root_.Quantum.every (S := { X, V := Moulin.Engine.Coin, W := Unit, K := 1 }) _ >>= fun _ => pure _).serve (Common.keeps _) _) g := one
    simp only [_root_.Quantum.every, bind_map_left] at one
    refine (hg.trans_le (many_calls _ (fun _ => ⟨_, _, ?_, ?_, rfl⟩) _ _ one)).false
    exacts [Φ.plan.μ.support_nonempty.some, rfl]
theorem searches : Searches := fun Γ D oneKey k n Qr C R Φ i => by
  have r : ((2⁻¹ ^ 256 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have := probes (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) Piece 0 id unit_mass Φ i
  rw [MoulinUnaided.EngineWire.card_piece] at this
  exact ⟨fun x e => r ((if_pos (Eq.refl _)).symm.trans e), this⟩
theorem allMet : AllMet := fun ρ h L => by
  obtain ⟨P, n, U, i, Φ, hi, m, a, b, c, z, -⟩ := AllOracles.allMet ρ h L
  refine ⟨P, n, U, i, Φ, hi, m, a, b, c, z, fun oneKey => ?_⟩
  obtain ⟨-, -, c, b, -⟩ := searches (ρ.written L) P.draws oneKey 256 n (2 ^ 64) U.1 (2 ^ 72) Φ i
  exact ⟨⟨⟨c.1.1, fun y => (c.1.2 y).mono (fun _ u => u) (by norm_num) (by norm_num) (by norm_num)⟩, fun y => Law.calls_mono (c.2 y) (by norm_num)⟩,
    fun y => (b.1 y).mono (by norm_num), le_rfl⟩
end Glaze.Game.Quantum.Witness.AllTotals
