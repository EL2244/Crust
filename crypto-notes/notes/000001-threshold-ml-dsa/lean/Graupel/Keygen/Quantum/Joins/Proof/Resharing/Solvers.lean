import Graupel.Keygen.Quantum.Joins.Proof.Resharing.Layers
import Graupel.Keygen.Quantum.Proof.Ideal.Behind
/-! # The solvers across resharing, behind the reduction from all rounds -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Moving
open Classical Common Common.Threshold Common.Hop _root_.Graupel.Keygen.Joins
open Reshare Reshare.Joins
open Reshare.Strong (Win pointGoal)
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (oracles messages own_messages)
open AfterKeygen (isOracle price_le profile_picked)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}

section
variable {I Q β γ : Type} {R : Q → Type} {D : Layer I R β (Reshare.Given F) (AfterKeygen.Reply F) γ} {o : Q → Bool} {k w m : ℕ}
  {𝒜 : _root_.Quantum.Attacker I Q R β} {q d h M n e : ℕ} [Nonempty γ] (pass : Passes D o (isOracle F) k w m) (pr : D.Profile o (isOracle F) (max · 2))
  (u : Program.Quantum.Counts 𝒜 o q d h M) (room : 2 * (w * (M + 2)) + (2 ^ 23 * (m * (M + 2) + 2) + e) + 8 ≤ n)
  {I' Q' δ : Type} {R' : Q' → Type} {P : Layer (Reshare.Given F) (AfterKeygen.Reply F) γ I' R' δ} {b : Bool} {i : ℕ}
include pass pr u room
attribute [local irreducible] Layer.Own Law.Calls Graupel.Solver.Counted in
theorem count (one : 1 ≤ i) (two : i ≤ 2) (v : ∀ B, Sends (isOracle F) B (m * (M + 2)) →
    ∃ c ≤ 2 ^ 23 * (m * (M + 2) + 2) + e, Graupel.Solver.Counted P (isOracle F) (fun _ => b) B i c) :
    ∃ c, c + 8 ≤ n ∧ Graupel.Solver.Counted (D.comp P) o (fun _ => b) 𝒜.shadow 2 c := by
  obtain ⟨-, ⟨_, calls⟩, _, sent⟩ := pass
  have own := Pass.owns _ _ _ _ _ _ _ _ D o
  have up (B) (s : Sends (isOracle F) B (m * (M + 2))) : Graupel.Solver.Counted P (isOracle F) (fun _ => b) B i (2 ^ 23 * (m * (M + 2) + 2) + e) := by
    obtain ⟨_, l, a⟩ := v B s
    unfold Graupel.Solver.Counted at a ⊢
    exact ⟨a.1, (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B _ s).2.2 _ _ l a.2⟩
  have x := counted_behind pr one ((own _ _ M u.2).1 _ _ calls) ((own _ _ M u.2).1 _ _ sent) up
  rw [max_eq_right two] at x
  exact ⟨_, (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ two) _) _).trans room, x⟩
theorem row (one : 1 ≤ i) (two : i ≤ 2) (v : ∀ B, Sends (isOracle F) B (m * (M + 2)) →
    ∃ c ≤ 2 ^ 23 * (m * (M + 2) + 2) + e, Graupel.Solver.Counted P (isOracle F) (fun _ => b) B i c) {c}
    (s : Sends (fun _ => b) (P.run (D.run 𝒜.shadow)) c) : Row D 𝒜 q d h n P b c := fun a => by
  obtain ⟨_, l, x⟩ := count pass pr u room one two v
  refine x.row u.1 (by omega) ?_ a
  rwa [composes]
attribute [local irreducible] Graupel.Solver.Counted in
theorem ends {f g} (p : Layer.Profile f (isOracle F) (fun _ => true) (max · 2))
    (v : ∀ B, Sends (isOracle F) B (m * (M + 2)) → ∃ c ≤ 2 ^ 23 * (m * (M + 2) + 2) + e, Graupel.Solver.Counted f (isOracle F) (fun _ => true) B 2 c)
    (v' : ∀ B, Sends (isOracle F) B (m * (M + 2)) → ∃ c ≤ 2 ^ 23 * (m * (M + 2) + 2) + e, Graupel.Solver.Counted g (isOracle F) (fun _ => false) B 2 c)
    (s : Asks (Layer.run g (D.run 𝒜.shadow) ()) (2 ^ 64)) : Ends D 𝒜 q d h n f g := by
  have profile : (D.comp f).Profile o (fun _ => true) (max · 2) := profile_mono (Pass.profile_comp pr p) fun k => by omega
  refine ⟨fun a n m => ?_, Standard.solved u.1 (count pass pr u room one_le_two le_rfl v) profile
    ((count pass pr u room one_le_two le_rfl v').imp fun _ x => ⟨by omega, x.2⟩) ?_⟩
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ 𝒜 1 q d h 2 1 n m a profile u.1 (by decide)
  · rwa [composes]
end

variable {c : Count} {α : Type} {win : Win E L kem α} {out : α → α}
attribute [local irreducible] Layers.guessed staging guessed left lowered Layer.run Acts Law.Calls in
theorem behind (lowers : Lowers) {p : ∀ {I Q : Type} {R : Q → Type}, Layer I R α (Reshare.Given (rehashed F)) (AfterKeygen.Reply (rehashed F)) α →
      _root_.Quantum.Attacker I Q R α → ℕ → ℕ → ℕ → ℕ → Prop}
    (v : ∀ {I Q : Type} {R : Q → Type} (D : Layer I R α _ _ α) (𝒜 : _root_.Quantum.Attacker I Q R α) o k w m q d h M, Nonempty α → Passes D o (isOracle _) k w m →
      D.Profile o (isOracle _) (max · 2) → Program.Quantum.Counts 𝒜 o q d h M → Sends (isOracle _) (D.run 𝒜.shadow) (M + 1) →
      2 * (w * (M + 2)) + 2 ^ 23 * (m * (M + 2) + 2) + 8 ≤ 2 ^ 34 * (M + 2) → p D 𝒜 q d h M) : Behind F C c win out p :=
  fun R J loads Q l n K₀ κ σ _ _ _ party G g 𝒜 q d h M u => by
  obtain ⟨⟨e, a⟩, pr, keeps⟩ := lowers _ _ _ R J loads _ α _ (game F C J.late c win out) weights Q l n K₀ κ σ party G
    ⟨fun k => Sum.elim (fun _ => default) (J.late.own k), fun _ _ => rfl⟩ g
  have run : ((Layers.guessed loads (game F C J.late c win out) weights Q l n party G g).comp (staging F C J.late c win out)).run 𝒜.shadow =
      lowered (guessed l n (left party G 𝒜.shadow) g) := (composes ..).trans ((is_staging.1 _).trans (congrArg _ (e _)))
  have ne : Nonempty α := nonempty_end (nonempty_call _) (guessed l n (left party G 𝒜.shadow) g Whole.View.start.table)
  exact ⟨run, v _ 𝒜 _ _ _ _ q d h M ne (a.comp is_staging.2) (profile_mono (Pass.profile_comp pr is_staging.2.profile) fun k => by omega) u
    (run ▸ (acting (keeps _ q d h M (.of_caps u.1) u.2)).2) (by omega)⟩
open AfterKeygen.Solver in
attribute [local irreducible] Layer.Own Law.Calls in
theorem rows (C : Finset (Seat L)) {A : AfterKeygen.Adversary F} {M : ℕ} (s : Sends (isOracle F) A M) :
    let Row {I Q α : Type} {R : Q → Type} (P : Layer (Reshare.Given F) (AfterKeygen.Reply F) _ I R α) (o : Bool) (k : ℕ) :=
      ∃ c ≤ 2 ^ 23 * (M + 2) + 0, Graupel.Solver.Counted P (isOracle F) (fun _ => o) A k c
    Row (AfterKeygen.toCollision F C) false 1 ∧ Row (AfterKeygen.Solver.capsules F C) false 1 ∧ (∀ l, Row (AfterKeygen.Solver.prf F C l) false 1) ∧
    (∀ t j, Row (AfterKeygen.cca F C t j) false 1) ∧ Row (AfterKeygen.Solver.opening F C) false 2 ∧ Row (AfterKeygen.Solver.circular F C) false 2 ∧
    Row (AfterKeygen.Solver.generator F C) false 2 ∧ (∀ m, Row (AfterKeygen.Solver.lock F C m) false 2) ∧ Row (AfterKeygen.Solver.forger F C) true 2 := by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F C s
  have told := told_central F C s
  obtain ⟨three, told3⟩ := counted_fresh F C s
  have four := Tamper.Solver.below three told3 IdealKeygen.lock_stepped.1 rfl
  have told4 := own_messages IdealKeygen.lock_stepped.1.1 IdealKeygen.lock_stepped.2 told3
  have a : Graupel.Solver.Counted (AfterKeygen.Solver.opening F C) _ _ _ _ _ := Tamper.Solver.below one told IdealKeygen.opening_stepped rfl
  have b : Graupel.Solver.Counted (AfterKeygen.Solver.circular F C) _ _ _ _ _ := Tamper.Solver.below one told IdealKeygen.circular_stepped rfl
  have e (m) : Graupel.Solver.Counted (AfterKeygen.Solver.lock F C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have t : Graupel.Solver.Counted (AfterKeygen.Solver.capsules F C) (isOracle F) (fun _ => false) A 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, (pays_capsules F C (d := 1) (p := 0)).own (k := 2 ^ 15) s
      (price_le F (by norm_num)) (by rintro (_ | _) <;> simp [oracles]) (by omega)⟩
  have u (level) : Graupel.Solver.Counted (AfterKeygen.Solver.prf F C level) (isOracle F) (fun _ => false) A 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, (AfterKeygen.Solver.pays_prf F C (d := 1) (p := 0) level zero_le_one le_rfl).own (k := 2 ^ 15) s
      (price_le F (by norm_num)) (by rintro (_ | _) <;> simp [oracles]) (by omega)⟩
  have v : Graupel.Solver.Counted (AfterKeygen.toCollision F C) (isOracle F) (fun _ => false) A 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, (AfterKeygen.Solver.pays_collision F C (d := 1)).own (k := 2 ^ 15) s (price_le F (by norm_num))
      (by rintro (_ | _) <;> simp [oracles]) (by omega)⟩
  have w (t j) : Graupel.Solver.Counted (AfterKeygen.cca F C t j) (isOracle F) (fun _ => false) A 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, ((AfterKeygen.pays_toStores F C).comp ((pays_toKem F C).comp (pays_toCca (d := 1) (p := 0) t j))).own
      (k := 2 ^ 15) s (price_le F (by norm_num)) (by rintro (_ | _); exacts [le_rfl, Bool.toNat_le _]) (by omega)⟩
  have f := counted_forger F C s
  exact ⟨⟨_, by omega, v⟩, ⟨_, by omega, t⟩, fun l => ⟨_, by omega, u l⟩, fun t j => ⟨_, by omega, w t j⟩, ⟨_, by omega, a⟩, ⟨_, by omega, b⟩,
    (counted_generator F C s).imp fun _ g => ⟨g.1.trans (Nat.le_add_right _ 0), g.2⟩, fun m => ⟨_, by omega, e m⟩, _, by omega, f⟩
attribute [local irreducible] Layer.Own Law.Calls Row Ends Graupel.Solver.Counted in
theorem solvers (lowers : Lowers) : Solvers := fun c E L kem F C => behind lowers fun D 𝒜 o k w m q d h M ne pass pr u sends room => by
  have room' : 2 * (w * (M + 2)) + (2 ^ 23 * (m * (M + 2) + 2) + 0) + 8 ≤ 2 ^ 34 * (M + 2) := by rwa [add_zero]
  obtain ⟨a', b', g', e'⟩ := AfterKeygen.Solver.asks_below (rehashed F) C (D.run 𝒜.shadow)
  exact ⟨row pass pr u room' le_rfl one_le_two (fun _ s => (rows C s).1) fun _ => Graupel.Solver.calls_closed _,
    row pass pr u room' le_rfl one_le_two (fun _ s => (rows C s).2.1) (AfterKeygen.Solver.asks_capsules _ C sends),
    fun l => row pass pr u room' le_rfl one_le_two (fun _ s => (rows C s).2.2.1 l) fun _ => AfterKeygen.Solver.asks_prf _ C sends l,
    fun t j => row pass pr u room' le_rfl one_le_two (fun _ s => (rows C s).2.2.2.1 t j)
      (((Reshare.key_rows_after_ideal_keygen E L kem _ C).1 _).2.2 t j).2,
    row pass pr u room' one_le_two le_rfl (fun _ s => (rows C s).2.2.2.2.1) fun _ => a',
    row pass pr u room' one_le_two le_rfl (fun _ s => (rows C s).2.2.2.2.2.1) fun _ => b',
    row pass pr u room' one_le_two le_rfl (fun _ s => (rows C s).2.2.2.2.2.2.1) fun _ => g',
    fun i => row pass pr u room' one_le_two le_rfl (fun _ s => (rows C s).2.2.2.2.2.2.2.1 i) fun _ => e' i,
    row pass pr u room' one_le_two le_rfl (fun _ s => (rows C s).2.2.2.2.2.2.2.2) fun _ => _root_.Common.calls_none _,
    ends pass pr u room' (AfterKeygen.Solver.profile_forger _ C) (fun _ s => (rows C s).2.2.2.2.2.2.2.2) (fun _ s => (rows C s).2.2.2.2.2.2.1) g'⟩
open Reshare.Strong Reshare.Strong.Counts in
attribute [local irreducible] Layer.Own Law.Calls Row Ends Graupel.Solver.Counted in
theorem listSolvers (lowers : Lowers) : ListSolvers := fun c E L kem F C n => behind lowers fun D 𝒜 o k w m q d h M ne pass pr u sends room => by
  have room' : 2 * (w * (M + 2)) + (2 ^ 23 * (m * (M + 2) + 2) + 22 * n) + 8 ≤ 2 ^ 34 * (M + 2) + 22 * n := by omega
  have r := Generated.rest (rehashed F) C n (Generated.cheap_course _ C)
  have call := Generated.calling (rehashed F) C
  have one := Front.single_generated (rehashed F)
  obtain ⟨a', b', g', e'⟩ := r.asks (D.run 𝒜.shadow)
  have forges (B) (s : Sends (isOracle (rehashed F)) B (m * (M + 2))) : ∃ c ≤ 2 ^ 23 * (m * (M + 2) + 2) + 22 * n,
      Graupel.Solver.Counted (Generated.onReal (rehashed F) C n).forger (isOracle _) (fun _ => true) B 2 c :=
    (r.counted B _ s).2.2.2.2.2.2.imp fun _ x => ⟨by omega, x.2⟩
  exact ⟨row pass pr u room' le_rfl one_le_two (fun B s => (r.counted B _ s).1) (r.msis _),
    row pass pr u room' le_rfl one_le_two (fun B s => (r.counted B _ s).2.1) fun _ => Graupel.Solver.calls_closed _,
    row pass pr u room' le_rfl one_le_two (fun B s => counted_stores call rfl one s (pays_toKem _ C (p := 0) (d := 1)))
      (Reshare.Strong.Counts.asks_capsules call C rfl one sends),
    fun level => row pass pr u room' le_rfl one_le_two (fun B s => counted_stores call rfl one s (Reshare.Strong.Counts.pays_toPrf C level zero_le_one le_rfl))
      fun _ => Reshare.Strong.Counts.asks_prf call C rfl one sends level,
    fun t j => row pass pr u room' le_rfl one_le_two (fun B s => counted_stores call rfl one s ((pays_toKem _ C).comp (pays_toCca (d := 1) (p := 0) t j)))
      ((Generated.fromCca E L kem _ C n _).2.2.2.2 t j).2,
    row pass pr u room' one_le_two le_rfl (fun B s => (r.counted B _ s).2.2.1) fun _ => a',
    row pass pr u room' one_le_two le_rfl (fun B s => (r.counted B _ s).2.2.2.1) fun _ => b',
    row pass pr u room' one_le_two le_rfl (fun B s => (r.counted B _ s).2.2.2.2.1) fun _ => g',
    fun i => row pass pr u room' one_le_two le_rfl (fun B s => (r.counted B _ s).2.2.2.2.2.1 i) fun _ => e' i,
    row pass pr u room' one_le_two le_rfl forges fun _ => _root_.Common.calls_none _,
    ends pass pr u room' r.profile forges (fun B s => (r.counted B _ s).2.2.2.2.1) g'⟩
attribute [local irreducible] Layers.guessed clashing guessed left Layer.run in
theorem clashes (lowers : Lowers) (layered : Layered) : Clashes := fun c E L kem F C α win out R J loads Q l n K₀ κ σ _ _ _ party G g => by
  obtain ⟨⟨e, a⟩, -⟩ := lowers _ _ _ R J loads _ α _ (game F C J.late c win out) weights Q l n K₀ κ σ party G
    ⟨fun k => Sum.elim (fun _ => default) (J.late.own k), fun _ _ => rfl⟩ g
  exact ⟨fun A => by rw [composes, e], (a.comp ((layered c E L kem F C J.late).1 α win out).2.1).mono le_rfl (by norm_num) (by norm_num)⟩
end Graupel.Keygen.Quantum.Joins.Moving
