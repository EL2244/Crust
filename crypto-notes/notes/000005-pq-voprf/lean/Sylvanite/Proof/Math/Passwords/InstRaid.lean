import Sylvanite.Proof.Math.Passwords.InstCore
import Sylvanite.Proof.Math.Passwords.RaidMain
import Sylvanite.Proof.Math.Passwords.RaidCostGame
import Sylvanite.Spec.Passwords.RaidClaims
/-! The claims about the raid from a simulation theorem. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Model Final.Uc
variable [Channel]

variable {Leak α : Type} {M : Model Bytes H} (shape : Bytes → Option Shape)

noncomputable def raid_covered (rates b) (win : ∀ {K St SK}, α → Site K St SK → Prop) (U) :
    Covered (raid shape rates b win) Op.weights U where
  v := Op.cost
  u _ := 0
  costed a := have C := (raid_costed shape rates b win a).relax (Nat.zero_le a.rand)
    { I := fun _ => C.I 0, init := C.init, step := fun q _ s h => C.step q 0 s h, tick := fun n _ => C.tick n 0 }
  u_le _ := Nat.zero_le _
  none q := by cases q <;> simp [Op.cost]
  gen q := by cases q <;> simp [Op.cost, Op.weights]
  eval q := by cases q <;> simp [Op.cost, Op.weights]
  load q := by cases q <;> simp [Op.cost, Op.weights]
  start q := by cases q <;> simp [Op.cost, Op.weights]
  fin q := by cases q <;> simp [Op.cost, Op.weights]
  corrupt q := by cases q <;> simp [Op.cost, Op.weights]
  block q := by cases q <;> simp [Op.cost, Op.weights]

theorem counted_of {ef : Effect Digest} {blank} {X : Simulator M (ef.world encD blank) Leak}
    (h : IsEmpty ef.E ∧ Values X) : Harden.CountedS ef encD blank X :=
  Harden.Counted.strong _ _ _ _ ⟨h.1, fun q s => (h.2 q s).mono_weight (by
    rintro ((e | _ | ⟨_ | _, _⟩) | _) <;> simp)⟩

variable {L lossP A B} (u : Terms L lossP A B) {a c : ℕ} (b : Budget)
include u

theorem small_le : nonces b.calls ≤ B b.calls (raidWork a c b) ∧ (b.calls : ℝ≥0∞) / 2 ^ num(digestBits) ≤ B b.calls (raidWork a c b) ∧
    hide L (rtotal a c b.hash b.calls) b.calls ≤ 2 * B b.calls (raidWork a c b) ∧
    clash L lossP (rtotal a c b.hash b.calls) ≤ 3 * A (raidWork a c b) := by
  have w : rtotal a c b.hash b.calls + 2 ≤ raidWork a c b := le_rfl
  have w' : b.calls + 1 ≤ raidWork a c b := by unfold raidWork; nlinarith [Nat.zero_le (a * b.hash), Nat.zero_le c]
  have s := u.sq w'
  refine ⟨le_trans ?_ s, le_trans ?_ s, mul_le_mul_right (u.keys384 (by omega) w' (by omega)) _,
    (add_le_add (add_le_add (u.coll w) (u.collP w)) (u.search w)).trans_eq (by ring)⟩
  · unfold nonces; gcongr; exact le_self_add
  · refine ENNReal.div_le_div (le_self_add.trans (le_self_pow (by simp) two_ne_zero)) ?_
    exact pow_le_pow_right₀ one_le_two (by decide)

variable {shape} {Γ : Played M Leak} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes}
  {ver off : Bool} {o : Oprf M Leak} {lossR I} {μ : ℕ → ℕ → ℝ≥0∞}

theorem secure_of [Ver shape ver] (hμ : ∀ {g t T}, t + 2 ≤ T → twinErr L g t ≤ μ g T) (h1 : S.nOut = 1)
    (h : Worlds hard Γ S a c ver o Class.all off L lossP lossR I) :
    Secure Γ shape o (raidWork a c) μ (fun q T => 8 * A T + 8 * B q T) off := by
  constructor
  · rintro rates f g p Z b T hf ⟨hA, ft⟩
    obtain ⟨l, -, cp, s, v, N⟩ := h _ _ _ ft hA.pos
    obtain ⟨e₂, -, e₄, e₅⟩ := small_le u (a := a) (c := c) b
    refine one_le (N rfl rfl (guessing_linear shape rates f g p) trivial (raid_covered ..) hA)
      ((guessing_hybrid ⟨l, reg_encD, h1, s.flat⟩ cp (fun e => counted_of (v (hf e))) ⟨hA.hash, hA.calls⟩).trans ?_)
    simp only [add_assoc]
    exact add_le_add le_rfl (add_le_add (hμ le_rfl) (le_eight 3 3 ((add_le_add e₂ (add_le_add e₄ e₅)).trans_eq
      (by push_cast; ring))))
  · rintro rates f g p Z b T hf ⟨hA, ft⟩
    obtain ⟨l, -, cp, s, v, N⟩ := h _ _ _ ft hA.pos
    obtain ⟨e₂, e₃, e₄, e₅⟩ := small_le u (a := a) (c := c) b
    refine one_le (N rfl rfl (forging_linear shape rates f g p) trivial (raid_covered ..) hA)
      ((forging_hybrid ⟨l, reg_encD, h1, s.flat⟩ cp (fun e => counted_of (v (hf e))) ⟨hA.hash, hA.calls⟩).trans ?_)
    simp only [add_assoc]
    exact add_le_add le_rfl (add_le_add (hμ le_rfl) (le_eight 3 4
      ((add_le_add e₂ (add_le_add e₃ (add_le_add e₄ e₅))).trans_eq (by push_cast; ring))))
  · rintro rates f g p Z b T hf ⟨hA, ft⟩
    obtain ⟨l, -, cp, s, v, N⟩ := h _ _ _ ft hA.pos
    obtain ⟨e₂, -, e₄, e₅⟩ := small_le u (a := a) (c := c) b
    have k := fun x y => sealed_le_hybrid (hard := hard) (ver := ver) (shape := shape) (rates := rates) (g := g)
      (p := p) ⟨l, reg_encD, h1, s.flat⟩ cp (fun e => counted_of (v (hf e))) (A := Z) ⟨hA.hash, hA.calls⟩ x y
    refine two_le (N rfl rfl (sealed_linear shape rates f g p false) trivial (raid_covered ..) hA)
      (N rfl rfl (sealed_linear shape rates f g p true) trivial (raid_covered ..) hA)
      ((sup_le (tsub_le_iff_left.2 (k _ _)) (tsub_le_iff_left.2 (k _ _))).trans ?_)
    exact add_le_add (add_le_add le_rfl (hμ le_rfl)) (le_eight 6 6 ((mul_le_mul_right
      (add_le_add (add_le_add e₂ e₄) e₅) 2).trans_eq (by push_cast; ring)))
  · rintro rates Z b T ⟨hA, ft⟩
    obtain ⟨l, -, cp, s, -, N⟩ := h _ _ _ ft hA.pos
    obtain ⟨-, -, -, e₅⟩ := small_le u (a := a) (c := c) b
    simpa [Oprf.at'] using one_le (a := 0) (N rfl rfl (failing_linear shape rates) trivial (failing_eq shape rates ▸ raid_covered ..) hA)
      ((failing_hybrid ⟨l, reg_encD, h1, s.flat⟩ cp ⟨hA.hash, hA.calls⟩).trans ((zero_add _).ge.trans'
        (le_eight 3 0 (e₅.trans_eq (by push_cast; ring)))))

end Sylvanite.Pw.Raid
