import Quantum.Proof.WalkTreeDefs
import Quantum.Proof.BaseLaw
import Quantum.Proof.BaseMean
import Quantum.Proof.Side
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Oracle
/-! # The chance in the game HashChain as a mean under the host seen, and the routines that a relay serves -/
noncomputable section
open Classical
namespace Common.Walk.Linked
open Quantum
open scoped ENNReal
variable {Q G X Y W T α β : Type} {R : Q → Type} {RG : G → Type}

/-- The program with the bits of its calls dropped. -/
def untag : Prog (G × Bool) (fun g => RG g.1) β → Prog G RG β
  | .ret a => .ret a
  | .draw p k => .draw p fun c => untag (k c)
  | .ask g k => .ask g.1 fun r => untag (k r)
theorem untag_bind (t : Prog (G × Bool) (fun g => RG g.1) β) (f : β → Prog (G × Bool) (fun g => RG g.1) α) :
    untag (t.bind f) = (untag t).bind fun b => untag (f b) := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask g k ih => exact congrArg _ (funext ih)
theorem untag_tag (b : Bool) (t : Prog G RG β) : untag (tag b t) = t := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask g k ih => exact congrArg _ (funext ih)
theorem untag_run (H : Relay R RG) (o : Q → Bool) (p : Prog Q R α) : untag ((H.marked o).run p) = H.run p := by
  have all : ∀ (s : H.σ) (T : Side H.V), untag ((H.marked o).go p s T) = H.go p s T := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw p k ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
    | ask x k ih =>
      intro s T
      have e := down_marked H o x s T
      refine (untag_bind _ _).trans ?_
      refine (congrArg (fun t => (untag t).bind _) e).trans ?_
      refine (congrArg (fun t => Prog.bind t _) (untag_tag _ _)).trans ?_
      exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
  rw [Relay.run_eq, Relay.run_eq]; exact all _ _

/-- The entries of a finite set, as the host seen keeps them. -/
def spread (D : Finset (X × Y)) : Set ((_ : X) × Y) := {a | (a.1, a.2) ∈ D}
theorem spread_insert (x : X) (y : Y) (D : Finset (X × Y)) : spread (insert (x, y) D) = insert ⟨x, y⟩ (spread D) := by
  ext ⟨x', y'⟩
  simp [spread]
theorem tsum_map_mul (p : PMF β) (f : β → α) (φ : α → ℝ≥0∞) : ∑' a, p.map f a * φ a = ∑' b, p b * φ (f b) := by
  rw [PMF.map, tsum_bind_mul']
  exact tsum_congr fun b => congrArg _ (tsum_pure_mul' _ φ)
variable [Fintype Y] [Nonempty Y]
theorem step (x : X) (K : Y → Prog X (fun _ => Y) Bool) (M : Y → (X → Option Y) → ℝ≥0∞)
    (hK : ∀ y U, lazy (fun _ => unif Y) (K y) U true = M y U) (U : X → Option Y) :
    lazy (fun _ => unif Y) (.ask x K) U true =
      ∑' y, (U x).elim (unif Y) PMF.pure y * M y (Function.update U x (some y)) := by
  cases h : U x with
  | some v =>
    rw [lazy_ask_some _ h, hK]
    refine Eq.trans ?_ (tsum_pure_mul' v _).symm
    rw [← h, Function.update_eq_self]
  | none =>
    rw [lazy_ask_none _ h]
    exact (PMF.bind_apply ..).trans (tsum_congr fun y => congrArg _ (hK y _))
theorem tie (Wn : Finset (X × Y) → Prop) (E : Set ((_ : X) × Y) → Prop) (hE : ∀ D, E (spread D) ↔ Wn D)
    (P : Prog (Bit X) (Bit.Reply fun _ => Y) α) (U : X → Option Y) (D : Finset (X × Y)) :
    lazy (fun _ => unif Y) ((((fun _ => ()) <$> untag P).serve HashChain.answer D).bind fun r => .ret (decide (Wn r.2))) U true =
      Quantum.mean (seen fun _ => unif Y) P (U, spread D) fun a => if E a.2.2 then 1 else 0 := by
  induction P generalizing U D with
  | ret a =>
    rw [mean_ret]
    show PMF.pure (decide (Wn D)) true = _
    by_cases h : Wn D <;> simp [PMF.pure_apply, h, hE]
  | draw p k ih =>
    rw [mean_draw]
    refine (PMF.bind_apply ..).trans (tsum_congr fun b => congrArg _ (ih b U D))
  | ask c k ih =>
    rw [mean_ask, seen, tsum_map_mul]
    obtain ⟨c | c, b⟩ := c
    · exact step c _ (fun y U => Quantum.mean (seen fun _ => unif Y) (k y) (U, spread D) fun a => if E a.2.2 then 1 else 0)
        (fun y U => ih y U D) U
    · exact step c _ (fun y U => Quantum.mean (seen fun _ => unif Y) (k y) (U, insert ⟨c, y⟩ (spread D))
        fun a => if E a.2.2 then 1 else 0) (fun y U => (ih y U (insert (c, y) D)).trans (by rw [spread_insert])) U
/-- Some finite part of the entries wins. -/
def Part (Γ : HashChain.Game W X Y T) (w : W) (S : Set ((_ : X) × Y)) : Prop :=
  ∃ D : Finset (X × Y), (∀ a ∈ D, (⟨a.1, a.2⟩ : (_ : X) × Y) ∈ S) ∧ Γ.Wins w D
omit [Fintype Y] [Nonempty Y] in
theorem wins_mono (Γ : HashChain.Game W X Y T) (w : W) {D D' : Finset (X × Y)} (h : D ⊆ D') : Γ.Wins w D → Γ.Wins w D'
  | .inl ⟨a, ha, b, hb, e⟩ => .inl ⟨a, h ha, b, h hb, e⟩
  | .inr ⟨D₀, h₀, e⟩ => .inr ⟨D₀, h₀.trans h, e⟩
omit [Fintype Y] [Nonempty Y] in
theorem part_mono (Γ : HashChain.Game W X Y T) (w : W) (S S' : Set ((_ : X) × Y)) (h : S ⊆ S') : Part Γ w S → Part Γ w S' :=
  fun ⟨D, hD, e⟩ => ⟨D, fun a ha => h (hD a ha), e⟩
/-- A bound for each w bounds the chance in the game. -/
theorem chance_le (Γ : HashChain.Game W X Y T) (H : W → Relay R fun _ : Probe X => Y) (o : Q → Bool) (p : Prog Q R α) (e : ℝ)
    (he : 0 ≤ e) (h : ∀ w, looked (fun _ => unif Y) (Part Γ w) (((H w).marked o).run p) ≤ .ofReal e) :
    HashChain.chance Γ (fun w => (fun _ => ()) <$> (H w).run p) ≤ e := by
  refine ENNReal.toReal_le_of_le_ofReal he ?_
  have key : ∀ w, lazy (fun _ => unif Y) ((((fun _ => ()) <$> (H w).run p).serve HashChain.answer ∅).bind
      fun r => .ret (decide (Γ.Wins w r.2))) (fun _ => none) true ≤ .ofReal e := fun w => by
    rw [← untag_run (H w) o p, tie (Γ.Wins w) (Part Γ w)
      fun D => ⟨fun ⟨D₀, h₀, e⟩ => wins_mono Γ w h₀ e, fun e => ⟨D, fun _ ha => ha, e⟩⟩]
    have : spread (∅ : Finset (X × Y)) = ∅ := by ext; simp [spread]
    rw [this]; exact h w
  refine ((PMF.bind_apply ..).trans_le (ENNReal.tsum_le_tsum fun w => mul_le_mul_right (key w) _)).trans ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Common.Walk.Linked
