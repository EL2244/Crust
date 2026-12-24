import GyreHelped.Engine.Proof.Lazy.Same
import GyreHelped.Engine.Proof.Joined
import GyreHelped.Engine.Proof.Carry.Counts
/-! # The engine's bounds, with the simulator on cells -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

theorem budget_via {G Z α : Type} {RG : G → Type} {V : Z → Type} {o : G → Bool} {c : Prog G RG α} {m : ℕ} {P : α → ℕ → Prop}
    (h : Budget o c m P) : Budget (Sum.elim o fun _ => false) (c.via fun x => call (R := Two RG V) (.inl x)) m P := by
  induction c generalizing m with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem budget_answer {o : BareQ H expandA p L ⊕ Oracle p L → Bool} {g n : ℕ} {pk} {mv : Move p L} {z : SimState p L} {m : ℕ}
    {P : mv.Reply × SimState p L → ℕ → Prop} (h : ∀ ω, Budget o (simAnswer H expandA sl g n pk ω mv z) m P) :
    Budget (Sum.elim o fun _ => false) (answer H expandA sl g n pk mv z) m P := by
  unfold answer
  cases batchOf z.s mv <;> cases runOf z.s mv
  exacts [budget_via (h _), ⟨Nat.zero_le _, fun _ => budget_via (h _)⟩, ⟨Nat.zero_le _, fun _ => budget_via (h _)⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => budget_via (h _)⟩⟩]
theorem budget_of_calls {G α : Type} {RG : G → Type} {o : G → Bool} {c : Prog G RG α} {m : ℕ} (h : c.Calls o m) :
    Budget o c m fun _ _ => True := by
  induction c generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- The simulator on cells makes at most `n` hand-offs and `Q_G` calls of `G`. -/
theorem bounds {𝒜 : Adversary p L} {Qc QG Qb Rk : ℕ} (hb : Bounded 𝒜 Qc QG Qb Rk) (g n : ℕ) :
    (toBare H expandA sl g n 𝒜).Bounds n QG := by
  intro pk
  refine ⟨aside_calls _ _ (aside_calls _ _ (Prog.Calls.map ?_)), aside_calls _ _ (aside_calls _ _ (Prog.Calls.map ?_))⟩
  · have := (Budget.serve (h := answer H expandA sl g n pk) (I := Left n)
      (fun mv z m hz => budget_answer H expandA sl fun ω => simAnswer_handoff H expandA sl g n pk ω mv z m hz) 𝒜
      (s := ⟨State.empty, false, 0, fun _ => none⟩) (m := n) ⟨Nat.zero_le _, by simp⟩).calls
    exact this.of_le fun x hx => by rcases x with ((_ | _) | _) | _ <;> simp_all [bareHandoff]
  · have := Prog.Calls.serve (k := 1) (fun mv z => (budget_answer H expandA sl fun ω =>
      budget_of_calls (simAnswer_oracle H expandA sl g n pk ω mv z)).calls) hb.2.1
      (⟨State.empty, false, 0, fun _ => none⟩ : SimState p L)
    rw [one_mul] at this
    exact this.of_le fun x hx => by rcases x with ((_ | _) | _) | _ <;> simp_all [bareOracle]

/-- The bare layer's game reads only the distribution of its forger. -/
theorem game_same {ν : Type} {N : ℕ} (T : ℕ) (C P : Finset (Fin N)) (n : ℕ) {B B' : Bare.Forger H expandA ν L N}
    (e : ∀ pk, (B pk).Same (B' pk)) : (Bare.game H expandA T C P n B).Same (Bare.game H expandA T C P n B') := by
  unfold Bare.game
  exact .right _ fun a => .right _ fun s => .right _ fun K => .right _ fun hs => .left ((e _).serve _ _) _

theorem realizes (hS : Same) (h7 : Realizes) {𝒜 : Adversary p L} {count n Qc QG Qb Rk : ℕ} (hp : p.Ok)
    (hsl : L.ℓ * sl.d ≤ 3124) (hb : Bounded 𝒜 Qc QG Qb Rk) :
    (Layer.W H expandA).Pr (game H expandA sl count n 𝒜) ≤
      ∑ g ∈ range count, (Layer.W H expandA).Pr (Bare.game H expandA p.T p.Cs p.Cs' n (toBare H expandA sl g n 𝒜)) +
        luck p Qc Qb Rk := by
  refine (h7 p L sl H expandA 𝒜 count n Qc QG Qb Rk hp hsl hb).1.trans (add_le_add (Finset.sum_le_sum fun g _ => ?_) le_rfl)
  exact ((game_same H expandA p.T p.Cs p.Cs' n (hS p L sl H expandA 𝒜 g n hp hsl)).pr _).ge

theorem unforgeable_of (hS : Same) (h7 : Realizes) : Unforgeable := by
  intro p lock sl H expandA 𝒜 R n Qc QG Qb Rk L hp hsl hB hL6
  obtain ⟨hsub, hcard⟩ := Cs'_spec p hp
  have hN : p.N < q := by obtain ⟨-, -, -, h, -⟩ := hp; simp only [q]; omega
  refine (realizes H expandA sl hS h7 hp hsl hB).trans (add_le_add (Finset.sum_le_sum fun g _ => ?_) le_rfl)
  have hbnd := bounds H expandA sl hB g n
  have h6g := Bare.reduces H expandA (Name p) lock p.N p.T n QG p.Cs p.Cs' _ hbnd hN hsub hcard
  have hLg := Layer.unforgeable H expandA lock p.N p.T n QG L _
    (Bare.bounded H expandA (Name p) lock p.N n QG p.Cs _ hbnd) hN hL6
  refine h6g.trans ((add_le_add hLg le_rfl).trans (le_of_eq ?_))
  ring
theorem unforgeable65_of (hS : Same) (h7 : Realizes) : Unforgeable65 := by
  intro p lock sl H expandA 𝒜 R n Qc QG Qb Rk L hp hsl hB hL6
  obtain ⟨hsub, hcard⟩ := Cs'_spec p hp
  have hN : p.N < q := by obtain ⟨-, -, -, h, -⟩ := hp; simp only [q]; omega
  refine (realizes H expandA sl hS h7 hp hsl hB).trans (add_le_add (Finset.sum_le_sum fun g _ => ?_) le_rfl)
  have hbnd := bounds H expandA sl hB g n
  have h6g := Bare.reduces H expandA (Name p) lock p.N p.T n QG p.Cs p.Cs' _ hbnd hN hsub hcard
  have hLg := Layer.unforgeable65 H expandA lock p.N p.T n QG L _
    (Bare.bounded H expandA (Name p) lock p.N n QG p.Cs _ hbnd) hN hL6
  refine h6g.trans ((add_le_add hLg le_rfl).trans (le_of_eq ?_))
  ring
theorem asks_of (hA : ∀ H expandA, Layer.Asks H expandA) : Asks := by
  intro p lock sl H expandA 𝒜 n Qc QG Qb Rk L g _ _ hb pk
  exact hA H expandA lock p.N p.T n QG L _
    (Bare.bounded H expandA (Name p) lock p.N n QG p.Cs _ (bounds H expandA sl hb g n)) pk
end GyreHelped.Engine.Lazy
