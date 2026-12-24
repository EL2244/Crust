import Gyre.Async.Quantum.Proof.Attackers.SimIdeal
open Gyre.Async.Hashed Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Real
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {Q α : Type} {R : Q → Type}
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out) (S : Hashed.Inputs L)
  (u : Public)
def kept (a : ℕ) : Keeps (Hashed.Call.Reply (L := L)) Ask.Reply :=
  let K := keeps S a askHash
  ⟨K.Z, K.V, K.ν, Unit, fun _ => True, fun _ => K.ans false⟩
def answerOn (g : (z : Cell S) → z.Value) := answer p u H (table S.2.1 fun z => g (.inr (.inr (.inl z))))
  (table S.2.1 fun z => g (.inr (.inr (.inr (.inl z))))) (inField sidOf (table S.1 fun z => g (.inl z)))
  (inField sidOf (table S.1 fun z => g (.inr (.inl z)))) (bytes S.2.2.1 fun z => g (.inr (.inr (.inr (.inr (.inl z))))))
  (table S.2.2.2 fun z => g (.inr (.inr (.inr (.inr (.inr z))))))
def draws : PMF ((z : Cell S) → z.Value) :=
  (Common.unif (S.1 → V L)).bind fun a => ((Common.unif (S.1 → V L)).bind fun b => ((Common.unif (S.2.1 → Ans L)).bind
    fun c => ((Common.unif (S.2.1 → Ans L)).bind fun c' => ((Common.unif (S.2.2.1 → Fin (2 ^ 256))).bind fun d =>
      (Common.unif (S.2.2.2 → V L)).map (pair d)).map (pair c')).map (pair c)).map (pair b)).map (pair a)
theorem whole (a : ℕ) : Whole (kept S a).ν (draws S) := by
  have e : (kept S a).ν = both (fun _ => Common.unif (V L)) (both (fun _ => Common.unif (V L)) (both (fun _ => Common.unif (Ans L))
      (both (fun _ => Common.unif (Ans L)) (both (fun _ => Common.unif (Fin (2 ^ 256))) fun _ => Common.unif (V L))))) := by
    funext z; rcases z with _ | _ | _ | _ | _ | _ <;> rfl
  rw [e]
  exact (whole_unif _ _).pair ((whole_unif _ _).pair ((whole_unif _ _).pair ((whole_unif _ _).pair
    ((whole_unif _ _).pair (whole_unif _ _)))))
theorem same_draws (F : ((z : Cell S) → z.Value) → Coin.Prog Q R α) :
    Same (ofCoins (do
      let a ← Coin.unif (S.1 → V L); let b ← Coin.unif (S.1 → V L); let c ← Coin.unif (S.2.1 → Ans L); let c' ← Coin.unif (S.2.1 → Ans L)
      let d ← Coin.unif (S.2.2.1 → Fin (2 ^ 256)); let e ← Coin.unif (S.2.2.2 → V L)
      F (pair a (pair b (pair c (pair c' (pair d e))))))) (.draw (draws S) fun g => ofCoins (F g)) := by
  refine .trans (same_unif fun a => ?_) (same_bind _ _ _)
  refine .trans (.trans (same_unif fun b => ?_) (same_bind _ _ _)) (same_map _ _ _)
  refine .trans (.trans (same_unif fun c => ?_) (same_bind _ _ _)) (same_map _ _ _)
  refine .trans (.trans (same_unif fun c' => ?_) (same_bind _ _ _)) (same_map _ _ _)
  refine .trans (.trans (same_unif fun d => ?_) (same_bind _ _ _)) (same_map _ _ _)
  exact .trans (same_unif fun e => .refl _)
    (same_map _ (pair d) fun g => ofCoins (F (pair a (pair b (pair c (pair c' g))))))
theorem answer_call (a g x m) (hx : oracle x) : ofCoins (answerOn p H S u g x m) =
    (·, m) <$> fixSide g ((kept S a).ans () x) := by
  rcases x with _ | x | x | _
  · simp only [kept, keeps]
    rw [fixSide_map, fix_entry g fun _ => rfl]; rfl
  · simp only [kept, keeps]
    rw [fix_entry g fun _ => rfl]; rfl
  · rfl
  · cases hx
theorem plain_ans (a t x) (hx : oracle x) :
    Law.Plain (Sum.elim (· matches .hash _) fun _ => true) ((kept S a).ans t x) 1 := by
  rcases x with _ | x | x | _
  · exact plain_entry (fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) _ _
  · simp only [kept, keeps, entry]
    split
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, one_pos, fun _ => trivial⟩
  · cases hx
theorem answer_act (g x m) (hx : ¬ oracle x) : Cost (answerOn p H S u g x m) (1792 + p.NC) fun _ => True := by
  rcases x with _ | x | x | ⟨b, way⟩ <;> try exact absurd rfl hx
  exact (cost_ahead_real p u H _ _ _ _ m _ _ b way).bind (m := 0) fun _ _ => Cost.pure trivial
theorem sim_draws (𝒜 : Hashed.Adv L) : Same (ofCoins (sim p H S 𝒜 u)) (.draw (draws S) fun g => ofCoins
    (Prod.fst <$> (𝒜 u).serve (answerOn p H S u g) Ideal.start)) := by
  refine .trans (.of_eq ?_) (same_draws S _)
  unfold sim
  congr!
theorem above_sim (a : ℕ) : Above (kept S a) oracle (· matches .hash _) 1 ((1792 + p.NC) * a) (Nat.card (Cell S))
    (fun 𝒜 : Hashed.Adv L => ∀ u, (𝒜 u).Calls (!oracle ·) a) (fun 𝒜 u => ofCoins (𝒜 u))
    fun 𝒜 => ofCoins (sim p H S 𝒜 u) := by
  have : Fintype (kept S a).Z := inferInstanceAs (Fintype (Cell S))
  refine above_whole (K := kept S a) (i := u) (s₀ := Ideal.start) (H := fun g x s => ofCoins (answerOn p H S u g x s))
    (fin := fun f _ => f) (data := fun _ => ()) (Inv := fun _ _ => True) (whole S a) (fun g x s => answer_call p H S u a g x s)
    (plain_ans S a) (fun g x s _ hx _ => answer_act p H S u g x s hx) trivial (fun _ _ _ _ => trivial)
    (fun c h => calls_ofCoins (h u)) fun c => (sim_draws p H S u c).trans (.of_eq ?_)
  simp only [ofCoins_serve, ofCoins_map]
  rfl
end Gyre.Async.Quantum.Real
