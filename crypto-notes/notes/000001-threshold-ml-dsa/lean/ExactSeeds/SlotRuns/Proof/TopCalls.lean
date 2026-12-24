import ExactSeeds.SlotRuns.Statement.Simulator
import Common.Tools.Calls
/-! The calls of the oracle that the order of acts makes. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open Protocol (challenges)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool}

theorem quiet_then {α β : Type} {p : Prog Q R α} {f : α → Prog Q R β} {b : ℕ} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o b) :
    (p >>= f).Calls o b := hp.bind_le hf (Nat.zero_add b).le
theorem quiet_fold {α β : Type} {f : β → α → Prog Q R β} (h : ∀ s a, (f s a).Calls o 0) (l : List α) (s : β) :
    (l.foldlM f s).Calls o 0 := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih => exact quiet_then (h s a) ih
theorem quiet_each {β : Type} {n : ℕ} {f : Fin n → Prog Q R β} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 :=
  Prog.Calls.each h
theorem quiet_challenges {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls o 0) (pk : Online.Key) (r : RunReq Γ.N)
    (v : List Reply) : (challenges Γ hash pk r v).Calls o 0 := by
  unfold challenges
  split
  · exact quiet_then (.digest hh _ _) fun _ => (quiet_each fun _ => .challengeOf hh _ _).map
  · trivial

variable (o) in
/-- The side makes no marked call. -/
structure Quiet (side : G.Side ρ Q R τ) : Prop where
  rules : ∀ y x, (side.rules y x).Calls o 0
  macs : ∀ m i u x, (side.macs m i u x).Calls o 0
  admits : ∀ m i u y x, (side.admits m i u y x).Calls o 0
  passes : ∀ m i u y x, (side.passes m i u y x).Calls o 0
  sends : ∀ m i u l x, (side.sends m i u l x).Calls o 0
/-- The asks after which the order of acts may call the oracle. -/
def hashing : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ → Bool
  | .inl (.inr _) | .inr (.start ..) | .inr (.reply ..) => true
  | _ => false

theorem front_calls {up : (y : Q₀) → Prog Q R (R₀ y)} {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out}
    {pk : Online.Key} {side : G.Side ρ Q R τ} (hu : ∀ y, (up y).Calls o 0) (ho : ∀ z, (oracle z).Calls o 1)
    (hh : ∀ x, (hash x).Calls o 0) (hs : Quiet o side) (x) (s : G.Mem ρ × τ) :
    (front up oracle hash pk side x s).Calls o (1 * (hashing x).toNat) := by
  have closes' (m i n x) : (closes side m i n x).Calls o 0 := (hs.rules _ _).map
  have speaks' (m i n u l x) : (speaks pk side m i n u l x).Calls o 0 := (hs.sends ..).map
  obtain ⟨m, s⟩ := s
  rcases x with (y | z) | x
  · exact (hu y).map
  · exact (ho z).map
  cases x
  case fix => exact .ite trivial trivial
  case plain x => cases x <;> first | exact (hs.rules _ _).map | trivial
  case offer => exact .ite trivial fun _ => trivial
  case go =>
    unfold front; dsimp only
    split
    · exact quiet_then (hs.rules _ _) fun _ => by split <;> trivial
    · trivial
  case verdict => exact quiet_then (hs.rules _ _) fun _ => by split <;> trivial
  case start =>
    refine .ite (quiet_then (hs.rules _ _) fun _ => ?_) trivial
    split
    · exact (ho _).bind fun _ => .ite (hs.macs ..).map (speaks' ..)
    · trivial
  case approved =>
    unfold front; dsimp only
    split
    · exact quiet_then (hs.admits ..) fun _ => .ite (quiet_then (hs.rules _ _) fun _ => speaks' ..) (closes' ..)
    · trivial
  case reply i n e y =>
    unfold front; dsimp only
    split
    · split
      all_goals
        refine quiet_then (by first | trivial | (cases y; exacts [trivial, hs.passes ..])) fun _ => ?_
        refine .ite ((closes' ..).mono (Nat.zero_le _)) ((ho _).bind (b := 0) fun _ => .ite (closes' ..) ?_)
        exact quiet_then (quiet_challenges hh ..) fun _ => quiet_then (quiet_fold (fun _ _ => hs.rules _ _) _ _) fun _ =>
          .ite trivial (speaks' ..)
    · trivial

theorem quiet_simulator {C : Finset G.H} {A : Mat} {t : Vec 6 Fq} {ask : Protocol.Ask Γ.N ρ → Prog Q R (Protocol.Answer ρ)}
    (h : ∀ y, (ask y).Calls o 0) : Quiet o (simulator C A t ask) where
  rules y _ := (h y).map
  macs _ _ _ _ _ := trivial
  admits _ _ _ _ _ := trivial
  passes _ _ _ _ _ := trivial
  sends m j u l x := by
    refine quiet_then (quiet_each fun a => ?_) fun _ _ _ _ _ => trivial
    unfold shows; dsimp only
    split
    exacts [.ite (h _) trivial, .ite (h _) trivial, .ite (h _) trivial, trivial]

theorem bound_hashing {W : World} {α : Type} {B : G.Caller ρ W α} {n : Counts} (h : n.Bound B) : B.Calls hashing n.calls :=
  (h.1.or h.2.1).of_le fun x => by rcases x with (_ | _) | x <;> [skip; skip; cases x] <;> simp [hashing]

theorem oracleCalls : OracleCalls := by
  intro H E Γ G ρ C pk α B n hn
  unfold through
  refine ((Prog.Calls.serve (front_calls ?_ ?_ ?_ (quiet_simulator ?_)) (bound_hashing hn) _).mono (Nat.one_mul _).le).map
  exacts [fun y => y.elim, fun _ => .call_one _, fun _ => trivial, fun _ => ⟨le_rfl, fun _ => trivial⟩]
end ExactSeeds.SlotRuns.Proof
