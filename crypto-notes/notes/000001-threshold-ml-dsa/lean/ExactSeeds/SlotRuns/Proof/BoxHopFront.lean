import ExactSeeds.SlotRuns.Proof.Plan
/-! The rules on items and runs and the order of acts, when their calls are answered by another program. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Hop
open Classical Finset Function Common Engine
open Protocol (State challenges settle)
variable {Q Q' α β τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))

theorem via_several (n : ℕ) (p : PMF α) (d : α) : (several n p d : Prog Q R _).via g = several n p d := by
  simp only [several, via_map, via_each, via_sample]
theorem via_slots (σ : Slots) (S) : (uniformSlots σ S : Prog Q R _).via g = uniformSlots σ S := by
  simp only [uniformSlots, via_bind, via_several, via_pure]
theorem via_masks {N} (σ : Slots) (r : BatchReq N) : (masks σ r : Prog Q R _).via g = masks σ r := by
  simp only [masks, via_map, via_each, via_slots]
theorem via_foldlM (f : β → α → Prog Q R β) (l : List α) (b : β) :
    (l.foldlM f b).via g = l.foldlM (fun b a => (f b a).via g) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, via_bind, ih]

variable {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (cap : ℕ) (hash : Bytes → Prog Q R Out) (pk : Online.Key) (a : Rho × Mat) (s : Pair)
theorem via_go (A : Mat) (b r z named h) :
    ((trueValues Γ.N ρ Γ.σ A s : Values Q R _ _ _).go b r z named h).via g = (trueValues Γ.N ρ Γ.σ A s).go b r z named h := by
  simp only [trueValues, via_bind, via_several, via_sample, via_masks, via_pure]
theorem via_challenges (r v) : (challenges Γ hash pk r v).via g = challenges Γ (fun x => (hash x).via g) pk r v := by
  unfold challenges
  split
  · simp only [via_bind, via_digest', via_map, via_each, via_challengeOf']
  · rfl
theorem via_settle (A : Mat) (r st) : (settle Γ ρ (trueValues Γ.N ρ Γ.σ A s : Values Q R _ _ _) r st).via g =
    settle Γ ρ (trueValues Γ.N ρ Γ.σ A s) r st := by
  unfold settle
  rw [via_foldlM]
  congr 1; funext st a
  split <;> rfl
theorem via_memory {G : Engine Γ} (ask st) :
    (memory (G := G) ρ C cap hash a s ask st).via g = memory (G := G) ρ C cap (fun x => (hash x).via g) a s ask st := by
  cases ask <;> simp only [memory, Protocol.host, via_ite, via_pure, via_map, via_settle, via_bind, via_challenges]
  case reply =>
    split
    · simp only [via_bind, via_challenges]
      congr 1; funext c; split <;> rfl
    · rfl
  case look =>
    congr 2; funext c; split <;> (try simp only [via_ite]) <;> rfl
  all_goals split <;> first | rfl | simp only [via_ite, via_pure, via_map, via_settle, via_bind, via_go]

/-! ## The order of acts -/

variable {G : Engine Γ} {Q₀ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans)
  (side : G.Side ρ Q R τ)
/-- The side whose calls the program `g` answers. -/
def sideVia : G.Side ρ Q' R' τ where
  rules y x := (side.rules y x).via g
  macs m i u x := (side.macs m i u x).via g
  admits m i u y x := (side.admits m i u y x).via g
  passes m i u y x := (side.passes m i u y x).via g
  sends m i u l x := (side.sends m i u l x).via g
theorem via_closes (m i n x) : (closes side m i n x).via g = closes (sideVia g side) m i n x := by
  simp only [closes, via_map, sideVia]
theorem via_speaks (m i n u l x) : (speaks pk side m i n u l x).via g = speaks pk (sideVia g side) m i n u l x := by
  simp only [speaks, via_map, sideVia]
theorem via_front (y st) : (front up oracle hash pk side y st).via g =
    front (fun y => (up y).via g) (fun z => (oracle z).via g) (fun x => (hash x).via g) pk (sideVia g side) y st := by
  obtain ⟨m, x⟩ := st
  rcases y with (y | z) | y
  · exact via_map ..
  · exact via_map ..
  cases y <;> simp only [front, via_ite, via_pure, via_map, via_bind, via_sample]
  case plain y => cases y <;> first | rfl | exact via_map ..
  case go =>
    split
    · simp only [via_bind]; congr 1; funext r; split <;> rfl
    · rfl
  case verdict => congr 1; funext r; split <;> rfl
  case start =>
    congr 2; funext r; split
    · simp only [via_bind, via_ite, via_map, via_speaks]; rfl
    · rfl
  case approved =>
    split
    · simp only [via_bind, via_ite, via_speaks, via_closes]; rfl
    · rfl
  case reply i n e y =>
    split
    · cases y <;> simp only [via_bind, via_ite, via_speaks, via_closes, via_challenges, via_foldlM, via_pure, Option.elim] <;> rfl
    · rfl
end ExactSeeds.SlotRuns.Proof.Hop
