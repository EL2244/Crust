import Refine.MoulinBlock.Proof.Engine.Path
import Refine.MoulinUnaided.Proof.Engine.FirstDrawn
/-! # The draws of the upload are the model's first draws -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Finset Common _root_.MoulinBlock.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed)
open Refine.MoulinUnaided.Engine (elem kept stream chain secretsOf linkWeights challengeOf slotted keyMasks errorMasks OwnKey res residuesIn
  Rule Sampled keysOf Frees card_ge small inTurn inTurn_lt shifted sumsIn coefs poly_co ok_of in_challenge kept_lt in_elem pos_back shifted_back)
open Moulin.Engine (poly_congr In_all In_sum In_zero Relation.stride Part.stride)
open Refine.MoulinUnaided
variable {G : Setup} {α β : Type} {A : Rule}
set_option maxRecDepth 4000

theorem can_bind {p : PartyProg G α} {f : α → PartyProg G β} {a b} (h : Can A p a) (h' : Can A (f a) b) : Can A (p >>= f) b :=
  PathBy.bind (t := []) (t' := []) h h'
theorem can_small {H keys dk} (hk : dk ∈ keys) (s k i) : (Sampled H keys).draw .small (small H dk s k i) := ⟨dk, hk, s, k, i, rfl⟩
theorem can_three {ch : ℕ → ℕ → String → ℕ → ℕ → ℤ} (all : ∀ a b s k i, Can (G := G) A (draw (.wide a b)) (ch a b s k i))
    (a b c d e f s) (i : Fin 3) (r) :
    Can (G := G) A (draw (![.wide a b, .wide c d, .wide e f] i)) (![ch a b, ch c d, ch e f] i s i r) := by
  fin_cases i <;> exact all ..
/-- The first draws from values that each meet their law. -/
theorem can_formed (j : Party G) {s : (Part G → O) × (Relation G → O)} {nz e0 e1 ym cu ga u lo} (h1 : Can A (secrets j .small) s)
    (h2 : ∀ k, Can (G := G) A (elt 1 (draw (.wide 16 9062201101803))) (nz k)) (h3 : ∀ k, Can (G := G) A (elt 1 (draw .small)) (e0 k))
    (h4 : ∀ k, Can (G := G) A (elt 1 (draw .small)) (e1 k))
    (h5 : ∀ i r, Can (G := G) A (draw (![.wide 22 187917426909946968, .wide 5 5778, .wide 6 0] i)) (ym i r))
    (h6 : ∀ l d, Can (G := G) A (_root_.MoulinBlock.Engine.interval (9 * 2 ^ 152)) (cu l d)) (h7 : ∀ l d, Can (G := G) A (draw (.wide 51 1642492255488433999629502841505270534891003)) (ga l d))
    (h8 : ∀ c, Can (G := G) A (elt 128 (below Q)) (u c)) (h9 : Can (G := G) A drawLoose lo) :
    Can A (drawnBy j) (formed s.1 s.2 nz e0 e1 ym cu ga u lo) :=
  can_bind h1 <| can_bind (can_family _ _ h2) <| can_bind (can_family _ _ h3) <| can_bind (can_family _ _ h4) <|
    can_bind (can_family _ _ fun i => can_family _ _ (h5 i)) <| can_bind (can_family _ _ fun l => can_family _ _ (h6 l)) <|
    can_bind (can_family _ _ fun l => can_family _ _ (h7 l)) <| can_bind (can_family _ _ h8) <| can_bind h9 (.ret _)
theorem first_drawn : FirstDrawn := by
  intro G H j dk A
  have hk : dk ∈ [dk] := List.mem_singleton_self _
  refine ⟨⟨(0, 0, fun _ => chain H dk 13 0 "" 0 0), ?_⟩, fun lo loose => ?_⟩
  · unfold drawLoose
    exact can_bind (can_unif MoulinUnaided.Engine.loose_many (0, 0)) (can_bind (can_family _ _ fun _ => can_chain hk 13 0 "" 0 0) (.ret _))
  have sm (s) : Can (G := G) A (elt 1 (draw .small)) (elem 1 (small H dk s 0) 0) := can_elt _ _ fun i => can_draw (can_small hk s 0 i)
  rw [(on_draws G j).1]
  unfold drawnOf
  refine can_formed j (can_secrets j _ (fun s => small H dk s 0) fun s i => can_small hk s 0 i)
    (fun k : Fin 656 => can_elt (chain H dk 16 9062201101803 "nz" k) 0 fun _ => can_chain hk ..) (fun _ => sm "e0") (fun _ => sm "e1")
    (fun i (r : Fin 256) => can_three (can_chain hk) _ _ _ _ _ _ "ym" i r)
    (fun (l : Fin 3) (d : Fin 8) => can_interval hk (by norm_num) "lane-interval" 0 (8 * l + d))
    (fun (l : Fin 3) (d : Fin 8) => can_chain hk _ _ "lane" 0 (8 * l + d))
    (fun c : Fin 36 => can_elt (inTurn .Q1 4608 (stream H dk "gm" 0)) c fun i => can_below ?_ (.inr ⟨dk, hk, "gm", 0, i, .inr ⟨rfl, rfl⟩⟩)) loose
  have := inTurn_lt .Q1 4608 (stream H dk "gm" 0) i
  rwa [MoulinUnaided.Engine.value_eq.1] at this
end Refine.MoulinBlock.Engine
