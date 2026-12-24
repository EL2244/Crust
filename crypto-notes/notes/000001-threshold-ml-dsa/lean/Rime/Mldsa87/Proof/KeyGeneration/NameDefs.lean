import Rime.Mldsa87.Proof.KeyGeneration.NameMove
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {C' : PieceSet G} {ld : Party G} {lv lv' : ℕ} {s : Box' T}
theorem route_eq {m : Move V V'} {z : Z} {z' : Z'} {f : V' z' → V z} (h : m z = ⟨z', f⟩) : m.route z = f <$> call z' := by
  unfold Move.route; rw [h]
theorem ask_base (hi : lv ≤ 7) (z : Ora T) (h : lv ≤ 4 ∨ (∀ p i c, z ≠ .h (.coin p i c)) ∧ ∀ V c, z ≠ .h (.rho V c)) :
    ask C' ld lv s z = base z := by
  have n (k : ℕ) (h' : 8 ≤ k) : ¬ k ≤ lv := by omega
  cases z with
  | h x =>
    cases x with
    | coin p i c => simp only [ask, read, show ¬ 5 ≤ lv from fun _ => h.elim (by omega) fun h => h.1 _ _ _ rfl, false_and, if_false]
    | rho V c =>
      simp only [ask, read, show ¬ 5 ≤ lv from fun _ => h.elim (by omega) fun h => h.2 _ _ rfl, false_and, if_false]; split <;> rfl
    | dealDigest | pieceKey | image =>
      simp only [ask, read, readImage, n 8 (by decide), n 9 (by decide), n 12 (by decide), false_and, if_false]; split <;> rfl
    | _ => rfl
  | a x => simp only [ask, n 11 (by decide), false_and, if_false]
  | _ => rfl
theorem low_via {r r' : Route T V} (lo : 4 ≤ lv) (hi : lv ≤ 5) (lo' : 4 ≤ lv') (hi' : lv' ≤ 5) (same : ∀ z, Common z → r z = r' z)
    (side : ∀ x : Point G, (x matches .pad _ | .tag .. | .give _ | .pairKey _) → r (.inl (.h x)) = r' (.inl (.h x)))
    (pub : ∀ z, (ask C' ld lv s z).via r = (ask C' ld lv' s z).via r') (key : ∀ a, Eqv r r' (keyOf lv s a) (keyOf lv' s a))
    (pair : ∀ s a j V i, Eqv r r' (pairOf lv s a j V i) (pairOf lv' s a j V i)) (x : Op T) (h₁ : x ≠ .coinDig)
    (h₂ : ∀ V c d, x ≠ .toss V c d) : (answer C' ld lv x s).via r = (answer C' ld lv' x s).via r' := by
  have b {x : Point G} (k : x matches .pad _ | .tag .. | .give _ | .pairKey _) : Eqv r r' (up (base (.h x))) (up (base (.h x))) :=
    eqv_up ((via_call ..).trans ((side _ k).trans (via_call ..).symm))
  have e6 : ¬ 6 ≤ lv := by omega
  have e6' : ¬ 6 ≤ lv' := by omega
  have tw : Twin C' ld s r r' lv lv' := by
    refine ⟨lo, by omega, lo', by omega, same, fun V c => pub (.h (.rho V c)), key, fun _ _ _ _ _ _ _ => pair .., fun a j => ?_⟩
    simp only [pairKeyOf, e6, e6', show ¬ 7 ≤ lv by omega, show ¬ 7 ≤ lv' by omega, if_false]
    exact eqv_bind (eqv_got _) fun _ => eqv_bind (pair ..) fun _ => eqv_bind (b rfl) fun _ => b rfl
  cases x with
  | pub z => rw [answer_pub, answer_pub, Hop.via_map, Hop.via_map, pub]
  | coinDig => exact (h₁ rfl).elim
  | toss => exact (h₂ _ _ _ rfl).elim
  | send a j V y =>
    refine answer_via rfl ?_
    simp only [act, e6, e6', lo, lo', show 3 ≤ lv by omega, show 3 ≤ lv' by omega, if_true, if_false]
    refine eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_kemOf lo lo' same ..) fun _ =>
      eqv_bind (eqv_must _) fun _ => eqv_bind (eqv_cell same trivial) fun _ => eqv_bind (pair ..) fun _ => ?_
    split
    · exact eqv_bind (eqv_map _ (eqv_dealOf lo lo' same ..)) fun _ => eqv_bind (b rfl) fun _ => eqv_bind (b rfl) fun _ => rfl
    · exact eqv_bind (eqv_pure _) fun _ => eqv_bind (b rfl) fun _ => eqv_bind (b rfl) fun _ => rfl
  | _ => exact answer_via rfl (tw.act _ trivial)
namespace Hid
abbrev H (G : Setting) := Party G ⊕ (Party G × Party G) ⊕ Unit
inductive Rest (G : Setting) | root | pair (V : Dig) (i j : ℕ) (ct : G.W.kem.CT) | coin (pid : Dig) | rho (V : Dig) (c : Party G → Key)
abbrev Rest.Y : Rest G → Type | root => Key × Key | pair .. | coin _ => Dig | rho .. => Key × Dig
def Rest.law : (x : Rest G) → PMF x.Y | root | pair .. | coin _ | rho .. => unif _
instance (x : Rest G) : Countable x.Y := by cases x <;> infer_instance
def may : H G → Rest G → Prop
  | .inl _, .root | .inr (.inr _), .coin _ | .inr (.inr _), .rho .. => True
  | .inr (.inl x), .pair _ _ j _ => j = number x.2
  | _, _ => False
abbrev star : H G := .inr (.inr ())
abbrev KC (G : Setting) := Keyed.Cell Key (H G) (Rest G)
abbrev Wide (T : Signer G) : (Ora T ⊕ Cell G) ⊕ KC G → Type := Two (Below T) (Keyed.Cell.Ans Rest.Y)
abbrev Upper (T : Signer G) := Two (Keyed.Call.Reply (N := Key) Rest.Y (may (G := G))) (Below T)
def κ (t : Option Key) : Move (Below T) (Upper T)
  | .inl (.h (.rootKey n)) => ⟨.inl (.ask n .root), id⟩
  | .inl (.h (.pair n V i j ct)) => ⟨.inl (.ask n (.pair V i j ct)), id⟩
  | .inl (.h (.coin p i c)) => if i = G.W.h then ⟨.inl (.ask c (.coin p)), id⟩ else ⟨.inr (.inl (.h (.coin p i c))), id⟩
  | .inl (.h (.rho V c)) => ⟨.inl (.ask (c G.W.h) (.rho V (update c G.W.h 0))), id⟩
  | .inr (.rootKey a) => ⟨.inl (.eval (.inl a) .root trivial), id⟩
  | .inr (.pair a j V i ct) => ⟨.inl (.eval (.inr (.inl (a, j))) (.pair V i (number j) ct) rfl), id⟩
  | .inr (.coinDig p) => t.elim ⟨.inl (.eval star (.coin p) trivial), id⟩ fun k => ⟨.inl (.ask k (.coin p)), id⟩
  | .inr (.rho V c) => t.elim ⟨.inl (.eval star (.rho V c) trivial), id⟩ fun k => ⟨.inl (.ask k (.rho V c)), id⟩
  | z => ⟨.inr z, id⟩
def outer : (z : Ora T) → (z' : (Ora T ⊕ Cell G) ⊕ KC G) × (Wide T z' → z.Ans)
  | .h (.rootKey n) => ⟨.inr (.base n .root), id⟩
  | .h (.pair n V i j ct) => ⟨.inr (.base n (.pair V i j ct)), id⟩
  | .h (.coin p i c) => if i = G.W.h then ⟨.inr (.base c (.coin p)), id⟩ else ⟨.inl (.inl (.h (.coin p i c))), id⟩
  | .h (.rho V c) => ⟨.inr (.base (c G.W.h) (.rho V (update c G.W.h 0))), id⟩
  | z => ⟨.inl (.inl z), id⟩
def four : Move (Below T) (Wide T)
  | .inl z => outer z
  | .inr (.root a) => ⟨.inr (.name (.inl a)), id⟩
  | .inr (.key a j) => ⟨.inr (.name (.inr (.inl (a, j)))), id⟩
  | .inr .coin => ⟨.inr (.name star), id⟩
  | .inr z => ⟨.inl (.inr z), id⟩
def five : Move (Below T) (Wide T)
  | .inl z => outer z
  | .inr (.rootKey a) => ⟨.inr (.own (.inl a) .root), id⟩
  | .inr (.pair a j V i ct) => ⟨.inr (.own (.inr (.inl (a, j))) (.pair V i (number j) ct)), id⟩
  | .inr (.coinDig p) => ⟨.inr (.own star (.coin p)), id⟩
  | .inr (.rho V c) => ⟨.inr (.own star (.rho V c)), id⟩
  | .inr z => ⟨.inl (.inr z), id⟩
def back : (Ora T ⊕ Cell G) ⊕ KC G → Ora T ⊕ Cell G
  | .inl z => z
  | .inr (.base n .root) => .inl (.h (.rootKey n)) | .inr (.base n (.pair V i j ct)) => .inl (.h (.pair n V i j ct))
  | .inr (.base n (.coin p)) => .inl (.h (.coin p G.W.h n)) | .inr (.base n (.rho V c)) => .inl (.h (.rho V (update c G.W.h n)))
  | .inr (.name (.inl a)) => .inr (.root a) | .inr (.name (.inr (.inl x))) => .inr (.key x.1 x.2) | .inr (.name _) => .inr .coin
  | .inr (.own (.inl a) _) => .inr (.rootKey a) | .inr (.own (.inr (.inl x)) (.pair V i _ ct)) => .inr (.pair x.1 x.2 V i ct)
  | .inr (.own _ (.coin p)) => .inr (.coinDig p) | .inr (.own _ (.rho V c)) => .inr (.rho V c) | .inr (.own ..) => .inr .coin
abbrev wide (T : Signer G) : (z : (Ora T ⊕ Cell G) ⊕ KC G) → PMF (Wide T z) := laws (laws Ora.law Cell.law) (Keyed.Cell.law Rest.law)
theorem outer_ok (z : Ora T) : back (outer z).1 = .inl z ∧ (wide T (outer z).1).map (outer z).2 = z.law := by
  rcases z with x | _ | _ | _
  · cases x with
    | coin p i c =>
      by_cases e : i = G.W.h
      · rw [show outer (T := T) (.h (.coin p i c)) = _ from if_pos e]; subst e; exact ⟨rfl, PMF.map_id _⟩
      · rw [show outer (T := T) (.h (.coin p i c)) = _ from if_neg e]; exact ⟨rfl, PMF.map_id _⟩
    | rho V c => exact ⟨by simp [outer, back], PMF.map_id _⟩
    | _ => exact ⟨rfl, PMF.map_id _⟩
  all_goals exact ⟨rfl, PMF.map_id _⟩
def toss (V : Dig) (cs : Party G → Key) (ds : Party G → Dig) (s : Box' T) : Prog _ (Upper T) (Option Key × Box' T) :=
  if s.lost ∨ s.won then pure (none, s) else if s.toss = none ∧ s.mine.isSome then
    .ask (.inl (.show star)) fun c => .ret (some c, { s with toss := some (c, V, cs, ds) })
  else pure (none, { s with lost := true })
def host (C' : PieceSet G) (ld : Party G) : (x : Op T) → Box' T → Prog _ (Upper T) (x.Reply × Box' T)
  | .toss V cs ds, s => toss V cs ds s
  | x, s => (answer C' ld 5 x s).via (κ (if x = .coinDig then none else s.toss.map (·.1))).route
theorem host_eq (x : Op T) (h : ∀ V c d, x ≠ .toss V c d) :
    host C' ld x s = (answer C' ld 5 x s).via (κ (if x = .coinDig then none else s.toss.map (·.1))).route := by
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
def layer (C' : PieceSet G) (ld : Party G) (c : Win) := atop (laws Ora.law Cell.law) (unif _) (initial T) (host C' ld)
  fun a s => (ending T c a s).via (κ none).route
theorem few (x : Rest G) : (Finset.univ.filter (may · x)).card ≤ G.n := by
  refine (Finset.card_le_card_of_injOn (t := Finset.univ) (fun y : H G => y.elim id (·.elim (·.1) fun _ => G.W.h))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_).trans (by simp)
  intro y hy z hz e
  have ha : may y x := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
  have hb : may z x := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
  rcases y with a | ⟨a, j⟩ | _ <;> rcases z with b | ⟨b, k⟩ | _ <;> cases x
  all_goals first | exact ha.elim | exact hb.elim | rfl | exact congrArg _ e | skip
  cases e; rw [show j = k from Fin.ext (Nat.succ_injective (Eq.trans (Eq.symm ha) hb))]
end Hid
end Rime.Mldsa87.Keygen.NP
