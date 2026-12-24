import Rime.Mldsa87.Proof.KeyGeneration.NameAct
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {Q Q' α β γ σ Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
abbrev Move (V : Z → Type) (V' : Z' → Type) := (z : Z) → (z' : Z') × (V' z' → V z)
def Move.route (m : Move V V') (z : Z) : Prog Z' V' (V z) := (m z).2 <$> call (m z).1
theorem on_move (tl : Tools) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (m : Move V V') (back : Z' → Z)
    (inv : ∀ z, back (m z).1 = z) (law : ∀ z, (ν' (m z).1).map (m z).2 = ν z) (μ : PMF γ) (init : γ → σ)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (B : Unit → Prog Q R α) :
    (Game.on ν' (begin μ init) (fun x s => (h x s).via m.route) fun a s => (l a s).via m.route).chance B =
      (Game.on ν (begin μ init) h l).chance B :=
  on_via m.route (fun p => tl.tables.1 _ _ _ _ _ ν ν' (fun z => (m z).1) (fun z => (m z).2) p (LeftInverse.injective inv) law)
    (begin μ init) h l B
theorem serve_unit (H : (z : Z) → Unit → Prog Z' V' (V z × Unit)) (p : Prog Z V β) (t : Unit) :
    Prod.fst <$> p.serve H t = p.via fun z => Prod.fst <$> H z () := serve_fst (fun _ _ => rfl) p t
theorem via_self (p : Prog Z V β) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
def spoil (ν : (z : Z) → PMF (V z)) (c : Z → Prop) (z : Z) : Prog Z V (V z) := if c z then call z else sample (ν z)
theorem asks_of_via {ν : (z : Z) → PMF (V z)} {c : Z → Prop} {p : Prog Z V β} (h : p.via call = p.via (spoil ν c)) : Asks c p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (congrFun (eq_of_heq (Prog.draw.inj h).2.2) b)
  | ask z k ih =>
    by_cases e : c z
    · refine ⟨e, fun b => ih b ?_⟩
      have : Prog.ask z (fun y => (k y).via call) = (spoil ν c z).bind fun y => (k y).via (spoil ν c) := h
      rw [spoil, if_pos e] at this; exact congrFun (eq_of_heq (Prog.ask.inj this).2) b
    · have : Prog.ask z (fun y => (k y).via call) = (spoil ν c z).bind fun y => (k y).via (spoil ν c) := h
      rw [spoil, if_neg e] at this; exact nomatch this
theorem calls_move (c : Z' → Bool) (m : Move V V') (z : Z) : Law.Calls c (m.route z) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem weigh_move {o' : Q' → Bool} {Z₀ : Type} {V₀ : Z₀ → Type} (m : Move V (Two R' V₀)) (z : Z) (h : ∀ x, (m z).1 = .inl x → o' x) (k : ℕ) :
    Weigh o' k (m.route z) (max k 1) := by
  unfold Move.route; rcases e : m z with ⟨x | y, f⟩
  · exact weigh_map _ (weigh_below (h x (by rw [e])) (le_max_left ..))
  · exact weigh_map _ (weigh_side _ (le_max_right ..))
variable {C' : PieceSet G} {ld : Party G} {lv lv' w : ℕ} {s : Box' T}
theorem ending_calls (c : Win) {o : Z → Bool} {r : Route T V} (h : ∀ y, Law.Calls o (r (.inl (.f y))) 0) (a) (n : ℕ) :
    Law.Calls o ((ending T c a s).via r) n := by
  unfold ending; split; · trivial
  split; · trivial
  split
  · rw [verdict_via]
    have hh (y : Bytes) : Law.Calls o ((base (T := T) (.f y)).via r) 0 := by rw [base, via_call]; exact h y
    have p (k m y) : Law.Calls o (pointOf (fun y => (base (T := T) (.f y)).via r) k m y) 0 := by
      unfold pointOf; cases Strong.sigDecode y with
      | none => trivial
      | some s =>
        simp only [Option.elim, verify, recompute, digest, LawfulMonad.bind_assoc, pure_bind]
        repeat' first | exact calls_pure _ | refine calls_add (n := 0) (m := 0) (hh _) fun _ => ?_
    exact Law.calls_mono (calls_add (n := 0) (m := 0) (p ..) fun _ => calls_add (n := 0) (m := 0) (p ..) fun _ => calls_pure _) (Nat.zero_le _)
  · trivial
def Kept : Cell G → Prop
  | .seed .. | .draw .. | .deal .. | .kem _ | .enc .. | .si | .coinDig _ | .rho .. | .rootKey _ => True
  | .pair a _ _ i _ => i ≠ number a
  | _ => False
theorem ask_one (lo : 5 ≤ lv) (hi : lv ≤ 7) (z : Ora T) : ∃ (y : Ora T ⊕ Cell G) (f : Below T y → z.Ans),
    (y = .inl z ∨ ∃ k, s.toss.map (·.1) = some k ∧ ((∃ p, z = .h (.coin p G.W.h k) ∧ y = .inr (.coinDig p)) ∨
      ∃ V c, z = .h (.rho V c) ∧ c G.W.h = k ∧ y = .inr (.rho V (update c G.W.h 0)))) ∧
    ∀ lv', 5 ≤ lv' → lv' ≤ 7 → ask C' ld lv' s z = f <$> call y := by
  have n (k lv' : ℕ) (h : lv' ≤ 7) (h' : 8 ≤ k) : ¬ k ≤ lv' := by omega
  cases z with
  | h x =>
    cases x with
    | coin p i c =>
      by_cases e : i = G.W.h ∧ s.toss.map (·.1) = some c
      · obtain ⟨rfl, e⟩ := e
        exact ⟨.inr (.coinDig p), id, .inr ⟨c, e, .inl ⟨p, rfl, rfl⟩⟩, fun _ l _ => by simp only [ask, read, l, e, and_self, if_true]; rfl⟩
      · exact ⟨_, id, .inl rfl, fun _ l _ => by simp only [ask, read, l, e, true_and, if_false]; rfl⟩
    | rho V c =>
      rcases e : s.toss with _ | ⟨k, V', cs, ds⟩
      · exact ⟨_, id, .inl rfl, fun _ l _ => by simp only [ask, read, e]; rfl⟩
      · by_cases e' : c G.W.h = k
        · exact ⟨.inr (.rho V (update c G.W.h 0)), id, .inr ⟨k, rfl, .inr ⟨V, c, rfl, e', rfl⟩⟩, fun _ l u => by
            simp only [ask, read, e, l, e', n 11 _ u (by decide), false_and, and_self, if_true, if_false]; rfl⟩
        · exact ⟨_, id, .inl rfl, fun _ l _ => by simp only [ask, read, e, e', and_false, if_false]; rfl⟩
    | dealDigest | pieceKey | image =>
      refine ⟨_, id, .inl rfl, fun _ l u => ?_⟩
      simp only [ask, read, readImage, n 8 _ u (by decide), n 9 _ u (by decide), n 12 _ u (by decide), false_and, if_false]
      split <;> rfl
    | _ => exact ⟨_, id, .inl rfl, fun _ _ _ => rfl⟩
  | a x => exact ⟨_, id, .inl rfl, fun _ l u => by simp only [ask, n 11 _ u (by decide), false_and, if_false]; rfl⟩
  | _ => exact ⟨_, id, .inl rfl, fun _ _ _ => rfl⟩
theorem high_via {r r' : Route T V} (lo : 5 ≤ lv) (hi : lv ≤ 7) (lo' : 5 ≤ lv') (hi' : lv' ≤ 7)
    (hb : ∀ z, r (.inl z) = r' (.inl z)) (hc : ∀ c, Kept c → r (.inr c) = r' (.inr c))
    (hk : ∀ a j, Eqv r r' (pairKeyOf lv s a j) (pairKeyOf lv' s a j)) (x : Op T)
    (hs : ∀ a j V y, x = .send a j V y → Eqv r r' (act C' ld lv s x) (act C' ld lv' s x)) :
    (answer C' ld lv x s).via r = (answer C' ld lv' x s).via r' := by
  have cl {c : Cell G} (k : Kept c) : Eqv r r' (up (cell c)) (up (cell c)) :=
    eqv_up ((via_call ..).trans ((hc _ k).trans (via_call ..).symm))
  have pub (z : Ora T) : (ask C' ld lv s z).via r = (ask C' ld lv' s z).via r' := by
    obtain ⟨y, f, hy, e⟩ := ask_one (C' := C') (ld := ld) (s := s) lo hi z
    rw [e _ lo hi, e _ lo' hi', Hop.via_map, Hop.via_map, via_call, via_call]; congr 1
    rcases hy with rfl | ⟨k, -, ⟨p, -, rfl⟩ | ⟨V, c, -, -, rfl⟩⟩
    exacts [hb _, hc _ trivial, hc _ trivial]
  have tw : Twin C' ld s r r' lv lv' := by
    refine ⟨by omega, hi, by omega, hi', fun z c => ?_, fun V c => pub (.h (.rho V c)), fun a => ?_, fun a j V i l ha hi => ?_, hk⟩
    · rcases z with z | z
      · exact hb z
      · exact hc z (by cases z <;> first | exact trivial | exact c.elim)
    · simp only [keyOf, lo, lo', if_true]; exact eqv_bind (eqv_discard (eqv_starOf ..)) fun _ => cl trivial
    · simp only [pairOf, lo, lo', if_true]
      exact eqv_bind (eqv_got _) fun _ => cl fun e => hi (by rwa [show i = a from Fin.ext (Nat.succ_injective e)])
  cases x with
  | pub z => rw [answer_pub, answer_pub, Hop.via_map, Hop.via_map, pub]
  | send a j V y => exact answer_via rfl (hs _ _ _ _ rfl)
  | coinDig =>
    refine answer_via rfl ?_; simp only [act, lo, lo', if_true]
    exact eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_discard (eqv_got _)) fun _ => eqv_map _ (cl trivial)
  | toss =>
    refine answer_via rfl ?_; simp only [act, lo, lo', if_true]
    exact eqv_bind (eqv_must _) fun _ => eqv_bind (eqv_bind (eqv_discard (eqv_got _)) fun _ => eqv_sample _) fun _ => rfl
  | _ => exact answer_via rfl (tw.act _ trivial)
theorem card_bytes (n : ℕ) : (Fintype.card (B n) : ℝ) = 2 ^ (8 * n) := by
  simp only [Fintype.card_fun, Fintype.card_fin, pow_mul]; norm_num
end Rime.Mldsa87.Keygen.NP
