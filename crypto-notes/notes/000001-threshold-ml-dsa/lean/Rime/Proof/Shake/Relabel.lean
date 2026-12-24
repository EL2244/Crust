import Rime.Proof.Shake.Down
/-! # Rime: the exchanges of rekey as one permutation of keys

The layer relabel is rekey with the product of its exchanges in place of the list. It stands in proofs alone. If keys
have one string each, both layers make the same program of an adversary. -/
open Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {σ α VK : Type}

def product (l : List (VK × VK)) : Equiv.Perm VK := l.foldr (fun s τ => Equiv.swap s.1 s.2 * τ) 1
def carrier {n : ℕ} (vk vk' : Fin n → Option VK) : Option (Equiv.Perm VK) := (carrying id vk vk').map product
section
variable {β : Type} [DecidableEq β] {e : VK → β} {n : ℕ} {vk vk' : Fin n → Option VK}
theorem carry_eq (i : Injective e) (l : List (VK × VK)) : carry e l = product l := funext fun k => by
  induction l with
  | nil => rfl
  | cons s l ih =>
    show exchange e s (carry e l k) = Equiv.swap s.1 s.2 (product l k)
    rw [ih, exchange, Equiv.swap_apply_def]; simp only [i.eq_iff]
theorem exchanges_eq (i : Injective e) : exchanges e vk vk' = exchanges id vk vk' := by
  simp only [exchanges, carry_eq i, carry_eq injective_id]
theorem carrying_eq (i : Injective e) : carrying e vk vk' = carrying id vk vk' := by
  have u (j : Fin n) : (vk j).map (e ∘ carry e (exchanges e vk vk')) = (vk' j).map e ↔
      (vk j).map (id ∘ carry id (exchanges id vk vk')) = (vk' j).map id := by
    rw [exchanges_eq i, carry_eq i, carry_eq injective_id, ← Option.map_map, (Option.map_injective i).eq_iff]; simp
  unfold carrying
  simp only [u]
  rw [exchanges_eq i]
theorem exchanges_length : (exchanges e vk vk').length ≤ n := by
  have (js : List (Fin n)) (l : List (VK × VK)) : (js.foldl (fun l j => match vk j, vk' j with
      | some a, some b => (carry e l a, b) :: l | _, _ => l) l).length ≤ js.length + l.length := by
    induction js generalizing l with
    | nil => simp
    | cons j js ih =>
      refine (ih _).trans ?_
      dsimp only
      split <;> simp only [List.length_cons] <;> omega
  exact (this (List.finRange n) []).trans (by simp)
theorem carrying_length {l} (h : l ∈ carrying e vk vk') : l.length ≤ n := by
  unfold carrying at h
  split_ifs at h
  · obtain rfl := Option.some.inj h; exact exchanges_length
  · cases h
theorem carryCode_code (l : List (VK × VK)) (k : VK) : carryCode e l (e k) = e (carry e l k) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    show Equiv.swap (e s.1) (e s.2) (carryCode e l (e k)) = e (exchange e s (carry e l k))
    rw [ih, exchange, Equiv.swap_apply_def]; split_ifs <;> rfl
theorem carryCode_off (l : List (VK × VK)) {y : β} (h : ¬ ∃ k, e k = y) : carryCode e l y = y := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    show Equiv.swap (e s.1) (e s.2) (carryCode e l y) = y
    rw [ih, Equiv.swap_apply_of_ne_of_ne (fun u => h ⟨_, u.symm⟩) fun u => h ⟨_, u.symm⟩]
theorem carryCode_eq (i : Injective e) (l : List (VK × VK)) : carryCode e l = extend e (e ∘ product l) id := funext fun y => by
  by_cases h : ∃ k, e k = y
  · obtain ⟨k, rfl⟩ := h
    rw [i.extend_apply, carryCode_code, carry_eq i]; rfl
  · rw [extend_apply' _ _ _ h, carryCode_off l h]; rfl
theorem carrier_spec {τ} (h : carrier vk vk' = some τ) (j : Fin n) : (vk j).map τ = vk' j := by
  unfold carrier carrying at h
  split_ifs at h with d
  · obtain rfl := Option.some.inj h
    simpa [carry_eq injective_id] using d j
  · cases h
theorem carrier_some {τ : Equiv.Perm VK} (h : ∀ j, (vk j).map τ = vk' j) : (carrier vk vk').isSome := by
  have all (js : List (Fin n)) (l : List (VK × VK)) (j) (u : j ∈ js ∨ (vk j).map (product l) = vk' j) :
      (vk j).map (product (js.foldl (fun l j => match vk j, vk' j with
        | some a, some b => (carry id l a, b) :: l | _, _ => l) l)) = vk' j := by
    induction js generalizing l with
    | nil => simpa using u
    | cons i js ih =>
      refine ih _ ?_
      have hi := h i
      have hj := h j
      dsimp only
      by_cases m : j ∈ js
      · exact .inl m
      refine .inr ?_
      cases a : vk i with
      | none =>
        rcases u with u | u
        · obtain rfl := (List.mem_cons.1 u).resolve_right m
          rw [← hj, a]; rfl
        · exact u
      | some a' =>
        rw [a] at hi
        rw [← hi, Option.map_some, carry_eq injective_id]
        show (vk j).map (fun k => Equiv.swap (product l a') (τ a') (product l k)) = vk' j
        rcases u with u | u
        · obtain rfl := (List.mem_cons.1 u).resolve_right m
          rw [a, ← hi]; simp
        · rw [← hj] at u ⊢
          cases b : vk j with
          | none => rfl
          | some b' =>
            rw [b] at u
            have u : product l b' = τ b' := Option.some.inj u
            by_cases c : b' = a'
            · simp [c]
            · rw [Option.map_some, Option.map_some, Equiv.swap_apply_of_ne_of_ne ((product l).injective.ne c)
                (u ▸ τ.injective.ne c), u]
  rw [carrier, carrying, if_pos fun j => ?_]; · rfl
  rw [carry_eq injective_id, Option.map_id]
  exact all (List.finRange n) [] j (.inl (List.mem_finRange j))
theorem carrier_iff : (carrier vk vk').isSome ↔ ∃ τ : Equiv.Perm VK, ∀ j, (vk j).map τ = vk' j :=
  ⟨fun h => let ⟨τ, u⟩ := Option.isSome_iff_exists.1 h; ⟨τ, carrier_spec u⟩, fun ⟨_, h⟩ => carrier_some h⟩
end

theorem seedOf_bytes {a : ℕ} (x : B a) (i : Fin 32) (h : i.val < a) : seedOf B.bytes x i = x ⟨i, h⟩ := by
  rw [seedOf, B.bytes, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h, Option.getD_some]

def turn {G : Setting} (τ : Equiv.Perm G.W.identity.VK) (p : Description G) : Description G := ⟨p.name, τ ∘ p.keys⟩
def moveString {G : Setting} {T : Signer G} (C : Whole.Coding T) (τ : Equiv.Perm G.W.identity.VK) : Bytes → Bytes :=
  onKeys C (extend C.w.vk (C.w.vk ∘ τ) id)
def swap {G : Setting} {T : Signer G} (C : Whole.Coding T) (τ : Equiv.Perm G.W.identity.VK) : (z : Hash) → Code C.L (Ans C.L z)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (moveString C τ y)) .ret
variable {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ)
def relabel : Layer (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ))
    (Keys ρ (marked W₀ lab σ)) (Model.Replies (full C)) (Model.Output ρ (marked W₀ lab σ)) where
  σ := (Fin ρ.n → Option Key) × Option (Equiv.Perm VK)
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk' := let xi := fun j => (vk' j).map (seedOf C.w.vk)
    (fun vk => (vk, xi, carrier vk vk')) <$> called (each ρ.n fun j => (xi j).elim (pure none) fun y => some <$> S.key y)
  host
    | .inl (.inl z), s => (·, s) <$> called (swap C (s.2.getD 1) z)
    | .inl (.inr (.name p)), s => s.2.elim (.ret ((), s)) fun τ => .ask (.inl (.inr (.name (turn τ p)))) fun r => .ret (r, s)
    | .inl (.inr y), s => .ask (.inl (.inr y)) fun r => .ret (r, s)
    | .inr (j, y, rnd), s => (·, s) <$> (s.1 j).elim (pure none) fun xi => called ((S.sign xi y.1 y.2 rnd).via (swap C (s.2.getD 1)))
  last f _ := pure f
theorem serve_state {Q Q' s t : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → s → Prog Q' R' (R x × s)}
    {h' : (x : Q) → t → Prog Q' R' (R x × t)} (f : s → t) (u : ∀ x a, h' x (f a) = (fun r => (r.1, f r.2)) <$> h x a)
    (p : Prog Q R α) (a : s) : p.serve h' (f a) = (fun r => (r.1, f r.2)) <$> p.serve h a := by
  induction p generalizing a with
  | ret _ => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b a)
  | ask x k ih =>
    show h' x (f a) >>= _ = _ <$> (h x a >>= _)
    rw [u, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
variable {C} (i : Injective C.w.vk)
include i
theorem asking_eq (o : Option (List (VK × VK))) : asking C (carryCode C.w.vk (o.getD [])) = swap C ((o.map product).getD 1) := by
  rw [carryCode_eq i]
  funext z
  cases z <;> cases o <;> rfl
theorem relabel_host (x) (s : (Fin ρ.n → Option Key) × Option (List (VK × VK))) :
    (relabel C S).host x (s.1, s.2.map product) = (fun r => (r.1, r.2.1, r.2.2.map product)) <$> (rekey C S).host x s := by
  rcases x with (z | y) | ⟨j, y, rnd⟩
  · refine Eq.trans ?_ (Functor.map_map (f := Above ρ (marked W₀ lab σ) C.L) ..).symm
    rw [asking_eq i]; rfl
  · cases y
    case name p =>
      obtain ⟨xi, _ | l⟩ := s
      · rfl
      · have : turn (G := setting ρ (marked W₀ lab σ)) (product l) p = ⟨p.name, carry C.w.vk l ∘ p.keys⟩ := by rw [carry_eq i]; rfl
        exact congrArg (fun q => (Prog.ask (.inl (.inr (.name q))) fun r => .ret (r, xi, some (product l)) :
          Above ρ _ C.L (Unit × (Fin ρ.n → Option Key) × Option (Equiv.Perm VK)))) this
    all_goals rfl
  · refine Eq.trans ?_ (Functor.map_map (f := Above ρ (marked W₀ lab σ) C.L) ..).symm
    rw [asking_eq i]; rfl
theorem rekey_run (X) : (rekey C S).run X = (relabel C S).run X := funext fun vk' => by
  refine congrArg (aside _) ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun vk => ?_)) (bind_map_left ..).symm)
  have := serve_state (h := (rekey C S).host) (h' := (relabel C S).host) (fun s => (s.1, s.2.map product)) (relabel_host S i) (X vk)
    (fun j => (vk' j).map (seedOf C.w.vk), carrying C.w.vk vk vk')
  have e : carrier vk vk' = (carrying C.w.vk vk vk').map product := congrArg _ (carrying_eq i).symm
  refine Eq.trans ?_ (congrArg (fun o => (X vk).serve (relabel C S).host (fun j => (vk' j).map (seedOf C.w.vk), o) >>=
    fun r => (relabel C S).last r.1 r.2) e).symm
  refine Eq.trans ?_ (congrArg (fun p : Above ρ _ C.L (_ × (relabel C S).σ) => p >>= fun r => (relabel C S).last r.1 r.2) this).symm
  exact (bind_map_left (fun r : _ × (rekey C S).σ => (r.1, r.2.1, r.2.2.map product)) _ fun r => (relabel C S).last r.1 r.2).symm
end Rime.Shake
