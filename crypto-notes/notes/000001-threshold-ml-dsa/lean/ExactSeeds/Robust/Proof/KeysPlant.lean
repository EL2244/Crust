import ExactSeeds.Proof.KeysCalls
import ExactSeeds.Robust.Statement.Keys
/-! # Many runs of key generation: the host that plants one key, and facts on the list of keys -/
noncomputable section
namespace ExactSeeds.Robust.Proof.ManyKeys
open Classical Function Common Keys
open ExactSeeds.Proof.ManyKeys (leaves_seq leaves_then leaves_mono leaves_serve)

variable {W : World} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ} {α : Type}
/-- A program on the world's oracles, run by a forger for one key. -/
def upKey (Γ : Profile) (ρ : Rule) (p : W.Prog α) : Prog (W.Q ⊕ Ask Γ ρ) (Two W.R fun _ => Answer ρ) α :=
  p.via fun y => call (R := Two W.R fun _ : Ask Γ ρ => Answer ρ) (Sum.inl y)
/-- The record that stands in for the planted key. It holds no secret. -/
def blank (Γ : Profile) (ρ : Rule) (a : Rho × Mat) (fate : Option Bool) : KeyRec Γ ρ :=
  ⟨a, 0, fate, State.start (Held.empty ρ)⟩
/-- The answers of the reduction that plants `pk` in run `k`. -/
def plant (W : World) (C : Finset (Fin Γ.N)) (cap k : ℕ) (pk : Online.Key) : (x : W.Q ⊕ KeyAsk Γ ρ) → List (KeyRec Γ ρ) →
    Prog (W.Q ⊕ Ask Γ ρ) (Two W.R fun _ => Answer ρ) (Two W.R (fun _ => KeyAnswer ρ) x × List (KeyRec Γ ρ))
  | .inr .generate, ks => if ks.length = k then pure (.key pk, ks ++ [blank Γ ρ pk.1 none])
    else upKey Γ ρ (own W Γ ρ C cap (.inr .generate) ks)
  | .inr (.spoil j), ks => if j = k then pure (.refused, ks) else upKey Γ ρ (own W Γ ρ C cap (.inr (.spoil j)) ks)
  | .inr (.under j x), ks => if j = k ∧ ∃ y ∈ ks[j]?, y.fate = some true then
      (.inner ·, ks) <$> call (R := Two W.R fun _ : Ask Γ ρ => Answer ρ) (Sum.inr x)
    else upKey Γ ρ (own W Γ ρ C cap (.inr (.under j x)) ks)
  | x, ks => upKey Γ ρ (own W Γ ρ C cap x ks)
theorem guess_eq (n : ℕ) (B : Keys.Forger W Γ ρ) (pk : Online.Key) : guess W Γ ρ C cap n B pk =
    sample (unif (Fin (n + 1))) >>= fun k => B.serve (plant W C cap k pk) [] >>= fun r => pure r.1.2 := by
  unfold guess
  congr 1; funext k; dsimp only
  congr 2; funext x ks
  rcases x with y | (_ | _ | _ | _) <;> rfl
/-- The parties under the key `s`. -/
abbrev hostOf (W : World) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair) :=
  host Γ ρ C cap (fun y => call (R := W.R) y) W.hash (a, image a.2 s) (trueValues Γ.N ρ Γ.σ a.2 s)
theorem serve_upKey (a : Rho × Mat) (s : Pair) (p : W.Prog α) (st : State Γ (Held ρ)) :
    (upKey Γ ρ p).serve (hostOf W ρ C cap a s) st = (·, st) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

/-- The call names run `k`. -/
def Touches (k : ℕ) : W.Q ⊕ KeyAsk Γ ρ → Prop
  | .inr (.spoil j) | .inr (.store j) | .inr (.under j _) => j = k
  | _ => False
theorem plant_other {k : ℕ} (pk : Online.Key) {x : W.Q ⊕ KeyAsk Γ ρ} {ks : List (KeyRec Γ ρ)} (h : ¬ Touches k x)
    (l : ks.length ≠ k) : plant W C cap k pk x ks = upKey Γ ρ (own W Γ ρ C cap x ks) := by
  rcases x with y | (_ | j | j | ⟨j, x⟩)
  · rfl
  · exact if_neg l
  · exact if_neg h
  · rfl
  · exact if_neg fun e => h e.1
theorem plant_early {k : ℕ} (pk : Online.Key) {x : W.Q ⊕ KeyAsk Γ ρ} {ks : List (KeyRec Γ ρ)} (l : ks.length ≤ k)
    (h : ¬ (x = .inr .generate ∧ ks.length = k)) : plant W C cap k pk x ks = upKey Γ ρ (own W Γ ρ C cap x ks) := by
  rcases x with y | (_ | j | j | ⟨j, x⟩)
  · rfl
  · exact if_neg fun e => h ⟨rfl, e⟩
  · show (if j = k then _ else _) = _
    split
    · rename_i e; subst e
      unfold own; dsimp only; rw [List.getElem?_eq_none l]; rfl
    · rfl
  · rfl
  · refine if_neg ?_
    rintro ⟨rfl, y, hy, -⟩
    rw [List.getElem?_eq_none l] at hy; cases hy
/-- A call that does not name run `k` does not read its record. -/
theorem own_set {k : ℕ} {x : W.Q ⊕ KeyAsk Γ ρ} {ks : List (KeyRec Γ ρ)} (h : ¬ Touches k x) (l : k < ks.length)
    (y : KeyRec Γ ρ) : own W Γ ρ C cap x (ks.set k y) = (fun r => (r.1, r.2.set k y)) <$> own W Γ ρ C cap x ks := by
  rcases x with z | (_ | j | j | ⟨j, x⟩)
  · simp only [own, Functor.map_map]
  · simp only [own, map_bind, map_pure, List.set_append_left _ _ l]
  all_goals
    have h' : k ≠ j := fun e => h e.symm
    unfold own; dsimp only
    rw [List.getElem?_set_ne h']
    rcases ks[j]? with _ | ⟨a, s, _ | _ | _, st⟩ <;> simp only [map_bind, map_pure, List.set_comm _ _ h']
/-- Nor does it change it. -/
theorem own_keeps {k : ℕ} {x : W.Q ⊕ KeyAsk Γ ρ} {ks : List (KeyRec Γ ρ)} (h : ¬ Touches k x) (l : k < ks.length) :
    Leaves (fun r => r.2[k]? = ks[k]?) (own W Γ ρ C cap x ks) := by
  rcases x with z | (_ | j | j | ⟨j, x⟩)
  · exact fun _ => rfl
  · exact leaves_then _ fun _ _ => List.getElem?_append_left l
  all_goals
    have h' : j ≠ k := h
    unfold own; dsimp only
    split
    · first | exact List.getElem?_set_ne h' | exact leaves_then _ fun _ => List.getElem?_set_ne h'
    · exact rfl
/-- Only a new run of key generation makes the list longer. -/
theorem own_length (x : W.Q ⊕ KeyAsk Γ ρ) (ks : List (KeyRec Γ ρ)) :
    Leaves (fun r => r.2.length = ks.length ∨ x = .inr .generate ∧ r.2.length = ks.length + 1) (own W Γ ρ C cap x ks) := by
  rcases x with z | (_ | j | j | ⟨j, x⟩)
  · exact fun _ => .inl rfl
  · exact leaves_then _ fun _ _ => .inr ⟨rfl, List.length_append⟩
  all_goals
    unfold own; dsimp only
    split
    · first | exact .inl List.length_set | exact leaves_then _ fun _ => .inl List.length_set
    · exact .inl rfl
theorem serve_length {o : W.Q ⊕ KeyAsk Γ ρ → Bool} (ho : o (.inr .generate) = true)
    {B : Prog (W.Q ⊕ KeyAsk Γ ρ) (Two W.R fun _ => KeyAnswer ρ) α} {m : ℕ} (hB : B.Calls o m) (ks : List (KeyRec Γ ρ)) :
    Leaves (fun r => r.2.length ≤ ks.length + m) (B.serve (own W Γ ρ C cap) ks) := by
  induction B generalizing ks m with
  | ret a => exact Nat.le_add_right _ _
  | draw l k ih => exact fun b => ih b (hB b) ks
  | ask x k ih =>
    refine leaves_seq (own_length x ks) fun r hr => leaves_mono (ih r.1 (hB.2 r.1) r.2) fun u hu => ?_
    have := hB.1
    rcases hr with e | ⟨rfl, e⟩
    · omega
    · simp only [ho, Bool.toNat_true] at this hu; omega
/-- A spoiled run stays spoiled. -/
theorem serve_spoiled {k : ℕ} {a s st} (B : Prog (W.Q ⊕ KeyAsk Γ ρ) (Two W.R fun _ => KeyAnswer ρ) α)
    {ks : List (KeyRec Γ ρ)} (h : ks[k]? = some ⟨a, s, some false, st⟩) :
    Leaves (fun r => r.2[k]? = some ⟨a, s, some false, st⟩) (B.serve (own W Γ ρ C cap) ks) := by
  refine leaves_serve (I := fun ks : List (KeyRec Γ ρ) => ks[k]? = some ⟨a, s, some false, st⟩) (fun x ks h => ?_) B h
  by_cases t : Touches k x
  · rcases x with z | (_ | j | j | ⟨j, x⟩) <;> first | exact t.elim | skip
    all_goals
      obtain rfl : j = k := t
      unfold own; dsimp only; rw [h]; exact h
  · exact leaves_mono (own_keeps t (List.getElem?_eq_some_iff.1 h).1) fun r e => e.trans h
end ExactSeeds.Robust.Proof.ManyKeys
