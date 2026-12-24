import Ml87.Glaze.Centred.Proof.Service.Game
-- A copy of `Glaze.Centred.Proof.Service.Calls` at the constants of ML-DSA-87.
/-! # The calls of the client and of the solvers, and the count of names -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)}

theorem serve₁ {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {m}
    (hp : p.Calls o m) (hh : ∀ x s, (h x s).Calls o' (o x).toNat) (s : σ) : (p.serve h s).Calls o' m := by
  simpa using Prog.Calls.serve (k := 1) (by simpa using hh) hp s
/-- Marks calls of the service among all calls of the game. -/
def lifted (o : Service Γ π R₀ → Bool) : Service Γ π R₀ ⊕ Hash₅ Γ π → Bool | .inl x => o x | .inr _ => false
variable {o : Service Γ π R₀ → Bool}
theorem checkBy₀ (hv : ∀ l m s, o (.verify l m s) = false) (l vk m s) {n} : (checkBy C asked l vk m s).Calls (lifted o) n :=
  .ite (.pure _ _) (Prog.Calls.call_zero (o := lifted o) (x := .inl _) (hv ..) _)
theorem byService_calls (hv : ∀ l m s, o (.verify l m s) = false) {κ : Crypt Γ π → Bool} (i) (hs : ∀ m, o (.sign i m) → κ (.sign m))
    (hd : ∀ c, o (.decaps i c) → κ (.decaps c)) (he : ∀ (k : Fin R₀) l ek, o (.link (k, i, l)) → κ (.encaps k l ek)) (y) :
    (byService C asked i y).Calls (lifted o) (κ y).toNat := by
  have one (x : Service Γ π R₀) {b : Bool} (h : o x → b) : (asked x).Calls (lifted o) b.toNat :=
    (Prog.Calls.call _).mono (show (o x).toNat ≤ _ by revert h; cases o x <;> cases b <;> simp)
  cases y with
  | sign m => exact one _ (hs m)
  | verify l vk m s => exact checkBy₀ hv ..
  | encaps k l ek =>
    simp only [byService]; split
    exacts [one _ (he _ l ek), closed₀ _]
  | decaps c => exact one _ (hd c)
theorem client_calls (hv : ∀ l m s, o (.verify l m s) = false) (κ : Crypt Γ π → Bool) (F : Fee) (i) (pays : ∀ keys, F.Pays κ keys)
    (hs : ∀ l m, o (.sign l m) → l = i ∧ κ (.sign m)) (hd : ∀ l c, o (.decaps l c) → l = i ∧ κ (.decaps c))
    (he : ∀ (k : Fin R₀) l j ek, o (.link (k, l, j)) → l = i ∧ κ (.encaps k j ek))
    (n : Numbers) (Qr R : ℕ) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) (keys) : (client R₀ C n Qr R A keys).Calls o (F.ψ 0 + F.start Γ * R₀) := by
  rw [client_eq, aside]
  refine (serve₁ (o := lifted o) ?_ (fun y T => ?_) _).map
  · refine (play_owes (o := lifted o) pays (fun _ => Prog.Calls.call_zero rfl _)
      (fun _ => byService_calls hv i (fun _ h => (hs _ _ h).2) (fun _ h => (hd _ _ h).2) fun _ _ _ h => (he _ _ _ _ h).2)
      (fun l e _ => byService_calls (κ := fun _ => false) hv l (fun _ h => (e (hs _ _ h).1).elim) (fun _ h => (e (hd _ _ h).1).elim)
        fun _ _ k h => (e (he _ _ _ k h).1).elim) _ _ _ fun x => via₀ (fun y => ?_) _).calls.bind_le (b := 0) ?_ le_rfl
    · cases y <;> exact Prog.Calls.call_zero rfl _
    · rintro ⟨⟨x, sigs, M, σ⟩, g⟩
      refine bind₀ (Prog.Calls.call_zero rfl _) fun _ => bind₀ (Prog.Calls.call_zero rfl _) fun _ => bind₀ (each₀ fun l => checkBy₀ hv ..) fun _ =>
        bind₀ ?_ fun _ => trivial
      exact Prog.Calls.accepts (k := 0) (fun _ => Prog.Calls.call_zero rfl _) ..
  · rcases y with y | y
    · exact (Prog.Calls.call _).map
    · simp only [keeps]; split
      exacts [trivial, (Prog.Calls.sample _ _).map]
theorem client_once (Γ : Setting) (π : Primitives) (D : Draws Γ.Δ Γ.R) (test C n Qr R R₀) (A : Adversary (scheme₅ π D test) _) : Once (client R₀ C n Qr R A) := by
  rintro keys ⟨k, i, l⟩
  have := client_calls (C := C) (o := isLink (k, i, l)) (fun _ _ _ => rfl) (fun | .encaps k' l' _ => k' = k ∧ l' = l | _ => false)
    ⟨0, 0, 0, fun k' => if k' ≤ k then 1 else 0, 0⟩ i (fun keys => ⟨fun _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, fun k' => ?_⟩)
    (by simp [isLink]) (by simp [isLink]) (by simp +contextual [isLink]) n Qr R A keys
  · simpa [Fee.start] using this.law
  · by_cases e : k' = k
    · simp [e, Bool.toNat, cond_eq_ite]
    · simp only [e, false_and, decide_false, Bool.toNat_false, sum_const_zero]; split_ifs <;> omega

/-- The service makes the calls of the two secret keys and no others. -/
theorem serving_calls {Q : Type} {R : Q → Type} {o' : Q → Bool} (logs S : Prop) (z : Stock Γ π R₀) {signer opener}
    (hs : ∀ j m, (signer j m).Calls o' (o (.sign j m)).toNat) (ho : ∀ l t, (opener l t).Calls o' (o (.decaps l t)).toNat) (x b) :
    (serving (Q := Q) (R := R) C logs S z signer opener x b).Calls o' (o x).toNat := by
  cases x with
  | sign j m => exact .ite (.pure _ _) (hs j m).map
  | decaps l t => exact .ite (.pure _ _) (.map (elim₀ (ho l t) fun _ => .pure _ _))
  | _ => exact .pure _ _
theorem solverCalls : SolverCalls := by
  intro Γ π _ D test C n Qr R R₀ A B
  refine ⟨fun i vk => Prog.Calls.law (bind₀ (closed₀ _) fun z₀ => ?_), fun y x => Prog.Calls.law (bind₀ (closed₀ _) fun z₀ => bind₀ (closed₀ _) fun _ => .map ?_)⟩
  · have h (keys) := client_calls (C := C) (R₀ := R₀) (o := fun | .sign l _ => l = i | _ => false) (fun _ _ _ => rfl) (fun | .sign _ => true | _ => false)
      ⟨1, 0, 0, fun _ => 0, 0⟩ i (fun keys => ⟨fun _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, by simp⟩)
      (by simp) (by simp) (by simp) n Qr R A keys
    refine (serve₁ (h _) (fun x s => .map (serving_calls (o := fun | .sign l _ => l = i | _ => false) _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _)) _).bind_le (b := 0) (fun _ => trivial)
      (by simp [Fee.start])
    split
    · exact closed₀ _
    next e => exact .ite (.pure _ _) ((Prog.Calls.call_one _).mono (by simp [not_not.1 e]))
  · have h (keys) := client_calls (C := C) (R₀ := R₀) (o := fun | .decaps l _ => l = y.2.2 | _ => false) (fun _ _ _ => rfl)
      (fun | .decaps _ => true | _ => false) ⟨0, 1, 0, fun _ => 0, 0⟩ y.2.2 (fun keys => ⟨fun _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, by simp⟩)
      (by simp) (by simp) (by simp) n Qr R A keys
    refine (serve₁ (h _) (fun x s => serving_calls (o := fun | .decaps l _ => l = y.2.2 | _ => false) _ _ _ (fun j m => closed₀ _) (fun j c => ?_) x _) _).mono
      (by simp [Fee.start])
    split
    next e => exact .map ((Prog.Calls.call_one _).mono (by simp [e]))
    · exact .pure _ _

theorem allNames : AllNames := by
  intro Γ π D test C n Qr R R₀ A hC
  obtain ⟨i, hi⟩ : ∃ i, i ∉ C := by simpa [eq_univ_iff_forall] using hC
  have none' {Q β : Type} {R : Q → Type} (p : Prog Q R β) : p.Calls (fun _ => false) 0 := Prog.Calls.none p 0
  have L := (play_owes (i := i) (C := C) (R₀ := R₀) (o := fun _ => false) (κ := fun _ => false) (F := ⟨0, 0, 1, fun _ => 0, 0⟩)
    (fun _ => ⟨fun _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, by simp⟩) (fun _ => none' _) (fun _ _ => none' _) (fun _ _ _ _ => none' _) n.Qa n.Qs Qr
    (A := A) fun x => (none' _).of_le (by rintro (_ | _ | _ | _) h <;> exact h)).leaves
  let p := (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).play C A >>= fun r =>
    (·, #(numbered r.2.log) ≤ R) <$> forgedOn (fun _ vk m s => pure (π.checks vk m s)) R₀ r.1 r.2
  have e₁ : (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).game C (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R) A = (fun x => x.1 ∧ x.2) <$> p := by
    simp only [Model.game, p, map_bind, Functor.map_map]
    refine bind_congr_leaves L ?_
    rintro ⟨⟨x, sigs, M, σ⟩, g⟩ ⟨m, l, c, h⟩
    have : #(numbered g.log) ≤ R₀ := (numbered_le i _ fun b => hi (c b)).trans (by simp [Fee.start] at l h; exact h.trans l)
    simp only [forgedOn, map_bind, map_pure, this, true_and, and_assoc, and_comm (a := #(numbered g.log) ≤ R)]
  have e₂ : (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).game C (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R₀) A = (fun x => x.1) <$> p := by
    simp only [Model.game, p, map_bind, Functor.map_map, id_map']
  rw [generated, generated, e₁, e₂]
  exact Env.pr_mono_map _ p fun _ _ h => h.1

end Glaze.Game.Generated.Serves
