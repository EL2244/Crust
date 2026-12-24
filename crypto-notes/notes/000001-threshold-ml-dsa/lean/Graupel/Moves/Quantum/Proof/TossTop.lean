import Graupel.Moves.Quantum.Proof.TossExit
/-! # Across resharing with calls in superposition: the coin of a list is fresh -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge Proof.Up
open Graupel.Falls.Wide.Steady (Tossed calls_own)
open Graupel.Falls.Wide.Steady.Exit (Box boxAt bad_stays)
variable {E : Evaluator} (L : Line) (S : Source) (F : Primitives E) (rel : Bool) (B : Asker L S E)
namespace Coins
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def part : Up.Part (realPads L S F rel) ((tossing L S F rel).comp (Toss.Steady.ideal coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad .. | .place _ | .deal _ => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
/-- The game with fresh coins. -/
theorem claimed : (Toss.Steady.ideal coins).chance ((tossing L S F rel).run B) ≤ (realPads L S F rel).chance B := by
  have : ∀ z, Countable (((tossing L S F rel).comp (Toss.Steady.ideal coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  rw [← chance_comp]
  refine Up.compare' (.self _) (part L S F rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  let gL (z : Table' L) : z.Ans := g (.inl z); let gR : (z : Table' L) → z.Ans := (part L S F rel).pull g
  let M := boxAt fun z => g (.inr z)
  have same (z : Table' L) (a : ∀ p, z ≠ .coin p) (c : ∀ p, z ≠ .fresh p) : gR z = gL z := by
    cases z <;> first | rfl | exact absurd rfl (a _) | exact absurd rfl (c _)
  have keeps {γ : Type} (p : Prog _ (Two Tossed Table'.Ans) γ) {t : Box} (d : t.bad) : ∀ r ∈ (lawWith (beside gL M.host) p t).support, r.2.bad :=
    lawWith_inv (Inv := fun t : Box => t.bad) (fun y t d r u => by
      rcases y with x | z
      · exact bad_stays x t d r u
      · cases (PMF.mem_support_pure_iff ..).1 u; exact d) p d
  refine vault_worth S rel M bottom gL gR rfl rfl
    (Rel := fun _ κ _ m s s' w => Named (setting F κ) m ∧ Calm (setting F κ) m s s' w.1) (Lost := fun m _ t => m.bad ∨ t.bad)
    ⟨fun _ _ _ _ _ _ _ _ _ _ r => r, fun _ _ _ _ _ z => cells same (.top z), fun _ _ _ _ _ z => cells same (.deal z), ?_, ?_,
      fun _ _ _ _ _ _ _ _ r => r, fun _ _ _ _ _ _ _ _ _ r => r, fun o _ κ _ m s s' w r => indB_le ?_⟩
    ⟨fun κ x m s t d r u => d.imp (step_keeps (lawWith_leaves (steady_step _ _ _ x m s) t r u)).2 fun c => keeps _ c r u,
      fun _ _ _ _ d r u => d.imp_right fun c => keeps _ c r u, fun _ _ _ _ d r u => d.imp_right fun c => keeps _ c r u,
      fun _ _ _ _ d => d, fun o m s t d => ?_⟩
    (I := fun w => w.1 = ⟨0, [], [], false⟩) (fun z => cells same (.top z)) ?_ rfl B
  · rintro x k b κ ρ m s s' ⟨t, _⟩ - d ⟨G, r⟩
    exact Judge.mono _ (step same (fun _ => rfl) (fun _ => rfl) x G (fun c => d (.inl c)) r fun c => d (.inr c)) fun _ _ _ e => .inr e
  · intro y r _ κ _ m s s' w _ e
    obtain ⟨_, e'⟩ := stored_held m y r.1
    rw [e']; exact e
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.2.1.1, ← r.2.2.1]; tauto
  · rcases d with d | d <;> simp [M, indB, Memory.Clean, d]
  · rintro ⟨_, _⟩ κ a rfl
    exact ⟨⟨nofun, nofun, fun _ => nofun⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨rfl, nofun⟩⟩
theorem profile : (tossing L S F rel).Profile (steady S) Toss.Steady.Call.isLook (max · 2) :=
  vault_profile S F rel (fun κ => light _ κ) fun _ _ => weigh_side _ (le_max_of_le_right one_le_two)
theorem own {m : ℕ} (h : Sends (steady S) B m) {c : Toss.Steady.Call coins → Bool} (l : ∀ x, c x → x.isLook ∨ x.reads) :
    (tossing L S F rel).Own (steady S) (onBelow c) B (2 * m) := by
  have := vault_own S F rel (ν := Table'.law) (w := price) (c := onBelow c) (up := fun z => table (.top z)) (cell := fun z => table (.deal z))
    (s₀ := (Waiting.start (fun _ => .start, fun _ => none) fun _ => [] : Left E L))
    (ok := fun s => ¬ s.seals.clash ∧ ∀ c, ¬ (s.pads.1 c).bad) (code := fun P κ => waiting P κ (padAt P) boxed)
    (extra := fun P => extraL P) (p := 2) (marks l) ⟨0, 1, 1, 0, 0, 0, 1⟩
    (Owes fun _ => none) (fun _ _ _ z k u r => ⟨Nat.zero_le _, fun a => ⟨a, rfl, r⟩⟩) (fun _ _ _ z k u r => ⟨Nat.zero_le _, fun a => ⟨a, rfl, r⟩⟩)
    (fun κ => owed _ κ) (fun _ => owed_before _) (fun _ => owed_after _) le_rfl (fun k => ⟨(Nat.zero_add k).le, nofun⟩) h
  rw [show 11 * (⟨0, 1, 1, 0, 0, 0, 1⟩ : Rates).u + 2 * m = 2 * m from Nat.zero_add _] at this; exact this
end Coins
theorem tosses : Tosses := fun L S E F rel B _ v m pos gains sends => by
  have pr := Coins.profile L S F rel
  have κ : Up.Keys engine := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have passed := (passes _ _ _ _ _ _ _ _ (tossing L S F rel) _ _ _ pr).1
    ⟨.inl (false, κ, (.start, .start 0 0), .start, .start (fun _ => .start, fun _ => none) fun _ => [])⟩ B v (2 * m)
    (Coins.own L S F rel B sends fun _ => .inl) gains
  have near := Toss.Steady.bound coins _ (v.under (max · 2) (2 * m)) (2 * m) (fun _ _ _ _ h => pos _ _ _ _ h) passed
    (calls_own pr (by rintro (_ | _ | _ | _ | _) h <;> first | rfl | cases h) (Coins.own L S F rel B sends fun _ => .inr) ())
  simp only [Gains.under, show max 1 2 = 2 from rfl, show 2 * m + 1 * (2 * m) = 4 * m by omega] at near
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (Coins.claimed L S F rel B) _) le_rfl near
end Graupel.Reshare.Moves.Wide.Steady
