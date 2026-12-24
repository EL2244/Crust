import Common.Channels.Quantum.Proof.Chain
import Common.Channels.Quantum.Proof.NamedCounts
/-! # What one move costs in the game around the channels, and in the parties' code over a world -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-! ## The game around the channels -/
/-- A step costs `s` and a call of `G` costs `g`. -/
def moveCost (s g : ℕ) : Move (Real P Γ) → ℕ
  | .step .. => s
  | .ideal _ (.inr (.G ..)) => g
  | _ => 0
theorem outer_spent {c : O ⊕ Core Γ → ℕ} (c0 : ∀ x, c (.inl x) = 0) {h k g b : ℕ} (ch : ∀ i e, c (.inr (.hear i e)) ≤ h)
    (ce : ∀ i n x, c (.inr (.emit i n x)) ≤ k) (cg : ∀ a y, c (.inr (.prim a y)) ≤ g * (isG y).toNat)
    (acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) (bad) (M : Model P.onBoard) (x s) :
    (outer bad M x s).Spent c (moveCost (h + k * b) g x) := by
  rcases x with x | ⟨i, m, x⟩ | i | ⟨a, x | x⟩
  · exact ⟨(c0 x).le, fun _ => trivial⟩
  · rw [outer]
    split_ifs
    · intro u
      refine ⟨(ch _ _).trans (Nat.le_add_right _ _), fun ok => ?_⟩
      refine spent_mono (m := 0 + k * b) ?_ (Nat.le_sub_of_add_le
        (by rw [Nat.zero_add, Nat.add_comm]; exact Nat.add_le_add_right (ch _ _) _))
      show Prog.Spent c (Prog.bind (Prog.serve _ _ _) _) _
      refine spent_bind_leaves (inner_free c0 _ i ok _ _ _) (inner_length _ i ok _ (acts _ _ _ _ _) _) fun r l => ?_
      refine spent_mono (m := k * r.2.1.length + 0) (spent_bind (emits_spent ce i m r.2.1) fun _ => trivial) ?_
      exact Nat.mul_le_mul_left k (by simpa using l)
    · trivial
  · trivial
  · rw [outer]
    split_ifs
    · exact spent_free (lift_free c0 _) fun _ => trivial
    · trivial
  · rw [outer]
    split_ifs
    · exact ⟨(cg a x).trans (by cases x <;> simp [isG, moveCost]), fun _ => trivial⟩
    · trivial
theorem hears_holds : Hears := fun τ _ O α RO ρ P Γ M C win A n b W => by
  refine calls_of_spent (spent_free (lift_free (fun _ => rfl) _) fun r => spent_mono (m := 1 * n + 0 * 0 + 0) (spent_bind
    (spent_serve_two (fun x s => ?_) (W.1 _) (.none _ 0) _) fun _ => lift_free (fun _ => rfl) _) (by simp))
  refine spent_mono (outer_spent (fun _ => rfl) (h := 1) (k := 0) (g := 0) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ => Nat.zero_le _) W.2 _ M x s) ?_
  rcases x with x | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> simp [moveCost]
/-- A host that pays `t` marked calls for each unit of weight. -/
theorem calls_serve_spent {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {c : Q → ℕ} {t : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o (t * c x)) {p : Prog Q R β} {m : ℕ} (hp : p.Spent c m) (s : σ) :
    (p.serve h s).Calls o (t * m) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact (hh x s).bind_le (fun r => ih r.1 (hp.2 _) r.2) (by rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1])

/-! ## The parties' code over a world -/
variable {Q κ : Type} {R : Q → Type} {m : Meets Γ Q R κ} {o : Q → Bool} {t : ℕ}
/-- Each answer of the world makes at most `t` marked calls. -/
structure Meets.Costs (m : Meets Γ Q R κ) (o : Q → Bool) (t : ℕ) : Prop where
  get : ∀ k x, (m.get k x).Calls o t
  commit : ∀ a i k, (m.commit a i k).Calls o t
  release : ∀ a i r k, (m.release a i r k).Calls o t
/-- Only a commitment calls `G`. -/
theorem emit_free (i n e) (l : Γ.Local) (x) (hx : ∀ a δ, x ≠ .commit a δ) : (Suite.emit i n e l x).Calls isG 0 := by
  cases x <;> simp only [Suite.emit]
  · split_ifs
    exacts [(zeroShare_free ..).map, trivial]
  · exact absurd rfl (hx _ _)
  · split
    exacts [(tagsTo_free ..).map, trivial]
  · split_ifs
    exacts [(tagsTo_free ..).map, trivial]
  · trivial
variable (h : m.Costs o t) (bad : τ.Id → Prop)
include h
theorem wrun_calls (c) {p : Γ.Code β} {k : ℕ} (hp : p.Calls isG k) (s : WSt Γ κ) : (s.run m bad c p).Calls o (t * k) := by
  refine .serve (fun y s => ?_) hp s
  cases y <;> simp only [wserve]
  · split
    · split_ifs
      exacts [trivial, trivial, (lookup_free ..).map]
    · trivial
  · exact (h.get ..).map.mono (mul_one t).ge
  · trivial
theorem wemit_calls (i n e) (s : WSt Γ κ) (x) : (s.emit m bad i n e x).Calls o t := by
  have free {γ : Type} {p : Γ.Code γ} (hp : p.Calls isG 0) (s : WSt Γ κ) : (s.run m bad i p).Calls o 0 := wrun_calls h bad _ hp s
  cases x <;> simp only [WSt.emit]
  · exact (free (emit_free _ _ _ _ _ (by simp)) _).map.mono (Nat.zero_le _)
  · split_ifs
    exacts [(free (zeroShare_free ..) _).bind_le (fun _ => (h.commit ..).bind_le (fun _ => (free (tagsTo_free ..) _).bind_le
      (fun _ => .pure _ 0) le_rfl) le_rfl) (Nat.zero_add _).le, trivial]
  · split
    exacts [(h.release ..).bind_le (fun _ => (free (emit_free _ _ _ _ _ (by simp)) _).bind_le (fun _ => .pure _ 0) le_rfl) le_rfl,
      trivial]
  · exact (free (emit_free _ _ _ _ _ (by simp)) _).map.mono (Nat.zero_le _)
  · exact (free (emit_free _ _ _ _ _ (by simp)) _).map.mono (Nat.zero_le _)
theorem inner_calls (y : O ⊕ Core Γ) (s : WSt Γ κ) : (inner (RO := RO) m bad y s).Calls (onBelow o) (t * weight y) := by
  have up {γ : Type} {p : Prog Q R γ} {k : ℕ} (hp : p.Calls o k) :
      (p.via fun q => (.ask (.inl q) .ret : Prog (Q ⊕ O) (Two R RO) _)).Calls (onBelow o) k :=
    one_mul k ▸ Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) hp
  rcases y with y | _ | _ | ⟨c, y⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  all_goals
    refine up ?_
    simp only [coreW]
    split_ifs
  exacts [trivial, (wrun_calls h bad _ (hear_calls ..) s).map, trivial, (wemit_calls h bad ..).mono (mul_one t).ge,
    wrun_calls h bad _ (by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) s, trivial]
end Common.Channels.Quantum
