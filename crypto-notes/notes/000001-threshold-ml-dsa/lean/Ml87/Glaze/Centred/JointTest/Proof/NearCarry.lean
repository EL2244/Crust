import Ml87.Glaze.JointTest.Proof.NearTools
import Ml87.Glaze.Centred.JointTest.Proof.Routing
-- A copy of `Glaze.Centred.JointTest.Proof.NearCarry` at the constants of ML-DSA-87.
/-! # Calls and states of a design, carried to the same design with another tilted draw -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly Function Classical
open Finset hiding image
namespace Test
variable {T : Test} (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ))
variable (T) in
/-- The same design with another tilted draw. -/
abbrev retilt : Test := { T with tilted := t }
def Act.over : T.Act → (T.retilt t).Act
  | .start A => .start A | .toss e => .toss e | .draw i tw => .draw i tw | .last i tw msg shift => .last i tw msg shift
  | .score i c => .score i c | .release π => .release π
def Act.under (F : Type → Type) : (x : T.Act) → F (x.over t).Reply → F x.Reply
  | .start _, r | .toss _, r | .draw .., r | .last .., r | .score .., r | .release _, r => r
def Seen.over (z : T.Seen) : (T.retilt t).Seen := ⟨z.team, z.tossed, z.images, z.closed, z.scored, z.shown, z.released⟩
def Slot.over (z : T.Slot) : (T.retilt t).Slot := ⟨z.toSeen.over t, z.drawn, z.scores, z.plain⟩
def Plan.over (z : T.Plan) : (T.retilt t).Plan := ⟨z.toSeen.over t, z.ahead, z.sum⟩
/-- Each call goes to the other game. -/
def carry : (x : Bytes ⊕ T.Call) →
    Prog (Bytes ⊕ (T.retilt t).Call) (Two (fun _ => Out) (T.retilt t).Reply) (Two (fun _ => Out) T.Reply x)
  | .inl x => call (R := Two (fun _ => Out) (T.retilt t).Reply) (.inl x)
  | .inr (.inl u) => call (R := Two (fun _ => Out) (T.retilt t).Reply) (.inr (.inl u))
  | .inr (.inr (a, x)) => x.under t id <$> call (R := Two (fun _ => Out) (T.retilt t).Reply) (.inr (.inr (a, x.over t)))
def Player.over {α : Type} (A : T.Player α) : (T.retilt t).Player α := fun o => (A o).via (carry t)
end Test
namespace Proof
open Test
variable {T : Test} (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ))
theorem calls_over {α : Type} {A : T.Player α} {q m : ℕ} (h : A.Calls q m) : (A.over t).Calls q m := by
  have key (o : Bytes ⊕ T.Call → Bool) (o' : Bytes ⊕ (T.retilt t).Call → Bool) (e1 : ∀ x, o' (.inl x) = o (.inl x))
      (e2 : ∀ x y, o' (.inr x) = o (.inr y)) (p : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) α) :
      ∀ n, Law.Calls o p n → Law.Calls o' (p.via (carry t)) n := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw l k ih => exact fun n c b hb => ih b n (c b hb)
    | ask x k ih =>
      intro n c
      rcases x with x | u | ⟨a, x⟩
      · exact ⟨(e1 x).symm ▸ c.1, fun r => ih r _ ((e1 x).symm ▸ c.2 r)⟩
      · exact ⟨(e2 _ (.inl u)).symm ▸ c.1, fun r => ih r _ ((e2 _ (.inl u)).symm ▸ c.2 r)⟩
      · exact ⟨(e2 _ (.inr (a, x))).symm ▸ c.1, fun r => ih _ _ ((e2 _ (.inr (a, x))).symm ▸ c.2 _)⟩
  exact fun o => ⟨key _ _ (fun _ => rfl) (fun _ _ => rfl) _ _ (h o).1, key _ _ (fun _ => rfl) (fun _ _ => rfl) _ _ (h o).2⟩
theorem allows_over (z : T.Seen) (x : T.Act) : (z.over t).Allows (x.over t) ↔ z.Allows x := by cases x <;> exact Iff.rfl
theorem isRelease_over (x : T.Act) : (x.over t).isRelease = x.isRelease := by cases x <;> rfl

variable {σ σ' Q : Type} {R : Q → Type} {F : Type → Type} (N : Counts)
/-- The states of all attempts, carried one by one. -/
def carried (f : σ → σ') (s : (ℕ → Option σ) × ℕ) : (ℕ → Option σ') × ℕ := (fun a => (s.1 a).map f, s.2)
/-- Only numbers below the cap hold attempts. -/
def Low (s : ℕ → Option σ) : Prop := ∀ a, N.a ≤ a → s a = none
/-- The potential of all attempts. -/
def owing (Φ : Option σ → ℝ) (s : ℕ → Option σ) : ℝ := ∑ a ∈ range N.a, Φ (s a)
variable {N}
theorem owing_update (Φ : Option σ → ℝ) {s : ℕ → Option σ} {a : ℕ} (ha : a < N.a) (z) :
    owing N Φ (update s a z) + Φ (s a) = owing N Φ s + Φ z := by
  have m := mem_range.2 ha
  rw [owing, owing, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m, update_self,
    sum_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_erase hb)]]
  ring
theorem low_update {s : ℕ → Option σ} (h : Low N s) {a : ℕ} (ha : a < N.a) (z) : Low N (update s a z) :=
  fun b hb => by rw [update_of_ne (by omega)]; exact h b hb
theorem carried_update (f : σ → σ') (s : ℕ → Option σ) (a : ℕ) (z : Option σ) :
    (fun b => (update s a z b).map f) = update (fun b => (s b).map f) a (z.map f) := by
  funext b
  by_cases e : b = a
  · rw [e, update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]
/-- One call through the dispatch of both games. -/
theorem route_over (f : σ → σ') (Φ : Option σ → ℝ) {seen : σ → T.Seen} {seen' : σ' → (T.retilt t).Seen}
    (hs : ∀ z, seen' (f z) = (seen z).over t) {new : T.Team → σ} {new' : T.Team → σ'} (hn : ∀ A, new' A = f (new A))
    (hΦ : ∀ A, Φ (some (new A)) ≤ Φ none) {no : (x : T.Act) → F x.Reply} {no' : (x : (T.retilt t).Act) → F x.Reply}
    (ho : ∀ x : T.Act, x.under t F (no' (x.over t)) = no x) {run : (x : T.Act) → σ → Prog Q R (F x.Reply × σ)}
    {run' : (x : (T.retilt t).Act) → σ' → Prog Q R (F x.Reply × σ')}
    (hr : ∀ x z, (seen z).Allows x → ∃ δ, Within δ ((fun r => (r.1, f r.2)) <$> run x z)
      ((fun r => (x.under t F r.1, r.2)) <$> run' (x.over t) (f z)) ∧ Leaves (fun r => δ + Φ (some r.2) ≤ Φ (some z)) (run x z))
    (a : ℕ) (x : T.Act) (s : (ℕ → Option σ) × ℕ) (low : Low N s.1) :
    ∃ δ, Within δ ((fun r => (r.1, carried f r.2)) <$> T.route N seen new no run a x s)
      ((fun r => (x.under t F r.1, r.2)) <$> (T.retilt t).route N seen' new' no' run' a (x.over t) (carried f s)) ∧
      Leaves (fun r => Low N r.2.1 ∧ δ + owing N Φ r.2.1 ≤ owing N Φ s.1) (T.route N seen new no run a x s) := by
  cases e : s.1 a with
  | none =>
    have e' : (carried f s).1 a = none := by simp only [carried, e, Option.map_none]
    rw [route_none e, route_none e', map_pure, map_pure, ho]
    refine ⟨0, .of_eq ?_, ?_⟩
    · split_ifs
      · simp only [carried, carried_update]
        cases x <;> simp only [Act.over, hn, Option.map_some, Option.map_none]
      · rfl
    · show Low N _ ∧ 0 + owing N Φ _ ≤ _
      split_ifs with l
      · refine ⟨low_update low l _, ?_⟩
        cases x
        case start A => have := owing_update Φ (s := s.1) l (some (new A)); rw [e] at this; linarith [hΦ A]
        all_goals have := owing_update Φ (s := s.1) l none; rw [e] at this; linarith
      · exact ⟨low, (zero_add _).le⟩
  | some z =>
    have e' : (carried f s).1 a = some (f z) := by simp only [carried, e, Option.map_some]
    have l : a < N.a := not_le.1 fun l => by rw [low a l] at e; cases e
    rw [route_some e, route_some e', hs, isRelease_over]
    by_cases c : (seen z).Allows x ∧ (x.isRelease → s.2 < N.s)
    · rw [if_pos c, if_pos ⟨(allows_over t _ _).2 c.1, c.2⟩]
      obtain ⟨δ, w, lv⟩ := hr x z c.1
      refine ⟨δ, ?_, leaves_seq lv fun r h => ⟨low_update low l _, ?_⟩⟩
      · have := w.map fun r => (r.1, update (carried f s).1 a (some r.2), s.2 + x.isRelease.toNat)
        simp only [Functor.map_map] at this ⊢
        simpa only [carried, carried_update, Option.map_some] using this
      · have := owing_update Φ (s := s.1) l (some r.2)
        rw [e] at this
        show δ + owing N Φ (update s.1 a (some r.2)) ≤ _
        linarith
    · rw [if_neg c, if_neg fun d => c ⟨(allows_over t _ _).1 d.1, d.2⟩, map_pure, map_pure, ho]
      exact ⟨0, .refl _, low, (zero_add _).le⟩

/-! ## The real game reads no tilted draw -/
theorem act_over (κ : T.Known) (k : Key) (x : T.Act) (z : T.Slot) : (fun r => (r.1, r.2.over t)) <$> T.act κ k x z =
    (fun r => (x.under t id r.1, r.2)) <$> (T.retilt t).act κ k (x.over t) (z.over t) := by
  cases x with
  | last i tw msg shift =>
    simp only [act, Act.over]
    refine map_seq_eq _ fun r => ?_
    rcases r with _ | ⟨o, d⟩
    · rfl
    · exact map_seq_eq _ fun _ => rfl
  | score i c =>
    rcases e : z.drawn i with _ | d
    · simp only [act, Act.over, Slot.over, e]; rfl
    · simp only [act, Act.over, Slot.over, e]
      exact map_seq_eq _ fun n => map_ite_eq .rfl rfl rfl
  | _ => rfl
theorem forgery_over (N : Counts) (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) :
    T.forgery N deal A ≤ (T.retilt t).forgery N deal (A.over t) := by
  have run (κ : T.Known) (k : Key) (C : Caps) := within_serve (H := hostAll (T.signer κ (T.seen κ) N (pure k)) C k)
    (H' := fun x s => (carry t x).serve (hostAll ((T.retilt t).signer κ (T.seen κ) N (pure k)) C k) s)
    (fun s => (carried (Slot.over t) s.1, s.2)) (fun s => Low N s.1.1) (fun s => owing N (fun _ => 0) s.1.1)
    (fun s => by simp [owing]) (fun x s low => by
      rcases x with x | u | ⟨a, x⟩
      · refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun _ _ => ⟨low, (zero_add _).le⟩⟩
        rw [carry, serve_call]; rfl
      · exact ⟨0, .refl _, low, (zero_add _).le⟩
      · obtain ⟨δ, w, l⟩ := route_over (F := id) t (Slot.over t) (fun _ => 0) (seen := (·.toSeen)) (seen' := (·.toSeen)) (fun _ => rfl)
          (new := fun A => { team := A }) (new' := fun A => { team := A }) (fun _ => rfl) (fun _ => le_rfl)
          (no := Act.refuse) (no' := Act.refuse) (fun x => by cases x <;> rfl) (run := T.act κ k) (run' := (T.retilt t).act κ k)
          (fun x z _ => ⟨0, .of_eq (act_over t κ k x z), leaves_seq (leaves_all _) (f := pure) (fun _ _ => (add_zero _).le) |>
            fun h => by rwa [bind_pure] at h⟩) a x s.1 low
        refine ⟨δ, ?_, leaves_seq (leaves_served l _ _) fun r h => h⟩
        have := (w.serve (answerAll C k.pub.pk) s.2).map fun r => (r.1.1, r.1.2, r.2)
        rw [carry, serve_map, serve_call]
        simp only [serve_map, hostAll, Functor.map_map] at this ⊢
        exact this) (A (T.seen κ)) ((fun _ => none, 0), []) fun _ _ => rfl
  unfold forgery
  refine (Within.pr (δ := 0) ?_).1.trans (add_zero _).le
  simp only [play, bind_assoc, pure_bind]
  refine .draw _ fun a => .draw _ fun d => ?_
  have := (run d.1 (a, d.2) ⟨N.a, 64, 0⟩).before fun r => do
    pure ((← accepts (call : Bytes → P Out) 75 (Key.pub (a, d.2)).pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.2)
  rw [bind_map_left, ← serve_via] at this
  exact this.mono (by simp [owing])
end Proof
end JointTest
