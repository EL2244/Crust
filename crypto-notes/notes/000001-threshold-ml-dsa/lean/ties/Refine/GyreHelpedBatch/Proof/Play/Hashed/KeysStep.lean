import Refine.GyreHelpedBatch.Proof.Play.Hashed.KeysTame
/-! # The spots that a request may use -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Guess
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α : Type} {X : Option Inp} {ρ : Option (Run c.p)}

/-- An input under the key of honest parties is read only at `X`, and hidden spots belong to the run `ρ`. -/
def Allows (X : Option Inp) (ρ : Option (Run c.p)) : Spot c → Prop
  | .dig z | .mac z | .back z => ¬ Shaped c z ∨ X = some z
  | .front _ => True
  | .hid r _ => ρ = some r
def barred (X : Option Inp) (ρ : Option (Run c.p)) : Call c → Bool
  | .inl _ => false
  | .inr (.inl z) => decide (¬ (¬ Shaped c z.inp ∨ X = some z.inp))
  | .inr (.inr x) => decide (ρ ≠ some x.1)
theorem plain_label {l : String} {p} (h : label l ∉ ["deal", "echo", "nonce", "hand-off", "mac", "pad", "draw", "signer-nonce"].map label) :
    ¬ Shaped c (label l, p) := by
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rintro ⟨x, hx, -⟩
  simp [pairOf, h] at hx
theorem num_helper (a : Fin c.M) : number (le 4 a.val) = a := by rw [number_le, Nat.mod_eq_of_lt (by have := helper_lt a; omega)]
theorem num_holder (a : Fin c.N) : number (le 4 a.val) = a := by
  rw [number_le, Nat.mod_eq_of_lt (by have := a.2; have := c.valid.1.2.2; omega)]
theorem shaped_deal {s r x} {a b : Fin c.M} (h : Shaped c (label "deal", [s, r, x, le 4 a, le 4 b])) : a ∉ c.Ch ∧ b ∉ c.Ch := by
  obtain ⟨y, hy, h⟩ := h
  simp [pairOf, num_helper] at hy
  subst hy; exact h
theorem shaped_echo {s r x d} {a b : Fin c.M} (h : Shaped c (label "echo", [s, r, le 4 a, le 4 b, x, d])) : a ∉ c.Ch ∧ b ∉ c.Ch := by
  obtain ⟨y, hy, h⟩ := h
  simp [pairOf, num_helper, show label "echo" ≠ label "deal" by decide] at hy
  subst hy; exact h
theorem shaped_hand {l s more} {a : Fin c.M} {j : Fin c.N} (hl : l = label "hand-off" ∨ l = label "mac")
    (h : Shaped c (l, s :: le 4 a :: le 4 j :: more)) : a ∉ c.Ch ∧ j ∉ c.Cs := by
  obtain ⟨y, hy, h⟩ := h
  have n : l ≠ label "deal" ∧ l ≠ label "echo" ∧ l ≠ label "nonce" := by rcases hl with rfl | rfl <;> decide
  simp [pairOf, num_helper, num_holder, n, hl] at hy
  subst hy; exact h
theorem shaped_pad {s d} {a b : Fin c.N} (h : Shaped c (padInp s a b d)) : a ∉ c.Cs ∧ b ∉ c.Cs := by
  obtain ⟨y, hy, h⟩ := h
  have n : label "pad" ≠ label "deal" ∧ label "pad" ≠ label "echo" ∧ label "pad" ≠ label "nonce" ∧ label "pad" ≠ label "hand-off" ∧
    label "pad" ≠ label "mac" := by decide
  simp only [pairOf, padInp, n, List.getD_cons_succ, List.getD_cons_zero, num_holder, Fin.is_lt, _root_.dite_true, if_false, if_true, or_self,
    Option.bind_some, Option.map_some, Option.mem_def, Option.some.injEq] at hy
  subst hy
  rcases le_total a b with t | t
  · simpa [min_eq_left t, max_eq_right t, Role.Bad] using h
  · simpa [min_eq_right t, max_eq_left t, Role.Bad, and_comm] using h

/-! ## The reduction's calls -/
abbrev Free' (X : Option Inp) (ρ : Option (Run c.p)) (p : Steps c α) : Prop := p.Calls (barred X ρ) 0
theorem Free'.bind {β} {p : Steps c α} {f : α → Steps c β} (h : Free' X ρ p) (hf : ∀ a, Free' X ρ (f a)) : Free' X ρ (p >>= f) :=
  Prog.Calls.bind h hf
theorem free_play (mv : Move c.p lock) : Free' X ρ (play mv) := .call_zero rfl 0
theorem free_moves (p : Moves c α) : Free' X ρ (moves p) :=
  Prog.Calls.via (k := 1) (o := fun _ => false) (fun mv => free_play mv) (Prog.Calls.none p 0)
theorem free_look {z : Point} (h : ¬ Shaped c z.inp ∨ X = some z.inp) : Free' X ρ (look z) :=
  .call_zero (o := barred X ρ) (x := .inr (.inl z)) (by simp only [barred, h, not_true_eq_false, decide_false]) 0
theorem free_keep {r : Run c.p} (z) : Free' X (some r) (keep r z) :=
  .call_zero (o := barred X (some r)) (x := .inr (.inr (r, z))) (by simp [barred]) 0
theorem free_fetch {r : Run c.p} {l : List (Point × Bool)} (h : ∀ x ∈ l, x.2 = false → ¬ Shaped c x.1.inp) : Free' X (some r) (fetch r l) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨z, b⟩ := x
    refine Free'.bind ?_ fun _ => (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).map
    cases b
    · exact free_look (.inl (h _ List.mem_cons_self rfl))
    · exact free_keep z
theorem free_hashed (k : Notes c) {z} (h : ¬ Shaped c z ∨ X = some z) : Free' X ρ (hashed k z) := (free_look (z := .dig z) h).bind fun _ => trivial
variable (key : Keys c) (n : ℕ) (e : Entry c) (k : Notes c)
theorem bought_open : ∀ x ∈ bought key e, x.2 = false → ¬ Shaped c x.1.inp := by
  intro x hx _ s
  simp only [bought, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hx
  obtain ⟨t, -, u, -, b, ⟨-, hb⟩, y, rfl | rfl, rfl⟩ := hx
  exacts [(shaped_deal s).2 hb, (shaped_deal s).1 hb]
theorem echo_open (σ out) (l : List (Fin c.M)) : ∀ x ∈ l.map (echoAt key e σ out), x.2 = false → ¬ Shaped c x.1.inp := by
  intro x hx f s
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  have hb : b ∈ c.Ch := by simpa [echoAt] using f
  cases out
  exacts [(shaped_echo s).1 hb, (shaped_echo s).2 hb]
theorem both_open {l l' : List (Point × Bool)} (h : ∀ x ∈ l, x.2 = false → ¬ Shaped c x.1.inp) (h' : ∀ x ∈ l', x.2 = false → ¬ Shaped c x.1.inp) :
    ∀ x ∈ l ++ l', x.2 = false → ¬ Shaped c x.1.inp := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
theorem free_hear (b) : Free' X (some e.r) (hear key n e k b) := by
  unfold hear
  dsimp only
  have tail (P : Prop) [Decidable P] (σ l) : ∀ x ∈ bought key e ++ if P then List.map (echoAt key e σ false) l else [],
      x.2 = false → ¬ Shaped c x.1.inp := both_open (bought_open key e) (by split_ifs; exacts [echo_open key e _ _ _, by simp])
  have tail' (P : Prop) [Decidable P] (σ l) {β} {f : _ → Steps c β} (hf : ∀ T, Free' X (some e.r) (f T)) :
      Free' X (some e.r) (fetch e.r (bought key e ++ if P then List.map (echoAt key e σ false) l else []) >>= f) :=
    (free_fetch (tail P σ l)).bind hf
  split
  all_goals (try split)
  all_goals first
    | exact (free_hashed k (.inl (plain_label (by decide)))).bind fun _ => by apply tail'; exact fun _ => (free_moves _).map
    | exact Free'.bind (p := pure _) trivial fun _ => by apply tail'; exact fun _ => (free_moves _).map
theorem free_speak : Free' X (some e.r) (speak key n e) := by
  unfold speak
  refine Free'.bind (free_fetch (both_open (bought_open key e) ?_)) fun _ => free_moves _
  split
  · split_ifs
    exacts [by simp, echo_open key e _ _ _]
  · exact echo_open key e _ _ _
  · simp
theorem Free'.bind_of {β} {p : Steps c α} {f : α → Steps c β} {P : α → Prop} (h : Free' X ρ p) (l : Leaves P p)
    (hf : ∀ a, P a → Free' X ρ (f a)) : Free' X ρ (p >>= f) := by
  induction p with
  | ret a => exact hf a l
  | draw d g ih => exact fun b => ih b (h b) (l b)
  | ask x g ih => exact ⟨h.1, fun v => (ih v ((h.2 v).mono (Nat.sub_le _ _)) (l v)).mono (Nat.zero_le _)⟩
def SameRun {ε : Type} : Except ε (Entry c) → Prop | .ok e' => e'.r = e.r | .error _ => True
theorem hear_run (O b) (K : Book c) : Leaves (SameRun e) (Play.hear O key n e K b) := by
  have taken (e₁ : Entry c) (h : e₁.r = e.r) (v) : Leaves (SameRun e)
      ((.ok <$> e₁.taken O key n v : Moves c (Except (Abort × List (Inp × Bytes)) (Entry c)))) := leaves_map _ fun _ => h
  unfold Play.hear
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | exact True.intro
    | exact taken _ rfl _
    | exact fun _ => Eq.refl e.r
    | exact fun _ => True.intro
    | exact fun _ => by apply taken; rfl
theorem free_round (ν b) : Free' X (some e.r) (round key n e k ν b) := by
  have send (e' : Entry c) (h : e'.r = e.r) {f : _ → Steps c (Except Abort Bytes × Notes c)} (hf : ∀ r, Free' X (some e.r) (f r)) :
      Free' X (some e.r) (speak key n e' >>= f) := (h ▸ free_speak key n e').bind hf
  unfold round
  dsimp only
  split
  · trivial
  · split_ifs
    · trivial
    · trivial
    refine (free_hashed _ (.inl (plain_label (by decide)))).bind fun _ => (free_play _).bind fun _ => ?_
    apply send
    · rfl
    · intro r; split <;> trivial
  · refine (free_hear key n e k b).bind_of (P := fun y => SameRun e y.1) ?_ fun y hy => ?_
    · unfold hear
      dsimp only
      split <;> (try split) <;> exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_map _ (leaves_via (hear_run key n e _ _ _) _)
    · split
      · rename_i e' _
        refine (free_moves _).bind_of (P := fun x => x.1.r = e'.r) (leaves_via ?_ _) fun x hx => ?_
        · unfold toss; split
          · exact fun _ _ => rfl
          · rfl
        · apply send
          · exact hx.trans hy
          · intro r; split <;> trivial
      · trivial
  · trivial
  · trivial
end Refine.GyreHelpedBatch.Play.Hashed.Guess
