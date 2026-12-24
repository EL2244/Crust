import MoulinUnaided.Proof.WireKeys.Streams
/-! # The open game uses few keys -/
noncomputable section
namespace MoulinUnaided.WireKeys
open Classical Finset Function Common Common.Channels Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {P : Protocol τ O RO ρ} {b : ℕ}

def reads : Opened O Γ ⊕ P.Ask ⊕ Γ.Prim → Bool | .inl (.inr _) | .inr (.inr (.stream ..)) => true | _ => false
omit [LinearOrder τ.Id] in
theorem calls_oraL {β : Type} (p : Prog O RO β) : (p.via (oraL (Γ := Γ))).Calls Sum.isRight 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
omit [LinearOrder τ.Id] in
theorem calls_code {β : Type} {p : Γ.Code β} {m} (h : p.Calls isStream m) : (P.code Γ (RO' := OpenedAns RO Γ) p).Calls reads m :=
  (Prog.Calls.via (o := isStream) (k := 1) (fun y => by exact ⟨by cases y <;> exact le_rfl, fun _ => trivial⟩) h).mono (one_mul m).le
theorem acts_listed {β : Type} {ok e} {p : Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) β} {m} (h : p.Calls Sum.isRight m) (t) :
    Leaves (fun r => r.2.length ≤ t.length + m ∧ ∀ a, .passes a ∈ r.2 → .passes a ∈ t ∨ ok ∧ e.passes = some a)
      (p.serve (P.inStep Γ (RO' := OpenedAns RO Γ) oraL ok e) t) := by
  induction p generalizing m t with
  | ret => exact ⟨Nat.le_add_right .., fun _ => .inl⟩
  | draw d k ih => exact fun c => ih c (h c) t
  | ask x k ih =>
    rcases x with (x | x) | x
    · exact fun r => ih r (h.2 r) t
    · exact fun r => ih r (h.2 r) t
    · have one : 1 ≤ m := h.1
      have key : (Suite.answer ok e x t).2.length ≤ t.length + 1 ∧
          ∀ a, .passes a ∈ (Suite.answer ok e x t).2 → .passes a ∈ t ∨ ok ∧ e.passes = some a := by
        have more (y) (n : ∀ a, y = .passes a → ok ∧ e.passes = some a) : (t ++ [y]).length ≤ t.length + 1 ∧
            ∀ a, .passes a ∈ t ++ [y] → .passes a ∈ t ∨ ok ∧ e.passes = some a :=
          ⟨by simp, fun a m => (List.mem_append.1 m).imp_right fun m => n a (List.mem_singleton.1 m).symm⟩
        cases x <;> simp only [Suite.answer]
        case release => split_ifs; exacts [more _ nofun, ⟨Nat.le_succ _, fun _ => .inl⟩]
        case passes => split_ifs with c; exacts [more _ fun _ e => by cases e; exact c, ⟨Nat.le_succ _, fun _ => .inl⟩]
        all_goals exact more _ nofun
      exact (ih _ (h.2 _) _).mono fun r ⟨a, b⟩ => ⟨a.trans (by show _ + (m - 1) ≤ _; omega), fun y z => (b y z).elim (key.2 y) .inr⟩
variable (hb : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b)
include hb
theorem calls_step (i n x c) (s : (OpenS P Γ).State) (h : Small s.2) :
    ((OpenS P Γ).step i n x c s).Calls reads ((2 * b + 1) * ρ.N) ∧ Leaves (fun r => Small r.2.2) ((OpenS P Γ).step i n x c s) := by
  have hear := calls_hear (i := i) h (x.elim (fun _ => .none) (·.2))
  have inner (ok e t) : ((P.step i n (x.map id (·.1)) c s.1).serve (P.inStep Γ (RO' := OpenedAns RO Γ) oraL ok e) t).Calls reads 0 :=
    Prog.Calls.serve (o := fun _ => false) (k := 0) (fun y _ => by
      rcases y with (y | y) | y; exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial]) (.none _ 0) t
  refine ⟨(calls_then (b := 0 + b * (2 * ρ.N)) (calls_code hear.1) (leaves_via hear.2 _) fun r hr =>
    calls_then (inner _ _ _) (acts_listed (hb ..) []) fun y hy => ?_).mono (le_of_eq (by ring)),
    (leaves_via hear.2 _).bind fun r hr => (acts_listed (hb ..) []).bind fun y hy => ?_⟩
  all_goals
    have e := calls_emitAll (i := i) (n := n) (x.elim (fun _ => .none) (·.2)) y.2
      (fun a m => (hy.2 a m).elim nofun fun c => hr.2 c.1 a c.2) hr.1
  · exact (calls_code e.1).bind_le (fun _ => .pure _ 0) (Nat.mul_le_mul_right _ (by simpa using hy.1))
  · exact (leaves_via e.2 _).bind fun _ h => h
omit hb in
theorem calls_ideal (bad c y z) : ((OpenS P Γ).ideal bad c y z).Calls Sum.isRight (reads (.inr y)).toNat ∧
    ((∀ i ∈ c, bad i) → ((OpenS P Γ).ideal bad c y z).Calls Sum.isRight 0) := by
  rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · exact ⟨(calls_oraL _).map, fun _ => (calls_oraL _).map⟩
  · cases c with
    | none => exact ⟨trivial, fun _ => trivial⟩
    | some i =>
      simp only [Suite.serve]
      split_ifs with h
      exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, ⟨⟨le_rfl, fun _ => trivial⟩, fun a => (h (a i rfl)).elim⟩]
  · have : ((OpenS P Γ).ideal bad c (.inr (.G a j r)) z).Calls Sum.isRight 0 := by
      refine Prog.Calls.map (Prog.Calls.map ?_)
      unfold lookup; split; exacts [trivial, fun _ => trivial]
    exact ⟨this, fun _ => this⟩
  · exact ⟨trivial, fun _ => trivial⟩
theorem calls_open (M : Model P.onBoard) (C win) {A : Adversary (Real P Γ) α} {n} (hA : ∀ w, (A w).Calls (· matches .step ..) n) :
    (openGame M C win A).Calls Sum.isRight ((2 * b + 1) * ρ.N * n) := by
  have move (x : Move (Real P Γ)) (g : Config (OpenS P Γ)) (I : ∀ i, Small (g.state i).2) :
      ((carry x).serve (wired M).answer g).Calls Sum.isRight ((2 * b + 1) * ρ.N * (x matches .step ..).toNat) ∧
      Leaves (fun r => ∀ i, Small (r.2.state i).2) ((carry x).serve (wired M).answer g) := by
    rcases x with x | ⟨i, k, x⟩ | i | ⟨c, x⟩
    · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => I⟩
    · rw [carry_step, Model.answer]
      split_ifs
      swap; · exact ⟨trivial, I⟩
      refine ⟨.sample_bind fun c => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun y z => ?_) (calls_step hb i k x c _ (I i)).1 _)
        (fun _ => .pure _ 0) (by simp), fun c => (leaves_serve (calls_step hb i k x c _ (I i)).2 _ _).bind fun r h j => ?_⟩
      · rcases y with (y | y) | y
        exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, (calls_ideal _ _ y z).1.mono (one_mul _).ge]
      · by_cases e : j = i
        · subst e; simpa using h
        · simpa [e] using I j
    · exact ⟨trivial, I⟩
    · rw [carry_ideal, Model.answer]
      split_ifs with h
      exacts [⟨((calls_ideal _ _ x _).2 h).map, Leaves.map _ (Leaves.of_forall (fun _ => I) _)⟩, ⟨trivial, I⟩]
  refine Prog.Calls.bind_le (calls_then (P := fun r : _ × (τ.Id → P.State × Γ.Local) × _ => ∀ i, Small (r.2.1 i).2) (calls_oraL _).map
    (Leaves.map _ (Leaves.of_forall (fun _ _ _ _ => nofun) _)) fun r I => ?_) (fun _ => calls_oraL _) (by simp; rfl)
  dsimp only; rw [serve_via]
  exact calls_serve move (hA _) I
theorem handles_open (M : Model P.onBoard) (C win) {A : Adversary (Real P Γ) α} {n} (hA : ∀ w, (A w).Calls (· matches .step ..) n) :
    Handles ((2 * b + 1) * ρ.N * n) (toPrf (openGame M C win A)) ∅ :=
  handles_of_calls (Prog.Calls.via (o := Sum.isRight) (k := 1) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (calls_open hb M C win hA))
    (by simp)
end MoulinUnaided.WireKeys
