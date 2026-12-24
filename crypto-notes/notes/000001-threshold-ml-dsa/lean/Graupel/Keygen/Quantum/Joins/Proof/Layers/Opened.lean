import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Joins.Proof.Solvers.Moves
import Graupel.Keygen.Quantum.Proof.Claim.Layers
/-! # The calls of the later rounds with the further oracles open -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Whole Links _root_.Graupel.Keygen.Joins
open Links.Joins (face many wire)
open Links.Counts (both_ways paid reads Rates)
open Program.Quantum (onCalls)
open MoulinUnaided.Joined (via_calls)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α β : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q k l m : ℕ}
  {fn : (x : (face J loads (F.over ρ) Q).Q) → (Closed J loads F ρ Q).σ → Base J.late ((face J loads (F.over ρ) Q).R x × (Closed J loads F ρ Q).σ)}

variable (loads F Q) in
def routed (p : Prog O RO β) : Prog ((Closed J loads F ρ Q).Z ⊕ ρ.Z) (Two (Closed J loads F ρ Q).V ρ.V) β := (p.via ρ.route).via fun
  | .inl z => .ask (.inl (.inl (.inl (.inl z)))) .ret | .inr z => .ask (.inr z) .ret
variable {c : (Closed J loads F ρ Q).Z ⊕ ρ.Z → Bool}
theorem calls_routed {p : Prog O RO β} (u : Law.Calls (fun _ => true) (p.via ρ.route) m) : Law.Calls c (routed loads F Q p) m :=
  via_calls (fun | .inl _ | .inr _ => ⟨Bool.toNat_le _, fun _ => trivial⟩) u
theorem quiet_routed (e : ∀ z, c (.inl (.inl (.inl (.inl z)))) = false) (e' : ∀ z, c (.inr z) = false) (p : Prog O RO β) :
    Law.Calls c (routed loads F Q p) 0 :=
  via_calls (c := fun _ => false) (fun | .inl z => ⟨by simp [e], fun _ => trivial⟩ | .inr z => ⟨by simp [e'], fun _ => trivial⟩) (Prog.Calls.none _ 0).law
theorem calls_up {p : Base J.late β} (u : Law.Calls (fun z => c (.inl z)) p m) :
    Law.Calls c (p.via fun z => (.ask (.inl z) .ret : Prog ((Closed J loads F ρ Q).Z ⊕ ρ.Z) (Two (Closed J loads F ρ Q).V ρ.V) _)) m :=
  via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) u
/-- The function fn answers the calls of the later rounds as the game with many sessions does. -/
def Follows (fn : (x : (face J loads (F.over ρ) Q).Q) → (Closed J loads F ρ Q).σ →
    Base J.late ((face J loads (F.over ρ) Q).R x × (Closed J loads F ρ Q).σ)) : Prop :=
  ∀ x w, fn (.inl x) w = (fun r => (r.1, r.2, w.2)) <$> (many J.late T N C loads (F.over ρ) Q).answer x w.1
theorem calls_opened (h : Follows fn) {a b d e j} (weights : ∀ z, (c (.inl z)).toNat ≤ reads a b d e z) (fits : (paid a b d e).Fits j m)
    (le : a ≤ m) (next : ∀ x g, ¬ F.isOracle x → Law.Calls c (routed loads F Q (F.answer x g)) m) (x) (hx : ¬ shared (.inl x)) (w) :
    Law.Calls c ((opened J loads F ρ Q fn).answer (.inl x) w) m := by
  rcases x with z | s | ⟨s, x⟩ | x
  · exact absurd rfl hx
  · exact calls_up (by rw [h]; trivial)
  · refine calls_up ?_
    rw [h]
    refine Law.calls_map.2 ?_
    dsimp only; split
    swap; · trivial
    refine both_ways (P := (Law.Calls _ · m)) (fun f => Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono
      (Links.Joins.Paths.calls_order weights fits x (by rintro y rfl; exact f) _).law ?_))) trivial
    split <;> omega
  · obtain ⟨⟨⟨s, o, g, t⟩, u⟩, w⟩ := w
    exact Law.calls_map.2 (next x g hx)
/-- The marked calls of the later rounds take one call of a public or a further oracle. -/
theorem opened_marked (h : Follows fn) (a : Answers F ρ) (pub : ∀ z, c (.inl (.inl z))) (more : ∀ z, c (.inr z)) :
    Law.Pointwise (onCalls fun x => shared (.inl x)) c 1 (opened J loads F ρ Q fn).answer := by
  rintro ((z | s | ⟨s, x⟩ | x) | x) w hx <;> try (cases hx; done)
  · refine ⟨.ask (.inl (.inl z)) .ret, ⟨pub z, one_pos, fun _ => trivial⟩, ?_⟩
    show Prog.via _ (fn _ _) = _
    rw [h]; rfl
  · obtain ⟨⟨⟨s, o, g, t⟩, u⟩, w⟩ := w
    obtain ⟨f, v, e⟩ := a x g hx
    refine ⟨f.via fun | .inl z => .ask (.inl (.inl (.inl (.inl z)))) .ret | .inr z => .ask (.inr z) .ret, ?_, ?_⟩
    · rcases plain_one v with ⟨b, rfl⟩ | ⟨y | y, -, i, rfl⟩
      exacts [trivial, ⟨pub _, one_pos, fun _ => trivial⟩, ⟨more _, one_pos, fun _ => trivial⟩]
    · show _ <$> Prog.via _ ((F.answer x g).via ρ.route) = _
      rw [e, via_map, Functor.map_map]; rfl
theorem quiet_entry (v e s) : ((opened J loads F ρ Q fn).enter v e s).Calls (fun _ => true) 0 :=
  have u : ((Closed J loads F ρ Q).enter v e s).Calls (fun _ => true) 0 := both_ways (P := (Prog.Calls _ · 0)) (fun _ => trivial) trivial
  (Prog.Calls.via (k := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) u).mono le_rfl
theorem follows_later : Follows (Closed J loads F ρ Q).answer := fun _ _ => rfl
theorem follows_drawn : Follows ((Program.draw (many J.late T N C loads (F.over ρ) Q) T N C R).after Program.layout).answer := fun _ _ => rfl

/-! ## The credit of the later game -/
section
variable {Q₀ Q' γ σ : Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {P : β → Prop}
/-- On each path that can occur, the result meets P. -/
abbrev Reach (P : β → Prop) (p : Prog Q₀ R₀ β) : Prop := Law.Spends (fun _ => false) p 0 fun a _ => P a
theorem reach_of {p : Prog Q₀ R₀ β} (h : Leaves P p) : Reach P p :=
  (Quantum.Layers.spends_leaves (Law.calls_iff.1 (calls_none p)) h).imp fun _ _ e => e.2
theorem reach_less {p : Prog Q₀ R₀ β} {a n} (h : Law.Spends a p n fun b _ => P b) : Reach P p :=
  (Spends.and (Law.calls_iff.1 (calls_none p)) h).imp fun _ _ e => e.2
theorem Reach.bind {P' : γ → Prop} {p : Prog Q₀ R₀ β} {f : β → Prog Q₀ R₀ γ} (h : Reach P p) (hf : ∀ a, P a → Reach P' (f a)) :
    Reach P' (p >>= f) := Law.spends_bind.2 (reach_less h |>.imp fun a _ e => Spends.less (fun _ e => e) (hf a e) (Nat.zero_le _))
theorem Reach.via {p : Prog Q₀ R₀ β} (h : Reach P p) (g : (x : Q₀) → Prog Q' R' (R₀ x)) : Reach P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact Reach.bind (P := fun _ => True) (Law.calls_iff.1 (calls_none _)) fun r _ => ih r (h.2 r)
/-- A measure that a marked call raises by k at most. -/
theorem reach_serve {g : (x : Q₀) → σ → Prog Q' R' (R₀ x × σ)} {μ : σ → ℕ} {a : Q₀ → Bool} {n : ℕ}
    (step : ∀ x s, Reach (fun r => μ r.2 ≤ μ s + k * (a x).toNat) (g x s)) {p : Prog Q₀ R₀ β} (few : Law.Calls a p n) (s : σ) :
    Reach (fun r => μ r.2 ≤ μ s + k * n) (p.serve g s) := by
  induction p generalizing s n with
  | ret a => exact Nat.le_add_right ..
  | draw l f ih => exact fun b hb => ih b (few b hb) s
  | ask x f ih =>
    refine Reach.bind (step x s) fun r hr => (ih r.1 (few.2 r.1) r.2).imp fun y _ e => ?_
    have := Nat.mul_add k (a x).toNat (n - (a x).toNat)
    rw [Nat.add_sub_cancel' few.1] at this; omega
theorem reach_off {g : (x : Q₀) → σ → Prog Q' R' (R₀ x × σ)} {μ : σ → ℕ} {a : Q₀ → Bool}
    (step : ∀ x s, ¬ a x → Reach (fun r => μ r.2 ≤ μ s) (g x s)) {p : Prog Q₀ R₀ β} (few : Law.Calls a p 0) (s : σ) :
    Reach (fun r => μ r.2 ≤ μ s) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact le_rfl
  | draw l f ih => exact fun b hb => ih b (few b hb) s
  | ask x f ih => exact Reach.bind (step x s (by simpa using few.1)) fun r hr => (ih r.1 (by simpa using few.2 r.1) r.2).imp fun y _ e => e.trans hr
theorem leaves_served {p : Prog Q₀ R₀ β} (h : Leaves P p) (g : (x : Q₀) → σ → Prog Q' R' (R₀ x × σ)) (s) : Leaves (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact Quantum.Layers.leaves_after _ fun r => ih r.1 (h r.1) r.2
end
variable {φ : F.S → ℕ}
open Quantum.Layers (leaves_after leaves_ite leaves_seq)
theorem leaves_within {Λ : Tools} {G : After Λ.Hist α} {μ : G.S → ℕ} (store : ∀ y s, μ (G.store y s) ≤ μ s) (s x u) :
    Leaves (fun r => μ r.2.1.2.2 ≤ μ u.1.2.2) ((many Λ T N C loads G Q).answer (.within s x) u) := by
  have front (v : Links.Joins.Floor Λ G) (f : x.Fits s) : Leaves (fun r => μ r.2.2.2 ≤ μ v.2.2) (Links.Joins.front Λ T N C loads G x v) := by
    rcases x with x | z | x | ⟨i, o⟩
    exacts [f.elim, fun _ => le_rfl, fun _ => le_rfl,
      leaves_ite (fun _ => le_rfl) (leaves_after _ fun y => by rcases y with ⟨_, _ | p, _⟩; exacts [le_rfl, store ..])]
  have sit (y g) (f : x.Fits s) : Leaves (fun r => μ r.2.2 ≤ μ g) (Links.Joins.sit Λ T N C loads G x y g) :=
    leaves_seq (P := fun r : _ × (wire Λ T N C loads G).S => μ r.2.1.2.2 ≤ μ g)
      (leaves_seq (leaves_served (front (y.1.1, y.1.2, g) f) _ _) fun _ e => e) fun _ e => e
  dsimp only; split
  swap; · exact le_rfl
  refine leaves_ite (fun f => leaves_seq (sit _ _ f) fun r e => ?_) le_rfl
  show μ (ite _ _ _ : Option Λ.Name × G.S).2 ≤ _
  split_ifs; exacts [e, le_rfl]
/-- The credit in the state of the later rounds. -/
abbrev credit (φ : F.S → ℕ) (w : (Closed J loads F ρ Q).σ) : ℕ := φ w.1.1.2.2.1
theorem leaves_enter (v e w) : Leaves (fun r => credit φ r.2 ≤ credit φ w) ((Closed J loads F ρ Q).enter v e w) := by
  refine leaves_ite (fun _ => ?_) le_rfl
  show credit φ (ite _ _ _, _) ≤ _
  split_ifs <;> exact le_rfl
theorem reach_up {P : β → Prop} {p : Base J.late β} (u : Leaves P p) :
    Reach P (p.via fun z => (.ask (.inl z) .ret : Prog ((Closed J loads F ρ Q).Z ⊕ ρ.Z) (Two (Closed J loads F ρ Q).V ρ.V) _)) := (reach_of u).via _
theorem reach_opened (h : Follows fn) (a : Answers F ρ) (store : ∀ y s, φ (F.store y s) ≤ φ s)
    (move : ∀ x s, ¬ F.isOracle x → Law.Spends (fun _ => true) ((F.answer x s).via ρ.route) k fun r _ => φ r.2 ≤ φ s + k) (x w) :
    Reach (fun r => credit φ r.2 ≤ credit φ w + k * (!shared (.inl x)).toNat) ((opened J loads F ρ Q fn).answer (.inl x) w) := by
  rcases x with z | s | ⟨s, x⟩ | x
  exacts [reach_up (by rw [h]; exact fun _ => Nat.le_add_right ..), reach_up (by rw [h]; exact Nat.le_add_right ..), reach_up <| by
    rw [h]; exact leaves_seq (leaves_within (G := F.over ρ) (μ := fun g => φ g.1) (fun y g => store y g.1) s x w.1) fun _ e => le_add_right e, by
    obtain ⟨⟨⟨s, o, g, t⟩, u⟩, w⟩ := w
    refine Law.spends_map.2 (Reach.via (P := fun r : _ × F.S => φ r.2 ≤ φ g + k * (!F.isOracle x).toNat) ?_ _)
    by_cases hx : F.isOracle x
    · obtain ⟨f, -, e⟩ := a x g hx
      rw [e]; exact reach_of (leaves_after _ fun _ => Nat.le_add_right ..)
    · exact (reach_less (move x g hx)).imp fun _ _ e => by simpa [hx] using e]

/-! ## The engine's solvers -/
theorem cheap (a : Answers F ρ) (u : ∀ x s, ¬ F.isOracle x → Law.Calls (fun _ => true) ((F.answer x s).via ρ.route) k) :
    Program.Quantum.Cheap ({ drawn J loads F ρ Q with last := fun _ _ => pure false } : Moulin.Engine.After _ α) (onCalls fun x => shared (.inl x)) (8960 + k) := by
  refine ⟨opened_marked follows_drawn a (fun _ => rfl) fun _ => rfl, fun _ => Program.Quantum.outer_of,
    fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, trivial, ?_,
    fun v e s => Law.calls_mono (quiet_entry (fn := (Closed J loads F ρ Q).answer) v e s).law (Nat.zero_le _), fun _ _ => trivial⟩
  rintro (x | ⟨_ | v, y | _⟩) t hx
  · refine calls_opened follows_drawn (a := 1) (b := 1) (d := 1) (e := 1) (j := 258) ?_ (by simp only [Rates.Fits, paid]; omega) (by omega)
      (fun x g hx => Law.calls_mono (calls_routed (u x g hx)) (Nat.le_add_left ..)) x hx t
    rintro (_ | _ | y)
    exacts [le_rfl, le_rfl, by cases y <;> exact le_rfl]
  all_goals refine calls_up ?_
  exacts [Program.Quantum.calls_if (fun _ _ => trivial) trivial, trivial, trivial,
    Program.Quantum.calls_if (Law.calls_map.2 fun _ _ => Law.calls_map.2 trivial) trivial]
theorem reach_drawn (a : Answers F ρ) (store : ∀ y s, φ (F.store y s) ≤ φ s)
    (move : ∀ x s, ¬ F.isOracle x → Law.Spends (fun _ => true) ((F.answer x s).via ρ.route) k fun r _ => φ r.2 ≤ φ s + k) (x w) :
    Reach (fun r => credit φ r.2 ≤ credit φ w + k * (Program.Quantum.top (!onCalls (fun x => shared (.inl x)) ·) true x).toNat)
      ((drawn J loads F ρ Q).around x w) := by
  rcases x with (x | ⟨_ | v, y | _⟩) | _ | ⟨v, e⟩
  · exact reach_opened follows_drawn a store move x w
  pick_goal 5; · exact reach_of (leaves_after _ fun _ => Nat.le_add_right ..)
  pick_goal 5; · exact (reach_up (leaves_enter v e w)).imp fun _ _ e => le_add_right e
  all_goals refine reach_up ?_
  · exact leaves_ite (fun _ => leaves_after _ fun _ => Nat.le_add_right ..) (Nat.le_add_right ..)
  · exact Nat.le_add_right ..
  · exact Nat.le_add_right ..
  · refine leaves_ite (fun _ => leaves_seq (P := fun r : Unit × _ => φ r.2.1.2.2.1 ≤ credit φ w) (leaves_after _ fun _ => ?_)
      fun _ e => le_add_right e) (Nat.le_add_right ..)
    show credit φ (ite _ _ _, w.2) ≤ _
    split_ifs <;> exact le_rfl
end Graupel.Keygen.Quantum.Joins
