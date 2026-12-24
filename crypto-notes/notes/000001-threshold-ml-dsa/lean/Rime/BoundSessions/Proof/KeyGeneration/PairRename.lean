import Rime.BoundSessions.Proof.KeyGeneration.NameDefs
import Rime.BoundSessions.Proof.KeyGeneration.PairList
import Rime.Proof.KeyGeneration.PairRename
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Asks Box' HonestParty atop begin named via_call via_via)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.NP
export Rime.Keygen.NP (Move asks_of_via initial on_move on_same route_eq spoil)
end Rime.BoundSessions.Keygen.NP
namespace Rime.BoundSessions.Keygen.NP.Pad
export Rime.Keygen.NP.Pad (Good RQ RZ read' rename_eq)
end Rime.BoundSessions.Keygen.NP.Pad
noncomputable section
namespace Rime.BoundSessions.Keygen.NP.Pad
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
def ρ : Move (Below T) (Two (fun _ : RQ G => Dig) (Below T))
  | .inr (.pair a j v i ct) => if i = number a then ⟨.inl ((a, j), (), v, ct), id⟩ else ⟨.inr (.inr (.pair a j v i ct)), id⟩
  | z => ⟨.inr z, id⟩
def place : Move (Below T) (Two (Below T) fun _ : RZ G => Dig)
  | .inr (.pair a j v i ct) => if i = number a then ⟨.inr ((a, j), .inr (v, ct)), id⟩ else ⟨.inl (.inr (.pair a j v i ct)), id⟩
  | z => ⟨.inl z, id⟩
def unplace : (Ora T ⊕ Cell G) ⊕ RZ G → Ora T ⊕ Cell G
  | .inl z => z | .inr (t, .inr x) => .inr (.pair t.1 t.2 x.1 (number t.1) x.2) | .inr _ => .inr .coin
theorem rho_own (a j v ct) : (ρ (T := T)).route (.inr (.pair a j v (number a) ct)) = call (Sum.inl ((a, j), (), v, ct)) :=
  route_eq (m := ρ) (z := .inr (.pair ..)) (if_pos rfl)
theorem rho_other {a j v i ct} (h : i ≠ number a) : (ρ (T := T)).route (.inr (.pair a j v i ct)) = side (.inr (.pair a j v i ct)) :=
  route_eq (m := ρ) (z := .inr (.pair ..)) (if_neg h)
theorem rho_place (z : Ora T ⊕ Cell G) : (ρ.route z).via (through (read' false)) = place.route z := by
  rcases z with z | c; · rfl
  cases c with
  | pair a j v i ct =>
    by_cases h : i = number a
    · subst h; rw [rho_own, route_eq (m := place) (z := .inr (.pair ..)) (if_pos rfl)]; rfl
    · rw [rho_other h, route_eq (m := place) (z := .inr (.pair ..)) (if_neg h)]; rfl
  | _ => rfl
theorem place_ok (z : Ora T ⊕ Cell G) : unplace (place z).1 = z ∧
    (laws (laws Ora.law Cell.law) (fun _ : RZ G => unif Dig) (place z).1).map (place z).2 = laws Ora.law Cell.law z := by
  rcases z with z | c; · exact ⟨rfl, PMF.map_id _⟩
  cases c with
  | pair a j v i ct =>
    by_cases h : i = number a
    · rw [show place (T := T) (.inr (.pair a j v i ct)) = _ from if_pos h]; subst h; exact ⟨rfl, PMF.map_id _⟩
    · rw [show place (T := T) (.inr (.pair a j v i ct)) = _ from if_neg h]; exact ⟨rfl, PMF.map_id _⟩
  | _ => exact ⟨rfl, PMF.map_id _⟩
theorem fin_rho (a j v ct y) : (fin₅ (T := T) a j v ct y).via ρ.route = .ask (.inl ((a, j), (), v, ct)) fun p =>
    .ask (.inr (.inl (.h (.pad p)))) fun u => .ask (.inl ((a, j), (), v, ct)) fun p =>
      .ask (.inr (.inl (.h (.tag p (hide y u))))) fun t => .ret (hide y u, t) := by
  simp only [fin₅, Hop.via_bind, cell, via_call, rho_own]; rfl
theorem asks_good (s : Box' T) (x : Op T) (h : ∀ a j v y, x ≠ .send a j v y) :
    Asks (fun z => ∀ y, (ρ z).1 = .inl y → Good s.sent y) (answer C' ld 5 x s) := by
  refine asks_of_via (ν := laws Ora.law Cell.law) ?_
  have ok {z} (k : ∀ y, (ρ (T := T) z).1 = .inl y → Good s.sent y) :
    call z = spoil (V := Below T) (laws Ora.law Cell.law) (fun z => ∀ y, (ρ z).1 = .inl y → Good s.sent y) z := (if_pos k).symm
  refine high_via (by decide) (by decide) (by decide) (by decide) (fun z => ok (z := .inl z) fun _ e => nomatch e) (fun c k => ok ?_) (fun a j => ?_) x
    (fun _ _ _ _ e => (h _ _ _ _ e).elim) (fun a j V e => ?_)
  · cases c with
    | pair a j v i ct => rw [show ρ (T := T) (.inr (.pair a j v i ct)) = _ from if_neg k]; exact nofun
    | _ => exact nofun
  · simp only [pairKeyOf, pairOf, Nat.reduceLeDiff, if_true, if_false]
    rcases e : s.sent a j with _ | ⟨ct, k, v⟩; · rfl
    have b {z : Ora T} : Eqv call (spoil (laws Ora.law Cell.law) fun z => ∀ y, (ρ z).1 = .inl y → Good s.sent y) (up (base z)) (up (base z)) :=
      eqv_up ((via_call ..).trans ((ok (z := .inl z) fun _ e => nomatch e).trans (via_call _ _).symm))
    show Eqv _ _ (up (cell (.pair a j v (number a) ct)) >>= _) (up (cell (.pair a j v (number a) ct)) >>= _)
    refine eqv_bind (eqv_up ((via_call ..).trans ((ok fun y k => ?_).trans (via_call ..).symm))) fun _ => eqv_bind b fun _ => b
    rw [show ρ (T := T) (.inr (.pair a j v (number a) ct)) = _ from if_pos rfl] at k; cases k; simp [Good, e]
  · subst e
    have b {z : Ora T} : Eqv call (spoil (laws Ora.law Cell.law) fun z => ∀ y, (ρ z).1 = .inl y → Good s.sent y) (up (base z)) (up (base z)) :=
      eqv_up ((via_call ..).trans ((ok (z := .inl z) fun _ e => nomatch e).trans (via_call _ _).symm))
    simp only [act, pairOf, Nat.reduceLeDiff, if_true, if_false]
    refine eqv_bind (eqv_must _) fun _ => ?_
    rcases e : s.sent a j with _ | ⟨ct, k, v⟩; · rfl
    have gs {β : Type} {c : G.W.kem.CT × Key × Dig} {f f' : G.W.kem.CT × Key × Dig → Act T β} (h : Eqv call
        (spoil (laws Ora.law Cell.law) fun z => ∀ y, (ρ z).1 = .inl y → Good s.sent y) (f c) (f' c)) :
        Eqv call (spoil (laws Ora.law Cell.law) fun z => ∀ y, (ρ z).1 = .inl y → Good s.sent y) (got (some c) >>= f) (got (some c) >>= f') := h
    refine gs (eqv_map _ (eqv_bind (gs ?_) fun _ => b))
    refine eqv_up ((via_call ..).trans ((ok fun y' k' => ?_).trans (via_call ..).symm))
    rw [show ρ (T := T) (.inr (.pair a j v (number a) ct)) = _ from if_pos rfl] at k'; cases k'; simp [Good, e]
def named (C' : PieceSet G) (ld : Party G) (c : Win) (b : Bool) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws (laws Ora.law Cell.law) fun _ : RZ G => unif Dig) (begin (unif _) (initial T))
    (hostBy C' ld (fun z => (ρ.route z).via (through (read' b))) 5 fun a j v ct y => ((fin₅ a j v ct y).via ρ.route).via (through (read' b)))
    fun a s => (ending T c a s).via fun z => call (Sum.inl z)
theorem named_eq (c : Win) (b : Bool) (B : Caller T) : (Rename.game (fun _ => unif Dig) b).chance
    ((atop (laws Ora.law Cell.law) (unif _) (initial T) (hostBy C' ld ρ.route 5 fun a j v ct y => (fin₅ a j v ct y).via ρ.route)
      fun a s => (ending T c a s).via ρ.route).run B) = (named C' ld c b).chance B := by
  rw [rename_eq]
  refine list_atop _ _ _ ρ _ (fun σ l => ∀ y ∈ l, Good σ y) Good nofun (fun σ l k a ha b hb e => ⟨fun _ => ?m, fun _ => Subsingleton.elim ..⟩)
    (fun σ y l g k => List.forall_mem_cons.2 ⟨g, k⟩) asks_good (fun c k => by cases c <;> first | rfl | exact nomatch k) (fun _ => rfl)
    (fun σ a j v ct y l n k => ?s) c B
  case m => have := k a ha; rw [Good, e, k b hb] at this; exact (Option.some.inj this).symm
  case s =>
    have g : Good (update σ a (update (σ a) j (some (ct, 0, v)))) ((a, j), (), v, ct) := by simp [Good]
    rw [fin_rho]
    refine fun _ _ _ _ => List.forall_mem_cons.2 ⟨g, List.forall_mem_cons.2 ⟨g, fun y hy => ?_⟩⟩
    have := k y hy; unfold Good at this ⊢
    by_cases h₁ : y.1.1 = a
    · have h₂ : y.1.2 ≠ j := fun h₂ => by rw [h₁, h₂, n] at this; exact nomatch this
      rwa [h₁, update_self, update_of_ne h₂, ← h₁]
    · rwa [update_of_ne h₁]
theorem five_le (tl : Tools) (count : ∀ x, Countable (T.A x)) (c : Win) (B : Caller T) :
    (boxed C' ld 5 T c).chance B ≤ (named C' ld c true).chance B := by
  have := count_low count
  rw [← named_eq, ← tl.renames.1, named_eq, boxed_eq]
  refine (on_same _ _ _ (h' := hostBy C' ld call 5 fin₅) _ (fun g x _ => send_five g x) B).trans (le_of_eq ?_)
  rw [← on_move tl place unplace (fun z => (place_ok z).1) fun z => (place_ok z).2]
  unfold named; congr 2
  · funext x s; rw [hostBy_via]; simp only [via_call, via_via, rho_place]
  · funext a s; exact ending_via (fun _ => by rfl) ..
end Rime.BoundSessions.Keygen.NP.Pad
