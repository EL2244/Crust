import Rime.Mldsa87.Proof.KeyGeneration.NameDefs
import Rime.Mldsa87.Proof.KeyGeneration.Plan
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T}
section
variable {N H X : Type} (Y : X → Type) (may : H → X → Prop) [Fintype N] [Nonempty N]
def soonHost : (c : Keyed.Call N may) → Unit → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (c.Reply Y may × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
def lateHost : (c : Keyed.Call N may) → List (H × N) → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (c.Reply Y may × List (H × N))
  | .ask n x, s => (s.find? fun p => p.2 = n ∧ may p.1 x).elim (.ask (.base n x) fun y => .ret (y, s))
      fun p => .ask (.own p.1 x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => (s.find? (·.1 = h)).elim (.draw (unif N) fun n => .ret (n, s ++ [(h, n)])) fun p => .ret (p.2, s)
variable {Y} (ν : (x : X) → PMF (Y x))
theorem early_eq : Keyed.early (N := N) may ν = Hop.box (Keyed.Cell.law ν) () (soonHost Y may) fun _ => True := by
  unfold Keyed.early; congr 1
theorem late_eq : Keyed.late (N := N) may ν = Hop.box (Keyed.Cell.law ν) [] (lateHost Y may) fun _ => True := by
  unfold Keyed.late; congr 1; funext c s; cases c <;> simp only [lateHost] <;> first | rfl | (split <;> simp only [*, Option.elim])
end
theorem discard_eq {α : Type} (p : Act T α) : discard p = (fun _ => ()) <$> p := rfl
namespace Hid
abbrev Under (T : Signer G) (τ : Type) := (y : Keyed.Call Key (may (G := G)) ⊕ Ora T ⊕ Cell G) → τ → Prog _ (Wide T) (Upper T y × τ)
def soon : Under T Unit := Hop.under (Below T) (soonHost Rest.Y may)
def seenSoon (t : Option Key) : Route T (Wide T) := fun z => Prod.fst <$> ((κ t).route z).serve soon ()
theorem soon_base (t : Option Key) (z : Ora T) : seenSoon t (.inl z) = four.route (.inl z) := by
  rcases z with x | _ | _ | _
  · cases x with
    | coin p i c =>
      unfold seenSoon
      by_cases e : i = G.W.h
      · rw [route_eq (m := κ t) (z := .inl (.h (.coin p i c))) (if_pos e), route_eq (m := four) (z := .inl (.h (.coin p i c))) (if_pos e)]; rfl
      · rw [route_eq (m := κ t) (z := .inl (.h (.coin p i c))) (if_neg e), route_eq (m := four) (z := .inl (.h (.coin p i c))) (if_neg e)]; rfl
    | _ => rfl
  all_goals rfl
theorem soon_same (t : Option Key) (z) (c : Common (T := T) z) : seenSoon t z = four.route z := by
  rcases z with z | z
  · exact soon_base t z
  · cases z <;> first | rfl | exact c.elim
theorem soon_pub (z : Ora T) : (ask C' ld 5 s z).via (seenSoon (s.toss.map (·.1))) = (ask C' ld 4 s z).via four.route := by
  rw [ask_base (lv := 4) (by decide) z (.inl le_rfl), base, via_call, ← soon_base (s.toss.map (·.1))]
  by_cases hz : (∀ p i c, z ≠ .h (.coin p i c)) ∧ ∀ V c, z ≠ .h (.rho V c)
  · rw [ask_base (by decide) z (.inr hz), base, via_call]
  simp only [not_and_or, not_forall, not_not] at hz
  rcases hz with ⟨p, i, c, rfl⟩ | ⟨V, c, rfl⟩
  · simp only [ask, read]; split
    · obtain ⟨-, rfl, e⟩ := ‹_ ∧ _ ∧ _›
      rw [cell, via_call, e]; unfold seenSoon; rw [route_eq (m := κ _) (z := .inl (.h (.coin ..))) (if_pos rfl)]; rfl
    · exact via_call ..
  · simp only [ask, read]; split
    · rename_i k _ _ _ e; split
      · obtain ⟨-, rfl⟩ := ‹_ ∧ _›
        simp only [Nat.reduceLeDiff, false_and, if_false]; rw [cell, via_call, e]; rfl
      · exact via_call ..
    · exact via_call ..
theorem early (tl : Tools) (c : Win) (B : Caller T) :
    (Keyed.early (N := Key) may Rest.law).chance ((layer C' ld c).run B) = (boxed C' ld 4 T c).chance B := by
  rw [early_eq, boxed_eq, ← on_move tl (ν' := wide T) four back
    (by rintro (z | x); exacts [(outer_ok z).1, by cases x <;> rfl]) (by rintro (z | x); exacts [(outer_ok z).2, by cases x <;> exact PMF.map_id _])]
  refine box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x s t _ => ⟨?_, leaves_true _⟩) (fun a s t _ => ⟨?_, leaves_true _⟩) B
  · show Prod.fst <$> (host C' ld x s).serve soon t = _
    by_cases h₂ : ∀ V c d, x ≠ .toss V c d
    · rw [host_eq x h₂, serve_via, serve_unit]
      by_cases h₁ : x = .coinDig
      · subst h₁; refine answer_via (r := seenSoon _) rfl ?_
        simp only [act, coinOf, Nat.reduceLeDiff, if_true, if_false]
        refine eqv_bind (eqv_got _) fun _ => ?_
        cases s.mine with
        | none => rfl
        | some m =>
          have hb (p k) := route_eq (m := four (T := T)) (z := .inl (.h (.coin p G.W.h k))) (if_pos rfl)
          show _ = Prog.ask (Sum.inr (Keyed.Cell.name star)) fun k : Key => (four.route (.inl (.h (.coin _ G.W.h k)))).bind _
          simp only [hb]; rfl
      · rw [if_neg h₁]
        refine low_via (r := seenSoon _) (by decide) (by decide) (by decide) (by decide) (soon_same _) (fun _ _ => soon_base ..)
          soon_pub (fun a => ?_) (fun s a j V i => ?_) x h₁ h₂
        · simp only [keyOf, rootOf, Nat.reduceLeDiff, if_true, if_false, LawfulMonad.bind_assoc, discard_eq, bind_map_left]
          exact eqv_bind (eqv_starOf ..) fun _ => rfl
        · exact eqv_bind (eqv_got _) fun _ => rfl
    · simp only [not_forall, not_not] at h₂; obtain ⟨V, cs, ds, rfl⟩ := h₂
      show Prod.fst <$> (toss V cs ds s).serve soon t = (refuse C' ld 4 s (.toss V cs ds)).via _
      unfold toss refuse; split; · rfl
      simp only [act, coinOf, must, Nat.reduceLeDiff, if_true, if_false]
      rcases s.toss with _ | _ <;> rcases s.mine with _ | _ <;> simp <;> rfl
  · show Prod.fst <$> Prog.serve soon _ t = _
    rw [serve_via, serve_unit]; exact ending_via (fun _ => by rfl) ..
end Hid
end Rime.Mldsa87.Keygen.NP
