import Graupel.Keygen.Quantum.Statement.Claim
import Graupel.Keygen.Quantum.Proof.Game.CodeNet
import Graupel.Keygen.Quantum.Proof.Named
/-! # The game of all rounds passes calls -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Finset Function Common Common.Threshold Whole Links MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
open Program (rest rules)
open Links.Counts (both_ways calls_move few_sessions calls_closing paid Rates via_congr)
open Links.Join (asks)
open Claim (mark)
open Solvers (code outward)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

/-- The calls of the public oracles and of the engine's G. -/
def inner : (Own.Later J loads F Q).Z ⊕ (X ⊕ Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R) → Bool
  | .inl (.inl _) | .inr (.inl (.inr _)) => true | _ => false
variable {o : (Own.Later J loads F Q).Z ⊕ (X ⊕ Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R) → Bool} {m : ℕ}
theorem calls_net (pub : ∀ z, (o (.inl (.inl z))).toNat ≤ m)
    (late : ∀ x u, ((wire J.late T N C loads F).answer x u).Calls (fun z => o (.inl z)) m)
    (early : ∀ s y t, (∀ x, y ≠ .inl (.base x)) → (net (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl y) t).Calls o m)
    (further : ∀ z, (o (.inr (.inl (.inl z)))).toNat ≤ m) (s y t) :
    (net (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) y t).Calls o m := by
  rcases y with (y | y) | z
  · cases y with
    | base x =>
      rw [net_base]; split_ifs with u
      swap; · trivial
      refine .map ((Prog.Calls.via (k := 1) (o := fun z => o (.inl z)) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le)
      rcases x with (z | _ | ⟨a, x⟩) | x
      · exact ⟨pub z, fun _ => trivial⟩
      · trivial
      · refine .map ?_
        dsimp only; split; exacts [.ite (late ..).map trivial, trivial]
      · exact nomatch u
    | _ => exact early _ _ _ nofun
  · exact early _ _ _ nofun
  · exact ⟨further z, fun _ => trivial⟩
theorem quiet_entry (v e k) : ((Own.Later J loads F Q).enter v e k).Calls (fun _ => true) 0 :=
  both_ways (P := (Prog.Calls _ · 0)) (fun _ => .map (.map (.ite trivial trivial))) trivial
theorem net_inner (s y t) : (net (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) y t).Calls inner 8960 :=
  calls_net L n (fun _ => show 1 ≤ 8960 by decide)
    (fun x u => (calls_move (a := 1) (b := 0) (d := 0) (e := 0) (k := 1) (n := 8960) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]) le_rfl x u).mono (by split <;> decide))
    (fun s y t hy => (calls_other _ _ _ _ _ quiet_entry hy t (hashes_lines ..) (fun _ => id) fun _ => id).mono (by decide))
    (fun _ => Nat.zero_le _) s y t
theorem net_other (s y t) : (net (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) y t).Calls (!inner ·) 1280 :=
  calls_net L n (fun _ => Nat.zero_le _)
    (fun x u => (calls_move (a := 0) (b := 1) (d := 1) (e := 1) (k := 257) (n := 385) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]) (by decide) x u).mono (by split <;> decide))
    (fun s y t hy => calls_other _ _ _ _ _ quiet_entry hy t (reads_lines ..) (fun _ => id) fun _ => id)
    (fun _ => (Bool.toNat_le _).trans (by decide)) s y t
attribute [local irreducible] net Program.held Program.unlisted constants
theorem calls_host {c} (base : ∀ s y t, (net (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) y t).Calls o m)
    (tag : ∀ i x, (o (.inr (.inr (i, .inl x)))).toNat ≤ c) (s y t) : (host (RX := RX) J loads F Q L n s y t).Calls o (m + N * c) := by
  unfold host; split
  · obtain ⟨⟨w, k⟩, p⟩ := t
    rw [Own.host]
    split
    swap; · trivial
    split
    swap; · trivial
    refine both_ways (P := (Prog.Calls o · _)) (fun _ => ?_) trivial
    refine (WireKeys.calls_mapM (k := c) (fun _ => Prog.Calls.map ?_) _).bind_le (b := 0) (fun _ => trivial) ?_
    · exact .ite trivial ⟨tag .., fun _ => trivial⟩
    · rw [length_sort]
      exact le_add_left (Nat.mul_le_mul_right _ (card_erase_le.trans (by simp)))
  · trivial
  · split; exacts [((base ..).mono le_self_add).map, trivial]
  · exact ((base ..).mono le_self_add).map
theorem leaves_host (s y) (t : Own.State J loads F Q) (i : t.1.2.1.2.length ≤ Q) :
    Leaves (fun r => r.2.1.2.1.2.length ≤ Q) (host (RX := RX) J loads F Q L n s y t) := by
  have base (x u) (i : u.2.1.2.length ≤ Q) := leaves_net (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) few_sessions x u i
  unfold host; split
  · obtain ⟨⟨w, k⟩, p⟩ := t
    rw [Own.host]
    split
    swap; · exact i
    split
    swap; · exact i
    refine both_ways (P := Leaves _) (fun _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_) i
    refine both_ways (P := fun r : _ × Own.State J loads F Q => r.2.1.2.1.2.length ≤ Q) (fun _ => ?_) i
    simp only [Own.seat, List.length_map]
    split_ifs with u
    exacts [by simpa using u.2, i]
  · exact i
  · split; exacts [Hop.leaves_bind (base _ _ i) fun _ => id, i]
  · exact Hop.leaves_bind (base _ _ i) fun _ => id
attribute [local semireducible] net in
theorem host_marked (s x t) (hx : mark x) : ∃ f, Law.Plain inner f 1 ∧ host (RX := RX) J loads F Q L n s x t = (·, t) <$> f := by
  rcases x with ((x | _ | _ | _ | _ | y | _) | y) | _ <;> try cases hx
  · rcases x with (z | _ | _) | _ <;> try cases hx
    refine ⟨.ask (.inl (.inl z)) fun r => .ret (some r), ⟨rfl, one_pos, fun _ => trivial⟩, ?_⟩
    show _ <$> net J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl (.inl (.base (.inl (.pub z))))) t.1 = _
    rw [net_base, if_pos (by rfl)]; rfl
  · exact ⟨.ask (.inr (.inl (.inr (.inl y)))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.inr (.inl (.inr (.inr y)))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
attribute [local irreducible] host Program.Fixed.start
theorem is_code : Is (coded (code J loads F Q L n RX)) (code J loads F Q L n RX).run mark inner 0 (8960 + 4 * Q) (1280 + N) := by
  refine .coded _ (B := fun u => u.2.1.2.1.2.length ≤ Q) (B' := fun _ => True) (fun x u hx => ?_)
    (fun _ => Law.spends_map.2 (Law.spends_of_calls (Apart.constants_free _).law (Nat.zero_le _) fun _ _ _ => Nat.zero_le _))
    (fun x u _ i => Law.spends_map.2 (Hop.spends_of ((calls_host L n (c := 0) (net_inner L n) (fun _ _ => le_rfl) _ _ _).mono le_self_add).law
      (leaves_host L n _ _ _ i)))
    (fun a u i => ((calls_closing (l := 1) (fun _ => le_rfl) a _).map.mono ?_).law)
    (fun _ => Law.spends_map.2 (Law.spends_of_calls (Apart.constants_free _).law (Nat.zero_le _) fun _ _ _ => trivial))
    (fun x u _ _ => Law.spends_map.2 (Law.calls_iff.1 ((calls_host L n (c := 1) (net_other L n) (fun _ _ => le_rfl) _ _ _).mono (by omega)).law))
    (fun a u _ => ((calls_closing (l := 0) (fun _ => le_rfl) a _).map.mono (by simp)).law)
  · obtain ⟨f, a, e⟩ := host_marked (RX := RX) L n u.1 x u.2 hx
    exact ⟨f, a, by simp only [code, e, Functor.map_map]; rfl⟩
  · have := Nat.mul_le_mul_right (1 * 4) i
    omega
theorem reading_code (A : Player J loads F Q RX) : ((code J loads F Q L n RX).run A ()).via outward = reading L n A := by
  refine via_congr (fun y => ?_) ((Law.map_bind ..).trans (congrArg (Prog.bind _) (funext fun s => ?_)))
  · rcases y with (_ | _ | _) | (_ | _ | _) | _ <;> rfl
  · exact (Quantum.Lifting.carried (host J loads F Q L n) s (A ((), s)) _ (code J loads F Q L n RX).last).symm
/-- **The game passes each call in superposition to one oracle.** -/
theorem is_reading : Is (Solvers.reading J loads F Q L n RX) (fun (A : Player J loads F Q RX) _ => reading L n A) mark (onBelow (onBelow Sum.isLeft)) 0
    (8960 + 4 * Q) (1281 + N) := by
  refine (((is_code (J := J) (loads := loads) (F := F) (Q := Q) (RX := RX) L n).comp
    (.renamed (g := outward) (o' := onBelow (onBelow Sum.isLeft)) (w := 0) (m := 1) ?_ ?_ ?_)).congr fun A _ => reading_code L n A).mono le_rfl
    (by omega) (by omega)
  · rintro ((_ | _ | _) | (_ | _ | ⟨_ | _, _⟩) | _) hx <;> first | cases hx; done | exact ⟨rfl, one_pos, fun _ => trivial⟩
  · rintro ((_ | _ | _) | (_ | _ | _) | _) hx <;> first | exact absurd rfl hx | exact ⟨le_rfl, fun _ => trivial⟩
  · rintro ((_ | _ | _) | (_ | _ | _) | _) hx <;> first | exact absurd rfl hx | exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Quantum.Game
