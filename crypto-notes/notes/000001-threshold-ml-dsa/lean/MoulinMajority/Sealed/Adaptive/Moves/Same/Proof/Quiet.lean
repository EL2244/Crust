import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Values
import MoulinMajority.Sessions.NoDraws
/-! # The answers to a machine draw nothing -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
open MoulinMajority.Sessions (Still)
open Shared.Games
variable {G : Setup} {C : Finset (Party G)}

theorem quiet_list {Q α β : Type} {R : Q → Type} {f : α → Prog Q R β} (h : ∀ a, Still (f a)) (l : List α) : Still (l.mapM f) := ⟨noDraw_list (fun a => (h a).1) l⟩
theorem quiet_want₀ (i : Party G) (keys hedge) (x : MoulinMajority.Sealed.OnBytes.Want (G.static C)) : Still (x.real i keys hedge) := by
  have a (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) : Still (MoulinMajority.Sealed.OnBytes.at' x) := ⟨fun _ => trivial⟩
  cases x with
  | ora => exact ⟨fun _ => trivial⟩
  | hash | pub | runKey | tag => exact a _
  | nonce => exact (a _).bind fun _ => a _
  | seeds => exact (a _).bind fun _ => (a _).bind fun _ => a _
  | check | expects => exact (a _).map _
  | due => exact (quiet_list (fun _ => by exact a _) _).map _
  | close =>
    refine (quiet_list (fun _ => by exact a _) _).bind fun _ => (quiet_list (fun _ => by exact a _) _).bind fun _ => ?_
    dsimp only; split_ifs
    exacts [(quiet_list (fun _ => by exact a _) _).bind fun _ => (a _).bind fun _ => .ret _, (Still.ret _).bind fun _ => (a _).bind fun _ => .ret _]
theorem quiet_want (i : Party G) (keys hedge) (x : Want G) : Still (x.real i keys hedge) := by
  have a (x : Point G) : Still (at' x) := ⟨fun _ => trivial⟩
  cases x with
  | ora => exact ⟨fun _ => trivial⟩
  | hash | pub | runKey | tag => exact a _
  | nonce => exact (a _).bind fun _ => a _
  | seeds => exact (a _).bind fun _ => (a _).bind fun _ => a _
  | check | expects => exact (a _).map _
  | due => exact (quiet_list (fun _ => by exact a _) _).map _
  | close =>
    refine (quiet_list (fun _ => by exact a _) _).bind fun _ => (quiet_list (fun _ => by exact a _) _).bind fun _ => ?_
    dsimp only; split_ifs
    exacts [(quiet_list (fun _ => by exact a _) _).bind fun _ => (a _).bind fun _ => .ret _, (Still.ret _).bind fun _ => (a _).bind fun _ => .ret _]
theorem quiet_fn₀ (f : Fun) : Still (MoulinMajority.Sealed.OnBytes.Moves.Making.fn (G := G.static C) f) := ⟨fun _ => trivial⟩
theorem quiet_drawn₀ (f h) : Still (MoulinMajority.Sealed.OnBytes.Moves.Making.drawnAt (G := G.static C) f h) := by cases f; exacts [.ret _, (quiet_fn₀ _).map _]
theorem quiet_value₀ (T : MoulinMajority.Sealed.OnBytes.Moves.Making.Site) (pk) (x : MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C)) : Still (T.value pk x) := by
  have other : Still ((T.input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => MoulinMajority.Sealed.OnBytes.Moves.Making.cutSpot x (MoulinMajority.Sealed.OnBytes.bytesOf f y)) <$> MoulinMajority.Sealed.OnBytes.Moves.Making.fn f : MoulinMajority.Sealed.OnBytes.Moves.Making.Octets (G.static C) x.Ans) := by
    cases T.input pk x
    exacts [⟨fun _ => trivial⟩, (quiet_fn₀ _).map _]
  cases x with
  | streams => exact ⟨fun _ => ((quiet_list (fun u => ((quiet_drawn₀ ..).map _).bind fun _ => (quiet_drawn₀ ..).map _) _).bind fun _ => .ret _).1⟩
  | dither =>
    rw [MoulinMajority.Sealed.OnBytes.Moves.Making.Site.value]; split_ifs
    exacts [.each fun _ => quiet_fn₀ _, ⟨fun _ => trivial⟩]
  | _ => exact other
theorem quiet_more₀ (pk : Party G → Bytes) (cx top) (x : MoulinMajority.Sealed.OnBytes.Moves.More (G.static C)) : Still (MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore pk cx top x) := by
  have other : Still ((MoulinMajority.Sealed.OnBytes.Moves.Making.further pk cx top x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => MoulinMajority.Sealed.OnBytes.Moves.Making.cutMore x (MoulinMajority.Sealed.OnBytes.bytesOf f y)) <$> MoulinMajority.Sealed.OnBytes.Moves.Making.fn f : MoulinMajority.Sealed.OnBytes.Moves.Making.Octets (G.static C) x.Ans) := by
    cases MoulinMajority.Sealed.OnBytes.Moves.Making.further pk cx top x
    exacts [⟨fun _ => trivial⟩, (quiet_fn₀ _).map _]
  cases x with
  | wide => exact .each fun _ => quiet_fn₀ _
  | pad => exact ⟨fun _ => ((quiet_drawn₀ ..).bind fun _ => (quiet_drawn₀ ..).bind fun _ => .ret _).1⟩
  | _ => exact other
theorem quiet_oracle₀ (T : MoulinMajority.Sealed.OnBytes.Moves.Making.Site) (pk cx top) (z : MoulinMajority.Sealed.OnBytes.Moves.Oracle (G.static C)) : Still (T.oracle pk cx top z) := by
  rcases z with (z | x) | x
  exacts [⟨fun _ => trivial⟩, quiet_value₀ .., quiet_more₀ ..]
theorem quiet_real₀ (i : Party G) (spare hedge) (x : MoulinMajority.Sealed.OnBytes.Moves.Wish (G.static C)) : Still (x.real i spare hedge) := by
  have a (x : MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C)) : Still (MoulinMajority.Sealed.OnBytes.Moves.point x) := ⟨fun _ => trivial⟩
  have m (x : MoulinMajority.Sealed.OnBytes.Moves.More (G.static C)) : Still (MoulinMajority.Sealed.OnBytes.Moves.more x) := ⟨fun _ => trivial⟩
  have k (x : MoulinMajority.Sealed.OnBytes.Moves.Kem (G.static C)) : Still (MoulinMajority.Sealed.OnBytes.Moves.kem x) := ⟨fun _ => trivial⟩
  have key (j h) : Still (MoulinMajority.Sealed.OnBytes.Moves.keyOf (G := G.static C) i spare j h) := by
    cases h
    exacts [.ret _, (k _).bind fun _ => (m _).bind fun _ => (k _).bind fun _ => (m _).bind fun _ => .ret _]
  have sec (s) : Still (MoulinMajority.Sealed.OnBytes.Moves.secretOf (G := G.static C) i hedge s) := (a _).bind fun _ => a _
  cases x with
  | old κ x =>
    refine (quiet_list (fun j => (key j (κ j)).map _) _).bind fun _ => (quiet_want₀ _ _ _ x).via fun z => ?_
    rcases z with z | z
    exacts [⟨fun _ => trivial⟩, (a _).map _]
  | cts => exact a _
  | send => exact (sec _).bind fun _ => (m _).bind fun _ => k _
  | flow => exact (key ..).bind fun _ => (a _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => .ret _
  | wide => exact (sec _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => (m _).map _
  | context => exact m _
theorem quiet_use₀ (K) (i : Party G) (x b) : Still (MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse.use (G := G.static C) K i x b) := by
  rcases x with z | _ | _
  exacts [⟨fun _ => trivial⟩, .ret _, .ret _]
theorem quiet_order₀ (pk : Party G → Bytes) (cx i l b) : Still (MoulinMajority.Sealed.OnBytes.Moves.Making.order (G := G.static C) pk cx i l b) := by
  cases b with
  | «open» p task period seed joins =>
    have key (k) : Still (MoulinMajority.Sealed.OnBytes.Moves.Making.keyHash (G := G.static C) k) := Still.bind (p := (.ask (.inl (.a _)) .ret : MoulinMajority.Sealed.OnBytes.Moves.Making.Octets (G.static C) Mat)) ⟨fun _ => trivial⟩ fun _ =>
      (quiet_fn₀ _).bind fun _ => (quiet_fn₀ _).map _
    rw [MoulinMajority.Sealed.OnBytes.Moves.Making.order]; unfold MoulinMajority.Sealed.OnBytes.Moves.Making.startOn
    repeat' first | exact .ret _ | exact (key _).map _ | split
  | feed p y => cases y <;> exact .ret _
  | file => exact (quiet_fn₀ _).map _
  | _ => exact .ret _
theorem quiet_cohorts₀ (T : MoulinMajority.Sealed.OnBytes.Moves.Making.Site) (pk : Party G → Bytes) : Still (T.cohorts (G := G.static C) pk) :=
  (Still.each (α := Dig) fun j => by exact quiet_fn₀ (hashIn "cohort" [T.bytes (G := G.static C) pk (G.committee j)])).map _
theorem quiet_fn (f : Fun) : Still (Making.fn (G := G) f) := ⟨fun _ => trivial⟩
theorem quiet_drawn (f h) : Still (Making.drawnAt (G := G) f h) := by cases f; exacts [.ret _, (quiet_fn _).map _]
theorem quiet_value (T : Making.Site) (pk) (x : Spot G) : Still (T.value pk x) := by
  have other : Still ((T.input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => Making.cutSpot x (bytesOf f y)) <$> Making.fn f : Making.Octets G x.Ans) := by
    cases T.input pk x
    exacts [⟨fun _ => trivial⟩, (quiet_fn _).map _]
  cases x with
  | streams => exact ⟨fun _ => ((quiet_list (fun u => ((quiet_drawn ..).map _).bind fun _ => (quiet_drawn ..).map _) _).bind fun _ => .ret _).1⟩
  | dither =>
    rw [Making.Site.value]; split_ifs
    exacts [.each fun _ => quiet_fn _, ⟨fun _ => trivial⟩]
  | _ => exact other
theorem quiet_more (pk : Party G → Bytes) (cx) (x : More G) : Still (Making.valueMore pk cx x) := by
  have other : Still ((Making.further pk cx x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => Making.cutMore x (bytesOf f y)) <$> Making.fn f : Making.Octets G x.Ans) := by
    cases Making.further pk cx x
    exacts [⟨fun _ => trivial⟩, (quiet_fn _).map _]
  cases x with
  | wide => exact .each fun _ => quiet_fn _
  | pad => exact ⟨fun _ => ((quiet_drawn ..).bind fun _ => (quiet_drawn ..).bind fun _ => .ret _).1⟩
  | _ => exact other
theorem quiet_oracle (T : Making.Site) (pk cx) (z : Oracle G) : Still (T.oracle pk cx z) := by
  rcases z with (z | x) | x
  exacts [⟨fun _ => trivial⟩, quiet_value .., quiet_more ..]
theorem quiet_real (i : Party G) (spare hedge) (x : Wish G) : Still (x.real i spare hedge) := by
  have a (x : Spot G) : Still (point x) := ⟨fun _ => trivial⟩
  have m (x : More G) : Still (more x) := ⟨fun _ => trivial⟩
  have k (x : Kem G) : Still (kem x) := ⟨fun _ => trivial⟩
  have key (j h) : Still (keyOf (G := G) i spare j h) := by
    cases h
    exacts [.ret _, (k _).bind fun _ => (m _).bind fun _ => (k _).bind fun _ => (m _).bind fun _ => .ret _]
  have sec (s) : Still (secretOf (G := G) i hedge s) := (a _).bind fun _ => a _
  cases x with
  | old κ x =>
    refine (quiet_list (fun j => (key j (κ j)).map _) _).bind fun _ => (quiet_want _ _ _ x).via fun z => ?_
    rcases z with z | z
    exacts [⟨fun _ => trivial⟩, (a _).map _]
  | cts => exact a _
  | send => exact (sec _).bind fun _ => (m _).bind fun _ => k _
  | flow => exact (key ..).bind fun _ => (a _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => .ret _
  | wide => exact (sec _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => (m _).map _
  | context => exact m _
theorem quiet_use (K) (i : Party G) (x b) : Still (Purse.use K i x b) := by
  rcases x with z | _ | _
  exacts [⟨fun _ => trivial⟩, .ret _, .ret _]
theorem quiet_order (pk : Party G → Bytes) (cx i l b) : Still (Making.order (G := G) pk cx i l b) := by
  cases b with
  | «open» p task period seed joins =>
    have key (k) : Still (Making.keyHash (G := G) k) := Still.bind (p := (.ask (.inl (.a _)) .ret : Making.Octets G Mat)) ⟨fun _ => trivial⟩ fun _ =>
      (quiet_fn _).bind fun _ => (quiet_fn _).map _
    rw [Making.order]; unfold Making.startOn
    repeat' first | exact .ret _ | exact (key _).map _ | split
  | feed p y => cases y <;> exact .ret _
  | file => exact (quiet_fn _).map _
  | _ => exact .ret _
theorem quiet_cohorts (T : Making.Site) (pk : Party G → Bytes) : Still (T.cohorts (G := G) pk) :=
  (Still.each (α := Dig) fun j => by exact quiet_fn (hashIn "cohort" [T.bytes (G := G) pk (G.committee j)])).map _
theorem quiet_noting (T : MoulinMajority.Sealed.OnBytes.Moves.Making.Site) (pk cx) (z : MoulinMajority.Sealed.OnBytes.Moves.Oracle (G.static C)) (l) : Still (T.serve pk cx z l) := by
  rcases z with z | x
  · exact (quiet_oracle₀ ..).map _
  cases x with
  | context =>
    rw [MoulinMajority.Sealed.OnBytes.Moves.Making.Site.serve]; split_ifs
    exacts [(quiet_fn₀ _).map _, (quiet_more₀ ..).map _]
  | _ => exact (quiet_oracle₀ ..).map _
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
