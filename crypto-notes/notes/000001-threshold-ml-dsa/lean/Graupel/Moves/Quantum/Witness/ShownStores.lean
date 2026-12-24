import Graupel.Moves.Quantum.Witness.ShownBox
/-! # The stores on the box, for the calls of a greeting and one look -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold Adaptive.Tables
open Graupel.Reshare.Moves.Control.Paths
variable {E : Evaluator} {α : Type} {σ : Seeded showing} (pub : (toyBox σ).Public) (back : Bool)

theorem only_secret {L : Line} {kem : Kem} {Z : Type} {R : Z → Type} {C : Z → Prop} {read : (z : Spot L kem.CT) → Prog Z R z.Ans}
    (all : ∀ z, Only C (read z)) (v h k x) : Only C ((tabled read).secret v h k x) := by
  have base (c) (x : PrfInput) : Only C (match x with
      | .pad i j k x => Wide.part k <$> read (.pad c ((k, x), i, j)) | .gate i j d l => read (.gate ((i, j), d, l))
      | .coins i s u x => read (.coins ⟨c, i, s, u, x⟩) : Prog _ _ x.Ans) := by
    cases x
    exacts [(all _).map, all _, all _]
  have own := all (.own (.inl (.inr h, x)))
  have pick {β : Type} {c : Prop} [Decidable c] {p q : Prog Z R β} (a : Only C p) (b : Only C q) : Only C (if c then p else q) := by
    split_ifs; exacts [a, b]
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;> first
    | exact own | exact pick (base ..) own | exact pick (all _) own | exact all _
def Other {G : Type} (x : (toyBox σ).Call G) : Prop := ∃ y, x = .other y
def Single : PrfIn Key → Prop | .draw .. | .capsule .. => True | _ => False
variable (t : Shell showing (L := singles) fun _ => 1)
theorem only_read (s ek u k x) (one : Single x) : Only Other (supply (shelled pub t) s ek (.prf u k x) t.v) := by
  have all (z) : Only Other (spot (σ := σ) z) := only_call ⟨_, rfl⟩
  have a (k) : Only Other ((shelled pub t).pub k x) := by cases x <;> first | exact one.elim | exact all _
  have b (v h k) : Only Other ((shelled pub t).secret v h k x) := by
    unfold shelled
    dsimp only
    split_ifs
    · cases x <;> first | exact one.elim | exact only_secret all .. | skip
      dsimp only
      generalize Option.bind _ _ = o
      cases o
      exacts [only_secret all .., only_pure]
    · exact a k
  have c (v : Vault singles showing) : Only Other (v.ask (shelled pub t) k x) := by
    unfold Vault.ask
    cases v.shown k x
    exacts [(a k).map, (b ..).map]
  unfold supply Vault.read
  dsimp only
  split
  · split_ifs
    exacts [(b ..).map, (b ..).map, (c _).map]
  · exact (c _).map
theorem read_keeps {L : Line} {kem : Kem} {Z : Type} {R : Z → Type} (m : Means L kem R) (v : Vault L kem) (s ek u k x d) :
    Leaves (fun y => y.2.fallen = v.fallen ∧ y.2.toward d = v.toward d) (supply m s ek (.prf u k x) v) := by
  unfold supply Vault.read Vault.ask
  dsimp only
  split
  · split_ifs
    · exact Leaves.map _ (.of_forall (fun _ => ⟨rfl, rfl⟩) _)
    · exact Leaves.map _ (.of_forall (fun _ => by simp [Vault.note, Vault.toward]) _)
    · exact Leaves.map _ (Leaves.map _ (.of_forall (fun _ => by simp [Vault.note, Vault.toward]) _))
  · exact Leaves.map _ (Leaves.map _ (.of_forall (fun _ => by simp [Vault.note, Vault.toward]) _))
/-- The calls to the stores: the change, draws, one capsule for the old signer, and a look under this capsule. The state says
whether the capsule was made and whether the look was taken. -/
def hatch (c : Key) : Rule (Two (Hatch.Reply (L := singles) (kem := showing)) Oracles.Ans) (Bool × Bool) := ⟨fun
    | .inr _ | .inl (.inl (.pick _)) | .inl (.inl (.key _ _ (.draw ..))) => fun _ => True
    | .inl (.inl (.key _ _ (.send _ _ _ _ _ dest))) => fun a => dest = (0, 0) ∧ a.1 = false
    | .inl (.inr z) => fun _ => z = (c, .pair 0 0 0 c c)
    | _ => fun _ => False, fun
    | .inl (.inl (.key _ _ (.send ..))) => fun a r a' => r = c ∧ a' = (true, a.2)
    | .inl (.inr _) => fun a _ a' => a' = (a.1, true)
    | _ => fun a _ a' => a' = a⟩
def Calm (a : Bool × Bool) (t : Shell showing (L := singles) fun _ => 1) (b : Bool) : Prop :=
  t.v.fallen = ∅ ∧ (t.coins = fun _ => none) ∧ (a.1 = false → t.v.toward (0, 0) = 0) ∧ b = a.2
abbrev looking (G : Type) (RG : G → Type) : Rule (Box.Call.Reply (toyBox σ) RG) Bool :=
  spying RG (pub.2 (slotOf 0)) fun y : Twin showing => sentIn y.input = some (pub.2 (slotOf 0))
variable {t}
theorem walk_prf {s ek u k x last b} (one : Single x) : Walk (looking pub _ _) (needs pub back s ek (.prf u k x) (t, last)) b fun y =>
    y.2 = b ∧ y.1.2.1.v.fallen = t.v.fallen ∧ y.1.2.1.coins = t.coins ∧ y.1.2.1.v.toward (0, 0) = t.v.toward (0, 0) := by
  have := ((only_read pub t s ek u k x one).keeps (u := looking pub _ _) (I := (· = b)) (by
    rintro _ _ ⟨y, rfl⟩ rfl; exact ⟨.inl ⟨_, rfl⟩, fun _ _ => id⟩) rfl).leaves (read_keeps _ _ s ek u k x (0, 0))
  cases x <;> first | exact one.elim | (cases u <;> exact Walk.map (this.mono fun _ a => ⟨a.1, a.2.1, rfl, a.2.2⟩))
theorem walk_shells (F : Prims E singles showing.CT) {x a b} (calm : Calm a t b) (pre : (hatch (pub.2 (slotOf 0))).pre (.inl x) a) :
    Walk (looking pub _ _) (shells pub back F x t) b fun y => ∃ a', (hatch (pub.2 (slotOf 0))).rel (.inl x) a y.1.1 a' ∧ Calm a' y.1.2 y.2 := by
  obtain ⟨none', coins, fresh, rfl⟩ := calm
  rcases x with (⟨d, ek, x⟩ | _ | _ | _ | _) | z
  all_goals first | exact False.elim pre | skip
  · cases x
    all_goals first | exact False.elim pre | skip
    · obtain ⟨_, _, e⟩ := store_draw (F := F) d.2 _ _ _ _ (t.v.ring d)
      unfold shells
      dsimp only
      rw [e]
      exact Walk.map (Walk.bind (walk_prf pub back trivial) fun y h => ⟨a, rfl, h.2.1.trans none', h.2.2.1.trans coins,
        fun f => h.2.2.2.trans (fresh f), h.1⟩)
    · obtain ⟨rfl, f⟩ := pre
      obtain ⟨_, _, e⟩ := store_coins (F := F) d.2 _ _ _ _ _ (0, 0) (t.v.ring d)
      unfold shells
      dsimp only
      rw [e]
      refine Walk.map (Walk.bind (walk_prf pub back trivial) ?_)
      rintro ⟨⟨u, t', last⟩, _⟩ ⟨rfl, h₁, h₂, h₃⟩
      refine walk_bind.2 ?_
      unfold needs
      dsimp only at h₁ h₂ h₃ ⊢
      rw [dif_pos ⟨by simp [h₁, none'], by simp [h₃, fresh f]⟩]
      refine ⟨_, ⟨congrArg pub.2 ?_, rfl⟩, h₁.trans none', h₂.trans coins, nofun, rfl⟩
      obtain ⟨c, e⟩ := slots_onto ⟨(0, 0), t'.v.toward (0, 0), by simp [h₃, fresh f]⟩
      obtain rfl : c = 0 := congrArg (·.1.1) e
      exact e.symm
  · exact ⟨a, rfl, none', coins, fresh, rfl⟩
  · obtain rfl : z = _ := pre
    have shown : t.v.shown (pub.2 (slotOf 0)) (.pair 0 0 0 (pub.2 (slotOf 0)) (pub.2 (slotOf 0))) = none :=
      List.findSome?_eq_none_iff.2 fun e _ => by split <;> simp [Vault.Hidden, none']
    unfold shells Vault.peek
    dsimp only
    rw [shown]
    show Walk _ (_ <$> plain pub t _ _) _ _
    unfold plain
    rw [List.find?_eq_none.2 fun _ _ => by simp [coins]]
    exact ⟨.inr ⟨_, rfl, rfl⟩, fun _ _ e => ⟨_, rfl, none', coins, fresh, e⟩⟩
/-- The host low answers the players from the stores on the box and from the environment. -/
def Low (F : Prims E singles showing.CT) (low : (y : Hatch singles showing ⊕ Oracles) → (Shell showing (L := singles) fun _ => 1) →
    Wider (L := singles) σ (fun _ => 1) (Two Hatch.Reply Oracles.Ans y × Shell showing (L := singles) fun _ => 1)) : Prop :=
  (∀ x t, low (.inl x) t = (shells pub back F x t).via (widen σ _)) ∧ ∀ z t, low (.inr z) t = (·, t) <$> call (Box.Call.other (Sum.inr z))
variable {pub back} in
theorem Low.walk {F : Prims E singles showing.CT} {low} (is : Low pub back F low) {p : Prog _ (Two Hatch.Reply Oracles.Ans) α} {a b P}
    (h : Walk (hatch (pub.2 (slotOf 0))) p a P) (calm : Calm a t b) :
    Walk (looking pub _ _) (p.serve low t) b fun y => ∃ a', P (y.1.1, a') ∧ Calm a' y.1.2 y.2 := by
  refine Walk.serve' ?_ h calm
  rintro (x | z) a t b calm pre
  · rw [is.1]
    refine (Walk.via (Sim := Eq) ?_ (walk_shells pub back F calm pre) rfl).mono fun _ ⟨_, h, e⟩ => e ▸ h
    rintro _ b _ rfl (⟨y, rfl⟩ | ⟨y, rfl, o⟩)
    exacts [⟨.inl ⟨_, rfl⟩, fun _ _ e => ⟨_, rfl, e.symm⟩⟩, ⟨.inr ⟨_, rfl, o⟩, fun _ _ e => ⟨_, rfl, e.symm⟩⟩]
  · rw [is.2]
    exact ⟨.inl ⟨_, rfl⟩, fun _ _ e => ⟨a, rfl, e ▸ calm⟩⟩
end Graupel.Reshare.Moves.Steady.Control
