import ExactSeeds.Robust.Proof.LuckDefs
import ExactSeeds.Robust.Proof.LuckMemory
/-! The calls on names and chains that the order of acts makes. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine
open RobustTools (Checks)
open SlotRuns.Proof (quiet_then quiet_fold quiet_each)
section Front
variable {X : Setup} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool}

theorem quiet_challenges {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls o 0) (pk : Online.Key) (r : Request X.Γ)
    (v : List Reply) : (challenges hash pk r v).Calls o 0 := by
  unfold challenges
  split
  · exact quiet_then (.digest hh _ _) fun _ => (quiet_each fun _ => .challengeOf hh _ _).map
  · trivial
theorem quiet_talk {G : Checks} {Dg : Type} (S : G.Statement) {hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)}
    {next : G.Talk → Prog Q R G.Part} (hh : ∀ r g e, (hash r g e).Calls o 0) (hn : ∀ t, (next t).Calls o 0) (n g t) :
    (Checks.talk S hash next n g t).Calls o 0 := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact quiet_then (hn t) fun _ => quiet_then (hh ..) fun _ => .ite trivial (ih _ _)

variable (o) in
/-- The side makes no marked call. -/
structure Quiet (side : X.G.Side X.ρ Q R τ) : Prop where
  rules : ∀ y x, (side.rules y x).Calls o 0
  sends : ∀ m i u l x, (side.sends m i u l x).Calls o 0
  commits : ∀ m i u y x, (side.commits m i u y x).Calls o 0
  reveals : ∀ i g r x, (side.reveals i g r x).Calls o 0
  passes : ∀ i g E x, (side.passes i g E x).Calls o 0
  proves : ∀ m j st S x, (side.proves m j st S x).Calls o 0
  answers : ∀ m l y sm x, (side.answers m l y sm x).Calls o 0

variable {oracle : (z : X.G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {side : X.G.Side X.ρ Q R τ}
theorem quiet_closes (hs : Quiet o side) (m i au n x) : (closes side m i au n x).Calls o 0 :=
  Prog.Calls.map (.ite trivial (hs.rules _ _).map)
theorem quiet_speaks (hs : Quiet o side) (m i n u l root x) : (speaks pk side m i n u l root x).Calls o 0 := by
  refine quiet_then (hs.sends ..) fun _ => .ite (quiet_then (hs.reveals ..) fun _ => ?_) (quiet_then ?_ fun _ => trivial)
  · split
    exacts [trivial, quiet_closes hs ..]
  · cases u.check pk.2
    exacts [trivial, hs.commits ..]
theorem takes_calls (ho : ∀ z, (oracle z).Calls o (giving z).toNat) (hh : ∀ x, (hash x).Calls o 0) (hs : Quiet o side)
    (m i n u e root x) : (takes oracle hash pk side m i n u e root x).Calls o 1 := by
  refine (ho _).bind (b := 0) fun _ => .ite (quiet_closes hs ..) ?_
  split
  · exact .ite (quiet_closes hs ..) (quiet_speaks hs ..)
  · exact quiet_then (quiet_challenges hh ..) fun _ => .ite (quiet_closes hs ..)
      (quiet_then (quiet_fold (fun _ _ => hs.rules _ _) _ _) fun _ => .ite trivial (quiet_speaks hs ..))
theorem front_calls (ho : ∀ z, (oracle z).Calls o (giving z).toNat) (hh : ∀ x, (hash x).Calls o 0) (hs : Quiet o side)
    (x : X.In) (s : X.Mem × τ) :
    (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle hash pk side x s).Calls o (hashing x).toNat := by
  obtain ⟨m, s⟩ := s
  rcases x with (y | z) | x
  · exact y.elim
  · exact (ho z).map
  cases x
  case fix => exact .ite trivial trivial
  case plain x => cases x <;> first | exact (hs.rules _ _).map | trivial
  case offer => exact .ite trivial fun _ => trivial
  case go =>
    unfold front; dsimp only
    split
    · exact quiet_then (hs.rules _ _) fun _ => by split <;> trivial
    · trivial
  case verdict => exact quiet_then (hs.rules _ _) fun _ => by split <;> trivial
  case start =>
    refine .ite (quiet_then (hs.rules _ _) fun _ => ?_) trivial
    split
    · exact (ho _).bind (b := 0) fun _ => quiet_speaks hs ..
    · trivial
  case audit =>
    unfold front; dsimp only
    split
    · refine quiet_then (hs.rules _ _) fun _ => ?_
      split
      · exact (ho _).bind (b := 0) fun _ => quiet_speaks hs ..
      · trivial
    · trivial
  case reply i au n e root list =>
    unfold front; dsimp only
    split
    · refine .ite (quiet_then ?_ fun _ => .ite ((quiet_closes hs ..).mono (Nat.zero_le _)) (.ite trivial (takes_calls ho hh hs ..)))
        (takes_calls ho hh hs ..)
      cases list
      exacts [trivial, hs.passes ..]
    · trivial
  case account =>
    refine .ite (quiet_then (ho (.claim ..)) fun _ => ?_) trivial
    split
    · trivial
    · refine quiet_then (hs.proves ..) fun r => ?_
      obtain ⟨_ | t, x⟩ := r
      exacts [trivial, quiet_then (ho (.summary _)) fun _ => trivial]
  case answer => exact .ite (quiet_then (ho (.summary _)) fun _ => .ite (hs.answers ..).map trivial) trivial
end Front

variable {X : Setup} {μ : X.G.Streams}
theorem leftCall_calls (z : X.G.Hash) : (X.leftCall z).Calls marked (giving z).toNat := ⟨le_rfl, fun _ => trivial⟩
theorem quiet_boxed : Quiet marked (X.boxed μ) := by
  have code {α : Type} (p : X.G.tallies.Code α) : (p.via fun z => X.leftCall (.tally z)).Calls marked 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun z => leftCall_calls (.tally z)) (.none _ 0)
  refine ⟨fun _ _ => (memory_calls_none ..).map.map, fun _ _ _ _ _ => Prog.Calls.map ⟨le_rfl, fun _ => trivial⟩,
    fun _ _ _ _ _ => Prog.Calls.map (.ite ⟨le_rfl, fun _ => (code _).map⟩ trivial), fun _ _ _ _ => trivial,
    fun _ _ _ _ => (code _).map.map, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ => trivial⟩
  exact (quiet_talk _ (fun r g e => leftCall_calls (.fold r g e)) (fun _ => .sample _ 0) ..).map.map
theorem left_calls (x : X.In) (s) : (X.leftFront μ x s).Calls marked (hashing x).toNat :=
  front_calls (hash := fun y => pure (X.H y)) leftCall_calls (fun _ => trivial) quiet_boxed x s
theorem bound_hashing {E α} {B : X.G.Caller X.ρ (.plain X.H E) α} {n : Counts} (h : n.Bound B) : B.Calls hashing n.calls :=
  (h.chains.or h.steps).of_le fun x => by rcases x with (x | x) | x <;> cases x <;> simp [hashing, giving]
end ExactSeeds.Robust.Proof.Setup.Luck
