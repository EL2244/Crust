import ExactSeeds.SlotRuns.Witness.EngineOne
/-! # One slot: rounds and messages are those of `Shares`

On the engine with one slot, a party's view, points and streams are read as those of `Shares` by dropping the slot. Its message is then the
message of `Shares`, with no point for a bundle, and its view moves as the view of `Shares` moves. Each view, table of points and table of
streams of `Shares` is read from one on the slot. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness.Single
open Classical Finset Function Common

variable {Γ : Profile} {G : Shares.Engine Γ} [Fintype G.E] {zero : ∀ c, (G.pts c).Slot 0}
/-- A place of `Shares` on the one slot. -/
def spot : G.Spot → (single G zero).Spot | .plain c x => .plain c x | .level c t m => .level c t m | .opened c => .opened c ()
/-- A message or a reply. -/
def msg (e : (single G zero).Msg) : G.Msg := fun a => one (e a)
/-- The points of a holder. -/
def wires (w : (single G zero).Wires) : G.Wires := wire (w · · ())
/-- The streams, but for covers. -/
def streams (z : (single G zero).Streams) : G.Streams :=
  ⟨fun x U => one (z.mask x U), z.blind, fun r g l => msg (z.pad r g l), z.verdict, z.mac⟩
/-- The view of a run. -/
def sight (u : (single G zero).Sight) : G.Sight := ⟨u.req, u.view, u.sub, u.round, u.g, u.last, fun a => seen (u.seen a)⟩

theorem slotK_zero (c) : (single G zero).slotK c () = 0 := by cases c <;> exact map_zero _
theorem ptsK_eq (c) : (single G zero).ptsK c = G.ptsK c := by cases c <;> rfl
variable (A : Mat) (t : Vec 6 Fq) (w : (single G zero).Wires) (z : (single G zero).Streams) (u : (single G zero).Sight)
theorem hand_eq (x j) : hand (Engine.hand w z x (some j) ()) = Shares.Engine.hand (wires w) (streams z) x (some j) := by
  refine congrArg (Shares.Engine.Hand.mk _) (funext fun y => ?_)
  rcases y with ⟨_ | _ | _, _⟩ | ⟨c, _, _⟩ | c
  iterate 3 rfl
  all_goals
    simp only [Engine.hand, Engine.drawn, Engine.Spot.slot, Engine.Spot.pts, slotK_zero, ptsK_eq]
    rfl
theorem holds_iff (a) : ∀ x, u.Holds t a (spot x) ↔ (sight u).Holds t a x
  | .plain .two (.top ..) | .plain .two (.mark _) | .plain .short (.fetch ..) | .plain .short (.shift _) | .plain .long (.low _)
  | .plain .long (.band _) | .plain .long (.release _) | .level .. => Iff.rfl
  | .opened c => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, stands _ c h.1 none⟩⟩
theorem not_packed : ∀ x : (single G zero).Spot, ¬ x.Packed | .plain .. | .level .. | .opened .. => id
theorem senders_eq (a x) : u.senders t a (spot x) = (sight u).senders t a x := by
  unfold Engine.Sight.senders Shares.Engine.Sight.senders
  rw [if_neg (not_packed _)]
  refine if_congr (holds_iff t u a x) ?_ rfl
  rcases x with ⟨_ | _ | _, x⟩ | _ | _ <;> first | rfl | (cases x <;> rfl)
theorem level_ne {c y} (h : (sight u).level t c = some y) : c ≠ .long := by
  rintro rfl
  simp [Shares.Engine.Sight.level] at h
theorem part_eq (s : (single G zero).Seen) (h : (single G zero).Hands) (o) : ∀ c x,
    s.term A h o (.plain c x) () = (seen s).term A (hand (h ())) o (.plain c x) := fun c x => by
  rw [Engine.Seen.term, Engine.Seen.part, less_eq, Engine.Seen.crossAt, if_pos rfl, sub_zero, ← add_sub_assoc]
  cases c
  · cases x <;> exact congrArg (fun y => _ + y - _) (add_zero _)
  · cases x <;> exact congrArg (fun y => _ + y - _) (add_zero _)
  · rw [line_long]; cases x <;> rfl
/-- **Weighted terms match** at the places of a round. -/
theorem weighted_eq (j a x) (h : (sight u).Holds t a x) :
    one (Engine.weighted A t w z u j a) x = Shares.Engine.weighted A t (wires w) (streams z) (sight u) j a x := by
  have e := senders_eq t u a x
  have k := hand_eq w z (u.seen a).tag j
  rcases x with ⟨c, x⟩ | ⟨c, n, m⟩ | c <;>
    simp only [one, Engine.weighted, Shares.Engine.weighted, Fintype.sum_unique, PUnit.default_eq_unit] <;> rw [← e]
  · rw [part_eq, k]; cases c <;> rfl
  · simp only [Engine.Seen.term, Engine.Spot.slot, Engine.Spot.pts, slotK_zero, ptsK_eq, folded_eq _ _ _ _ _ (level_ne t u h.1), if_true]
    rw [k]
    exact congrArg (fun y => _ * (_ - y)) (congrArg (·.mask (.level c n m)) k)
  · simp only [Engine.Seen.term, Engine.Spot.slot, Engine.Spot.pts, slotK_zero, ptsK_eq, folded_eq _ _ _ _ _ h.1, if_true]
    rw [k]; rfl
theorem padding_eq (D j) : msg (Engine.padding t z u D j) = Shares.Engine.padding t (streams z) (sight u) D j := by
  funext a x
  have e := senders_eq t u a x
  cases x <;> simp only [msg, one, Engine.padding, Shares.Engine.padding, ← e] <;> rfl
theorem blinded_eq (k a v j c) : Engine.blinded A w z u k a v j c = Shares.Engine.blinded A (wires w) (streams z) (sight u) k a v j c := by
  simp only [Engine.blinded, Shares.Engine.blinded, Fintype.sum_unique, PUnit.default_eq_unit, slotK_zero, ptsK_eq]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [tested_eq, hand_eq]; rfl
theorem toward_eq (v j) : Engine.toward A t w z u v j = Shares.Engine.toward A t (wires w) (streams z) (sight u) v j := by
  funext c
  simp only [Engine.toward, Shares.Engine.toward, blinded_eq]
  rfl
/-- **The message is that of `Shares`.** On each view, table of points and table of streams, the message of a party and its values of Verdict
are those of `Shares` on what is read from them, and it has no point for a bundle. -/
theorem message_eq (j) : let m := Engine.message A t w z u j
    (msg m.1, m.2.1) = Shares.Engine.message A t (wires w) (streams z) (sight u) j ∧ m.2.2 = 0 ∧
      ∀ v, Engine.toward A t w z u v j = Shares.Engine.toward A t (wires w) (streams z) (sight u) v j := by
  refine ⟨Prod.ext (funext₂ fun a x => ?_) (funext fun v => ?_), funext₂ fun c n => if_neg ?_, fun v => toward_eq A t w z u v j⟩
  · have e := senders_eq t u a x
    have p := congrFun₂ (padding_eq t z u univ j) a x
    by_cases h : j ∈ (sight u).senders t a x
    · have k := weighted_eq A t w z u j a x (by_contra fun n => by simp [Shares.Engine.Sight.senders, n] at h)
      simp only [Shares.Engine.message, if_pos h, ← k, ← p]
      cases x <;> exact if_pos ⟨e ▸ h, id⟩
    · simp only [Shares.Engine.message, if_neg h]
      cases x <;> exact if_neg fun k => h (e ▸ k.1)
  · simp only [Engine.message, Shares.Engine.message, toward_eq]
    rfl
  · simp [Engine.Sight.bundle, Engine.Sight.packed]

theorem one_add (e e' : (single G zero).One) : one (e + e') = one e + one e' := funext fun x => by cases x <;> rfl
theorem on_eq (e : (single G zero).Msg) (a) : one (e.on a) = (msg e).on a := by
  unfold Engine.Msg.on Shares.Engine.Msg.on
  split_ifs
  exacts [rfl, funext fun x => by cases x <;> rfl]
theorem said_eq (e) : u.said t e = (sight u).said t (msg e) := by
  unfold Engine.Sight.said Shares.Engine.Sight.said
  simp only [← on_eq]
  rfl
theorem took_eq (e ch) : sight (u.took t e ch) = (sight u).took t (msg e) ch := by
  rw [Shares.Engine.Sight.took, ← said_eq]
  simp only [Engine.Sight.took, ← on_eq, sight, seen, one_add]
  rfl
theorem next_eq (e ch y) : sight (u.next t e ch y) = (sight u).next t (msg e) ch y := by
  simp only [Shares.Engine.Sight.next, ← took_eq]
  rfl
/-- **Views move as in `Shares`.** The step, the check, the places that a reply keeps, the replies to the schedule, the next view and the rules
for stopping are those of `Shares`. -/
theorem moves_eq (e ch y) : u.step t = (sight u).step t ∧ u.check t = (sight u).check t ∧ msg (u.keep t e) = (sight u).keep t (msg e) ∧
    u.said t e = (sight u).said t (msg e) ∧ u.replies t e ch = (sight u).replies t (msg e) ch ∧
    sight (u.next t e ch y) = (sight u).next t (msg e) ch y ∧ (u.Stops t y.2 ↔ (sight u).Stops t y.2) ∧
    (u.Goes t ↔ (sight u).Goes t) ∧ ∀ c, u.Tests t c ↔ (sight u).Tests t c := by
  refine ⟨rfl, rfl, funext₂ fun a x => ?_, said_eq t u e, ?_, next_eq t u e ch y, Iff.rfl, Iff.rfl, fun _ => Iff.rfl⟩
  · have h := holds_iff t u a x
    cases x <;> exact if_congr h rfl rfl
  · simp only [Shares.Engine.Sight.replies, ← took_eq, ← said_eq]
    rfl
/-- **Runs start as in `Shares`.** From memories with the same batches and digests, the first view is that of `Shares`, and so is the name of the
run but for its slots. -/
theorem first_eq {ρ : Rule} (m : (single G zero).Mem ρ) (m' : G.Mem ρ) (reqs : m.reqs = m'.reqs) (digest : m.digest = m'.digest) (r l g) :
    sight (m.first r l g) = m'.first r g ∧
      let x := m.naming r l; (⟨x.msg, x.O, x.S, x.attempts, x.gates, x.again⟩ : G.Named) = m'.naming r := by
  have tag : m.tag = m'.tag := funext fun x => by rw [Engine.Mem.tag, digest]; rfl
  have none : one (0 : (single G zero).One) = 0 := funext fun x => by cases x <;> rfl
  simp only [Engine.Mem.first, Engine.Mem.naming, Shares.Engine.Mem.first, Shares.Engine.Mem.naming, sight, seen, tag, reqs, none, and_self]

/-- **Points and streams are read as in `Shares`.** The points of an honest party follow from the values and the points of `C⁺` as there, and it
reads hidden and known streams as there. -/
theorem reads_eq {ρ : Rule} (s : Pair) (h : Held ρ) (named : (single G zero).H → (single G zero).Wires) (j) (C) (hid known) :
    wires (Engine.wires (Wire.value A s h) named (some j)) = Shares.Engine.wires (Shares.Wire.value A s h) (wires ∘ named) (some j) ∧
      streams (Engine.Streams.mix (G := single G zero) C hid known) = (streams hid).mix C (streams known) := by
  refine ⟨funext₂ fun c x => by cases c <;> cases x <;> rfl, ?_⟩
  simp only [streams, Engine.Streams.mix, Shares.Engine.Streams.mix, apply_ite one, apply_ite msg]
theorem one_onto : Surjective (one (G := G) (zero := zero)) := fun e =>
  ⟨fun | .plain c x => e (.plain c x) | .level c t m => e (.level c t m) | .opened c _ => e (.opened c), funext fun x => by cases x <;> rfl⟩
/-- **Nothing of `Shares` is left out.** Each view, table of points, table of streams and reply of `Shares` is read from one on the slot. -/
theorem onto : Surjective (sight (G := G) (zero := zero)) ∧ Surjective (wires (G := G) (zero := zero)) ∧
    Surjective (streams (G := G) (zero := zero)) ∧ Surjective (msg (G := G) (zero := zero)) := by
  choose f hf using one_onto (G := G) (zero := zero)
  refine ⟨fun v => ⟨⟨v.req, ⟨[], []⟩, v.view, v.sub, v.round, v.g, v.last, fun a => let s := v.seen a
      ⟨s.name, s.kept, s.fresh, s.gate, s.tag, ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, trivial⟩, 0, s.ct, s.c, s.doubt, f s.got, s.wt, s.z⟩⟩,
      by simp [sight, seen, hf]⟩,
    fun v => ⟨fun
      | .two, x, _ => v .two x
      | .short, x, _ => v .short x
      | .long, .kept x i, _ => v .long (.kept x i)
      | .long, .fresh x i, _ => v .long (.fresh x i)
      | .long, .gate x i, _ => v .long (.gate x i)
      | .long, .key₁ i, _ => v .long (.key₁ i)
      | .long, .key₂ i, _ => v .long (.key₂ i)
      | .long, .scaled .., _ => 0, funext₂ fun c x => by cases c <;> cases x <;> rfl⟩,
    fun v => ⟨⟨fun x U => f (v.mask x U), v.blind, fun r g l a => f (v.pad r g l a), v.verdict, v.mac, 0⟩, ?_⟩,
    fun v => ⟨fun a => f (v a), funext fun a => hf _⟩⟩
  unfold streams msg
  simp only [hf]
end ExactSeeds.SlotRuns.Witness.Single
