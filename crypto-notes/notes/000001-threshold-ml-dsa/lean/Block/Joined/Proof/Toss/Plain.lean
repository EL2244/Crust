import Common.Hops.Proof.LawVal
import Block.Joined.Proof.Toss.Keep
import Block.Joined.Proof.Toss.Lower
import Block.Joined.Proof.Toss.Redo
import Block.Joined.Proof.Toss.Shape
import Block.Joined.Proof.Toss.Track
/-! # The moves that do not open toss 1 of a block -/
noncomputable section
namespace Block.Joined.Toss
open Common Common.Threshold Moulin Classical
open MoulinBlock.Engine (Crs Trapdoor World simulator hybrid answer inTop)
open MoulinBlock.Engine.Toss
open Block.Joined.Layout (signsOf)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps) (n : ℕ)

abbrev Low (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) := St Q Z C R × Tab IdealSigner.Oracle.Answer
abbrev Sim (Z : Members) (C : Finset ℕ) (R : ℕ) := (Crs (Z.setup C R) × Trapdoor (Z.setup C R)) × World (Z.setup C R)
def low (b : Bool) (x : (face Q Z C R).Q) (t : Low Q Z C R) : PMF ((face Q Z C R).R x × Low Q Z C R) :=
  (lazyT IdealSigner.Oracle.law ((drawn Q b Z C R).answer x t.1) t.2).map fun r => (r.1.1, (r.1.2 : St Q Z C R), r.2)
def drop (t : Low Q Z C R) : Low Q Z C R := (forget t.1, t.2)
def Kept (L : List (ℕ × kit.Pub)) (S : Set ℕ) (t : Low Q Z C R) : Prop := (prep t.1).coins = L ∧ S ⊆ (prep t.1).joined
theorem low_tracks {L S} (x) (t : Low Q Z C R) (hx : Calm L x) (ht : Kept Q L S t) :
    Tracks (drop Q) (fun _ => Kept Q L S) (low Q true x t) (low Q false x (drop Q t)) := by
  obtain ⟨rfl, hS⟩ := ht
  refine ⟨?_, fun r hr => ?_⟩
  · rw [low, low, drop, ← answer_forget hx]
    erw [lazyT_map, PMF.map_comp, PMF.map_comp]; rfl
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := leaves_of_path (answer_keeps hx) y hy
    exact ⟨this.1, hS.trans this.2⟩
/-- The simulator's answer, and that of the simulator with the coin. -/
def simLaw (b : Bool) := under (side (low (Z := Z) (C := C) (R := R) Q b)) (simulator (α := Forgery τ) (rules n)).host
def tossLaw := under (side (low (Z := Z) (C := C) (R := R) Q true)) (tossing Q n).host
abbrev mode (σ : Sim Z C R) := hybrid (F := face Q Z C R) (rules n) σ.1.1 σ.1.2 n
theorem simLaw_eq (b x) (u : Sim Z C R × Low Q Z C R) : simLaw Q n b x u =
    (law (low Q b) (answer (rules n) u.1.1.1 (mode Q n u.1) x u.1.2) u.2).map fun r => (r.1.1, (u.1.1, r.1.2), r.2) := by
  refine (congrArg (PMF.map _) ((law_inIdeal _ _ _).trans (law_map _ _ _ _))).trans ?_
  rw [PMF.map_comp]; rfl
def drop2 (u : Sim Z C R × Low Q Z C R) : Sim Z C R × Low Q Z C R := (u.1, drop Q u.2)
def Batch (t : MoulinBlock.Engine.Task (Z.setup C R)) : Prop := ∃ P h o K, t.kind = .batch P h o K
theorem block_iff {a : MoulinBlock.Engine.Run (Z.setup C R)} : Block a ↔ Batch a.dg.1 ∧ a.Leads := by
  unfold MoulinBlock.Engine.Toss.Block Batch; cases a.dg.1.kind <;> simp
theorem opens_iff {a : MoulinBlock.Engine.Run (Z.setup C R)} : Opens a.party a.dg ↔ Block a ∧ a.dg.2 = [] := by
  unfold Opens MoulinBlock.Engine.Toss.Block MoulinBlock.Engine.Run.Leads; cases a.dg.1.kind <;> simp
structure Good (N : ℕ) (u : Sim Z C R × Low Q Z C R) : Prop where
  inv : Inv (β := kit.Pub) signsOf (rules n) u.1.2 (prep u.2.1).coins
  count : (prep u.2.1).coins.length = N
  joined : ∀ (c : ℕ) (a : MoulinBlock.Engine.Run _), u.1.2.runs[c]? = some a → Batch a.dg.1 → c ∈ (prep u.2.1).joined
/-- The move makes no call of the coin, opens no toss 1 of a block, starts a block only after its join, and names a block by its run. -/
structure Mild (x : Play Q Z C R) (u : Sim Z C R × Low Q Z C R) : Prop where
  base : ∀ y, x = .base (.inl y) → Calm (Q := Q) (Z := Z) (C := C) (R := R) (prep u.2.1).coins (.inl y)
  reply : ∀ c r held off a, x = .reply c r held off → u.1.2.runs[c]? = some a → Block a → a.dg.2 ≠ []
  start : ∀ j t, x = .start j t → Batch t → u.1.2.runs.length ∈ (prep u.2.1).joined
  pass : ∀ c v (a : MoulinBlock.Engine.Run _), x = .pass c v → u.1.2.runs[c]? = some a → Batch a.dg.1 → v.sid = c
variable {Q n} {N : ℕ} {x : Play Q Z C R} {u : Sim Z C R × Low Q Z C R}
theorem asks_box {L v y} (h : Calm (Q := Q) (Z := Z) (C := C) (R := R) L (.inr (v, y))) :
    Asks (Calm L) (inTop (face Q Z C R) ((face Q Z C R).box v y)) :=
  ⟨fun _ e => MoulinBlock.Engine.Top.base.inj e ▸ h, fun _ => trivial⟩
theorem asks_mild (hu : Good Q n N u) (hx : Mild Q x u) :
    Asks (Calm (prep u.2.1).coins) (answer (rules n) u.1.1.1 (mode Q n u.1) x u.1.2) := by
  refine asks_answer (fun y e ho => ?_) (fun _ _ => asks_box trivial) fun c v a e ha hl => ?_
  · rcases y with y | y
    exacts [hx.base y e, nomatch ho]
  show Asks _ ((if _ then _ else _ : _ → _) v)
  refine iteInduction (motive := fun f : _ → _ => Asks _ (f v)) (fun _ => ?_) fun _ => ?_
  · unfold World.finalCall
    cases hk : a.kept with
    | none => trivial
    | some κ =>
      dsimp only
      cases κ.out with
      | none => trivial
      | some out =>
        refine asks_box fun hb => ?_
        replace hb : Batch a.dg.1 := by
          change (match a.dg.1.kind with | .batch .. => true | _ => false) = true at hb
          unfold Batch; revert hb; cases a.dg.1.kind <;> simp
        have hB : Block a := block_iff.2 ⟨hb, hl⟩
        have hn : a.dg.2 ≠ [] := fun h0 => nomatch (hu.inv.zero c a ha hB h0).1.symm.trans hk
        rw [hx.pass c v a e ha hb]
        exact (hu.inv.late c a ha hB hn).1 κ hk
  · show Asks _ ((World.entry _ _ _ _).elim _ _)
    cases World.entry (rules n) u.1.1.1 u.1.2 a
    exacts [trivial, ⟨nofun, fun _ => trivial⟩]
theorem simLaw_tracks (hu : Good Q n N u) (hx : Mild Q x u) :
    Tracks (drop2 Q) (fun _ => Good Q n N) (simLaw Q n true x u) (simLaw Q n false x (drop2 Q u)) := by
  have h := law_abs (drop Q) (J := Kept Q (prep u.2.1).coins (prep u.2.1).joined) (low_tracks Q) (asks_mild hu hx) ⟨rfl, subset_rfl⟩
  rw [simLaw_eq, simLaw_eq]
  refine Tracks.map (I := fun r t => Kept Q (prep u.2.1).coins (prep u.2.1).joined t ∧
    MoulinBlock.Engine.Moves (rules n) u.1.1.1 (mode Q n u.1) x u.1.2 r.2) ⟨h.1, fun r hr => ⟨h.2 r hr, moves_of hr⟩⟩
    fun r t ⟨⟨e, hS⟩, hm⟩ => ⟨rfl, ?_, (congrArg _ e).trans hu.count, fun c a ha hb => hS ?_⟩
  · show Inv _ _ _ (prep t.1).coins
    rw [e]
    exact hu.inv.moves first_party (fun _ => rfl) hm hx.reply
  · obtain ⟨a', ha', e'⟩ | ⟨j, e', rfl⟩ := hm.tasks ha
    · exact hu.joined c a' ha' (e' ▸ hb)
    · exact hx.start j _ e' hb
end Block.Joined.Toss
