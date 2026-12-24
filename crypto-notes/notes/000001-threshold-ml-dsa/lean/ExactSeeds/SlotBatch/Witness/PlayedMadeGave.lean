import ExactSeeds.Joined.Witness.MadeExact
import ExactSeeds.SlotBatch.Witness.PlayedMadeKept
import ExactSeeds.SlotBatch.Proof.Joined.KeysGood
import ExactSeeds.SlotBatch.Proof.Prep.KeyHonest
import ExactSeeds.SlotBatch.Proof.Prep.Table
/-! # An exact pass gives true points of a short key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Keygen
open Classical Finset Function Common Suite KeyBatch
open SlotRuns (Engine)
open SeedEngine.Setting (Real Live known)
open SeedEngine.Proof.Honest (world spread tab_honest tab_corrupt replies_last run_span follows_span follows_depth)
open ExactSeeds.Prep.Key (Generates)
open ExactSeeds.Joined.Witness (Exactly.Exact)
open Prep.Key.Design (program)
open Prep.Key.Honest (values follows_mono inView_eq)
open Proof.Keys (truePoints)
open Proof.Keys.Acts (getD_left getD_right)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {C : Finset G.H} {E : Rho → Mat} {k : ℕ}
/-- Points of degree `f` of the residues of a key, on each sharing that goes out, are its true points. -/
theorem true_of_shares (f : S.Fits E C k) (A : Mat) (s : Pair) {x z} (parse : S.X.parse x = some z) (Y : S.E.Outs)
    (h : ∀ r x, z.prog.out r x ≠ none → (S.K.kind r).pts.Shares ((S.K.kind r).slot x.2) Set.univ S.K.base.f (Y r x)
      (S.K.reading.wire z.prog (sharings s) r x)) (i : G.H) :
    (S.spread fun r x => Y r x (S.holder i)) = truePoints (S.J A) A s (fun l => S.spread fun r x => Y r x (S.holder l)) i := by
  have point (r x) (hw : z.prog.out r x ≠ none) : Y r x (S.holder i) = (S.E.kind r).pts.fill ((S.E.kind r).slot x.2)
      (G.plus.1.map S.holder.toEmbedding) (S.K.reading.wire z.prog (sharings s) r x) (Y r x) (S.holder i) := by
    rw [← f.sets.2.2]
    exact SeedEngine.Points.Shares.eq_fill ((S.E.kind r).isSlot _) (S.E.plus.2.symm ▸ h r x hw) (Set.subset_univ _) (Set.mem_univ _)
  have q (n v y) := (Proof.equiv_fill S.K.toQ.symm S.holder _ _ (fun j => S.K.toQ.symm_apply_eq.2 (f.points j).2) G.plus.1 _ v y i).trans
    (congrArg (G.ptsQ.fill · _ _ _ i) (S.K.toQ.symm_apply_eq.2 (f.stands n).2))
  have p (n v y) := (Proof.equiv_fill S.K.toP.symm S.holder _ _ (fun j => S.K.toP.symm_apply_eq.2 (f.points j).1) G.plus.1 _ v y i).trans
    (congrArg (G.ptsP.fill · _ _ _ i) (S.K.toP.symm_apply_eq.2 (f.stands n).1))
  funext c w n
  unfold truePoints
  rw [f.keyed.1]
  by_cases hk : S.keyed c w n
  swap
  · rw [if_neg fun h => hk h.2]; exact if_neg hk
  have out := f.keyed.2 _ _ parse c w n hk
  have named (l) : (S.spread fun s x => Y s x (S.holder l)) c w n = _ := if_pos hk
  refine (if_pos hk).trans ?_
  cases c <;> cases w <;> try exact (if_neg fun h => nomatch h.1).symm
  all_goals rw [if_pos ⟨rfl, hk⟩]
  all_goals simp only [SlotRuns.Engine.wires, named]
  case short.key₁ j =>
    exact ((congrArg S.K.toP.symm (point .small _ (out _ rfl))).trans (p _ _ _)).trans (congrArg (G.ptsP.fill _ _ · _ i)
      ((S.K.toP.symm_apply_apply _).trans (getD_left _ _ j)))
  case short.key₂ j =>
    exact ((congrArg S.K.toP.symm (point .small _ (out _ rfl))).trans (p _ _ _)).trans (congrArg (G.ptsP.fill _ _ · _ i)
      ((S.K.toP.symm_apply_apply _).trans (getD_right _ _ j)))
  case long.key₁ j =>
    exact ((congrArg S.K.toQ.symm (point .large _ (out _ rfl))).trans (q _ _ _)).trans (congrArg (G.ptsQ.fill _ _ · _ i)
      ((S.K.toQ.symm_apply_apply _).trans (getD_left _ _ j)))
  case long.key₂ j =>
    exact ((congrArg S.K.toQ.symm (point .large _ (out _ rfl))).trans (q _ _ _)).trans (congrArg (G.ptsQ.fill _ _ · _ i)
      ((S.K.toQ.symm_apply_apply _).trans (getD_right _ _ j)))

variable (C) in
/-- The results hold true points of one short key, under the name `rid`, and `key` holds those of the corrupt holders. -/
def Fine (rid : S.E.Dg) (a : S.E.Replies) (key : G.H → G.Wires) (out : S.E.H → Option S.E.Result) : Prop :=
  ∃ (s : Pair) (named : G.H → G.Wires), let A := S.K.expandA (S.K.decode a).rho
    size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ (S.K.decode a).t.getD 0 = image A s ∧
    (∀ i ∉ C, ∃ o, out (S.holder i) = some o ∧ S.K.decode o.shown = S.K.decode a ∧ (∀ r, Tagged r o → r = rid) ∧
      (S.spread fun s x => (o.held s x).elim 0 (·.point)) = truePoints (S.J A) A s named i) ∧
    ∀ j ∈ C, key j = named j ∧ key j = truePoints (S.J A) A s named j
theorem fine_of_exact (f : S.Fits E C k) {p : S.E.Plan} (fits : p.Fits S.X) (some₁ : ∃ r x, p.prog.out r x ≠ none)
    {hid : S.E.Table} {rid a out} (ex : Exactly.Exact p hid rid a out)
    (no : ¬ p.Refused ((hid.mix p.known).src rid) a) : Fine C rid a (pointsOn p rid a) out := by
  have parse := fits.parse p.salt fun _ _ => rfl
  obtain ⟨-, get, sh, -, targets, -⟩ := f.programs _ _ parse
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 get
  have hp : p.prog = program y := (S.π.ok _ _ hy).1.symm
  have hg : Generates S.π.link S.K.reading S.K.expandA p.prog := Prep.Proof.keyComputed _ _ f.design _ _ get sh
  obtain ⟨ξ, κ, built⟩ := Prep.Key.Honest.exists_built hg ((hid.mix p.known).src rid)
  obtain ⟨ν, v, rfl, al, last, res⟩ := ex
  have view : p.prog.inView a = a := hp ▸ inView_eq y a
  have late : p.prog.depth ≤ p.prog.span := SeedEngine.Setting.Program.depth_le_span _
  have fl := follows_span sh al last
  have run := run_span sh fl
  have seen := replies_last sh al last
  have gap : p.prog.Linked → p.prog.gap (p.hand ((hid.mix p.known).src v.rid)) (p.prog.inView a) = 0 := fun l =>
    not_not.1 fun n => no (.inr ⟨follows_mono fl late, l, n⟩)
  have tests (r) (one : 1 ≤ r) (le : r ≤ p.prog.depth) : p.prog.test r (p.prog.pub (p.prog.before (r + 1) a)) :=
    not_not.1 fun n => no (.inl ⟨r, one, le, follows_mono fl (le.trans late), n⟩)
  rw [view] at gap run seen
  have w := (hg.values (p.hand ((hid.mix p.known).src v.rid)) p.priv a p.prog.span (ExactSeeds.Proof.KeyBatch.least S.K.expandA ξ) κ
    (values ..) rfl (ExactSeeds.Proof.KeyBatch.least_true S.K.expandA ξ) built).2 late
  rw [run] at w
  obtain ⟨full, outs⟩ := w.2 (w.1.1 gap)
  have key : (ExactSeeds.Proof.KeyBatch.least S.K.expandA ξ).key = some _ := if_pos (full.1 tests)
  obtain ⟨s, s₁, s₂, e, image'⟩ := ExactSeeds.Proof.keyHands _ _ _ (ExactSeeds.Proof.KeyBatch.least_true S.K.expandA ξ) _ key
  obtain ⟨rho, shown, wires⟩ := outs _ key
  have dec : S.K.decode (p.prog.pub a) = S.K.decode a := by rw [hp]; rfl
  let Y : S.E.Outs := fun r x j => ((p.prog.out r x).map fun u => p.prog.wire u.wire (some j) (world p hid ν v j).toHand a).getD 0
  have gives (r x u) (o : p.prog.out r x = some u) : u.wire.slot = x.2 ∧ u.tag ≠ none := by
    obtain ⟨-, w, -, rfl⟩ := Prep.Proof.keyOut_some (t := x.2) (hp ▸ o)
    exact ⟨rfl, nofun⟩
  have true := true_of_shares f (S.K.expandA (S.K.decode a).rho) s parse Y fun r x hw => by
    obtain ⟨u, o⟩ := Option.ne_none_iff_exists'.1 hw
    have := (SeedEngine.Proof.Game.wire_shares (spread (hid := hid) f.design.setting fits ν v) (sh.outputs r x _ o).1 a).1
    have val := wires r x _ o
    rw [e] at val
    rw [← val, ← (gives r x u o).1, show Y r x = fun j => p.prog.wire u.wire (some j) (world p hid ν v j).toHand a from
      funext fun j => by simp only [Y, show p.prog.out r x = some u from o, Option.map_some, Option.getD_some]]
    exact this
  refine ⟨s, fun l => S.spread fun r x => Y r x (S.holder l), s₁, s₂, ?_, fun i hi => ?_, fun j hj => ?_⟩
  · rw [← dec, show (S.K.decode (p.prog.pub a)).rho = _ from rho]
    exact Option.some.inj (shown.trans image')
  · have hon : S.holder i ∉ S.E.corrupt := by rw [f.sets.2.1]; exact fun c => hi ((mem_map' _).1 c)
    refine ⟨_, res _ ⟨targets ▸ mem_univ _, hon⟩, ?_, fun r t => ?_, Eq.trans ?_ (true i)⟩
    · show S.K.decode (p.prog.showing _ (p.prog.replies v.seen) _) = _
      rw [seen, ← dec, hp, Prep.Key.Honest.showing_eq]
    · obtain ⟨r', x, o⟩ := some₁
      obtain ⟨u, o⟩ := Option.ne_none_iff_exists'.1 o
      obtain ⟨b, tag⟩ := Option.ne_none_iff_exists'.1 (gives r' x u o).2
      exact (t r' x _ _ (congrArg (Option.map _) o) (congrArg (Option.map _) tag)).symm
    · refine congrArg S.spread (funext fun r => funext fun x => ?_)
      show ((p.prog.out r x).map fun u => (⟨_, p.prog.wire u.wire _ _ (p.prog.replies v.seen), _⟩ : S.E.Held r)).elim 0 _ = _
      rw [seen]
      simp only [Y, world, tab_honest hon]
      cases p.prog.out r x <;> rfl
  · have bad : S.holder j ∈ S.E.corrupt := by rw [f.sets.2.1]; exact mem_map_of_mem _ hj
    have same : pointsOn p v.rid a j = S.spread fun r x => Y r x (S.holder j) := by
      simp only [pointsOn, Y, world, tab_corrupt bad, Live.world, SeedEngine.Setting.Plan.live]
      rw [show p.lasting.at (some (S.holder j)) = 0 from funext fun _ => funext fun l => l.elim]
    exact ⟨same, same.trans (true j)⟩
end ExactSeeds.SlotBatch.Joined.Witness.Keygen
