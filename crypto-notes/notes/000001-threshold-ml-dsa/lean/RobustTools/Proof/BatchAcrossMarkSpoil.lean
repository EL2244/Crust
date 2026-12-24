import RobustTools.Proof.BatchAcrossMark
import RobustTools.Proof.BatchAcrossFacts
/-! A spoil of the caller in the middle world gives the true streams, and marks the name. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {y₀ : G.Entry} {m : Mid G} {Γ : Ghost G} {a : Aux G} {B : G.Record}
  {T : G.Track} {P : G.Program} {rid : G.Dg}

theorem pick_own (F : G.Func) (P : G.Program) (rid : G.Dg) : Setting.pick (F.hid rid) (F.streams P rid) = F.streams P rid :=
  funext fun U => by unfold Func.streams Setting.pick; split_ifs <;> rfl

namespace Here
variable (sure : Sure X M) (hs : Inv X M m Γ none) (k : Here m Γ P rid B T)
include sure hs k

omit sure in
theorem pick_table (b : G.Stream) :
    Setting.pick b ((m.1.table B.req.prog).src rid) = Setting.pick b (m.2.1.F.streams B.req.prog rid) := funext fun U => by
  unfold Setting.pick
  split_ifs with q
  exacts [rfl, (hs.base.table_streams (hs.known_of_record k.record) rid q).1]

/-- With no loose place, the rest and the matched pieces fix the hidden stream. -/
theorem own_stream {b : G.Stream}
    (r : (M B.req.prog).rest (Setting.pick b (m.2.1.F.streams B.req.prog rid)) = (M B.req.prog).rest (m.2.1.F.streams B.req.prog rid))
    (q : ∀ p, B.req.prog.Matched p → ¬ B.req.prog.Loose p → (M B.req.prog).piece (Setting.pick b (m.2.1.F.streams B.req.prog rid)) p =
      (M B.req.prog).piece (m.2.1.F.streams B.req.prog rid) p) : b = m.2.1.F.hid rid := by
  have nl := (k.prog ▸ k.robust sure hs : Robust B.req.prog).2.2.1
  refine (((hs.good sure.profile k.record).splits _).1 b r fun p mt => q p mt (nl p)).trans ?_
  unfold Func.streams Setting.pick; exact if_pos rfl

theorem settled (ns : T.spoil = none) {p p' : G.Place} {b} (hb : T.record (.prog p) = some b) (nl : ¬ B.req.prog.Loose p)
    (g : B.req.prog.Formed p') (lt : B.req.prog.round p' < B.req.prog.round p) (x : G.Priv) :
    T.record (.prog p') = some (B.req.prog.replies T.main.seen p') := by
  have w := k.name hs
  have hS := (k.prog ▸ k.robust sure hs : Robust B.req.prog).1
  have sp := w.spoil
  rw [ns] at sp
  have := (w.truths ns hS p b x hb nl).1
  exact (w.calm fun d => hS (sp.2.2 d)).2.2.2 hS p' g (by omega)

theorem meets_record (ns : T.spoil = none) (x : G.Priv) {b₀ : G.Stream}
    (hr : (M B.req.prog).rest (Setting.pick b₀ (m.2.1.F.streams B.req.prog rid)) = (M B.req.prog).rest (m.2.1.F.streams B.req.prog rid))
    (q : ∀ p b, B.req.prog.Matched p → T.record (.prog p) = some b → ¬ B.req.prog.Loose p →
      B.req.prog.truth (handAt m.2.1 rid B b₀) (B.privs x) (B.req.prog.replies T.main.seen) p = b) (r : ℕ) :
    ∀ p b, B.req.prog.round p = r → T.record (.prog p) = some b → ¬ B.req.prog.Loose p →
      B.req.prog.truth (handAt m.2.1 rid B b₀) (B.privs x) (B.req.prog.replies T.main.seen) p = b := by
  have good := hs.good sure.profile k.record
  have f := k.name hs
  have hS := (k.prog ▸ k.robust sure hs : Robust B.req.prog).1
  have al : (M B.req.prog).Alike (m.2.1.world rid B).toHand (handAt m.2.1 rid B b₀) := ⟨(known_pick b₀ _).symm, hr.symm, rfl, rfl⟩
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro p b hp hb nl
    by_cases mt : B.req.prog.Matched p
    · exact q p b mt hb nl
    rw [(f.truths ns hS p b x hb nl).2]
    rcases opens_of_recorded (f.recorded _ b hb).1 nl mt with z | z
    · exact ((good.unread.1 _ _ f.values al).1 _ _ _ _ p z).symm
    · have pos : 1 ≤ B.req.prog.round p := by
        have := when_prog_le B.req.prog p
        have := (f.recorded _ b hb).1.1
        omega
      have run : ∀ W : G.Hand, (∀ p', B.req.prog.Formed p' → B.req.prog.round p' < B.req.prog.round p →
          B.req.prog.truth W (B.privs x) (B.req.prog.replies T.main.seen) p' = B.req.prog.replies T.main.seen p') →
          B.req.prog.truth W (B.privs x) (B.req.prog.run W (B.privs x) (B.req.prog.replies T.main.seen) (B.req.prog.round p - 1)) p =
            B.req.prog.truth W (B.privs x) (B.req.prog.replies T.main.seen) p := fun W hW => by
        rw [Runs.unique (e := B.req.prog.replies T.main.seen) (fun p' z => replies_round_zero _ z) fun p' _ le => by
          split_ifs with g
          exacts [(hW p' g (by omega)).symm, rfl]]
        exact truth_before (before_before (by omega) _) _ _
      rw [← run _ fun p' g lt => ih _ (hp ▸ lt) p' _ rfl (k.settled sure hs ns hb nl g lt x) (not_loose_of_formed g),
        ← run _ fun p' g lt => (f.truths ns hS p' _ x (k.settled sure hs ns hb nl g lt x) (not_loose_of_formed g)).2.symm]
      exact (((good.cancels _ _ (B.privs x) (B.req.prog.replies T.main.seen) (B.req.prog.round p - 1) f.values al rfl
        fun p' z _ => absurd (good.unread.2 p' z) hS).1 p (by omega)).1 z).symm

/-- The test that the simulator hands to the helper is the one that the log gives. -/
theorem fair_world (ns : T.spoil = none) (one : ∃ j x, B.priv j = some x) :
    Fair M (m.2.1.setF (m.2.1.F.note rid { B with spoiled := True })) (.inr (.world rid fun b₀ =>
      (M B.req.prog).rest (Setting.pick b₀ ((m.1.table B.req.prog).src rid)) = (M B.req.prog).rest (m.2.1.F.streams B.req.prog rid) ∧
      ∀ p b, T.record (.prog p) = some b → ¬ B.req.prog.Loose p → B.req.prog.truth
        ⟨Setting.pick b₀ ((m.1.table B.req.prog).src rid), fun s c => (B.req.prog.reads s c).map fun _ => B.car s c, B.car, 0⟩
        (fun j => (B.priv j).getD one.choose_spec.choose) (B.req.prog.replies T.main.seen) p = b)) := by
  have w := k.name hs
  have good := hs.good sure.profile k.record
  have hS := (k.prog ▸ k.robust sure hs : Robust B.req.prog).1
  have sp := w.spoil
  rw [ns] at sp
  refine ⟨{ B with spoiled := True }, one, by simp [Vault.setF, Func.note], trivial, sp.2.1, fun b₀ => ?_⟩
  rw [show (m.2.1.setF (m.2.1.F.note rid { B with spoiled := True })).pin rid = _ from w.pin, Option.some.injEq]
  beta_reduce
  rw [k.pick_table hs]
  have las : ∀ p, ¬ B.req.prog.Loose p → ∀ e', B.req.prog.truth
      ⟨Setting.pick b₀ (m.2.1.F.streams B.req.prog rid), fun s c => (B.req.prog.reads s c).map fun _ => B.car s c, B.car, 0⟩
      (fun j => (B.priv j).getD one.choose_spec.choose) e' p =
      B.req.prog.truth (handAt m.2.1 rid B b₀) (privs B one) e' p := fun p nl e' =>
    truth_las good.shape hS (handAt m.2.1 rid B b₀) (privs B one) e' nl 0
  refine and_congr_right fun hr => ⟨fun q p l hl nl => ?_, fun q p b hb nl => ?_⟩
  · obtain ⟨a1, a2⟩ := w.logged _ l hl
    obtain ⟨b, a2⟩ := Option.isSome_iff_exists.1 a2
    obtain ⟨u, z, a3, a4⟩ := w.matched ns p b a1 a2
    obtain rfl := Option.some.inj (hl.symm.trans a3)
    exact (truth_before (a4 (.inr hS)) _ _).trans ((las p nl _).symm.trans (q p b a2 nl))
  · rw [las p nl]
    refine k.meets_record sure hs ns _ hr (fun p b mt hb nl => ?_) _ p b rfl hb nl
    obtain ⟨u, z, a3, a4⟩ := w.matched ns p b mt hb
    exact (truth_before (a4 (.inr hS)) _ _).symm.trans (q p _ a3 nl)

/-- The private values of honest preparers are those of the record. -/
theorem privs_eq (x : G.Priv) : (fun j => if j ∈ P.preparers \ G.corrupt then some ((B.priv j).getD x) else none) = B.priv := by
  funext j
  split_ifs with hj
  · obtain ⟨n, h, hh, e, -⟩ := k.runs j hj
    rw [(k.run hs hh e).record.2.2.1]; rfl
  · cases q : B.priv j with
    | none => rfl
    | some y =>
      obtain ⟨n, h, hh, e⟩ := ((k.name hs).started j).1.1 (by rw [q]; rfl)
      have r := (k.run hs hh e).honest
      rw [k.same hs hh e, (k.robust sure hs).2.1] at r
      exact absurd (mem_sdiff.2 ⟨r.2.2.1, r.1⟩) hj

theorem spoil_law (O : G.Dg → Prop) (hO : ¬ O rid) :
    (lawWith (inner X M true) (spoils₀ (M P) P (m.1.table P) rid { T with doomed := True }) m.2).map
      (fun r => (told P r.1, r.1.spoil.isSome, mark O r.2.1, r.2.2)) =
      .pure (some (m.2.1.F.streams P rid, B.car, B.priv), true, mark (fun n => O n ∨ n = rid) m.2.1, m.2.2) := by
  have w := k.name hs
  have hS := (k.prog ▸ k.robust sure hs : Robust B.req.prog).1
  have sp := w.spoil
  have pv := k.privs_eq sure hs
  obtain rfl := k.prog
  unfold spoils₀
  cases ns : T.spoil with
  | some W =>
    rw [ns] at sp
    obtain ⟨s₁, -, -, -, ⟨x, hx⟩, b, o, hW, z⟩ := sp
    simp only [worlds, if_true] at z
    obtain rfl := k.own_stream sure hs (z B k.record).1 (z B k.record).2
    rw [if_neg (by simp [ns]), lawWith_pure, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext ?_ (Prod.ext (by simp [ns]) (Prod.ext ?_ rfl)))
    · simp only [told, ns, Option.map_some, hW, hx]
      exact congrArg some (Prod.ext (pick_own ..) (Prod.ext rfl (pv x)))
    · simp only [mark_eq]
      congr 1
      · simp only [markF]
        congr 1
        funext n
        by_cases e : n = rid
        · subst e; simp [k.record, markB, s₁]
        · simp [e]
      · funext n
        by_cases e : n = rid
        · subst e; simp [markO, o]
        · simp [markO, e]
  | none =>
    rw [ns] at sp
    rw [if_pos ⟨trivial, hS, rfl⟩, show m.2 = (m.2.1, m.2.2) from rfl, seq_spoil,
      spoilF_eq k.record hS (k.joined sure hs) (k.first sure hs)]
    dsimp only
    rw [dif_pos w.one, lawWith_map]
    erw [run_world (k.fair_world sure hs ns w.one)]
    rw [PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
    refine (bind_congr_support _ fun b hb => ?_).trans (PMF.bind_const _ _)
    have rec₀ : (m.2.1.setF (m.2.1.F.note rid { B with spoiled := True })).F.records rid = some { B with spoiled := True } := by
      simp [Vault.setF, Func.note]
    have z := Pingo.Engine.Proof.on_passes ⟨m.2.1.F.hid rid, by
      simp only [worlds, if_true]
      intro B' _
      exact ⟨congrArg _ (pick_own ..), fun p _ _ => congrFun (congrArg _ (pick_own ..)) p⟩⟩ hb
    simp only [worlds, if_true] at z
    obtain rfl := k.own_stream sure hs (z _ rec₀).1 (z _ rec₀).2
    refine congrArg PMF.pure (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · exact congrArg some (Prod.ext ((k.pick_table hs _).trans (pick_own ..)) (Prod.ext rfl (pv _)))
    · show mark O { m.2.1.setF (m.2.1.F.note rid { B with spoiled := True }) with
        opened := update m.2.1.opened rid (some (m.2.1.F.hid rid)) } = mark (fun n => O n ∨ n = rid) m.2.1
      simp only [mark_eq, Vault.setF]
      congr 1
      · simp only [markF, Func.note, mark_update]
        congr 1
        funext n
        by_cases e : n = rid
        · subst e; simp [k.record, markB]
        · simp [update_of_ne e, e]
      · funext n
        by_cases e : n = rid
        · subst e; simp [markO, hO, sp.2.1]
        · simp [markO, e, Func.note]
end Here

theorem commutes (sure : Sure X M) (hs : Inv X M m Γ none) (hk : Kept X m a) (c : Plus G) :
    midP y₀ X M true c (act m a) = (shadow y₀ X M c m a).map fun r => (r.1.1, act r.2 r.1.2) := by
  have e : midP y₀ X M true c (act m a) = (lawWith (inner X M true) (plusMid y₀ X M c (m.1, a)) m.2).map
      fun r => (r.1.1, r.1.2, mark a.spoiled r.2.1, r.2.2) := by
    show (lawWith _ (plusMid y₀ X M c (m.1, a)) (mark a.spoiled m.2.1, m.2.2)).map _ = _
    rw [slides hs hk c, PMF.map_comp]; rfl
  rw [e]
  by_cases hc : ∀ P rid, c ≠ .spoil P rid
  · rw [shadow_open hc, PMF.map_comp]
    refine bind_congr_support _ fun r hr => ?_
    have := (lawWith_leaves (holds_plusMid m.1 c hc) m.2 r hr).1.2
    simp only [Function.comp, act, this]
  · push Not at hc
    obtain ⟨P, rid, rfl⟩ := hc
    simp only [shadow, plusMid, PMF.pure_map]
    by_cases ha : ¬ a.spoiled rid ∧ AllIn m.1.runs P rid
    · obtain ⟨B, T, k⟩ := here hs ha.2
      simp only [k.track, k.record, if_pos ha]
      have := congrArg (PMF.map fun r : _ × Bool × Vault G × Tape G =>
        ((r.1, (m.1, { a with spoiled := fun n => a.spoiled n ∨ (r.2.1 ∧ n = rid) }), r.2.2) : (Plus.spoil P rid).Ans × MidP G))
        (k.spoil_law sure hs a.spoiled ha.1)
      rw [PMF.map_comp, PMF.pure_map] at this
      rw [lawWith_map, PMF.map_comp]
      exact this.trans (by simp [act])
    · rw [if_neg ha]
      split
      · rw [if_neg ha]; exact PMF.pure_map _ _
      · exact PMF.pure_map _ _

end RobustTools.Proof.Batch
