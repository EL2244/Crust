import MoulinHelped.Adaptive.Proof.WrapKitsSim
/-! # The two games of the simulator over its kit -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (g : Oracles) (C F : Finset (Party G))

theorem sim_carried : Carried (boxOn g) (Sim.hooksAt C) ((simKit g C).hooks g C) := by
  letI := Bad.of C
  refine ⟨fun p => funext fun z => ?_, fun a x s => funext fun z => ?_⟩
  · simp only [boxOn_f, Sim.hooksAt, Kit.hooks, onBox_map, onBox_boxed, PMF.map_comp]
    rfl
  · have h : Nonempty (Party G) := ⟨a.party⟩
    simp only [Sim.hooksAt, Kit.hooks, simKit, dif_pos h]
    rw [ahead_eq C h.some, Hom.map', on_map₂]
theorem sim_plus (e : Entry G) : (simKit g C).plus e = (boxOn g).f (@Sim.addLate G (Bad.of C) e) := by
  letI := Bad.of C
  funext z
  simp only [boxOn_f, Kit.plus, simKit, Sim.addLate, PMF.map_comp]
  split_ifs with h1 h2 h2
  · simp only [onBox_bind, onBox_boxed, onBox_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def, add_assoc]
    rfl
  · exact absurd (by revert h1; cases e.transcript.task <;> exact id) h2
  · exact absurd (by revert h2; cases e.transcript.task <;> exact id) h1
  · simp only [pure_bind, onBox_pure, PMF.pure_map, add_assoc]
    exact PMF.pure_map ..
theorem sim_enter [Bad] (e : Entry G) (s : State G) : ((simKit g C).plus e >>= fun e => State.enter ((simKit g C).hooks g C) e s) =
    (boxOn g).f (@Sim.addLate G (Bad.of C) e >>= fun e => State.enter (Sim.hooksAt C) e s) := by
  rw [Hom.bind', sim_plus]
  exact congrArg _ (funext fun e => (sim_carried g C).enter (fun _ => ((boxOn g).pure' _).symm) e s)
theorem late_carries : letI := Bad.of F; Hom.Carries (m' := Laws ((simKit g C).live g C F)) (beneath (boxOn g) (State G))
    (Sim.lateMode F C)
    { (simKit g C).liveMode g C F with online := fun x => (beneath (boxOn g) (State G)).f ((Sim.lateMode F C).online x) } := by
  letI := Bad.of F
  constructor
  · intro w
    refine funext fun z : State G × Kept G => Eq.trans ?_ (beneath_f _ _ z).symm
    simp only [boxOn_f, Sim.lateMode, onBox_map, onBox_sample, PMF.map_comp]
    rfl
  · intro w a
    refine funext fun z : State G × Kept G => Eq.trans ?_ (beneath_f _ _ z).symm
    simp only [boxOn_f, Sim.lateMode, onBox_map, onBox_sample, PMF.map_comp]
    exact PMF.map_comp ..
  · intro t j
    refine funext fun z : State G × Kept G => Eq.trans ?_ (beneath_f _ _ z).symm
    exact Eq.symm ((congrArg (PMF.map _) (congrFun ((boxOn g).pure' ((z.1.share t j).isSome, z.1)) z.2)).trans (PMF.pure_map ..))
  · intro w a κ
    refine funext fun z : State G × Kept G => Eq.trans ?_ (beneath_f _ _ z).symm
    simp only [Sim.lateMode, Hom.map', on_map₂, PMF.map_comp]
    exact PMF.map_comp ..
  · intro e
    funext z
    exact congrArg (PMF.map _) (congrFun (sim_enter g C e z.1) z.2)
  · intro x; rfl
theorem late_padAt (π : Table G) (a f x) (s : State G) :
    (boxOn g).f ((Sim.lateRounds F C).pad π a f x s) = (simKit g C).padAt C F π a f x s := by
  funext z
  simp only [Sim.lateRounds, Sim.roundAt, Kit.padAt]
  split_ifs
  · rw [pure_bind, Hom.pure']; rfl
  · rw [@say_eq G (Bad.of C), Hom.map', on_map₂]; rfl
theorem free_pad (a f x) (s : State G) : (simKit g C).pad C a f x s = (boxOn g).f ((@Sim.freeHooks G (Bad.of C)).pad a f x s) := by
  funext z
  have k : ¬ (simKit g C).keeps := id
  simp only [Kit.pad, if_neg k, Sim.freeHooks, PMF.pure_bind]
  split_ifs
  · rw [@say_eq G (Bad.of C), Hom.map', on_map₂]; rfl
  · rw [Hom.pure']; rfl
theorem free_carried : Carried (boxOn g) (@Sim.freeHooks G (Bad.of C)) ((simKit g C).hooks g C) :=
  ⟨(sim_carried g C).lift, (sim_carried g C).before⟩
theorem free_enter (e : Entry G) (s : State G) : letI := Bad.of C
    ((simKit g C).plus e >>= fun e => State.enter ((simKit g C).hooks g C) e s) =
      (boxOn g).f (Sim.addLate e >>= fun e => State.enter Sim.freeHooks e s) := by
  letI := Bad.of C
  rw [Hom.bind', sim_plus]
  exact congrArg _ (funext fun e => (free_carried g C).enter (fun _ => ((boxOn g).pure' _).symm) e s)
theorem late_eq (x : Act G) (z : SimStand G) (s : z.1.fallen ⊆ C) : boxed g (Sim.late C) x z = (simKit g C).eager g C x z := by
  letI := Bad.of C
  cases x with
  | fall j =>
    refine (PMF.pure_map ..).trans (congrArg _ ?_)
    split_ifs <;> rfl
  | move x =>
    refine Eq.trans ?_ (move_eq (ρ := Sim.lateRounds z.1.fallen C) (sim_carried g C) z.1 (late_carries g C z.1.fallen) rfl
      (fun _ => funext fun t => by simp only [boxOn_f, Sim.lateRounds, onBox_map, onBox_sample, PMF.map_comp]; rfl)
      (late_padAt g C z.1.fallen) x z.2)
    simp only [boxed, Sim.late, union_eq_right.2 s, boxOn_f, onBox_map, PMF.map_comp]
    rfl

/-- The mode of the simulator's static game, with no move in a resharing. -/
def freeAll [Bad] : Mode G (Laws (freeOn G g)) := { freeMode g G.maxRuns with
  firstCommit := fun w a κ z => if ¬ w.Sound Task.plan a.transcript then pure (0, (freeOn G g).lose z) else
    (onBox G g ((Sim.firstLate w a κ).run z.2.1) z.2.2).map fun r => (0, z.1, r.1.2, r.2) }
theorem free_eq : letI := Bad.of C; freeAll g = (simKit g C).heldMode g C := by
  letI := Bad.of C
  have e1 : (freeAll g).firstCommit = ((simKit g C).heldMode g C).firstCommit := by
    funext w a κ z
    simp only [freeAll, Kit.heldMode, simKit, boxOn_f, PMF.map_comp]
    split_ifs <;> rfl
  have e2 : (freeAll g).online = ((simKit g C).heldMode g C).online := by
    funext x z
    have e := congrFun ((free_carried g C).reply (add := Sim.addLate) (add' := (simKit g C).plus) (free_enter g C) (free_pad g C) x z.1) z.2
    refine Eq.trans ?_ (congrArg (PMF.map _) e).symm
    rw [boxOn_f, ← reply_eq]
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    rfl
  calc freeAll g = { (simKit g C).heldMode g C with firstCommit := (freeAll g).firstCommit, online := (freeAll g).online } := rfl
    _ = _ := by rw [e1, e2]; rfl
section
variable [Bad] {m : Type → Type} [Monad m] [LawfulMonad m] {w : World G}
theorem index_lt {d : Transcript G} {I} (hI : d.sid = some I) (hl : (w.tables.lookup I).isSome) (le : w.tables.length ≤ G.maxRuns) :
    ∃ n ∈ w.index d, n < G.maxRuns := by
  have hm : I ∈ w.tables.reverse.map (·.1) := by
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hT
    rw [e]; simp
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hm)
  refine ⟨n, by rw [World.index, hI]; exact hn, lt_of_lt_of_le ?_ le⟩
  simpa using (List.idxOf?_eq_some_iff.1 hn).1
/-- A first commit comes in a session whose number is below the cap. -/
theorem answer_first (μ : Mode G m) (f : World G → PrepRun G → PrepResult G → m (Party G → OutputShares))
    (hf : ∀ w a κ, (∃ n ∈ w.index a.transcript, n < G.maxRuns) → f w a κ = μ.firstCommit w a κ) (hw : w.Sane Task.plan) (x : Move G) :
    answer Task.plan { μ with firstCommit := f } x w = answer Task.plan μ x w := by
  cases x with
  | start j t => rw [answer_start, answer_start]
  | reply c r p =>
    rcases h : w.hears c r p with _ | y
    · rw [answer_reply_none _ _ _ h, answer_reply_none _ _ _ h]
    obtain ⟨a, ha⟩ : ∃ a, w.runs[c]? = some a := by
      rcases e : w.runs[c]? with _ | a
      · simp [World.hears, e] at h
      · exact ⟨a, rfl⟩
    rcases y with v | q
    · rw [answer_reply_word _ _ _ ha h, answer_reply_word _ _ _ ha h]
    rw [answer_reply _ _ _ ha h, answer_reply _ _ _ ha h]
    have key (w₁ : World G) (I) (hI : Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I) (hl : (w₁.tables.lookup I).isSome)
        (le : w₁.tables.length ≤ G.maxRuns) (v) : w₁.settle { μ with firstCommit := f } c (heard a r p v) q = w₁.settle μ c (heard a r p v) q := by
      cases q with
      | done κ =>
        simp only [World.settle, World.commit]
        rw [hf]
        exact index_lt (w := { w₁ with runs := _ }) hI hl le
      | _ => rfl
    have cnt := hw.count
    have le : w.tables.length ≤ G.maxRuns := cnt.2.1.trans (List.countP_le_length.trans cnt.1)
    unfold World.drawn
    split
    · rename_i I hI
      split_ifs with hl hd hd
      · simp only [pure_bind, key w I hI hl le]
      · simp only [pure_bind, key w I hI hl le]
      all_goals
        have lt : w.tables.length < G.maxRuns := by
          have hp : a.transcript.past = [] := by
            by_contra hp
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 ((hw.runs c a ha).mate hp).2
            have e : a.transcript.sid = some I := by
              rw [← hI]; simp [Transcript.sid, List.getLast?_cons_of_ne_nil hp]
            rw [World.index, e] at hn
            have hm := List.isSome_idxOf?.1 (Option.isSome_iff_exists.2 ⟨n, hn⟩)
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
            refine hl (Option.isSome_iff_ne_none.2 fun e => ?_)
            simpa using List.lookup_eq_none_iff.1 e y (List.mem_reverse.1 hy)
          refine lt_of_le_of_lt cnt.2.1 (lt_of_lt_of_le (List.countP_lt_length_iff.2 ⟨a, List.mem_of_getElem? ha, by simp [hp]⟩) cnt.1)
        simp only [bind_map_left]
        refine congrArg _ (funext fun T => ?_)
        simp only [key { w with tables := (I, T) :: w.tables } I hI (by simp) lt]
    · rename_i hI
      simp [Transcript.sid] at hI
  | _ => rfl
end
theorem free_worth (ok : @Setup.Ok (Bad.of C) G) (fits : Fitting (G := G) Task.plan) (B : Prog (Move G) Move.Reply Win) : letI := Bad.of C
    freeWorth g G.maxRuns B ≤ val ((simKit g C).static g C) (fun o y => freePay g o y.2) B (.empty, .init, { coins := [], moved := [] }, []) := by
  letI := Bad.of C
  obtain ⟨h0, h1, h2⟩ := keeps G Task.plan ok fits
  have same (x : Move G) (z : World G × (freeOn G g).σ) (hz : z.1.Sane Task.plan) :
      (simKit g C).static g C x z = step Task.plan (freeMode g G.maxRuns) x z := by
    have e := answer_first (freeMode g G.maxRuns) (freeAll g).firstCommit (fun w a κ h => funext fun y => by
      simp only [freeAll, freeMode, freeFirst, h, not_true_eq_false, and_false, if_false, pure_bind]
      split_ifs <;> rfl) hz x
    unfold Kit.static step
    rw [← e, ← free_eq]
    rfl
  unfold freeWorth worth
  refine val_le_rel (fun (z : World G × (freeOn G g).σ) (z' : World G × Held G × Kept G) => z = z' ∧ z.1.Sane Task.plan)
    (fun a z z' e => e.1 ▸ le_rfl) (fun x z z' F F' e hF => ?_) B _ _ ⟨rfl, h0⟩
  obtain ⟨rfl, hz⟩ := e
  rw [same x z hz]
  exact avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, h1 x z.1 (r.1, r.2.1) hz (h2 _ _ x z r hr)⟩
end MoulinHelped.Adaptive.Wrap
