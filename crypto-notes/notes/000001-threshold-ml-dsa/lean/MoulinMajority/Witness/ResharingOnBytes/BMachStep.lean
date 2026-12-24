import MoulinMajority.Witness.ResharingOnBytes.BMachArc
import MoulinMajority.Witness.ResharingOnBytes.BMachInst
import MoulinMajority.Witness.ResharingOnBytes.MSStep1
import MoulinMajority.Witness.ResharingOnBytes.MSStepAll
import MoulinMajority.Witness.ResharingOnBytes.MSWide
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Wit (stepArcs)
open MoulinMajority.ByteMove.Hand (Tri Sit kit machTab side machs_vwalk_bind Plain namedOf act tK tH machs_step_one machs_step_inl machs_step_wide)
variable {T : Table Tri} {b₂ : Fin 256} {v : Sit → Fin 4 → Stream} {g : Oracles} {h : Bytes → Dig} {l : Link Tri}
  (z : GameState Tri) (lo : (Lows kit).σ)

theorem arc_walk_of {o i j : Sit} (A : PairStreams) (one : ∀ u b, VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo)
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0)
      (fun n => side b (A u n)) (z, lo)) :
    VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (l.streamsFor o i j) A (z, lo) := by
  unfold Link.streamsFor
  refine machs_vwalk_bind _ (arc_mapM z lo _ _ A uses fun u _ => ?_) ?_
  · have e : A u = fun n => (((side false (A u n) : ℕ) : Moulin.Fp), ((side true (A u n) : ℕ) : Fq)) := by
      funext n
      simp [side]
    rw [e]
    exact arc_seq z lo _ _ (one u false) (one u true)
  · have e : (fun u => (uses.map A).getD (uses.idxOf u) 0) = A := by
      funext u
      have : uses.idxOf u < uses.length := List.idxOf_lt_length_iff.2 (by simp [uses])
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [e]
    exact vwalk_ret kit _ _ _

theorem arc_all_k (hP : Plain tK T) (ht : l.task = tK) (hs : l.party ∈ Tri.members 0) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 ≠ b₂) (h1 : l.n = 1)
    (hm : ∀ o ∈ l.task.partners l.party, lo.1.names.getD (l.runs o) [] = mark (l.sid :: (l.ends o).map l.task.part)) :
    ∃ nl, VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (stepArcs l) nl (z, lo) ∧
      (fun i => nl.lookup i) = namedOf tK T l.party := by
  have walk (o) (ho : o ∈ (l.task.partyList ++ l.task.receiverList).erase l.party) (i j : Sit) (hi : i ∈ Tri.members 0) (hj : j ∈ Tri.members 0) :
      VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (l.streamsFor o i j) (T i j) (z, lo) := by
    rw [ht] at ho
    have hp : o ∈ l.task.partners l.party := by rw [ht]; exact partners_tK hs ho
    rw [← e3_of hi, ← e3_of hj]
    exact arc_walk_of z lo _ fun u b => arc_k z lo hP hr hb ht hp (hm o hp) _ _ u b
  refine ⟨_, arc_mapM z lo _ _ (fun j => (j, T l.party j, T j l.party)) _ fun j hj => ?_, funext fun i => ?_⟩
  · have ho := (List.mem_filter.1 hj).1
    have hj0 := (others_tK.1 (ht ▸ ho)).1
    exact arc_seq z lo _ _ (walk j ho _ _ hs hj0) (walk j ho _ _ hj0 hs)
  · rw [arc_lookup fun j => (T l.party j, T j l.party), namedOf, act_tK]
    by_cases e : i = l.party
    · subst e
      rw [if_neg (fun m => (others_tK.1 (ht ▸ (List.mem_filter.1 m).1)).2 rfl), if_neg (fun c => c.2 rfl)]
    · simp [ht, e, h1, Task.partyList, Task.receiverList, Task.parties, Task.receivers]

theorem arc_all_h {key : KeyInfo} (ht : l.task = tH key) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 = b₂) (h1 : l.n = 1)
    (hm : ∀ o ∈ l.task.partners l.party, lo.1.names.getD (l.runs o) [] = mark (l.sid :: (l.ends o).map l.task.part)) :
    ∃ nl, VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (stepArcs l) nl (z, lo) ∧
      (fun i => nl.lookup i) = namedOf (tH key) 0 l.party := by
  have walk (o i j : Sit) : VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (l.streamsFor o i j) 0 (z, lo) := by
    refine arc_walk_of z lo _ fun u b => ?_
    have : (fun n => side b ((0 : PairStreams) u n)) = fun _ => 0 := by funext n; cases b <;> rfl
    rw [this]
    exact arc_h z lo hr hb ht (hm o) i j u b
  refine ⟨_, arc_mapM z lo _ _ (fun j => (j, (0 : PairStreams), (0 : PairStreams))) _ fun j _ => arc_seq z lo _ _ (walk j _ _) (walk j _ _), funext fun i => ?_⟩
  rw [arc_lookup fun _ => ((0 : PairStreams), (0 : PairStreams)), namedOf, act_tH]
  by_cases e : i = l.party <;> simp [ht, others_tH, e, h1]
  intro u
  have := (act_tH key).symm ▸ mem_univ i
  simp only [act, mem_union] at this
  simpa [Task.partyList, Task.receiverList] using this.resolve_left (by simpa [Task.partyList] using u)

theorem arc_wide2 {wd : Sit → Vals} (hw : ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes, wideOf (fun x => gs2 T b₂ v (label "draw")
      (encode [(gs2 T b₂ v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide", le 2 x])) = wd j)
    (z : GameState Tri) (lo : (Lows kit).σ) (j : Sit) : ∃ lo' : (Lows kit).σ, lo'.2 = lo.2 ∧ lo'.1.names = lo.1.names ∧
      (wd j, (z, lo')) ∈ (fixed (machTab (streams2 T b₂ v) g h) (Hop.raise (lowH kit (.inr .wideMask) (z, lo)))).support := by
  obtain ⟨c, hc⟩ := hw j
  let u := gs2 T b₂ v (label "source") (encode [List.ofFn c, lo.1.hedge.1, le 8 lo.1.hedge.2])
  refine ⟨({ sourced lo.1 u with pos := 64 }, lo.2), rfl, rfl, (PMF.mem_support_bind_iff _ _ _).2 ⟨c, by simp, ?_⟩⟩
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  rw [← hc lo.1.hedge.1 (le 8 lo.1.hedge.2)]
  dsimp only [Function.comp]
  refine Prod.ext (congrArg wideOf (funext fun x => ?_)) rfl
  fin_cases x <;> rfl

theorem step_make (hrun : ∀ ys, ((streams2 T b₂ v).prf (label "run") (encode ys)).read 0 64 = mark ys) (hP : Plain tK T) {wd : Sit → Vals}
    (hw : ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes, wideOf (fun x => gs2 T b₂ v (label "draw")
      (encode [(gs2 T b₂ v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide", le 2 x])) = wd j)
    (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : Below) (e : ℕ) (y : Response Tri) (z : GameState Tri)
    (he : l.runBelow = .inl e) (ht : l.task = tK) (hs : l.party ∈ act tK) (h2 : l.seeds = []) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 ≠ b₂)
    (hmk : l.n = 1 → Marked (machLow2 _ g h hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf tK T l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer ((machLow2 _ g h hrun).core m))).support) :
    ∃ m', (machLow2 _ g h hrun).act (.step l r p) m y m' ∧ (machLow2 _ g h hrun).core m' = z ∧ (machLow2 _ g h hrun).Keeps 0 m m' := by
  by_cases h1 : l.n = 1
  · rw [if_pos h1, if_neg (by omega)] at hd
    obtain ⟨nl, w, hn⟩ := arc_all_k (T := T) (b₂ := b₂) (v := v) (g := g) (h := h) m.1.2 m.2 hP ht (act_tK ▸ hs) hr hb h1
      (fun o ho => (hmk h1 o ho).2)
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) _ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · rw [if_neg h1] at hd
    by_cases h23 : l.n = 23
    · rw [if_pos h23] at hd
      obtain ⟨lo, e1, e2, w⟩ := arc_wide2 (T := T) (b₂ := b₂) (v := v) (g := g) (h := h) hw m.1.2 m.2 l.party
      refine ⟨(((), z), lo), ⟨machs_step_wide _ g (machv_oraTab _ g _) l e he r p h23 0 ht m.1.2 m.2 lo _ w y z hd, ?_⟩, rfl,
        ?_, fun n hn => ?_⟩
      · show m.2.1.names <+: lo.1.names
        rw [e2]
      · show kit.m - m.2.2.2.length ≤ kit.m - lo.2.2.length + 0
        rw [e1]; exact le_rfl
      · show (lo.1.names.getD n []).length = 64
        rw [e2]
        exact hn
    · rw [if_neg h23] at hd
      exact ⟨(((), z), m.2), ⟨machs_step_inl _ g (machv_oraTab _ g _) l e he r p h1 (fun _ => h2) (fun c => h23 c.1) m.1.2 m.2 y z hd,
        List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩

theorem step_hand (hrun : ∀ ys, ((streams2 T b₂ v).prf (label "run") (encode ys)).read 0 64 = mark ys) {key : KeyInfo}
    (l : Link Tri) (r : Broadcast Tri) (p : Private Tri) (m : Below) (e : ℕ) (y : Response Tri) (z : GameState Tri)
    (he : l.runBelow = .inl e) (ht : l.task = tH key) (h2 : l.seeds = []) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 = b₂)
    (hmk : l.n = 1 → Marked (machLow2 _ g h hrun) m l)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf (tH key) 0 l.party else fun _ => none } 0 0).answer
      ((machLow2 _ g h hrun).core m))).support) :
    ∃ m', (machLow2 _ g h hrun).act (.step l r p) m y m' ∧ (machLow2 _ g h hrun).core m' = z ∧ (machLow2 _ g h hrun).Keeps 0 m m' := by
  by_cases h1 : l.n = 1
  · rw [if_pos h1] at hd
    obtain ⟨nl, w, hn⟩ := arc_all_h (T := T) (b₂ := b₂) (v := v) (g := g) (h := h) m.1.2 m.2 ht hr hb h1 (fun o ho => (hmk h1 o ho).2)
    exact ⟨(((), z), m.2), ⟨machs_step_one _ g (machv_oraTab _ g _) _ l e he r p h1 m.1.2 m.2 nl w hn y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
  · rw [if_neg h1] at hd
    exact ⟨(((), z), m.2), ⟨machs_step_inl _ g (machv_oraTab _ g _) l e he r p h1 (fun _ => h2) (by rw [ht]; simp) m.1.2 m.2 y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩
end MoulinMajority.ByteMove.Hand.Mach
