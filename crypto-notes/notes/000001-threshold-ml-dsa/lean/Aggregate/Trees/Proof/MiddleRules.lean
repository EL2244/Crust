import Aggregate.Inner.Proof.GameBase.Main
import Aggregate.Outer.Proof.Oracle.EndMore
import Aggregate.Outer.Proof.Reader.RefWalk
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.Statement.QuantumKeys
import Aggregate.Trees.Proof.Fidelity
import Aggregate.Trees.Statement.Middle
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Same
import Fips204.Proof.Number
import Fips204.Proof.Ring
import Quantum.Extract.Proof.CellsBase
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
open Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.InnerGame Aggregate.Iop.OneMessageWalk Aggregate.Iop.Oracle Aggregate.Iop.OracleEnd Compressed

/-! # The game of middle proofs meets the rules -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Tree.Rec Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

/-! ## Proofs with no registered tree -/
section Bare
variable {T : Sorts} {U Y S : Type} {c : Reading T U Y S} {G : Game T} {N : Nums} {D : DB (Cell T) T.Val}

/-- The game with no roll and no registered tree. -/
def bare (c : Reading T U Y S) (κ : ℚ) (G : Game T) : Game T := { OneMessageWalk.game c κ G with isCom _ _ := False }
/-- What each proof must meet. -/
def BareOk [Fintype Y] [Nonempty Y] (c : Reading T U Y S) (G : Game T) (N : Nums) : Prop :=
  ∀ st, c.admits st → (∃ t ∈ (c.trees st)[0]?, t.round = 0) ∧ c.rounds st ≤ N.R ∧
    ((c.trees st).map fun t => places t.capLog t.steps).sum ≤ N.n0 ∧ (∀ r, entries (c.trees st) r ≤ N.β) ∧
    (∀ t ∈ c.trees st, t.leafLab ≠ G.msgLab ∧ t.nodeLab ≠ G.msgLab) ∧ c.room st = 0 ∧
    (c.q st []).Fair ∧ (c.q st []).iop.Ordered 1 ∧ Timed (c.trees st) (c.q st []).iop 0 ∧
    (∀ c₀ c₁ com, c.found st c₀ c₁ [] → c.holds st com []) ∧
    ∀ ws, ¬ c.found st (ws 0) (ws 1) [] → Doomed (ENNReal.ofReal N.κ) (c.good st) ((c.q st []).iop.tree ws)

theorem roll_view {κ : ℚ} {ch : Chain T} : msgList ((bare c κ G).view D ch) = [] := dif_neg fun ⟨_, _, _, _, h⟩ => by cases h
theorem lost_before {κ : ℚ} {ch : Chain T} : (bare c κ G).before ((bare c κ G).view D ch) ↔
    Doomed (ENNReal.ofReal κ) (c.good ch.start) (((c.q ch.start []).walk
      (c.rows ch.start ((bare c κ G).words D ch)) (c.past ch (ch.vals D))).iop.tree
        (c.rows ch.start ((bare c κ G).words D ch))) := by
  show c.Lost κ _ (c.left _) ↔ _
  rw [Reading.left, roll_view]
  rfl
theorem lost_after {κ : ℚ} (ch : Chain T) (u : T.Val) : (bare c κ G).after ((bare c κ G).view D ch) u ↔
    Doomed (ENNReal.ofReal κ) (c.good ch.start) ((((c.q ch.start []).walk
      (c.rows ch.start ((bare c κ G).words D ch)) (c.past ch (ch.vals D))).step
        (c.rows ch.start ((bare c κ G).words D ch)) (c.stream u) (c.items (lastMsg ch))).iop.tree
        (c.rows ch.start ((bare c κ G).words D ch))) := by
  show c.Lost κ _ ((c.left _).step _ _ _) ↔ _
  rw [Reading.left, roll_view]
  rfl
theorem ext_view {κ : ℚ} (st : Start T) : (bare c κ G).ext ((bare c κ G).view D (.first st)) ↔
    c.found st (c.rows st ((bare c κ G).words D (.first st)) 0) (c.rows st ((bare c κ G).words D (.first st)) 1) [] := by
  show c.found _ _ _ (msgList _) ↔ _
  rw [roll_view]
  rfl

variable [Fintype Y] [Nonempty Y]
theorem doom_keeps (ok : BareOk c G N) {ch : Chain T} {k : T.CV} {m : T.Msg} {u : T.Val}
    (hr : (bare c N.κ G).Ready D (.next ch k m)) (hu : D ch.last = some u)
    (ha : (bare c N.κ G).after ((bare c N.κ G).view D ch) u) :
    (bare c N.κ G).before ((bare c N.κ G).view D (.next ch k m)) := by
  obtain ⟨h0, -, -, -, -, -, -, ho, ht, -⟩ := ok ch.start hr.2.1.1
  set ws := c.rows ch.start ((bare c N.κ G).words D ch)
  set ws' := c.rows ch.start ((bare c N.κ G).words D (.next ch k m))
  set tr := c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream u)] with htr
  have hlen : tr.length = ch.round + 1 := by
    rw [htr, List.length_append, Reading.length_past hr.1.1]
    rfl
  have hagree : ∀ j, Before (c.trees ch.start) (0 + tr.length) j → ws' j = ws j := by
    rintro j ⟨t, ht', hlt⟩
    refine c.rows_congr fun p x hp => words_next ?_
    obtain ⟨t', ht'', hround, -⟩ := locate_tree hp
    obtain rfl := Option.some.inj (ht''.symm.trans ht')
    omega
  obtain ⟨h1, n', h2, h3⟩ := walk_before tr _ 1 0 (by simp [htr]) ho ht
    (fun j hj => let ⟨t, ht', hz⟩ := h0; ⟨t, by rwa [show j = 0 by omega], by omega⟩) hagree
  have ha' := (lost_after ch u).1 ha
  rw [lost_before]
  show Doomed _ (c.good ch.start) (((c.q ch.start []).walk ws'
    (c.past (.next ch k m) ((Chain.next ch k m).vals D))).iop.tree ws')
  rw [Reading.past_next hu, ← htr, h1, Local.tree_congr _ n' _ ws' h2 fun j hj => hagree j (h3 j hj), htr, walk_append]
  exact ha'

theorem doom_refuses (ok : BareOk c G N) (hst : ¬ (bare c N.κ G).system.ST D) {r : Run T} {u : T.Val}
    (hr : (bare c N.κ G).Ready D r.chain) (hl : (bare c N.κ G).Named D r.chain.start r.named)
    (ho : ∀ p ws, r.opened p = some ws → ws ∈ (bare c N.κ G).words D r.chain p)
    (ha : (bare c N.κ G).after ((bare c N.κ G).view D r.chain) u) : ¬ (bare c N.κ G).accepts r (r.chain.vals D) u := by
  rintro ⟨m, out, hend, hgood, hplaces⟩
  have hn : r.named.headD [] = [] := by rw [List.length_eq_zero_iff.1 hl.1]; rfl
  rw [hn] at hend hplaces
  have hf := (ok r.chain.start hr.2.1.1).2.2.2.2.2.2.1
  set ws' := c.rows r.chain.start ((bare c N.κ G).words D r.chain)
  have hloc := (Local.walk_local (ws' := ws') m _ _ fun a hmem => by
    obtain ⟨p, hp, hne⟩ := hplaces a hmem
    obtain ⟨row, hrow⟩ := Option.ne_none_iff_exists'.1 hne
    rw [c.rows_eq (w := fun p => {w | r.opened p = some w})
      (fun p _ h _ h' => Option.some.inj (h.symm.trans h')) hp hrow]
    exact c.rows_eq (Game.words_unique hst _) hp (ho p row hrow)).2.2
  have hd : Doomed (ENNReal.ofReal N.κ) (c.good r.chain.start)
      (((c.q r.chain.start []).walk ws' (c.past r.chain (r.chain.vals D) ++
        [(c.items (lastMsg r.chain), c.stream u)])).iop.tree ws') := by
    rw [walk_append]
    exact (lost_after r.chain u).1 ha
  exact ((open_walk U Y T.Ws S _ ws' m (fair_walk ws' _ _ hf)).2.2 _ _ hd).2 out (hloc.trans hend) hgood

theorem doom_line [Fintype T.Val] (hκ : 0 ≤ N.κ) (hy : ∀ y, Compressed.chance {u | c.stream u = y} = 1 / Fintype.card Y)
    (ok : BareOk c G N) {ch : Chain T} (hr : (bare c N.κ G).Ready D ch)
    (hb : (bare c N.κ G).before ((bare c N.κ G).view D ch)) :
    Compressed.chance {u | ¬ (bare c N.κ G).after ((bare c N.κ G).view D ch) u} ≤ N.κ := by
  set v := (bare c N.κ G).view D ch
  have hf : (c.left v).Fair := by
    rw [Reading.left, roll_view]
    exact fair_walk _ _ _ (ok ch.start hr.2.1.1).2.2.2.2.2.2.1
  have h1 := ((open_walk U Y T.Ws S _ _ (c.items (lastMsg ch)) hf).2.2 _ _ hb).1
  rw [Pr_uniform_eq_chance, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hκ)] at h1
  set B := {y | ¬ Doomed (ENNReal.ofReal N.κ) (c.good v.chain.start)
    (((c.left v).step (c.rows v.chain.start v.words) y (c.items (lastMsg ch))).iop.tree (c.rows v.chain.start v.words))}
  have h2 := chance_le_of_encard (I := B) (n := B.ncard) (Set.toFinite B).cast_ncard_eq.ge
    (fun y => {u | c.stream u = y}) (B := {u | c.stream u ∈ B}) (p := 1 / Fintype.card Y)
    (by positivity) (fun u hu => ⟨_, hu, rfl⟩) fun y => (hy y).le
  rw [mul_one_div] at h2
  exact h2.trans (by exact_mod_cast h1)

theorem bare_rules [Fintype T.Val] (hκ : 0 ≤ N.κ) (hU : Uniform G c.stream N) (ok : BareOk c G N) :
    Oracle.Rules (bare c N.κ G) N := by
  obtain ⟨hd, hc, hy, hk⟩ := hU
  refine ⟨hd, hc, fun st ρ ρ' h _ _ => ?_, fun st p lab l hs => ?_, ⟨fun ch => ?_, hk⟩,
    fun ch hr => ⟨?_, fun pre hp => ?_⟩, fun ch hr => ⟨?_, fun _ => Nat.zero_le _, fun h => absurd hr.1 h⟩,
    fun st p hp => hp.elim, fun D st hst hr hx => ?_, fun D ch k m u _ hr hu ha => doom_keeps ok hr hu ha,
    fun D r u hst hr hl ho ha => doom_refuses ok hst hr hl ho ha,
    fun D ch _ hr hb _ => doom_line hκ hy ok hr hb, fun _ => ⟨hκ, fun _ => le_rfl⟩,
    fun D st com l hst hr hcom hl hx => ?_⟩
  · by_cases ha : c.admits st
    · have := h.1.trans (h.2.1.trans ((if_pos ha).trans (ok st ha).2.2.2.2.2.1).le)
      omega
    · have := h.1.trans (h.2.1.trans (if_neg ha).le)
      omega
  · by_cases ha : c.admits st
    · obtain ⟨t, ht, h⟩ := label_of_shape ((if_pos ha).symm.trans hs)
      have := (ok st ha).2.2.2.2.1 t ht
      rcases h with rfl | rfl
      exacts [this.1, this.2]
    · cases (if_neg ha).symm.trans hs
  · by_cases ha : c.admits ch.start
    · refine le_trans (le_of_eq (congrArg List.length (if_pos ha))) ?_
      exact (List.length_take_le _ _).trans ((ok _ ha).2.2.2.1 _)
    · exact le_trans (le_of_eq (congrArg List.length (if_neg ha))) (Nat.zero_le _)
  · exact le_trans hr.2 (ok _ hr.1).2.1
  · have hs := Chain.start_of_mem_prefixes hp
    exact ⟨hs ▸ hr.1, hs ▸ lt_of_le_of_lt (Chain.round_le_of_mem_prefixes hp) hr.2⟩
  · have e : {p | (bare c N.κ G).shape ch.start p ≠ none} = {p | shapeAt c.hw (c.trees ch.start) p ≠ none} :=
      Set.ext fun p => by simp [bare, OneMessageWalk.game, Reading.game, hr.1]
    rw [e]
    exact (encard_shape _ _).trans (by exact_mod_cast (ok _ hr.1).2.2.1)
  · rw [lost_before]
    exact (ok st hr.2.1.1).2.2.2.2.2.2.2.2.2.2 _ fun h => hx ((ext_view st).2 h)
  · show c.holds st _ (l.headD [])
    rw [List.length_eq_zero_iff.1 hl.1]
    exact (ok st hr.2.1.1).2.2.2.2.2.2.2.2.2.1 _ _ _ ((ext_view st).1 hx)
end Bare

/-! ## The middle proof -/
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (sorts cut)
open Aggregate.Iop.Fidelity.OneMessage (wordAt)
open Aggregate.Iop.Fields (K E4)

theorem sound_more : ∀ {ss : List (Step K)} {a b : ℕ}, 0 < a → 0 < b → Sound a ss → Sound b ss
  | [], _, _, _, _, _ => trivial
  | .skip _ :: ss, _, _, _, _, h => sound_more (ss := ss) (by omega) (by omega) h
  | .msg _ _ :: ss, _, _, _, _, h => sound_more (ss := ss) (by omega) (by omega) h
  | .cap _ _ :: ss, _, _, _, _, h => sound_more (ss := ss) (by omega) (by omega) h
  | .draw _ _ _ :: _, _, _, _, hb, h => ⟨hb, h.2⟩
  | .more _ :: _, _, _, ha, _, h => absurd h.1 ha.ne'

theorem timed_of [Fintype K] {Row S : Type} {ts : List (Shape sorts)} {p : Iop Row S} {ss : List (Step K)} (h : FollowsQ p ss) :
    ∀ {r off}, (∀ x ∈ sites r off ss, ∃ t ∈ ts[x.1]?, t.round = x.2.1) → Timed ts p r := by
  induction h with
  | refuse | ret => exact fun _ => trivial
  | skip _ _ ih | more _ _ ih => exact fun h => ih h
  | msg _ _ _ ih => exact fun h a => ih a h
  | cap _ _ ih => exact fun h => ⟨h _ List.mem_cons_self, fun _ => ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  | draw _ _ _ _ _ ih => exact fun h a => ih a h
  | read _ ih => exact fun h a => ih a h

/-- The words that the steps absorb. -/
def total : List (Step K) → ℕ
  | [] => 0
  | .skip ops :: ss | .msg ops _ :: ss => lens ops + total ss
  | .cap _ n :: ss => 7 * n + total ss
  | _ :: ss => total ss

variable {c : Size} {Ms : ℕ → Fin 4 → ℕ → ℕ → E4}
/-- The counts of a size class. -/
def Counts (c : Size) : Prop := sites 0 c.first c.steps = [(1, c.second.1, c.second.2, 896)] ∧ 0 < c.second.1 ∧
  c.second.1 < Walk.rounds c.steps ∧ Walk.rounds c.steps ≤ 911 ∧ (lead c.steps).1 = 0 ∧ c.first + total c.steps < 2 ^ 15 ∧
  (let y := Core.pinned c; y.plan.c₀.n + y.plan.c₀.rate - 7 = 14 ∧ y.plan.c₁.n + y.plan.c₁.rate - 7 = 12 ∧
    4 * 2 ^ y.plan.k₁ = 128 ∧ y.cols ≤ 64 ∧ y.lty = 4 ∧ y.MU = 20 ∧ y.M = 19) ∧ c.lay.MU = 20 ∧ c.lay.M = 19
theorem counts (hc : c ∈ sizes) : Counts c ∧ Core.pinned c ∈ More.middles := by
  simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨by unfold Counts; decide +kernel, .head _⟩
  all_goals exact ⟨by unfold Counts; decide +kernel, .tail _ (.head _)⟩

theorem middle_ordered (S : More.System K E4) (y) : (Core.middleQ wordAt S y).Ordered 1 := by
  unfold Core.middleQ Core.openingQ
  refine Local.ordered_after (fun _ => Local.ordered_after (fun _ => ?_) _) _
  refine And.intro rfl fun _ => Local.ordered_after (fun _ => Local.ordered_after (fun _ => ?_) _) _
  refine And.intro (by omega) fun _ => Local.ordered_after (fun _ => ?_) _
  refine fun _ => Local.ordered_after (fun _ => ?_) _
  exact And.intro (by omega) fun _ => Local.ordered_after (fun _ => by trivial) _

attribute [local irreducible] Core.middleQ Core.steps
theorem game_eq : middleGame c Ms = bare (middleReading c Ms) nums.κ (Shown.base PinsTie.doms) := rfl
theorem places_le : places 7 (List.replicate 14 1) + (places 7 (List.replicate 12 1) + 0) ≤ 41243424 := by decide +kernel
theorem entries_le (h : 0 < c.second.1) (tag : K) (r : ℕ) : entries (c.trees tag) r ≤ 160 := by
  simp only [entries, Size.trees, List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split_ifs <;> first | omega | simp
theorem labels_ne (tag : K) : ∀ t ∈ c.trees tag,
    t.leafLab ≠ (Shown.base PinsTie.doms).msgLab ∧ t.nodeLab ≠ (Shown.base PinsTie.doms).msgLab := by
  have lab (n : Fin (2 ^ 24)) (h : n.val < 3) : (tag, n) ≠ (Shown.base PinsTie.doms).msgLab := fun e => by
    have := (congrArg (·.2.val) e).trans (Shown.label_dom 1 (x := 0x29) (by norm_num))
    dsimp only at this
    omega
  intro t ht
  simp only [Size.trees, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact ⟨lab _ (by decide), lab _ (by decide)⟩

theorem middle_ok (hF : Core.FollowsStmt) (hD : Core.DoomedStmt) (hc : c ∈ sizes) :
    BareOk (middleReading c Ms) (Shown.base PinsTie.doms) nums := fun st ha => by
  obtain ⟨⟨n1, n2, n3, n4, -, -, ⟨-, -, -, -, n5, -⟩, -⟩, hy⟩ := counts hc
  obtain ⟨snd, fol⟩ := hF Q limbs Q.limb embAlg (Pinned.tied_unit limbs.U) _ hy
  have fol : FollowsQ (Core.middleQ wordAt (systemOf c Ms st) (Core.pinned c)) c.steps := fol _ _ _ _ _
  obtain ⟨fair, iop⟩ := walk_fair K _ _ _ _ c.first fol (sound_more one_pos (Nat.succ_pos _) snd)
  have e : ((middleReading c Ms).q st []).iop = Core.middleQ wordAt (systemOf c Ms st) (Core.pinned c) :=
    by simp only [middleReading]; exact (Shown.reread_iop _ _).trans iop
  rw [e]
  rw [show (middleReading c Ms).rounds st = Walk.rounds c.steps by simp only [middleReading],
    show (middleReading c Ms).trees st = c.trees st.tag by simp only [middleReading]]
  have timed := timed_of (ts := c.trees st.tag) fol (r := 0) (off := c.first) fun x hx => by
    rw [n1, List.mem_singleton] at hx
    subst hx
    exact ⟨_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, labels_ne _, ?_, ?_, middle_ordered _ _, timed, ?_, fun ws no => ?_⟩
  · exact ⟨_, rfl, rfl⟩
  · rw [show nums.R = 911 from rfl]; exact n4
  · simp only [Size.trees, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show nums.n0 = 41243424 from rfl]; exact places_le
  · rw [show nums.β = 160 from rfl]; exact entries_le n2 _
  · simp only [middleReading]
  · simp only [middleReading]; exact Shown.reread_fair fair _
  · simp only [middleReading, Near]
    rintro _ - - ⟨_, -, h⟩
    exact ⟨_, h⟩
  · simp only [middleReading, Near] at no ha ⊢
    refine hD _ hy _ _ _ _ _ ws ⟨by rw [n5]; exact ha.2.trans_lt (by norm_num), ?_, fun a h1 h2 => no ⟨a, h1, h2⟩⟩
    refine le_trans ?_ (middle_lay hc).2
    rw [List.length_cons, Shown.cut, List.length_take, len_eq]
    omega
theorem middle_rules (hF : Core.FollowsStmt) (hD : Core.DoomedStmt) [Fintype sorts.Val] (hc : c ∈ sizes) :
    Oracle.Rules (middleGame c Ms) nums :=
  game_eq ▸ bare_rules (by norm_num [nums, FoldGame.tableOne])
    (uniform ([] : List (OneMessage.System Unit)) PinsTie.doms) (middle_ok hF hD hc)

theorem ideal_middle (hF : Core.FollowsStmt) (hD : Core.DoomedStmt) : IdealMiddle := by
  intro c hc Ms Mem _ _ _ k A ψ q d n hA hψ
  have rules := middle_rules (Ms := Ms) hF hD hc
  have pos : (0 : ℚ) ≤ nums.κ := by simp [nums, FoldGame.tableOne]
  have ch : Charges (middleGame c Ms) fun _ _ => nums.κ :=
    ⟨fun _ _ => pos, fun _ _ ch _ _ _ hr _ => (rules.lines ch).2 hr.2.1⟩
  have luck : A.lucky ψ (fun _ _ => nums.κ) ≤ n / 2 ^ 218 :=
    (CompileOuter.lucky_le_calls pos (fun _ _ => le_rfl) hA hψ).trans (le_of_eq (by
      simp [nums, FoldGame.tableOne]; ring))
  refine ⟨fun hq => ?_, fun a e ha he => le_trans
    (ext_recorded _ Mem k _ _ _ A ψ q d n a e rules nums_ok ch hA hψ ha he) ?_⟩
  · subst hq
    refine (FoldGame.prob_mono A ψ (B := ExtFails (middleGame c Ms)) fun D h => h.elim .inl id).trans
      ((ext_zero _ Mem k _ _ _ A ψ d n rules nums_ok ch hA hψ).trans (add_le_add luck (le_of_eq ?_)))
    simp only [nums, FoldGame.tableOne]
    push_cast
    rw [pow_succ (2 : ℝ) 448]
    generalize (2 : ℝ) ^ 448 = x
    ring
  generalize A.lucky ψ (fun _ _ => nums.κ) = x at luck
  generalize nums = N
  have amp0 (κ : ℝ) : 0 ≤ amp N q d n κ := by unfold amp r0; positivity
  have a1 := amp0 N.κ
  have a2 := amp0 0
  unfold yBound r0
  gcongr

end Aggregate.Tree
