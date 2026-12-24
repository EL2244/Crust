import MoulinHelped.Sealed.OnBytes.Witness.Two.WalkHeard
import MoulinHelped.Sealed.OnBytes.Witness.RunBase
/-! # The answers to one process in the run on bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type}

variable (g j) in
/-- The answers to party j, whose pair keys and hedge are 0. -/
def asks (x : Want Tri) : x.Ans := eval g (x.real j (fun _ => 0) 0)
variable (N g j) in
def needed (rid old : Dig) (f : Face Tri) (x : Need Tri) : x.Ans := eval (asks g j) (needs j N.form rid old f x)
theorem ev_want (w : (x : Want Tri) → x.Ans) (x : Want Tri) : eval w (want x) = w x := rfl
theorem asks_hash (Q : Quiet g h T) (x) : asks g j (.hash x) = (0 : Dig) := Q.hash _
theorem total_zero : ∀ l : List Sit, total (l.map fun _ => (0 : Mark)) = 0
  | [] => rfl
  | _ :: l => by rw [List.map_cons, total, List.foldr_cons, show List.foldr _ 0 _ = total _ from rfl, total_zero l]; rfl
theorem asks_due (Q : Quiet g h T) (v s) : asks g j (.due v s 0) = true := by
  unfold asks Want.real
  rw [eval_map, eval_mapM]
  exact decide_eq_true ((total_zero _).symm.trans (congrArg total (List.map_congr_left fun i _ => (Q.mark 0 .view i j v).symm)))
variable (N j) in
/-- The tags on the message b cover bytes. -/
def Covers (f : Face Tri) (b : Message Tri) : Prop := j ∈ f.echo → ∀ i ≠ j, Spelt (N.wire.said f j (b.entry i))
theorem inner_eq (Q : Quiet g h T) (c old new k x) : let y := Hop.eval (needed N g j a.rid old (faceOf a.memory k)) (Sessions.step N.form.level j l c a.memory k x)
    ∃ tags, eval (asks g j) (a.inner j N.form l c old new k x) = ((y.1.1, tags), y.2) ∧ ∀ b, y.1.1 = .sent b → Covers N j (faceOf y.2 k) b → ∀ i ≠ j, tags i = 0 := by
  intro y
  unfold Proc.inner
  rw [eval_bind, eval_via]
  rw [show Hop.eval (fun z => Hop.eval (asks g j) (needs j N.form a.rid old (faceOf a.memory k) z)) (Sessions.step N.form.level j l c a.memory k x) = y from rfl]
  clear_value y
  dsimp only
  split
  · rename_i b e
    split_ifs with u
    · refine ⟨_, (eval_bind ..).trans rfl, fun b' e' cv i ne => ?_⟩
      cases e.symm.trans e'
      obtain ⟨p, q, s, c, d⟩ := cv u i ne
      rw [eval_each]
      show g (.inr (.keyed 0 (.echo j i new (N.wire.said (faceOf y.2 k) j (b.entry i))))) = _
      rw [s]; exact Q.echo _ _ _ _ _ _ c d
    · exact ⟨_, (eval_bind ..).trans rfl, fun _ _ _ _ _ => rfl⟩
  · exact ⟨_, (eval_bind ..).trans rfl, fun _ _ _ _ _ => rfl⟩
theorem asks_close (Q : Quiet g h T) (v m) : let z := asks g j (.close .view v univ false m)
    z.1.flatMap List.ofFn ++ z.2.1.flatMap List.ofFn ++ z.2.2 = zeros 144 ++ m := by
  have two : (others (univ : Finset Sit) j).length = 2 := by rw [others, length_sort, card_erase_of_mem (mem_univ j)]; rfl
  have a : eval g ((others univ j).mapM fun i => at' (.keyed ((fun _ => 0) i) (.mark .view j i v))) = List.replicate 2 (0 : Mark) := by
    rw [eval_mapM, ← two, ← List.map_const']; exact List.map_congr_left fun i _ => Q.mark ..
  unfold asks Want.real
  simp only [eval_bind, a, Bool.false_eq_true, if_false, eval_pure]
  rw [show eval g (at' (.cover ..)) = (0 : Stream) from Q.cover .., show under 0 (List.replicate 48 0 ++ m) = List.replicate 48 0 ++ m from
    List.ext_getElem (by simp [under]) fun k _ _ => by
      refine Fin.ext ?_
      simp only [under, List.getElem_mapIdx, ByteMove.Two.Walk.nth_zero, Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.xor_zero], ← List.append_assoc]
  exact congrArg (· ++ m) (by decide +kernel)
theorem under_zero (m : Bytes) : under 0 m = m := List.ext_getElem (by simp [under]) fun k _ _ => by
  refine Fin.ext ?_
  simp only [under, List.getElem_mapIdx, ByteMove.Two.Walk.nth_zero, Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.xor_zero]
theorem asks_last (Q : Quiet g h T) (v m) : let z := asks g j (.close .view v univ true m)
    z.1.flatMap List.ofFn ++ z.2.1.flatMap List.ofFn ++ z.2.2 = zeros 272 ++ m := by
  have two : (others (univ : Finset Sit) j).length = 2 := by rw [others, length_sort, card_erase_of_mem (mem_univ j)]; rfl
  have a (f : Sit → Sit × Sit) : eval g ((others univ j).mapM fun i => at' (.keyed ((fun _ => 0) i) (.mark .view (f i).1 (f i).2 v))) = List.replicate 2 (0 : Mark) := by
    rw [eval_mapM, ← two, ← List.map_const']; exact List.map_congr_left fun i _ => Q.mark ..
  have b : eval g (((others univ j).zip (List.replicate 2 (0 : Mark))).mapM fun x => at' (.markHash v x.1 j x.2)) = List.replicate 2 (0 : Dig) := by
    rw [eval_mapM]
    exact (List.map_congr_left (g := fun _ => (0 : Dig)) fun i _ => Q.markHash ..).trans (by rw [List.map_const']; simp [two])
  unfold asks Want.real
  simp only [eval_bind, a (j, ·), a (·, j), b, if_true, eval_pure]
  rw [show eval g (at' (.cover ..)) = (0 : Stream) from Q.cover .., under_zero, ← List.append_assoc]
  exact congrArg (· ++ m) (by decide +kernel)
/-- The pads of the run. -/
def unit : Vals := Pi.single 0 (1, 0)
def sgn (i : Sit) : Vals := if i.val = 0 then unit else if i.val = 1 then -unit else 0
theorem signers_eq (key : KeyInfo) : (tb key).signers = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  show ({j ∈ univ | Tri.point j ∈ ({1, 2} : Finset ℕ)} : Finset Sit) = _; decide
def far : Vals := Pi.single 2021 (1, 0)
/-- The pad of the deposit. -/
def dep (i : Sit) : Vals := sgn i + if i.val = 0 then far else if i.val = 2 then -far else 0
theorem nth_lane (p : Sit × Sit) : nth (lane p) = if p.1.val = 0 ∧ p.2.val = 1 then unit else if p.1.val = 0 ∧ p.2.val = 2 then far else 0 := by
  funext k; unfold nth lane unit far
  by_cases u : p.1.val = 0 <;> by_cases v : p.2.val = 1 <;> by_cases w : p.2.val = 2 <;> by_cases z : k = 0 <;> by_cases y : k = 2021 <;> simp [u, v, w, z, y] <;> omega
theorem asks_lanes (Q : Quiet g h T) (v) (s : Finset Sit) : eval g (padOf j s fun i => at' (.keyed ((fun _ => 0) i) (.pad v (Sessions.pairOf j i)))) =
    ∑ i ∈ s.erase j, if j < i then nth (lane (Sessions.pairOf j i)) else -nth (lane (Sessions.pairOf j i)) := by
  unfold padOf; rw [eval_map, eval_mapM]
  have e (i : Sit) : eval g ((fun y : Lane => if j < i then nth y else -nth y) <$> at' (.keyed ((fun _ => 0) i) (.pad v (Sessions.pairOf j i)))) =
      if j < i then nth (lane (Sessions.pairOf j i)) else -nth (lane (Sessions.pairOf j i)) := by
    rw [eval_map]; exact congrArg (fun y : Lane => if j < i then nth y else -nth y) (Q.pad ..)
  simp only [e]
  rw [others, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]
theorem asks_pad (Q : Quiet g h T) (v) (m : j ∈ (tb key).signers) :
    eval g (padOf j (tb key).signers fun i => at' (.keyed ((fun _ => 0) i) (.pad v (Sessions.pairOf j i)))) = sgn j := by
  rw [asks_lanes Q]; simp only [nth_lane]
  rw [signers_eq] at m ⊢
  rw [sum_erase_eq_sub m, sum_pair (by decide)]
  rcases mem_insert.1 m with rfl | m
  · simp [sgn, Sessions.pairOf, Fin.lt_def, Fin.le_def]
  · rw [mem_singleton.1 m]; simp [sgn, Sessions.pairOf, Fin.lt_def, Fin.le_def]
theorem asks_dep (Q : Quiet g h T) (v) : eval g (padOf j univ fun i => at' (.keyed ((fun _ => 0) i) (.pad v (Sessions.pairOf j i)))) = dep j := by
  rw [asks_lanes Q]; simp only [nth_lane]
  rw [sum_erase_eq_sub (mem_univ j), show (univ : Finset Sit) = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} by decide, sum_insert (by decide), sum_pair (by decide)]
  fin_cases j <;> simp [dep, sgn, Sessions.pairOf, Fin.lt_def, Fin.le_def]
/-- The tests on an inner reply pass. -/
theorem heard (Q : Quiet g h T) {O P : Type} {R : P → Type} {t late} {x : MoulinHelped.Run Tri O O P R β} {r handed k s b rid old f} (hw : x.wait = some k)
    (hl : x.log.head? = some (s, b)) (e) (he : e = if s.spread then handed false else r.list) (own : s.lists → e x.party = b.entry x.party)
    (ok : ∀ i ∈ s.echo.erase x.party, Spelt (N.wire.said f i (e i))) :
    eval (needed N g j rid old f) (hear t late x r handed 0) = some (.inr (k r e)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← he, if_neg (fun u => u.2 (own u.1)), filter_eq_empty_iff.2 fun i m u => ?_]
  · rfl
  obtain ⟨y, z, e', c, d⟩ := ok i m
  have : needed N g j rid old f (.check t i late x.transcript.past (e i) 0) = true := by
    show decide ((0 : Mac) = g (.inr (.keyed 0 (.echo i j old (N.wire.said f i (e i)))))) = true
    rw [e', Q.echo _ _ _ _ _ _ c d]; exact decide_eq_true rfl
  simp only [eval_call, Pi.zero_apply] at u
  rw [this] at u; cases u
theorem proceed_eq (Q : Quiet g h T) {rid old f t} (x : Phase Tri) (p) : eval (needed N g j rid old f) (proceed t x p) =
    eval (needed N g j rid old f) (send t true x (servedW h p).2) := by
  rw [proceed, eval_bind, eval_asked, show (fun z => needed N g j rid old f (.ora z)) = h from funext Q.ora]
theorem block_zero (m k p : ℕ) : block m (zeros k) p = 0 := by
  funext i; simp only [block, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem taggers_all (d) : taggers (tb key) d = univ := by unfold taggers; split_ifs <;> rfl
theorem coins_zero (Q : Quiet g h T) (salt) : eval (asks g j) (a.coins j salt) = 0 := by
  unfold Proc.coins; split_ifs
  · rw [eval_bind, eval_map, eval_each]; funext i c; rw [eval_map]; exact Q.dither ..
  · rfl
variable (N g j l) in
/-- The process reads the bytes and takes the input. -/
def fed (ar : List (Request (types Tri Unit))) (a : Proc Tri) (y : Feed) : Option (Word Tri × Proc Tri) :=
  eval (asks g j) (a.take j N.form l ar (eval (asks g j) (a.reads j N.form l y)))
structure Stand (key : KeyInfo) (n : ℕ) (a : Proc Tri) : Prop where (task : a.t = tb key) (live : a.live = true) (rid : a.rid = 0) (len : a.past.length + 1 = n)
variable (key j) in
def Ready (own : Sit → OutputShares) (p : ReadyBatch) (m : Memory Tri) : Prop := ∃ x₀ x, m.batch = some x₀ ∧ m.phases 0 = some x ∧ m.phases 1 = none ∧
  x.own = own j ∧ x.transcript.task = tb key ∧ x.result = some (some p)
end MoulinHelped.Sealed.OnBytes.Run
