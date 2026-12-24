import MoulinMajority.Sealed.Adaptive.Witness.Setting
import MoulinMajority.Proof.CallFlowBlind
/-! # The budget is tight -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval_bind eval_pure eval_map eval_via fixed_bind fixed_eval)
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sealed.Seen (whole none' eval_mapM)
open MoulinMajority.Sealed.Seen.Any (request g₁)
open MoulinMajority.Witness.Keyed (s₁)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α ι : Type} {D : Form G V} {o : Tables G} {w : Config (layered D)} {i : Party G}

theorem ran_then {β : Type} {p : Net D α} {f : α → Net D β} {a w'} (h : ran o p w = (a, w')) : ran o (p >>= f) w = ran o (f a) w' := by rw [ran_bind, h]
theorem ran_each {n : ℕ} {f : Fin n → Net D α} {v : Fin n → α} (h : ∀ i, ran o (f i) w = (v i, w)) : ran o (each n f) w = (v, w) := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih => rw [each_succ, ran_then (h 0), ran_then (ih fun i => h i.succ)]; exact congrArg (·, w) (Fin.cons_self_tail v)
theorem ran_mapM {f : ι → Net D α} {v : ι → α} (h : ∀ i, ran o (f i) w = (v i, w)) (l : List ι) : ran o (l.mapM f) w = (l.map v, w) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ran_then (h a), ran_then ih]; rfl
/-- The program calls oracles and does nothing else. -/
def Asks : Net D α → Prop | .ret _ => True | .draw .. => False | .ask x k => x.isOracle ∧ ∀ y, Asks (k y)
theorem Asks.bind {β : Type} {p : Net D α} {f : α → Net D β} (h : Asks p) (h' : ∀ a, Asks (f a)) : Asks (p >>= f) := by
  show Asks (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Asks.each {n : ℕ} {f : Fin n → Net D α} (h : ∀ i, Asks (f i)) : Asks (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Asks.fixed {p : Net D α} (h : Asks p) : fixed o (p.serve (model D).answer w) = .pure (ran o p w) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih =>
    cases x with
    | oracle z => exact ih _ (h.2 _)
    | _ => exact nomatch h.1
/-- The tag on failed from a to b. -/
def failAt (o : Tables G) (K : Party G × Party G → Dig) (rid : Dig) (a b : Party G) : Mark := o (.inr (.keyed (K (pairOf a b)) (.mark .failed a b rid)))
theorem close_eq (K h rid m) : ∃ hs, Hop.eval o (Want.real i (fun j => K (pairOf i j)) h (.close .failed rid univ true m)) = ((others univ i).map (failAt o K rid i), hs,
    under (o (.inr (.cover .failed (total ((others univ i).map (failAt o K rid · i))) rid i))) (List.replicate 48 0 ++ m)) := by
  have a : Hop.eval o ((others univ i).mapM fun j => at' (.keyed (K (pairOf i j)) (.mark .failed j i rid))) = (others univ i).map (failAt o K rid · i) := by
    rw [eval_mapM]; exact List.map_congr_left fun j _ => by rw [swap]; rfl
  rw [Want.real, eval_bind, eval_bind, a, eval_mapM, if_pos rfl, eval_bind, eval_bind]
  exact ⟨_, rfl⟩
theorem sum_failed {K rid} {v : Party G → Word G} (h : ∀ j, ∃ y, v j = .sealed ((others univ j).map (failAt o K rid j), y)) (i) :
    sumFor v i = total ((others univ i).map (failAt o K rid · i)) := by
  refine congrArg total (List.map_congr_left fun j m => ?_)
  obtain ⟨y, e⟩ := h j
  have : j ≠ i := (mem_erase.1 ((mem_sort _).1 m)).1
  simp only [e]
  rw [MoulinMajority.Sealed.Seen.lookup_zip (G := Old G) (l := others univ j) _ ((mem_sort _).2 (mem_erase.2 ⟨this.symm, mem_univ _⟩))]; rfl
theorem still_disclosed (a : Proc G) (keys h) : MoulinMajority.Sessions.Still ((disclosed a i).via (Want.real i keys h)) := by
  have m (l : List (Party G)) : MoulinMajority.Sessions.Still (l.mapM fun j => want (.runKey j a.rid)) := by
    induction l with
    | nil => exact .ret _
    | cons j l ih => rw [List.mapM_cons]; exact MoulinMajority.Sessions.Still.bind ⟨fun _ => trivial⟩ fun _ => ih.bind fun _ => .ret _
  exact (MoulinMajority.Sessions.Still.bind (p := want _) ⟨fun _ => trivial⟩ fun _ => (m _).bind fun _ => .ret _).via (still_real i keys h)
theorem block_get : ∀ (l : List Dig) (n : ℕ) (k : Fin 64), (l.flatMap List.ofFn).getD (64 * n + k) 0 = l.getD n 0 k
  | [], _, _ => rfl
  | a :: l, 0, k => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
  | a :: l, n + 1, k => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn, show 64 * (n + 1) + k - 64 = 64 * n + k by omega]
    exact block_get l n k
/-- The opened bytes hold the run key of each partner. -/
theorem key_get (a : Proc G) (keys h) {j} (m : j ∈ partners a.t i) (k : Fin 64) : (List.replicate 48 0 ++ Hop.eval o ((disclosed a i).via (Want.real i keys h))).getD
    (48 + 64 * ((places a.t i).length + (partners a.t i).idxOf j) + k) 0 = o (.inr (.keyed (keys j) (.run a.rid (pairOf i j)))) k := by
  rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, Nat.add_assoc, Nat.add_sub_cancel_left, eval_via, disclosed, eval_bind, eval_bind,
    eval_pure, eval_mapM, disclosure, block_get, List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem m), List.getElem_map, List.getElem_idxOf]
  rfl
theorem reads_done {G : MoulinMajority.Setup} {t : MoulinMajority.Task G} {i} {β : Type} {fin : β → Prop} {b} : ∀ (γ : List (MoulinMajority.Got G)) {p : MoulinMajority.PreCommit G β},
    MoulinMajority.ByteBlame.Road.Sight.Reads t i fin p → p.after γ = .done b → fin b
  | [], p, h, e => by rw [MoulinMajority.PartySteps.after_nil] at e; subst e; exact h
  | x :: γ, .send _ k, h, e => reads_done γ (h.2 x.1 x.2) e
  | _ :: _, .done _, h, e => by cases e; exact h
  | _ :: _, .fail, _, e | _ :: _, .ask .., _, e => nomatch e
theorem joined_congr {F : Finset (Party G)} {v v' : Party G → Vals} (h : ∀ j, ∀ k < 2816, (v j k).1 = (v' j k).1) : joined F v = joined F v' := by
  have at' (k) (hk : k < 2816) : (MoulinMajority.through G.point F v 0 k).1 = (MoulinMajority.through G.point F v' 0 k).1 := by
    simp only [MoulinMajority.through, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
    exact sum_congr rfl fun j _ => by rw [h j k hk]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> have := k.2
  · exact congrArg ZMod.valMinAbs (at' k (by omega))
  · exact congrArg ZMod.valMinAbs (at' (1280 + k) (by omega))
/-- A ready process refuses End. -/
theorem stop_refused {s : Store G × Desk G V} {p} (h : ∀ a ∈ s.2.procs p, ready a.memory) : (stepAt D o s i (.inr (.give p .stop))).1.1 = .nothing := by
  rcases give_cases (D := D) (o := o) (s := s) (i := i) (p := p) .stop with e | ⟨a, w, b, ha, -, e, -⟩
  · rw [e]
  have : (a.memory.phases 0).isSome := by have := h a ha; unfold ready at this; cases e : a.memory.phases 0 <;> simp_all
  simp only [Proc.take, Proc.stop, this, true_or, if_true, ite_self] at e
  cases e
theorem tight : Tight := fun G hG => by
  obtain ⟨D, F, dec, key, l, v, T, T', r, N, κ, p, cw, cz, P, hm, hW, v0, other, h⟩ := setting' hG
  let j₀ : Party G := ⟨0, hG.2.2.1⟩
  refine ⟨D, course F dec key N (l.map (·.2.1.down)) j₀, table T T', l, s₁, hW, fun e => by simpa [s₁] using congrFun e ⟨768, by norm_num⟩,
    fun K => ⟨alike_table .., fun o al => ⟨(h K o al).1, fun hh E ne few => ?_⟩⟩⟩
  obtain ⟨made, S⟩ := h K o al
  replace S := S hh
  have long := S.plays.long
  obtain ⟨x, z, e, st⟩ := turns_run (j₀ := j₀) (s := { copied := E }) (w₀ := opening D l K hh) hm S rfl (fun i => by rw [upStore, kept_stores]; rfl) (N + 3) (by omega)
  obtain ⟨c, f, rel⟩ := st.facts
  have free (i) : ¬ (z.d i).isSome := fun u => by obtain ⟨_, u, -⟩ := (st.taken i).1 u; cases u
  obtain ⟨w, z₁, e₁, k, lt, loc, -⟩ := runs_apart (o := o) id injective_id (fun i => if i ∈ E then tell D i 0 (.inr (.give 1 .stop)) else pure .nothing)
    (I := Kept _ E _ (opening D l K hh)) (L := fun i a z z' => (z'.held i).2.procs 0 = (z.held i).2.procs 0 ∧ (z'.d i).isSome = (z.d i).isSome ∧
      (i ∈ E → ¬ (z.d i).isSome → ∀ b ∈ (z.held i).2.procs 1, Stoppable b → a = .sealed (shut o (z.held i).1 i b) ∧
        .step i 0 (.inr (.give 1 .stop)) (a, some (b.t, b.rid, b.age)) [] ∈ z'.w.log.events)) (fun i z k => by
      by_cases u : i ∈ E
      · refine ⟨_, _, by rw [if_pos u]; exact k.tell _, k.after (x := .inr (.give 1 .stop)) trivial, later_after, fun _ => rests_after, ?_, taken_after, fun _ v b m s => ?_⟩
        · rw [held_after, if_pos rfl]; exact (give_off _).2.1 0 zero_ne_one
        · rw [events_after, if_neg v]; dsimp only [id] at m ⊢; rw [stop_eq m s]; exact ⟨rfl, .head _⟩
      · exact ⟨_, z, by rw [if_neg u]; rfl, k, .refl z, fun _ _ => ⟨.refl z, rfl, rfl⟩, rfl, rfl, fun v => absurd v u⟩)
    (fun i _ z₀ z z' u l => by rwa [u.2.1, u.2.2] at l)
    (fun i _ z z' z'' l u => ⟨u.2.1 ▸ l.1, u.2.2.trans l.2.1, fun a b c d e => (l.2.2 a b c d e).imp_right fun m => u.1.events.subset m⟩) z st.kept
  simp only [id] at loc
  have free₁ (i) : ¬ (z₁.d i).isSome := (loc i).2.1 ▸ free i
  have clean (i) : ¬ z₁.w.log.Corrupt i := fun u => free₁ i ((k.fell i).1 u)
  have none₁ : fallen z₁.w.log = ∅ := eq_empty_of_forall_notMem fun i m => clean i (mem_fallen.1 m)
  have both : runs o (ending D (course F dec key N (l.map (·.2.1.down)) j₀) E) ⟨fun _ => none, opening D l K hh⟩ = ((x, w), z₁) :=
    (runs_then o e).trans ((runs_then o e₁).trans rfl)
  have run := runs_idle (ending D (course F dec key N (l.map (·.2.1.down)) j₀) E) (opening D l K hh) (by rw [both]; exact free₁)
  rw [both] at run
  have zero (i) : (z₁.w.state i).2.procs 0 = (z.held i).2.procs 0 := held_none (free₁ i) ▸ (loc i).1
  have rdy (i) : ∃ a ∈ (z₁.w.state i).2.procs 0, ready a.memory := by
    obtain ⟨a, ma, ins, -⟩ := f.inside (by omega) i
    exact ⟨a.up, by rw [zero, (rel i).2.2, Option.mem_def.1 ma]; rfl, ins.2.2.1 le_rfl (by omega)⟩
  obtain ⟨g, hg⟩ : ∃ g, g ∉ E := by by_contra! u; exact ne (eq_univ_of_forall u)
  have keys (i) : (z₁.w.state i).1 = (mine l i, fun j => K (pairOf i j), hh i) := (k.store i).2
  have twin (i) (m : i ∈ E) : ∃ a ∈ (z₁.w.state i).2.procs 0, ∃ hs, w i = .sealed ((others univ i).map (failAt o K x.rid i), hs, under (o (.inr (.cover .failed
      (total ((others univ i).map (failAt o K x.rid · i))) x.rid i))) (List.replicate 48 0 ++ Hop.eval o ((disclosed a i).via (Want.real i (fun j => K (pairOf i j)) (hh i))))) ∧
      (∃ n, .step i 0 (.inr (.give 1 .stop)) (w i, some ((whole (Old G) key 4).up, x.rid, n)) [] ∈ z₁.w.log.events) ∧
      (∀ y : Log (layered D), z₁.w.log.events ⊆ y.events → ¬ (ages y i x.rid).Nodup) ∧ a.t = (whole (Old G) key 4).up ∧ a.rid = x.rid := by
    obtain ⟨b, can, ⟨a, ma, sb⟩, ⟨run, y, y', step⟩, rests, -⟩ := st.twin (by omega) i m rfl
    obtain ⟨said, ev⟩ := (loc i).2.2 m (free i) b (rests nofun) can
    obtain ⟨a', ma', -, rid⟩ := st.rid (by omega) i
    cases ma.symm.trans ma'
    have bt : b.t = (whole (Old G) key 4).up := sb.t.symm.trans (st.kept.tasks i 0 a ma)
    have br : b.rid = x.rid := (sb.deep can.2.2.2).2.1.symm.trans rid
    have same : disclosed b i = disclosed a i := by unfold disclosed; rw [sb.t, sb.source, (sb.deep can.2.2.2).2.1, (sb.deep can.2.2.2).2.2]
    rw [bt, br] at ev step
    refine ⟨a, (zero i).trans ma, ?_⟩
    obtain ⟨hs, cl⟩ := close_eq (o := o) (i := i) K (hh i) x.rid (Hop.eval o ((disclosed a i).via (Want.real i (fun j => K (pairOf i j)) (hh i))))
    refine ⟨hs, ?_, ⟨_, ev⟩, fun y sub => forks (sub (lt.events.subset step)) (sub ev) nofun, st.kept.tasks i 0 a ma, rid⟩
    rw [said, shut, (st.kept.store i).1, same, bt, br]; exact congrArg _ cl
  have many : G.f 0 + 1 ≤ #E := by
    have := few 0
    rw [hG.2.1, univ_inter, card_compl, Fintype.card_fin, Setup.f] at this
    have := hG.sizes; rw [Setup.f]; omega
  have deg : (whole (Old G) key 4).f = G.f 0 := by rw [show (whole (Old G) key 4).f = G.f key.up.committee from rfl, made.one.1]
  have sent (i) {n} (hn : n < 2816) : ((x.heard (N + 1) i).toCoordinator n).1 =
      (curve (G.f 0) v (G.point i) n).1 - (κ.out i (MoulinMajority.Witness.own' (whole (Old G) key 4) T none' i) .keyMask n).1 := by
    obtain ⟨q, k', eq, -, bd, -⟩ := MoulinMajority.Witness.batchQ_shape (whole (Old G) key 4) key (MoulinMajority.Witness.D (whole (Old G) key 4) T none' r N) κ.revealed i
    rw [f.masked (by omega), MoulinMajority.Witness.lq_zero_of_fly _ _ _ _ _ eq, MoulinMajority.Sealed.Seen.bodyOf, bd]
    show (cut _ _ n).1 = _
    simp only [cut, hn, if_true, MoulinMajority.Sealed.Seen.Any.points, update_self, Pi.sub_apply, Prod.fst_sub]
    rw [update_of_ne (show MoulinMajority.Output.keyMask ≠ .key from nofun), Pi.add_apply, Pi.single_eq_of_ne (show MoulinMajority.Output.keyMask ≠ .pad from nofun), add_zero, deg]
  have handed (i) : handedTo (course F dec key N (l.map (·.2.1.down)) j₀).t false (x.heard 2) i = (MoulinMajority.Witness.own' (whole (Old G) key 4) T none' i).received :=
    funext₂ fun q j => by
      show (x.heard 2 j).deal q i = _
      rw [f.deals (by omega), MoulinMajority.Sealed.Seen.bodies, MoulinMajority.Witness.nextBody_one _ T none' r _ j rfl]; rfl
  have hidden : joined E (fun i => (x.heard (N + 1) i).toCoordinator) ≠ s₁ := fun u => by
    obtain ⟨M, line, one⟩ := S.plays.mask
    have e : MoulinMajority.through G.point E (fun j => curve (G.f 0) (v - M) (G.point j)) 0 = (v - M) 0 := by
      rw [through_curve (x := G.point) (s := E) ((hG.1.2 0).1.injOn.mono (hG.2.1 ▸ coe_subset.2 (subset_univ _))) (fun a _ => (hG.1.1 a).2) many]; simp [curve, sum_range_succ']
    have at' : (MoulinMajority.through G.point E (fun i => (x.heard (N + 1) i).toCoordinator) 0 0).1 = (v 0 0).1 - 1 := by
      rw [← one 0 (by norm_num), show (v 0 0).1 - (M 0 0).1 = ((v - M) 0 0).1 from rfl, ← e]
      simp only [MoulinMajority.through, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sent j (by norm_num), line, deg]
      simp only [curve, Pi.sub_apply, smul_sub, sum_sub_distrib, Prod.fst_sub]
    have e₀ : (MoulinMajority.through G.point E (fun i => (x.heard (N + 1) i).toCoordinator) 0 0).1.valMinAbs = s₁.1 ⟨0, by norm_num⟩ := congrFun (congrArg Prod.fst u) ⟨0, by norm_num⟩
    have e₁ : (v 0 0).1 = (s₁.1 ⟨0, by norm_num⟩ : Moulin.Fp) := by rw [v0]; simp [keyAndGram, cut, flat, Moulin.Engine.nth]
    rw [e₁, ← e₀, ZMod.coe_valMinAbs] at at'
    exact one_ne_zero (sub_eq_self.1 at'.symm)
  refine ⟨x, w, z₁.w, run ▸ ran_mem o _ _, none₁, k.budget (none₁ ▸ fun ρ => by simp) (mem_univ g) hg (clean g), hidden, fun i => ⟨rdy i, fun u q y my => ?_⟩, ?_⟩
  · have : fixed o ((tell D i 0 (.inr (.give q .stop))).serve (model D).answer z₁.w) = fixed o ((model D).answer (.step i 0 (.inr (.give q .stop))) z₁.w >>= fun y =>
        pure (y.1.elim .nothing (·.1.1), y.2)) := rfl
    rw [outcomes, this, fixed_bind, fixed_step, if_pos ⟨clean i, nofun⟩, PMF.pure_bind] at my
    rw [(PMF.mem_support_pure_iff ..).1 my]
    refine stop_refused (D := D) (o := o) (s := z₁.w.state i) fun a ma => ?_
    by_cases v : q = 0
    · subst v; obtain ⟨a', ma', u⟩ := rdy i; cases ma.symm.trans ma'; exact u
    · rw [← held_none (free₁ i), k.alone i u q v] at ma; cases ma
  obtain ⟨ev, e₂, hev⟩ := eval_fallAll (o := o) Eᶜ z₁.w clean
  generalize hz : ({ z₁.w with log := ⟨z₁.w.log.pub, ev ++ z₁.w.log.events⟩ } : Config (layered D)) = z₂ at e₂
  have st₂ : z₂.state = z₁.w.state := by rw [← hz]
  have evs : z₂.log.events = ev ++ z₁.w.log.events := by rw [← hz]
  have sub : z₁.w.log.events ⊆ z₂.log.events := evs ▸ List.subset_append_right ..
  have cor (j) : z₂.log.Corrupt j ↔ j ∉ E := by
    rw [Log.Corrupt, evs, List.mem_append, hev]
    exact ⟨fun u => u.elim (fun ⟨i, m, e⟩ => by cases e; exact mem_compl.1 m) fun u => (clean j u).elim, fun u => .inl ⟨j, mem_compl.2 u, rfl⟩⟩
  have fl : fallen z₂.log = Eᶜ := by ext j; rw [mem_fallen, cor, mem_compl]
  let v' (j : Party G) : Word G := if j ∈ E then w j else .sealed ((others univ j).map (failAt o K x.rid j), [], [])
  let b (j : Party G) : Bytes := match w j with | .sealed y => under (o (.inr (.cover .failed (sumFor v' j) x.rid j))) y.2.2 | _ => []
  have sums (j) := sum_failed (o := o) (K := K) (rid := x.rid) (v := v') (fun j => by
    by_cases u : j ∈ E
    · obtain ⟨_, -, _, e, -⟩ := twin j u; exact ⟨_, (if_pos u).trans e⟩
    · exact ⟨_, if_neg u⟩) j
  have open' : ran o (unsealing D E x.rid w) z₁.w = (b, z₂) := by
    refine (ran_then e₂).trans ((ran_then (ran_each (v := v') fun j => ?_)).trans (ran_each fun j => ?_))
    · dsimp only
      by_cases u : j ∈ E
      · rw [if_neg (by simpa using u)]; exact congrArg (·, z₂) (if_pos u).symm
      · rw [if_pos (mem_compl.2 u), Option.elim_some, ran_map, keys, ran_mapM (v := failAt o K x.rid j) fun _ => rfl]; exact congrArg (·, z₂) (if_neg u).symm
    · dsimp only [b]; cases w j <;> rfl
  have opened (i) (m : i ∈ E) : ∃ a ∈ (z₁.w.state i).2.procs 0, b i = List.replicate 48 0 ++ Hop.eval o ((disclosed a i).via (Want.real i (fun j => K (pairOf i j)) (hh i))) ∧
      a.t = (whole (Old G) key 4).up ∧ a.rid = x.rid := by
    obtain ⟨a, ma, hs, e, -, -, u⟩ := twin i m
    refine ⟨a, ma, ?_, u⟩
    simp only [b, e]
    rw [sums, show ∀ s m, under s (under s m) = m from MoulinMajority.Sealed.Seen.under_under]
  obtain ⟨i₀, m₀⟩ : E.Nonempty := card_pos.1 (by omega)
  refine ⟨b, z₂, open' ▸ ran_mem o _ _, fl, ⟨show G.Bears (fallen _) from fl ▸ few, fun _ _ _ _ _ _ _ _ _ => card_le_card fun j m => not_not.1 ((cor j).not.1 (mem_filter.1 m).2.1)⟩,
    fun bud => ?_, fun i m => ?_, ?_, ?_, found_key made (j := i₀) (by rw [← hz]; exact congrArg Prod.fst k.pub) (by rw [st₂, keys]) (by rw [cor]; exact not_not.2 m₀)⟩
  · obtain ⟨_, -, _, -, ⟨n, e⟩, -⟩ := twin i₀ m₀
    obtain ⟨j, -, u, nd⟩ := bud.2 _ _ _ _ _ _ _ _ (sub e)
    obtain ⟨_, -, _, -, -, fk, -⟩ := twin j (not_not.1 ((cor j).not.1 u))
    exact fk _ sub nd
  · obtain ⟨a, ma, e, -⟩ := opened i m
    exact ⟨a, st₂ ▸ ma, (fixed_eval o (still_disclosed a _ _).1).trans (congrArg PMF.pure (by rw [e]; simp))⟩
  · let t := (course F dec key N (l.map (·.2.1.down)) j₀).t
    let ky (i j : Party G) : Dig := fun k => (b i).getD (48 + 64 * ((places t i).length + (partners t i).idxOf j) + k) 0
    have : ran o (unmasking D (course F dec key N (l.map (·.2.1.down)) j₀) x E b) z₂ = (s₁, z₂) := by
      refine (ran_then (ran_each (v := fun i j => (o (.inr (.streams (ky i j) i j)), o (.inr (.streams (ky i j) j i)))) fun i => ran_each fun j => rfl)).trans
        (congrArg (·, z₂) (joined_curve hG.1 (ρ := 0) (hG.2.1 ▸ subset_univ _) many made.shared.1.1 v0 fun i m n hn => ?_))
      obtain ⟨a, -, e, at', rid⟩ := opened i m
      have same (j) (u : j ∈ (whole (Old G) key 4).partners i) : downPair (o (.inr (.streams (ky i j) i j)), o (.inr (.streams (ky i j) j i))) = (T i j, T j i) := by
        have u' : j ∈ partners a.t i := by
          rw [at', up_partners]
          rw [MoulinMajority.Task.partners, List.Nodup.mem_erase_iff (by
            split_ifs
            · simp [MoulinMajority.Task.partyList, MoulinMajority.Task.receiverList, MoulinMajority.Task.receivers]
            · exact (sort_nodup ..).sublist (List.take_sublist ..))] at u
          obtain ⟨ne, u⟩ := u
          refine List.mem_filter.2 ⟨(mem_sort _).2 (mem_erase.2 ⟨ne, mem_univ _⟩), decide_eq_true (.inr ?_)⟩
          split_ifs at u with q
          exacts [.inl (q.resolve_right fun q => q rfl), .inr u]
        have : ky i j = o (.inr (.keyed (K (pairOf i j)) (.run x.rid (pairOf i j)))) := funext fun k => by
          have := key_get (o := o) a (fun j => K (pairOf i j)) (hh i) u' k
          rwa [← e, at', rid] at this
        rw [this]
        exact Prod.ext (funext fun y => (congrFun (al.streams x.rid i j) y.up).trans (congrArg (T i j) (use_down_up y)))
          (funext fun y => (congrFun (swap i j ▸ al.streams x.rid j i) y.up).trans (congrArg (T j i) (use_down_up y)))
      have own := reads_done _ (MoulinMajority.ByteBlame.Road.Sight.reads_member (single_ok hG) (S.fair.admits i).1 _) (S.plays.done i)
        (PartyState.down ∅ ⟨fun j => (o (.inr (.streams (ky i j) i j)), o (.inr (.streams (ky i j) j i))), handedTo t false (x.heard 2) i, 0⟩)
        (MoulinMajority.Witness.own' (whole (Old G) key 4) T none' i) ⟨fun j _ => ⟨fun u => ?_, fun u => ?_⟩, handed i, fun _ _ => by simp [MoulinMajority.Witness.own', MoulinMajority.Witness.ownOf,
          MoulinMajority.Witness.dithOf, PartyState.down]⟩
      · rw [f.ended S.plays (by omega), Option.elim_some]
        show ((x.heard (N + 1) i).toCoordinator n).1 + (κ.out i (PartyState.down ∅ _) .keyMask n).1 = _
        rw [own, sent i hn, sub_add_cancel]
      · rw [show (MoulinMajority.PartyState.streams _ j).1 = _ from congrArg Prod.fst (same j u)]; exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩
      · rw [show (MoulinMajority.PartyState.streams _ j).2 = _ from congrArg Prod.snd (same j u)]; exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩
    exact this ▸ ran_mem o _ _
  · rintro rfl u mu e
    have zero (a b) : table T T' (.inr (.streams 0 a b)) = upTable T' a b := by rw [table, if_pos rfl]
    have asks : Asks (unmasking D (course F dec key N (l.map (·.2.1.down)) j₀) x E fun _ => []) :=
      (Asks.each fun i => .each fun j => by exact ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩).bind fun _ => by trivial
    rw [outcomes, asks.fixed, PMF.mem_support_pure_iff] at mu
    rw [mu, unmasking, ran_then (ran_each (v := fun i j => (upTable T' i j, upTable T' j i)) fun i => ran_each fun j =>
      congrArg (·, z₂) (Prod.ext (zero i j) (zero j i)))] at e
    refine hidden ((joined_congr fun i n hn => ?_).trans e)
    rw [f.ended S.plays (by omega), Option.elim_some]
    refine (add_eq_left.2 (Eq.trans (congrArg (fun y => (κ.out i y .keyMask n).1) ?_) (other i n hn))).symm
    exact congrArg₂ (MoulinMajority.PartyState.mk · · 0) (funext fun j => Prod.ext (funext fun u => congrArg (T' i j) (use_down_up u))
      (funext fun u => congrArg (T' j i) (use_down_up u))) (handed i)
end MoulinMajority.Adaptive.Sealed.Witness
