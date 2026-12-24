import ExactSeeds.SlotRuns.Proof.Speaks
import ExactSeeds.SlotRuns.Proof.StepStartLaw
/-! The start of a run and the round of approval. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup Protocol
open ExactSeeds.Proof

namespace Start
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log} {W : VaultLog X.G}
  {i : X.G.H} {r : RunReq X.Γ.N} {g : X.G.Dg} {u : X.G.Sight} {n : ℕ} {pl : X.G.Plan}
theorem law_memory {y a} (e : memory (G := X.G) (R := Left.Ans X) X.ρ X.C X.cap (fun y => pure (X.H y)) X.a X.s y st = pure a) {s} :
    lawWith (hostL X) ((X.boxed μ).rules y st) s = .pure (a, s) :=
  congrArg (lawWith (hostL X) · s) e
theorem last_top {V last} (h : u.step X.t = .top) : Last st V u last := by simp [Last, h]
/-- What follows the call for the name keeps the table, the values and all of the public memory but the runs. -/
theorem mem_opens {y} (h : y ∈ (lawWith (hostL X) (opens X.pk (X.boxed μ) m i r pl g st) (L, T)).support) :
    y.2.2 = T ∧ y.1.2.2 = st ∧ ∃ R, y.1.2.1 = { m with runs := R } := by
  unfold opens at h
  split_ifs at h <;>
  · obtain ⟨a, h₁, rfl⟩ := mem_lawWith_map.1 h
    obtain ⟨b, h₂, rfl⟩ := mem_lawWith_map.1 h₁
    rw [law_box] at h₂
    obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
    exact ⟨rfl, rfl, _, rfl⟩
theorem law_macsL : lawWith (hostL X) ((X.boxed μ).macs m i u st) (L, T) = (unif (X.G.H → X.G.Mac)).map fun d =>
    let ends := if i ∈ u.req.S then u.req.O.erase i \ X.C else ∅
    ((fun v => if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then (if v ∈ X.C then m.streams.mac u.g i v else if v ∈ ends then d v else 0) else 0, st),
      { L with
        macs := update L.macs u.g (update (L.macs u.g) i (some (ends, fun v => if v ∈ ends then d v else 0)))
        foul := L.foul ∨ L.Fouls X.C (.mac u.g i ends) }, T) := by
  refine ((lawWith_map ..).trans (congrArg (PMF.map _) (law_box _))).trans ?_
  rw [boxIdeal, PMF.map_comp, PMF.map_comp]; rfl
theorem law_macsR {s} : lawWith (hostR μ) (X.revealer.macs m i u x) s = (unif (X.G.H → X.G.Mac)).map fun d =>
    let y (v : X.G.H) := if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then (if v ∈ X.C then m.streams.mac u.g i v else d v) else 0
    ((y, { x with macs := update x.macs u.g (update (x.macs u.g) i (some y)) }), s) := rfl
theorem _root_.ExactSeeds.SlotRuns.Proof.Setup.Inv.afterName
    (v : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (hi : i ∉ X.C) (h : MayStart X.Γ st' i r) (c : Caps X.G r)
    (t : T (.name (m.naming r pl)) = some g) :
    let f := Fires X.Γ X.C (put st' i (startAt X.Γ (st'.party i) r)) r
    Coupled (fun a b => a.1.1 = b.1.1 ∧ Inv μ none (a.1.2, a.2) (b.1.2, b.2)) 1 0
      (lawWith (hostL X) (opens X.pk (X.boxed μ) m i r pl g (began st i (startAt X.Γ (st'.party i) r) r f)) (L, T))
      (lawWith (hostR μ) (opens X.pk X.revealer m i r pl g x) ((began st' i (startAt X.Γ (st'.party i) r) r f, W), T)) := by
  intro f
  have nm : X.Named m r := v.order.startNamed h c
  have l : X.Leads m T (m.first r pl g) := leads_first nm t
  have tied {maced'} := v.tied.afterBegin (maced' := maced') (f := f) (opened m i (m.first r pl g)).runs
    fun _ _ _ => start_sent (i := i) (r := r)
  unfold opens
  split_ifs with ap
  · have new : x.macs g i = none := by
      by_contra k
      obtain ⟨r', l', a, b, -⟩ := v.order.maced g i k
      obtain rfl : r' = r := v.order.startSame a l b
      exact not_has (v.order.reach.runs i) h a
    rw [lawWith_map, lawWith_map, law_macsL, law_macsR]
    refine Coupled.map (Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl))
    rintro d _ rfl
    refine ⟨congrArg Answer.macs (funext fun w => ?_), rfl, rfl, v.order.afterStart hi h nm t (fun g' j => ?_) (if_pos ap).symm,
      tied.afterMacs ⟨v.order.tidy.calls, v.order.tidy.batches, v.order.tidy.offers⟩ l new d⟩
    · by_cases a : i ∈ r.S <;> by_cases b : w ∈ X.C <;> simp +contextual [Mem.first, a, b]
    · show update x.macs g (update (x.macs g) i _) g' j ≠ none ↔ x.macs g' j ≠ none ∨ _
      by_cases e : g' = g
      · subst e
        by_cases e : j = i
        · subst e; simpa using .inr (by simpa using ap)
        · simp [e]
      · simp [e]
  · exact speaksKeeps X μ _ _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, v.order.afterStart hi h nm t
      (fun _ _ => (or_iff_left fun k => ap (by simpa using k.2.2)).symm) (if_neg ap).symm, tied⟩ (last_top (First.step (l.grown.first rfl)).2)
/-- The two tests of MACs agree. -/
theorem _root_.ExactSeeds.SlotRuns.Proof.Setup.Inv.startAdmits
    (v : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (h : (m.runs i)[n]? = some (some (false, u))) (y) :
    lawWith (hostL X) ((X.boxed μ).admits m i u y st) (L, T) = .pure ((Others X.C u.req.S i (x.macs u.g) ∧
      y = ∑ j ∈ u.req.S.erase i, if j ∈ X.C then m.streams.mac u.g j i else ((x.macs u.g j).map (· i)).getD 0, st), L, T) := by
  have hi : i ∉ X.C := fun c => by simp [show m.runs i = [] from v.order.corrupt i c] at h
  obtain ⟨run, l, rd, -⟩ := v.order.waits i n u h (by simp)
  have mem : i ∈ u.req.O := ((v.order.reach.runs i).static run).mem
  have mac (j) := v.tied.macs u j l rd
  refine ((lawWith_map ..).trans (congrArg (PMF.map _) (law_box _))).trans ?_
  rw [boxIdeal, PMF.pure_map, PMF.pure_map]
  refine congrArg (fun z : Prop => PMF.pure ((z, st), L, T)) (propext (and_congr ?_ ?_))
  · refine forall_congr' fun j => imp_congr_ctx (by simp [and_assoc]) fun k => ?_
    have k : j ≠ i ∧ j ∈ u.req.S ∧ j ∉ X.C := by simpa using k
    rw [show L.macs u.g j = _ from mac j]
    rcases x.macs u.g j with _ | z <;> simp [k, hi, mem, k.1.symm]
  · rw [sub_eq_iff_eq_add, sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, add_comm]
    refine iff_of_eq (congrArg (y = _ + ·) (sum_congr rfl fun j _ => ?_))
    rw [show L.macs u.g j = _ from mac j]
    rcases x.macs u.g j with _ | z <;> simp [hi]
/-- If all honest approvers have sent their MACs, they have started the request. -/
theorem _root_.ExactSeeds.SlotRuns.Proof.Setup.Order.allStarted
    {p : X.Pub} (o : Order p none) (h : (p.m.runs i)[n]? = some (some (false, u)))
    (k : ∀ j ∈ (u.req.S \ X.C).erase i, p.maced u.g j) : Started X.Γ X.C p.st u.req.S u.req := fun j a b => by
  obtain ⟨run, l, -⟩ := o.waits i n u h (by simp)
  by_cases e : j = i
  · exact e ▸ ⟨_, List.mem_of_getElem? run, rfl⟩
  · obtain ⟨r, l', c, d, -⟩ := o.maced _ j (k j (by simp [a, b, e]))
    exact o.startSame c l d ▸ c
variable (X μ)
theorem starts (i r pl) : StepAt X μ (.inr (.start i r pl)) := by
  rintro ⟨⟨m, st⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st', W⟩, T'⟩ v
  obtain rfl : m' = m := v.mem
  obtain rfl : T' = T := v.table
  obtain ⟨er, sn, rfl⟩ : ∃ er sn, st = { st' with errors := er, seen := sn } := ⟨_, _, v.tied.same⟩
  refine Coupled.map ?_
  by_cases h : Caps X.G r ∧ i ∉ X.C ∧ MayStart X.Γ st' i r
  · have e := memory_start (Q := X.Left) (R := Left.Ans X) (hash := fun y => pure (X.H y)) (st := { st' with errors := er, seen := sn })
      (f := Fires X.Γ X.C (put st' i (startAt X.Γ (st'.party i) r)) r) h.2 (by
        unfold Fires
        split_ifs
        · refine and_iff_left_of_imp fun a => ?_
          obtain ⟨r', k, s⟩ := v.order.tokens i _ (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a).2
          refine ⟨r', k, ?_⟩
          rw [← show r'.S = r.S by simpa using congrArg (·.2.2) k]
          exact (next_start (cap := X.cap) (E := hintOf X.Γ X.H X.pk) (T := X.topOf) h.2.1 h.2.2).keeps.started s
        all_goals rfl)
    rw [leftFront, rightFront, law_start h.1 (law_memory e), law_start h.1 (law_rules (engine_start h.2)), law_hashL,
      law_hashR, PMF.bind_map, PMF.bind_map]
    refine coupled_bind (v.startHash (.name (m'.naming r pl))) ?_
    rintro a ha b (k | ⟨rfl, k⟩)
    · refine coupled_left fun y hy _ => .inl ?_
      obtain ⟨⟨ans, m₁, st₁⟩, L₁, T₁⟩ := y
      obtain ⟨rfl, rfl, R, rfl⟩ := mem_opens hy
      exact k.imp_right (Or.imp_left fun k => by simp at k)
    · exact (k.afterName h.2.1 h.2.2 h.1 (by rw [(mem_ro _ ha).1, update_self])).mono (fun _ _ => .inr) le_rfl le_rfl
  · rw [leftFront, rightFront, law_start_no fun c => law_memory (memory_start_no (st := { st' with errors := er, seen := sn }) fun k => h ⟨c, k⟩),
      law_start_no fun c => law_rules (engine_start_no fun k => h ⟨c, k⟩)]
    exact .pure (.inr ⟨rfl, v⟩)
theorem approves (i n y) : StepAt X μ (.inr (.approved i n y)) := by
  rintro ⟨⟨m, st⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st', W⟩, T'⟩ v
  obtain rfl : m' = m := v.mem
  obtain rfl : T' = T := v.table
  obtain ⟨er, sn, rfl⟩ : ∃ er sn, st = { st' with errors := er, seen := sn } := ⟨_, _, v.tied.same⟩
  refine Coupled.map ?_
  by_cases h : ∃ u, (m'.runs i)[n]? = some (some (false, u))
  · obtain ⟨u, h⟩ := h
    rw [leftFront, rightFront, law_approved h (v.startAdmits h y), law_approved h rfl]
    split_ifs with ok
    · have s := v.order.allStarted h ok.1
      have hi : i ∉ X.C := fun c => by simp [show m'.runs i = [] from v.order.corrupt i c] at h
      obtain ⟨run, l, rd, -⟩ := v.order.waits i n u h (by simp)
      dsimp only
      rw [law_rules (engine_approved (st := st') hi run s),
        law_memory (memory_approved (st := { st' with errors := er, seen := sn }) run s), PMF.pure_bind, PMF.pure_bind]
      refine (speaksKeeps X μ _ _ _ _ _ _ _ _ _ _ _ _ ?_ (last_top (First.step (l.grown.first rd)).2)).mono (fun _ _ => .inr) le_rfl le_rfl
      exact ⟨rfl, rfl, v.order.afterPass h s, v.tied.afterBegin m'.runs fun _ _ _ => approved_sent⟩
    · exact Coupled.map ((v.startClose i n).mono (fun _ _ k => k.imp_right fun k => ⟨rfl, k⟩) le_rfl le_rfl)
  · rw [leftFront, rightFront, law_approved_no fun u k => h ⟨u, k⟩, law_approved_no fun u k => h ⟨u, k⟩]
    exact .pure (.inr ⟨rfl, v⟩)
end Start

variable (X : Setup) (μ : X.G.Streams)
theorem step_start (i r pl) : StepAt X μ (.inr (.start i r pl)) := Start.starts X μ i r pl
theorem step_approved (i n y) : StepAt X μ (.inr (.approved i n y)) := Start.approves X μ i n y
end ExactSeeds.SlotRuns.Proof
