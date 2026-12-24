import Gyre.Async.Proof.Fallback.ActsStep
import Gyre.Async.Proof.Keygen.ActsDeal
import Gyre.Async.Proof.Model.BasicGroup
open Gyre.Async.Both.Move Gyre.Async.Both.Two
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Gyre.Async.Both.Three
open Gyre.Async.Basic
open Gyre.Async.Both.Two (reads stmtIn kept takeFrame_kept take_unjoined take_other)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c d : Ctx K A P} {μ : Move₃ K A P} {x : Proc P A} {au : P → Signed P A → Bool}

theorem join_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) :
    (alt₃ c d).actJoin (.only .joinAnyShare) (μ.proc x) s = (c.actJoin .none x s).map (μ.res x) := by
  have f1 : Faults.only .joinAnyShare .joinAnyPosition = false := by decide
  have f2 : Faults.only .joinAnyShare .joinClosed = false := by decide
  have f3 : Faults.only .joinAnyShare .joinAnyLife = false := by decide
  have f4 : Faults.only .joinAnyShare .joinUnapproved = false := by decide
  have f5 : Faults.only .joinAnyShare .taskAnyCommittee = false := by decide
  have f6 : Faults.only .joinAnyShare .joinBelowMark = false := by decide
  have e1 : (alt₃ c d).aboveMark (μ.proc x) s = c.aboveMark x s := μ.all_proc x _ fun y => by cases y <;> rfl
  have e2 : (alt₃ c d).current (μ.proc x) s = c.current x s := rfl
  unfold Ctx.actJoin
  simp only [f1, f2, f3, f4, f5, f6, e1, e2, none_flag, Bool.false_eq_true, if_false, Bool.false_or, Move₃.party_proc,
    Move₃.life_proc, Move₃.approvesTask_proc]
  rcases e0 : positionIn s.committee x.party with _ | j
  · rfl
  · simp only [Option.bind_some]
    by_cases ha : x.approvesTask s = true
    · rw [h.join s j e0 ha]
      rcases c.shareFor .none x s j with _ | sh
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        rw [apply_ite (Option.map _)]
        refine if_congr Iff.rfl (congrArg some ?_) rfl
        simp only [Move₃.res, List.map_filterMap, framed, Option.map_map]
        rfl
    · simp [ha]
theorem echo_eq (s : Sid P A) (k : Dec) :
    (alt₃ c d).actEcho .none (μ.proc x) s k = (c.actEcho .none x s k).map (μ.res x) := by
  rw [map_res_plain]
  · unfold Ctx.actEcho
    rw [μ.any_proc x _ fun y => by cases y <;> rfl]
    simp only [Move₃.live_proc μ x c d, Move₃.lg_proc, none_flag, Bool.false_eq_true, if_false, Bool.false_or,
      fun y => μ.has_proc x (y := .ok y) rfl]
    rcases c.live x s with _ | ⟨j, sh⟩ <;> rfl
  · intro r hr
    simp only [Ctx.actEcho, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hr
    obtain ⟨_, -, e, -, -, rfl⟩ := hr
    exact ⟨rfl, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ rfl) (Move₃.plain_toAll _ _ (fun _ => rfl) y)⟩
theorem hold_eq (s : Sid P A) (k : Dec) :
    (alt₃ c d).actHold .none (μ.proc x) s k = (c.actHold .none x s k).map (μ.res x) := by
  unfold Ctx.actHold
  refine bind_live₃ fun j sh _ => ?_
  simp only [Move₃.lg_proc, Move₃.heldDec_proc, Move₃.frame_isSome,
    fun y => μ.has_proc x (y := .echoed y) rfl, fun s h y => μ.has_proc x (y := .got s h (.echo y)) rfl]
  rcases (x.lg s).decision s k with _ | e
  · rfl
  · simp only [Option.bind_some]
    rw [apply_ite (Option.map _)]
    rfl
theorem send_eq (s : Sid P A) (l : ℕ) (pay : Pay P A) :
    (alt₃ c d).actSend .none (μ.proc x) s l (μ.pay s (position x s) l pay) = (c.actSend .none x s l pay).map (μ.res x) := by
  have e1 : (μ.proc x).has (.made s l (μ.pay s (position x s) l pay)) = x.has (.made s l pay) := μ.has_fact x (.made s l pay)
  have e2 : (μ.proc x).has (.sent s l (μ.pay s (position x s) l pay)) = x.has (.sent s l pay) := μ.has_fact x (.sent s l pay)
  unfold Ctx.actSend
  refine bind_live₃ fun j sh hl => ?_
  simp only [Move₃.frames_proc, e1, e2, List.isEmpty_map, none_flag, Bool.false_eq_true, if_false, List.append_nil]
  rw [apply_ite (Option.map _)]
  refine if_congr Iff.rfl (congrArg some ?_) rfl
  simp only [Move₃.res, framed, position_live x c hl, List.map_cons, List.map_nil, Move₃.fact, Move₂.fact]
  rcases s.party l with _ | q <;> rfl
theorem result_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (r : ℕ) :
    (alt₃ c d).actResult .none (μ.proc x) s r = (c.actResult .none x s r).map (μ.res x) := by
  unfold Ctx.actResult
  refine bind_live₃ fun j sh _ => ?_
  rw [h.outcome]
  rcases c.outcome .none x s r with _ | ⟨n, _ | sg⟩ <;> rfl
theorem holdOut_eq (o : Out P A) (r : Committee P) (js : List ℕ) :
    Ctx.actHoldOut .none au (μ.proc x) o r js = (Ctx.actHoldOut .none au x o r js).map (μ.res x) := by
  unfold Ctx.actHoldOut
  simp only [none_flag, Bool.false_and, μ.has_proc x (y := .ok (.committee r)) rfl]
  rw [apply_ite (Option.map _)]
  rfl

theorem proc_add {r : List (Fact P A)}
    (h : ∀ y ∈ r ++ x.mem, ∀ s, reads s y → position { x with mem := r ++ x.mem } s = position x s) :
    μ.proc { x with mem := r ++ x.mem } = { μ.proc x with mem := r.map (μ.fact x) ++ (μ.proc x).mem } := by
  simp only [Move₃.proc, ← List.map_append]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  cases y <;> first | rfl | simp only [Move₃.fact, Move₂.fact, h _ hy _ rfl]
theorem state_add {σ : State P A} {pid : ℕ} {r : Res P A}
    (h : ∀ y ∈ r.facts ++ x.mem, ∀ s, reads s y → position { x with mem := r.facts ++ x.mem } s = position x s) :
    (μ.state σ).add pid (μ.proc x) (μ.res x r) = μ.state (σ.add pid x r) := by
  simp only [State.add, Move₃.state, List.map_set, proc_add h, List.map_append, List.map_map, Move₃.res]
  rfl
theorem state_add_facts {σ : State P A} {pid : ℕ} {l : List (Fact P A)} (h : ∀ s j sh, .joined s j sh ∉ l) :
    (μ.state σ).add pid (μ.proc x) { facts := l.map (μ.fact x) } = μ.state (σ.add pid x { facts := l }) :=
  state_add (r := { facts := l }) fun _ _ s _ => position_add (h s)
theorem add_eq (h : Agrees₃ c (alt₃ c d) μ x) {σ : State P A} {pid : ℕ} {b : Local P A} {r : Res P A}
    (hr : c.act .none au x b = some r) : (μ.state σ).add pid (μ.proc x) (μ.res x r) = μ.state (σ.add pid x r) := by
  refine state_add fun y hy s hs => position_add fun j sh hj => ?_
  have h2 := act_kinds hr _ hj
  cases b with
  | join s' =>
    obtain ⟨j', sh', -, -, -, -, -, hm, rfl⟩ := actJoin_some hr
    simp only [List.mem_singleton, Fact.joined.injEq] at hj
    obtain ⟨rfl, -, -⟩ := hj
    have hp : y ∈ x.mem := (List.mem_append.1 hy).resolve_left fun e => by
      rw [List.mem_singleton.1 e] at hs; exact hs
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h.positions y hp s (by cases y <;> exact hs))
    simp only [none_flag, Bool.false_or, Ctx.aboveMark, List.all_eq_true] at hm
    simpa using hm _ (joinedAt_some e)
  | deal a => cases a <;> simp [actKinds, dealKinds, factKind] at h2
  | out a => cases a <;> simp [actKinds, outKinds, factKind] at h2
  | _ => simp [actKinds, calcKinds, factKind] at h2

theorem running_state (σ : State P A) (pid : ℕ) : (μ.state σ).running pid = (σ.running pid).map μ.proc := by
  simp only [State.running, Move₃.state, List.getElem?_map]
  rcases σ.procs[pid]? with _ | y
  · rfl
  · by_cases h : y.up = true <;> simp [Option.filter, h, Move₃.up_proc]
theorem kept_moved (s : Sid P A) (i : ℕ) (pay : Pay P A) :
    kept au (μ.proc x) s i (μ.pay s i (position x s) pay) = (kept au x s i pay).map (μ.fact x) := by
  have e : stmtIn (μ.pay s i (position x s) pay) = stmtIn pay := by cases pay <;> rfl
  unfold kept
  rw [e, Move₂.name_pay, Move₂.dealerHd_pay, Move₃.frame_isNone, Move₃.firstHd_proc]
  generalize stmtIn pay = o
  generalize pay.dealerHd = H
  cases o <;> cases H <;> dsimp only <;> split_ifs <;> rfl
theorem add_zero' {s : Sid P A} {j : ℕ} {a : K} (h : a = 0 ∨ μ.Γ s j = 0) (v : Share A) : μ.add s j a v = v := by
  unfold Move₃.add
  refine List.ext_getElem (by simp) fun n _ _ => ?_
  rcases h with h | h <;> simp [h]
theorem frame_eq (q : P) (fr : Frame P A) : (alt₃ c d).take .none au (μ.proc x) q (μ.toMove₂.msg (.frame fr)) =
    (c.take .none au x q (.frame fr)).map (μ.fact x) := by
  simp only [Move₂.msg, Ctx.take, takeFrame_kept, Move₃.live_proc μ x c d, Option.any_map, Function.comp_def]
  split_ifs with g
  swap
  · rfl
  have hs : position x fr.sid = fr.dst := by
    simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨j, sh⟩, hl, e, -⟩, -⟩, -⟩ := g
    exact (position_live x c hl).trans e
  rw [← hs, kept_moved]
theorem give_take (q : P) (s : Sid P A) (j : ℕ) (v v' : Share A)
    (h : x.approvesTask s → s.party' j = some x.party → q ∈ s.committee.ps →
      v' = μ.add s ((positionIn s.hd.target x.party).getD 0) (μ.lag s ((positionIn s.committee q).getD 0)) v) :
    (alt₃ c d).take .none au (μ.proc x) q (.give s j v') = (c.take .none au x q (.give s j v)).map (μ.fact x) := by
  have e2 : (alt₃ c d).current (μ.proc x) s = c.current x s := rfl
  simp only [Ctx.take, Ctx.takeGive, e2, Move₃.party_proc, Move₃.approvesTask_proc, Move₃.givenBy_proc, Option.isNone_map,
    none_flag, Bool.false_or]
  rw [apply_ite (List.map _)]
  refine if_ctx_congr Iff.rfl (fun g => ?_) fun _ => rfl
  simp only [Bool.and_eq_true] at g
  have g2 := of_decide_eq_true g.1.1.2
  rw [h g.1.2 g2.1 g2.2]
  rfl
theorem take_eq (ht : ∀ s j, x.approvesTask s → s.party' j = some x.party →
      positionIn s.hd.target x.party = some j ∨ μ.Γ s j = 0 ∧ μ.Γ s ((positionIn s.hd.target x.party).getD 0) = 0)
    (q : P) (m : Msg P A) :
    (alt₃ c d).take .none au (μ.proc x) q (μ.msg q m) = (c.take .none au x q m).map (μ.fact x) := by
  cases m with
  | frame fr => exact frame_eq q fr
  | give s j v =>
    refine give_take q s j v _ fun h1 h2 _ => ?_
    rcases ht s j h1 h2 with e | ⟨e1, e2⟩
    · rw [e]; rfl
    · rw [add_zero' (Or.inr e1), add_zero' (Or.inr e2)]
  | obj => rfl
theorem running_mem {σ : State P A} {pid : ℕ} {z : Proc P A} (h : σ.running pid = some z) : z ∈ σ.procs :=
  List.mem_of_getElem? (Option.filter_eq_some_iff.1 h).1
theorem inject_eq {σ : State P A} {pid : ℕ} {q : P} {m m' : Msg P A}
    (hl : ∀ x ∈ σ.procs, ∀ s, x.approvesTask s → q ∈ s.committee.ps → c.cor q → μ.lag s ((positionIn s.committee q).getD 0) = 0)
    (hm : m' = m ∧ (∀ fr, m ≠ .frame fr) ∨ ∃ fr y, m = .frame fr ∧ m' = .frame { fr with pay := y } ∧
      (c.honest fr.sid fr.src = false → y = μ.pay fr.sid fr.src fr.dst fr.pay)) :
    (alt₃ c d).step .none (.inject pid q m') (μ.state σ) = (c.step .none (.inject pid q m) σ).map μ.state := by
  have eau : (alt₃ c d).auth (μ.state σ) = c.auth σ := rfl
  have e1 : (alt₃ c d).cor = c.cor := rfl
  simp only [Ctx.step, running_state, eau]
  rcases hz : σ.running pid with _ | z
  · rfl
  simp only [Option.map_some, Option.bind_some, e1, none_flag, Bool.false_or]
  split_ifs with hq
  swap
  · rfl
  have e : (alt₃ c d).take .none (c.auth σ) (μ.proc z) q m' = (c.take .none (c.auth σ) z q m).map (μ.fact z) := by
    rcases hm with ⟨rfl, hm⟩ | ⟨fr, y, rfl, rfl, hy⟩
    · cases m' with
      | frame fr => exact absurd rfl (hm fr)
      | give s j v => exact give_take q s j v v fun h1 _ h3 => (add_zero' (Or.inl (hl z (running_mem hz) s h1 h3 hq)) v).symm
      | obj => rfl
    · by_cases hp : fr.sid.party fr.src = some q
      · rw [hy (by simp [Ctx.honest, hp, hq]), ← frame_eq (d := d)]; rfl
      · rw [take_other (fr := fr) hp, take_other (fr := { fr with pay := y }) hp]; rfl
  rw [e]
  exact congrArg some (state_add_facts (take_unjoined _ _))
theorem step_eq {σ : State P A} {a : Act P A} (ha : ∀ pid b, a ≠ .loc pid b) (hi : ∀ pid q m, a ≠ .inject pid q m)
    (ht : ∀ x ∈ σ.procs, ∀ s j, x.approvesTask s → s.party' j = some x.party →
      positionIn s.hd.target x.party = some j ∨ μ.Γ s j = 0 ∧ μ.Γ s ((positionIn s.hd.target x.party).getD 0) = 0) :
    (alt₃ c d).step .none a (μ.state σ) = (c.step .none a σ).map μ.state := by
  have eau : (alt₃ c d).auth (μ.state σ) = c.auth σ := rfl
  cases a with
  | loc pid b => exact absurd rfl (ha pid b)
  | start p life =>
    simp only [Ctx.step]
    have : (alt₃ c d).cor = c.cor := rfl
    rw [this]
    split_ifs <;> simp [Move₃.state, Move₃.proc]
  | stop pid =>
    simp only [Ctx.step, running_state, Option.map_map]
    congr 1
    funext y
    simp only [Function.comp_apply, Move₃.state, List.map_set]
    rfl
  | approve pid y =>
    simp only [Ctx.step, running_state]
    rcases σ.running pid with _ | z
    · rfl
    · have e1 : (alt₃ c d).mayApprove y = c.mayApprove y := by cases y <;> rfl
      simp only [Option.map_some, Option.bind_some, Ctx.looseCommittee_none, e1]
      split_ifs
      · exact congrArg some (state_add_facts (l := [.ok y]) (by simp))
      · rfl
  | arrive pid idx =>
    simp only [Ctx.step, running_state, eau]
    rcases hz : σ.running pid with _ | z
    · rfl
    · simp only [Option.map_some, Option.bind_some, Move₃.state, List.getElem?_map, Move₃.party_proc]
      rcases σ.net[idx]? with _ | y
      · rfl
      · simp only [Option.map_some, Option.bind_some, take_eq (ht z (running_mem hz))]
        split_ifs
        · exact congrArg some (state_add_facts (take_unjoined _ _))
        · rfl
  | inject pid q m => exact absurd rfl (hi pid q m)
  | read pid w e =>
    simp only [Ctx.step, running_state, eau]
    rcases σ.running pid with _ | z
    · rfl
    · have e1 : (alt₃ c d).valid .none (c.auth σ) w (z.logs w) e = c.valid .none (c.auth σ) w (z.logs w) e := by
        cases e <;> rfl
      simp only [Option.map_some, Option.bind_some, Move₃.logs_proc, e1]
      split_ifs
      · simp only [Option.map_some, Move₃.state, List.map_set]
        rfl
      · rfl
end Gyre.Async.Both.Three
