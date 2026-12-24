import Moulin.Locked
import Moulin.ATop
import Model.PH.Shut
/-! Last calls with streams. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L u : Lim} {U : Setup} {w : World Lang.Store} {s : Shadow} {t t' : RWorld K} {b : BK} {gs : List (Option SP)}
  {fs : List (Id × File)} {Q Q' : Proc Lang.Store} {P P' : SP} {rid rid' : Y} {e : Entry} {pts : Nat → List FP → List Bytes}

/-- Process, try, replies and stream of a last call. -/
noncomputable def triedOf (O : Lang.Oracle) (code : Entry → Lang.Proc) (e : Entry) (pts : Nat → List FP → List Bytes) (w : World Lang.Store)
    (x : Try) : Option (Proc Lang.Store × Try × List (Bytes × Bytes) × Bytes) :=
  w.procs[x.1]?.map fun Q => let v := Lang.trace O (code e) [Q.store.1, Q.store.2, x.2.1.nat, x.2.2.1.nat, [], []]
    (Q, x, if v.any (·.isFault) then [] else replies v, flatY ((pts x.2.2.2.1 x.2.2.2.2).map fun u => O (.shake256, u, 0)))
theorem pts_gives (O : Lang.Oracle) (l : List Bytes) :
    Gives O (l.mapM fun u => (Prog.ask (.shake256, u, 0) .ret : Orc Y)) (l.map fun u => O (.shake256, u, 0)) := gives_mapM _ fun _ _ => rfl
theorem tries_gives (O : Lang.Oracle) (code : Entry → Lang.Proc) (e : Entry) (pts) :
    ∀ o, Gives O (tries (codeMachine code) w e pts o) (o.filterMap (triedOf O code e pts w))
  | [] => rfl
  | x :: o => by
    rw [tries, List.filterMap_cons, triedOf]
    cases w.procs[x.1]? with
    | none => exact tries_gives O code e pts o
    | some Q => exact (Lang.events_gives ..).bind ((pts_gives ..).bind ((tries_gives O code e pts o).map _))
theorem pts_budget : ∀ l : List Bytes, Budget (fun _ => 1) (l.mapM fun u => (Prog.ask (.shake256, u, 0) .ret : Orc Y)) l.length
  | [] => trivial
  | _ :: l => by rw [List.mapM_cons]; exact ⟨Nat.le_add_left .., fun _ => budget_map (pts_budget l) _⟩
theorem tries_budget {σ : Type} (m : Machine XQ σ) (w : World σ) {C c : Nat} (h : ∀ e s x, Budget (fun _ => 1) (m.exec e s x) C)
    (hp : ∀ a x, (pts a x).length ≤ c) : ∀ o, Budget (fun _ => 1) (tries m w e pts o) ((C + c) * o.length)
  | [] => trivial
  | x :: o => by
    rw [tries, List.length_cons, Nat.mul_succ, Nat.add_comm, Nat.add_assoc]
    cases w.procs[x.1]? with
    | none => exact (tries_budget m w h hp o).mono (by omega)
    | some P => exact (h ..).bind fun _ => ((pts_budget _).mono (hp ..)).bind fun _ => budget_map (tries_budget m w h hp o) _
/-- From the three hash functions to the oracle on Pt, for any end with at most m queries. -/
theorem to_last (hW : ∀ d, (W d).Fit) (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) {α : Type} (A : Prog (Cmd XQ) Threshold.Ans α)
    (last : α × World Lang.Store → Orc Bool) {q n m : Nat} (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n)
    (hm : (∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C) → ∀ r, Budget (fun _ => 1) (last r) m) :
    (((A.via (step (codeMachine code) W) (start _)).bind last).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      fac (q + C * n + m) * (envLaw.E fun E => Orc.goodPads.E fun pad =>
        runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (last r)) ind) + 1 / 2 ^ 278 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  have hT : Budget (fun _ => 1) ((A.via (step (codeMachine code) W) (start _)).bind last) (q + C * n + m) :=
    (Budget.via (Blk.step_budget _ W C hK) (hq.add (hn.scale C)) _).bind (hm hK)
  unfold Dist.Pr
  refine env_pt _ hT ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via]
  unfold runP
  exact Blk.coins_le hW E pad A last _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
/-- A last call replies once: with nothing, or as the specification says. -/
theorem tried (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (he : e = .phase ∨ e = .free) {x y}
    (hy : triedOf (oracleOf Ω E pad) code e pts w x = some y) : w.procs[x.1]? = some y.1 ∧ y.2.1 = x ∧ Honest W y.1.who ∧ y.2.2.1 ≠ [] ∧
      y.2.2.2 = flatY ((pts x.2.2.2.1 x.2.2.2.2).map fun u => oracleOf Ω E pad (.shake256, u, 0)) ∧
      (y.2.2.1 = [([], [])] ∨ ∃ P j, gs.getD x.1 none = some P ∧ s.ix.getD x.1 none = some j ∧
        Linked (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s.keys t b y.1 P j ∧
        let r := call (opsOf Ω E) (setup W hW) (after (setup W hW) (opsOf Ω E) P y.1.calls) e x.2.1.nat x.2.2.1.nat
        r.2.2 = none → y.2.2.1 = [(outOf r.1, [])]) := by
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨hI, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) e (by rcases he with rfl | rfl <;> decide) x.2.1.nat x.2.2.1.nat Q.store
    (st_isBytes_nat _) (st_isBytes_nat _)
  unfold Lang.marks at hI hA
  obtain ⟨hon, l⟩ := h.procs x.1 Q hQ
  dsimp only
  split at l
  · rw [any_fault (fault_noLeak (hI l.2.1).fault), if_neg Bool.false_ne_true, ← replies_noLeak, (hI l.2.1).reply]
    exact ⟨hQ, rfl, hon, nofun, rfl, .inl rfl⟩
  · next P hP =>
    obtain ⟨j, j1, l⟩ := l
    rw [any_fault (fault_noLeak (hA _ l.rep).fault), if_neg Bool.false_ne_true, ← replies_noLeak, (hA _ l.rep).reply]
    exact ⟨hQ, rfl, hon, nofun, rfl, .inr ⟨P, j, hP, j1, l, fun z => by rw [z]⟩⟩
/-- Q started as P, and sits in the batch rid. -/
structure Sits (W : Num → Com) (U : Setup) (Ω : Pt → Big) (b : BK) (t' : RWorld K) (Q : Proc Lang.Store) (P : SP) (rid : Y) : Prop where
  hon : Honest W Q.who
  started : Started U W Ω b Q P
  batch : P.hd.kind = .batch
  joined : Q.said <+: Q.calls ∧ ∃ c, Joined U b Q P rid c
  proc : ∃ rp ∈ t'.procs, rp.hd = P.hd ∧ rp.name = P.name
theorem Sits.same (g : Good Ω b) (f : OneKey t') (h : Sits W (setup W hW) Ω b t' Q P rid) (h' : Sits W (setup W hW) Ω b t' Q' P' rid') {r ns}
    (i : Q.In W Q.who r ns) (i' : Q'.In W Q'.who r ns) : P.hd = P'.hd ∧ rid = rid' := by
  obtain ⟨a1, y, a2, a3⟩ := batch_head h.started h.batch
  obtain ⟨c1, y', c2, c3⟩ := batch_head h'.started h'.batch
  rw [i.2.1] at a1 a3; rw [i'.2.1] at c1 c3
  have en : P.name = P'.name := by rw [a2, c2, bytesOf_inj (a3.trans c3.symm)]
  obtain ⟨rp, r1, r2, r3⟩ := h.proc
  obtain ⟨rq, q1, q2, q3⟩ := h'.proc
  have ek := f rp r1 rq q1 (r2 ▸ h.batch) (q2 ▸ h'.batch) (r3.trans (en.trans q3.symm))
  rw [r2, q2] at ek
  have eh : P.hd = P'.hd := a1.trans (ek ▸ c1.symm)
  obtain ⟨p1, c, j1, -, -, -, x, j2, rfl⟩ := h.joined
  obtain ⟨p2, c', k1, -, -, -, x', k2, rfl⟩ := h'.joined
  obtain ⟨-, er, d, d1, d2⟩ := i
  obtain ⟨-, -, d', d3, d4⟩ := i'
  cases j1.symm.trans (find_prefix p1 d1); cases k1.symm.trans (find_prefix p2 d3)
  have len := congrArg List.length ((facts hW h.hon h.started).places_eq h.started.inv)
  rw [List.length_map, er] at len
  rw [g.ro _ _ j2, g.ro _ _ k2, ← eh, ← en, show noncesIn (setup W hW) P.hd c.inp = noncesIn (setup W hW) P.hd c'.inp from
    List.map_congr_left fun k m => yAt_take (d2.trans d4.symm) (len ▸ List.mem_range.1 m)]
  exact ⟨rfl, rfl⟩
/-- Degree, holders and the own place, in the game and in the model. -/
theorem Sits.good (h : Sits W (setup W hW) Ω b t' Q P rid) {r ns} (i : Q.In W Q.who r ns) : let R := (setup W hW).par P.hd
    R.f = (W r.2.1).f ∧ R.S.length = (holders r.2.2.2).length ∧ (∀ j ∈ good W r, j ∈ R.hon R.S) ∧
      (P.i ∈ R.S → Q.who.2 ∈ holders r.2.2.2 ∧ Fin.ofNat 256 Q.who.2 = P.i) := by
  have F := facts hW h.hon h.started
  have eH : holders r.2.2.2 = P.hd.W.map (·.val) := by rw [← i.2.1, F.run.2.2.2.2]; exact (F.sign h.batch).1
  refine ⟨?_, by rw [eH, List.length_map]; exact List.length_map .., fun j m => ?_, fun c => ?_⟩
  · show ((setup W hW).com P.hd.desc).f = _
    rw [F.com_eq, i.2.1]; simp only [Cmt.f, cmtOf]; omega
  · obtain ⟨k, m0, rfl⟩ := List.mem_map.1 m
    obtain ⟨m1, m2⟩ := List.mem_filter.1 m0
    rw [eH] at m1
    obtain ⟨q, m3, rfl⟩ := List.mem_map.1 m1
    rw [ofNat_old]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem m3, by rw [F.honest (by rw [idOf_old, i.2.1]; exact of_decide_eq_true m2)]; rfl⟩
  · obtain ⟨q, q1, q2⟩ := List.mem_map.1 c
    have ew : Q.who.2 = q.val := by rw [F.who, ← q2, idOf_old]
    rw [ew, eH, ofNat_old, q2]
    exact ⟨List.mem_map_of_mem q1, rfl⟩
theorem evalH_all (H : Bytes → Y) : ∀ l : List Bytes, evalH H (askAll l) = l.map H
  | [] => rfl
  | x :: l => by
    show evalH H ((askAll l).bind fun z => .ret (H x :: z)) = _
    rw [evalH_bind H (noCoin_all l), evalH_all H l]; rfl
theorem length_six (x : List FP) : (six x).length = 5 * x.length :=
  length_flat fun _ _ => by simp only [tab, List.length_map, List.length_range]
end Threshold.Moulin
