import LedgerRules.GameCriterion
import LedgerRules.DesignLaws
import LedgerRules.WireOrder
import LedgerRules.TermOrder
import LedgerRules.StaticEquivalenceLemmas
import LedgerRules.SafeKey
import LedgerRules.LiveGames
/-! The clauses of Criterion that the sorting form loses, as theorems: both privacy clauses against L0, hence Criterion
itself, for all dials (host keys revealed). From pool_of and deleg_of, SortingLosses adds at the standard dials the same two clauses on runs that reveal nothing (the
pool reads the anchor's block), and the soft game delegAll. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Lost
open LedgerRules.ChainCircuits
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
/-- what an event says of the move m that wrote it in world w -/
def Was (w : World c) (m : Move c) : Ev → Prop
  | .reveal x => m = .reveal x
  | .send u rs => m = .send u rs
  | .prove u r f tip an _ hp _ => u = w.packs.length ∧ ∃ d dp n, m = .prove r d tip f dp hp ∧ w.nodes[tip]? = some n ∧ n.path[dp]? = some an
  | _ => True
def Hd (w v : World c) (m : Move c) : Prop := ∃ e l, v.ev = e :: l ∧ Was w m e.req
theorem block_hd {tip b tab held packs hon m} : Hd v (addBlock E w tip b tab held packs hon) m := by
  unfold addBlock; split <;> exact ⟨_, _, rfl, trivial⟩
theorem step_hd {m} (h : step E w m = some v) : Hd w v m := by
  cases m with
  | reveal x =>
    replace h := (ite_none h).2
    cases x <;> cases h <;> (try split) <;> exact ⟨_, _, rfl, rfl⟩
  | part => cases (ite_none h).2; exact ⟨_, _, rfl, trivial⟩
  | press => cases (ite_none h).2; (repeat' first | split | dsimp only) <;> exact ⟨_, _, rfl, trivial⟩
  | send => cases ite_none' h; split <;> exact ⟨_, _, rfl, rfl⟩
  | prove =>
    replace h := bind_some h; obtain ⟨n, a, h⟩ := h
    replace h := bind_some h; obtain ⟨_, b, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact ⟨_, _, rfl, rfl, _, _, n, rfl, a, b⟩
  | _ =>
    repeat (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    try dsimp only at h
    repeat' first | (cases h; first | exact block_hd | exact ⟨_, _, rfl, trivial⟩) | split at h
theorem was {m e l} (h : step E w m = some v) (g : v.ev.map Ev.req = e :: l) : Was w m e :=
  let ⟨_, _, a, b⟩ := step_hd h; List.head_eq_of_cons_eq (a ▸ g :) ▸ b
theorem prove_ev {r d t f dp : Nat} {hp n an na} (h : step E w (.prove r d t f dp hp) = some v) (hn : w.nodes[t]? = some n)
    (ha : n.path[dp]? = some an) (hna : w.nodes[an]? = some na) : v.view = .nil :: w.view ∧
    v.ev = .prove w.packs.length r f t an (tagEpoch c na) hp (v.pack? w.packs.length).isSome :: w.ev := by
  rw [step] at h
  simp only [hn, ha, hna, Option.bind_eq_bind, Option.bind_some] at h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  generalize e : Option.bind (Option.filter _ _) _ = res at h
  cases h
  cases res with
  | none => exact ⟨rfl, by simp [World.pack?, World.emit]⟩
  | some y =>
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨_, _, _⟩, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e
    exact ⟨rfl, by simp [World.pack?, World.emit]; rfl⟩
theorem send_ev {u rs} (s : sees E rs = true) (h : step E w (.send u rs) = some v) : v.ev = .send u rs :: w.ev ∧ v.nodes = w.nodes ∧
    v.plans = w.plans ∧ ∃ a d, v.view = .cons a d :: w.view ∧ match w.pack? u with
      | none => d = .n 0 | some k => ∃ x y z, d = .list [x, y, c.docPack k.pack, z] := by
  cases ite_none' h
  simp only [s, shown, ite_true]
  split <;> (rename_i e; rw [show w.pack? u = _ from e])
  · exact ⟨rfl, rfl, rfl, _, _, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, _, _, rfl, _, _, _, rfl⟩
end

theorem ord : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  cases x : a.slt b
  · cases y : b.slt a
    · exact .inl (Term.slt_total a b x y)
    · exact .inr (.inr y)
  · exact .inr (.inl x)⟩

variable {P : Par} {two : Bool} {R : Nat}
def accts : List Acct := [(0, 0), (0, 1), (1, 0), (1, 1)]
/-- the coalition gets the host keys of (0, 0), then of a -/
def hosts (a : Acct) (h : accts.contains a = true) : Play (designS P two R) accts [] :=
  ⟨Term.lt, ord, [.reveal (.host (0, 0)), .reveal (.host a)], _, by
    simp only [run, List.foldlM_cons, List.foldlM_nil, step, revOk, symEnv, h]; rfl⟩
/-- The authority word repeats between two addresses of one party. No leak that hides this is met. -/
theorem not_priv {mde A} {L : Leak}
    (a : A [.reveal (.host (0, 0)), .reveal (.host (0, 1))] = true) (b : A [.reveal (.host (0, 0)), .reveal (.host (1, 0))] = true)
    (l : L [] [.reveal (.host (0, 0)), .reveal (.host (0, 1))] = L [] [.reveal (.host (0, 0)), .reveal (.host (1, 0))]) :
    ¬ PrivOn (designS P two R) mde A L := fun h => by
  have good : ∀ a h, A [.reveal (.host (0, 0)), .reveal (.host a)] = true → (hosts (P := P) (two := two) (R := R) a h).good mde A = true :=
    fun a h g => by
      refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by cases mde <;> rfl, ?_⟩, rfl⟩, rfl⟩, g⟩
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.lt_of_lt_of_le (show 0 < 2 ^ 24 by decide) (Nat.le_max_right ..)), rfl⟩
  obtain ⟨q, act, _, _, o⟩ := (h accts [] (hosts (0, 1) rfl) (hosts (1, 0) rfl) (good _ _ a) (good _ _ b)
    (by show LeakEq (L [] [_, _]) (L [] [_, _]); exact l ▸ Obs.Iso.refl _)).1 ⟨rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩
  obtain ⟨lt, od, ms, w, ok⟩ := q
  have ev : w.ev.map Ev.req = [.reveal (.host (1, 0)), .reveal (.host (0, 0))] :=
    List.reverse_inj.1 (List.map_reverse.symm.trans (congrArg Prod.fst act))
  have ln : ms.length = 2 := (List.length_map _).symm.trans (congrArg (·.2.length) act)
  match ms, ln, ok, o with
  | [m, m'], _, ok, o =>
    obtain ⟨u, s, t⟩ := run_cons ok
    obtain ⟨_, s', t⟩ := run_cons t
    cases t
    cases was s' ev
    cases s'
    cases was s (List.tail_eq_of_cons_eq ev)
    cases s
    cases (o.2 (.seed 0) (.seed 4) rfl rfl).1.1 rfl

theorem leak_d (on d a) : leakOf on d [] [.reveal (.host (0, 0)), .reveal (.host a)] =
    leakOf on {} [] [.reveal (.host (0, 0)), .reveal (.host a)] := congrArg (fun l => AllowedLeakage.number (AllowedLeakage.leakN on _ l)) rfl
theorem not_privBase {mde} (d : AllowedLeakage.Decl) :
    ¬ PrivOn (designS P two R) mde (admBase d) (leakBaseD d) :=
  not_priv rfl rfl ((leak_d ..).trans (Eq.trans (by decide +kernel) (leak_d ..).symm))
theorem not_privPlus {mde} (d : AllowedLeakage.Decl) :
    ¬ PrivOn (designS P two R) mde admPlus (leakBasePlus d) :=
  not_priv rfl rfl ((leak_d ..).trans (Eq.trans (by decide +kernel) (leak_d ..).symm))
/-- Criterion fails at all values of its parameters. -/
theorem not_criterion (P two R mde lax lo hi z calls) : ¬ Criterion (designS P two R) mde lax lo hi z calls :=
  fun h => not_privBase _ h.2.2.2.2.2.2.2.1

/-! delegAll: the authority relation S needs the blinds, which the job withholds -/
section
open Key
variable {W : Type} [DecidableEq W] {o : Ops W} {Hs : Hist} {Q : W → Prop}
/-- the words of a plan that a job is made of -/
def dJ (p : Plan W) : Doc W := .list [dHd p.q.hd, dl (fun c => .cons (dl dAct c.acts) (.ws [c.z, c.rho])) p.q.cells,
  .ws [p.dr.tr, p.dr.gr], dl (dl dHX) p.hx, dLink p.prev]
theorem prove_s {X} {ar : Arch W X} {nk p sig fee n z c cs y ys} (e : prove o P Hs ar nk p sig fee n = some z)
    (a : p.q.cells = c :: cs) (b : p.hx = y :: ys) : ∃ x v, .own (.s x) (.s v) ∈ z.2 ∧ v.blinds = c.blinds := by
  obtain ⟨an, -, e⟩ := Option.bind_eq_some_iff.1 e
  replace e := bind_some e; obtain ⟨ws, hw, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  cases e
  simp only [Plan.wits, a, b, List.map_cons, List.zip_cons_cons, List.zipIdx_cons] at hw
  obtain ⟨v, r, s, _, rfl⟩ := mapM_cons_some hw
  replace s := bind_some s; obtain ⟨_, -, s⟩ := s
  replace s := bind_some s; obtain ⟨_, -, s⟩ := s
  cases s
  exact ⟨_, _, .tail _ (.head _), rfl⟩
variable (h : Open o P Hs Q)
include h
theorem pos {au e nk hx find ps} {c : Cell W} (a : ∀ x ∈ c.acts, (dAct x).Cl Q) (hk : ∀ j, Q (nk j)) (b : ∀ y ∈ hx, Q y.1)
    (s : c.pos o P au e nk hx find = some ps) : ∀ p ∈ ps, QPos Q p := by
  intro p hp
  obtain ⟨⟨bl, i⟩, _, s⟩ := LedgerRules.mapM_mem s p hp
  have fin : ∀ {p0 : Pos W U Bool} {b : Bool} {f : Option (Path W Bool)},
      (if b then f.map ({ p0 with path := · }) else some p0) = some p → QPos Q p0 → QPos Q p := fun s t => by
    split at s
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 s; exact t
    · cases s; exact t
  refine fin s ?_
  split
  · rename_i x y ex ey
    obtain ⟨n, t, r⟩ := cl_act.1 (a x (List.mem_of_getElem? ex))
    obtain ⟨_, n2, n3⟩ := cl_note.1 n
    refine ⟨⟨h.hash, q_ite (hk _) (b y (List.mem_of_getElem? ey)), t, q_ite n2 h.hash, q_ite n3 h.z⟩, ?_⟩
    cases v : x.vr with
    | none => exact h.noRow
    | some w => exact r w v
  · exact ⟨⟨h.hash, h.z, h.z, h.z, h.z⟩, h.noRow⟩

theorem job {low ar ks ch p ss f d} (hv : P.vt.on = false) (a : (dJ p).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk) :
    ((coreAt o P Hs low ar).job ks ch p ss f d).1.Cl Q := by
  unfold dJ dHX at a; cl_simp at a
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  refine cl_dl.2 fun s hs => ?_
  generalize e : ChainCircuits.prove o P Hs _ _ p _ _ _ = y at hs
  cases y with
  | none => cases hs
  | some y =>
    obtain ⟨an, _, _, ws, hw, _, _, e2⟩ := prove_inv e
    obtain ⟨w, mw, k, rfl | rfl⟩ := e2 s hs
    · refine h.job (h.vpub (h.body a1 fun on => nomatch hv.symm.trans on) h.hash k) ?_
      obtain ⟨⟨⟨c, hx, lk, pv⟩, i⟩, m, e⟩ := LedgerRules.mapM_mem hw w mw
      obtain ⟨mc, m⟩ := List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m))
      obtain ⟨mx, m⟩ := List.of_mem_zip m
      replace e := bind_some e; obtain ⟨ps, s, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      cases e
      refine ⟨⟨h.al _ _ (a2 c mc).2.1, (a2 c mc).2.2, q_ite a3.1 h.z, q_ite a3.2 h.z, h.hash⟩, pos h (a2 c mc).1 hk (a4 hx mx) s, ?_⟩
      rcases List.mem_cons.1 (List.of_mem_zip m).2 with rfl | m
      · exact a5
      · obtain ⟨c', mc', rfl⟩ := List.mem_map.1 m; exact cl_link.2 ⟨h.hash, h.hash, (a2 c' mc').2.2⟩
    · exact cl_nil
end

/-- the coins of the first step, coin keys on them, and the blind of the first empty position -/
def sec : Term → Bool
  | .coin 3 _ => true
  | .h 8 (.cons _ (.cons (.coin 3 _) _)) => true
  | .h 32 (.cons (.h 8 (.cons _ (.cons (.coin 3 _) _))) (.cons _ (.cons (.num 6) .nil))) => true
  | _ => false
theorem sec_known {K x} (h : ∀ k ∈ K, sec k = false) (e : Term.known K x = true) : sec x = false := by
  have n : ∀ x, sec x = true → K.contains x = false := fun x s =>
    Bool.eq_false_iff.2 fun m => nomatch s.symm.trans (h x (List.contains_iff_mem.1 m))
  unfold sec
  split <;> first | rfl | simp only [Term.known, Term.built, n (.coin 3 _) rfl, n (.h 8 (.cons _ (.cons (.coin 3 _) _))) rfl,
    n (.h 32 (.cons (.h 8 (.cons _ (.cons (.coin 3 _) _))) (.cons _ (.cons (.num 6) .nil)))) rfl, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_eq_true] at e
theorem sec_tag {t a} (h : t ≠ 8 ∧ t ≠ 32) : sec (.h t a) = false := by
  unfold sec; split <;> first | rfl | (rename_i e; cases e; try omega)

def env : Env Term := symEnv [(0, 0), (1, 0)] [] Term.lt
/-- party 0 deposits 5 to party 1 -/
def depositMoves (c : Core Term) : List (Move c) := [.plan 0 0 0
  { ins := [], outs := [(.acct (1, 0), 5, 0)], pub := -7, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0, .join 0 [] [], .press 0 []]
/-- all that is read off the run; no proof is computed -/
def ready (mde : Mode) (w : World (designS P two R Term symOps)) : Bool := let n : Node _ := ⟨[0], [], (designS P two R Term symOps).init, [], true⟩
  fair mde w && w.t != 1 && (w.plan? 0).any fun x => x.alone && x.txid.isSome && !(approval x).isEmpty && due env w x n &&
    x.req.ins.isEmpty && x.req.ext.coin != 0 &&
    (dJ x.plan).words.all (!sec ·) && !x.plan.hx.isEmpty && x.plan.q.cells.head?.any (·.blinds.any sec)

/-- where game reprove is met and the shield is planned with an empty position, delegAll is lost -/
theorem deleg_of {mde} (hv : P.vt.on = false) (rp : Meets (designS P two R) mde .reprove)
    (t : (run env (World.start _) (depositMoves (designS P two R Term symOps))).any (ready mde) = true) :
    ¬ Meets (designS P two R) mde .delegAll := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [ready, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, bne_iff_ne] at t
  obtain ⟨⟨f, t0⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, c, hc, z, mz, sz⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have won : ∀ g, winAt env w 0 _ g = true → win mde env w g = true := fun g a => Bool.and_eq_true_iff.2
    ⟨by rw [f, show fair0 mde w = true from (Bool.and_eq_true_iff.1 f).1, ite_self, Bool.or_true], List.any_eq_true.2 ⟨(_, 0), List.mem_zipIdx_iff_getElem?.2 hn, a⟩⟩
  cases e : (step env w (.prove 0 0 0 x.req.cap 0 [])).bind fun w' => tryMine env w' 0 [w.packs.length] with
  | none =>
    refine Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩))
    have d : 0 ∈ diskIds w x.p := by simp [diskIds]
    simp only [t1, t2, t3, t4, t5, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil, List.all_nil,
      List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
      Bool.or_false]
    exact List.any_eq_true.2 ⟨0, d, by rw [e]; rfl⟩
  | some b =>
    obtain ⟨x', k, _, _, _, a, _, ⟨st, _, _, pr, _⟩, _⟩ := (prove_mine hn rfl hn).1 e
    cases hx.symm.trans a
    obtain ⟨y, pr', q⟩ := Option.map_eq_some_iff.1 pr
    cases q
    obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.1 hc
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (List.isEmpty_eq_false_iff.1 t8)
    obtain ⟨s, v, m, bl⟩ := prove_s pr' hc hu
    refine Bool.eq_false_iff.1 (h _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx,
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨t1, t2⟩, Bool.or_eq_true_iff.2 (.inr ((Option.any_eq_true _ _).2
        ⟨_, pr, List.any_eq_true.2 ⟨_, m, (Bool.not_eq_true' _).mpr (Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun g => ?_)))⟩⟩))⟩⟩))
    have op : Key.Open symOps P (hGap P two R) (sec · = false) := ⟨fun _ _ t => sec_tag ⟨t.2.1, t.2.2.1⟩,
      fun _ _ => by unfold sec; split <;> first | rfl | (rename_i e; cases e), fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun on => nomatch hv.symm.trans on⟩
    refine Bool.eq_false_iff.1 (sec_known (all_app (all_app (job (low := fun _ => 0) (ss := []) op hv t7 fun _ => rfl) fun _ m => absurd m List.not_mem_nil)
      (List.forall_mem_map.2 fun i _ => ?_)) (can_iff.1 g z ?_)) sz
    · show sec (.coin (3 * w.t) i) = false
      unfold sec; split <;> first | rfl | (rename_i e; injection e; try omega)
    · show z ∈ (dWit (.s v)).words
      have : (dWit (.s v)).Cl (· ∈ (dWit (.s v)).words) := fun _ => id
      generalize (dWit (.s v)).words = l at this ⊢
      unfold dWit at this; open Key in cl_simp at this
      exact this.2.1 z (bl ▸ mz)

/-! No key, note or plan is revealed: the pool reads the block of the anchor. -/
def envP (lt : Term → Term → Bool) : Env Term := symEnv [(0, 0), (1, 0)] [.pool] lt
/-- an empty block, then a deposit planned and pressed above it -/
def first (c : Core Term) : List (Move c) := [.mine 0 [], .plan 0 0 1
  { ins := [], outs := [(.acct (1, 0), 5, 0)], pub := -7, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0, .join 0 [] [], .press 0 []]
def evs (an e : Nat) (ok : Bool) (l : List Ev) : List Ev := (.send 0 [.pool] :: .prove 0 0 2 1 an e [] ok :: l).reverse
variable (P two R) in
def ancAt (lt : Term → Term → Bool) (ch : List (Blk Term)) (k : Nat) : Option Int := ((arch (symOps lt) P (hGap P two R) ch).ancs[k]?).map fun a => (a.n : Int)
def readyP (mde : Mode) (A : List Ev → Bool) (L : Leak) (w : World (designS P two R Term symOps)) : Bool :=
  fair mde w && !taped w && w.packs.length == 0 && (w.nodes[1]?).any fun n => (w.nodes[0]?).any fun g => n.path == [1, 0] &&
    ancAt P two R Term.lt n.chain n.chain.length == some 1 &&
    ([true, false].all fun ok => A (evs 0 (tagEpoch _ g) ok w.ev) && A (evs 1 (tagEpoch _ n) true w.ev) &&
      L [.pool] (evs 1 (tagEpoch _ n) true w.ev) = L [.pool] (evs 0 (tagEpoch _ g) ok w.ev)) &&
    (w.plan? 0).any fun x => x.alone && x.txid.isSome && !(approval x).isEmpty && due (envP Term.lt) w x n && x.req.cap == 2 &&
      x.req.ins.isEmpty && x.req.ext.coin != 0
/-- the chain length printed beside the first body of the newest answer -/
def ancN : Doc Unit → Option Int
  | .cons _ (.cons (.cons _ (.cons _ (.cons _ (.cons (.set (.cons (.cons _ (.cons _ (.cons (.n k) _))) _)) _)))) _) => some k
  | _ => none
theorem anc0 {W} [DecidableEq W] {o : Ops W} {Hs} : ∀ ch, ((arch o P Hs ch).ancs[0]?).map (fun a => (a.n : Int)) = some 0
  | [] => rfl
  | b :: ch => by
    have := anc0 (o := o) (Hs := Hs) ch
    rw [show arch o P Hs (b :: ch) = (arch o P Hs ch).push o P Hs b from rfl, Arch.push]; split
    · exact this
    · cases e : (arch o P Hs ch).ancs <;> simp_all
/-- prove at depth dp above block 1 and send to the pool -/
theorem last {lt} {w : World (designS P two R Term (symOps lt))} {d dp an : Nat} {n na} (z : w.packs.length = 0)
    (hn : w.nodes[1]? = some n) (ha : n.path[dp]? = some an) (hna : w.nodes[an]? = some na) : ∃ u v,
    step (envP lt) w (.prove 0 d 1 2 dp []) = some u ∧ step (envP lt) u (.send 0 [.pool]) = some v ∧
    v.ev.reverse = evs an (tagEpoch _ na) (u.pack? 0).isSome w.ev ∧ v.view.tail = .nil :: w.view ∧
    (∀ mde, fair mde v = fair mde w) ∧ taped v = taped w ∧ ∀ i, ancN (Doc.cons i (.list (v.view.map (·.wire lt)))).skel =
      (u.pack? 0).bind fun _ => ancAt P two R lt n.chain (n.chain.length - dp) := by
  obtain ⟨u, o, s, e1, _, _, _, e5, _, e6, h⟩ := step_prove (E := envP lt) (r := 0) (d := d) (f := 2) hn ha hna
  obtain ⟨v1, v2⟩ := prove_ev s hn ha hna
  have pk : u.pack? 0 = o := by rw [World.pack?, e6, List.length_eq_zero_iff.1 z]; rfl
  obtain ⟨v, s'⟩ : ∃ v, step (envP lt) u (.send 0 [.pool]) = some v := ⟨_, ite_eq_right (by simp [e6])⟩
  obtain ⟨g1, g2, g3, a, y, g4, g5⟩ := send_ev rfl s'
  have tp : taped v = taped w := by simp only [taped, g1, v2, List.any_cons, Bool.false_or]
  rw [z] at v2
  refine ⟨u, v, s, s', by rw [g1, v2]; rfl, by rw [g4, v1]; rfl, fun mde => ?_, tp, fun i => ?_⟩
  · simp only [fair, fair0, tp, seedsOn, plansOf, World.planL, g1, v2, g2, g3, e1, e5, List.all_cons, Bool.true_and]
  rw [g4]; rw [pk] at g5 ⊢
  cases o with
  | none => cases g5; rfl
  | some k =>
    obtain ⟨_, _, _, rfl⟩ := g5
    obtain ⟨_, _, _, ⟨_, _, _, pr, _⟩, _⟩ := (h k).1 rfl
    obtain ⟨y, e, q⟩ := Option.map_eq_some_iff.1 pr
    obtain ⟨an', b, e⟩ := Option.bind_eq_some_iff.1 e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e
    refine Eq.trans ?_ (congrArg (Option.map _) b).symm
    rw [← (Prod.mk.inj q).1]
    show ancN (Doc.skel (.cons _ (.cons (.cons _ (.cons _ (.cons _ (.cons (.set (.list (List.mergeSort [_] _))) _)))) _))) = _
    rw [List.mergeSort_singleton]; rfl

theorem pool_of {mde A L} (rp : Meets (designS P two R) mde .reprove)
    (t : (run (envP Term.lt) (World.start _) (first (designS P two R Term symOps))).any (readyP mde A L) = true) :
    ¬ PrivOn (designS P two R) mde A L := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [readyP, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_iff, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq] at t
  obtain ⟨⟨⟨f, tp⟩, z⟩, n, hn, g, hg, ⟨⟨pa, an⟩, lk⟩, x, hx, ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t7⟩, t5⟩, t6⟩ := t
  obtain ⟨u, v, s1, s2, e1, w1, f1, k1, a1⟩ := last (d := 0) (dp := 0) z hn (by rw [pa]; rfl) hn
  obtain ⟨u', v', s1', s2', e1', w1', f1', k1', _⟩ := last (d := 0) (dp := 1) z hn (by rw [pa]; rfl) hg
  have ok : (u.pack? 0).isSome = true := by
    cases e : (step (envP Term.lt) w (.prove 0 0 1 2 0 [])).bind fun w' => tryMine (envP Term.lt) w' 1 [w.packs.length] with
    | none =>
      refine (Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (Bool.and_eq_true_iff.2 ⟨f, List.any_eq_true.2
        ⟨(_, 1), List.mem_zipIdx_iff_getElem?.2 hn, List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩⟩⟩)).elim
      unfold envP at t4 e
      simp only [t1, t2, t3, t4, t5, t7, pa, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.any_cons, List.any_nil, List.all_nil,
        List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
        Bool.or_false]
      exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨0, by simp [diskIds], by rw [e]; rfl⟩))
    | some b =>
      rw [s1, Option.bind_some, z] at e
      obtain ⟨_, _, _, _, _, k, _⟩ := tryMine_one.1 e
      rw [k]; rfl
  rw [ok] at e1
  have lk := lk (u'.pack? 0).isSome (by cases (u'.pack? 0).isSome <;> simp)
  have rn : ∀ {a b u v}, step (envP Term.lt) w a = some u → step (envP Term.lt) u b = some v →
      run (envP Term.lt) (World.start _) (first _ ++ [a, b]) = some v := fun a b => by
    unfold run at r ⊢; simp only [List.foldlM_append, r, List.foldlM_cons, List.foldlM_nil, a, b, Option.bind_eq_bind, Option.bind_some]; rfl
  obtain ⟨q, act, _, _, o, _⟩ := (h _ _ ⟨_, ord, _, v, rn s1 s2⟩ ⟨_, ord, _, v', rn s1' s2'⟩
    (by simp only [Play.good, Play.x, e1, f1, k1, f, tp, lk.1.2]; rfl) (by simp only [Play.good, Play.x, e1', f1', k1', f, tp, lk.1.1]; rfl)
    (by simp only [Play.x, e1, e1', lk.2]; exact Obs.Iso.refl _)).1
    (by simp only [Play.seen, List.drop_one, w1, w1']; exact ⟨rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩)
  obtain ⟨lt, od, ms, y, rq⟩ := q
  have ev := List.reverse_inj.1 (List.map_reverse.symm.trans ((congrArg Prod.fst act).trans
    ((congrArg (List.map Ev.req) e1').trans List.map_reverse)))
  have o := (a1 _).symm.trans (congrArg ancN o)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ok
  have ln : ms.length = 6 := (List.length_map _).symm.trans (congrArg (·.2.length) act)
  match ms, ln, rq, o with
  | [_, _, _, _, m, m'], _, rq, o =>
    obtain ⟨_, c1, rq⟩ := run_cons rq
    obtain ⟨_, c2, rq⟩ := run_cons rq
    obtain ⟨_, c3, rq⟩ := run_cons rq
    obtain ⟨y4, c4, rq⟩ := run_cons rq
    obtain ⟨y5, c5, rq⟩ := run_cons rq
    obtain ⟨_, c6, rq⟩ := run_cons rq
    cases rq
    have i := (step_ok (step_ok (step_ok (step_ok inv_start c1).inv c2).inv c3).inv c4).inv
    cases was c6 ev
    rw [(send_ev rfl c6).1] at ev
    obtain ⟨z', d, dp, n', rfl, b1, b2⟩ := was c5 (List.tail_eq_of_cons_eq ev)
    obtain ⟨_, wc⟩ := i.node _ _ b1
    obtain ⟨g', wg, ch, _⟩ := wc.down b2
    have : n'.chain.length - dp = 0 := by
      rw [← List.length_drop, ← ch]
      generalize List.drop dp _ = l, e : 0 = j at wg
      cases wg with
      | nil => rfl
      | cons _ lt => omega
    obtain ⟨_, _, j1, j2, _, _, _, _, j⟩ := last (d := d) z'.symm b1 b2 wg.at
    cases c5.symm.trans j1; cases c6.symm.trans j2
    have o := o.trans (j _)
    rw [hk, this, Nat.sub_zero, an] at o
    obtain ⟨_, _, o⟩ := Option.bind_eq_some_iff.1 o.symm
    cases (anc0 n'.chain).symm.trans o

/-- the class of runs in which nothing is revealed and no hostile host presses -/
def quiet (x : List Ev) : Bool := x.all fun | .reveal _ | .pressX _ => false | _ => true
end LedgerRules.Lost
