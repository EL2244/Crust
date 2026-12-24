import Coordinator.LLedgerTop
import Coordinator.LListA
/-! The repeated call gives message 19. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog E2E.RO Fields Spec Lang Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {u : Lim}
  {w : World Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {O : Oracle}

theorem ll_rank {o U} : ∀ (l : List Call) (P : SP), SInv U P → rank (pub (after U o P l)) ≤ rank (pub P) + l.length
  | [], _, _ => Nat.le_refl _
  | v :: l, P, h => Nat.le_trans (ll_rank l _ (sinv_call h ..)) (by have := bw_rank (o := o) h v.e v.inp v.msg; rw [List.length_cons]; dsimp only; omega)
/-- The sum that opens message 19 at position k. -/
def skAt (c : Roll) (w : World Store) (k : Nat) : Bytes := cut (((c.hs[k]?.bind (w.procs[·.2]?)).map (·.store.2)).getD []) 1640 64
/-- a is message 19 of the process Q at position k, which the model holds. -/
def SentAt (hW : ∀ d, (W d).Fit) (o : Ops) (t : RWorld K) (b : BK) (c : Roll) (w : World Store) (k : Nat) (a : Bytes) : Prop :=
  let r := c.raw.record
  ∃ Q : SP, (∃ rp ∈ t.procs, Box (setup W hW) b rp Q) ∧ Q.i.val = (setOf r.task).getD k 128 ∧ Q.sent = loadOf o Q ∧ skAt c w k = Q.sk ∧
    Loaded o Q ((setup W hW).par Q.hd).S.length a ∧ (∃ x hd, Lot.Reads ⟨W, hW, c.d, x, hd⟩ r.task r.file) ∧ ∀ x hd, let l : Lot := ⟨W, hW, c.d, x, hd⟩
      l.Reads r.task r.file → ∃ B cs, ledgerAt o l (r.xs.take 18) = some B ∧ Follows o l B Q ∧ B.round = 19 ∧ Q.cs = some cs ∧ cs.length = 17
theorem again_gives (hR : Refines code room Rep) (hB : LaidB Rep) (T : Tied O (opsOf Ω E))
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (c : Roll) (k : Nat) :
    ∃ a, Gives O (c.again code W w k) (a, false) ∧ (a = [] ∨ SentAt hW (opsOf Ω E) t b c w k a) := by
  unfold Roll.again
  split
  case h_2 => exact ⟨_, rfl, .inl rfl⟩
  next P Q eP eQ =>
  split
  case isFalse => exact ⟨_, rfl, .inl rfl⟩
  next g =>
  obtain ⟨g2, g3, g4, g5⟩ := g
  obtain ⟨_, -, mQ⟩ := Option.bind_eq_some_iff.1 eQ
  obtain ⟨_, -, mP⟩ := Option.bind_eq_some_iff.1 eP
  obtain ⟨Q₀, _, lk⟩ := proc_of hB h (List.mem_of_getElem? mQ) g5
  have i0 := lk.started.inv
  have kp := st_after_keeps (o := opsOf Ω E) Q.calls _ i0
  obtain ⟨d, cs', sk⟩ := hB.three _ _ _ _ _ lk.rep g5
  obtain ⟨cs, ec⟩ := Option.isSome_iff_exists.1 cs'
  have b0 := lk.started.kind.2.2 g3.1
  have long : ∀ P : SP, SInv (setup W hW) P → P.hd.kind = .batch → ∀ cs, P.cs = some cs → 17 ≤ cs.length := fun P i e cs z => by
    have := (i.post cs z).2.1
    rwa [stop_batch (by rw [show ((setup W hW).par P.hd).kind = .batch from e]; decide) (i.post cs z).1, (Hon.kind_bt i.ok e).2.1] at this
  have l17 := long _ lk.inv (kp.2.1 ▸ b0) cs ec
  have tk : (taken Q.calls).length ≤ 18 := by rw [taken, List.length_map, ← g4]; exact List.length_filter_le ..
  have sl := start_lot (o := opsOf Ω E) lk.started g3 fun k e => hB.key _ _ _ _ _ lk.rep (.inl g5) k (kp.2.1 ▸ e)
  rw [show Q.who.1 = c.d from congrArg Prod.fst g2] at sl
  have fo := fun x hd r => (sl.2 x hd r).past d ec (.inl (by omega))
  obtain ⟨x, hd, rd⟩ := id sl.1
  obtain ⟨D, -, f, r1, r2⟩ := fo x hd rd
  obtain ⟨ini, v, ev⟩ : ∃ l v, Q.calls = l ++ [v] := ⟨_, _, (List.dropLast_concat_getLast fun z => by rw [z] at g4; cases g4).symm⟩
  have i1 := (after_keeps (o := opsOf Ω E) ini i0).1
  have b1 := (st_after_keeps (o := opsOf Ω E) ini _ i0).2.1 ▸ b0
  have c1 : (after (setup W hW) (opsOf Ω E) Q₀ ini).cs = none := Option.eq_none_iff_forall_ne_some.2 fun cs z => by
    have := ll_rank (o := opsOf Ω E) ini _ i0
    rw [rank, rank, if_pos (show (pub Q₀).rid = none from lk.started.fresh.1), show (pub _).cs = some cs from z,
      if_neg (show ¬ (pub _).rid = none from Option.isSome_iff_ne_none.1 (rid_of_cs i1 z)), Option.getD_some] at this
    have := long _ i1 b1 cs z
    rw [ev, List.length_append, List.length_singleton] at g4; omega
  have eq := ev ▸ st_after_snoc (U := setup W hW) (o := opsOf Ω E) Q₀ ini v
  have es : v.e = .step := Classical.byContradiction fun n => by
    rw [eq] at ec d
    by_cases z : v.e = .first
    · rw [z] at ec d
      cases q : (after (setup W hW) (opsOf Ω E) Q₀ ini).dead <;> cases q' : (after (setup W hW) (opsOf Ω E) Q₀ ini).rid
      · rcases fo_first (o := opsOf Ω E) (y := v.inp) i1 q q' b1 v.msg with e | e
        · rw [e] at d; cases d
        · rw [e.2.2.2.2.2.2.1] at ec; cases ec
      all_goals simp only [call, q, q', Option.isSome_some, if_true, Spec.still, c1, ite_self, reduceCtorEq] at ec
    · obtain ⟨_, _, _, _, e⟩ := bw_other (o := opsOf Ω E) (U := setup W hW) (P := after (setup W hW) (opsOf Ω E) Q₀ ini) (e := v.e) (by simp [n, z]) v.inp v.msg
      rw [e] at ec; cases c1.symm.trans ec
  obtain ⟨p1, -, p2, -⟩ := ll_pass (o := opsOf Ω E) (y := v.inp) i1 b1 c1 v.msg (by rw [← es, ← eq]; exact cs')
  rw [← es, ← eq] at p2
  rw [show (Q.calls.getLast?.map (·.inp)).getD [] = v.inp by rw [ev, List.getLast?_concat]; rfl]
  obtain ⟨a1, a2⟩ := hR.call W hW O _ T .step (by decide) v.inp [] P.store p1 nofun
  have z := (h.procs _ P mP).2
  have nw : ¬ wrong (trace O (code .step) [P.store.1, P.store.2, v.inp, [], [], []]) := by
    have k : Ev.fault ∉ marks O (code .step) [P.store.1, P.store.2, v.inp, [], [], []] ∧
        orderly (marks O (code .step) [P.store.1, P.store.2, v.inp, [], [], []]) := by
      split at z
      · exact ⟨(a1 z.2.1).fault, (a1 z.2.1).order⟩
      · exact let ⟨_, _, lp⟩ := z; ⟨(a2 _ lp.rep).fault, (a2 _ lp.rep).order⟩
    exact fun y => y.elim (fun y => by rw [any_fault (fault_noLeak k.1)] at y; cases y) fun y => y (orderly_noLeak k.2)
  have gv := (events_gives O (code .step) [P.store.1, P.store.2, v.inp, [], [], []]).map
    fun l => (if stored l = some Q.store then heard l else [], decide (wrong l))
  rw [decide_eq_false nw] at gv
  refine ⟨_, gv, ?_⟩
  split
  case isFalse => exact .inl rfl
  next g1 =>
  split at z
  · exact .inl (events_of (a1 z.2.1).fault (a1 z.2.1).order (a1 z.2.1).reply).1
  obtain ⟨_, -, lp⟩ := z
  have ac := a2 _ lp.rep
  have nx := ac.next
  rw [show stored (marks ..) = _ from (stored_noLeak _).trans g1, Option.getD_some] at nx
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hB.twin _ _ _ _ _ _ nx lk.rep g5 (kp.2.1 ▸ b0)
  obtain ⟨d', cs'', sk'⟩ := hB.three _ _ _ _ _ nx g5
  have rp := ac.reply
  have kh := (call_keeps (o := opsOf Ω E) lp.inv .step v.inp []).2.1
  rcases ll_step (y := v.inp) lp.inv [] t1 (t2.trans (f.round.1.trans (by omega))) d' with e | e
  case inr => rw [e] at rp; exact .inl (events_of ac.fault ac.order rp).1
  obtain ⟨-, q1, -, q2⟩ := ll_pass (o := opsOf Ω E) (y := v.inp) lp.inv (kh ▸ t1) e [] cs''
  rw [q1] at rp
  rw [(events_of ac.fault ac.order rp).1]
  unfold Loaded at q2
  rw [← kh, t3, t4, t5, t6, ← sk', sk] at q2
  obtain ⟨rp, m, bx⟩ := lk.box
  refine .inr ⟨_, ⟨rp, List.mem_of_getElem? m, bx⟩, ?_, p2, by rw [skAt, eQ]; exact sk, q2, sl.1, fun x hd r => ?_⟩
  · rw [kp.2.2.2.1, lk.started.who.2, if_neg (by rw [g3.1]; nofun), lk.started.who.1]
    exact (st_party_val hW (h.procs _ Q mQ).1.1).trans (congrArg Prod.snd g2)
  · obtain ⟨D, a, f, r1, r2⟩ := fo x hd r
    exact ⟨D, cs, (show cs.length + 1 = 18 by omega) ▸ a, f, by omega, ec, by omega⟩
end Threshold.Moulin.Out.L
