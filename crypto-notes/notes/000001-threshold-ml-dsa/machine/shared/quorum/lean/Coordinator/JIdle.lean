import Coordinator.JWalkA
/-! The stage without a sheet. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {R : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops}
  {c : Docket} {w : World Store} {G : Nat → Option SP} {s : Sheet} {k : Key}

theorem begin_nil {U : Setup} {Q : SP} {e : Entry} (he : e = .begin ∨ e = .assist) {inp msg : Bytes} (h : outOf (call o U Q e inp msg).1 = []) :
    (call o U Q e inp msg).2.1 = Q := by
  have b : ∀ cs k own ms I M, outOf (begin o U Q cs k own ms I M).1 = [] → (begin o U Q cs k own ms I M).2.1 = Q := fun cs k own ms I M => by
    unfold Spec.begin
    split
    · exact fun _ => rfl
    · intro z
      have l := congrArg List.length (List.append_eq_nil_iff.1 z).2
      simp only [xorB, List.length_zipWith, Big.take, tab, List.length_map, List.length_range, Nat.min_self, plain, List.length_append,
        List.length_replicate, List.length_nil] at l
      omega
  revert h
  unfold Spec.call
  refine iteInduction (motive := fun r : Res => outOf r.1 = [] → r.2.1 = Q) (fun _ _ => rfl) fun _ => ?_
  rcases he with rfl | rfl <;> dsimp only <;> split
  any_goals exact fun _ => rfl
  all_goals exact iteInduction (motive := fun r : Res => outOf r.1 = [] → r.2.1 = Q) (fun _ => b _ _ _ _ _ _) fun _ _ => rfl
theorem upd_self {β : Type} (f : Nat → β) (n : Nat) : upd f n (f n) = f := funext fun j => by
  unfold upd; split
  · next e => rw [e]
  · rfl
theorem rings_none {τ : Type} (hS : Serves R ask Rep') (hO : Tied O o) (h : Octets) : ∀ (l : List Nat) (st : Stage τ), (∀ n ∈ l, n < 128) →
    Rep' o none st.phaseCoord → ∃ z, Rep' o none z ∧ Gives O (l.foldlM (ringS R h) st) { st with phaseCoord := z }
  | [], st, _, a => ⟨_, a, rfl⟩
  | n :: l, st, hl, a => by
    obtain ⟨z, u, v⟩ := run_gives (hS.call O o hO _ _ n (h.nat.getD (n + 1) 0) a (hl n List.mem_cons_self) (octet_lt ..) nofun)
    obtain ⟨y, g1, g2⟩ := rings_none hS hO h l { st with phaseCoord := z } (fun m x => hl m (List.mem_cons_of_mem _ x)) u
    have g : Gives O (ringS R h st n) _ := v.map _
    simp only [Option.elim_none, List.head?_nil, reduceCtorEq, decide_false, Bool.or_false, ne_eq, not_true_eq_false, List.filter_cons,
      Bool.false_eq_true, if_false, List.filter_nil, List.append_nil, upd_self] at g
    exact ⟨y, g1, g.bind g2⟩
def Replied (o : Ops) (U : Setup) (c : Docket) (x : Option SP) : Prop :=
  ∃ Q e, x = some Q ∧ (e = .begin ∨ e = .assist) ∧ outOf (call o U Q e c.req.nat c.M.nat).1 ≠ []
def Rest (Rp : Option SP → Store → Prop) (R' : Option (Sheet × PhaseCoord) → Store → Prop) (o : Ops) (U : Setup) (c : Docket) (G : Nat → Option SP)
    (st : Stage PartySlots) : Prop := st.flag = false ∧ (st.told = [] ∧ st.lates = 0 ∨ st.told = [0, 0, 1]) ∧ R' none st.phaseCoord ∧ ∀ n,
  (Sat Rp o U (G n) (st.side n) ∨ Replied o U c (G n) ∧ st.queue n = []) ∧ (st.queue n = [] ∨ st.queue n = [7 :: c.req.nat]) ∧
    (n ∈ st.good → st.queue n = [] → Replied o U c (G n))
theorem rest_move (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hO : Tied O o) {N : Nat} (hN : N ≤ 128) {st}
    (a : Rest (Rep W (setup W hW) o) (Rep' o) o (setup W hW) c G st) (m : Move) :
    ∃ r, Gives O (move R (c.serve (fun _ => codeMachine code)) N (fun k => Honest W (c.who k)) st m) r ∧ Rest (Rep W (setup W hW) o) (Rep' o) o (setup W hW) c G r.2 := by
  obtain ⟨a1, a2, a3, a4⟩ := id a
  have tl : ∀ n, (st.queue n).tail = [] := fun n => by rcases (a4 n).2.1 with e | e <;> rw [e] <;> rfl
  cases m with
  | xof p => exact ⟨_, rfl, a⟩
  | drop n => exact ⟨_, rfl, a1, a2, a3, fun j => ⟨(a4 j).1, (a4 j).2.1, fun y => (a4 j).2.2 (List.mem_filter.1 y).1⟩⟩
  | hand n x =>
    simp only [move]
    split
    · obtain ⟨z, u, v⟩ := hand_gives hS hO a3 (st_isBytes_nat x) n
      exact ⟨_, v.map _, a1, a2, u, a4⟩
    · exact ⟨_, rfl, a⟩
  | skip n =>
    simp only [move]
    split
    · obtain ⟨z, u, v⟩ := hand_gives (st := { st with queue := upd st.queue n (st.queue n).tail, good := st.good.filter (· ≠ n) })
        hS hO a3 Hon.Cf.nil n
      refine ⟨_, v.map _, a1, a2, u, fun j => ?_⟩
      dsimp only [upd]
      split
      · next e =>
        rw [tl]
        exact ⟨(a4 j).1.imp_right fun y => ⟨y.1, rfl⟩, .inl rfl, fun y => absurd e (of_decide_eq_true (List.mem_filter.1 y).2)⟩
      · exact ⟨(a4 j).1, (a4 j).2.1, fun y => (a4 j).2.2 (List.mem_filter.1 y).1⟩
    · exact ⟨_, rfl, a⟩
  | take n =>
    simp only [move]
    rcases (a4 n).2.1 with e | e
    · rw [e]; exact ⟨_, rfl, a⟩
    rw [tl, e]
    dsimp only [List.head?_cons]
    split
    case isFalse => exact ⟨_, rfl, a⟩
    next h =>
    have sat := (a4 n).1.resolve_right fun y => by rw [e] at y; cases y.2
    have lt : (c.who n).2 < 256 := Nat.lt_of_lt_of_le h.1 (Nat.le_trans (hW _).2.2.2.1 (by decide))
    obtain ⟨y, g1, g2, g3⟩ := serve_gives (s := sheetOf c ⟨0, []⟩) (i := ⟨_, lt⟩) (a := 7 :: c.req.nat) hR hL hO sat rfl rfl
      (fun x m => (List.mem_cons.1 m).elim (fun e => by omega) (st_isBytes_nat _ x)) (.inl rfl)
    have two : let r := serveS o (setup W hW) (sheetOf c ⟨0, []⟩) (G n) ⟨_, lt⟩ (7 :: c.req.nat)
        (r.1 = [] → r.2 = G n) ∧ (r.1 ≠ [] → Replied o (setup W hW) c (G n)) := by
      have en : entryOf ⟨_, lt⟩ (7 :: c.req.nat) = .begin ∨ entryOf ⟨_, lt⟩ (7 :: c.req.nat) = .assist := by
        unfold entryOf
        rw [if_neg (by simp), if_neg (by simp)]
        split
        · exact .inl rfl
        · exact .inr rfl
      cases G n with
      | none => exact ⟨fun _ => rfl, fun y => absurd rfl y⟩
      | some Q =>
        simp only [serveS, List.head?_cons, if_true, List.tail_cons]
        exact ⟨fun y => congrArg some (begin_nil en y), fun y => ⟨Q, _, rfl, en, y⟩⟩
    generalize serveS o (setup W hW) (sheetOf c ⟨0, []⟩) (G n) ⟨_, lt⟩ (7 :: c.req.nat) = r at g1 g2 g3 two
    obtain ⟨z, u, v⟩ := hand_gives (st := { st with
      side := upd st.side n y, queue := upd st.queue n [], flag := st.flag || false
      good := st.good.filter fun u => ¬ (u = n ∧ some 7 = some 7 ∧ r.1 = []) }) hS hO a3 g2 n
    refine ⟨_, (g1.bind (by exact v)).map _, ?_⟩
    refine ⟨by dsimp only; rw [a1]; rfl, a2, u, fun j => ?_⟩
    dsimp only [upd]
    split
    · next ej =>
      subst ej
      refine ⟨?_, .inl rfl, fun y _ => two.2 fun x => of_decide_eq_true (List.mem_filter.1 y).2 ⟨rfl, rfl, x⟩⟩
      by_cases x : r.1 = []
      · exact .inl (two.1 x ▸ g3)
      · exact .inr ⟨two.2 x, rfl⟩
    · exact ⟨(a4 j).1, (a4 j).2.1, fun y => (a4 j).2.2 (List.mem_filter.1 y).1⟩
  | next h =>
    obtain ⟨z, u, v⟩ := run_gives (hS.next O o hO _ _ _ a3 (head_lt h))
    obtain ⟨y, g1, g2⟩ := rings_none hS hO h (List.range N) ({ st with
        phaseCoord := z, told := [0, 0, 1], good := st.good.filter fun k => h.nat.headD 0 = 1 → st.queue k = []
        full := st.full + if ∀ k ∈ st.good.filter fun k => h.nat.headD 0 = 1 → st.queue k = [], st.queue k = [] then 1 else 0
        lates := st.lates + if h.nat.headD 0 = 1 then 1 else 0 } : Stage PartySlots) (fun n x => Nat.lt_of_lt_of_le (List.mem_range.1 x) hN) u
    refine ⟨_, (v.bind (by exact g2)).map _, ?_⟩
    exact ⟨a1, .inr rfl, g1, fun j => ⟨(a4 j).1, (a4 j).2.1, fun y => (a4 j).2.2 (List.mem_filter.1 y).1⟩⟩
theorem idle (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hO : Tied O o) (hs : ¬ ∃ s, c.Has s)
    (hG : ∀ n, Sat (Rep W (setup W hW) o) o (setup W hW) (G n) (c.partySlots w n)) (hf : w.flag = false) (B : Player PartySlots) :
    Always O (fun r => r.2.flag = false ∧ (r.2.told = [] ∧ r.2.lates = 0 ∨ r.2.told = [0, 0, 1]) ∧ Rep' o none r.2.phaseCoord ∧
      (∀ n ∈ r.2.good, 7 :: c.req.nat ∉ r.2.queue n → ∃ Q e, G n = some Q ∧ (e = .begin ∨ e = .assist) ∧ outOf (call o (setup W hW) Q e c.req.nat c.M.nat).1 ≠ []) ∧
      ∀ n Q, G n = some Q → Sat (Rep W (setup W hW) o) o (setup W hW) (some Q) (r.2.side n) ∨
        ∃ e, (e = .begin ∨ e = .assist) ∧ outOf (call o (setup W hW) Q e c.req.nat c.M.nat).1 ≠ []) (c.play code R W w B) := by
  unfold Docket.play Docket.stage Docket.opening
  obtain ⟨z, u, v⟩ := run_gives (s := (⟨(.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0), c.partySlots w,
    fun k => if k < min c.S.length 128 then [7 :: c.req.nat] else [], (List.range (min c.S.length 128)).filter (Honest W <| c.who ·),
    w.flag, [], 0, 0⟩ : Stage PartySlots))
    ((hS.open O o hO _ _ _ _ (st_isBytes_nat _) (st_isBytes_nat _) (st_isBytes_nat _) (encQ_lt _)).2 hs)
  refine Always.bind (Always.of_gives v (Always.mono (Always.via (I := Rest (Rep W (setup W hW) o) (Rep' o) o (setup W hW) c G)
    (fun st m a => ?_) B _ ⟨hf, .inl ⟨rfl, rfl⟩, u, fun n => ⟨.inl (hG n), ?_, fun x y => ?_⟩⟩)
    fun r ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, fun n m y => (a4 n).2.2 m ((a4 n).2.1.resolve_right fun e => y (e ▸ List.mem_cons_self)),
      fun n Q e => (a4 n).1.imp (e ▸ ·) fun ⟨⟨Q', x, y, b⟩, _⟩ => ?_⟩))
  · obtain ⟨r, g1, g2⟩ := rest_move hR hL hS hO (Nat.min_le_right ..) a m
    exact Always.of_gives g1 g2
  · dsimp only
    split
    · exact .inr rfl
    · exact .inl rfl
  · dsimp only at y
    rw [if_pos (List.mem_range.1 (List.mem_filter.1 x).1)] at y
    cases y
  · cases e.symm.trans y
    exact ⟨x, b⟩
theorem docket_budget (hR : Refines code room Rep) (hS : Serves R ask Rep') {B : Player PartySlots} {q n : Nat} (h1 : B.Budget Move.isXof q)
    (h2 : B.Budget Move.isCall n) : (c.play code R W w B).Budget (fun _ => 1) (q + 2 ^ 32 * (n + 1)) :=
  ((run_budget (hS.cost _ List.mem_cons_self) ..).bind fun _ => play_budget (fun p m => hS.cost p (List.mem_cons_of_mem _
    (List.mem_append_left [ask] m))) (serve_budget hR) (Nat.min_le_right ..) _ h1 h2 _).mono (by omega)
end Threshold.Moulin.Out
