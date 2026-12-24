import Coordinator.JServe
/-! One move of the stage follows the specification. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R : Coordinator} {ask : Lang.Proc}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops} {c : Docket}
  {s : Sheet} {k : Key}

/-- The positions of c are the places of s. -/
structure Called (c : Docket) (s : Sheet) : Prop where
  len : min c.S.length 128 = s.S.length
  pos : ∀ n, n < s.S.length → (c.who n).2 = (s.at n).val ∧ s.at n ∈ s.S ∧ s.S.idxOf (s.at n) = n
  out : ∀ n, s.S.length ≤ n → s.at n ∉ s.S
  eq : s.M = c.M.nat ∧ s.I = c.I
abbrev Call (s : Sheet) (a : Bytes) : Prop := IsBytes a ∧ (a.head? = some 7 ∨ a.take 2 ∈ [[8, phNo s.I], [11, phNo s.I]])
theorem Called.inj (h : Called c s) {n m : Nat} (l : n < s.S.length) : s.at m = s.at n ↔ m = n := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  by_cases k : m < s.S.length
  · rw [← (h.pos m k).2.2, e, (h.pos n l).2.2]
  · exact absurd (e ▸ (h.pos n l).2.1) (h.out m (by omega))
theorem Called.upd (h : Called c s) {β γ : Type} {p : β → γ → Prop} {f : Nat → β} {g : Place → γ} {n m : Nat} (l : n < s.S.length) {x y} (a : p x y)
    (b : p (f m) (g (s.at m))) : p (upd f n x m) (upd g (s.at n) y (s.at m)) := by
  unfold E2E.upd
  by_cases e : m = n
  · rw [if_pos e, if_pos ((h.inj l).2 e)]; exact a
  · rw [if_neg e, if_neg fun z => e ((h.inj l).1 z)]; exact b
theorem queue_upd (h : Called c s) {q : Nat → List Bytes} {q' : Place → List Bytes} {n : Nat} (l : n < s.S.length) {v : List Bytes}
    (a : (∀ k, q k = q' (s.at k)) ∧ ∀ i, (i ∉ s.S → q' i = []) ∧ ∀ a ∈ q' i, Call s a) (b : ∀ x ∈ v, Call s x) :
    (∀ k, upd q n v k = upd q' (s.at n) v (s.at k)) ∧ ∀ i, (i ∉ s.S → upd q' (s.at n) v i = []) ∧ ∀ a ∈ upd q' (s.at n) v i, Call s a := by
  refine ⟨fun k => h.upd (p := Eq) l rfl (a.1 k), fun i => ?_⟩
  unfold E2E.upd
  split
  · next e => exact ⟨fun z => absurd (e ▸ (h.pos n l).2.1) z, b⟩
  · exact a.2 i
theorem dial_form (D : PhaseCoord) (i : Place) (lk : Nat) : (dial s D i lk).2 = [] ∨
    ∃ r, (dial s D i lk).2 = 8 :: phNo s.I :: r ∨ (dial s D i lk).2 = 11 :: phNo s.I :: r := by
  unfold dial
  dsimp only
  split
  all_goals first | exact .inl rfl | exact .inr ⟨_, .inl rfl⟩ | exact .inr ⟨_, .inr rfl⟩
theorem hand_gives {τ : Type} (hS : Serves R ask Rep') (hO : Tied O o) {st : Stage τ} {x} (h : Rep' o x st.phaseCoord) {a : Bytes} (ha : IsBytes a) (n : Nat) :
    ∃ z, Rep' o (x.map fun x => (x.1, take o x.1 x.2 (x.1.at (n % 256)) a)) z ∧
      Gives O ((st.run R.take a [n % 256]).map (·.2)) { st with phaseCoord := z } :=
  let ⟨z, u, v⟩ := run_gives (hS.take O o hO x _ a _ h ha (Nat.mod_lt _ (by decide))); ⟨z, u, v.map _⟩
theorem octet_lt (h : Octets) (n : Nat) : h.nat.getD n 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : h.nat[n]? with
  | none => decide
  | some x => exact st_isBytes_nat h x (List.mem_of_getElem? e)
theorem head_lt (h : Octets) : h.nat.headD 0 < 256 := by
  have := octet_lt h 0
  cases e : h.nat <;> simp_all
noncomputable def ringS {τ : Type} (R : Coordinator) (h : Octets) (s : Stage τ) (k : Nat) : Orc (Stage τ) :=
  (s.run R.call [k, h.nat.getD (k + 1) 0] []).map fun c =>
    { c.2 with queue := upd s.queue k (s.queue k ++ [c.1].filter (· ≠ [])), flag := c.2.flag || c.1.head? = some 7 }
noncomputable def ringT (s : Sheet) (h : Octets) (t : Pit) (k : Nat) : Pit := let c := dial s t.D (s.at k) (h.nat.getD (k + 1) 0)
  { t with D := c.1, queue := upd t.queue (s.at k) (t.queue (s.at k) ++ [c.2].filter (· ≠ [])) }
attribute [local irreducible] dial take next report serveS
theorem rings (hS : Serves R ask Rep') (hO : Tied O o) (F : Called c s) {Rp U} (h : Octets) : ∀ (l : List Nat) st t, (∀ n ∈ l, n < s.S.length) →
    Link Rp (Rep' o) o U s st t → ∃ st', Gives O (l.foldlM (ringS R h) st) st' ∧ st'.good = st.good ∧ Link Rp (Rep' o) o U s st' (l.foldl (ringT s h) t)
  | [], st, _, _, a => ⟨st, rfl, rfl, a⟩
  | n :: l, st, t, hl, a => by
    have lt := hl n List.mem_cons_self
    have le := F.len
    obtain ⟨z, u, v⟩ := run_gives (hS.call O o hO _ _ n (h.nat.getD (n + 1) 0) a.phaseCoord (by omega) (octet_lt ..) fun y e => by cases e; exact lt)
    have by' := hS.bytes o _ _ a.phaseCoord _ (F.pos n lt).2.1 (h.nat.getD (n + 1) 0)
    have fm := dial_form (s := s) t.D (s.at n) (h.nat.getD (n + 1) 0)
    simp only [Option.map_some, Option.elim_some] at u v by'
    have b : Link Rp (Rep' o) o U s { st with
        phaseCoord := z, queue := upd st.queue n (st.queue n ++ [(dial s t.D (s.at n) (h.nat.getD (n + 1) 0)).2].filter (· ≠ []))
        flag := st.flag || (dial s t.D (s.at n) (h.nat.getD (n + 1) 0)).2.head? = some 7 } (ringT s h t n) := by
      refine ⟨u, ⟨a.same.1, a.same.2.1, a.same.2.2.1, a.same.2.2.2.1, ?_⟩, ?_, a.side⟩
      · dsimp only
        rw [a.same.2.2.2.2]
        rcases fm with e | ⟨r, e | e⟩ <;> rw [e] <;> rfl
      · dsimp only [ringT]
        rw [a.queue.1 n]
        refine queue_upd F lt a.queue fun x hx => (List.mem_append.1 hx).elim ((a.queue.2 _).2 x) fun hx => ?_
        obtain ⟨m, ne⟩ := List.mem_filter.1 hx
        rw [List.mem_singleton.1 m] at ne ⊢
        refine ⟨by', .inr ?_⟩
        rcases fm with e | ⟨r, e | e⟩
        · exact absurd e (of_decide_eq_true ne)
        · rw [e]; exact List.mem_cons_self
        · rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨st', g1, g2, g3⟩ := rings hS hO F h l _ _ (fun m x => hl m (List.mem_cons_of_mem _ x)) b
    exact ⟨st', Gives.bind (T := ringS R h st n) (v.map _) g1, g2, g3⟩
theorem one_move (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hO : Tied O o) (F : Called c s) {st t} (X : List Place)
    (a : Link (Rep W (setup W hW) o) (Rep' o) o (setup W hW) s st t) (m : Move) :
    ∃ r, Gives O (move R (c.serve (fun _ => codeMachine code)) s.S.length (fun k => Honest W (c.who k)) st m) r ∧ r.2.good.Sublist st.good ∧
      (X ⊆ r.2.good.map s.at → Link (Rep W (setup W hW) o) (Rep' o) o (setup W hW) s r.2 (t.move o (setup W hW) s (c.hon W) X m)) := by
  have le := F.len
  have hon : ∀ n, n < s.S.length → (Honest W (c.who n) ↔ c.hon W (s.at n)) := fun n l => by
    unfold Docket.hon; rw [← (F.pos n l).1]; exact Iff.rfl
  have lt : ∀ n, st.queue n ≠ [] → n < s.S.length := fun n e => Classical.byContradiction fun z =>
    e ((a.queue.1 n).trans ((a.queue.2 _).1 (F.out n (by omega))))
  have tl : ∀ n, ∀ x ∈ (t.queue (s.at n)).tail, Call s x := fun n x y => (a.queue.2 _).2 x (List.mem_of_mem_tail y)
  cases m with
  | xof p => exact ⟨_, rfl, .refl _, fun _ => a⟩
  | drop n => exact ⟨_, rfl, List.filter_sublist, fun _ => ⟨a.phaseCoord, a.same, a.queue, a.side⟩⟩
  | hand n x =>
    simp only [move, Pit.move]
    by_cases e : n < s.S.length ∧ ¬ Honest W (c.who n)
    · obtain ⟨z, u, v⟩ := hand_gives hS hO a.phaseCoord (st_isBytes_nat x) n
      rw [Nat.mod_eq_of_lt (show n < 256 by omega)] at u
      rw [if_pos e, if_pos ⟨e.1, (not_congr (hon n e.1)).1 e.2⟩]
      exact ⟨_, v.map _, .refl _, fun _ => ⟨u, a.same, a.queue, a.side⟩⟩
    · rw [if_neg e, if_neg fun z => e ⟨z.1, (not_congr (hon n z.1)).2 z.2⟩]
      exact ⟨_, rfl, .refl _, fun _ => a⟩
  | skip n =>
    simp only [move, Pit.move]
    by_cases e : st.queue n ≠ []
    · have l := lt n e
      obtain ⟨z, u, v⟩ := hand_gives (st := { st with queue := upd st.queue n (st.queue n).tail, good := st.good.filter (· ≠ n) })
        hS hO a.phaseCoord Hon.Cf.nil n
      rw [Nat.mod_eq_of_lt (show n < 256 by omega)] at u
      rw [if_pos e]
      refine ⟨_, v.map _, List.filter_sublist, fun sub => ?_⟩
      rw [if_pos ⟨a.queue.1 n ▸ e, fun y => by
        obtain ⟨j, j1, j2⟩ := List.mem_map.1 (sub y)
        exact of_decide_eq_true (List.mem_filter.1 j1).2 ((F.inj l).1 j2)⟩]
      exact ⟨u, a.same, by dsimp only; rw [a.queue.1 n]; exact queue_upd F l a.queue (tl n), a.side⟩
    · rw [if_neg e, if_neg fun z => e (a.queue.1 n ▸ z.1)]
      exact ⟨_, rfl, .refl _, fun _ => a⟩
  | take n =>
    simp only [move, Pit.move]
    rw [← a.queue.1 n]
    cases e : (st.queue n).head? with
    | none => exact ⟨_, rfl, .refl _, fun _ => a⟩
    | some x =>
      have mx : x ∈ st.queue n := List.mem_of_mem_head? e
      have l := lt n (List.ne_nil_of_mem mx)
      dsimp only
      by_cases h : Honest W (c.who n)
      case neg =>
        rw [if_neg h, if_neg ((not_congr (hon n l)).1 h)]
        exact ⟨_, rfl, .refl _, fun _ => a⟩
      have cx := (a.queue.2 _).2 x (a.queue.1 n ▸ mx)
      obtain ⟨y, g1, g2, g3⟩ := serve_gives hR hL hO (a.side n l) (F.pos n l).1 F.eq.1 cx.1 (F.eq.2 ▸ cx.2)
      generalize serveS o (setup W hW) s (t.P (s.at n)) (s.at n) x = r at g1 g2 g3
      obtain ⟨z, u, v⟩ := hand_gives (st := { st with
        side := upd st.side n y, queue := upd st.queue n (st.queue n).tail, flag := st.flag || false
        good := st.good.filter fun u => ¬ (u = n ∧ x.head? = some 7 ∧ r.1 = []) }) hS hO a.phaseCoord g2 n
      rw [Nat.mod_eq_of_lt (show n < 256 by omega)] at u
      rw [if_pos h, if_pos ((hon n l).1 h)]
      refine ⟨_, (g1.bind (by exact v)).map _, ?_⟩
      refine ⟨List.filter_sublist, fun sub => ⟨u, ⟨a.same.1, a.same.2.1, a.same.2.2.1, ?_, ?_⟩, ?_, fun j jl => ?_⟩⟩
      · dsimp only
        rw [a.same.2.2.2.1, Bool.true_and]
        refine decide_eq_true fun y => ?_
        obtain ⟨j, j1, j2⟩ := List.mem_map.1 (sub y.1)
        exact of_decide_eq_true (List.mem_filter.1 j1).2 ⟨(F.inj l).1 j2, y.2⟩
      · dsimp only
        rw [a.same.2.2.2.2]; rfl
      · dsimp only
        rw [a.queue.1 n]; exact queue_upd F l a.queue (tl n)
      · exact F.upd (p := fun y x => Sat (Rep W (setup W hW) o) o (setup W hW) x y) l g3 (a.side j jl)
  | next h =>
    obtain ⟨z, u, v⟩ := run_gives (hS.next O o hO _ _ _ a.phaseCoord (head_lt h))
    simp only [Option.map_some, Option.elim_some] at u v
    have key : ∀ X : List Place, X ⊆ (st.good.filter fun k => h.nat.headD 0 = 1 → st.queue k = []).map s.at → _ := fun X sub =>
      rings hS hO F h (List.range s.S.length) { st with
          phaseCoord := z, told := report s (next o s t.D (h.nat.headD 0 = 1)), good := st.good.filter fun k => h.nat.headD 0 = 1 → st.queue k = []
          full := st.full + if ∀ k ∈ st.good.filter fun k => h.nat.headD 0 = 1 → st.queue k = [], st.queue k = [] then 1 else 0
          lates := st.lates + if h.nat.headD 0 = 1 then 1 else 0 }
        { t with D := next o s t.D (h.nat.headD 0 = 1), told := report s (next o s t.D (h.nat.headD 0 = 1))
                 full := t.full + if ∀ i ∈ X, t.queue i = [] then 1 else 0, lates := t.lates + if h.nat.headD 0 = 1 then 1 else 0
                 kept := t.kept && ((∀ i ∈ X, t.queue i = []) ∨ h.nat.headD 0 ≠ 1) }
        (fun _ => List.mem_range.1) ⟨u, ⟨rfl, by
          have := a.same.2.1
          dsimp only
          split
          · next y =>
            rw [if_pos fun i hi => by obtain ⟨j, j1, rfl⟩ := List.mem_map.1 (sub hi); rw [← a.queue.1]; exact y j j1]
            omega
          · omega, by dsimp only; rw [a.same.2.2.1], by
          dsimp only
          rw [a.same.2.2.2.1, Bool.true_and]
          refine decide_eq_true (Classical.or_iff_not_imp_right.2 fun y i hi => ?_)
          obtain ⟨j, j1, rfl⟩ := List.mem_map.1 (sub hi)
          rw [← a.queue.1]
          exact of_decide_eq_true (List.mem_filter.1 j1).2 (Classical.not_not.1 y), a.same.2.2.2.2⟩, a.queue, a.side⟩
    obtain ⟨s0, g1, g2, -⟩ := key [] nofun
    refine ⟨((none, s0), s0), (v.bind g1).map _, g2 ▸ List.filter_sublist, fun sub => ?_⟩
    obtain ⟨s1, k1, -, k3⟩ := key X (by rw [show ((none, s0), s0).2.good = _ from g2] at sub; exact sub)
    rw [← g1.unique k1] at k3
    exact k3
end Threshold.Moulin.Out
