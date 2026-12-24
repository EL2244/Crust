import Coordinator.FMarkB
import Coordinator.JWalk
import Coordinator.JIdle
import Moulin.JReal
/-! A report names false lengths and entries off the lists. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
variable {R : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {O : Oracle} {o : Ops} {c : Docket} {s : Sheet}
  {x : Stage Unit × Log × Log}

def Twin (R' : Option (Sheet × PhaseCoord) → Store → Prop) (s : Sheet) (st : Stage Unit) (t : Pit) : Prop :=
  R' (some (s, t.D)) st.phaseCoord ∧ st.told = t.told ∧ ∀ k, st.queue k = t.queue (s.at k)
theorem mk_fold {σ ι : Type} {f : σ → ι → Orc σ} {I : σ → Prop} (h : ∀ x m, I x → ∃ y, Gives O (f x m) y ∧ I y) :
    ∀ (l : List ι) x, I x → ∃ y, Gives O (l.foldlM f x) y ∧ I y
  | [], x, a => ⟨x, rfl, a⟩
  | m :: l, x, a => let ⟨y, g, b⟩ := h x m a; let ⟨z, g', d⟩ := mk_fold h l y b; ⟨z, g.bind g', d⟩
attribute [local irreducible] dial take next report
variable (hS : Serves R ask Rep') (hO : Tied O o)
include hS hO
theorem mk_rings (F : Called c s) (h : Octets) : ∀ (l : List Nat) st t, (∀ n ∈ l, n < s.S.length) → Twin (Rep' o) s st t →
    ∃ st', Gives O (l.foldlM (ringS R h) st) st' ∧ Twin (Rep' o) s st' (l.foldl (ringT s h) t)
  | [], st, _, _, a => ⟨st, rfl, a⟩
  | n :: l, st, t, hl, a => by
    have lt := hl n List.mem_cons_self
    have le := F.len
    obtain ⟨z, u, v⟩ := run_gives (hS.call O o hO _ _ n (h.nat.getD (n + 1) 0) a.1 (by omega) (octet_lt ..) fun y e => by cases e; exact lt)
    have g : Gives O (ringS R h st n) _ := v.map _
    obtain ⟨st', g1, g2⟩ := mk_rings F h l _ (ringT s h t n) (fun m x => hl m (List.mem_cons_of_mem _ x))
      (show Twin (Rep' o) s { st with
        phaseCoord := z, queue := upd st.queue n (st.queue n ++ [(dial s t.D (s.at n) (h.nat.getD (n + 1) 0)).2].filter (· ≠ []))
        flag := st.flag || (dial s t.D (s.at n) (h.nat.getD (n + 1) 0)).2.head? = some 7 } _ from
        ⟨u, a.2.1, fun k => F.upd (p := Eq) lt (by rw [a.2.2 n]) (a.2.2 k)⟩)
    exact ⟨st', g.bind g1, g2⟩
theorem mk_step (F : Called c s) (hs : SOk s) (U : Setup) (m : Option Nat × Octets) (a : ∃ t, Twin (Rep' o) s x.1 t ∧ Notes o s t x.2.1 x.2.2) :
    ∃ y, Gives O (noted R s.S.length x m) y ∧ ∃ t, Twin (Rep' o) s y.1 t ∧ Notes o s t y.2.1 y.2.2 := by
  obtain ⟨t, a, b⟩ := a
  obtain ⟨_ | n, h⟩ := m
  · obtain ⟨z, u, v⟩ := run_gives (hS.next O o hO _ _ _ a.1 (head_lt h))
    simp only [Option.map_some, Option.elim_some] at u v
    obtain ⟨s0, g1, g2⟩ := mk_rings hS hO F h (List.range s.S.length) { x.1 with
          phaseCoord := z, told := report s (next o s t.D (h.nat.headD 0 = 1)), good := x.1.good.filter fun k => h.nat.headD 0 = 1 → x.1.queue k = []
          full := x.1.full + if ∀ k ∈ x.1.good.filter fun k => h.nat.headD 0 = 1 → x.1.queue k = [], x.1.queue k = [] then 1 else 0
          lates := x.1.lates + if h.nat.headD 0 = 1 then 1 else 0 }
        { t with D := next o s t.D (h.nat.headD 0 = 1), told := report s (next o s t.D (h.nat.headD 0 = 1))
                 full := t.full + if ∀ i ∈ s.S, t.queue i = [] then 1 else 0, lates := t.lates + if h.nat.headD 0 = 1 then 1 else 0
                 kept := t.kept && ((∀ i ∈ s.S, t.queue i = []) ∨ h.nat.headD 0 ≠ 1) } (fun _ => List.mem_range.1) ⟨u, rfl, a.2.2⟩
    refine ⟨_, ((v.bind g1).map _).map _, t.move o U s (fun _ => False) s.S (.next h), g2, ?_⟩
    dsimp only
    rw [a.2.1]
    exact notes_wave hs b h
  simp only [noted, move, Option.elim_some]
  by_cases e : n < s.S.length
  · obtain ⟨z, u, v⟩ := hand_gives hS hO a.1 (st_isBytes_nat h) n
    rw [Nat.mod_eq_of_lt (show n < 256 by have := F.len; omega)] at u
    rw [if_pos ⟨e, id⟩, a.2.2 n]
    refine ⟨_, (v.map _).map _, _, ?_, notes_take hs U b e (st_isBytes_nat h)⟩
    exact ⟨u, a.2.1, fun k => F.upd (p := Eq) e rfl (a.2.2 k)⟩
  · have q : x.1.queue n = [] := (a.2.2 n).trans (b.form.off _ (F.out n (by omega)))
    rw [if_neg fun z => e z.1, q]
    refine ⟨_, rfl, t, ⟨a.1, a.2.1, fun k => ?_⟩, b⟩
    dsimp only
    rw [← q, upd_self]
    exact a.2.2 k
theorem mk_idle {w : Nat} (hw : w ≤ 128) (m : Option Nat × Octets) (a : Rep' o none x.1.phaseCoord ∧ x.1.told ∈ [[], [0, 0, 1]]) :
    ∃ y, Gives O (noted R w x m) y ∧ Rep' o none y.1.phaseCoord ∧ y.1.told ∈ [[], [0, 0, 1]] := by
  obtain ⟨_ | n, h⟩ := m
  · obtain ⟨z, u, v⟩ := run_gives (hS.next O o hO _ _ _ a.1 (head_lt h))
    obtain ⟨y, g1, g2⟩ := rings_none hS hO h (List.range w) { x.1 with
          phaseCoord := z, told := [0, 0, 1], good := x.1.good.filter fun k => h.nat.headD 0 = 1 → x.1.queue k = []
          full := x.1.full + if ∀ k ∈ x.1.good.filter fun k => h.nat.headD 0 = 1 → x.1.queue k = [], x.1.queue k = [] then 1 else 0
          lates := x.1.lates + if h.nat.headD 0 = 1 then 1 else 0 } (fun _ z => Nat.lt_of_lt_of_le (List.mem_range.1 z) hw) u
    refine ⟨_, ((v.bind (by exact g2)).map _).map _, ?_⟩
    exact ⟨g1, List.mem_cons_of_mem _ List.mem_cons_self⟩
  simp only [noted, move, Option.elim_some]
  split
  · obtain ⟨z, u, v⟩ := hand_gives hS hO a.1 (st_isBytes_nat h) n
    exact ⟨_, (v.map _).map _, u, a.2⟩
  · exact ⟨_, rfl, a⟩
omit hO in
theorem marks_of : Marks R := by
  intro O c l w n f
  have hO := tied_all O
  have op := hS.open O _ hO _ _ _ _ (st_isBytes_nat c.req) (st_isBytes_nat c.M) (st_isBytes_nat c.seen) (encQ_lt (tab 3840 c.yp))
  generalize hz : (⟨(.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0), (), fun k => if k < w then [7 :: c.req.nat] else [], [], false, [], 0, 0⟩ :
    Stage Unit) = st
  have dk : st.phaseCoord = (.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0) ∧ st.told = [] ∧ ∀ k, st.queue k = if k < w then [7 :: c.req.nat] else [] := by
    rw [← hz]; exact ⟨rfl, rfl, fun _ => rfl⟩
  rw [← dk.1] at op
  by_cases hs : ∃ s, c.Has s
  case neg =>
    obtain ⟨z, u, v⟩ := run_gives (op.2 hs)
    obtain ⟨y, g1, -, g2⟩ := mk_fold (fun x => mk_idle (x := x) hS hO (Nat.min_le_right c.S.length 128)) l ({ st with phaseCoord := z }, [], [])
      ⟨u, by show st.told ∈ _; rw [dk.2.1]; exact List.mem_cons_self⟩
    exact ⟨y, v.bind g1, fun ln => absurd g2 ln⟩
  obtain ⟨s, hs⟩ := hs
  replace hs := has_sheet hs rfl
  have F := fits_of hs
  have ef : (sheetOf c s.k).f = f ∧ (sheetOf c s.k).n = n := ⟨rfl, rfl⟩
  generalize sheetOf c s.k = s at hs F ef
  have ok := sok_of hs
  have ew : w = s.S.length := F.len
  clear_value w n f
  obtain ⟨rfl, rfl⟩ := ef
  subst ew
  obtain ⟨z, u, v⟩ := run_gives (op.1 s hs)
  obtain ⟨y, g1, t, a, b⟩ := mk_fold (fun x => mk_step (x := x) hS hO F ok (setupOf fun _ => ⟨2, 1, 3, 3, []⟩)) l ({ st with phaseCoord := z }, [], [])
    ⟨.start s fun _ => none, ⟨u, dk.2.1, fun k => (dk.2.2 k).trans (by
      show _ = if s.at k ∈ s.S then [7 :: (s.ms ++ s.I.flatMap (le 2))] else []
      split
      · next y => rw [if_pos (F.pos k y).2.1, ← hs.req.2.1]
      · next y => rw [if_neg (F.out k (by omega))])⟩, notes_start⟩
  refine ⟨y, v.bind g1, fun ln => ?_⟩
  obtain ⟨N, e, G, p, q⟩ := b.told.resolve_left fun e => ln (by rw [a.2.1, e]; exact List.mem_cons_self)
  refine ⟨by rw [a.2.1, e]; exact report_len .., G, p, fun y m nm => ?_⟩
  obtain ⟨lt, q⟩ := q y m
  rw [Stage.Names, a.2.1, e, (report_at (Nat.lt_of_lt_of_le lt ok.f.2.2.2)).1, if_pos lt] at nm
  have lo := ok.low _ (F.pos _ lt).2.1
  rw [Stage.Late, a.2.1, e, (report_at (Nat.lt_of_lt_of_le lt ok.f.2.2.2)).2.1, if_pos lt,
    List.headD_eq_head?_getD, report_head.1, (F.pos _ lt).1, show (nat ((s.at y.1).val + 1) : FP) = ptP (s.at y.1) by
    unfold ptP placePt; rw [Nat.mod_eq_of_lt lo]]
  replace q := q (Bool.eq_false_iff.2 fun z : (N.partySlot _).named = true => nm (by rw [z]; nofun))
  dsimp only at q ⊢
  split
  · next v => rw [if_pos v] at q; exact fun u => by rw [show (N.partySlot _).late = true from q u]; nofun
  · next v => rw [if_neg v] at q; exact q
end Threshold.Moulin.Out.F
