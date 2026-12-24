import Honest.SSeal
/-! One round after the engine. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew} {m : Nat} {T : Place → Text}
/-- In the rounds after the engine the group speaks and hears. -/
theorem post_speaks (g : C.Good o U) (h1 : inner (U.par C.hd) + 1 ≤ m) (i : Place) :
    (Speaks (U.par C.hd) (m + 1) i ↔ i ∈ grp (U.par C.hd)) ∧ (Hears (U.par C.hd) (m + 1) i ↔ i ∈ grp (U.par C.hd)) := by
  have s : Speaks (U.par C.hd) (m + 1) i ↔ i ∈ grp (U.par C.hd) := by unfold Speaks; rw [if_neg (by omega)]
  refine ⟨s, ⟨fun x => s.1 x.1, fun x => ⟨s.2 x, fun z => ?_⟩⟩⟩
  unfold inner at h1
  rcases z with ⟨k, e, -⟩ | ⟨k, e, -⟩
  · rw [if_pos k] at h1; omega
  · rw [if_neg (by rw [k]; decide), (kind_bt g.sound.1.1 k).2.1] at h1; omega
theorem look_mem {l : List (Place × Bytes)} {j : Place} (h : j ∈ l.map (·.1)) : ∃ x ∈ l, l.lookup j = some x.2 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    by_cases e : j = a
    · exact ⟨(a, b), List.mem_cons_self, by simp [List.lookup, e]⟩
    · obtain ⟨x, hx, z⟩ := ih ((List.mem_cons.1 h).resolve_left e)
      exact ⟨x, List.mem_cons_of_mem _ hx, by rw [List.lookup_cons, show (j == a) = false from beq_false_of_ne e]; exact z⟩
theorem look_none {l : List (Place × Bytes)} {j : Place} (h : j ∉ l.map (·.1)) : l.lookup j = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, show (j == a) = false from beq_false_of_ne h.1]; exact ih h.2
theorem nil_len : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
/-- The parts of a reply after the engine fit a plan with these lengths. -/
theorem post_fits {G : List Place} {f : Nat} {x : Post × Nat × Nat} (mute : ∀ i, i ∉ G → T i = {}) (ft : ∀ i ∈ G, (postForm G x i).Fits (T i))
    {j : Place} (hj : j ∈ G) {sum : Bytes} (hs : Octs 48 sum) (rc : List Y) {pl : Plan}
    (h1 : pl.sum = if x.1 = .sum then x.2 else (0, 0)) (h2 : pl.roots = false) (h3 : pl.word = (0, 0))
    (h4 : ∀ i, pl.ent i = if x.1 = .echo ∧ i ∈ G then x.2 else (0, 0)) (h5 : ∀ i, pl.plain i = (0, 0) ∧ pl.kept i = (0, 0))
    (h6 : ∀ i, pl.sym i = if x.1 = .spread ∧ i ∈ G ∧ i ≠ j then (groups f x.2.1, groups f x.2.2) else (0, 0))
    (h7 : ∀ i, pl.tag i ↔ x.1 ≠ .sum ∧ i ∈ G ∧ i ≠ j) (h8 : pl.gS = 0 ∧ pl.gW = (0, 0) ∧ pl.key = 48 ∧ pl.rc = rc.length) :
    pl.Fits (⟨⟨postCom G x fun i => (T i).m, postPrv G f x (fun i => (T i).m) j⟩, fun i => (T i).tag j⟩, sum, rc) := by
  have ent : ∀ i ∈ G, x.1 ≠ .sum → (T i).m.ent.Len x.2 := fun i hi c => by
    have := (ft i hi).2.2.2.1; unfold postForm at this; rwa [if_neg c] at this
  refine ⟨?_, (fun z => by rw [h2] at z; cases z), by rw [h3]; rfl, rfl, fun i => ⟨?_, by rw [(h5 i).1]; exact nil_len,
    by rw [(h5 i).2]; exact nil_len, ?_, rfl, ?_⟩, h8.1.symm, by rw [h8.2.1]; exact nil_len, by rw [h8.2.2.1]; exact hs, h8.2.2.2.symm⟩
  · rw [h1]; show Vec.Len (if _ then _ else _) _
    split
    · exact ⟨by simp [sumV, tab], by simp [sumV, tab]⟩
    · exact nil_len
  · rw [h4]; show Vec.Len (if _ then _ else _) _
    split
    · next c => exact ent i c.2 (by rw [c.1]; decide)
    · exact nil_len
  · rw [h6]; show Vec.Len (if _ then _ else _) _
    split
    · next c =>
      have := ent i c.2.1 (by rw [c.1]; decide)
      exact ⟨by simp [syms, tab, this.1], by simp [syms, tab, this.2]⟩
    · exact nil_len
  · show if pl.tag i then Octs 32 ((T i).tag j) else (T i).tag j = []
    unfold Text.tag
    split
    · next c =>
      obtain ⟨c1, c2, c3⟩ := (h7 i).1 c
      obtain ⟨-, -, -, -, -, -, -, -, -, to, oc⟩ := ft i c2
      unfold postForm at to; rw [if_neg c1] at to
      obtain ⟨y, hy, e⟩ := look_mem (l := (T i).tags) (j := j) (by rw [to]; exact List.mem_filter.2 ⟨hj, decide_eq_true c3.symm⟩)
      rw [e]; exact oc y hy
    · next c =>
      by_cases hi : i ∈ G
      · obtain ⟨-, -, -, -, -, -, -, -, -, to, -⟩ := ft i hi
        rw [look_none]; · rfl
        rw [to]; unfold postForm
        split
        · exact List.not_mem_nil
        · next c1 => exact fun z => c ((h7 i).2 ⟨c1, hi, (of_decide_eq_true (List.mem_filter.1 z).2).symm⟩)
      · rw [mute i hi]; rfl
theorem groups_lt {f n : Nat} (hf : f ≤ 63) (hn : n ≤ 2 ^ 20) : groups f n < 2 ^ 21 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
theorem groups_zero (f : Nat) : groups f 0 = 0 := Nat.div_eq_of_lt (by omega)
/-- **A round after the engine.** With e = m − 1 − inner, and e further common parts at the process (any number in a resharing), the call is
reply on the true parts; the coordinator keeps cs and h. -/
theorem post_round (g : C.Good o U) (h1 : inner (U.par C.hd) + 1 ≤ m) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) {j : Place}
    (hj : j ∈ grp (U.par C.hd)) {cs : List Common} (hc : ((session o U C m).P j).cs = some cs)
    (hl : C.hd.kind = .reshare ∨ cs.length + 1 = m) :
    let R := U.par C.hd; let s := session o U C m; let s' := session o U C (m + 1); let y := C.got o U m T j
    let x := post R (m - 1 - inner R); let r := reply o U (s.P j) y.1 y.2.1 y.2.2
    s'.out j = r.1 ∧ s'.P j = r.2.1 ∧ s'.file j = r.2.2.or (s.file j) ∧ s'.rs = C.next o U m T ∧
    s'.rs.cs = s.rs.cs ∧ s'.rs.h = s.rs.h ∧ s'.rs.rid = s.rs.rid ∧
    y.1.x.com = postCom (grp R) x (fun i => (T i).m) ∧ y.1.x.prv = postPrv (grp R) (dg R) x (fun i => (T i).m) j ∧
    y.1.tags = fun i => (T i).tag j := by
  intro R s s' y x r
  have ok : R.Ok := g.sound.1.1
  have nr : ¬ m + 1 - 2 < inner R := by have : inner R + 1 ≤ m := h1; omega
  have ex : m + 1 - 2 - inner R = m - 1 - inner R := by omega
  have hr := ((post_speaks g h1 j).2).2 hj
  have c1 : y.1.x.com = postCom (grp R) x fun i => (T i).m := by
    show comOut .. = _
    unfold comOut comIn
    rw [if_neg fun z => nr z.1]; simp only []; rw [if_neg nr, ex]
  have c2 : y.1.x.prv = postPrv (grp R) (dg R) x (fun i => (T i).m) j := by
    show prvOf .. = _
    unfold prvOf; simp only []; rw [if_neg fun z => z hr, if_neg nr, ex]
  have c3 : y.1.tags = fun i => (T i).tag j := by
    funext i; show tagsOf .. = _
    unfold tagsOf; rw [if_pos hr]
  have ey : y = (⟨⟨postCom (grp R) x fun i => (T i).m, postPrv (grp R) (dg R) x (fun i => (T i).m) j⟩, fun i => (T i).tag j⟩,
      y.2.1, y.2.2) := by rw [← c1, ← c2, ← c3]
  have m6 : 6 ≤ m := by have : inner R + 1 ≤ m := h1; unfold inner at this; split at this <;> omega
  have so : Octs 48 y.2.1 := by have := sum_octs g hm h j; rwa [if_neg (by omega)] at this
  have st : PartySlot o U C (m + 1) s.rs.th j (s.P j) := (h.partySlot j hr.1).1
  have mute : ∀ i, i ∉ grp R → T i = {} := fun i hi => h.mute i fun z => hi ((post_speaks g h1 i).1.1 z)
  have ft : ∀ i ∈ grp R, (postForm (grp R) x i).Fits (T i) := fun i hi => by
    have := (h.partySlot i ((post_speaks g h1 i).1.2 hi)).2.2
    unfold formAt at this; rwa [if_neg nr, ex] at this
  have eG : ((s.P j).at U).G = grp R := by show (if (s.P j).hd.kind = _ then (U.par (s.P j).hd).N else (U.par (s.P j).hd).S) = _; rw [st.hd]; rfl
  have ef : ((s.P j).at U).f = dg R := by show (if (s.P j).hd.kind = _ then (U.par (s.P j).hd).f' else (U.par (s.P j).hd).f) = _; rw [st.hd]; rfl
  have rl : (listed U C.hd (m + 1)).length = y.2.2.length := (List.length_map _).symm
  have fe : ∀ len, x = (.echo, len) → (echoPlan U (s.P j) len 48 (listed U C.hd (m + 1)).length).Fits y := fun len e => by
    rw [ey]
    refine post_fits mute ft hj so _ (by rw [e]; rfl) rfl rfl (fun i => ?_) (fun _ => ⟨rfl, rfl⟩) (fun i => by rw [e]; rfl) (fun i => ?_) ⟨rfl, rfl, rfl, rl⟩
    · show on _ _ _ = _; rw [eG, e]; simp [on]
    · show _ ∈ _ ∧ _ ≠ _ ↔ _; rw [eG, e, st.me]; simp
  have fs : ∀ len, x = (.spread, len) →
      (spreadPlan U (s.P j) (groups (dg R) len.1, groups (dg R) len.2) 48 (listed U C.hd (m + 1)).length).Fits y := fun len e => by
    rw [ey]
    refine post_fits mute ft hj so _ (by rw [e]; rfl) rfl rfl (fun i => by rw [e]; rfl) (fun _ => ⟨rfl, rfl⟩) (fun i => ?_) (fun i => ?_) ⟨rfl, rfl, rfl, rl⟩
    · show on _ _ _ = _; rw [eG, e, st.me]; simp [on]
    · show _ ∈ _ ∧ _ ≠ _ ↔ _; rw [eG, e, st.me]; simp
  have key : ∃ pl, stepPlan U (s.P j) = some pl ∧ pl.roots = false ∧ Small pl ∧ pl.Fits y := by
    unfold stepPlan
    simp only [st.rid, show (s.P j).cs = some cs from hc, st.hd, st.round, ef]
    have hm' : m < rounds R := hm
    have h1' : inner R + 1 ≤ m := h1
    have f63 := ok.f_le
    unfold rounds at hm'; unfold inner at h1'
    cases k : C.hd.kind
    · have k' : R.kind = .keygen := k
      have hl' : cs.length + 1 = m := hl.resolve_left (by rw [k]; decide)
      have ei : inner R = 22 := by unfold inner; rw [if_neg (by rw [k']; decide), (kind_kg ok k').2.1]
      have ed : dg R = R.f := by unfold dg; rw [if_neg (by rw [k']; decide)]
      rw [k'] at hm'; simp only at hm'
      have h1'' : inner R + 1 ≤ m := h1
      have gl := groups_lt f63 (n := 1536) (by omega)
      refine ⟨_, rfl, ?_⟩
      have px : ∀ e, m = 23 + e → x = post R e := fun e he => by show post R _ = _; rw [ei]; congr 1; omega
      by_cases a : cs.length = 22
      · rw [if_pos a]
        have e : x = (.sum, 2865, 2865) := by rw [px 0 (by omega)]; unfold post; rw [k']; rfl
        refine ⟨rfl, by simp [Small], ?_⟩
        rw [ey]
        exact post_fits mute ft hj so _ (by rw [e]; rfl) rfl rfl (fun i => by rw [e]; rfl) (fun _ => ⟨rfl, rfl⟩) (fun i => by rw [e]; rfl)
          (fun i => by rw [e]; simp) ⟨rfl, rfl, rfl, rl⟩
      rw [if_neg a]
      by_cases b : cs.length = 23
      · rw [if_pos b]
        exact ⟨rfl, small_echo _ _ (by omega) _ _, fe _ (by rw [px 1 (by omega)]; unfold post; rw [k']; rfl)⟩
      rw [if_neg b]
      by_cases c : cs.length = 24
      · rw [if_pos c]
        have := fs (0, 1536) (by rw [px 2 (by omega)]; unfold post; rw [k']; rfl)
        rw [show groups (dg R) (0, 1536).1 = 0 from groups_zero _] at this
        exact ⟨rfl, small_spread _ _ (by rw [ed]; omega) _ _, this⟩
      rw [if_neg c]
      by_cases d : cs.length = 25
      · rw [if_pos d]
        exact ⟨rfl, small_echo _ _ (by rw [ed]; omega) _ _, fe _ (by rw [px 3 (by omega), ed]; unfold post; rw [k']; rfl)⟩
      rw [if_neg d]
      exact ⟨rfl, small_echo _ _ (by omega) _ _, fe _ (by rw [px 4 (by omega)]; unfold post; rw [k']; rfl)⟩
    · have k' : R.kind = .batch := k
      have hl' : cs.length + 1 = m := hl.resolve_left (by rw [k]; decide)
      obtain ⟨-, k10, k32⟩ := kind_bt ok k'
      have k10' : (U.par C.hd).k = 10 := k10
      have k32' : C.hd.K = 32 := k32
      have ei : inner R = 17 := by unfold inner; rw [if_neg (by rw [k']; decide), k10]
      have ed : dg R = R.f := by unfold dg; rw [if_neg (by rw [k']; decide)]
      rw [k'] at hm'; simp only at hm'
      have h1'' : inner R + 1 ≤ m := h1
      have g1 := groups_lt f63 (n := 2816) (by omega)
      have g2 := groups_lt f63 (n := 1536 * 32) (by omega)
      have px : ∀ e, m = 18 + e → x = post R e := fun e he => by show post R _ = _; rw [ei]; congr 1; omega
      simp only [k10']
      by_cases a : cs.length = 10 + 7
      · rw [if_pos a]
        exact ⟨_, rfl, rfl, small_spread _ _ (by rw [ed, k32']; omega) _ _, fs (2816, 1536 * C.hd.K) (by rw [px 0 (by omega)]; unfold post; rw [k']; rfl)⟩
      · rw [if_neg a, if_pos (by omega)]
        exact ⟨_, rfl, rfl, small_echo _ _ (by rw [ed, k32']; omega) _ _, fe _ (by rw [px 1 (by omega), ed]; unfold post; rw [k']; rfl)⟩
    · have k' : R.kind = .reshare := k
      exact ⟨_, rfl, rfl, small_echo _ _ (by omega) _ _, fe _ (by
        show post R _ = _; unfold post; rw [k'])⟩
  obtain ⟨pl, p1, p2, p3, p4⟩ := key
  obtain ⟨a1, a2, a3⟩ := next_at g hm h hr p1 (by rw [p2]; exact (decide_eq_false fun z => by omega).symm) p3 p4
  have nx := next_rs g hm h
  refine ⟨a1, a2, a3, nx, ?_, ?_, ?_, c1, c2, c3⟩
  · show (session o U C (m + 1)).rs.cs = _
    rw [nx]; show (if _ then _ else _) = _; rw [if_neg nr]
  · show (session o U C (m + 1)).rs.h = _
    rw [nx]; show histOf .. = _; unfold histOf; rw [if_neg nr]
  · show (session o U C (m + 1)).rs.rid = _
    rw [nx]; rfl
end
end Threshold.Moulin.Hon
