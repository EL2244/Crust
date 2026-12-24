import Coordinator.WipeStmt
import Coordinator.WPhase
import Coordinator.WFree
import Coordinator.WTurn
import Coordinator.WRest
/-! The theorem on erasure in phases. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Threshold.JPf Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {W : Num → Com} {U : Setup} {Q : SP} {rid : Y} {pub sec inp msg priv coins a b : Vec}

/-- The entry that a call finds, if any. -/
theorem found (up : JPf.Up W U o Q rid pub sec) (bi : Bnd inp 256) : j_find.Does O [] [pub, inp] (fun r _ => r = 0) ∧
      (3 ≤ inp.size → phaseAt Q (rd inp 0) = none) ∨ ∃ φ t, 3 ≤ inp.size ∧ phaseAt Q (rd inp 0) = some (φ, t) ∧
      j_find.Does O [] [pub, inp] (fun r _ => r = t + 1) ∧ JPf.entry t = 18432 + 256 * rd pub (18560 + rd inp 0) ∧ rd pub (JPf.entry t + 3) = rd inp 0 := by
  obtain ⟨_, cs, k, -, -, -, sh, -⟩ := up.ready.batch
  have sp : 108800 ≤ pub.size ∧ Bnd pub 256 := ⟨up.st.base.size.1, up.st.base.bnd.1⟩
  have f := find_spec O sh up.st.sizes.1 sp up.st.four bi
  by_cases i3 : 3 ≤ inp.size
  case neg => rw [if_neg i3] at f; exact .inl ⟨f, fun c => absurd c i3⟩
  rw [if_pos i3] at f
  cases e : phaseAt Q (rd inp 0) with
  | none => rw [e] at f; exact .inl ⟨f, fun _ => rfl⟩
  | some x =>
    rw [e] at f
    have a := phaseAt_some e
    refine .inr ⟨x.1, x.2, i3, rfl, f, ?_, (sh.place up.st.sizes.1 sp a.1.1).2.2.2.2.set.2.1.trans a.2⟩
    rw [← a.2, sh.index.1 _ _ a.1.1, JPf.entry]; omega
theorem free_dead (T : Tied O o) (up : JPf.Up W U o Q rid pub sec) (bi : Bnd inp 256) (al : (call o U Q .free inp.toList msg.toList).2.1.dead = true) :
    j_free.Gives O [pub, sec, inp, msg, priv, coins] (Ends fun _ b _ => ∀ n, rd b n = 0) := by
  have d := up.live.alive.1
  have no : ¬ Q.dead = true := by rw [d]; nofun
  obtain ⟨_, cs, k, ec, -, -, sh, -⟩ := up.ready.batch
  unfold call at al
  dsimp only at al
  rw [if_neg no, getD_toList, getD_toList] at al
  cases hx : valsRead 10 (inp.toList.drop 3) with
  | none => rw [hx] at al; cases h : phaseAt Q (inp.toList.headD 255) <;> rw [h] at al <;> exact absurd al no
  | some x =>
  have i48 := valsRead_len hx
  rw [List.length_drop, length_toList', show lenP 10 = 45 from rfl] at i48
  rw [hx, show inp.toList.headD 255 = rd inp 0 from headD_drop (n := 0) (by omega)] at al
  rcases found O up bi with ⟨-, e⟩ | ⟨φ, t, -, e, f, -⟩
  · rw [e (by omega)] at al; exact absurd al no
  rw [e] at al
  dsimp only at al
  have b1 : rd inp 2 ≤ 1 := Classical.byContradiction fun c => by rw [if_neg c] at al; exact no al
  rw [if_pos b1] at al
  unfold Spec.free at al
  dsimp only at al
  have hφ := (phaseAt_some e).1
  refine free_core O T sh up.st.sizes (up.st.fctx up.live up.keyed up.ready) up.st.base.bnd.1 up.st.base.bnd.2 bi hφ
    (up.ready.held up.st.base.size.2 ec hφ).1 (by omega) f _ (fun g => ?_) fun y hy _ =>
    ⟨fun _ _ c _ => ?_, fun z hz _ _ _ => ⟨[[0]], _, _, _, rfl, hz⟩, fun _ _ _ _ c r3 ex _ _ _ => ?_⟩
  · have := g x hx b1
    rw [if_neg (Nat.not_le.2 this.1), if_pos this.2] at al; exact absurd al no
  · rw [if_pos c] at al; exact absurd al no
  · cases hx.symm.trans hy
    rw [if_neg (Nat.not_le.2 c), if_neg (not_not_intro r3), if_pos ex] at al; exact absurd al no
theorem zero_of {x l : Nat} (h : ∀ z, x ≤ 85672 + z → 85672 + z < x + l → rd b (85672 + z) = 0) (hx : 85672 ≤ x) : Zero b.toList x (x + l) := fun n c d => by
  have := h (n - 85672) (by omega) (by omega)
  rwa [show 85672 + (n - 85672) = n by omega, ← getD_toList] at this
theorem one_of {n : Nat} (h : rd a n = 1) : a.toList[n]? = some 1 := by
  rw [← getD_toList, List.getD_eq_getElem?_getD] at h
  cases e : a.toList[n]? <;> rw [e] at h
  · cases h
  · exact congrArg _ h
attribute [local irreducible] JCode.entry in
theorem ran {R} (e : Moulin.Entry) (h : (JCode.entry e).Gives O [pub, sec, inp, msg, #[], #[]] (Ends R)) :
    let l := marks O (JCode.entry e) [pub.toList, sec.toList, inp.toList, msg.toList, [], []]
    ∃ a b m, stored l = some (a.toList, b.toList) ∧ replies l = [(m, [])] ∧ R a b m := by
  obtain ⟨rv, a, b, m, g, r⟩ := Proc.Gives.marks (ins := [pub.toList, sec.toList, inp.toList, msg.toList, [], []]) (entry_fits ..) h
  exact ⟨a, b, m, g ▸ (trace_facts rv m []).2.2.2.2, g ▸ (trace_facts rv m []).2.2.1, r⟩
attribute [local irreducible] JCode.entry in
theorem _root_.Threshold.Moulin.Out.wipes : Wipes JCode.entry := by
  refine ⟨_, room_eq ▸ JPf.refines, fun W hW O o Q s inp msg T h h4 d bi bm => ⟨?_, entries T h h4 d bi bm⟩⟩
  generalize setup W hW = U at *
  obtain ⟨rid, up⟩ := up_of h h4 d
  obtain ⟨pub, sec, inp, msg, rfl, rfl, rfl⟩ : ∃ a b c d : Vec, s = (a.toList, b.toList) ∧ inp = c.toList ∧ msg = d.toList :=
    ⟨s.1.toArray, s.2.toArray, inp.toArray, msg.toArray, rfl, rfl, rfl⟩
  replace up : JPf.Up W U o Q rid pub sec := up
  replace bi : Bnd inp 256 := bndOf bi
  replace bm : Bnd msg 256 := bndOf bm
  have K : Q.hd.K = 32 := (up.st.base.adm.ok.K_ok up.st.batch.1).1
  obtain ⟨-, -, p1, p2, p3, -⟩ := batch_places up.st.base.adm.ok up.st.batch.1
  have x8 : 8 * xs (U.par Q.hd) = 80 := rfl
  rw [show (U.par Q.hd).K = 32 from K] at p1 p2
  rw [x8] at p3
  have i0 : inp.toList.headD 0 = rd inp 0 := by rw [← getD_toList]; cases inp.toList <;> rfl
  simp only [getD_toList, i0]
  generalize he : 18432 + 256 * rd pub (18560 + rd inp 0) = e
  have sp : ∀ {b : Vec}, rd pub (e + 3) = rd inp 0 → (∀ z, used3 (U.par Q.hd) pub e z → rd b (85672 + z) = 0) →
      Zero b.toList (1922472 + 80 * rd inp 0) (1922472 + 80 * rd inp 0 + 80) ∧ ∀ k, k < rd pub (e + 2) →
        Zero b.toList (1765032 + 1968 * rd pub (e + 28 + k)) (1765032 + 1968 * rd pub (e + 28 + k) + 1968) := fun c g =>
    ⟨zero_of (fun z _ _ => g z (.inr (by unfold inExt; rw [x8, c]; omega))) (by omega),
      fun k hk => zero_of (fun z _ _ => g z (.inl ⟨k, hk, by unfold inKit; omega⟩)) (by omega)⟩
  obtain ⟨⟨a1, b1, m1, s1, r1, g1, g1'⟩, a2, b2, m2, s2, -, g2, g2'⟩ := And.imp (ran O .phase) (ran O .free) (show
      (JCode.entry .phase).Gives O [pub, sec, inp, msg, #[], #[]] (Ends fun _ b m => Stay (U.par Q.hd) sec b ∧ (rd inp 1 = 2 → m = [] ∨
        rd pub (e + 3) = rd inp 0 ∧ ∀ z, used3 (U.par Q.hd) pub e z → rd b (85672 + z) = 0)) ∧
      (JCode.entry .free).Gives O [pub, sec, inp, msg, #[], #[]] (Ends fun a b m => Freed U Q pub sec e (rd inp 1) a b m ∧
        (a = pub ∧ b = sec ∨ rd pub (e + 3) = rd inp 0)) by
    unfold JCode.entry
    have I : Ends (fun a b m => Freed U Q pub sec e (rd inp 1) a b m ∧ (a = pub ∧ b = sec ∨ rd pub (e + 3) = rd inp 0))
      [.commit (pub.toList, sec.toList), .reply [] []] := ⟨[], _, _, _, rfl, ⟨fun _ _ => id, .inl ⟨rfl, rfl⟩⟩, .inl ⟨rfl, rfl⟩⟩
    have M : ∀ {p : Lang.Proc} {R R' : Vec → Vec → Bytes → Prop} {l}, p.Gives O l (Ends R) → (∀ a b m, R a b m → R' a b m) → p.Gives O l (Ends R') :=
      fun g k => wp_mono g (fun _ _ _ ⟨r, a, b, m, x, y⟩ => ⟨r, a, b, m, x, k _ _ _ y⟩) fun _ ⟨r, a, b, m, x, y⟩ => ⟨r, a, b, m, x, k _ _ _ y⟩
    rcases found O up bi with ⟨f, -⟩ | ⟨φ, t, i3, x, f, e1, e2⟩
    · exact ⟨phase_idle O f ⟨[], _, _, _, rfl, fun _ _ => id, fun _ => .inl rfl⟩, free_idle O f (.inl rfl) I⟩
    have y := phaseAt_some x
    rw [he] at e1
    subst e1
    refine ⟨M (phase0 O T up y.1 y.2 i3 bi f) fun _ _ _ g => ⟨g.1, fun c => (g.2 c).imp_right (⟨e2, ·⟩)⟩, ?_⟩
    by_cases c : inp.size = 48
    · exact M (free0 O T up bi y.1 c f) fun _ _ _ g => ⟨g, .inr e2⟩
    · exact free_idle O f (.inr c) I)
  have all : ∀ {b : Vec} {n}, (∀ n, rd b n = 0) → Zero b.toList 0 n := fun g n _ _ => getD_toList.trans (g n)
  refine ⟨fun a ha x hx z => ?_, fun c n => ?_, fun c => ?_, ?_, fun c a ha => ?_, fun a ha => ?_⟩
  rotate_right
  · have I : Ends (fun a b m => a = pub ∧ b = sec ∧ m = []) [.commit (pub.toList, sec.toList), .reply [] []] := ⟨[], _, _, _, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, _, u, v, rfl, rfl, rfl⟩ := ran O (inp := inp) (msg := msg) a (R := fun a b m => a = pub ∧ b = sec ∧ m = []) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> unfold JCode.entry
      · exact first_rests O up.st.four I
      · exact step_rests O up.st.four I
      · exact close_rests O up.st.four I
      · exact handed_rests O up.st.four I)
    exact ⟨by rw [u]; rfl, not_not_intro v⟩
  · obtain ⟨_, b, g, k⟩ : ∃ u b : Vec, stored (marks O (JCode.entry a) [pub.toList, sec.toList, inp.toList, msg.toList, [], []]) = some (u.toList, b.toList) ∧
        Stay (U.par Q.hd) sec b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact let ⟨_, _, _, u, _, v⟩ := ran O .begin (by unfold JCode.entry; exact begin0 O T up bi bm); ⟨_, _, u, v⟩
      · exact let ⟨_, _, _, u, _, v⟩ := ran O .assist (by unfold JCode.entry; exact assist0 O T up bi bm); ⟨_, _, u, v⟩
      · exact ⟨_, _, s1, g1⟩
      · exact ⟨_, _, s2, g2.1⟩
    rw [g]
    exact fun n u v => getD_toList.trans (k n (by omega) (getD_toList.symm.trans (z n u v)))
  · rw [s1]
    exact ((g1' c).resolve_left fun g => n (g ▸ r1)).elim sp
  · obtain ⟨_, _, _, u, -, v⟩ := ran O .free (by unfold JCode.entry; exact free_dead O T up bi c)
    rw [u]; exact all v
  · rw [s2]
    rcases g2' with ⟨rfl, rfl⟩ | e2
    · exact .inl rfl
    refine g2.2.imp (fun ⟨u, v⟩ => u ▸ v ▸ rfl) (Or.imp all fun ⟨u, v, y⟩ => ⟨one_of u, v.imp_left (sp e2), fun k hk => (y k hk).imp
      (fun g => ⟨zero_of (fun z _ _ => g z (.inl (by omega))) (by omega), zero_of (fun z _ _ => g z (.inr (by omega))) (by omega)⟩) fun g =>
        ⟨g.1, by have := g.2.1; omega, one_of (Nat.add_assoc .. ▸ g.2.2)⟩⟩)
  rcases found O up bi with ⟨f, -⟩ | ⟨φ, t, -, x, -⟩
  · have I : Ends (fun a b m => a = pub ∧ b = sec ∧ m = []) [.commit (pub.toList, sec.toList), .reply [] []] := ⟨[], _, _, _, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, _, u, v, rfl, rfl, rfl⟩ := ran O (msg := msg) a (R := fun a b m => a = pub ∧ b = sec ∧ m = []) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> unfold JCode.entry
      · exact phase_idle O f I
      · exact free_idle O f (.inl rfl) I)
    exact ⟨by rw [u]; rfl, not_not_intro v⟩
  · obtain ⟨-, _, _, -, -, -, sh, -⟩ := up.ready.batch
    have y := phaseAt_some x
    rw [← y.2, entry_at sh y.1.1, y.1.2] at c
    cases c
end Threshold.Moulin.Out.W
