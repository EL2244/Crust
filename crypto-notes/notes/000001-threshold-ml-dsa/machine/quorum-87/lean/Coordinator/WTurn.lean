import Coordinator.WipeStmt
import Coordinator.TakeEnd
import Coordinator.JStand
/-! The entries of phases under the calls. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JPf Classical
variable {o : Ops} {W : Num → Com} {U : Setup} {Q : SP} {rid : Y} {pub sec : Vec} {V : List Nat} {φ : RPhase} {t : Nat}

theorem entry_at (sh : Shown U Q V pub) (h : Q.phases[t]? = some φ) : entryOn (pub.toList, sec.toList) (phNo φ.I) =
    if φ.over then none else some (φ.r, φ.I, nonces φ.I, kitsOf V φ.I) := by
  obtain ⟨a, ⟨b1, -, b3, b4, b5⟩, c⟩ := sh.phases.2 t φ h
  obtain ⟨s1, s2, -⟩ := sh.apart.shape φ (List.mem_of_getElem? h)
  have n := shape_small s1
  have l1 : (φ.I.flatMap (Moulin.le 2)).length = 2 * (nonces φ.I).length + 2 := by
    rw [show (φ.I.flatMap (Moulin.le 2)).length = 2 * φ.I.length from length_flat fun a _ => length_le 2 a, nonces, List.length_map, List.length_dropLast]
    have := s1.2.1; omega
  have l2 : (kitsOf V φ.I).length = (nonces φ.I).length := by rw [kitsOf, List.length_take, List.length_drop]; omega
  have c3 := b3.2
  have c5 := b5.2
  rw [l1] at c3
  rw [l2] at c5
  unfold entryOn
  simp only [getD_toList]
  rw [sh.index.1 t φ h, show 18432 + 256 * (t + 1) = JPf.entry t by unfold JPf.entry; omega, a, b1, c3, b4.2, c5, (Hon.codesOf_enc n.1).1]
  cases e : φ.over
  · rw [(c e).1]; rfl
  · rfl
theorem entry_of (sh : Shown U Q V pub) {q : Nat} {x} (hq : q < 24) (h : entryOn (pub.toList, sec.toList) q = some x) :
    ∃ (t : Nat) (φ : RPhase), Q.phases[t]? = some φ ∧ phNo φ.I = q ∧ φ.over = false ∧ x = (φ.r, φ.I, nonces φ.I, kitsOf V φ.I) := by
  rcases sh.index.2 q hq with z | ⟨φ, m, rfl⟩
  · unfold entryOn at h
    simp only [getD_toList] at h
    rw [if_pos (.inl z)] at h; cases h
  obtain ⟨t, a⟩ := List.getElem?_of_mem m
  rw [entry_at sh a] at h
  cases e : φ.over <;> rw [e] at h <;> cases h
  exact ⟨t, φ, a, rfl, e, rfl⟩
/-- Each open phase after the call was open before, and reaches turn 3 under X only; or N holds of its items. Phases close under C only. -/
def Turns (Q : SP) (C X : Nat → Prop) (N : List Nat → Prop) (r : Res) : Prop := r.2.1.cs = Q.cs ∧ (∀ (t : Nat) ψ, r.2.1.phases[t]? = some ψ → ψ.over = false →
  N ψ.I ∧ outOf r.1 ≠ [] ∨ ∃ φ, Q.phases[t]? = some φ ∧ φ.I = ψ.I ∧ φ.over = false ∧ (ψ.r = 3 → φ.r = 3 ∨ X (phNo φ.I) ∧ outOf r.1 ≠ [])) ∧
  ∀ (t : Nat) φ, Q.phases[t]? = some φ → φ.over = false → C (phNo φ.I) ∨ ∃ ψ, r.2.1.phases[t]? = some ψ ∧ φ.I = ψ.I ∧ ψ.over = false
variable {C X : Nat → Prop} {N : List Nat → Prop}
theorem turns_same {r : Res} (c : r.2.1.cs = Q.cs) (h : r.2.1.phases = Q.phases) : Turns Q C X N r :=
  ⟨c, fun _ ψ e v => .inr ⟨ψ, h ▸ e, rfl, v, .inl⟩, fun _ ψ e v => .inr ⟨ψ, h ▸ e, rfl, v⟩⟩
theorem turns_set {r : Res} {ψ : RPhase} (hφ : Q.phases[t]? = some φ ∧ φ.over = false) (c : r.2.1.cs = Q.cs) (h : r.2.1.phases = Q.phases.set t ψ)
    (i : φ.I = ψ.I) (k : ψ.r = 3 → φ.r = 3 ∨ X (phNo φ.I) ∧ outOf r.1 ≠ []) (n : C (phNo φ.I) ∨ ψ.over = false) : Turns Q C X N r := by
  refine ⟨c, fun u y e v => .inr ?_, fun u y e v => ?_⟩
  · rw [h, List.getElem?_set] at e
    split at e
    · next z =>
      subst z
      split at e <;> cases e
      exact ⟨φ, hφ.1, i, hφ.2, k⟩
    · exact ⟨y, e, rfl, v, .inl⟩
  rw [h]
  by_cases z : t = u
  · subst z
    cases hφ.1.symm.trans e
    exact n.imp_right fun n => ⟨ψ, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, i, n⟩
  · exact .inr ⟨y, (List.getElem?_set_ne z).trans e, rfl, v⟩
theorem begin_new {cs k own ms I M} (h : outOf (begin o U Q cs k own ms I M).1 ≠ []) : let P := (begin o U Q cs k own ms I M).2.1
    P.cs = Q.cs ∧ P.dead = Q.dead ∧ ∃ ψ, P.phases = Q.phases ++ [ψ] ∧ ψ.I = I ∧ ψ.r = 1 ∧ ψ.over = false := by
  have c := begin_out.1 h
  unfold Spec.begin
  rw [if_neg (not_not_intro c)]
  exact ⟨rfl, rfl, _, rfl, rfl, rfl, rfl⟩
theorem turns_begin {cs k own ms I M} (n : N I) : Turns Q C X N (begin o U Q cs k own ms I M) := by
  by_cases h : outOf (begin o U Q cs k own ms I M).1 ≠ []
  · obtain ⟨a, -, ψ, b, c, -⟩ := begin_new h
    refine ⟨a, fun u y e v => ?_, fun u y e v => .inr ⟨y, b ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, rfl, v⟩⟩
    rw [b, List.getElem?_append] at e
    split at e
    · exact .inr ⟨y, e, rfl, v, .inl⟩
    · exact .inl ⟨List.mem_singleton.1 (List.mem_of_getElem? e) ▸ c ▸ n, h⟩
  · unfold Spec.begin
    rw [if_pos fun c => h (begin_out.2 c)]
    exact turns_same rfl rfl
theorem row_out (E a b s I L x) : outOf (.msg { ent := form E a b (.row s I L) } [] x) ≠ [] := by
  intro e
  have := congrArg List.length e
  simp only [outOf, encM, body, form, partOf, partAt, List.length_append, length_encP, lenP, List.length_cons, List.length_nil] at this
  omega
theorem turns_steps {cs k r b} (hφ : Q.phases[t]? = some φ ∧ φ.over = false) (x : r = 2 → X (phNo φ.I)) : Turns Q C X N (steps o U Q rid cs k φ t r b) := by
  have s : Turns Q C X N (still Q) := turns_same rfl rfl
  unfold steps
  refine iteInduction (motive := Turns Q C X N) (fun _ => iteInduction (motive := Turns Q C X N)
    (fun _ => iteInduction (motive := Turns Q C X N) (fun _ => s) fun _ => turns_same rfl rfl) fun _ => s) fun _ =>
    iteInduction (motive := Turns Q C X N) (fun _ => ?_) fun _ => iteInduction (motive := Turns Q C X N) (fun _ => s) fun c => ?_
  · split
    · exact iteInduction (motive := Turns Q C X N) (fun _ => s) fun _ => turns_same rfl rfl
    · exact s
  split
  case h_2 => exact s
  unfold Spec.online
  refine iteInduction (motive := Turns Q C X N) (fun _ => iteInduction (motive := Turns Q C X N) (fun _ => s) fun _ => ?_) fun _ =>
    iteInduction (motive := Turns Q C X N) (fun e => iteInduction (motive := Turns Q C X N) (fun _ => s) fun _ =>
      turns_set hφ rfl rfl rfl (fun _ => .inr ⟨x (Classical.byContradiction fun z => c (.inl (e ▸ z))), row_out _ _ _ _ _ _ _⟩) (.inr hφ.2)) fun _ => s
  split
  · exact turns_same rfl rfl
  · exact turns_set hφ rfl rfl rfl nofun (.inr hφ.2)
theorem turns_call {a : Moulin.Entry} (ha : a ∈ online) (inp msg : Bytes) : Turns Q (fun q => a = .free ∧ q = inp.headD 255)
    (fun q => a = .phase ∧ q = inp.headD 0 ∧ inp.getD 1 0 = 2) (fun I => a ∈ [Entry.begin, .assist] ∧ I = codesOf (inp.drop 32)) (call o U Q a inp msg) := by
  simp only [online, List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold Spec.call
  refine iteInduction (motive := Turns Q _ _ _) (fun _ => turns_same rfl rfl) fun _ => ?_
  rcases ha with rfl | rfl | rfl | rfl <;> dsimp only <;> split
  · exact iteInduction (motive := Turns Q _ _ _) (fun _ => turns_begin ⟨by simp, rfl⟩) fun _ => turns_same rfl rfl
  · exact turns_same rfl rfl
  · exact iteInduction (motive := Turns Q _ _ _) (fun _ => turns_begin ⟨by simp, rfl⟩) fun _ => turns_same rfl rfl
  · exact turns_same rfl rfl
  · next e =>
    refine turns_steps (phaseAt_some e).1 fun z => ⟨rfl, ?_⟩
    rw [(phaseAt_some e).2]
    clear e
    rcases inp with _ | ⟨_, _ | _⟩
    · exact absurd z (by decide)
    · exact absurd (show 255 = 2 from z) (by decide)
    · exact ⟨rfl, z⟩
  · exact turns_same rfl rfl
  · next e _ =>
    have y := (phaseAt_some e).1
    refine iteInduction (motive := Turns Q _ _ _) (fun _ => ?_) fun _ => turns_same rfl rfl
    unfold Spec.free
    exact iteInduction (motive := Turns Q _ _ _) (fun _ => turns_set y rfl rfl rfl .inl (.inl ⟨rfl, (phaseAt_some e).2⟩)) fun _ => iteInduction (motive := Turns Q _ _ _)
      (fun _ => turns_same rfl rfl) fun _ => iteInduction (motive := Turns Q _ _ _)
      (fun _ => turns_set y rfl rfl rfl .inl (.inl ⟨rfl, (phaseAt_some e).2⟩)) fun _ => turns_same rfl rfl
  · exact turns_same rfl rfl
theorem free_said {inp msg : Bytes} : let r := call o U Q .free inp msg; outOf r.1 ≠ [] → r.2.1.dead = false →
    ∃ (t : Nat) (ψ : RPhase), r.2.1.phases[t]? = some ψ ∧ ψ.over = true ∧ phNo ψ.I = inp.headD 255 := by
  let m := fun r : Res => outOf r.1 ≠ [] → r.2.1.dead = false → ∃ (t : Nat) (ψ : RPhase), r.2.1.phases[t]? = some ψ ∧ ψ.over = true ∧ phNo ψ.I = inp.headD 255
  unfold Spec.call
  refine iteInduction (motive := m) (fun _ n => absurd rfl n) fun _ => ?_
  dsimp only
  split
  case h_2 => exact fun n => absurd rfl n
  next e _ =>
  refine iteInduction (motive := m) (fun _ => ?_) fun _ n => absurd rfl n
  unfold Spec.free
  exact iteInduction (motive := m) (fun _ n => absurd rfl n) fun _ => iteInduction (motive := m) (fun _ n => absurd rfl n) fun _ =>
    iteInduction (motive := m) (fun _ _ _ => ⟨_, _, List.getElem?_set_self (List.getElem?_eq_some_iff.1 (phaseAt_some e).1.1).1, rfl,
      (phaseAt_some e).2⟩) fun _ _ d => nomatch d
theorem free_ends {inp msg : Bytes} (d : Q.dead = false) : let r := call o U Q .free inp msg; r.2.1.phases = Q.phases ∨ r.2.1.dead = false ∧
    ∃ (t : Nat) (φ : RPhase), Q.phases[t]? = some φ ∧ φ.over = false ∧ r.2.1.phases[t]? = some { φ with over := true } := by
  let m := fun r : Res => r.2.1.phases = Q.phases ∨ r.2.1.dead = false ∧
    ∃ (t : Nat) (φ : RPhase), Q.phases[t]? = some φ ∧ φ.over = false ∧ r.2.1.phases[t]? = some { φ with over := true }
  unfold Spec.call
  refine iteInduction (motive := m) (fun _ => .inl rfl) fun _ => ?_
  dsimp only
  split
  case h_2 => exact .inl rfl
  next e _ =>
  have y := (phaseAt_some e).1
  have l := (List.getElem?_eq_some_iff.1 y.1).1
  refine iteInduction (motive := m) (fun _ => ?_) fun _ => .inl rfl
  unfold Spec.free
  exact iteInduction (motive := m) (fun _ => .inr ⟨d, _, _, y.1, y.2, List.getElem?_set_self l⟩) fun _ => iteInduction (motive := m) (fun _ => .inl rfl)
    fun _ => iteInduction (motive := m) (fun _ => .inr ⟨d, _, _, y.1, y.2, List.getElem?_set_self l⟩) fun _ => .inl rfl
theorem head_low {l : Bytes} {q : Nat} (h : q < 32) (e : q = l.headD 255) : q = l.headD 0 := by
  cases l
  · exact absurd (e ▸ h) (by decide)
  · exact e
attribute [local irreducible] JCode.entry in
theorem entries {h O} {s : Store} {inp msg : Bytes} (T : Tied O o) (r : JPf.Rep eng W (setup W h) o (some Q) s) (h4 : s.1.head? = some 4)
    (d : Q.dead = false) (bi : IsBytes inp) (bm : IsBytes msg) :
    let run := fun a => marks O (JCode.entry a) [s.1, s.2, inp, msg, [], []]; let I := codesOf (inp.drop 32)
    ((stored (run .free)).getD s = s → (call o (setup W h) Q .free inp msg).2.1.phases = Q.phases) ∧
    (∀ a ∈ [Entry.begin, .assist], replies (run a) ≠ [([], [])] →
      entryOn ((stored (run a)).getD s) (phNo I) = some (1, I, nonces I, cut s.1 (18464 + 3 * phNo I) (nonces I).length)) ∧
    ∀ a ∈ online, (call o (setup W h) Q a inp msg).2.1.dead = false → ((stored (run a)).getD s).1.head? = some 4 ∧
      (a = .free → replies (run a) ≠ [([], [])] → entryOn ((stored (run .free)).getD s) (inp.headD 0) = none) ∧ ∀ q, q < 24 →
      (entryOn ((stored (run a)).getD s) q = none → entryOn s q = none ∨ a = .free ∧ q = inp.headD 0) ∧
      ∀ r v, entryOn ((stored (run a)).getD s) q = some (r, v) →
      a ∈ [Entry.begin, .assist] ∧ replies (run a) ≠ [([], [])] ∧ q = phNo I ∨ ∃ r', entryOn s q = some (r', v) ∧
        (r = 3 → r' = 3 ∨ a = .phase ∧ q = inp.headD 0 ∧ inp.getD 1 0 = 2 ∧ replies (run a) ≠ [([], [])]) := by
  intro run I
  obtain ⟨rid, up⟩ := up_of r h4 d
  obtain ⟨-, cs, k, ec, -, ek, sh, -⟩ := up.ready.batch
  have main : ∀ a ∈ online, replies (run a) = [(outOf (call o (setup W h) Q a inp msg).1, [])] ∧ ((call o (setup W h) Q a inp msg).2.1.dead = false →
      Shown (setup W h) (call o (setup W h) Q a inp msg).2.1 (((setup W h).par Q.hd).valid cs) ((stored (run a)).getD s).1.toArray) := fun a ha => by
    have ac := (JPf.refines.call W h O o T a (by
      simp only [online, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp) inp msg s bi bm).2 Q r
    have oc := online_call (o := o) up.st.base.adm.ok ha inp msg
    have rp := ac.reply
    rw [oc.1] at rp
    refine ⟨rp, fun al => ?_⟩
    obtain ⟨_, u⟩ := up_of ac.next (laid.stays _ _ _ _ T a ha inp msg Q s bi bm r h4 al) al
    obtain ⟨-, cs', _, e, -, -, y, -⟩ := u.ready.batch
    rw [(turns_call ha inp msg).1, ec] at e
    cases e
    rwa [oc.2.1] at y
  refine ⟨fun z => (free_ends d).resolve_right fun ⟨al, t, φ, a1, a2, a3⟩ => ?_, fun a ha n => ?_, fun a ha al => ⟨laid.stays _ _ _ _ T a ha inp msg Q s bi bm r h4 al, fun f n => ?_,
    fun q hq => ⟨fun e => ?_, fun x v e => ?_⟩⟩⟩
  · have y := (main .free (by simp [online])).2 al
    rw [z] at y
    have k := ((sh.phases.2 t φ a1).over.symm.trans (y.phases.2 t _ a3).over)
    rw [a2] at k
    cases k
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain ⟨m1, m2⟩ := main a (by rcases ha with rfl | rfl <;> simp [online])
    have ce : call o (setup W h) Q a inp msg = if inp.length % 2 = 0 ∧ msg ≠ [] then
        begin o (setup W h) Q cs k (a = .begin) (inp.take 32) I msg else still Q := by
      rcases ha with rfl | rfl <;> (unfold call; dsimp only; rw [if_neg (by rw [d]; nofun), up.keyed.rid_eq.1, ec, ek])
    rw [ce] at m1 m2
    split at m1
    case isFalse => exact absurd m1 n
    next z =>
    rw [if_pos z] at m2
    obtain ⟨-, b2, ψ, b3, b4, b5, b6⟩ := begin_new (mt (fun z => m1.trans (congrArg (fun v => [(v, [])]) z)) n)
    have y := m2 (b2.trans d)
    have at' := b3 ▸ List.getElem?_concat_length (l := Q.phases) (a := ψ)
    obtain ⟨s1, s2, -⟩ := y.apart.shape ψ (List.mem_of_getElem? at')
    have := (shape_small s1).2.2.2
    have k := entry_at (sec := ((stored (run a)).getD s).2.toArray) y at'
    rw [b6, b5, kitsOf, ← cut_in sh.valid.1.2 (by omega), b4] at k
    exact k
  · subst f
    obtain ⟨m1, m2⟩ := main _ ha
    obtain ⟨t, ψ, a1, a2, a3⟩ := free_said (mt (fun z => m1.trans (congrArg (fun v => [(v, [])]) z)) n) al
    have k := entry_at (sec := ((stored (run .free)).getD s).2.toArray) (m2 al) a1
    rw [a2, head_low ((m2 al).apart.shape ψ (List.mem_of_getElem? a1)).1.2.2.2.2.1 a3] at k
    exact k
  · cases z : entryOn s q with
    | none => exact .inl rfl
    | some x =>
      obtain ⟨t, φ, a1, rfl, a3, -⟩ := entry_of (sec := s.2.toArray) sh hq z
      refine .inr (((turns_call (o := o) (U := setup W h) ha inp msg).2.2 t φ a1 a3).elim (fun y => ⟨y.1, head_low (by omega) y.2⟩) fun ⟨ψ, b1, b2, b3⟩ => ?_)
      have k := entry_at (sec := ((stored (run a)).getD s).2.toArray) ((main a ha).2 al) b1
      rw [b3, ← b2] at k
      cases e.symm.trans k
  obtain ⟨m1, m2⟩ := main a ha
  have sd : outOf (call o (setup W h) Q a inp msg).1 ≠ [] → replies (run a) ≠ [([], [])] := fun n z => n (by rw [m1] at z; injection z with z; exact congrArg Prod.fst z)
  obtain ⟨t, ψ, a1, rfl, a3, a4⟩ := entry_of (sec := ((stored (run a)).getD s).2.toArray) (m2 al) hq e
  cases a4
  refine ((turns_call ha inp msg).2.1 t ψ a1 a3).imp (fun z => ⟨z.1.1, sd z.2, congrArg phNo z.1.2⟩) fun ⟨φ, c1, c2, c3, c4⟩ => ⟨φ.r, ?_, fun z => ?_⟩
  · have k := entry_at (sec := s.2.toArray) sh c1
    rw [c3, c2] at k
    exact k
  · exact (c4 z).imp_right fun y => ⟨y.1.1, c2 ▸ y.1.2.1, y.1.2.2, sd y.2⟩
end Threshold.Moulin.Out.W
