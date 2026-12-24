import Refine.Yedoma.Proof.Script.ReturnsShift
/-! # The late Fetch, Mark and the loops over the living attempts return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {st : Stage} {R : Marks} {a part : ℕ} {y : Replies}
attribute [-simp] List.getElem!_eq_getElem?_getD

theorem late_runs (B : Begins E) (h : Inv s n st R) (ha : a < s.tries.length) (hl : s.tries[a]!.alive) (hp : part < 3) {r e d}
    (hR : R a part = some (r, e, d)) (hr : 3 ≤ r) (fl : s.p.flat) (he : e + 1 ≤ s.done) (hd : d ≤ s.done) (hc : n.calls + 30 < 2 ^ 16)
    {s0 : Script} (e0 : s0.p = s.p ∧ s0.done = s.done) :
    Runs E s n (do
      Script.on (Build.named a part)
      (List.range s0.p.slots).forM fun r => do
        Script.on (Build.turnTo r)
        let w ← Script.on (Build.lateKeep (← entry (← places a part).early r) s0.done)
        edit a part fun x => { x with fetched := x.fetched ++ [w] })
      fun _ s' n' => After 30 s n st (R.set a part (some (r, s.done, s.done))) s' n' := by
  have z : Laid n s.p s.tries[a]!.facts part s.tries[a]!.parts[part]! r e d := h.laid a ha hl part hp _ hR
  have hs := h.slots
  have l16 := h.sizes.2.1
  have lt := late_of h.toBasis
  have dn := h.valid.2.2
  obtain ⟨z1, z2⟩ := z.fetch (by omega)
  obtain ⟨y1, y2⟩ := z.early (by omega) fl
  have sm := z.small
  simp only [e0.1, e0.2]
  refine ((h.drop a part).tick (by omega) (B.named n a part (by unfold lanes; omega) (by omega))).bind ?_
  rintro _ s1 n1 ⟨a1, t1⟩
  refine (Runs.forM (fun i s2 n2 => After (1 + 2 * i) s n st (R.set a part none) s2 n2 ∧ ∃ l : List Wire, l.length = i ∧
    s2.tries[a]!.parts[part]! = { s.tries[a]!.parts[part]! with fetched := s.tries[a]!.parts[part]!.fetched ++ l })
    ⟨a1, [], rfl, by rw [t1]; simp⟩ ?_).mono ?_
  · rintro i hi s2 n2 ⟨a2, l, f1, f2⟩
    simp only [List.length_range, List.getElem_range] at hi ⊢
    have fr := a2.2.1
    have c2 := a2.2.2.calls
    refine (a2.1.tick (by omega) (B.turnTo n2 i (by rw [a2.1.net.2.1, fr.fixed.1]; exact hi))).bind ?_
    rintro _ s3 n3 ⟨a3, t3⟩
    have c3 := a3.2.2.calls
    have a3' := a2.trans a3
    have ha3 : a < s3.tries.length := a3'.2.1.len ▸ ha
    refine Runs.places ha3 ((a3.1.tries a ha3).2.1 ▸ hp) (Runs.entry (by rw [t3, f2]; exact y1 ▸ hi) ?_)
    rw [t3, f2]
    have m : s.tries[a]!.parts[part]!.fetch[i]! ∈ s.tries[a]!.parts[part]!.fetch[i]? := by rw [getElem!_pos _ i (by omega)]; simp
    obtain ⟨u, w, su, sw, ez⟩ := z2 i _ m
    obtain ⟨j, hj, ej⟩ := y2 i s.tries[a]!.parts[part]!.early[i]! (by rw [getElem!_pos _ i (by omega)]; simp) _ m
    refine (Runs.on (B.lateKeep n3 _ _ _ _ j s.done (a3'.2.2.early ej) (by omega)) (room_of (by omega)) (by
      have := shape_sizes hp
      have := cols_bounds h.valid.1 s.tries[a]!.facts hp hi
      have := price_small (o := 1) (r := (partShape part).rows) (c := (s.tries[a]!.facts.heldIn s.p part i).length) (k := 2 ^ (partShape part).inner) (by omega)
      rw [ez]; dsimp only; omega)).bind ?_
    rintro v _ n7 ⟨⟨q, rfl⟩, k7⟩
    obtain ⟨g7, l7, _⟩ := grown_adds k7
    have rd : n3.ready [u, w] ≤ e := Net.ready_le.2 (by simpa using ⟨(a3'.2.2.short su le_rfl).has.2.2, (a3'.2.2.short sw le_rfl).has.2.2⟩)
    have d3 := a3'.2.1.fixed.2.2.2.2.2
    have a7 := a3.1.grown (q := q) g7 (by have := a3.1.net.2.2.1; simp only [ez, plain] at l7 hj; omega)
    refine (a7.1.edit ha3 hp (by simp [Marks.set]) (by simp [t3, f2, f1] at sm ⊢; omega) (.inl rfl)).mono ?_
    rintro _ s8 _ ⟨rfl, a8, e8⟩
    exact ⟨((a3'.trans a7).trans a8).mono (by omega), l ++ [v], by simp [f1], by rw [e8, t3, f2]; simp⟩
  · rintro _ s2 n2 ⟨a2, l, f1, f2⟩
    simp only [List.length_range] at a2 f1
    have fr := a2.2.1
    have z' := z.grown a2.2.2 (show e ≤ s.done by omega) hd
    have i2 := a2.1.put (a := a) (part := part) (z := some (r, s.done, s.done)) (by
      rintro _ ⟨⟩
      rw [fr.fixed.1, (fr.tries a).1, f2]
      exact ⟨⟨by simp at sm ⊢; omega, sm.2⟩, by simp; omega, z'.fetch, by simp; omega, z'.early, z'.shift, z'.mark⟩)
    rw [Marks.set_set] at i2
    exact After.mono ⟨i2, a2.2⟩ (by omega)

omit X in
theorem shifted_runs {p : Profile} {x : Facts} {l : List Public} {d} (hy : Reduced y) (S : y.Stand n d) (hp : part < 3) (hv : p.Valid)
    (h : ∀ i, ∀ u ∈ l[i]?, Stands n u .Short (x.heldIn p part i).length d) (len : l.length = p.slots) :
    ∃ v ∈ shifted y p x part l, Residues 1021 (partShape part).slots v := by
  have key : ∀ (k : ℕ) (m : List Public) (v : List ℕ), (∀ i, ∀ u ∈ m[i]?, Stands n u .Short (x.heldIn p part (k + i)).length d) → k + m.length = p.slots →
      Residues 1021 (partShape part).slots v → ∃ w ∈ (m.zipIdx k).foldlM (init := v) fun (v : List ℕ) (z : Public × ℕ) => match z with
        | (u, r) => (do
          let l ← y.residues 1021 u
          let held := x.heldIn p part r
          if held.length ≤ l.length then pure ((held.zip l).foldl (fun (v : List ℕ) (e : ℕ × ℕ) => v.set e.1 e.2) v) else none : Option _),
        Residues 1021 (partShape part).slots w := by
    intro k m
    induction m generalizing k with
    | nil => exact fun v _ _ hv => ⟨v, rfl, hv⟩
    | cons u m ih =>
      intro v h len hv'
      obtain ⟨z, e, r1, r2, r3, r4⟩ := h 0 u rfl
      have cb := cols_bounds hv x hp (r := k) (by simp at len; omega)
      obtain ⟨w, hw, lw⟩ := (S u z e r3 r4 (by rw [r2]; unfold lanes; simp; omega)).2 (.inr r1)
      rw [r1] at hw
      have set : ∀ (t : List (ℕ × ℕ)) (v : List ℕ), (∀ e ∈ t, e.2 < 1021) → Residues 1021 (partShape part).slots v →
          Residues 1021 (partShape part).slots (t.foldl (fun v e => v.set e.1 e.2) v) := by
        intro t
        induction t with
        | nil => exact fun _ _ h => h
        | cons e t ih => exact fun v h1 h2 => ih _ (fun x m => h1 x (.tail _ m)) ⟨by simp [h2.1], fun x m =>
            (List.mem_or_eq_of_mem_set m).elim (h2.2 x) (· ▸ h1 e (.head _))⟩
      obtain ⟨w', e', r'⟩ := ih (k + 1) _ (fun i u m => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) u m) (by simp at len ⊢; omega)
        (set ((x.heldIn p part k).zip w) v (fun e m => hy _ _ _ hw _ (List.of_mem_zip m).2) hv')
      refine ⟨w', ?_, r'⟩
      simp only [List.zipIdx_cons, List.foldlM_cons, show y.residues 1021 u = some w from hw, Option.bind_eq_bind, Option.bind_some]
      rw [if_pos (by simpa [lw] using r2.ge)]
      exact e'
  exact key 0 l (.replicate (partShape part).slots 0) (by simpa using h) (by simpa using len) ⟨by simp, by simp⟩

/-- The other parts stay as they are. -/
def Others (a part : ℕ) (s s' : Script) : Prop := ∀ b q : ℕ, ¬ (b = a ∧ q = part) → s'.tries[b]!.parts[q]! = s.tries[b]!.parts[q]!
theorem Runs.and {α} {x : Grows α} {P} {Q : α → Script → Prop} (h : Runs E s n x P) (k : ∀ a s', x s = some (a, s') → Q a s') :
    Runs E s n x fun a s' n' => P a s' n' ∧ Q a s' := fun e => by
  obtain ⟨a, s', n', h1, h2, h3⟩ := h e
  exact ⟨a, s', n', h1, h2, h3, k a s' h1⟩
theorem edit_others {f r} (h : edit a part f s = some (r, s')) : Others a part s s' := by
  simp only [Script.edit, Script.places, Script.attempt, run_bind, run_entry, run_need, setTry] at h
  obtain ⟨_, _, ⟨_, _, e0, ha, e1⟩, _, _, ⟨_, _, ⟨_, _, e2, _, e3⟩, hp, e4⟩, _, _, ⟨_, e5⟩, e6⟩ := h
  cases e0; cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
  intro b q c
  simp only [get_after_set ha]
  split
  · subst b; simp only [get_after_set hp, getElem!_pos s.tries a ha]; rw [if_neg fun e => c ⟨rfl, e⟩]
  · rfl

theorem mark_runs (B : Begins E) (h : Inv s n st R) (ha : a < s.tries.length) (hl : s.tries[a]!.alive) (hp : part < 3) {e d}
    (hR : R a part = some (2, e, d)) (he : e ≤ s.done)
    (hv : ∃ v ∈ shifted y s.p s.tries[a]!.facts part s.tries[a]!.parts[part]!.shift, Residues 1021 (partShape part).slots v)
    (hc : n.calls + 10 < 2 ^ 16) : Runs E s n (mark y a part) fun _ s' n' =>
      After 10 s n st (R.set a part (some (3, e, s.done))) s' n' ∧ s'.wants ≠ [] ∧ Others a part s s' := by
  have z : Laid n s.p s.tries[a]!.facts part s.tries[a]!.parts[part]! 2 e d := h.laid a ha hl part hp _ hR
  have sz := shape_sizes hp
  have l16 := h.sizes.2.1
  have lt := late_of h.toBasis
  have dn := h.valid.2.2
  have hs := h.slots
  obtain ⟨t1, t2, _⟩ := h.tries a ha
  obtain ⟨v, hv, rv⟩ := hv
  have sm := z.small
  have z1 := (z.fetch (by omega)).1
  unfold Script.mark
  refine Runs.get (Runs.attempt ha (Runs.places ha (t2 ▸ hp) (Runs.reply hv ?_)))
  refine (((h.drop a part).edit ha hp (by simp [Marks.set]) (by simp only; omega) (.inr rv)).and fun _ _ => edit_others).bind ?_
  rintro _ s1 n1 ⟨⟨en, a1, e1⟩, o1⟩
  subst n1
  refine (a1.1.tick (by omega) (B.named n a 6 (by unfold lanes; omega) (by omega))).bind ?_
  rintro _ s2 n2 ⟨a2, u2⟩
  have c2 := a2.2.2.calls
  have a2' := a1.trans a2
  refine Runs.entry (t1.2.1 ▸ hp) ((a2.1.tick (by omega) (B.turnTo n2 _ (by
    rw [a2.1.net.2.1, a2'.2.1.fixed.1, getElem!_pos _ part (t1.2.1 ▸ hp)]; exact t1.2.2.2.1 _ (List.getElem_mem _)))).bind ?_)
  rintro _ s3 n3 ⟨a3, u3⟩
  have c3 := a3.2.2.calls
  have a3' := a2'.trans a3
  have fair : ∀ {t : Script} side, side < 3 → t.tries = s1.tries → (Want.mark a part side).Fair { t with stage := st } := fun side c e =>
    ⟨by show a < _; rw [e, a1.2.1.len]; exact ha, hp, c, by show Residues _ _ (_ : Try).parts[part]!.v; rw [e, e1]; exact rv⟩
  refine (a3.1.want B (by omega) (what := .mark a part 0) (c := 3 * (partShape part).slots) ⟨rfl, rfl⟩ (by unfold lanes; omega)
    (fair 0 (by omega) (u3.trans u2))).bind ?_
  rintro left s4 n4 ⟨a4, u4, h4, _⟩
  have c4 := a4.2.2.calls
  refine (a4.1.want B (by omega) (what := .mark a part 1) (c := 3 * (partShape part).slots) ⟨rfl, rfl⟩ (by unfold lanes; omega)
    (fair 1 (by omega) (u4.trans (u3.trans u2)))).bind ?_
  rintro right s5 n5 ⟨a5, u5, h5, _⟩
  have c5 := a5.2.2.calls
  refine (a5.1.want B (by omega) (what := .mark a part 2) (c := (partShape part).slots) ⟨rfl, by simp [Want.count]⟩ (by unfold lanes; omega)
    (fair 2 (by omega) (u5.trans (u4.trans (u3.trans u2))))).bind ?_
  rintro lin s6 n6 ⟨a6, u6, h6, w6⟩
  have c6 := a6.2.2.calls
  have a4' := a3'.trans a4
  have a5' := a4'.trans a5
  have a6' := a5'.trans a6
  have same : s6.tries = s1.tries := u6.trans (u5.trans (u4.trans (u3.trans u2)))
  have h4 := a6.2.2.node (a5.2.2.node h4)
  have h5 := a6.2.2.node h5
  have d3 := a3'.2.1.fixed.2.2.2.2.2
  have d4 := a4'.2.1.fixed.2.2.2.2.2
  have d5 := a5'.2.1.fixed.2.2.2.2.2
  have d6 := a6'.2.1.fixed.2.2.2.2.2
  have rd : n6.ready [left, right, lin] ≤ s.done := Net.ready_le.2 (by simp [h4, h5, h6]; omega)
  refine (Runs.on (B.openDot n6 _ _ _ lin s.online s.done ⟨Net.has_of h4, Net.has_of h5, bounded_plain (by omega), by
    split <;> simp⟩ (Net.has_of h6) (by omega)) (room_of (by omega)) ((Nat.add_le_add_left (price_small (by omega)) _).trans (by omega))).bind ?_
  rintro u _ n7 ⟨⟨q, rfl⟩, k7⟩
  obtain ⟨g7, l7, y7⟩ := grown_shows k7
  have c7 := g7.calls
  have a7 := a6.1.grown (q := q) g7 (by have := a6.1.net.2.2.1; simp only [plain] at l7; omega)
  refine ((a7.1.edit (a6'.2.1.len ▸ ha) hp (by simp [Marks.set]) (by simp only [same, e1]; omega) (.inl rfl)).and fun _ _ => edit_others).bind ?_
  rintro _ s8 n8 ⟨⟨en, a8, e8⟩, o8⟩
  subst n8
  have a8' := (a6'.trans a7).trans a8
  have z' := z.grown a8'.2.2 le_rfl le_rfl
  have i8 := a8.1.put (a := a) (part := part) (z := some (3, e, s.done)) (by
    rintro _ ⟨⟩
    rw [a8'.2.1.fixed.1, (a8'.2.1.tries a).1, e8, same, e1]
    exact ⟨z'.small, by simp, fun _ => z'.fetch (by omega), by simp, fun _ => z'.early (by omega), by simp,
      fun _ => ⟨u, rfl, _, y7, Net.ring_of h4, by simp, rfl, by simp only [plain]; omega⟩⟩)
  rw [Marks.set_set] at i8
  exact (i8.tick (by omega) (B.plain n7 true _).2.2).mono fun _ s9 n9 ⟨a9, u9⟩ => ⟨(After.trans ⟨i8, a8'.2⟩ a9).mono (by omega),
    a9.2.1.wants (a8.2.1.wants w6), fun b q c => by rw [u9, o8 b q c, same, o1 b q c]⟩

/-! ## Loops over the living attempts -/
theorem living_spec {k : ℕ} (hk : k ≤ 1) : (s.living k).Nodup ∧ (s.living k).length ≤ 2 * s.tries.length ∧
    ∀ a part, (a, part) ∈ s.living k ↔ a < s.tries.length ∧ s.tries[a]!.alive ∧ part < 3 ∧ min part 1 = k := by
  unfold Script.living
  refine ⟨?_, ?_, fun a part => ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun a _ => by split <;> simp, (List.nodup_range.filter _).imp fun {a b} c => ?_⟩
    simp only [Function.onFun]; split <;> simp [c, c.symm]
  · refine (List.length_flatMap ..).le.trans ((List.sum_le_card_nsmul _ 2 (by
      intro x m; obtain ⟨a, _, rfl⟩ := List.mem_map.1 m; split <;> simp)).trans ?_)
    have := List.length_filter_le (fun a : ℕ => s.tries[a]!.alive) (List.range s.tries.length)
    simp at this ⊢; omega
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨b, ⟨h1, h2⟩, m⟩
      split at m <;> simp at m 
      · rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨h1, h2, by omega, by omega⟩
      · obtain ⟨rfl, rfl⟩ := m; exact ⟨h1, h2, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨a, ⟨h1, h2⟩, by split <;> simp <;> omega⟩
/-- R with z on the parts of a side. -/
def Marks.side (R : Marks) (k : ℕ) (z : ℕ × ℕ × ℕ) : Marks := fun a part => if min part 1 = k then some z else R a part
/-- A step on each part of a side, where P holds of the state before each step on a part that has not had its turn. -/
theorem each_runs {k c z z'} {f : ℕ × ℕ → Grows Unit} (J : ℕ → Script → Prop) (F : Script → Script) (hk : k ≤ 1) (h : Inv s n st R)
    (hR : ∀ a part, min part 1 = k → R a part = some z) (hc : n.calls + c * 32 < 2 ^ 16) (j0 : J 0 s) (f0 : Frame (F s) s)
    (step : ∀ i (hi : i < (s.living k).length) s1 n1 R1, Inv s1 n1 st R1 → Frame (F s1) s1 → J i s1 → n1.calls + c < 2 ^ 16 →
      R1 (s.living k)[i].1 (s.living k)[i].2 = some z → Runs E s1 n1 (f (s.living k)[i]) fun _ s2 n2 =>
        Inv s2 n2 st (R1.set (s.living k)[i].1 (s.living k)[i].2 (some z')) ∧ Frame (F s2) s2 ∧ Grown c n1 n2 ∧ J (i + 1) s2)
    (same : ∀ t, (F t).living k = s.living k) :
    Runs E s n ((s.living k).forM f) fun _ s' n' =>
      Inv s' n' st (R.side k z') ∧ Frame (F s') s' ∧ Grown (c * (s.living k).length) n n' ∧ J (s.living k).length s' := by
  obtain ⟨nd, len, mem⟩ := living_spec (s := s) hk
  have l16 := h.sizes.2.1
  refine (Runs.forM (fun i s1 n1 => Inv s1 n1 st (fun a part => if (a, part) ∈ (s.living k).take i then some z' else R a part) ∧
    Frame (F s1) s1 ∧ Grown (c * i) n n1 ∧ J i s1) ⟨by simpa using h, f0, .refl n, j0⟩ ?_).mono ?_
  · rintro i hi s1 n1 ⟨i1, f1, g1, j1⟩
    have c1 := g1.calls
    have : c * i + c ≤ c * 32 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have nm : (s.living k)[i] ∉ (s.living k).take i := fun m => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      simp only [List.getElem_take, List.length_take] at e hj
      have := (List.Nodup.getElem_inj_iff nd).1 e
      omega
    refine (step i hi s1 n1 _ i1 f1 j1 (by omega) (by
      rw [if_neg nm]; exact hR _ _ ((mem _ _).1 (List.getElem_mem hi)).2.2.2)).mono fun _ s2 n2 ⟨i2, f2, g2, j2⟩ =>
        ⟨?_, f2, (g1.trans g2).mono (by rw [Nat.mul_succ]), j2⟩
    convert i2 using 1
    funext a part
    simp only [Marks.set, List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, Prod.ext_iff]
    split_ifs <;> simp_all
  · rintro _ s1 n1 ⟨i1, f1, g1, j1⟩
    refine ⟨i1.weaken fun a ha hl part hp y m => .inl ?_, f1, g1, j1⟩
    simp only [List.take_length, Marks.side] at m ⊢
    have := (living_spec (s := s1) hk).2.2 a part
    rw [f1.living, same] at this
    split at m
    · rwa [if_pos (this.2 ⟨ha, hl, hp, ‹_›⟩)]
    · rwa [if_neg fun c => ‹¬ _› (this.1 c).2.2.2]

end Refine.Yedoma.Sign
