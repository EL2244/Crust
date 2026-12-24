import Refine.Yedoma.Proof.Script.ReturnsAfter
import Refine.Yedoma.Proof.Script.Ball
/-! # The steps that read replies return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function Classical
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
open Common (q)
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {st : Stage} {R : Marks} {y : Replies}
attribute [-simp] List.getElem!_eq_getElem?_getD
attribute [local irreducible] List.ofFn hintShifts

theorem opened_runs {d c} (hy : Reduced y) (S : y.Stand n d) (len : s.pieces.length ≤ 31) (hc : c < lanes)
    (h : ∃ l : List ℕ, List.Forall₂ (Stands n · .Residue · d) s.pieces l ∧ l.sum = c) : ∃ v ∈ s.opened y, Residues q c v := by
  obtain ⟨l, h, rfl⟩ := h
  have : ∃ m ∈ s.pieces.mapM (y.residues q), m.flatten.length = l.sum := by
    generalize s.pieces = ps at h
    induction h with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons a _ ih =>
      obtain ⟨x, e, r1, rfl, r3, r4⟩ := a
      simp only [List.sum_cons] at hc
      obtain ⟨w, hw, lw⟩ := (S _ x e r3 r4 (by omega)).2 (.inl r1)
      obtain ⟨m, hm, lm⟩ := ih (by omega)
      rw [r1] at hw
      exact ⟨w :: m, by simp only [List.mapM_cons, show y.residues q _ = some w from hw, show _ = some m from hm]; rfl, by simp [lw, lm]⟩
  obtain ⟨m, hm, lm⟩ := this
  have e : s.opened y = some m.flatten := by rw [Script.opened, if_pos (by omega), show _ = some m from hm]; rfl
  exact ⟨_, e, lm, Model.opened_under e hy⟩

omit X in
theorem tally_band {v e w R most sure doubt} (h : tally v e w R most = .band sure doubt) :
    sure ≤ v.length ∧ doubt ≠ [] ∧ doubt.length ≤ v.length ∧ ∀ i ∈ doubt, i < v.length := by
  unfold tally at h
  simp only at h
  split_ifs at h with h1 h2
  obtain ⟨rfl, rfl⟩ := Tally.band.inj h
  refine ⟨List.countP_le_length.trans (by simp), fun e => ?_, (List.length_filter_le _ _).trans (by simp),
    fun i m => List.mem_range.1 (List.mem_filter.1 m).1⟩
  rw [e] at h2; simp at h1 h2; omega

theorem tallies_runs {t} (h : Inv s n st R) (w : s.wants = []) (hv : ∃ v ∈ s.opened y, Residues q 1536 v) :
    Runs E s n (tallies y t) fun _ s' n' => n' = n ∧ Inv s' n st R ∧ Doubts s' ∧ ∃ v e c, s' = { s with v := v, shifts := e, count := c } := by
  obtain ⟨v, hv, rv⟩ := hv
  have cur := h.sizes.2.2.2.2.2
  unfold Script.tallies
  refine Runs.get (Runs.reply hv (Runs.attempt cur (Runs.need ⟨rv.1, h.ball _ cur⟩ (Runs.set rfl ⟨rfl,
    ⟨⟨h.valid, h.sizes, h.spend, h.net, h.wants, h.tries⟩, h.ball, fun x m => absurd (w ▸ m) List.not_mem_nil, h.laid⟩, fun sure doubt e => ?_, _, _, _, rfl⟩))))
  have := tally_band e
  rw [rv.1] at this
  exact ⟨rv, List.length_ofFn, this⟩
theorem banded_runs {sure doubt} (h : Inv s n st R) (hd : Doubts s) (hc : s.count = .band sure doubt)
    (hv : ∃ v ∈ s.opened y, Residues q doubt.length v) : Runs E s n (banded y) fun _ s' n' => s' = s ∧ n' = n := by
  obtain ⟨v, hv, rv⟩ := hv
  obtain ⟨d1, d2, d3, _, _, d6⟩ := hd _ _ hc
  unfold Script.banded
  refine Runs.get ?_
  rw [hc]
  exact Runs.attempt h.sizes.2.2.2.2.2 (Runs.reply hv (Runs.need ⟨d1, d2, d6, rv.1.ge, by unfold lanes; omega⟩ (Runs.pure ⟨rfl, rfl⟩)))

theorem filter_runs {k e d} (hk : k ≤ 1) (h : Inv s n st R) (hR : ∀ a part, min part 1 = k → R a part = some (3, e, d)) (S : y.Stand n (d + 1)) :
    Runs E s n (filter y k) fun b s' n' => n' = n ∧ Inv s' n st R ∧ Akin s s' ∧ (∃ m, s' = { s with tries := m }) ∧ (b → s'.living 0 ≠ []) := by
  unfold Script.filter
  refine Runs.get ((Runs.forM (fun _ t m => m = n ∧ Inv t n st R ∧ Akin s t ∧ (∃ m, t = { s with tries := m }) ∧
    ∀ a : ℕ, t.tries[a]!.parts = s.tries[a]!.parts) ⟨rfl, h, .refl s, ⟨_, rfl⟩, fun _ => rfl⟩ ?_).bind ?_)
  · rintro i hi t m ⟨rfl, i1, a1, ⟨l, rfl⟩, p1⟩
    obtain ⟨m1, m2, m3, m4⟩ := ((living_spec hk).2.2 _ _).1 (List.getElem_mem hi)
    have m1' := a1.len ▸ m1
    obtain ⟨u, hu, x, ex, r1, r2, r3, r4⟩ := (h.laid _ m1 m2 _ m3 _ (hR _ _ m4)).mark rfl
    have sz := shape_sizes m3
    obtain ⟨b, hb, fb⟩ := (S u x ex r3 r4 (by unfold lanes; omega)).1 r1
    have : 0 < b.length := by rw [fb.1]; omega
    refine Runs.places m1' ((i1.tries _ m1').2.1 ▸ m3) (Runs.reply (a := b[0]) (by
      rw [p1, marksOf, show _ = some u from hu, Option.elim_some, show y.bits u = _ from hb]; simp) (Runs.attempt m1' (Runs.modify rfl ?_)))
    obtain ⟨i2, a2⟩ := i1.setTry (t := { l[(s.living k)[i].1]! with alive := l[(s.living k)[i].1]!.alive && b[0] = 0#u64 }) m1' (by simp)
      (i1.tries _ m1').2.1 (fun _ => id) fun c => i1.laid _ m1' (Bool.and_eq_true_iff.1 c).1
    refine ⟨rfl, i2, a1.trans a2, ⟨_, rfl⟩, fun a => ?_⟩
    simp only [get_after_set m1']; split
    · subst a; exact p1 _
    · exact p1 a
  · rintro _ t m ⟨rfl, i1, a1, e, _⟩
    exact Runs.get (Runs.pure ⟨rfl, i1, a1, e, by simp⟩)

omit X in
theorem top_pos {p : Profile} (h : p.Valid) {r} (hr : r < p.slots) : 0 < (p.top r).2 ∧ (p.top r).1 + (p.top r).2 ≤ 1536 := by
  have := h.slots
  simp only [Profile.top, upTo]
  generalize p.slots = k at *
  obtain ⟨h1, _, h2⟩ := this
  interval_cases k <;> interval_cases r <;> simp
omit X in
theorem readPiece_runs {p : Profile} {top : List Public} {w i u b} (h : p.Valid) (hu : top[i]? = some u) (hb : y.bits u = some b)
    (pos : 0 < top.length / p.slots) (hw : Residues 16 1536 w)
    (len : let m := 4 * (p.top (i % p.slots)).2; let k := top.length / p.slots; cut m (i % k + 1) k - cut m (i % k) k ≤ 64 * b.length) :
    ∃ w' ∈ readPiece y p top w i, Residues 16 1536 w' := by
  have tp := top_pos h (Nat.mod_lt i h.slots.1)
  have cl := cut_steps (total := 4 * (p.top (i % p.slots)).2) (Nat.mod_lt i pos)
  simp only [readPiece, hu, hb, Option.bind_eq_bind, Option.bind_some, if_pos len]
  refine ⟨_, rfl, ?_⟩
  generalize cut _ (i % _ + 1) _ = z at *
  generalize cut _ (i % _) _ = a at *
  have key : ∀ (l : List ℕ) w, (∀ k ∈ l, k < z - a) → Residues 16 1536 w → Residues 16 1536 (l.foldl (fun w k =>
      w.set ((p.top (i % p.slots)).1 + (a + k) % (p.top (i % p.slots)).2) (w[(p.top (i % p.slots)).1 + (a + k) % (p.top (i % p.slots)).2]! |||
        (Refine.SeedEngine.bit b k).toNat <<< ((a + k) / (p.top (i % p.slots)).2))) w) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons k l ih =>
      refine fun w h1 h2 => ih _ (fun x m => h1 x (.tail _ m)) ⟨by simp [h2.1], fun x m => (List.mem_or_eq_of_mem_set m).elim (h2.2 x) ?_⟩
      rintro rfl
      have := Nat.mod_lt (a + k) tp.1
      have d : (a + k) / (p.top (i % p.slots)).2 < 4 := (Nat.div_lt_iff_lt_mul tp.1).2 (by have := h1 k (.head _); omega)
      refine Nat.or_lt_two_pow (n := 4) (by rw [getElem!_pos w _ (by rw [h2.1]; omega)]; exact h2.2 _ (List.getElem_mem _)) ?_
      generalize (a + k) / _ = j at d
      cases Refine.SeedEngine.bit b k <;> interval_cases j <;> simp
  exact key _ _ (by simp) hw

/-- The replies of Top stand. -/
def Topped (s : Script) (n : Net) (d : ℕ) (t : Try) : Prop := let pieces := if s.p.approval ∧ s.p.slots = 1 then s.p.t else s.p.slots
  t.top.length = pieces ∧ ∀ i, ∀ u ∈ t.top[i]?, Stands n u .Bit (s.piece i pieces 0#u32).2.2.1 d
theorem hash_runs {d} (h : Basis s n) (w : s.wants = []) (S : y.Stand n d) (hT : ∀ a < s.tries.length, Topped s n d s.tries[a]!) :
    Runs E s n (hash y) fun _ s' n' => n' = n ∧ Basis s' n ∧ (∀ a < s'.tries.length, Ball s'.tries[a]!.c) ∧ ∃ m, s' = { s with tries := m } ∧
      m.length = s.tries.length ∧ ∀ a : ℕ, m[a]!.facts = s.tries[a]!.facts ∧ m[a]!.parts = s.tries[a]!.parts ∧ m[a]!.alive = s.tries[a]!.alive := by
  have hs := h.slots
  have t31 : 0 < s.p.t ∧ s.p.t ≤ 31 := by have := h.valid.1.sizes; omega
  unfold Script.hash
  refine Runs.get ((Runs.foldlM (fun i _ t m => m = n ∧ Basis t n ∧ (∀ a < i, Ball t.tries[a]!.c) ∧ ∃ m, t = { s with tries := m } ∧
    m.length = s.tries.length ∧ ∀ a : ℕ, m[a]!.facts = s.tries[a]!.facts ∧ m[a]!.parts = s.tries[a]!.parts ∧ m[a]!.alive = s.tries[a]!.alive ∧
      m[a]!.top = s.tries[a]!.top) ⟨rfl, h, by simp, _, rfl, rfl, by simp⟩ ?_).mono ?_)
  · rintro i hi b t _ ⟨rfl, c, bl, m, rfl, hm, same⟩
    simp only [List.length_range, List.getElem_range] at hi ⊢
    have hi' : i < m.length := hm ▸ hi
    obtain ⟨t1, t2⟩ := hT i hi
    rw [← (same i).2.2.2] at t1 t2
    have size : s.p.slots ≤ m[i]!.top.length ∧ m[i]!.top.length ≤ 32 := by rw [t1]; split <;> omega
    have key : ∀ (l : List ℕ) w, (∀ k ∈ l, k < m[i]!.top.length) → Residues 16 1536 w →
        ∃ w' ∈ l.foldlM (readPiece y s.p m[i]!.top) w, Residues 16 1536 w' := by
      intro l
      induction l with
      | nil => exact fun w _ h => ⟨w, rfl, h⟩
      | cons k l ih =>
        intro w h1 h2
        have hk := h1 k (.head _)
        obtain ⟨x, ex, r1, r2, r3, r4⟩ := t2 k _ (List.getElem?_eq_getElem hk)
        have tp := top_pos h.valid.1 (Nat.mod_lt k hs.1)
        have small : x.count ≤ 6144 ∧ let z := 4 * (s.p.top (k % s.p.slots)).2; let j := m[i]!.top.length / s.p.slots
            cut z (k % j + 1) j - cut z (k % j) j ≤ x.count := by
          rw [t1] at hk ⊢
          by_cases c1 : s.p.approval ∧ s.p.slots = 1
          · have lt : s.p.slots < s.p.t := by have := h.valid.1.sizes; omega
            rw [if_pos c1] at hk r2 ⊢
            have := cut_steps (total := 4 * (s.p.top (k % s.p.slots)).2) hk
            simp only [Script.piece, if_pos lt] at r2
            simp only [show s.p.t / s.p.slots = s.p.t by rw [c1.2, Nat.div_one], Nat.mod_eq_of_lt hk]
            omega
          · rw [if_neg c1] at r2 ⊢
            simp only [Script.piece, lt_irrefl, if_false] at r2
            simp only [Nat.div_self hs.1, Nat.mod_one, cut, if_true]
            omega
        obtain ⟨z, hz, fz⟩ := (S _ x ex r3 r4 (by unfold lanes; omega)).1 r1
        obtain ⟨w1, e1, r1⟩ := readPiece_runs h.valid.1 (List.getElem?_eq_getElem hk) hz (Nat.div_pos size.1 hs.1) h2
          (small.2.trans (by rw [fz.1]; omega))
        obtain ⟨w2, e2, r2⟩ := ih w1 (fun x m => h1 x (.tail _ m)) r1
        exact ⟨w2, by rw [List.foldlM_cons, show _ = some w1 from e1]; exact e2, r2⟩
    obtain ⟨w1, e1, r1⟩ := key (List.range m[i]!.top.length) m[i]!.w1 (by simp) (c.tries i hi').2.2.1
    refine Runs.attempt hi' (Runs.need size (Runs.reply e1 (Runs.need r1.2 (Runs.bind (P := fun _ t k => k = _ ∧ t = _) (Runs.modify rfl ⟨rfl, rfl⟩) ?_))))
    rintro _ _ _ ⟨rfl, rfl⟩
    refine Runs.pure ⟨rfl, ⟨c.valid, by simpa using c.sizes, by simpa using c.spend, c.net, by simp [w], fun a ha => ?_⟩, fun a ha => ?_,
      _, rfl, by simp [hm], fun a => ?_⟩ <;> simp only [get_after_set hi'] <;> split
    · subst a; exact ⟨(c.tries _ hi').1, (c.tries _ hi').2.1, r1, by simp [commit_length]⟩
    · exact c.tries a (by simpa using ha)
    · exact ball_ball _ (commit_length _ _)
    · exact bl a (by omega)
    · subst a; exact same _
    · exact same a
  · rintro _ _ _ ⟨rfl, c, bl, m, rfl, hm, same⟩
    exact ⟨rfl, c, by simpa [hm] using bl, m, rfl, hm, fun a => ⟨(same a).1, (same a).2.1, (same a).2.2.1⟩⟩

end Refine.Yedoma.Sign
