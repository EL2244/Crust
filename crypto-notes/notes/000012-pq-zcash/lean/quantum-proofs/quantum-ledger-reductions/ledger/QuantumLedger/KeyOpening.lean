import QuantumLedger.MeasuredViewCases
/-! A valid key opens to the witness that ce holds, with paths and reads from the label's own trees. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Classical
namespace FlatLedger.Par.Key
variable {W : Type} {P : Par W} {S : KeyCall P} {u : Label S} {G : Fm P}
theorem tc_up (tr lf) (k : ℕ) : ∀ d q, P.tcalls tr lf d q ⊆ P.tcalls tr lf (d + k) (q / 2 ^ k) := by
  induction k with
  | zero => intro d q; simp
  | succ k ih =>
    intro d q c hc
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show d + (k + 1) = d + 1 + k by omega]
    refine ih _ _ (List.mem_cons_of_mem _ (List.mem_append.mpr ?_))
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    exacts [.inl (by rwa [show 2 * (q / 2) = q by omega]), .inr (by rwa [show 2 * (q / 2) + 1 = q by omega])]
theorem pc_in (tr lf) (k : ℕ) : ∀ d q, P.pcalls tr d (P.tn tr lf d q) (path P tr lf d k q) ⊆ P.tcalls tr lf (d + k) (q / 2 ^ k) := by
  induction k with
  | zero => exact fun _ _ => List.nil_subset _
  | succ k ih =>
    intro d q
    have e : P.up tr d (P.tn tr lf d q) (decide (q % 2 = 1), P.tn tr lf d (if q % 2 = 1 then q - 1 else q + 1)) =
        .nd tr (d + 1) (P.tn tr lf d (2 * (q / 2))) (P.tn tr lf d (2 * (q / 2) + 1)) := by
      by_cases c : q % 2 = 1
      · simp only [up, c, decide_true, if_true]
        rw [show 2 * (q / 2) = q - 1 by omega, show q - 1 + 1 = q by omega]
      · simp only [up, c, decide_false, if_false, Bool.false_eq_true]
        rw [show 2 * (q / 2) = q by omega]
    rw [path, pcalls, e, pow_succ', ← Nat.div_div_eq_div_mul, show d + (k + 1) = d + 1 + k by omega]
    exact List.cons_subset.mpr ⟨tc_up _ _ _ _ _ List.mem_cons_self, ih (d + 1) _⟩
variable (u) in
/-- w is a witness in range under ky; its calls are those that ky and ce fix, and calls of the label's trees. -/
def Opened (ky : P.K) (w : P.Wit) : Prop := Rel u.x u.q w ∧ w.Rng u.x.f ∧ KeyClause u w ky ∧
  ∀ w', KeyClause u w' ky → w.calls u.x.f ⊆ w'.calls u.x.f ++ u.calls
theorem valid_key_opened (s : u.Sound G) {ky} (h : ValidKey u ky) : ∃ w, Opened u ky w := by
  obtain ⟨w, c, r⟩ := h
  have p : ∀ i, ∃ zs : List (Bool × W), zs.length ≤ P.dE + P.dN ∧ P.pcalls false 0 (P.leaf (w.op i).cm (w.ins i).β) zs ⊆ u.calls ∧
      (i < u.x.f.sd.n → (w.ins i).real = true →
      zs.length = P.dE + P.dN ∧ P.climb false 0 (P.leaf (w.op i).cm (w.ins i).β) zs = u.x.rt) := fun i => by
    by_cases h : i < u.x.f.sd.n ∧ (w.ins i).real = true
    · obtain ⟨a, b⟩ := r.leaf i h.1 h.2
      generalize (w.ins i).β = β at *
      have fit := s.room.1 β
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem b
      have p2 : 0 < 2 ^ P.dN := by positivity
      have d1 : (β * 2 ^ P.dN + j) / 2 ^ P.dN = β := by
        rw [add_comm, Nat.add_mul_div_right _ _ p2, Nat.div_eq_of_lt (by omega), zero_add]
      have d2 : (β * 2 ^ P.dN + j) % 2 ^ P.dN = j := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have k := climb_path (P := P) false (nl u.nt) (P.dE + P.dN) 0 (β * 2 ^ P.dN + j)
      have k' := pc_in (P := P) false (nl u.nt) (P.dE + P.dN) 0 (β * 2 ^ P.dN + j)
      rw [zero_add, Nat.div_eq_of_lt (by rw [pow_add]; nlinarith), tn, nl, d1, d2, List.getElem?_eq_getElem hj, e] at k k'
      exact ⟨_, (path_length _ _ _ _ _).le, List.subset_append_of_subset_left _ k', fun _ _ => ⟨path_length _ _ _ _ _, s.rt ▸ k⟩⟩
    · exact ⟨[], Nat.zero_le _, List.nil_subset _, fun a b => absurd ⟨a, b⟩ h⟩
  have g : ∀ i f, ∃ ρ : Read W, (ρ.Small ∧ ρ.path.length ≤ P.dF) ∧
      P.rcall ρ :: P.pcalls true 0 (P.h (P.rcall ρ)) ρ.path ⊆ P.fileCalls (u.Fs f) ∧ ((w.op i).nf f ∉ u.Fs f → ρ.Gap ((w.op i).nf f) ∧
      ρ.path.length = P.dF ∧ P.climb true 0 (P.h (P.rcall ρ)) ρ.path = P.fileRoot (u.Fs f)) := fun i f => by
    obtain ⟨j, hj, gp⟩ : ∃ j ≤ (u.Fs f).length, (w.op i).nf f ∉ u.Fs f → P.key (u.Fs f) j < (w.op i).nf f ∧
        (w.op i).nf f < P.key (u.Fs f) (j + 1) := by
      by_cases h : (w.op i).nf f ∈ u.Fs f
      exacts [⟨0, Nat.zero_le _, fun c => absurd h c⟩, (has_gap _ _ (name_pos _) (name_lt _) h).imp fun _ z => ⟨z.1, fun _ => z.2⟩]
    have lt := lt_of_le_of_lt (Nat.div_le_div_right hj) (s.room.2 f)
    have k := climb_path (P := P) true (fun j => P.h (P.fcall (u.Fs f) j)) P.dF 0 (j / 3)
    have k' := pc_in (P := P) true (fun j => P.h (P.fcall (u.Fs f) j)) P.dF 0 (j / 3)
    rw [zero_add, Nat.div_eq_of_lt lt] at k k'
    have t := fun j => (key_le (P := P) _ (s.top f) j).trans_lt G.top
    refine ⟨⟨P.key (u.Fs f) (3 * (j / 3)), P.key (u.Fs f) (3 * (j / 3) + 1), P.key (u.Fs f) (3 * (j / 3) + 2),
      P.key (u.Fs f) (3 * (j / 3) + 3), path P true (fun j => P.h (P.fcall (u.Fs f) j)) 0 P.dF (j / 3)⟩,
      ⟨⟨t _, t _, t _, t _⟩, (path_length _ _ _ _ _).le⟩, List.cons_subset.mpr ⟨List.mem_append_right _
        (List.mem_map_of_mem (List.mem_range.mpr lt)), List.subset_append_of_subset_left _ k'⟩, fun h => ⟨?_, path_length _ _ _ _ _, k⟩⟩
    obtain ⟨a, b⟩ := gp h
    have : j = 3 * (j / 3) ∨ j = 3 * (j / 3) + 1 ∨ j = 3 * (j / 3) + 2 := by omega
    rcases this with e | e | e <;> rw [e] at a b
    exacts [Or.inl ⟨a, b⟩, Or.inr (Or.inl ⟨a, b⟩), Or.inr (Or.inr ⟨a, b⟩)]
  choose p pl pc hp using p
  choose g gl gc hg using g
  refine ⟨{ w with ins := fun i => { w.ins i with path := p i, read := g i } }, ⟨fun i hi hr =>
    ⟨(r.leaf i hi hr).1.trans_le P.X_ge, hp i hi hr⟩, r.y0, r.y1, r.dummy, fun i hi hr f f0 f1 => ?_, r.outs, r.chg, r.fee,
    r.cap, r.wlt, r.vlt, r.last, r.lmx, r.bal, r.B, r.ver, r.ct, r.wr⟩,
    fun i hi => ⟨(S.rng _ w c.2.1 i hi).1, (S.rng _ w c.2.1 i hi).2, pl i, fun f _ => gl i f⟩, c, fun w' c' => ?_⟩
  · obtain ⟨a, b, e⟩ := hg i f (r.gap i hi hr f f0 f1)
    exact ⟨a, b, by simp only [s.R, List.getElem?_map, List.getElem?_range f1, Option.map_some, e]⟩
  have e := yields c c'
  simp only [sw, Prod.mk.injEq, List.map_inj_left, List.mem_range] at e
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, e⟩ := e
  have op : ∀ i < u.x.f.sd.n, w.op i = w'.op i := fun i hi => by simp only [Wit.op, a1, a2, e i hi]
  have yc : ∀ i < u.x.f.sd.n, ∀ f, w.ycall i f = w'.ycall i f := fun i hi f => by simp only [Wit.ycall, op i hi, e i hi]
  have cc : ∀ i < u.x.f.sd.n, w.c i = w'.c i := fun i hi => by simp only [Wit.c, op i hi, e i hi]
  have dd : ∀ i ≤ u.x.f.sd.n, (w.plan u.x.f.sd).D i = (w'.plan u.x.f.sd).D i := fun i => by
    induction i with
    | zero => intro _; simp only [Plan.D, Wit.plan, a5, a6, a7, e 0 s.pos]
    | succ i ih => intro hi; rw [Plan.D, Plan.D, ih (by omega)]; simp only [Wit.plan, cc i hi]
  have pe : (w.plan u.x.f.sd).calls = (w'.plan u.x.f.sd).calls := by
    rw [Plan.calls, Plan.calls, show (w.plan u.x.f.sd).n = u.x.f.sd.n from rfl, show (w'.plan u.x.f.sd).n = u.x.f.sd.n from rfl,
      dd _ le_rfl, List.map_congr_left (g := fun i => .D ((w'.plan u.x.f.sd).D i) (w'.c i) (i + 1)) fun i hi => by
        rw [dd i (List.mem_range.mp hi).le, ← cc i (List.mem_range.mp hi)]; rfl]
    simp only [Wit.plan, a4, a5, a6, a7, e 0 s.pos]
  refine List.append_subset.mpr ⟨List.subset_append_of_subset_left _ (List.subset_append_of_subset_left _ ?_), fun z hz => ?_⟩
  · rw [← pe, ← a1, ← a2]; exact List.Subset.refl _
  obtain ⟨i, hi, hz⟩ := List.mem_flatMap.mp hz
  have lt := List.mem_range.mp hi
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_append_left _ (List.mem_append_left _ ?_)⟩))
      rw [← op i lt, ← yc i lt, ← yc i lt, ← (e i lt).2.2.1, ← (e i lt).2.2.2]; exact hz
    · exact List.mem_append_right _ (pc i hz)
  · obtain ⟨f, hf, hz⟩ := List.mem_flatMap.mp hz
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, gc i f hz⟩))
/-- The opener. -/
noncomputable def opener (u : Label S) (ky : P.K) : Option P.Wit := if h : ∃ w, Opened u ky w then some h.choose else none
theorem opener_some {ky w} (h : opener u ky = some w) : Opened u ky w := by
  unfold opener at h; split_ifs at h with c; exact Option.some.inj h ▸ c.choose_spec
theorem opener_valid (s : u.Sound G) {ky} (h : ValidKey u ky) : ∃ w, opener u ky = some w := ⟨_, dif_pos (valid_key_opened s h)⟩
end FlatLedger.Par.Key
