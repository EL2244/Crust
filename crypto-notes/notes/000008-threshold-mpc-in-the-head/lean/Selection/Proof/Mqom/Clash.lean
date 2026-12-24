import Selection.Proof.Ratio.Bound
import Selection.Proof.Mqom.Fit
/-! Clashes among hidden calls, and between hidden calls and recorded calls. -/
namespace Selection.Mqom
open Faest Faest.Enum Ratio
variable {P : Params}

deriving instance DecidableEq for Role

def code (P : Params) : Fin P.tau × Role → Nat
  | (e, .node h) => 2 + 4 * (e + 64 * (P.ell - (h + 1)))
  | (e, .com₀) => 0 + 4 * e
  | (e, .com₁) => 1 + 4 * e
  | (e, .base) => 3 + 4 * e
  | (e, .w) => 3 + 4 * (e + 64)
  | (e, .v) => 3 + 4 * (e + 128)

theorem key_val (salt : K) (e : Fin P.tau) (r : Role) :
    (r.key P salt e).val = BitVec.ofNat 16 (code P (e, r)) ++ label salt.val := by cases r <;> rfl

theorem code_lt : ∀ a ∈ slots P, code P a < 2 ^ 15 := by cases P <;> decide +kernel
theorem code_inj : ∀ a ∈ slots P, ∀ b ∈ slots P, code P a = code P b → a = b := by cases P <;> decide +kernel
theorem slots_nodup : (slots P).Nodup := by cases P <;> decide +kernel

theorem label_key (salt : K) (e : Fin P.tau) (r : Role) : label (r.key P salt e).val = label salt.val := by
  rw [key_val]; apply bv_ext; intro i hi
  rw [label, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]

theorem msb_key (salt : K) {e : Fin P.tau} {r : Role} (h : (e, r) ∈ slots P) : (r.key P salt e).val.msb = false := by
  rw [key_val, BitVec.msb_append]
  rw [BitVec.msb_eq_getLsbD_last (BitVec.ofNat 16 _), BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (code_lt _ h)]; rfl

theorem key_inj {salt salt' : K} {e e' : Fin P.tau} {r r' : Role} (h : (e, r) ∈ slots P) (h' : (e', r') ∈ slots P)
    (hk : (r.key P salt e).val = (r'.key P salt' e').val) : (e, r) = (e', r') := by
  rw [key_val, key_val] at hk
  have := congrArg (fun x : BitVec (16 + 112) => (x.extractLsb' 112 16).toNat) hk
  simp only [BitVec.extractLsb'_append_eq_left, BitVec.toNat_ofNat] at this
  have h1 := code_lt _ h
  have h2 := code_lt _ h'
  exact code_inj _ h _ h' (by omega)

def callAt (δ : K) (v : Seen P) (β : Blocks P) (a : Fin P.tau × Role) : Selection.Call 128 128 :=
  let u := δ + above v.1.z[a.1] a.2.height
  ⟨(a.2.key P v.1.salt a.1).val, u.val, (a.2.output v.1 a.1 v.2.1[a.1] v.2.2[a.1] β[a.1] u).val⟩

def hid (δ : K) (v : Seen P) (β : Blocks P) : Log := (slots P).map (callAt δ v β)

theorem hid_eq (δ) (v : Seen P) (β) : hiddenCalls δ v.1 v.2.1 v.2.2 β = hid δ v β := rfl

theorem clash_iff {c c' : Selection.Call 128 128} :
    c.clash c' ↔ c.key = c'.key ∧ (c.inp = c'.inp ∨ c.out = c'.out) := by simp [Call.clash]

theorem pairwise_hid (δ) (v : Seen P) (β) : (hid δ v β).Pairwise fun a b => ¬a.clash b :=
  List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun ha hb hn hc => hn (key_inj ha hb (clash_iff.1 hc).1)) slots_nodup)

/-! Inputs and outputs are uniform. -/

theorem above_onEntry (z : Vector K P.ell) (d : K) {k : Nat} (hk : k < P.ell) (h : Nat) (hh : h ≤ P.ell) :
    above (onEntry k (· + d) z) h = above z h + if h ≤ k then d else 0 := by
  obtain ⟨j, hj⟩ : ∃ j, h + j = P.ell := ⟨P.ell - h, by omega⟩
  induction j generalizing h with
  | zero => rw [show h = P.ell by omega, above_top, above_top, ite_eq_right (by omega)]; grind
  | succ j ih =>
    have hl : h < P.ell := by omega
    rw [above_succ _ hl, above_succ z hl, ih (h + 1) (by omega) (by omega)]
    simp only [Vector.getD, onEntry, Vector.size_toArray, hl, Array.getD, dite_eq_left, Vector.getElem_toArray,
      Vector.getElem_ofFn, Array.getInternal_eq_getElem, Fin.getElem_fin]
    grind

theorem getD_onEntry (z : Vector K P.ell) (d : K) {k : Nat} (hk : k < P.ell) :
    (onEntry k (· + d) z).getD k 0 = z.getD k 0 + d := by simp [Vector.getD, onEntry, hk]

theorem height_lt {e : Fin P.tau} {r : Role} (h : (e, r) ∈ slots P) : r.height < P.ell := by
  have := ell_pos (P := P)
  simp only [slots, roles, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_range] at h
  obtain ⟨_, -, r, hr, h⟩ := h
  cases h
  rcases hr with ⟨h, hh, rfl⟩ | hr
  · simp only [Role.height]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact this

abbrev Rest (P : Params) := (Paths P × Vector (K × K) P.tau × Blocks P × Blocks P) × Blocks P

theorem mk_val (a : K) : (⟨a.val⟩ : K) = a := rfl
theorem add_inj (d a b : K) (h : a + d = b + d) : a = b := by grind

variable (δ salt : K) (i : Indices P) {e : Fin P.tau} {r : Role}

def shiftPath (e k : Nat) (d : K) (t : Rest P) : Rest P := ((onEntry e (onEntry k (· + d)) t.1.1, t.1.2), t.2)
def shiftCom (e : Nat) (g : K × K → K × K) (t : Rest P) : Rest P := ((t.1.1, onEntry e g t.1.2.1, t.1.2.2), t.2)

theorem shiftPath_inj (e k d) (a b : Rest P) (h : shiftPath e k d a = shiftPath e k d b) : a = b := by
  simp only [shiftPath, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (onEntry_inj (onEntry_inj (add_inj d)) _ _ h.1.1) h.1.2) h.2
theorem shiftCom_inj (e) {g} (hg : ∀ a b, g a = g b → a = b) (a b : Rest P) (h : shiftCom e g a = shiftCom e g b) :
    a = b := by
  simp only [shiftCom, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1.1 (Prod.ext (onEntry_inj hg _ _ h.1.2.1) h.1.2.2)) h.2

theorem unif_inp (h : (e, r) ∈ slots P) (y : BitVec 128) :
    avg (fun t : Rest P => ind ((callAt δ (seenOf i (salt, t.1)) t.2 (e, r)).inp = y)) = 1 / 2 ^ 128 := by
  have hl := height_lt h
  rw [← avg_ind_shift (fun t : Rest P => δ + above t.1.1[e] r.height) (shiftPath e (P.ell - 1)) (shiftPath_inj _ _)
    (fun d t => ?_) ⟨y⟩]
  · exact avg_congr fun t => ind_congr ⟨GF.ext, congrArg GF.val⟩
  · simp only [shiftPath, onEntry_self]
    rw [above_onEntry _ _ (by omega) _ (by omega), ite_eq_left (by omega)]; grind

theorem unif_out (h : (e, r) ∈ slots P) (y : BitVec 128) :
    avg (fun t : Rest P => ind ((callAt δ (seenOf i (salt, t.1)) t.2 (e, r)).out = y)) = 1 / 2 ^ 128 := by
  have hl := height_lt h
  have key (sh : K → Rest P → Rest P) (hi : ∀ d a b, sh d a = sh d b → a = b) (hX) :=
    avg_ind_shift (fun t : Rest P => (⟨(callAt δ (seenOf i (salt, t.1)) t.2 (e, r)).out⟩ : K)) sh hi hX ⟨y⟩
  have stream := key (fun d t => (t.1, onEntry e (· + d) t.2)) fun d a b h =>
    Prod.ext (congrArg Prod.fst h :) (onEntry_inj (add_inj d) _ _ (congrArg Prod.snd h))
  refine Eq.trans (avg_congr fun t => ind_congr ⟨congrArg GF.mk, congrArg GF.val⟩) ?_
  cases r with
  | node k =>
    refine key (shiftPath e k) (shiftPath_inj _ _) fun d t => ?_
    simp only [Role.height] at hl
    simp only [callAt, mk_val, seenOf, shiftPath, onEntry_self, Role.output, Role.height]
    rw [above_onEntry _ _ (by omega) _ (by omega), ite_eq_right (show ¬k + 1 ≤ k by omega), getD_onEntry _ _ (by omega)]
    grind
  | com₀ =>
    refine key (fun d => shiftCom e fun c => (c.1 + d, c.2)) (fun d => shiftCom_inj _ (by grind)) fun d t => ?_
    simp only [callAt, mk_val, seenOf, shiftCom, onEntry_self, Role.output]; grind
  | com₁ =>
    refine key (fun d => shiftCom e fun c => (c.1, c.2 + d)) (fun d => shiftCom_inj _ (by grind)) fun d t => ?_
    simp only [callAt, mk_val, seenOf, shiftCom, onEntry_self, Role.output]; grind
  | base => exact stream fun d t => by simp only [callAt, mk_val, seenOf, onEntry_self, Role.output]
  | w => exact stream fun d t => by simp only [callAt, mk_val, seenOf, onEntry_self, Role.output]; grind
  | v => exact stream fun d t => by simp only [callAt, mk_val, seenOf, onEntry_self, Role.output]; grind

theorem reg_label : Reg fun s : K => label s.val := (Reg.extract 0 112 (by decide)).comp Reg.gf_val

theorem related_le (a : Seen P × Blocks P) :
    (avg fun d : Draw P => avg fun β => ind (Meets (hid δ a.1 a.2) (hid δ (seenOf i d) β))) ≤ P.tau * (P.ell + 4) * (2 / 2 ^ 240) := by
  have h1 : (avg fun d : Draw P => avg fun β => ind (Meets (hid δ a.1 a.2) (hid δ (seenOf i d) β))) =
      avg fun p : K × Rest P => ind (Meets (hid δ a.1 a.2) (hid δ (seenOf i (p.1, p.2.1)) p.2.2)) := by
    simp only [avg_prod (α := K), avg_prod (β := Blocks P) (α := Paths P × _)]
  have h2 := avg_ind_exists_le_mul (ε := 2 / 2 ^ 240) (slots P) (fun σ (p : K × Rest P) =>
    ∃ x ∈ hid δ a.1 a.2, x.clash (callAt δ (seenOf i (p.1, p.2.1)) p.2.2 σ)) fun (e, r) hσ => ?_
  · rw [length_slots] at h2
    rw [h1]
    refine Rat.le_trans (avg_mono fun p => ind_mono fun ⟨x, hx, y, hy, hc⟩ => ?_) (by exact_mod_cast h2)
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hy
    exact ⟨σ, hσ, x, hx, hc⟩
  · rw [avg_prod]
    refine Rat.le_trans (avg_mono (g := fun s : K => ind (label s.val = label a.1.1.salt.val) * (2 / 2 ^ 128))
      fun s => ?_) ?_
    · let x := callAt δ a.1 a.2 (e, r)
      refine Rat.le_trans (avg_mono (g := fun t : Rest P => ind (label s.val = label a.1.1.salt.val) *
        (ind ((callAt δ (seenOf i (s, t.1)) t.2 (e, r)).inp = x.inp) +
          ind ((callAt δ (seenOf i (s, t.1)) t.2 (e, r)).out = x.out))) fun t => ?_) ?_
      · refine Rat.le_trans (ind_mono (q := label s.val = label a.1.1.salt.val ∧ (_ ∨ _)) ?_) (Rat.le_trans (by rw [ind_and]; exact Rat.le_refl)
          (Rat.mul_le_mul_of_nonneg_left (ind_or_le _ _) (ind_nonneg _)))
        rintro ⟨y, hy, hc⟩
        obtain ⟨⟨e', r'⟩, hσ', rfl⟩ := List.mem_map.1 hy
        obtain ⟨hk, hc⟩ := clash_iff.1 hc
        cases key_inj hσ' hσ hk
        exact ⟨(label_key s e r).symm.trans ((congrArg label hk.symm).trans (label_key ..)), hc.imp Eq.symm Eq.symm⟩
      · rw [avg_mul_left, avg_add, unif_inp δ s i hσ, unif_out δ s i hσ]
        exact Rat.mul_le_mul_of_nonneg_left (by decide +kernel) (ind_nonneg _)
    · rw [avg_mul_right, reg_label.ind_eq, card_bitVec]; decide +kernel

/-! Recorded calls -/

def Crowded (ν : Nat) (ss : List (Session P)) : Prop := ∃ s, ν < ss.countP (label ·.salt.val == s)

theorem mem_guesses {ν : Nat} {ss : List (Session P)} (h : ¬Crowded ν ss) {v : Seen P} (hv : v.1 ∈ ss) (β)
    (ha : (e, r) ∈ slots P) {q} (hc : (callAt δ v β (e, r)).clash q) :
    δ ∈ guesses ν ss q ∨ (r = .base ∨ r = .w ∨ r = .v) ∧ (callAt δ v β (e, r)).out = q.out := by
  obtain ⟨hk, hc⟩ := clash_iff.1 hc
  have key (g : K) (hg : g ∈ (⟨q.inp⟩ : K) :: (r.solve v.1 e ⟨q.out⟩).toList) (he : g = δ + above v.1.z[e] r.height) :
      δ ∈ guesses ν ss q := by
    rw [guesses, List.take_of_length_le (Nat.le_of_not_lt fun hlt => h ⟨_, List.countP_eq_length_filter ▸ hlt⟩)]
    refine List.mem_flatMap.2 ⟨v.1, List.mem_filter.2 ⟨hv, beq_iff_eq.2 (hk ▸ (label_key ..).symm)⟩, ?_⟩
    cases hf : (slots P).find? fun (e, r) => (r.key P v.1.salt e).val == q.key with
    | none => exact absurd (beq_iff_eq.2 hk) (List.find?_eq_none.1 hf _ ha)
    | some a =>
      cases key_inj (List.mem_of_find?_eq_some hf) ha ((beq_iff_eq.1 (List.find?_some hf :)).trans hk.symm)
      simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.mem_map.2 ⟨g, hg, by grind⟩
  rcases hc with hc | hc
  · exact .inl (key _ (.head _) (GF.ext hc.symm))
  · have ho : (⟨q.out⟩ : K) = r.output v.1 e v.2.1[e] v.2.2[e] β[e] (δ + above v.1.z[e] r.height) := GF.ext hc.symm
    generalize δ + above v.1.z[e] r.height = u at ho key
    have h1 := psi_psi u
    have h2 := psi_add (psi u) u
    cases r with
    | node k =>
      refine .inl (key _ (.tail _ (.head _)) ?_)
      simp only [ho, Role.output]
      split
      · rw [show v.1.z[e].getD k 0 + psi u + 0 + v.1.z[e].getD k 0 = psi u by grind]; grind
      · rw [show v.1.z[e].getD k 0 + psi u + u + v.1.z[e].getD k 0 = psi u + u by grind]; grind
    | com₀ =>
      refine .inl (key _ (.tail _ (.head _)) ?_)
      rw [show (⟨q.out⟩ : K) + v.1.c[e].1 = psi u by simp only [ho, Role.output]; grind]; grind
    | com₁ =>
      refine .inl (key _ (.tail _ (.head _)) ?_)
      rw [show (⟨q.out⟩ : K) + v.1.c[e].2 = psi u by simp only [ho, Role.output]; grind]; grind
    | base => exact .inr ⟨by simp, hc⟩
    | w => exact .inr ⟨by simp, hc⟩
    | v => exact .inr ⟨by simp, hc⟩

theorem meets_le {ν : Nat} {ss : List (Session P)} (h : ¬Crowded ν ss) {v : Seen P} (hv : v.1 ∈ ss) {q}
    (hq : δ ∉ guesses ν ss q) :
    avg (fun β => ind (Meets (hid δ v β) [q])) ≤ ind ((label v.1.salt.val == label q.key) = true) * (1 / 2 ^ 128) := by
  by_cases hx : ∃ a ∈ slots P, (a.2 = .base ∨ a.2 = .w ∨ a.2 = .v) ∧ (a.2.key P v.1.salt a.1).val = q.key
  · obtain ⟨⟨e, r⟩, ha, hs, hk⟩ := hx
    have := avg_ind_shift (fun β : Blocks P => (⟨(callAt δ v β (e, r)).out⟩ : K)) (fun d => onEntry e (· + d))
      (fun d => onEntry_inj (add_inj d)) (fun d β => by
        rcases hs with h | h | h <;> cases h <;> simp only [callAt, mk_val, onEntry_self, Role.output] <;> grind) ⟨q.out⟩
    rw [ind_true (beq_iff_eq.2 (hk ▸ (label_key ..).symm)), Rat.one_mul, ← this]
    refine avg_mono fun β => ind_mono fun ⟨x, hx, y, hy, hc⟩ => ?_
    obtain ⟨⟨e', r'⟩, ha', rfl⟩ := List.mem_map.1 hx
    cases List.mem_singleton.1 hy
    cases key_inj ha' ha ((clash_iff.1 hc).1.trans hk.symm)
    exact congrArg GF.mk ((mem_guesses δ h hv β ha hc).resolve_left hq).2
  · refine avg_le fun β => ?_
    rw [ind_false]
    · exact Rat.mul_nonneg (ind_nonneg _) (by decide +kernel)
    · rintro ⟨x, hx', y, hy, hc⟩
      obtain ⟨⟨e, r⟩, ha, rfl⟩ := List.mem_map.1 hx'
      cases List.mem_singleton.1 hy
      exact hx ⟨_, ha, ((mem_guesses δ h hv β ha hc).resolve_left hq).1, (clash_iff.1 hc).1⟩

end Selection.Mqom
