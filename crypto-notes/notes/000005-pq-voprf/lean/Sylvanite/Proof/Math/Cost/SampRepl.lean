import Sylvanite.Proof.Math.Cost.Samp
import Sylvanite.Proof.Math.Protocol.Bytes.FactsInstance
/-! The resampler of `A`'s streams, and the number of words that each sampler reads. -/
open ENNReal PMF
namespace Sylvanite.Cost
open Params Spec.Sample Sampler

section Lists
variable {q bits : ℕ}

theorem length_repl (vs : List ℕ) (t : ℕ) (l : List Word) : (repl q bits vs t l).length = l.length := by
  induction l generalizing vs t with
  | nil => cases vs <;> cases t <;> rfl
  | cons w ws ih =>
    rcases vs with _ | ⟨v, vs⟩
    · rfl
    cases t with
    | zero => rfl
    | succ t => simp only [repl]; split <;> simp [ih]

theorem repl_nil (t) (l : List Word) : repl q bits [] t l = l := by cases t <;> cases l <;> rfl
theorem repl_zero (vs) (l : List Word) : repl q bits vs 0 l = l := by cases vs <;> cases l <;> rfl

/-- The values that `uniform` reads from a list. -/
def parse (q bits : ℕ) : ℕ → ℕ → List Word → Option (List ℕ)
  | 0, _, _ => some []
  | n + 1, t + 1, w :: ws =>
    if low bits w < q then (parse q bits n cap ws).map (low bits w :: ·) else parse q bits (n + 1) t ws
  | _, _, _ => none

theorem parse_zero (t) (l : List Word) : parse q bits 0 t l = some [] := by
  cases t <;> cases l <;> rfl

theorem run_parse (n t : ℕ) (l : List Word) (h : n * cap + t ≤ l.length)
    (K : Option ℕ → Sampler (Option (List ℕ))) (k0 : K none = .pure none)
    (k1 : ∀ a, K (some a) = (many (uniform q bits) n).bind fun r => .pure (r.map (a :: ·))) :
    (((tries (fun w => if low bits w < q then some (low bits w) else none) t).bind K).run
        fun i => l.getD i 0).1 = parse q bits (n + 1) t l := by
  induction l generalizing n t K with
  | nil =>
    obtain rfl : t = 0 := by simp at h; omega
    simp only [tries, Sampler.bind, k0]; rfl
  | cons w ws ih =>
    cases t with
    | zero => simp only [tries, Sampler.bind, k0]; rfl
    | succ t =>
      simp only [List.length_cons] at h
      have e : (fun i => (w :: ws).getD (i + 1) 0) = fun i => ws.getD i 0 := rfl
      by_cases hw : low bits w < q
      · simp only [tries, Sampler.bind, run, List.getD_cons_zero, e, parse, if_pos hw, run_bind, k1]
        congr 1
        cases n with
        | zero => exact (parse_zero _ _).symm
        | succ n =>
          rw [many]
          exact ih n cap (by simp only [Nat.succ_mul] at h; omega) _ rfl fun _ => rfl
      · simp only [tries, Sampler.bind, run, List.getD_cons_zero, e, parse, if_neg hw]
        exact ih n t (by omega) K k0 k1

theorem run_many_parse (n : ℕ) (l : List Word) (h : n * cap ≤ l.length) :
    ((many (uniform q bits) n).run fun i => l.getD i 0).1 = parse q bits n cap l := by
  cases n with
  | zero => exact (parse_zero _ _).symm
  | succ n =>
    rw [many]
    exact run_parse n cap l (by simpa only [Nat.succ_mul] using h) _ rfl fun _ => rfl

theorem toNat_setLow (hb : bits ≤ 64) {v : ℕ} (hv : v < 2 ^ bits) (w : Word) :
    (setLow bits v w).toNat = 2 ^ bits * (w.toNat / 2 ^ bits) + v := by
  have h1 := Nat.div_add_mod w.toNat (2 ^ bits)
  have h2 : 2 ^ bits * (w.toNat / 2 ^ bits) + 2 ^ bits ≤ 2 ^ 64 := by
    rw [← Nat.mul_succ, show 2 ^ 64 = 2 ^ bits * 2 ^ (64 - bits) by rw [← pow_add]; congr 1; omega]
    refine Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul ?_))
    rw [← pow_add, show bits + (64 - bits) = 64 by omega]; exact w.isLt
  rw [setLow, low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem low_setLow (hb : bits ≤ 64) {v : ℕ} (hv : v < 2 ^ bits) (w : Word) :
    low bits (setLow bits v w) = v := by
  rw [low, toNat_setLow hb hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem setLow_setLow (hb : bits ≤ 64) {u : ℕ} (hu : u < 2 ^ bits) (v : ℕ) (w : Word) :
    setLow bits v (setLow bits u w) = setLow bits v w := by
  have h1 := Nat.div_add_mod w.toNat (2 ^ bits)
  rw [setLow, low_setLow hb hu, toNat_setLow hb hu, setLow, low]
  congr 1; omega

theorem setLow_low (w : Word) : setLow bits (low bits w) w = w := by
  rw [setLow, low, Nat.sub_add_cancel (Nat.mod_le _ _)]; simp

theorem repl_repl (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (vs us : List ℕ) (hl : vs.length = us.length)
    (hu : ∀ u ∈ us, u < q) (t) (l : List Word) :
    repl q bits vs t (repl q bits us t l) = repl q bits vs t l := by
  induction l generalizing vs us t with
  | nil => cases us <;> cases t <;> rfl
  | cons w ws ih =>
    rcases us with _ | ⟨u, us⟩
    · rw [repl_nil]
    rcases vs with _ | ⟨v, vs⟩
    · cases hl
    cases t with
    | zero => simp [repl_zero]
    | succ t =>
      have h0 := hu u (by simp)
      by_cases hw : low bits w < q
      · simp only [repl, if_pos hw, low_setLow hb (h0.trans_le hq), if_pos h0,
          setLow_setLow hb (h0.trans_le hq)]
        rw [ih vs us (by simpa using hl) fun x hx => hu x (by simp [hx])]
      · simp only [repl, if_neg hw]
        rw [ih _ _ hl hu]

theorem parse_repl (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (vs : List ℕ) (hv : ∀ v ∈ vs, v < q) (t)
    (l : List Word) (h : (parse q bits vs.length t l).isSome) :
    parse q bits vs.length t (repl q bits vs t l) = some vs := by
  induction l generalizing vs t with
  | nil => cases vs <;> cases t <;> first | rfl | cases h
  | cons w ws ih =>
    rcases vs with _ | ⟨v, vs⟩
    · cases t <;> rfl
    cases t with
    | zero => cases h
    | succ t =>
      have h0 := hv v (by simp)
      by_cases hw : low bits w < q
      · simp only [List.length_cons, parse, if_pos hw, Option.isSome_map] at h
        simp only [List.length_cons, repl, parse, if_pos hw, low_setLow hb (h0.trans_le hq),
          if_pos h0, ih vs (fun x hx => hv x (by simp [hx])) cap h, Option.map_some]
      · simp only [List.length_cons, parse, if_neg hw] at h
        simp only [List.length_cons, repl, parse, if_neg hw]
        exact ih (v :: vs) hv t h

theorem repl_parse {n t} {l : List Word} {us} (h : parse q bits n t l = some us) :
    repl q bits us t l = l ∧ us.length = n ∧ ∀ u ∈ us, u < q := by
  induction l generalizing n t us with
  | nil => cases n <;> cases t <;> cases h <;> simp [repl]
  | cons w ws ih =>
    cases n with
    | zero => cases t <;> cases h <;> simp [repl_nil]
    | succ n =>
      cases t with
      | zero => cases h
      | succ t =>
        by_cases hw : low bits w < q
        · simp only [parse, if_pos hw, Option.map_eq_some_iff] at h
          obtain ⟨us, h, rfl⟩ := h
          obtain ⟨a, b, c⟩ := ih h
          simp only [repl, if_pos hw, setLow_low, a, List.length_cons, b, List.forall_mem_cons,
            true_and]
          exact ⟨hw, c⟩
        · simp only [parse, if_neg hw] at h
          obtain ⟨a, b, c⟩ := ih h
          rcases us with _ | ⟨u, us⟩
          · cases b
          exact ⟨by simp only [repl, if_neg hw, a], b, c⟩

end Lists

variable {P : Params} (C : Consts P)

theorem getD_take {B n : ℕ} (s : Strm B) {i : ℕ} (hi : i < n) : (s.take n).getD i 0 = s.word i := by
  simp [Strm.take, List.getD_eq_getElem?_getD, hi]

theorem word_at {B : ℕ} (s : Strm B) (j : Fin B) (i : Fin 17) : s.word (j * 17 + i) = s j i := by
  have h1 : (j.val * 17 + i.val) / 17 = j := by omega
  have h2 : (j.val * 17 + i.val) % 17 = i := by omega
  simp [Strm.word, Hash.flat, extend, h1, h2]

theorem take_replStrm (a : P.Rq) (s : Strm C.B) :
    (replStrm C a s).take (C.B * 17) = repl P.q C.qb (vals C a) cap (s.take (C.B * 17)) := by
  refine List.ext_getElem (by simp [length_repl, Strm.take]) fun i h h' => ?_
  have hi : i < C.B * 17 := by simpa [Strm.take] using h
  have := word_at (replStrm C a s) ⟨i / 17, by omega⟩ ⟨i % 17, by omega⟩
  simp only [Nat.div_add_mod', replStrm] at this
  rw [← List.getD_eq_getElem _ 0, getD_take _ hi, this, List.getD_eq_getElem _ _ h']

theorem take_inj {B : ℕ} {s s' : Strm B} (h : s.take (B * 17) = s'.take (B * 17)) : s = s' := by
  funext j i
  have hi : j.val * 17 + i.val < B * 17 := by omega
  rw [← word_at s, ← word_at s', ← getD_take _ hi, h, getD_take _ hi]

theorem unifN_eq (hB : P.N * 256 ≤ 17 * C.B) (s : Strm C.B) :
    C.unifN s = (parse P.q C.qb P.N cap (s.take (C.B * 17))).map (toVec P.q P.N) := by
  have hc : P.N * cap ≤ C.B * 17 := by rw [cap]; omega
  rw [Consts.unifN, run_vec, ← run_many_parse _ _ (by simpa [Strm.take] using hc)]
  congr 1
  exact (reads_many (reads_uniform _ _) _).run_congr fun i hi => (getD_take s (by omega)).symm

theorem length_vals (a : P.Rq) : (vals C a).length = P.N := by simp [vals]

theorem vals_lt (a : P.Rq) : ∀ v ∈ vals C a, v < P.q := by
  simp only [vals, List.forall_mem_ofFn_iff]; exact fun _ => ZMod.val_lt _

theorem toVec_vals (a : P.Rq) : toVec P.q P.N (vals C a) = C.intt.symm a := by
  funext i; simp [toVec, vals, List.getD_eq_getElem?_getD]

variable {C} (hq : P.q ≤ 2 ^ C.qb) (hb : C.qb ≤ 64) (hB : P.N * 256 ≤ 17 * C.B)
include hq hb hB

theorem unifN_replStrm {s : Strm C.B} (h : (C.unifN s).isSome) (a : P.Rq) :
    C.unifN (replStrm C a s) = some (C.intt.symm a) := by
  rw [unifN_eq C hB, Option.isSome_map, ← length_vals C a] at h
  have := parse_repl hq hb _ (vals_lt C a) _ _ h
  rw [length_vals] at this
  rw [unifN_eq C hB, take_replStrm, this, Option.map_some, toVec_vals]

omit hB in
theorem replStrm_replStrm (a a' : P.Rq) (s : Strm C.B) :
    replStrm C a (replStrm C a' s) = replStrm C a s :=
  take_inj (by
    rw [take_replStrm, take_replStrm, take_replStrm,
      repl_repl hq hb _ _ (by simp [length_vals]) (vals_lt C a')])

omit hq hb in
theorem replStrm_self {s : Strm C.B} {a : P.Rq} (h : C.unifN s = some (C.intt.symm a)) :
    replStrm C a s = s := by
  rw [unifN_eq C hB, Option.map_eq_some_iff] at h
  obtain ⟨us, h, e⟩ := h
  obtain ⟨h1, h2, h3⟩ := repl_parse h
  have : vals C a = us := by
    refine List.ext_getElem (by rw [length_vals, h2]) fun i hi hi' => ?_
    simp only [vals, ← e, List.getElem_ofFn, toVec, List.getD_eq_getElem _ _ hi']
    exact ZMod.val_cast_of_lt (h3 _ (List.getElem_mem _))
  exact take_inj (by rw [take_replStrm, this, h1])

/-- The rewritten streams expand to `A` whenever the original ones expand. -/
theorem toA_replStrm {r : Fin P.n × Fin P.n → Strm C.B} (h : (C.toA r).isSome) (A : P.MatA) :
    C.toA (fun ij => replStrm C (A ij.1 ij.2) (r ij)) = some A := by
  have hs : ∀ ij, (C.unifN (r ij)).isSome := by
    by_contra hn; rw [Consts.toA, if_neg hn] at h; cases h
  simp only [Consts.toA, unifN_replStrm hq hb hB (hs _), Option.isSome_some, implies_true, if_true,
    Option.getD_some, RingEquiv.apply_symm_apply]
  rfl

theorem expandsUniformly (N : Proofs P C.hashes) : (C.suite N).ExpandsUniformly (resample C) := by
  classical
  intro (r : Fin P.n × Fin P.n → Strm C.B) (A : P.MatA) (hr : C.toA r = some A)
  have hA : ∀ ij, C.unifN (r ij) = some (C.intt.symm (A ij.1 ij.2)) := fun ij => by
    unfold Consts.toA at hr
    split_ifs at hr with hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs ij)
    rw [← Option.some.inj hr]; simp [hv]
  let g : P.MatA → Fin P.n × Fin P.n → Strm C.B := fun M ij => replStrm C (M ij.1 ij.2) (r ij)
  have hg : Function.Injective g := fun M M' e => by
    have := toA_replStrm hq hb hB (r := r) (by simp [hr]) M
    change C.toA (g M) = _ at this
    rw [e] at this
    exact (Option.some.inj ((toA_replStrm hq hb hB (by simp [hr]) M').symm.trans this)).symm
  change uniformOfFintype (Fin P.n × Fin P.n → Strm C.B) r ≤
    uniformOfFintype P.MatA A * resample C A r
  rw [resample, Sample.uniform_map_apply, uniformOfFintype_apply, uniformOfFintype_apply,
    div_eq_mul_inv, ← mul_assoc]
  refine le_mul_of_one_le_left' ?_
  rw [← ENNReal.inv_mul_cancel (a := Fintype.card P.MatA) (by simp) (by simp)]
  gcongr
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn g (fun M _ => ?_) hg.injOn
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  funext ij
  rw [replStrm_replStrm hq hb, replStrm_self hB (hA ij)]

/-- The form for the complete suites. -/
theorem full_expands {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    (c : Nizk.ClientCfg P K) (k : Nizk.KeyCfg P) : (C.full c k).ExpandsUniformly (resample C) :=
  expandsUniformly hq hb hB _

omit hq hb hB

/-! ### Words read -/

theorem reads_map {α β} {p : Sampler α} {n} (h : Reads p n) (f : α → β) :
    Reads (p.bind fun a => .pure (f a)) n := h.bind (m := 0) fun _ => .pure _ _

/-- Words of an `r × c` CBD(2) matrix. -/
def cbdW (P : Params) (r c : ℕ) : ℕ := (r * c * P.N + 15) / 16

theorem reads_cbdS (r : ℕ) {κ : Type} {c : ℕ} (ix : κ ≃ Fin c) : Reads (cbdS P r ix) (cbdW P r c) :=
  reads_map (reads_words _) _
theorem reads_wideS (n : ℕ) : Reads (wideS P n) (n * 12) := reads_map (reads_words _) _
theorem reads_modS (q n : ℕ) : Reads (modS q n) (n * 5) := reads_map (reads_words _) _
theorem reads_unifS (n : ℕ) : Reads (unifS P n) (n * P.N * 5) := reads_map (reads_modS _ _) _

/-- Words of Pr, Pu, Pv and k. -/
def encW (P : Params) : ℕ :=
  2 * cbdW P P.n ((P.e + 1) * P.m) + cbdW P P.m ((P.e + 1) * P.m) + (P.e + 1) * 12

def colBW (P : Params) : ℕ := 2 * cbdW P P.n P.m + encW P + P.n * P.m * P.N * 5
def colUVW (P : Params) : ℕ :=
  encW P + (P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)) * P.N * 5
def uniKeyW (P : Params) : ℕ := P.e * 12 +
  (P.n * P.n + P.n * P.m + P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)) * P.N * 5

theorem reads_colB (i A b) : Reads (colB (P := P) i A b) (colBW P) :=
  ((reads_cbdS _ _).bind fun _ => (reads_cbdS _ _).bind fun _ => (reads_cbdS _ _).bind fun _ =>
    (reads_cbdS _ _).bind fun _ => (reads_cbdS _ _).bind fun _ => (reads_wideS _).bind fun _ =>
    reads_map (reads_unifS _) _).mono (by unfold colBW encW; omega)

theorem reads_colUV (j M y) : Reads (colUV (P := P) j M y) (colUVW P) :=
  ((reads_cbdS _ _).bind fun _ => (reads_cbdS _ _).bind fun _ => (reads_cbdS _ _).bind fun _ =>
    (reads_wideS _).bind fun _ => reads_map (reads_unifS _) _).mono (by unfold colUVW encW; omega)

theorem reads_uniKey : Reads (uniKey P) (uniKeyW P) :=
  (reads_wideS _).bind fun _ => reads_map (reads_unifS _) _

end Sylvanite.Cost
