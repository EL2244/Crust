import LedgerRules.AnyOrderReruns
import LedgerRules.RunsUnique
/-! The words RdK are computed by a short list of recipes that reads the shape alone; so Loc gives the games' rerun condition. -/
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders.BlindTight LedgerRules.Criterion.UnseenMerges LedgerRules.Priv LedgerRules.Sort List Classical
def parts : Doc Unit → List (Doc Unit) | .cons a b => (if 1 ≤ b.size then [.cons a b] else []) ++ (parts a ++ parts b) | _ => []
theorem parts_len : ∀ s, (parts s).length + 1 ≤ max 1 s.size := by
  intro s; induction s with
  | cons a b x y => simp only [parts, Doc.size, length_append]; split <;> simp only [length_cons, length_nil] <;> omega
  | _ => simp [parts]
theorem words_len : ∀ s : Doc Unit, s.words.length ≤ s.size := by
  intro s; induction s <;> simp only [Doc.words, Doc.size, length_append, length_cons, length_nil] <;> omega
theorem DSub.parts {a b d} (h : DSub (.cons a b) d) (k : 1 ≤ b.skel.size) : (Doc.cons a b).skel ∈ parts d.skel := by
  induction h with
  | rfl => exact mem_append_left _ (by rw [ite_eq_left k]; exact .head _)
  | l _ _ i => exact mem_append_right _ (mem_append_left _ i)
  | r _ _ i => exact mem_append_right _ (mem_append_right _ i)
theorem skel_eq : ∀ d : Doc Term, d.skel = dmap (fun _ => ()) d := by intro d; induction d <;> simp_all [dmap, Doc.skel]
theorem skel_words : ∀ d : Doc Term, d.skel.words.length = d.words.length := by intro d; induction d <;> simp_all [Doc.words, Doc.skel]
noncomputable def bitsOf (e : Doc Unit) : List Bool := if h : ∃ r : Row Unit U Bool, dRow r = e then h.choose.path.map (·.1) else []
noncomputable def rdK (P : Par) (s : Doc Unit) : List Term := (parts s).flatMap fun e => (range (s.words.length + 1)).map fun i =>
  nfOf P (val o0) (.seed i) ((val o0).bits ((bitsOf e).drop P.dF))
theorem rdK_ok (P s) : (rdK P s).length ≤ (s.size + 1) ^ 3 ∧ (rdK P s).all (fun r => r.wf && r.rank ≥ 6) = true := by
  refine ⟨?_, all_eq_true.2 fun x m => ?_⟩
  · have a := parts_len s; have b := words_len s
    simp only [rdK, length_flatMap, length_map, length_range, map_const', sum_replicate_nat]
    have := Nat.mul_le_mul (show (parts s).length ≤ s.size by omega) (Nat.succ_le_succ b)
    generalize s.size = n at *
    have : n * (n + 1) + 1 ≤ (n + 1) ^ 3 := by
      have : (n + 1) ^ 3 = n * (n + 1) + (n + 1) + (n + 1) * (n + 1) * n := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega
    simp only [Nat.succ_eq_add_one] at *; omega
  · obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
theorem rdK_mem {P d x} (h : RdK P d x) : x ∈ (rdK P d.skel).map (·.run d.words) := by
  obtain ⟨a, b, ls, w, r, rfl, s, m, rfl⟩ := h
  have s : DSub (dRow r) (.cons a b) := .l _ (DSub.trans (by exact .r _ (.r _ (.l _ (.r _ (.r _ (.r _ (.r _ (.r _ (.r _ (.l _ (DSub.rfl.list (mem_map_of_mem m)))))))))))) s)
  generalize Doc.cons a b = d at s
  have h : ∃ r' : Row Unit U Bool, dRow r' = (dRow r).skel := ⟨r.map (fn fun _ => ()), by rw [n_row, skel_eq]⟩
  have e : bitsOf (dRow r).skel = r.path.map (·.1) := by
    rw [bitsOf, dite_eq_left h, (Laws.row _ (r.map (fn fun _ => ()))).1 (h.choose_spec.trans (by rw [n_row, skel_eq]))]; simp [Row.map, mapP]
  obtain ⟨i, l, k⟩ : ∃ i < d.words.length + 1, d.words.getD i (.num 0) = r.ws.getD 2 (zero o0) := by
    cases q : r.ws[2]? with
    | none => exact ⟨_, Nat.lt_succ_self _, by simp [getD_eq_getElem?_getD, q]; rfl⟩
    | some y =>
      obtain ⟨i, l, z⟩ := getElem_of_mem (s.words (mem_append_left _ (wws r.ws ▸ mem_of_getElem? q :)))
      exact ⟨i, by omega, by simp [getD_eq_getElem?_getD, q, l, z]⟩
  refine (mem_map.2 ⟨_, mem_flatMap.2 ⟨_, s.parts (by simp only [Doc.list, Doc.skel, Doc.size]; omega), mem_map.2 ⟨i, mem_range.2 (skel_words d ▸ l), rfl⟩⟩, ?_⟩)
  change Term.run _ (nfOf P _ _ ((val o0).bits ((bitsOf (dRow r).skel).drop _))) = _
  rw [e, rowNf, ← k, map_drop]; rfl
/-- the rerun condition, with a class that may read the coalition -/
def RerunC (D : Design) (mde : Mode) (B : List Role → List Ev → Bool) : Prop := ∃ rd : Doc Unit → List Term,
  (∀ s, (rd s).length ≤ (s.size + 1) ^ 3 ∧ (rd s).all (fun r => r.wf && r.rank ≥ 6) = true) ∧ ∀ accts roles (p : Play D accts roles) lt, p.good mde (B roles) = true → StrictTotal lt →
  (let ws := (p.seen 1).words ++ (rd (p.seen 1).skel).map (·.run (p.seen 1).words); ∀ a ∈ ws, ∀ b ∈ ws, lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.good mde (B roles) = true ∧ q.seen 1 = p.seen 1 ∧
    ∀ o, StrictTotal o → q.w.view.map (·.wire o) = p.w.view.map (·.wire o)
theorem rerun_of {P D mde} {B : List Role → List Ev → Bool} (h : ∀ a C, Loc D a C mde (B C) (RdK P)) : RerunC D mde B :=
  ⟨rdK P, rdK_ok P, fun a C p lt g t k => h a C p lt g t fun x y u v => k x (mem_append.2 (u.imp_right rdK_mem)) y (mem_append.2 (v.imp_right rdK_mem))⟩
/-- reruns under any order: every class without a stolen disk; offers only with pending lifts off -/
theorem rerun_node {P two} (d : Dials P two) (em R mde) {B : List Ev → Bool} (nd : ∀ x, B x = true → noDisk x = true) (off : ∀ x, B x = true → P.pend = false ∨ noOffer x = true) :
    LedgerRules.Rerun (designV P two R em) mde (cook em B) ∧ RerunC (designN P two R em none) mde fun C => chain C (cook em B) :=
  have f : Fit P B (RdK P) := ⟨nd, off, .inr fun _ _ => id⟩
  ⟨rerun_of (B := fun _ => cook em B) fun a C => (loc_V em R a C d f).loc mde, rerun_of fun a C => (loc_N em R a C d f).loc mde⟩
end LedgerRules.Law
#print axioms LedgerRules.Law.rerun_node
