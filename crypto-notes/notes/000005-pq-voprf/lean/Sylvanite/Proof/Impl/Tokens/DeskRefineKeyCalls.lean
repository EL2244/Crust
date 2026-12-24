import Sylvanite.Proof.Impl.Tokens.DeskRefineKitKey
/-! The actions on the key, performed. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

abbrev Performs (Z : Ctx S Λ) (j : ℕ) (a : Whole) (b : Busy) (ev : Event) (fault : Option Bool) (σ : Ind.Notes) (act : Action)
    (c : Bl S Z.X) (o : (Ev × Whole × Busy × Ind.Notes) × Bl S Z.X) : Prop :=
  Gives Z.H (flat (core Z.X false Z.r) (Ind.perform (M := rom Q R) Z.k Z.short Z.mac j a b ev fault σ act) c) o

variable {j : ℕ} {a : Whole} {b : Busy} {ev fault} {σ : Ind.Notes} {c : Bl S Z.X}

theorem perf_read1 (s : b.swap = none) (l : a.key.length ≤ 2 ^ 26) :
    Performs Z j a b ev fault σ (.Read 1#u8) c ((if fault.isSome then .failed .store else .bytes a.key, a, b, σ), c) := by
  have := plain_bytes l
  cases fault <;> simp [Performs, Ind.perform, s, outer, access, this] <;> rfl

theorem perf_get (s : b.swap = none) (u n) : Performs Z j a b ev fault σ (.Get u n) c ((plain ev, a, b, σ), c) := by
  simp [Performs, Ind.perform, s, outer]; rfl

theorem perf_swap1 (s : b.swap = none) {u v} (e : a.key = vV u) : Performs Z j a b ev fault σ (.Swap 1#u8 u v) c
    ((if fault.isSome then .failed .store else .flag true, { a with key := if fault ≠ some false then vV v else a.key }, b, σ), c) := by
  rcases fault with _ | _ | _ <;> simp [Performs, Ind.perform, s, outer, access, e] <;> rfl

theorem perf_seal {t y} (g : Gives Z.H (Z.mac (.replicate a.no 0) (vV t)) y) :
    Performs Z j a b ev fault σ (.Seal t) c ((plain (ofBytes (some y)), a, b, σ), c) := by
  simp only [Performs, Ind.perform, Ind.flat_map, Ind.flat_hon]; exact gives_map _ (gives_map _ g)

theorem perf_check {t u y} (g : Gives Z.H (Z.mac (.replicate a.no 0) (vV t)) y) :
    Performs Z j a b ev fault σ (.Check t u) c ((.flag (y = vV u), a, b, σ), c) := by
  simp only [Performs, Ind.perform, Ind.flat_map, Ind.flat_hon]; exact gives_map _ (gives_map _ g)

theorem core_full {pk ref l o} (g : Gives Z.H (S.validate pk (some ref)) (l, o)) :
    Gives Z.H (core Z.X false Z.r (.load (.full pk ref)) c)
      (([l], o.map S.cref), { c with keys := c.keys ++ o.toList.map fun k => (S.cref k, k) }) := gives_map _ g

theorem perf_invalid {u v l} (g : Gives Z.H (S.validate (vV v) (some (vV u))) (l, none)) :
    Performs Z j a b ev fault σ (.Validate u v) c ((.failed (.oprf 0), a, b, σ), c) := by
  simp only [Performs, Ind.perform, Ind.flat_bind]
  erw [Ind.flat_call]
  refine gives_bind (core_full g) ?_
  simp; rfl

theorem perf_valid {u v l ck sh} (g : Gives Z.H (S.validate (vV v) (some (vV u))) (l, some ck)) (h : Gives Z.H (Z.short (vV v)) sh) :
    Performs Z j a b ev fault σ (.Validate u v) c ((plain (ofBytes sh), a, b, { σ with valid := σ.valid ++ [vV u] }),
      { c with keys := c.keys ++ [(S.cref ck, ck)] }) := by
  simp only [Performs, Ind.perform, Ind.flat_bind]
  erw [Ind.flat_call]
  refine gives_bind (core_full g) ?_
  simp only [Option.map_some, Option.isNone_some, Bool.false_eq_true, if_false, Ind.flat_map, Ind.flat_hon]
  exact gives_map _ (gives_map _ h)

theorem perf_load {u v l o} (g : Gives Z.H (S.stored (vV v) (vV u)) (l, o)) : Performs Z j a b ev fault σ (.Load u v) c
    ((if (c.keys.lookup (vV u)).isSome ∧ o.map S.cref = some (vV u) then .flag true else .failed (.oprf 0), a, b, σ), c) := by
  simp only [Performs, Ind.perform, Ind.flat_map]
  erw [Ind.flat_call]
  have m : bytesV u.val ∉ c.keys.map Prod.fst ↔ ¬ (c.keys.lookup (vV u)).isSome := by
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.lookup_eq_none_iff, List.mem_map, vV]
    exact ⟨fun h p q => by simpa using fun e => h ⟨p, q, e.symm⟩, fun h ⟨p, q, e⟩ => by simpa [e] using h p q⟩
  simp only [core]
  split <;> rename_i x
  · rw [if_neg fun y => m.1 x y.1]; rfl
  · refine (gives_map _ (gives_map _ g)).trans ?_
    have := not_not.1 (mt m.2 x)
    rcases o with _ | ck
    · simp; rfl
    · by_cases e : S.cref ck = vV u
      · simp only [vV] at e this; simp [this, e, Option.filter]
      · simp only [vV] at e; simp [e, Option.filter]; rfl

theorem lookup_snoc {α} (l : List (Bytes × α)) (x r) : (l ++ [x]).lookup r = (l.lookup r).or ([x].lookup r) := List.lookup_append ..

theorem kind_pk {k : Kind} (h : k ∈ kinds) : k.maxPublicKey ≤ 2 ^ 23 ∧ k.keyLen ≤ 128 := by revert k; decide

theorem entry_len {e : Entry} (h : L.entryOk e = true) : e.key.length ≤ 128 := by
  change Dir.entryOk e = true at h
  unfold Dir.entryOk at h; split at h
  · rename_i k q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1 ▸ (kind_pk (List.mem_of_find?_eq_some q)).2
  · cases h

theorem text_len {e : Entry} (h : L.entryOk e = true) : (Client.keyText L e).length ≤ 2 ^ 10 := by
  have := entry_len h
  have : (pd e.kind).length ≤ num(digestBytes) := by
    unfold pd; split
    · rename_i a _
      have := a.property
      simp [List.length_flatMap, length_be, Function.comp_def, List.map_const', this]
    · simp
  simp only [Client.keyText, List.length_cons, List.length_append, length_be]
  change (pd e.kind).length + _ + _ + _ + _ ≤ _; omega

theorem url_len {c : Client.Config L} (hc : Client.ConfigOk c) {e : Entry} (h : L.entryOk e = true) : (Client.keyUrl c e).length ≤ 2 ^ 18 := by
  have := hc.base; have := hc.keyBase; have := entry_len h
  have : (L.keyPath e).length ≤ 300 := by
    change (Dir.keyPath hex e).length ≤ _
    simp [Dir.keyPath, hex, ascii, List.length_flatMap, Function.comp_def, List.map_const']; omega
  unfold Client.keyUrl; split <;> rw [List.length_append] <;> omega

end Sylvanite.Tok.Desk
