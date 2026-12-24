import Sylvanite.Proof.Math.Uc.BindPair
import Sylvanite.Proof.Math.Uc.BindDefs
/-! The simulator's log of strings decodes to the kept part of the log of typed queries. -/
open ENNReal
namespace Sylvanite.Final.Uc.Bind
open Bridge Hash Nizk Consts Pair
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) {α : Type}

/-- A kept query is one string, and its digest is the start of the answer. -/
def Single : Prop := ∀ q, kept q → ∃ i : T.β.I q, (∀ j, j = i) ∧
  ∀ w, out ⟨q, (T.β.split q w).1⟩ = some (digest (w i))

abbrev SLog := Log Bytes (RB Bytes Block)

noncomputable def add (b : Bytes) (a : Block) (L : SLog) : SLog :=
  if keep T.β b ∧ L.get b = none then ⟨b, a⟩ :: L else L

noncomputable def logB (p : Comp Bytes (RB Bytes Block) α) (L : SLog) :
    Comp Bytes (RB Bytes Block) (α × SLog) :=
  p.sim (fun b L => (fun a => (a, add T b a L)) <$> Comp.ask b) L

theorem eval_logB (O) (p : Comp Bytes (RB Bytes Block) α) (L) :
    ((logB T p L).eval O).map Prod.fst = p.eval O := by
  rw [logB, eval_sim]; exact run_fst (fun _ _ => by simp [PMF.pure_map]) ..

theorem dec_enc (x) : T.β.dec (T.β.enc x) = some x := Function.partialInv_left T.β.enc_inj x

theorem get_none {Q : Type} {R : Q → Type} [DecidableEq Q] {L : Log Q R} {q} :
    L.get q = none ↔ ∀ e ∈ L, e.1 ≠ q := by
  rw [Log.get, List.dlookup_eq_none, List.mem_keys]
  exact ⟨fun h e he x => h ⟨x ▸ e.2, by subst x; exact he⟩, fun h ⟨_, e⟩ => h _ e rfl⟩

variable {T}

theorem ent_note {q} (h : ¬ kept q) (r) (L : TLog C c k) : ent (note q r L) = ent L := by
  unfold note; split
  · simp [ent, h]
  · rfl

theorem add_rel (hS : Single T) (O : Bytes → Block) {L L'} (e : entries T.β L = ent L') {q} (i) :
    entries T.β (add T (T.β.enc ⟨q, i⟩) (O (T.β.enc ⟨q, i⟩)) L) = ent (note q (T.β.typedFn O q) L') := by
  by_cases hq : kept q
  swap
  · rw [ent_note hq, add, if_neg (by simp [keep, dec_enc, hq]), e]
  obtain ⟨i₀, hi, ho⟩ := hS q hq
  have new : L.get (T.β.enc ⟨q, i⟩) = none ↔ L'.get q = none := by
    have a : L.get (T.β.enc ⟨q, i⟩) = none ↔ q ∉ (entries T.β L).map Prod.fst := by
      simp only [get_none, entries, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
      refine ⟨?_, fun h x hx y => h ⟨_, ⟨x, hx, ⟨q, i⟩, by rw [y, dec_enc], rfl⟩, rfl⟩⟩
      rintro h ⟨_, ⟨x, hx, ⟨q', j⟩, y, rfl⟩, rfl⟩
      exact h x hx ((T.β.dec_eq_some y).symm.trans (by rw [hi i, hi j]))
    have b : L'.get q = none ↔ q ∉ (ent L').map Prod.fst := by
      simp only [get_none, ent, List.mem_map, List.mem_filterMap]
      refine ⟨?_, ?_⟩
      · rintro h ⟨_, ⟨x, hx, y⟩, rfl⟩
        split at y
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 y; exact h x hx rfl
        · cases y
      · rintro h ⟨q', r⟩ hx rfl
        obtain ⟨w, rfl⟩ : ∃ w, (T.β.split q' w).1 = r :=
          ⟨(T.β.split q').symm (r, Classical.arbitrary _), by simp⟩
        exact h ⟨_, ⟨_, hx, by simp only [hq, ho, if_true]; rfl⟩, rfl⟩
    rw [a, b, e]
  unfold add note
  by_cases n : L'.get q = none
  · rw [if_pos ⟨by simp [keep, dec_enc, hq], new.2 n⟩, if_pos n]
    simp only [entries, ent, List.filterMap_cons, dec_enc, hq, if_true, typedFn, ho, Option.map_some,
      hi i]
    exact congrArg _ e
  · rw [if_neg fun x => n (new.1 x.2), if_neg n, e]

variable (T) (O : Bytes → Block)

theorem eval_full_typed (q L) : (full T (.inl (.inr q)) L).eval (T.ext O) =
    PMF.pure (T.β.typedFn O q, note q (T.β.typedFn O q) L) := by
  simp [full, askT, PMF.pure_map]; rfl

theorem eval_full_str (b L) : (full T (.inl (.inl b)) L).eval (T.ext O) =
    PMF.pure (O b, (T.β.dec b).elim L fun x => note x.1 (T.β.typedFn O x.1) L) := by
  cases e : T.β.dec b <;> simp [full, e, askT, PMF.pure_map] <;> rfl

variable (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR' C c k q)) (F : ∀ q, TR' C c k q)
  (hF : ∀ q, (ι q).eval O = PMF.pure (F q))

/-- A program read through `ι` with the log of strings, and on typed queries with the typed log. -/
noncomputable def pair : Pair (TQ' C c k) (TR' C c k) SLog (TLog C c k) where
  h q L := (logB T (ι q) L).eval O
  h' q L := (full T (.inl q) L).eval (T.ext O)
  Φ L L' := entries T.β L = ent L'
  H := F
  H' := T.ext O
  fst q L := (eval_logB ..).trans (hF q)
  fst' q L := by
    rcases q with b | q
    · rw [eval_full_str, PMF.pure_map]; rfl
    · rw [eval_full_typed, PMF.pure_map]; rfl

theorem eval_left (p : Comp (TQ' C c k) (TR' C c k) α) (L) :
    (logB T (p.subst ι) L).eval O = p.run (pair T O ι F hF).h L := by
  rw [logB, sim_subst, eval_sim]; rfl

theorem eval_right (p : Comp (TQ' C c k) (TR' C c k) α) (L) :
    ((liftL p : LProg C c k α).sim (full T) L).eval (T.ext O) = p.run (pair T O ι F hF).h' L := by
  rw [eval_sim, liftL, run_subst_ask]; rfl

variable {T O ι F hF}

theorem ok_str (hS : Single T) {b} (e : ι (.inl b) = Comp.ask b) :
    (pair T O ι F hF).Ok (Comp.ask (.inl b)) := fun L L' r => by
  simp only [run_ask]
  change Lift _ _ ((logB T (ι (.inl b)) L).eval O) ((full T (.inl (.inl b)) L').eval (T.ext O))
  rw [e, eval_full_str, logB, sim_ask, eval_map, eval_ask, PMF.pure_map]
  refine Lift.pure ⟨rfl, ?_⟩
  cases d : T.β.dec b with
  | none => exact (congrArg _ (if_neg (by simp [keep, d]))).trans r
  | some x => obtain rfl := T.β.dec_eq_some d; exact add_rel hS O r _

theorem ok_kept (hS : Single T) {q} (hq : kept q) (e : ι (.inr q) = T.β.read q) :
    (pair T O ι F hF).Ok (Comp.ask (.inr q)) := fun L L' r => by
  simp only [run_ask]
  change Lift _ _ ((logB T (ι (.inr q)) L).eval O) ((full T (.inl (.inr q)) L').eval (T.ext O))
  obtain ⟨i, hi, -⟩ := hS q hq
  have u : (Finset.univ : Finset (T.β.I q)).toList = [i] := by
    rw [show (Finset.univ : Finset (T.β.I q)) = {i} from by ext j; simp [hi j], Finset.toList_singleton]
  rw [e, eval_full_typed, Bridge.read, u]
  simp only [logB, readList, sim_map, sim_query, sim_pure, eval_map, Comp.eval_bind, eval_ask, PMF.pure_map,
    PMF.pure_bind, eval_pure]
  refine Lift.pure ⟨?_, add_rel hS O r _⟩
  exact congrArg (fun w => (T.β.split q w).1) (funext fun j => by rw [hi j]; simp)

theorem logB_still {p : Comp Bytes (RB Bytes Block) α} (h : Pair.Within (fun b => ¬ keep T.β b) p) (L) :
    ∀ o ∈ ((logB T p L).eval O).support, o.2 = L := by
  induction h with
  | pure a => simp [logB]
  | query e _ ih =>
    simp only [logB, sim_query, Comp.eval_bind, eval_map, eval_ask, PMF.pure_map, PMF.pure_bind, add, e]
    exact ih _
  | sample _ ih =>
    simp only [logB, sim_sample, eval_sample, PMF.mem_support_bind_iff]
    rintro o ⟨a, -, h⟩; exact ih _ _ h

theorem still {q} (hq : ¬ kept q) (h : Pair.Within (fun b => ¬ keep T.β b) (ι (.inr q))) :
    (pair T O ι F hF).Still (.inr q) where
  left L := logB_still h L
  right L L' r o ho := by
    change o ∈ ((full T (.inl (.inr q)) L').eval (T.ext O)).support at ho
    rw [eval_full_typed] at ho
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
    exact r.trans (ent_note hq ..).symm

theorem within_read {q} (hq : ¬ kept q) : Pair.Within (fun b => ¬ keep T.β b) (T.β.read q) := by
  refine Within.map ?_ _
  induction (Finset.univ : Finset (T.β.I q)).toList with
  | nil => exact .pure _
  | cons i l ih => exact .query (by simp [keep, dec_enc, hq]) fun _ => ih.map _

end Sylvanite.Final.Uc.Bind
