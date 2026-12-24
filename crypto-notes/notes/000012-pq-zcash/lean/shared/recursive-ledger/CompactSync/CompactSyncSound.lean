import CompactSync.ReplaceableStamps
import LedgerRules.TableFit
/-! Sync from compact evidence => the same per-stamp claims as the live node (sound). No oracle. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
variable {I : Inst} {P : Par} {Hs : Hist} {Ln : Lane W4} {L : Lim} {Ck : StmTop W4 × LedgerRules.Bytes → Bool} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Hs.S W4)} {A : List (StmTop W4 × LedgerRules.Bytes)}
def Sub (A : List (StmTop W4 × LedgerRules.Bytes)) (q : StmTop W4) : Prop := ∃ a ∈ A, q.cells ⊆ a.1.cells ∧ q.table = a.1.table
theorem Sub.mono {B q} (i : A ⊆ B) : Sub A q → Sub B q := fun ⟨a, m, z⟩ => ⟨a, i m, z⟩
variable (I P Hs Ln Ck) in
/-- native rules hold, and each stamp's statement on its parent state is part of a checked one with the same table -/
def Cov (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Hs.S W4)) (A : List (StmTop W4 × LedgerRules.Bytes)) : Prop := (∀ q ∈ A, Ck q = true) ∧ NodeTop I P Hs Ln (Sub A) ch s
theorem Cov.has {e} (h : Cov I P Hs Ln Ck ch s A) (k : ∀ q ∈ A, HasTop I e q.1) : NodeTop I P Hs Ln (HasTop I e) ch s :=
  h.2.mono fun _ ⟨a, m, u, v⟩ c w => v ▸ k a m c (u w)
theorem AccTop.cov (h : AccTop I P Hs Ln L Ck ch s A) : Cov I P Hs Ln Ck ch s A :=
  ⟨h.node.1, h.node.2.mono fun _ m => have ⟨a, m, e⟩ := mem_map.1 m; ⟨a, m, e ▸ Subset.refl _, e ▸ rfl⟩⟩
/-- reorg: every prefix stays covered -/
theorem Cov.tail {b} (h : Cov I P Hs Ln Ck (b :: ch) s A) : ∃ s0, Cov I P Hs Ln Ck ch s0 A := by
  obtain ⟨a, h⟩ := h; generalize e : b :: ch = z at h; cases h with | nil => cases e | cons h => cases e; exact ⟨_, a, h⟩
theorem res_len {as t u p} (h : res as t u = some p) : p.map (·.1) = t ∧ p.map (·.2.1) = u := by
  have := wire_res (ev := []) h; exact ⟨congrArg (·.txs) this, congrArg (·.off) this⟩
theorem mapM_ix {G : GrpC} : ∀ {l : List Nat} {u}, l.mapM (G[·]?.map (·.1)) = some u → u.length = l.length ∧ ∀ j ∈ l, j < G.length
  | [], _, h => by cases h; simp
  | j :: l, _, h => by
    rw [mapM_cons] at h; obtain ⟨y, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨r, b, h⟩ := Option.bind_eq_some_iff.1 h; cases h
    obtain ⟨_, a, -⟩ := Option.map_eq_some_iff.1 a
    exact ⟨congrArg (· + 1) (mapM_ix b).1, forall_mem_cons.2 ⟨(List.getElem?_eq_some_iff.1 a).1, (mapM_ix b).2⟩⟩
theorem stepC_ok {o G s hd x r} (h : stepC o P Hs L Ln G s hd x = .ok r) : applyL o P Hs Ln s r.2.1.1 r.2.1.2 = .ok r.1 ∧
    ∀ k ∈ r.2.1.1, ∃ j < G.length, (j, stmTop o P s.1 k) ∈ r.2.2 := by
  unfold stepC at h
  split at h; · cases h
  split at h; · cases h
  rename_i y _ _ k e
  split at h; swap; · cases h
  split at h; · cases h
  split at h <;> cases h
  refine ⟨‹_›, fun _ m => ?_⟩
  obtain ⟨z, mz, rfl⟩ := mem_map.1 m
  obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 e
  have l : k.length = y.ix.length := by rw [← (mapM_ix a).1, ← (res_len b).2, length_map]
  obtain ⟨i, li, rfl⟩ := getElem_of_mem mz
  exact ⟨y.ix[i], (mapM_ix a).2 _ (getElem_mem _), mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩
/-- what the fold keeps: a stamp is checked or owed -/
def Pend (n : Nat) (A : List (StmTop W4 × LedgerRules.Bytes)) (O : Owed) (q : StmTop W4) : Prop := Sub A q ∨ ∃ j < n, (j, q) ∈ O
theorem fold_ok {G} : ∀ {xs : List EntC} {r r' : OutC Hs Ln}, xs.foldlM (entry I.o P Hs L Ln Ck G) r = .ok r' →
    (∀ q ∈ r.asked, Ck q = true) ∧ NodeTop I P Hs Ln (Pend G.length (r.asked ++ A) r.owed) (r.ch ++ ch) r.s.1 →
    (∀ q ∈ r'.asked, Ck q = true) ∧ NodeTop I P Hs Ln (Pend G.length (r'.asked ++ A) r'.owed) (r'.ch ++ ch) r'.s.1
  | [], _, _, h, k => by cases h; exact k
  | x :: xs, r, r', h, k => by
    rw [foldlM_cons] at h
    cases e : entry I.o P Hs L Ln Ck G r x with
    | error => rw [e] at h; cases h
    | ok t =>
      rw [e] at h; refine fold_ok h ?_
      unfold entry at e; split at e
      · cases u : stepC I.o P Hs L Ln G r.s x.1 x.2.2 with
        | error => rw [u] at e; cases e
        | ok z =>
          rw [u] at e; cases e; have u := stepC_ok u
          exact ⟨k.1, .cons (l := r.s.2) (k.2.mono fun _ => .imp_right fun ⟨j, a, b⟩ => ⟨j, a, mem_append_left _ b⟩) u.1
            fun p m => have ⟨j, a, b⟩ := u.2 p m; .inr ⟨j, a, mem_append_right _ b⟩⟩
      · cases u : checkTop I.o P Hs L Ln Ck r.s x.1 x.2.2 with
        | error => rw [u] at e; cases e
        | ok z =>
          rw [u] at e; cases e; obtain ⟨a, c⟩ := checkTop_ok.1 u
          have a := check_evs (s' := z.1) (b := z.2.1) (ms := z.2.2) ((checkBlock_ok ..).1 a).1
          refine ⟨forall_mem_append.2 ⟨c, k.1⟩, .cons (l := r.s.2) (k.2.mono fun _ => .imp_left (.mono fun _ m => by simp at m ⊢; exact .inr m)) a.1 fun p m => ?_⟩
          obtain ⟨e, m, -⟩ := a.2 p m
          exact .inl ⟨_, mem_append_left _ (mem_append_left _ (mem_map_of_mem m)), Subset.refl _, rfl⟩
/-- SOUND: a file that passes extends a covered chain to a covered chain -/
theorem Cov.file {l G xs r} (h : Cov I P Hs Ln Ck ch s A) (f : file I.o P Hs L Ln Ck G (s, l) xs = .ok r) : Cov I P Hs Ln Ck (r.ch ++ ch) r.s.1 (r.asked ++ A) := by
  unfold LedgerRules.ChainCircuits.file at f
  cases e : xs.foldlM (entry I.o P Hs L Ln Ck G) ⟨(s, l), [], [], []⟩ with
  | error => rw [e] at f; cases f
  | ok t =>
    rw [e] at f; simp only [Except.bind] at f; split at f <;> cases f
    rename_i c; simp only [Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
    have z := fold_ok (A := A) (ch := ch) e ⟨nofun, h.2.mono fun _ => .inl⟩
    refine ⟨forall_mem_append.2 ⟨forall_mem_append.2 ⟨c.2, z.1⟩, h.1⟩, z.2.mono ?_⟩
    rintro q (u | ⟨j, a, b⟩)
    · exact u.mono fun _ m => by simp at m ⊢; exact .inr m
    · exact ⟨(gather t.owed j, G[j].2), mem_append_left _ (mem_append_left _ (mem_map.2 ⟨(G[j], j), mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem a), rfl⟩)),
        fun _ m => mem_flatMap.2 ⟨q, mem_map.2 ⟨(j, q), mem_filter.2 ⟨b, by simp⟩, rfl⟩, m⟩, c.1 _ b⟩
variable (I P Hs Ln L Ck) in
/-- all that a node may do: files in turn (a live block is a file with no compact proof), and undo -/
inductive Syn : List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → List (StmTop W4 × LedgerRules.Bytes) → Prop
  | nil : Syn [] (genesis I.o P Hs) []
  | file {ch s A l G xs r} : Syn ch s A → file I.o P Hs L Ln Ck G (s, l) xs = .ok r → Syn (r.ch ++ ch) r.s.1 (r.asked ++ A)
  | undo {b ch s s0 A} : Syn (b :: ch) s A → (archS I.o P Hs (fun _ => (P, Hs)) (ch.map (mb I.o))).st = s0 → Syn ch s0 A
theorem Syn.cov (hP : P.Ok) (N : Slot I.o P Hs) (h : Syn I P Hs Ln L Ck ch s A) : Cov I P Hs Ln Ck ch s A := by
  induction h with
  | nil => exact ⟨nofun, .nil⟩
  | file _ f ih => exact ih.file f
  | undo _ e ih => obtain ⟨_, z⟩ := ih.tail; exact e ▸ (NodeO.split (F := .const box N hP) z.2.toO).1.arch.1 ▸ z
#print axioms Syn.cov
end CompiledCircuits
