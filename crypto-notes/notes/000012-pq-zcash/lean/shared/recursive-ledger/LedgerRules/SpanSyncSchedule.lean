import LedgerRules.SpanNodeSchedule
import LedgerRules.BoundedSeal
import CompactSync.BoundedSyncEnd
/-! The syncing node under a schedule: a file lies in one row and is checked under it. No oracle. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {I : Inst} {P : Par} {Hs : Hist} {ch : List (Blk W4 × List (Mt W4))}
variable (I P Hs) in
/-- SynA by height; A = (first height of the file, pair that Ck was asked) -/
inductive SynS (sch : Sched) (at' : ℕ → ℕ) (L : ℕ → Lim) (Lb : LaneB W4) (Ck : ℕ → Ask → Bool) : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List (ℕ × Ask) → Prop
  | nil : SynS sch at' L Lb Ck [] [] (genesis I.o P Hs, Lb.init) []
  | file {ls ch s A deep cap G xs r} : SynS sch at' L Lb Ck ls ch s A → (∀ i < List.length xs, at' (s.1.n + i) = at' s.1.n) →
      fileNA I.o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) (L s.1.n) (Ck s.1.n) stmU Lb deep cap G s xs = some r →
      SynS sch at' L Lb Ck ((xs.map (·.2.2)).reverse ++ ls) (r.1.ch ++ ch) (r.1.s.1, r.2) (r.1.asked.map (s.1.n, ·) ++ A)
  | undo {lb ls b ch s s0 A} : SynS sch at' L Lb Ck (lb :: ls) (b :: ch) s A → (archS I.o P Hs sch (ch.map (mb I.o))).st = s0.1 → LaneRun I.o P Lb ls ch s0.2 → SynS sch at' L Lb Ck ls ch s0 A
variable {F : Fam I.o P Hs} {at' : ℕ → ℕ}
theorem NodeS.lt {c s} (h : NodeS F c ch s) : NodeS F (fun t q => t < ch.length ∧ c t q) ch s := by
  induction h with
  | nil => exact .nil
  | cons h a k ih => exact .cons (ih.mono fun _ _ u => ⟨Nat.lt_succ_of_lt u.1, u.2⟩) a fun q m => ⟨h.n ▸ Nat.lt_succ_self _, k q m⟩
theorem NodeS.cons' {c s z b ms} {s' : St W4 (Hs.S W4) × Unit} (h : NodeS F c ch s) (e : F.sch s.n = z) (a : applyL I.o (P.re z.1) (Hs.re z.2) lane_ (s, ()) b ms = .ok s')
    (k : ∀ q ∈ b, c s.n (stmTop I.o (P.re z.1) s q)) : NodeS F c ((b, ms) :: ch) s'.1 := by subst e; exact .cons h a k
theorem foldS {G z a L Ck} {Z : ℕ → StmTop W4 → Prop} (u : ∀ t, at' t = a → F.sch t = z) : ∀ {xs : List EntC} {r r' : OutC (Hs.re z.2) lane_}, xs.foldlM (entryA I.o (P.re z.1) (Hs.re z.2) L lane_ Ck G) r = .ok r' →
    (∀ i < xs.length, at' (r.s.1.n + i) = a) → (∀ q ∈ r.asked, Ck q = true) ∧ NodeS F (fun t q => Z t q ∨ at' t = a ∧ Pend G.length r.asked r.owed q) (r.ch ++ ch) r.s.1 →
    (∀ q ∈ r'.asked, Ck q = true) ∧ NodeS F (fun t q => Z t q ∨ at' t = a ∧ Pend G.length r'.asked r'.owed q) (r'.ch ++ ch) r'.s.1
  | [], _, _, h, _, k => by cases h; exact k
  | x :: xs, r, r', h, w, k => by
    rw [foldlM_cons] at h
    cases e : entryA I.o (P.re z.1) (Hs.re z.2) L lane_ Ck G r x with
    | error => rw [e] at h; cases h
    | ok t =>
      rw [e] at h; obtain ⟨b, a1, a2, a3, a4, a5, a6⟩ := entry_ok e; rw [cutsA, length_map] at a6
      have w0 := w 0 (Nat.succ_pos _)
      have y : NodeS F (fun n q => Z n q ∨ at' n = a ∧ Pend G.length t.asked t.owed q) (t.ch ++ ch) t.s.1 :=
        a1 ▸ (k.2.mono fun _ _ => .imp_right (.imp_right (.imp (.mono a3) fun ⟨j, a, b⟩ => ⟨j, a, a4 b⟩))).cons' (u _ w0) a2 fun p m => .inr ⟨w0, a6 p m⟩
      refine foldS u h (fun i l => ?_) ⟨a5 k.1, y⟩
      have n : t.s.1.n = r.s.1.n + 1 := y.n.trans (by rw [a1]; exact congrArg (· + 1) k.2.n.symm)
      rw [n, Nat.add_right_comm]; exact w (i + 1) (Nat.succ_lt_succ l)
theorem lanes_re {o Q Lb} : ∀ {z l n}, lanes o (P.re Q) Lb l n z = lanes o P Lb l n z
  | [], _, _ => rfl
  | _ :: z, _, _ => by unfold LedgerRules.ChainCircuits.lanes; simp only [fun l n => @lanes_re o Q Lb z l n]; rfl
/-- SOUND: all asked pairs passed; each stamp of the chain is covered by a pair asked in its row; the lane ran -/
theorem SynS.node {L Lb Ck ls s A} (u : ∀ t t', at' t = at' t' → F.sch t = F.sch t') (h : SynS I P Hs F.sch at' L Lb Ck ls ch s A) :
    (∀ q ∈ A, Ck q.1 q.2 = true) ∧ NodeS F (fun t => SubA ((A.filter fun x : ℕ × Ask => at' x.1 = at' t).map fun x : ℕ × Ask => x.2)) ch s.1 ∧ LaneRun I.o P Lb ls ch s.2 := by
  induction h with
  | nil => exact ⟨nofun, .nil, .nil⟩
  | @undo _ _ b ch s _ _ _ e v ih =>
    obtain ⟨a, h, -⟩ := ih; generalize s.1 = t at h; generalize q : b :: ch = z at h
    cases h with | nil => cases q | cons h => cases q; exact ⟨a, e ▸ h.toO.split.1.arch.1 ▸ h, v⟩
  | @file _ ch s A _ _ G xs r k w h ih =>
    have n := ih.2.1.n
    unfold fileNA at h; split at h; swap; cases h
    obtain ⟨t, f, h⟩ := Option.bind_eq_some_iff.1 h
    split at h; swap; cases h
    rename_i d; obtain ⟨_, b, rfl⟩ := Option.map_eq_some_iff.1 h
    have l := of_decide_eq_true (Bool.and_eq_true_iff.1 d).1
    have lr := lanes_run ih.2.2 (by rw [← n]; exact lanes_re.symm.trans b)
    rw [map_snd_zip (by simp [l]), reverse_reverse, show (fun x : (W4 × LedgerRules.Bytes) × Blk W4 × List Mint => x.1.2) = (·.2) ∘ Prod.fst from rfl, ← map_map, map_fst_zip (by simp [l]), map_map] at lr
    replace f := toOpt f; unfold fileA at f
    generalize e : foldlM (m := Except Rej) _ _ _ = y at f; cases y with
    | error => cases f
    | ok t =>
      simp only [Except.bind] at f; split at f; swap; cases f
      rename_i c; cases f; simp only [Bool.and_eq_true, all_eq_true, isPrefixOf_iff_prefix, Bool.not_eq_true', isEmpty_eq_false_iff] at c
      have z := foldS (ch := ch) (fun _ => u _ _) e (by simpa using w) ⟨nofun, ih.2.1.mono fun _ _ => .inl⟩
      refine ⟨forall_mem_append.2 ⟨forall_mem_map.2 (forall_mem_append.2 ⟨c.2, z.1⟩), ih.1⟩, z.2.mono ?_, lr⟩
      rintro x q (v | ⟨p, v⟩)
      · exact v.mono (map_subset _ (filter_subset _ (subset_append_right ..)))
      refine SubA.mono (A := askedA stmU G t.owed ++ t.asked) (fun _ m => mem_map.2 ⟨_, mem_filter.2 ⟨mem_append_left _ (mem_map_of_mem m), decide_eq_true p.symm⟩, rfl⟩) ?_
      obtain v | ⟨j, a, b⟩ := v
      · exact .inl (v.mono (subset_append_right ..))
      refine .inr ⟨gatherA t.owed j, G[j].2, mem_append_left _ (mem_map.2 ⟨(G[j], j), mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem a), rfl⟩), fun y m => ?_,
        _, .head _, (c.1 _ b).2, fun _ m => mem_flatMap.2 ⟨q, mem_map.2 ⟨(j, q), mem_filter.2 ⟨b, by simp⟩, rfl⟩, mem_map_of_mem m⟩⟩
      obtain ⟨_, m1, v⟩ := mem_flatMap.1 m; obtain ⟨w, m2, rfl⟩ := mem_map.1 m1; obtain ⟨_, -, rfl⟩ := mem_map.1 v
      exact length_pos_iff.2 (c.1 _ (mem_filter.1 m2).1).1
/-- not void: a live chain is a chain of files of one whole block -/
theorem AccS.syn {sch L Lb Ck ls s A} (E : ∀ t, 0 < (P.re (sch t).1).E) (h : AccS I P Hs sch L Lb Ck ls ch s A) : SynS I P Hs sch at' L Lb Ck ls ch s A := by
  induction h with
  | nil => exact .nil
  | @cons ls ch s A hd lb x b s' _ a ih =>
    obtain ⟨a, w, l⟩ := (withLane_ok ..).1 a
    have := SynS.file (deep := 0) (cap := ((askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x).map (·.1.cells.length)).sum) (G := []) (xs := [((hd.1, false, x), hd.2, lb)])
      (r := (⟨(s'.1, ()), [b], [], askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x⟩, s'.2)) ih (by simp) (by
        have c : ∀ q ∈ askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x, q.1.cells.length ≤ _ := fun q m => le_sum_of_mem (mem_map_of_mem (f := (·.1.cells.length)) m)
        have e : fileA I.o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) (L s.1.n) lane_ (Ck s.1.n) stmU [] (s.1, ()) [(hd.1, false, x)] = .ok ⟨(s'.1, ()), [b], [], askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x⟩ := by
          simp only [fileA, foldlM_cons, foldlM_nil, entryA, entry, Bool.false_eq_true, ite_false]; erw [a]; simp only [Except.map, append_nil]; rfl
        unfold fileNA; rw [if_pos (by simpa using Nat.succ_le_of_lt (E _))]; erw [e]
        simp only [Except.toOption, Option.bind_some]; rw [if_pos (by simpa using c)]
        simp only [map_cons, map_nil, reverse_singleton, zip_cons_cons, zip_nil_right, LedgerRules.ChainCircuits.lanes]; rw [if_pos w.2]; erw [l]; rfl)
    exact this
variable {J : Im} {A : List Ask}
theorem subA_has {cut e} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (t : J.h = pq (I.cv DomainTagNumber.it)) (tp : Tops J cut) (cl : ∀ q ∈ A, ∀ o ∈ obs J cut q, J.claim e o) : ∀ q, SubA A q → HasTop I (ln e) q := by
  rintro q (⟨y, v, s1, s2⟩ | ⟨b, ev, v, p, _, mb, s1, s2⟩) c w
  · obtain ⟨z, z1, -⟩ := tp y
    exact s2 ▸ hasTop (cut := cut) n t (by simp [z1]) (by simp [lfs, z1]) (cl y v) c (s1 w)
  · cases mem_singleton.1 mb; obtain ⟨z, z1, z2⟩ := tp (stmU b, ev)
    exact (hasU n t z2 p (cl _ v _ (by simp [obs, z1])) _ (s2 c w)).imp_right fun z => .inr (by rwa [← prefix_iff_eq_take.1 s1] at z)
theorem subA_hasQ {cut p v s} (k : ∀ q ∈ A, stampQ J cut p q = true) (l : ∀ q ∈ A, (q.1.list true).length ≤ J.big * (cut q).length) (cl : ∀ q ∈ A, ∀ o ∈ obsQ J cut q, Im.claimX v s o) : ∀ q, SubA A q → HasQ I v s q := by
  rintro q (⟨y, u, s1, s2⟩ | ⟨b, ev, u, z, _, mb, s1, s2⟩) c w
  · exact s2 ▸ hasQ (I := I) (l y u) (cl y u) c (s1 w)
  · cases mem_singleton.1 mb
    exact (hasUQ z (k _ u) (cl _ u) _ (s2 c w)).imp_right fun ⟨a, x, y⟩ => ⟨a, .inl (by rwa [← prefix_iff_eq_take.1 s1] at x), y⟩
#print axioms SynS.node
#print axioms AccS.syn
end CompiledCircuits
