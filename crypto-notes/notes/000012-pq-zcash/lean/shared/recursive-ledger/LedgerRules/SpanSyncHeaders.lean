import LedgerRules.SpanSyncSchedule
import LedgerRules.SpanStampSalt
import CompactSync.CompactHeaderBind
/-! The syncing node as one program (row rule, labels, salts, depth and cap by parameter), indexed by its entries; headers fix the ledger. No oracle. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.Codec List
abbrev En3 := EntC × W4 × LedgerRules.Bytes
/-- a proof's label is the epoch of each body that names it -/
def labels (P : Par) (G : GrpC) (x : EntC) : Bool := !x.2.1 || ((cblkC P).parse x.2.2).any fun y => (y.txs.zip y.ix).all fun z => G[z.2]?.any (·.1 == z.1.x.toNat)
/-- the salt of compact proof j is entry 2^13 - 1 of the marked table (a copy of entry 0 unless the table is full); whole stamps keep saltTop -/
def salts (bl : LedgerRules.Bytes → LedgerRules.Bytes) (G : GrpC) (O : Owed) (A : List Ask) : Bool := G.zipIdx.all (fun g => saltTop (⟨[], (stmU (gatherA O g.2)).table.take 8192⟩, bl g.1.2)) && (A.drop G.length).all fun q => saltTop (q.1, bl q.2)
/-- the node's last anchor is the last real word of the marked table, and no bound passes it (not the salt) -/
theorem salt_real {O : Owed} {j} (p : ∀ q ∈ O, q.2.table <+: (gatherA O q.1).2) (z : (gatherA O j).2 ≠ []) : let a := gatherA O j
    (stmU a).table[a.2.length - 1]? = a.2.getLast? ∧ ∀ c ∈ a.1, c.2 ≤ a.2.length := by
  have := length_pos_iff.2 z
  refine ⟨by rw [stmU, stmM, fillT, append_assoc, getElem?_append_left (by omega), getLast?_eq_getElem?], fun c m => ?_⟩
  obtain ⟨_, a, b⟩ := mem_flatMap.1 m; obtain ⟨w, a1, rfl⟩ := mem_map.1 a; obtain ⟨_, -, rfl⟩ := mem_map.1 b; obtain ⟨a2, e⟩ := mem_filter.1 a1
  exact beq_iff_eq.1 e ▸ (p w a2).length_le
variable (I : Inst) (P : Par) (Hs : Hist) (sch : Sched) (at' : ℕ → ℕ) (L : ℕ → Lim) (Lb : LaneB W4) (Ck : ℕ → Ask → Bool) (bl : LedgerRules.Bytes → LedgerRules.Bytes) (deep : ℕ) (cap : ℕ → ℕ)
/-- The step; deep = best header's length less the reorg limit, cap = the row's cell cap for whole stamps -/
def fileH (G : GrpC) (s : St W4 (Hs.S W4) × Lb.S) (xs : List En3) : Option (OutC (Hs.re (sch s.1.n).2) lane_ × Lb.S) := let n := s.1.n; let Q := P.re (sch n).1
  if (range xs.length).all (fun i => at' (n + i) = at' n) && xs.all (labels Q G ·.1) then
    (fileNA I.o Q (Hs.re (sch n).2) (L n) (Ck n) stmU Lb deep (cap n) G s xs).filter fun r => salts bl G r.1.owed r.1.asked else none
/-- es = the entries (header words, form, bytes, lane) of the blocks held, newest first -/
inductive SynH : List En3 → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List (ℕ × Ask) → Prop
  | nil : SynH [] [] (genesis I.o P Hs, Lb.init) []
  | file {es ch s A G xs r} : SynH es ch s A → fileH I P Hs sch at' L Lb Ck bl deep cap G s xs = some r → SynH (xs.reverse ++ es) (r.1.ch ++ ch) (r.1.s.1, r.2) (r.1.asked.map (s.1.n, ·) ++ A)
  | undo {x es b ch s s0 A} : SynH (x :: es) (b :: ch) s A → (archS I.o P Hs sch (ch.map (mb I.o))).st = s0.1 → LaneRun I.o P Lb (es.map (·.2.2)) ch s0.2 → SynH es ch s0 A
variable {I P Hs sch at' L Lb Ck bl deep cap}
theorem fileH_ok {G s xs r} (h : fileH I P Hs sch at' L Lb Ck bl deep cap G s xs = some r) : (∀ i < xs.length, at' (s.1.n + i) = at' s.1.n) ∧ salts bl G r.1.owed r.1.asked = true ∧
    fileNA I.o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) (L s.1.n) (Ck s.1.n) stmU Lb deep (cap s.1.n) G s xs = some r := by
  obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨h, z⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨fun i l => of_decide_eq_true (all_eq_true.1 (Bool.and_eq_true_iff.1 a).1 i (mem_range.2 l)), z, h⟩
/-- the premise of span_sync -/
theorem SynH.syn {es ch s A} (h : SynH I P Hs sch at' L Lb Ck bl deep cap es ch s A) : SynS I P Hs sch at' L Lb Ck (es.map (·.2.2)) ch s A := by
  induction h with
  | nil => exact .nil
  | file _ f ih => rw [map_append, map_reverse]; exact .file ih (fileH_ok f).1 (fileH_ok f).2.2
  | undo _ a b ih => exact .undo ih a b
def bods (b : Blk W4 × List Mint) : List (Body W4) × List Mint := (b.1.flatten.map (·.1), b.2)
/-- what the header's root covers: a function of the bytes and the block -/
def view (o : LedgerRules.Ops W4) (P : Par) (x : EntC) (b : Blk W4 × List Mint) : CBlk :=
  ⟨(bods b).1, replicate (bods b).1.length 0, if x.2.1 then (((cblkC P).parse x.2.2).map (·.ds)).getD [] else (b.1.zip (evs P x.2.2)).map (stampW P o), b.2⟩
def Tied (o : LedgerRules.Ops W4) (P : Par) (x : EntC) (b : Blk W4 × List Mint) : Prop := (∀ s : St W4 Unit, (headC o P s (view o P x b)).2 = x.1.2) ∧ ((bods b).1.length < 2 ^ 32 → (cblkC P).ok (view o P x b))
theorem entry_tied {o L Ck G x} {r t : OutC Hs lane_} (e : entry o P Hs L lane_ Ck G r x = .ok t) : ∃ b, t.ch = b :: r.ch ∧ Tied o P x b := by
  unfold entry at e; split at e <;> rename_i f
  · cases h : stepC o P Hs L lane_ G r.s x.1 x.2.2 with
    | error => rw [h] at e; cases e
    | ok z =>
      rw [h] at e; cases e; refine ⟨_, rfl, ?_⟩
      unfold stepC at h; split at h; · cases h
      split at h; · cases h
      rename_i y p _ k e
      split at h; swap; · cases h
      split at h; · cases h
      split at h <;> cases h
      rename_i d; obtain ⟨_, -, b⟩ := Option.bind_eq_some_iff.1 e; have w := cblk_ok.1 (enc_parse _ p).1
      simp only [Tied, view, bods, flat1, (res_len b).1, f, p, ite_true, Option.map_some, Option.getD_some]
      exact ⟨fun _ => (congrArg Prod.snd d :), fun _ => cblk_ok.2 ⟨w.1, ⟨length_replicate, fun j m => eq_of_mem_replicate m ▸ by decide⟩, w.2.2⟩⟩
  · cases u : checkTop o P Hs L lane_ Ck r.s x.1 x.2.2 with
    | error => rw [u] at e; cases e
    | ok z =>
      rw [u] at e; cases e; refine ⟨_, rfl, ?_⟩
      obtain ⟨h, d⟩ := (checkBlock_ok ..).1 (checkTop_ok.1 u).1
      unfold checkBytes at h; split at h; · cases h
      split at h; · cases h
      split at h; swap; · cases h
      split at h; · cases h
      split at h; swap; · cases h
      rename_i ws _ a _ l c _ _ _ _ _
      cases h; cases mapM_res c; have w := (blkC_ok P).1 (enc_parse _ a).1
      have v : (l.map (·.1)).zip (evs P x.2.2) = l := by
        simp only [evs, a, Option.map_some, Option.getD_some, map_map]; rw [zip_map']; exact map_id _
      simp only [Tied, view, bods, f, v, Bool.false_eq_true, ite_false] at d ⊢
      refine ⟨fun s => (congrArg Prod.snd (head_same s l _ _)).trans (congrArg Prod.snd d :), fun n => cblk_ok.2 ⟨⟨n, fun b m => ?_⟩, ⟨length_replicate, fun j m => eq_of_mem_replicate m ▸ by decide⟩, by simpa using w.1.1, w.2⟩⟩
      obtain ⟨y, m1, rfl⟩ := mem_map.1 m; obtain ⟨_, p, m2⟩ := mem_flatten.1 m1; obtain ⟨q, p1, rfl⟩ := mem_map.1 p
      exact ((packC_ok P).1 (w.1.2 _ (mem_map_of_mem p1))).1.2 _ (mem_map_of_mem m2)
variable {F : Fam I.o P Hs}
variable (F) in
inductive Heads : List EntC → List (Blk W4 × List (Mt W4)) → Prop
  | nil : Heads [] []
  | cons {x es b ch} : Heads es ch → Tied I.o (P.re (F.sch ch.length).1) x b → Heads (x :: es) (b :: ch)
theorem foldH {G z L Ck ch} : ∀ {xs es : List EntC} {r r' : OutC (Hs.re z.2) lane_}, xs.foldlM (entryA I.o (P.re z.1) (Hs.re z.2) L lane_ Ck G) r = .ok r' →
    (∀ i < xs.length, F.sch ((r.ch ++ ch).length + i) = z) → Heads F es (r.ch ++ ch) → Heads F (xs.reverse ++ es) (r'.ch ++ ch)
  | [], _, _, _, h, _, k => by cases h; exact k
  | x :: xs, es, r, r', h, w, k => by
    rw [foldlM_cons] at h
    cases e : entryA I.o (P.re z.1) (Hs.re z.2) L lane_ Ck G r x with
    | error => rw [e] at h; cases h
    | ok t =>
      rw [e] at h; obtain ⟨b, a, c⟩ := entry_tied e
      rw [reverse_cons, append_assoc]
      refine foldH h (fun i l => ?_) (a ▸ .cons k (by erw [show F.sch (r.ch ++ ch).length = z from w 0 (Nat.succ_pos _)]; exact c))
      rw [a, cons_append, length_cons, Nat.add_right_comm]; exact w (i + 1) (Nat.succ_lt_succ l)
variable (u : ∀ t t', at' t = at' t' → F.sch t = F.sch t')
include u
theorem SynH.heads {es ch s A} (h : SynH I P Hs F.sch at' L Lb Ck bl deep cap es ch s A) : Heads F (es.map (·.1)) ch := by
  induction h with
  | nil => exact .nil
  | undo _ _ _ ih => cases ih; assumption
  | @file _ ch s _ G xs r k f0 ih =>
    obtain ⟨w, -, h⟩ := fileH_ok f0; have n := (k.syn.node u).2.1.n
    unfold fileNA at h; split at h; swap; cases h
    obtain ⟨t, f, h⟩ := Option.bind_eq_some_iff.1 h
    split at h; swap; cases h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    replace f := toOpt f; unfold fileA at f
    generalize e : foldlM (m := Except Rej) _ _ _ = y at f; cases y with
    | error => cases f
    | ok t =>
      simp only [Except.bind] at f; split at f; swap; cases f
      cases f; rw [map_append, map_reverse]
      have := foldH (ch := ch) e (fun i l => u _ _ (by show at' (ch.length + i) = _; rw [← n]; exact w i (by simpa using l))) ih
      exact this
/-- the held state is the replay of the chain -/
theorem SynH.state {es ch s A} (h : SynH I P Hs F.sch at' L Lb Ck bl deep cap es ch s A) : (archS I.o P Hs F.sch (ch.map (mb I.o))).st = s.1 := (h.syn.node u).2.1.toO.split.1.arch.1
omit u
/-- same bodies and mints, any anchors and borders: same state -/
theorem same_state {o Ln} (hP : P.Ok) {s s' t : NdC Hs Ln} {b c ms} (a : applyL o P Hs Ln s b ms = .ok s') (a2 : applyL o P Hs Ln s c ms = .ok t)
    (e : c.flatten.map (·.1) = b.flatten.map (·.1)) : s' = t := by
  have n : ∀ z ∈ c.flatten, z.2 ∈ s.1.ancs ∧ z.1.x.toNat ≤ P.x z.2.1 := fun z m => by
    have a := a2; simp only [applyL, bind_ok] at a; obtain ⟨_, -, _, -, _, h, -⟩ := a
    have u := ((apply_iff hP).1 h).2.1 z m
    simp only [St.cks, forall_mem_cons] at u
    exact ⟨contains_iff_mem.1 u.2.2.2.2.2.2.2.1, of_decide_eq_true u.2.2.2.2.2.2.1⟩
  exact Except.ok.inj ((reform hP a e n).symm.trans (reform hP a2 rfl n))
theorem NodeS.same {c d ch s} (h : NodeS F c ch s) : ∀ {ch' s'}, NodeS F d ch' s' → ch.map bods = ch'.map bods → s = s' := by
  induction h with
  | nil => intro _ _ k e; cases k; rfl; cases e
  | cons _ a _ ih =>
    intro _ _ k e; cases k with
    | nil => cases e
    | cons k b =>
      obtain ⟨e, f⟩ := cons.inj e; cases ih k f; obtain ⟨e, rfl⟩ := Prod.mk.inj e
      exact congrArg Prod.fst (same_state (F.ok _) a b e.symm)
variable (F) in
/-- the calls behind the roots -/
def headCl : List EntC → List (Blk W4 × List (Mt W4)) → List HeaderBytes.Cl
  | x :: es, b :: ch => let Q := P.re (F.sch ch.length).1; cmpCl I.o Q (view I.o Q x b) ++ headCl es ch
  | _, _ => []
theorem Heads.bind (n : LedgerRules.ChainCircuits.NumInj I.o) {es ch} (h : Heads F es ch) : ∀ {es' ch'}, Heads F es' ch' → es.map (·.1.2) = es'.map (·.1.2) → (∀ b ∈ ch ++ ch', (bods b).1.length < 2 ^ 32) →
    ch.map bods = ch'.map bods ∨ ∃ c ∈ headCl F es ch, ∃ d ∈ headCl F es' ch', c ≠ d ∧ I.o.H c.1 c.2 = I.o.H d.1 d.2 := by
  induction h with
  | nil => intro _ _ k e _; cases k; exact .inl rfl; cases e
  | cons _ a ih =>
    intro _ _ k e z; cases k with
    | nil => cases e
    | cons k b =>
      obtain ⟨e, f⟩ := cons.inj e
      obtain q | ⟨c, x, d, y, v⟩ := ih k f fun _ m => z _ (mem_append.2 ((mem_append.1 m).imp (.tail _) (.tail _))); swap
      · exact .inr ⟨c, mem_append_right _ x, d, mem_append_right _ y, v⟩
      have l := congrArg length q; simp only [length_map] at l
      simp only [headCl]; rw [← l] at b ⊢
      exact (headC_bind n (F.ok _) (a.2 (z _ (.head _))) (b.2 (z _ (mem_append_right _ (.head _)))) ((a.1 ⟨0, [], [], [], (), []⟩).trans (e.trans (b.1 ⟨0, [], [], [], (), []⟩).symm))).imp
        (fun w => cons_eq_cons.2 ⟨Prod.ext w.1 w.2.2, q⟩) fun ⟨c, x, d, y, v⟩ => ⟨c, mem_append_left _ x, d, mem_append_left _ y, v⟩
/-- One header chain, one ledger, with no proof read: two nodes (any forms, checks, depths) under the same roots hold the same bodies, mints and pool state, or two calls behind the roots collide -/
theorem SynH.same (n : LedgerRules.ChainCircuits.NumInj I.o) (u : ∀ t t', at' t = at' t' → F.sch t = F.sch t') {L' Lb' Ck' bl' deep' cap' es ch s A es' ch' s' A'} (h : SynH I P Hs F.sch at' L Lb Ck bl deep cap es ch s A)
    (k : SynH I P Hs F.sch at' L' Lb' Ck' bl' deep' cap' es' ch' s' A') (e : es.map (·.1.1.2) = es'.map (·.1.1.2)) (z : ∀ b ∈ ch ++ ch', (bods b).1.length < 2 ^ 32) :
    (ch.map bods = ch'.map bods ∧ s.1 = s'.1) ∨ ∃ c ∈ headCl F (es.map (·.1)) ch, ∃ d ∈ headCl F (es'.map (·.1)) ch', c ≠ d ∧ I.o.H c.1 c.2 = I.o.H d.1 d.2 :=
  ((h.heads u).bind n (k.heads u) (by rw [map_map, map_map]; exact e) z).imp_left fun q => ⟨q, (h.syn.node u).2.1.same (k.syn.node u).2.1 q⟩
/-- a live step (salted, under the cap) is a file of one whole block with its header -/
theorem SynH.live {es ch s A hd lb x b s'} (E : 0 < (P.re (sch s.1.n).1).E) (h : SynH I P Hs sch at' L Lb Ck bl deep cap es ch s A) (a : nodeTop I.o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) (L s.1.n) Lb (Ck s.1.n) s hd lb x = .ok (s', b))
    (c : ∀ q ∈ askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x, q.1.cells.length ≤ cap s.1.n ∧ saltTop (q.1, bl q.2) = true) :
    SynH I P Hs sch at' L Lb Ck bl deep cap (((hd.1, false, x), hd.2, lb) :: es) (b :: ch) s' ((askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x).map (s.1.n, ·) ++ A) := by
  obtain ⟨a, w, l⟩ := (withLane_ok ..).1 a
  exact SynH.file (G := []) (xs := [((hd.1, false, x), hd.2, lb)]) (r := (⟨(s'.1, ()), [b], [], askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x⟩, s'.2)) h (by
    have e : fileA I.o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) (L s.1.n) lane_ (Ck s.1.n) stmU [] (s.1, ()) [(hd.1, false, x)] = .ok ⟨(s'.1, ()), [b], [], askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x⟩ := by
      simp only [fileA, foldlM_cons, foldlM_nil, entryA, entry, Bool.false_eq_true, ite_false]; erw [a]; simp only [Except.map, append_nil]; rfl
    refine (if_pos (by simp [labels])).trans (Option.filter_eq_some_iff.2 ⟨?_, Bool.and_eq_true_iff.2 ⟨rfl, all_eq_true.2 fun q m => (c q m).2⟩⟩)
    unfold fileNA; rw [if_pos (by simpa using Nat.succ_le_of_lt E)]; erw [e]
    simp only [Except.toOption, Option.bind_some]; rw [if_pos (by simpa using fun a b m => (c (a, b) m).1)]
    simp only [map_cons, map_nil, reverse_singleton, zip_cons_cons, zip_nil_right, LedgerRules.ChainCircuits.lanes]; rw [if_pos w.2]; erw [l]; rfl)
#print axioms SynH.same
#print axioms SynH.live
#print axioms salt_real
end CompiledCircuits
