import LedgerRules.ReadSession
import LedgerRules.SessionRows
import LedgerRules.HeaderBinding
/-! The read session on the recursive design's chain with slot hQuad: checks from headers, their binding, an honest server, reorgs. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ReadSession
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.HeaderBytes LedgerRules.ChainCircuits.PrunedWindows List
/-- a block: bodies, mint leaves, the other words under the header's tree, the block hash -/
structure Bk where
  blk : Blk W4
  (ms rest : List W4)
  id : W4
structure Ev where
  id : W4 := .z
  path : Path W4 Bool := []
  row : Row W4 U Bool := ⟨[], [], [], []⟩
  (nw nm nl : Nat := 0)
  aux : List W4 := []
/-- the wallet's keys; rc, dOk, dEv are Disc: receipts in the last block of a chain, the check under a header, the honest evidence -/
structure Keys (N : Type) where
  (cm mk' : N → W4)
  mine : N → Bool
  chg : Body W4 → List N
  rc : List Bk → List N
  dOk : W4 → N → List W4 → Bool
  dEv : List Bk → N → List W4
variable {N : Type} [DecidableEq N] (o : Ops W4) (P : Par) (cv : Bool) (d m M : Nat) (k : Keys N)
def Bk.txs (B : Bk) : List (Body W4) := B.blk.flatten.map (·.1)
def Bk.ws (B : Bk) : List W4 := B.txs.map (wtxid o P · .z)
def Bk.lv (B : Bk) : List W4 := B.blk.leaves ++ B.ms
def Bk.hd (B : Bk) : W4 × W4 × W4 := (B.id, root o DomainTagNumber.nd P.dI B.lv, blkRoot o (B.ws o P) B.rest B.lv.length)
def vsK (c : List Bk) : List (View W4) := c.map fun B => B.blk.view o P B.ms
def filesK (c : List Bk) : Nat → List W4 := setOf P false (vsK o P c)
def shows (n : N) (t : Nat) (y : Body W4) : Bool :=
  y.pairs.any fun g => pick P false t (t / P.E) (y.x.toNat, g) == some (nfAt o P (k.mk' n) (t / P.E))
instance (b : Body W4) : Decidable (b.wf P) := by unfold Body.wf; infer_instance
def outK (b e : Nat) : Bool := (e + 1) * P.E + P.lag + M < b
/-- hs: (hash, leaf root, body root) of each block; lk: the links (opens_sound) -/
def okK (hs : List (W4 × W4 × W4)) (lk : Nat → W4) : Fact N (Body W4) Ev → Bool
  | .found n t x => hs[t]?.any fun h => x.id == h.1 && k.dOk h.2.2 n x.aux
  | .cred n t x => hs[t]?.any fun h => decide (x.id = h.1 ∧ k.mine n = true ∧ k.cm n ≠ zero o ∧ x.path.length = P.dI ∧
      (val o).climb DomainTagNumber.nd (k.cm n) x.path = h.2.1)
  | .own n t y x => hs[t]?.any fun h => decide (x.id = h.1 ∧ y.wf P ∧ (x.nw < 2^64 ∧ x.nm < 2^64 ∧ x.nl < 2^64) ∧
      blkHas o h.2.2 x.nw x.nm x.nl (wtxid o P y .z) x.path = true ∧ shows o P k n t y = true)
  | .row n e x => outK P M hs.length e && decide (RowK o P cv d m lk (kaOf (val o) cv (k.mk' n)) e x.row)
  | .mem n e x => outK P M hs.length e && decide (MemK o P cv d lk (nfAt o P (k.mk' n) e) e x.row)
  | .miss .. => false
/-- pd = (padded turns, fork); rows are valid from the turn on, read in Sync from turn + M -/
def envH (hs : List (W4 × W4 × W4)) (lk : Nat → W4) (beta : Bool) (pd : Nat × Nat) : Env N (Body W4) Ev :=
  { E := P.E, b := hs.length, out := outK P M hs.length, ok := okK o P cv d m 0 k hs lk, beta, pad := pd.1, fork := pd.2
    chg y := (k.chg y).filter fun n => k.mine n && decide (k.cm n ∈ y.leaves) }
variable (c : List Bk)
def envK := envH o P cv d m M k (c.map (·.hd o P)) (chQuad o false (filesK o P c))
def worldK : World N (Body W4) where
  Lf n t := ∃ B, c[t]? = some B ∧ k.mine n = true ∧ k.cm n ∈ B.lv
  Rc n t := ∃ B, c[t]? = some B ∧ k.mine n = true ∧ k.cm n ∈ B.lv ∧ n ∈ k.rc (c.take (t+1))
  Rd n t := ∃ B, c[t]? = some B ∧ k.mine n = true ∧ k.cm n ∈ B.lv ∧ n ∈ k.rc (c.take (t+1))   -- Rd = Rc: every receipt is listed by Disc
  Sp n t y := ∃ B, c[t]? = some B ∧ y ∈ B.txs ∧ shows o P k n t y = true
def topC (nw nm nl : Nat) (r : W4) : Safe.Call W4 := (DomainTagNumber.wh, [(val o).pk (.ofNat nw) (.ofNat nm) (.ofNat nl) 0, r])
/-- calls of the core's hash: the blocks', a fact's; calls of the file hash: the files', a fact's -/
def chainC1 : List (Safe.Call W4) := c.flatMap fun B => rootCalls o DomainTagNumber.nd P.dI B.lv ++
  topC o (B.ws o P).length B.rest.length B.lv.length (tree o DomainTagNumber.wb (B.ws o P ++ B.rest)) ::
  (treeC o DomainTagNumber.wb (B.ws o P ++ B.rest) ++ B.txs.flatMap (bodyCl P o .z))
def factC1 : Fact N (Body W4) Ev → List (Safe.Call W4)
  | .cred n _ x => climbCalls o DomainTagNumber.nd (k.cm n) x.path
  | .own _ _ y x => topC o x.nw x.nm x.nl ((val o).climb DomainTagNumber.wb (wtxid o P y .z) x.path) ::
      ((climbIn o DomainTagNumber.wb (wtxid o P y .z) x.path).map (DomainTagNumber.wb, ·) ++ bodyCl P o .z y)
  | _ => []
def chainC2 := filesCQuad o false (filesK o P c) (P.x c.length)
def factC2 : Fact N (Body W4) Ev → List (Safe.Call W4) | .row _ _ x | .mem _ _ x => rowCQuad o d x.row | _ => []
/-- what Apply and the codec give -/
structure Fit : Prop where
  blk : ∀ B ∈ c, (∀ y ∈ B.txs, y.wf P) ∧ ((B.ws o P).length < 2^64 ∧ B.rest.length < 2^64 ∧ B.lv.length < 2^64) ∧ B.lv.length ≤ 2^P.dI
  file : ∀ e, (filesK o P c e).length / 3 < 4^(d+1)
  len : P.x c.length ≤ 2^24
/-- What the ledger provides (inclusion with one birth; no burn and single spend), for the wallet's notes -/
structure Led : Prop where
  born : ∀ {n t y u}, (worldK o P k c).Sp n t y → (worldK o P k c).Lf n u → u < t
  once : ∀ {n t y t' y' u}, (worldK o P k c).Lf n u → (worldK o P k c).Sp n t y → (worldK o P k c).Sp n t' y' → t = t' ∧ y = y'
def ansK : Need N → List (Fact N (Body W4) Ev)
  | .disc lo e => c.zipIdx.flatMap fun B => ((k.rc (c.take (B.2+1))).filter fun n => (lo ≤ B.2 ∧ B.2 / P.E = e) ∧ k.mine n = true ∧ k.cm n ∈ B.1.lv).map
      fun n => .found n B.2 { id := B.1.id, aux := k.dEv (c.take (B.2+1)) n }
  | .spend n e => c.zipIdx.flatMap fun B => (B.1.txs.zipIdx.filter fun y => B.2 / P.E = e ∧ shows o P k n B.2 y.1 = true).map
      fun y => .own n B.2 y.1 ⟨B.1.id, blkPath o (B.1.ws o P) B.1.rest y.2, ⟨[], [], [], []⟩, (B.1.ws o P).length, B.1.rest.length, B.1.lv.length, []⟩
  | .leaf n t => (c[t]?.toList.filter fun B => k.mine n = true ∧ k.cm n ∈ B.lv).map
      fun B => .cred n t { id := B.id, path := pathOf o DomainTagNumber.nd P.dI B.lv (B.lv.idxOf (k.cm n)) }
  | .file n e => let g := nfAt o P (k.mk' n) e; let s := serveQuad o d m (filesK o P c) (kaOf (val o) cv (k.mk' n)) e; let ks := sortW o (filesK o P c e)
      if outK P M c.length e && k.mine n then
        [if g ∈ filesK o P c e then .mem n e { row := s (ks.idxOf g + 1) } else .row n e { row := s (ks.takeWhile (o.lt · g)).length }] else []
def srvK : Srv N (Body W4) Ev := ⟨fun _ => false, fun _ => ansK o P cv d m M k c⟩
def getK (F : List (Fact N (Body W4) Ev)) (n : N) (e : Nat) : Row W4 U Bool :=
  (F.findSome? fun | .row n' e' x => if n' = n ∧ e' = e then some x.row else none | _ => none).getD ⟨[], [], [], []⟩

variable {o P cv d m M k c} {be : Bool} {pd : Nat × Nat}
theorem hd_any {t : Nat} {f : W4 × W4 × W4 → Bool} : (c.map (·.hd o P))[t]?.any f = true ↔ ∃ B : Bk, c[t]? = some B ∧ f (B.hd o P) = true := by
  rw [getElem?_map]; cases c[t]? <;> simp
theorem in_iff {n e} : (worldK o P k c).In (envK o P cv d m M k c be pd) n e ↔ nfAt o P (k.mk' n) e ∈ filesK o P c e := by
  rw [filesK, mem_setOf]
  constructor
  · rintro ⟨t, y, ⟨B, hB, my, s⟩, rfl⟩
    obtain ⟨g, mg, s⟩ := any_eq_true.1 s
    obtain ⟨z, mz, rfl⟩ := mem_map.1 my
    exact ⟨(t, z.1.x.toNat, g), mem_flatMap.2 ⟨(B.blk.view o P B.ms, t), mem_zipIdx_iff_getElem?.2 (by simp [vsK, hB]),
      mem_map_of_mem (mem_flatMap.2 ⟨z, mz, mem_map_of_mem mg⟩)⟩, eq_of_beq s⟩
  · rintro ⟨a, ma, p⟩
    obtain ⟨⟨u, t⟩, mu, ma⟩ := mem_flatMap.1 ma
    obtain ⟨_, mg, rfl⟩ := mem_map.1 ma
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ mem_zipIdx_iff_getElem?.1 mu)
    obtain ⟨z, mz, mg⟩ := mem_flatMap.1 mg
    obtain ⟨g, mh, rfl⟩ := mem_map.1 mg
    obtain rfl : t / P.E = e := Classical.byContradiction fun q => by simp [pick, q] at p
    exact ⟨t, z.1, ⟨B, hB, mem_map_of_mem mz, any_eq_true.2 ⟨g, mh, beq_iff_eq.2 p⟩⟩, rfl⟩
theorem out_lt {b e} (h : outK P M b e = true) : e < P.x b := by
  have := of_decide_eq_true h; exact (Nat.le_div_iff_mul_le E_pos).2 (by show (e+1) * P.E ≤ _; omega)
theorem worldK_ok (l : Led o P k c) : (worldK o P k c).Ok (envK o P cv d m M k c be pd) where
  pos := E_pos
  rc := fun ⟨B, a, b, e, _⟩ => ⟨B, a, b, e⟩
  rd := id
  chg := fun ⟨B, a, b, _⟩ h => by
    have := (mem_filter.1 h).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨z, mz, rfl⟩ := mem_map.1 b
    exact ⟨B, a, this.1, mem_append_left _ (mem_flatMap.2 ⟨z, mz, this.2⟩)⟩
  lt := fun ⟨_, a, _⟩ => by simpa [envK, envH] using (List.getElem?_eq_some_iff.1 a).1
  sp := fun s f => ⟨l.born s f, let ⟨_, a, _⟩ := s; by simpa [envK, envH] using (List.getElem?_eq_some_iff.1 a).1⟩
  once := l.once
  out := fun h => by have := of_decide_eq_true h; exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) (Nat.le_of_lt this)
/-- REORG: c and c' share j blocks -/
def Fact.below (E j : Nat) : Fact N (Body W4) Ev → Prop
  | .found _ t _ | .cred _ t _ | .own _ t _ _ => t < j | .row _ e _ | .mem _ e _ | .miss _ e => (e + 1) * E ≤ j
section
variable {c' : List Bk} {j : Nat} (h : c.take j = c'.take j)
include h
theorem at_eq {t} (l : t < j) : c[t]? = c'[t]? := by have := congrArg (·[t]?) h; simpa [getElem?_take, l] using this
theorem world_agree {t} (l : t < j) (n y) : ((worldK o P k c).Rc n t ↔ (worldK o P k c').Rc n t) ∧
    ((worldK o P k c).Lf n t ↔ (worldK o P k c').Lf n t) ∧ ((worldK o P k c).Sp n t y ↔ (worldK o P k c').Sp n t y) := by
  have : c.take (t+1) = c'.take (t+1) := by have := congrArg (take (t+1)) h; rwa [take_take, take_take, Nat.min_eq_left l] at this
  simp only [worldK, at_eq h l, this, and_self]
theorem files_agree {e} (l : (e + 1) * P.E ≤ j) : filesK o P c e = filesK o P c' e := by
  have : ∀ c : List Bk, filesK o P c e = filesK o P (c.take j) e := fun c => by
    by_cases q : j ≤ c.length
    · rw [filesK, set_split false _ j e (by simpa [vsK] using q), filesK, vsK, vsK, map_take]
      refine append_left_eq_self.2 ?_
      simp only [setFrom, reverse_eq_nil_iff, filterMap_eq_nil_iff]
      intro a ma
      have := (Nat.le_div_iff_mul_le E_pos).2 (Nat.le_trans l (hfrom_lt ma).1)
      simp [pick, show a.1 / P.E ≠ e by omega]
    · rw [take_of_length_le (by omega)]
  rw [this c, this c', h]
theorem ok_keep (len : c.length ≤ c'.length) {f} (b : f.below P.E j) (a : (envK o P cv d m M k c be pd).ok f = true) :
    (envK o P cv d m M k c' be pd).ok f = true := by
  have lk : ∀ e, e * P.E ≤ j → chQuad o false (filesK o P c) e = chQuad o false (filesK o P c') e := fun e => by
    induction e with
    | zero => intro; rw [chQuad, chQuad]
    | succ e ih => intro l; rw [chQuad, chQuad, files_agree h l, show nxt false e = e from rfl, ih (by rw [Nat.add_mul] at l; omega)]
  cases f <;> simp only [envK, envH, okK, getElem?_map, Fact.below, Bool.and_eq_true, decide_eq_true_eq, length_map, outK] at a b ⊢
  iterate 3 rwa [← at_eq h b]
  · rw [RowK, ← lk _ b, ← lk _ (by rw [Nat.add_mul] at b; omega)]; exact ⟨by omega, a.2⟩
  · rw [MemK, ← lk _ b]; exact ⟨by omega, a.2⟩
  · exact a
omit h in
/-- facts that name a block fall with it; files out lie below the fork if it is less than lag deep -/
theorem ok_fall (ne : ∀ t (B B' : Bk), j ≤ t → c[t]? = some B → c'[t]? = some B' → B.id ≠ B'.id) (dp : c.length ≤ j + P.lag + 1) {f}
    (a : (envK o P cv d m M k c be pd).ok f = true) (a' : (envK o P cv d m M k c' be pd).ok f = true) : f.below P.E j := by
  cases f <;> simp only [envK, envH, okK, hd_any, Fact.below, Bool.and_eq_true, decide_eq_true_eq, length_map, outK, beq_iff_eq] at a a' ⊢
  iterate 3 exact let ⟨_, x, y⟩ := a; let ⟨_, x', y'⟩ := a'; Nat.lt_of_not_le fun l => ne _ _ _ l x x' (y.1.symm.trans y'.1)
  iterate 2 omega
  cases a
end
variable (hP : P.Ok) (ho : Gap.Ord o.lt) (sp : Split o P cv) (ft : Fit o P d c)
include hP ho sp ft
/-- BINDING. hd = Disc's soundness on this fact. -/
theorem ok_true (hn : Safe.NumInj o) {D1 D2 f} (n1 : Safe.NC o.H (zero o) D1) (n2 : Safe.NC o.H (zero o) D2)
    (c1 : chainC1 o P c ++ factC1 o P k f ⊆ D1) (c2 : chainC2 o P c ++ factC2 o d f ⊆ D2)
    (hd : ∀ n t x, f = .found n t x → (worldK o P k c).Rc n t)
    (a : (envK o P cv d m M k c be pd).ok f = true) : (worldK o P k c).Tr (envK o P cv d m M k c be pd) f := by
  rw [append_subset] at c1 c2
  have bk := fun B (t : Nat) (h : c[t]? = some B) => append_subset.1 fun y q => c1.1 (mem_flatMap.2 ⟨B, mem_of_getElem? h, (q : y ∈ _)⟩)
  cases f <;> simp only [envK, envH, okK, hd_any, Bool.and_eq_true, decide_eq_true_eq, length_map] at a
  · exact hd _ _ _ rfl
  · obtain ⟨B, h, _, mi, z, l, e⟩ := a
    have := (climb_unique o n1 c1.2 (bk B _ h).1 l e).1
    rw [getD_eq_getElem?_getD] at this
    generalize ofBits _ = i at this
    cases q : B.lv[i]? <;> rw [q] at this
    · exact (z this).elim
    · exact ⟨B, h, mi, this ▸ mem_of_getElem? q⟩
  · obtain ⟨B, h, _, wf, sz, e, s⟩ := a
    have f := ft.blk B (mem_of_getElem? h)
    have ⟨u1, u2⟩ := cons_subset.1 (bk B _ h).2; have ⟨v1, v2⟩ := cons_subset.1 c1.2
    rw [append_subset] at u2 v2
    rcases blkHas_sound hn f.2.1 sz e with ⟨_, q⟩ | ⟨x, mx, y, my, ne, q⟩ | ⟨x, mx, y, my, ne, q⟩
    · obtain ⟨y, my, q⟩ := mem_map.1 (mem_of_getElem? q)
      exact ⟨B, h, (body_bind hn hP.on hP.C.1 (f.1 y my) wf (fun a ma b mb => n1.inj a (u2.2 (mem_flatMap.2 ⟨y, my, ma⟩)) b (v2.2 mb)) q).1 ▸ my, s⟩
    · cases mem_singleton.1 mx; cases mem_singleton.1 my; exact (ne (n1.args v1 u1 q).2).elim
    · exact (ne (n1.args (v2.1 (mem_map_of_mem mx)) (u2.1 (mem_map_of_mem my)) q).2).elim
  · exact fun i => a.2.absent hP ho n2 c2.1 (out_lt a.1) c2.2 (sp .. ▸ in_iff.1 i)
  · exact in_iff.2 (a.2.mem hP n2 c2.1 (out_lt a.1) c2.2)
  · cases a
/-- the honest server; ns: no word of the wallet is a sentinel; dc: Disc's completeness -/
theorem srvK_true (en : Ends o) (ns : ∀ n, k.mine n = true → k.cm n ≠ zero o ∧ ∀ e, e < P.x c.length →
      nfAt o P (k.mk' n) e ≠ zero o ∧ nfAt o P (k.mk' n) e ≠ oneQuad (val o))
    (dc : ∀ n t (B : Bk), c[t]? = some B → n ∈ k.rc (c.take (t+1)) → k.dOk (B.hd o P).2.2 n (k.dEv (c.take (t+1)) n) = true) :
    (srvK o P cv d m M k c).True (envK o P cv d m M k c be pd) (worldK o P k c) := by
  have good : ∀ q, ∀ f ∈ ansK o P cv d m M k c q, fits (envK o P cv d m M k c be pd) q f = true ∧
      (envK o P cv d m M k c be pd).ok f = true ∧ (worldK o P k c).Tr (envK o P cv d m M k c be pd) f := fun q f mf => by
    cases q with
    | disc lo e =>
      obtain ⟨⟨B, t⟩, mB, mf⟩ := mem_flatMap.1 mf; obtain ⟨n, mn, rfl⟩ := mem_map.1 mf
      have h := mem_zipIdx_iff_getElem?.1 mB; have ⟨r, q⟩ := mem_filter.1 mn; have q := of_decide_eq_true q
      exact ⟨decide_eq_true q.1, hd_any.2 ⟨B, h, Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, dc n t B h r⟩⟩, B, h, q.2.1, q.2.2, r⟩
    | spend n e =>
      obtain ⟨⟨B, t⟩, mB, mf⟩ := mem_flatMap.1 mf; obtain ⟨⟨y, i⟩, mn, rfl⟩ := mem_map.1 mf
      have h := mem_zipIdx_iff_getElem?.1 mB; have ⟨r, q⟩ := mem_filter.1 mn; have q := of_decide_eq_true q
      have r := mem_zipIdx_iff_getElem?.1 r; have f := ft.blk B (mem_of_getElem? h)
      exact ⟨decide_eq_true ⟨rfl, q.1⟩, hd_any.2 ⟨B, h, decide_eq_true ⟨rfl, f.1 y (mem_of_getElem? r), f.2.1,
        blkHas_path (getElem?_map.trans (congrArg _ r)), q.2⟩⟩, B, h, mem_of_getElem? r, q.2⟩
    | leaf n t =>
      obtain ⟨B, mB, rfl⟩ := mem_map.1 mf
      have ⟨h, q⟩ := mem_filter.1 mB; have q := of_decide_eq_true q; have h := Option.mem_toList.1 h
      have l := idxOf_lt_length_of_mem q.2
      have := climb_pathOf o DomainTagNumber.nd P.dI _ _ l (Nat.lt_of_lt_of_le l (ft.blk B (mem_of_getElem? h)).2.2)
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem l, getElem_idxOf] at this
      exact ⟨decide_eq_true ⟨rfl, rfl⟩, hd_any.2 ⟨B, h, decide_eq_true ⟨rfl, q.1, (ns n q.1).1, pathOf_length .., this⟩⟩, B, h, q⟩
    | file n e =>
      simp only [ansK] at mf
      split at mf
      case isFalse => cases mf
      next q =>
      have ⟨ou, mi⟩ := Bool.and_eq_true_iff.1 q
      have l := out_lt ou; have := ft.len; have s := (ns n mi).2 e l
      have ou' : outK P 0 (c.map (·.hd o P)).length e = true := by simp only [outK, length_map, decide_eq_true_eq] at *; omega
      cases mem_singleton.1 mf
      split
      · next i => exact ⟨decide_eq_true ⟨rfl, rfl⟩, Bool.and_eq_true_iff.2 ⟨ou', decide_eq_true (serveQuad_mem hP (by omega) (ft.file e) i s.1 s.2)⟩, in_iff.2 i⟩
      · next i =>
        have r := serveQuad_row (m := m) (cv := cv) (ka := kaOf (val o) cv (k.mk' n)) hP ho (show e < 2^24 by omega) (ft.file e)
        simp only [sp (k.mk' n)] at r
        exact ⟨decide_eq_true ⟨rfl, rfl⟩, Bool.and_eq_true_iff.2 ⟨ou', decide_eq_true (r i ((en _).1 s.1) ((en _).2 s.2))⟩, mt in_iff.1 i⟩
  refine ⟨fun _ => rfl, fun _ q f u => .inl (good q f u), fun _ n t lo ⟨B, h, a, b, r⟩ l => ?_, fun _ q _ _ _ u => (good q _ u).2.2,
    fun _ n e ⟨t, y, ⟨B, h, my, s⟩, q⟩ => ?_,
    fun _ n t ⟨B, h, q⟩ => ne_nil_of_mem (mem_map_of_mem (mem_filter.2 ⟨Option.mem_toList.2 h, decide_eq_true q⟩)),
    fun _ n e _ ⟨_, _, mi, _⟩ ou => ?_⟩
  · have mf : _ ∈ ansK o P cv d m M k c (.disc lo (t / P.E)) := mem_flatMap.2 ⟨(B, t), mem_zipIdx_iff_getElem?.2 h,
      mem_map_of_mem (mem_filter.2 ⟨r, decide_eq_true ⟨⟨l, rfl⟩, a, b⟩⟩)⟩
    exact ⟨_, mf⟩
  · obtain ⟨i, hi⟩ := getElem?_of_mem my
    exact ne_nil_of_mem (mem_flatMap.2 ⟨(B, t), mem_zipIdx_iff_getElem?.2 h,
      mem_map_of_mem (mem_filter.2 ⟨(mem_zipIdx_iff_getElem? (x := (y, i))).2 hi, decide_eq_true ⟨q, s⟩⟩)⟩)
  · have ou : outK P M c.length e = true := by simpa [envK, envH] using ou
    simp [srvK, ansK, ou, mi]
omit ho sp ft in
/-- Rows feed the check: position j holds note nt j; the cache has its rows from birth to x -/
theorem rows_feed {F : List (Fact N (Body W4) Ev)} (ok : ∀ f ∈ F, (envK o P cv d m M k c be pd).ok f = true) {R x} (hx : x < 2^62) {ps : Ps W4}
    (nt : Nat → N) (l : ps.length = P.C) (hm : P.C ≤ m) (le : nReads false x ps ≤ R)
    (h : ∀ y ∈ ps.zipIdx, y.1.1 = true → y.1.2.1 = k.mk' (nt y.2) ∧ ∀ e, y.1.2.2.toNat ≤ e → e < x → (nt y.2, e) ∈ rows F) :
    let rs := feed o cv d m R (fun j => getK F (nt j)) x ps
    rs.map Row.shape = (hQuad P false cv d m R).shape ∧ P.ok (chkQuad (val o) P false cv d m (chQuad o false (filesK o P c) x) (.ofNat x) ps rs) = true := by
  refine feed_ok hP hx l hm le fun y my t e a b => ?_
  obtain ⟨f, mf, q⟩ := mem_filterMap.1 ((h y my t).2 e a b)
  unfold getK
  cases z : findSome? _ F with
  | none => have := findSome?_eq_none_iff.1 z f mf; cases f <;> cases q; simp at this
  | some r =>
    obtain ⟨g, mg, u⟩ := exists_of_findSome?_eq_some z
    cases g <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at u
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := u
    rw [(h y my t).1]; exact of_decide_eq_true (Bool.and_eq_true_iff.1 (ok _ mg)).2
omit hP ft in
theorem rows_build (en : Ends o) {R x} {ps : Ps W4} (le : nReads false x ps ≤ R) (h : ∀ p ∈ ps, p.1 = true → ∃ n, p.2.1 = k.mk' n ∧
    ∀ e, p.2.2.toNat ≤ e → e < x → ¬ (worldK o P k c).In (envK o P cv d m M k c be pd) n e ∧ nfAt o P p.2.1 e ≠ zero o ∧ nfAt o P p.2.1 e ≠ oneQuad (val o)) :
    (buildQuad o P false cv d m R (filesK o P c) x ps).isSome = true := buildQuad_from ho le fun p mp t e a b => by
  obtain ⟨n, q, r⟩ := h p mp t
  simp only [sp p.2.1]
  exact ⟨fun i => (r e a b).1 (in_iff.2 (q ▸ i)), (en _).1 (r e a b).2.1, (en _).2 (r e a b).2.2⟩
end LedgerRules.ReadSession
#print axioms LedgerRules.ReadSession.ok_true
#print axioms LedgerRules.ReadSession.srvK_true
#print axioms LedgerRules.ReadSession.rows_feed
#print axioms LedgerRules.ReadSession.ok_keep
