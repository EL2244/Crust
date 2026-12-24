import LedgerRules.QuadSlotEvidence
/-! Rows of the read session: the check of one served row, links opened from hr, cached rows as evidence. Any words. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (cv : Bool) (d m : Nat)
/-- r reads file e for key ka; lk (e + 1) = the link of file e -/
def RowK (lk : Nat → W) (ka : W) (e : Nat) (r : Row W U Bool) : Prop :=
  r.shape = shapeQuad d m ∧ r.b (val o) 0 = true ∧ r.ka (val o) d = ka ∧ r.n (val o) 1 = .ofNat e ∧ r.n (val o) 0 = .ofNat e ∧
  r.w (val o) 0 = lk e ∧ r.Wid o ∧ P.ok (rowQuad (val o) P cv d (lk (e+1)) r) = true
instance : Decidable (RowK o P cv d m lk ka e r) := by unfold RowK Row.Wid; infer_instance
/-- no order test -/
@[reducible] def anyO : Ops W := { o with lt := fun _ _ => true }
def MemK (lk : Nat → W) (g : W) (e : Nat) (r : Row W U Bool) : Prop := r.b (val o) 0 = true ∧ r.Wid o ∧
  P.ok (rowQuad (val (anyO o)) P cv d (lk (e+1)) r) = true ∧ g ∈ r.q (val o) 0 ∧ g ≠ zero o ∧ g ≠ oneQuad (val o)
instance : Decidable (MemK o P cv d lk g e r) := by unfold MemK Row.Wid; infer_instance
/-- records (prev, tops), newest first, under link c at cursor n -/
def opens : W → Nat → List (W × List W) → Bool
  | _, _, [] => true | _, 0, _ => false
  | c, n+1, r :: l => c == linkQuad (val o) r.1 (.ofNat n) (.ofNat n) r.2 && opens r.1 n l
def recsC : Nat → List (W × List W) → List (Call W)
  | n+1, r :: l => linkC o r.1 (.ofNat n) (.ofNat n) r.2 :: recsC n l | _, _ => []
def serveQuad (files : Nat → List W) (ka : W) (e i : Nat) : Row W U Bool :=
  mkRowQuad o d m (chQuad o false files e) ka (.ofNat e) (.ofNat e) false none (sortW o (files e)) i
def reflag (r : Row W U Bool) (go : Bool) (ex : Option Nat) : Row W U Bool :=
  ⟨r.ws, r.ns, (List.range (3*d+6+m)).map fun j => if j < 3*d+5 then r.b (val o) j else if j = 3*d+5 then go else ex == some (j - (3*d+6)), []⟩
def runC (get : Nat → Row W U Bool) (b j : Nat) : Bool → Nat → Rows W
  | _, 0 => [] | go, w+1 => if w < b then [] else reflag o d m (get w) go (if w ≤ b then some j else none) :: runC get b j true w
def poolC (get : Nat → Nat → Row W U Bool) (n : Nat) (l : List ((Bool × W × U) × Nat)) : Rows W :=
  l.flatMap fun y => if y.1.1 then runC o d m (get y.2) y.1.2.2.toNat y.2 false n else []
/-- the evidence made of cached rows: get j e = the row of position j in file e -/
def feed (R : Nat) (get : Nat → Nat → Row W U Bool) (n : Nat) (ps : Ps W) : Rows W := let rs := poolC o d m get n ps.zipIdx
  (List.range m).map (portQuad o false cv n ps) ++ (ps.zipIdx.map (fun y => ⟨[], [], (List.range m).map fun j => owesQuad n y.1 && j == y.2, []⟩) ++
    (rs ++ .replicate (R - rs.length) (idleQuad o d m)))
variable {o P cv d m}
theorem opens_sound {D files n0} (nc : NC o.H (zero o) D) (c2 : filesCQuad o false files n0 ⊆ D) : ∀ l n, n ≤ n0 → recsC o n l ⊆ D →
    opens o (chQuad o false files n) n l = true → ∀ i r, l[i]? = some r → i < n ∧ r.1 = chQuad o false files (n - 1 - i)
  | [], _, _, _, _, _, _, e => nomatch e
  | _ :: _, 0, _, _, h, _, _, _ => nomatch h
  | a :: l, n+1, le, c, h, i, r, e => by
    simp only [opens, Bool.and_eq_true, beq_iff_eq] at h
    rw [chQuad] at h
    have q := (List.cons.inj (nc.args (c2 (List.mem_flatMap.2 ⟨n, List.mem_range.2 le, .head _⟩)) (c (.head _)) h.1).2).1
    cases i with
    | zero => cases e; exact ⟨by omega, q.symm⟩
    | succ i =>
      have := opens_sound nc c2 l n (by omega) (fun _ x => c (.tail _ x)) (by have := h.2; rwa [← q] at this) i r e
      exact ⟨by omega, by rw [this.2]; congr 1; omega⟩
theorem leaf_open {D files n0 e} {r : Row W U Bool} (nc : NC o.H (zero o) D) (c2 : filesCQuad o false files n0 ⊆ D) (he : e < n0)
    (c1 : rowCQuad o d r ⊆ D) (ps : r.Pass o d)
    (l : chQuad o false files (e+1) = linkQuad (val o) (r.w (val o) 0) (r.n (val o) 1) (r.n (val o) 0) (r.q (val o) (d+1)) (r.n (val o) 2))
    (up : ∀ l, l < d + 1 → r.pass (val o) d l = false → o.H (tagQuad l) (r.q (val o) l) = r.pick (val o) l) :
    ∃ p, r.q (val o) 0 = four (seqQuad o (sortW o (files e))) p := by
  have c3 := fun y m' => c2 (List.mem_flatMap.2 ⟨e, List.mem_range.2 he, (m' : y ∈ _)⟩)
  rw [chQuad] at l
  have l := (nc.args (c3 _ (.head _)) (c1 (.head _)) l).2
  simp only [List.cons.injEq] at l
  obtain ⟨p, h⟩ := downQuad o d nc (fun y m' => c3 y (.tail _ m'))
    (fun l h => c1 (.tail _ (List.mem_map.2 ⟨l, List.mem_range.2 h, rfl⟩))) ps up d (Nat.le_refl _) _ 0 (Nat.le_refl _) l.2.2.symm
  exact ⟨_, h⟩
variable (hP : P.Ok)
include hP
theorem RowK.absent (ho : Gap.Ord o.lt) {D files n0 e ka r} (nc : NC o.H (zero o) D) (c2 : filesCQuad o false files n0 ⊆ D) (he : e < n0)
    (c1 : rowCQuad o d r ⊆ D) (h : RowK o P cv d m (chQuad o false files) ka e r) : finOf (val o) P cv ka (.ofNat e) ∉ files e := by
  obtain ⟨_, lv, rfl, w, _, _, _, k⟩ := h
  obtain ⟨k, ps⟩ := (rowQuad_ok o cv d hP ..).1 k
  have k := k lv
  obtain ⟨p, h⟩ := leaf_open nc c2 he c1 ps k.link k.up
  obtain ⟨j, g0, g1⟩ := gap_four o h
  exact fun q => seqQuad_excl o ho (sortW_sorted o ho _) (g0 ▸ k.lo) (g1 ▸ k.hi) ((sortW_perm o _).mem_iff.2 (w ▸ q))
theorem MemK.mem {D files n0 e g r} (nc : NC o.H (zero o) D) (c2 : filesCQuad o false files n0 ⊆ D) (he : e < n0)
    (c1 : rowCQuad o d r ⊆ D) (h : MemK o P cv d (chQuad o false files) g e r) : g ∈ files e := by
  obtain ⟨lv, _, k, q, z, u⟩ := h
  obtain ⟨k, ps⟩ := (rowQuad_ok (anyO o) cv d hP ..).1 k
  obtain ⟨p, h⟩ := leaf_open nc c2 he c1 ps (k lv).link (k lv).up
  obtain ⟨j, rfl⟩ : ∃ j, g = seqQuad o (sortW o (files e)) j := by
    simp only [h, four, List.mem_cons, List.not_mem_nil, or_false] at q; rcases q with q | q | q | q <;> exact ⟨_, q⟩
  rw [seqQuad, List.getD_eq_getElem?_getD] at *
  cases x : (zero o :: sortW o (files e))[j]? <;> rw [x] at z u
  · exact (u rfl).elim
  · exact (sortW_perm o _).mem_iff.1 ((List.mem_cons.1 (List.mem_of_getElem? x)).resolve_left z)
omit hP in
theorem serveQuad_wid {files ka e i} (he : e < 2^24) : (serveQuad o d m files ka e i).Wid o :=
  have : (UInt64.ofNat e).toNat < 2^24 := by rw [UInt64.toNat_ofNat']; omega
  ⟨this, this, (by decide : (0 : U).toNat < 2^8)⟩
theorem serveQuad_row (ho : Gap.Ord o.lt) {files ka e} (he : e < 2^24) (cap : (files e).length / 3 < 4^(d+1)) :
    let g := finOf (val o) P cv ka (.ofNat e); g ∉ files e → o.lt (zero o) g = true → o.lt g (oneQuad (val o)) = true →
    RowK o P cv d m (chQuad o false files) ka e (serveQuad o d m files ka e ((sortW o (files e)).takeWhile (o.lt · g)).length) := fun a b c => by
  have q := seqQuad_find o ho c _ _ (fun x => a ((sortW_perm o _).mem_iff.1 x)) b
  have ⟨r1, r2, r3, r4⟩ := mkRowQuad_ok o d m (c := chQuad o false files e) (ka := ka) (w := .ofNat e) (lo := .ofNat e) (go := false) (ex := none)
    (List.takeWhile_sublist _).length_le (by rw [length_sortW]; exact cap) q.1 q.2
  have ⟨s1, s2, _, s4, s5, _⟩ := mkRowQuad_more o d m (c := chQuad o false files e) (ka := ka) (w := .ofNat e) (lo := .ofNat e) (go := false) (ex := none)
    (ks := sortW o (files e)) (i := ((sortW o (files e)).takeWhile (o.lt · (finOf (val o) P cv ka (.ofNat e)))).length)
  refine ⟨s1, r1, s2, s5, s4, r2, serveQuad_wid he, (rowQuad_ok o cv d hP ..).2 ⟨fun _ => ?_, r4⟩⟩
  unfold serveQuad; rw [s2, s5, chQuad]; exact r3
theorem serveQuad_mem {files ka e g} (he : e < 2^24) (cap : (files e).length / 3 < 4^(d+1)) (a : g ∈ files e) (z : g ≠ zero o) (u : g ≠ oneQuad (val o)) :
    MemK o P cv d (chQuad o false files) g e (serveQuad o d m files ka e ((sortW o (files e)).idxOf g + 1)) := by
  have n : ∀ ks l p, nodeQuad (anyO o) ks l p = nodeQuad o ks l p := fun ks l => by
    induction l with
    | zero => exact fun _ => rfl
    | succ l ih => intro p; simp only [nodeQuad, four, ih]; rfl
  have il := List.idxOf_lt_length_of_mem ((sortW_perm o _).mem_iff.2 a)
  have sq : seqQuad o (sortW o (files e)) ((sortW o (files e)).idxOf g + 1) = g := by simp [seqQuad, List.getD_eq_getElem?_getD, il]
  generalize (sortW o (files e)).idxOf g = i at *
  have e1 : serveQuad o d m files ka e (i+1) = mkRowQuad (anyO o) d m (chQuad o false files e) ka (.ofNat e) (.ofNat e) false none (sortW o (files e)) (i+1) := by
    simp only [serveQuad, mkRowQuad, n]; rfl
  have k := fun g => mkRowQuad_ok (anyO o) d m (g := g) (c := chQuad o false files e) (ka := ka) (w := .ofNat e) (lo := .ofNat e) (go := false) (ex := none)
    (i := i + 1) il (by rw [length_sortW]; exact cap) rfl rfl
  rw [← e1, show topQuad (anyO o) (sortW o (files e)) = topQuad o (sortW o (files e)) by simp only [topQuad, four, n]] at k
  refine ⟨(k g).1, serveQuad_wid he, (rowQuad_ok (anyO o) cv d hP ..).2 ⟨fun _ => by rw [chQuad]; exact (k _).2.2.1, (k g).2.2.2⟩, ?_, z, u⟩
  have w : (serveQuad o d m files ka e (i+1)).w (val o) ((i+1) % 3 + 1) = g := (getD_range _ _ (by omega)).trans (by
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), ← sq]; congr 1; omega)
  rw [← w]
  have : (i+1) % 3 = 0 ∨ (i+1) % 3 = 1 ∨ (i+1) % 3 = 2 := by omega
  rcases this with q | q | q <;> simp [q, Row.q]
theorem reflag_ok {lk ka e r go ex} (h : RowK o P cv d m lk ka e r) : let r' := reflag o d m r go ex
    RowK o P cv d m lk ka e r' ∧ r'.go (val o) d = go ∧ ∀ j, j < m → r'.ex (val o) d j = (ex == some j) := by
  intro r'
  have b : ∀ j, j < 3*d+5 → r'.b (val o) j = r.b (val o) j := fun j l => (getD_range _ _ (by omega)).trans (if_pos l)
  have p : ∀ l, l < d + 1 → r'.pass (val o) d l = r.pass (val o) d l := fun l x => by unfold Row.pass; split; rfl; exact b _ (by omega)
  have g : ∀ k, r'.gap (val o) k = r.gap (val o) k := fun k => by unfold Row.gap; rw [b 1 (by omega), b 2 (by omega)]; rfl
  have pk : ∀ l, l < d + 1 → r'.pick (val o) l = r.pick (val o) l := fun l x => by unfold Row.pick; rw [b _ (by omega), b _ (by omega)]; rfl
  obtain ⟨s, lv, a1, a2, a3, a4, a5, k⟩ := h
  obtain ⟨k, ps⟩ := (rowQuad_ok o cv d hP ..).1 k
  have k := k lv
  refine ⟨⟨?_, (b 0 (by omega)).trans lv, a1, a2, a3, a4, a5, (rowQuad_ok o cv d hP ..).2 ⟨fun _ => ⟨k.link, g 0 ▸ k.lo, g 1 ▸ k.hi,
    fun l x y => pk l x ▸ k.up l x (p l x ▸ y)⟩, fun l x y => ps l x (p l x ▸ y)⟩⟩,
    (getD_range _ _ (by omega)).trans (by rw [if_neg (by omega), if_pos rfl]), fun j l =>
    (getD_range _ _ (by omega)).trans (by rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left])⟩
  simp only [Row.shape, Prod.mk.injEq] at s ⊢
  exact ⟨s.1, s.2.1, by simp [r', reflag], rfl⟩
theorem runC_ok {lk get hr ka b j tl} (f : Free o cv d P hr tl) : ∀ n go, (∀ e, b ≤ e → e < n → RowK o P cv d m lk ka e (get e)) →
    (∀ lv pv k, (go = true → lv = true ∧ ka = k) → (if go then pv else hr) = lk n →
      P.ok (runsQuad (val o) P cv d hr lv pv k (runC o d m get b j go n ++ tl)) = true) ∧
    (∀ r ∈ runC o d m get b j go n, (r.shape = shapeQuad d m ∧ r.Wid o) ∧ ∀ i, i < m → r.ex (val o) d i = true → i = j ∧ b < n ∧
      r.b (val o) 0 = true ∧ r.ka (val o) d = ka ∧ r.n (val o) 0 = .ofNat b) ∧
    (b < n → j < m → ∃ r ∈ runC o d m get b j go n, r.ex (val o) d j = true) ∧ (runC o d m get b j go n).length = n - b
  | 0, _, _ => ⟨fun _ _ _ _ _ => f .., nofun, nofun, by simp [runC]⟩
  | w+1, go, h => by
    rw [runC]
    by_cases q : w < b
    · rw [if_pos q]; exact ⟨fun _ _ _ _ _ => f .., nofun, by omega, by simp; omega⟩
    rw [if_neg q]
    have ⟨i1, i2, i3, i4⟩ := runC_ok (j := j) f w true fun e x y => h e x (by omega)
    have ⟨⟨s, lv, a1, _, a3, a4, a5, k⟩, s3, s6⟩ := reflag_ok hP (go := go) (ex := if w ≤ b then some j else none) (h w (by omega) (by omega))
    refine ⟨fun _ pv _ a c => ?_, List.forall_mem_cons.2 ⟨⟨⟨s, a5⟩, fun i l u => ?_⟩, fun r mr => ⟨(i2 r mr).1, fun i l u =>
      ((i2 r mr).2 i l u).imp_right (·.imp_left (by omega))⟩⟩, fun _ l => ?_, by rw [List.length_cons, i4]; omega⟩
    · rw [List.cons_append, runsQuad_cons o cv d hP, s3, a1, c, lv, a4]
      exact ⟨a, k, i1 _ _ _ (fun _ => ⟨rfl, rfl⟩) rfl⟩
    · rw [s6 i l] at u
      split at u
      · exact ⟨(Option.some.inj (eq_of_beq u)).symm, by omega, lv, a1, a3.trans (by congr 1; omega)⟩
      · cases u
    · by_cases y : w ≤ b
      · exact ⟨_, .head _, by rw [s6 j l, if_pos y]; simp⟩
      · exact (i3 (by omega) l).imp fun _ z => ⟨.tail _ z.1, z.2⟩
theorem poolC_ok {lk get n tl} (f : Free o cv d P (lk n) tl) : ∀ l : List ((Bool × W × U) × Nat),
    (∀ y ∈ l, y.1.1 = true → ∀ e, y.1.2.2.toNat ≤ e → e < n → RowK o P cv d m lk (kaOf (val o) cv y.1.2.1) e (get y.2 e)) →
    Free o cv d P (lk n) (poolC o d m get n l ++ tl) ∧
    (∀ r ∈ poolC o d m get n l, (r.shape = shapeQuad d m ∧ r.Wid o) ∧ ∀ i, i < m → r.ex (val o) d i = true → ∃ p, (p, i) ∈ l ∧ owesQuad n p = true ∧
      r.b (val o) 0 = true ∧ r.ka (val o) d = kaOf (val o) cv p.2.1 ∧ r.n (val o) 0 = .ofNat p.2.2.toNat) ∧
    (∀ y ∈ l, owesQuad n y.1 = true → y.2 < m → ∃ r ∈ poolC o d m get n l, r.ex (val o) d y.2 = true) ∧
    (poolC o d m get n l).length = nReads false n (l.map (·.1))
  | [], _ => ⟨f, nofun, nofun, rfl⟩
  | y :: l, h => by
    have ⟨b1, b2, b3, b4⟩ := poolC_ok f l fun z q => h z (.tail _ q)
    have b2' := fun r mr => And.intro (b2 r mr).1 fun i h v => ((b2 r mr).2 i h v).imp fun p z => And.intro (List.mem_cons_of_mem y z.1) z.2
    rw [poolC, List.flatMap_cons, ← poolC]
    cases s : y.1.1 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact ⟨b1, b2', List.forall_mem_cons.2 ⟨fun z => by simp [owesQuad, s] at z, b3⟩, by simpa [nReads, s] using b4⟩
    · have ⟨a1, a2, a3, a4⟩ := runC_ok hP (j := y.2) b1 n false (h y (.head _) s)
      refine ⟨fun _ _ _ => List.append_assoc .. ▸ a1 _ _ _ nofun rfl, fun r mr => (List.mem_append.1 mr).elim (fun mr =>
        ⟨(a2 r mr).1, fun i h v => ?_⟩) (b2' r), List.forall_mem_cons.2 ⟨fun z h => ?_, fun z mz u v => ?_⟩,
        by rw [List.length_append, a4, b4]; simp [nReads, s, length_reads]⟩
      · obtain ⟨rfl, u, v⟩ := (a2 r mr).2 i h v
        exact ⟨y.1, .head _, by simp [owesQuad, s, u], v⟩
      · exact (a3 (by simpa [owesQuad, s] using z) h).imp fun _ z => ⟨List.mem_append_left _ z.1, z.2⟩
      · exact (b3 z mz u v).imp fun _ z => ⟨List.mem_append_right _ z.1, z.2⟩
/-- checked rows, whoever served them, make evidence that passes under hr = lk n; no collision term -/
theorem feed_ok {lk get R n} (hx : n < 2^62) {ps : Ps W} (l : ps.length = P.C) (hm : P.C ≤ m) (le : nReads false n ps ≤ R)
    (h : ∀ y ∈ ps.zipIdx, y.1.1 = true → ∀ e, y.1.2.2.toNat ≤ e → e < n → RowK o P cv d m lk (kaOf (val o) cv y.1.2.1) e (get y.2 e)) :
    (feed o cv d m R get n ps).map Row.shape = (hQuad P false cv d m R).shape ∧
      P.ok (chkQuad (val o) P false cv d m (lk n) (.ofNat n) ps (feed o cv d m R get n ps)) = true := by
  have ⟨a1, a2, a3, a4⟩ := poolC_ok hP (idleQuad_free o cv d m hP _ (R - (poolC o d m get n ps.zipIdx).length)) _ h
  rw [List.zipIdx_map_fst] at a4; rw [← a4] at le
  have hn : n - false.toNat = n := rfl
  simp only [feed]
  generalize poolC o d m get n ps.zipIdx = rs at *
  have l1 : ((List.range m).map (portQuad o false cv n ps)).length = m := by simp
  have pz : ∀ y, y ∈ ((List.range m).map (portQuad o false cv n ps)).zipIdx ↔ y.2 < m ∧ portQuad o false cv n ps y.2 = y.1 := fun y => by
    rw [List.mem_zipIdx_iff_getElem?]; by_cases h : y.2 < m <;> simp [h]
  have pv : ∀ p i, (p, i) ∈ ps.zipIdx → owesQuad n p = true →
      portQuad o false cv n ps i = ⟨[kaOf (val o) cv p.2.1], [.ofNat (nxt false p.2.2.toNat)], [true], []⟩ := fun p i h z => by
    simp [portQuad, List.mem_zipIdx_iff_getElem?.1 h, z]
  have il : ∀ p i, (p, i) ∈ ps.zipIdx → i < m := fun p i h => by
    have := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h)).1; simp only at this; omega
  refine ⟨?_, ?_⟩
  · simp only [hQuad, List.map_append]
    congr 1
    · exact List.eq_replicate_iff.2 ⟨by simp, fun s ms => by
        simp only [List.mem_map] at ms; obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := ms
        unfold portQuad; (repeat' split) <;> rfl⟩
    congr 1
    · exact List.eq_replicate_iff.2 ⟨by simp [l], fun s ms => by
        simp only [List.mem_map] at ms; obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := ms; simp [Row.shape]⟩
    · refine List.eq_replicate_iff.2 ⟨by simp; omega, fun s ms => ?_⟩
      rcases List.mem_append.1 ms with ms | ms <;> obtain ⟨r, mr, rfl⟩ := List.mem_map.1 ms
      · exact (a2 r mr).1.1
      · rw [List.eq_of_mem_replicate mr]; simp [idleQuad, Row.shape]
  rw [chkQuad, ok_appQ, Bool.and_eq_true, outerQuad_iff o false cv hP hx, innerQuad_iff o cv d hP, List.take_left' l1, ← List.drop_drop,
    List.drop_left' l1, List.drop_left' (by simp [l]), hn]
  refine ⟨fun p mp => ?_, ⟨fun r mr => (List.mem_append.1 mr).elim (fun mr => (a2 r mr).1.2)
    fun mr => List.eq_of_mem_replicate mr ▸ idleQuad_wid o d m, a1 ..⟩, fun y my => ⟨fun t => ?_, fun r mr v => ?_⟩⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem mp
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
    have mi : (p.1, i) ∈ ps.zipIdx := List.mem_zipIdx_iff_getElem?.2 h1
    have pb : ∀ j, j < m → p.2.b (val o) j = (owesQuad n p.1 && j == i) := fun j h => by
      rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h1).1)] at h2
      simp only [List.getElem?_map, List.getElem?_zipIdx, h1, Option.map_some, Option.some.injEq, Nat.zero_add] at h2
      rw [← h2]; exact getD_range _ _ h
    refine ⟨fun z => ⟨(portQuad o false cv n ps i, i), (pz _).2 ⟨il _ _ mi, rfl⟩, by simp [pb i (il _ _ mi), z]⟩, fun y my t => ?_⟩
    obtain ⟨y1, y2⟩ := (pz y).1 my
    rw [pb _ y1, Bool.and_eq_true, beq_iff_eq] at t
    rw [← y2, t.2, pv _ _ mi t.1]
    refine ⟨rfl, rfl, ?_⟩
    show (UInt64.ofNat _).toNat ≤ _
    rw [UInt64.toNat_ofNat']; refine Nat.le_trans (Nat.mod_le ..) ?_
    exact Nat.le_refl _
  · obtain ⟨y1, y2⟩ := (pz y).1 my
    rw [← y2] at t; unfold portQuad at t
    split at t
    · next p hp =>
      split at t
      · next z => exact (a3 (p, y.2) (List.mem_zipIdx_iff_getElem?.2 hp) z y1).imp fun _ z => ⟨List.mem_append_left _ z.1, z.2⟩
      · cases t
    · cases t
  · obtain ⟨y1, y2⟩ := (pz y).1 my
    rcases List.mem_append.1 mr with mr | mr
    · obtain ⟨p, mp, z, u⟩ := (a2 r mr).2 _ y1 v
      rw [← y2, pv _ _ mp z]; exact u
    · rw [List.eq_of_mem_replicate mr, Row.ex, idleQuad_b] at v; cases v
omit hP in
/-- buildQuad answers when the files from each birth on lack the tags -/
theorem buildQuad_from (ho : Gap.Ord o.lt) {files : Nat → List W} {R n} {ps : Ps W} (le : nReads false n ps ≤ R)
    (h : ∀ p ∈ ps, p.1 = true → ∀ e, p.2.2.toNat ≤ e → e < n → let g := finOf (val o) P cv (kaOf (val o) cv p.2.1) (.ofNat e)
      g ∉ files e ∧ o.lt (zero o) g = true ∧ o.lt g (oneQuad (val o)) = true) : (buildQuad o P false cv d m R files n ps).isSome = true := by
  have run : ∀ ka b j n go, (∀ e, b ≤ e → e < n → let g := finOf (val o) P cv ka (.ofNat e)
      g ∉ files e ∧ o.lt (zero o) g = true ∧ o.lt g (oneQuad (val o)) = true) →
      ∃ rs, runQuad o P false cv d m files ka b j go n = some rs ∧ rs.length = n - b := fun ka b j n => by
    induction n with
    | zero => exact fun _ _ => ⟨[], by rw [runQuad], by simp⟩
    | succ w ih =>
      intro go h
      rw [runQuad]; split
      · exact ⟨[], rfl, by simp; omega⟩
      · obtain ⟨t, ht, l⟩ := ih true fun e x y => h e x (by omega)
        have ⟨b1, b2, b3⟩ := h w (by omega) (by omega)
        simp only
        rw [if_pos (by exact seqQuad_find o ho b3 _ _ (fun m => b1 ((sortW_perm o _).mem_iff.1 m)) b2), show nxt false w = w from rfl, ht]
        exact ⟨_, rfl, by rw [List.length_cons, l]; omega⟩
  have pool : ∀ k, ∃ rs, poolQuad o P false cv d m files n (ps.zipIdx k) = some rs ∧ rs.length = nReads false n ps := by
    clear le
    induction ps with
    | nil => exact fun _ => ⟨[], rfl, rfl⟩
    | cons p ps ih =>
      intro k
      obtain ⟨t, ht, l⟩ := ih (fun q x => h q (.tail _ x)) (k+1)
      cases s : p.1
      · exact ⟨t, by simp [poolQuad, s, ht], by simpa [nReads, s] using l⟩
      · obtain ⟨a, ha, la⟩ := run _ _ k n false (h p (.head _) s)
        exact ⟨a ++ t, by simp [poolQuad, s, ht, ha], by simp [nReads, s, la, l, length_reads]⟩
  obtain ⟨rs, e, l⟩ := pool 0
  simp [buildQuad, e, l, le]
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.feed_ok
