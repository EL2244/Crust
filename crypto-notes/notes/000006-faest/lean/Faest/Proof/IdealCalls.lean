import Faest.Proof.IdealBase
import Faest.Proof.TreeMuReal
import Faest.Proof.TreeMuValid
import Faest.Proof.SimCount
/-! The expansion of an opening as a program that asks for cipher blocks. -/
namespace Faest.Ideal.Calls
open Prog hiding pure bind
open Ctx

/-- A query names a key, a tweak and a counter. -/
abbrev BQ (l : Nat) := BitVec l × Nat × Nat
abbrev Blk (l : Nat) : Sig := ⟨BQ l, fun _ => Block⟩

section
variable {l : Nat} {S : Sig} {α β : Type}

/-- Answer by forward calls at `iv ⊞ (t, j)`. -/
def enc (iv : Block) (p : Prog (Blk l) α) : Prog (S.cipher l 128) α :=
  p.lift (S := Blk l) fun q => ask (S := S.cipher l 128) (.inr ⟨true, q.1, ivAdd iv q.2.1 q.2.2⟩)

def ev (e : BitVec l → Block → Block) (iv : Block) (p : Prog (Blk l) α) : Prog S α :=
  p.lift (S := Blk l) fun q => .pure (e q.1 (ivAdd iv q.2.1 q.2.2))

theorem given_enc (iv) (p : Prog (Blk l) α) (E : Cipher l 128) : (enc (S := S) iv p).given E = ev E.enc iv p := by
  unfold enc given ev; rw [lift_lift]; rfl

theorem ev_bind (e iv) (p : Prog (Blk l) α) (f : α → Prog (Blk l) β) :
    ev (S := S) e iv (p.bind f) = (ev e iv p).bind fun a => ev e iv (f a) := lift_bind _ _ _

theorem ev_mapList {γ : Type} {e iv} {f : γ → Prog (Blk l) α} {g : γ → α} {xs : List γ}
    (h : ∀ x ∈ xs, ev (S := S) e iv (f x) = .pure (g x)) : ev (S := S) e iv (mapList f xs) = .pure (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mapList, ev_bind, h x (.head _), pure_bind', ev_bind, ih fun y hy => h y (.tail _ hy)]; rfl

theorem calls_enc {iv} {p : Prog (Blk l) α} {n} (h : p.AtMost (fun _ => true) n) : (enc (S := S) iv p).Calls n :=
  AtMost.lift (S := Blk l) (fun _ => atMost_ask (S := S.cipher l 128) _) h

theorem asks_enc (iv) (p : Prog (Blk l) α) (P : S.Q → Bool) : (enc (S := S) iv p).Asks P 0 :=
  atMost_lift_zero (S := Blk l) (fun _ => atMost_ask (S := S.cipher l 128) _) p

/-- `P` holds of the output and the list of queries, oldest first, on every path. -/
def Tr (P : α → List (BQ l) → Prop) : Prog (Blk l) α → Prop
  | .pure a => P a []
  | .unif _ k => ∀ i, Tr P (k i)
  | .query q k => ∀ r, Tr (fun a u => P a (q :: u)) (k r)

theorem Tr.mono {P Q : α → List (BQ l) → Prop} {p} (h : Tr P p) (hPQ : ∀ a u, P a u → Q a u) : Tr Q p := by
  induction p generalizing P Q with
  | pure a => exact hPQ _ _ h
  | unif m k ih => exact fun i => ih i (h i) hPQ
  | query q k ih => exact fun r => ih r (h r) fun _ _ => hPQ _ _

theorem Tr.bind {P : α → List (BQ l) → Prop} {Q : β → List (BQ l) → Prop} {p} {f : α → Prog (Blk l) β}
    (h : Tr P p) (hf : ∀ a u, P a u → Tr (fun b v => Q b (u ++ v)) (f a)) : Tr Q (p.bind f) := by
  induction p generalizing P Q with
  | pure a => exact hf _ _ h
  | unif m k ih => exact fun i => ih i (h i) hf
  | query q k ih => exact fun r => ih r (h r) fun a u hu => hf a (q :: u) hu

theorem Tr.atMost {p : Prog (Blk l) α} {n} (h : Tr (fun _ u => u.length ≤ n) p) : p.AtMost (fun _ => true) n := by
  induction p generalizing n with
  | pure a => trivial
  | unif m k ih => exact fun i => ih i (h i)
  | query q k ih =>
    have pos : ∀ {p : Prog (Blk l) α}, Tr (fun _ u => (q :: u).length ≤ n) p → 1 ≤ n := by
      intro p; induction p with
      | pure a => exact id
      | unif m k ih => exact fun h => ih 0 (h 0)
      | query q k ih => exact fun h => ih 0 ((h 0).mono fun _ _ h => by simp at *; omega)
    exact ⟨pos (h 0), fun r => ih r ((h r).mono fun _ _ h => by simp at *; omega)⟩

theorem Tr.all {P : α → Prop} {p : Prog (Blk l) α} (h : Tr (fun a _ => P a) p) : All P p := by
  induction p with
  | pure a => exact h
  | unif m k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun r => ih r (h r)

/-- The queries of a loop are the concatenation of those of its steps. -/
theorem Tr.mapList {γ : Type} {f : γ → Prog (Blk l) α} {P : γ → α → Prop} {U : γ → α → List (BQ l)} {xs : List γ}
    (h : ∀ x ∈ xs, Tr (fun a u => P x a ∧ u = U x a) (f x)) :
    Tr (fun as u => as.length = xs.length ∧ (∀ xa ∈ xs.zip as, P xa.1 xa.2) ∧
      u = (xs.zip as).flatMap fun xa => U xa.1 xa.2) (mapList f xs) := by
  induction xs with
  | nil => exact ⟨rfl, by simp, rfl⟩
  | cons x xs ih =>
    refine (h x (.head _)).bind fun a u hu => (ih fun y hy => h y (.tail _ hy)).bind fun as v hv => ?_
    refine ⟨by simp [hv.1], fun xa hx => ?_, by simp [hu.2, hv.2.2]⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hu.1
    · exact hv.2.1 _ hx

theorem flatMap_zip_fst {γ δ : Type} {xs : List γ} {as : List α} (h : as.length = xs.length) (U : γ → List δ) :
    ((xs.zip as).flatMap fun xa => U xa.1) = xs.flatMap U := by
  rw [← List.flatMap_map (f := Prod.fst), List.map_fst_zip (by omega)]

/-- The queries of one PRG call. -/
def keyed (k : BitVec l) (t m : Nat) : List (BQ l) := (prgSet t m).map fun s => (k, s)

def prgB (k : BitVec l) (t m : Nat) : Prog (Blk l) (BitVec m) :=
  (mapList (ask (S := Blk l)) (keyed k t m)).bind fun bs => .pure (join m 0 bs)

theorem tr_prgB (k : BitVec l) (t m : Nat) : Tr (fun _ u => u = keyed k t m) (prgB k t m) := by
  have := Tr.mapList (f := ask (S := Blk l)) (P := fun _ _ => True) (U := fun x _ => [x]) (xs := keyed k t m)
    fun _ _ _ => ⟨trivial, rfl⟩
  refine this.bind fun a u hu => ?_
  show u ++ [] = _
  rw [hu.2.2, flatMap_zip_fst hu.1 fun x => [x]]; simp

theorem keyed_length (k : BitVec l) (t m : Nat) : (keyed k t m).length = nblk m := by simp [keyed, prgSet]
theorem keyed_snd (k : BitVec l) (t m : Nat) : (keyed k t m).map (·.2) = prgSet t m := by simp [keyed, Function.comp_def]
theorem mem_keyed {k : BitVec l} {t m : Nat} {q} : q ∈ keyed k t m ↔ q.1 = k ∧ q.2.1 = t ∧ q.2.2 < nblk m := by
  obtain ⟨a, b, c⟩ := q
  simp only [keyed, List.mem_map, mem_prgSet, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, h1, h2⟩ => by subst h2; exact ⟨h1.symm, h⟩, fun ⟨h1, h⟩ => ⟨(b, c), h, h1.symm, rfl⟩⟩
end

variable (C : Ctx) {S : Sig}

theorem ev_prgB (E : C.Ciph) (iv k t m) : ev (S := S) E.enc iv (prgB k t m) = .pure ((C.withE E).prg k iv t m) := by
  rw [prgB, ev_bind, ev_mapList (g := fun q => E.enc q.1 (ivAdd iv q.2.1 q.2.2)) fun _ _ => rfl,
    ← sr_join00 (C := C.withE E)]
  simp [keyed, realBlocks, ev, Function.comp_def]

def expandB (M : Nat → Bool) : List Nat → Array C.Key → Prog (Blk C.P.lam) (Array C.Key)
  | [], k => .pure k
  | α :: l, k => if M α then expandB M l k else
      (prgB (k.getD α 0) α (2 * C.P.lam)).bind fun s => expandB M l
        ((k.setIfInBounds (2 * α + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * α + 2) (s.extractLsb' C.P.lam _))

def openedB (δ : C.Chal) (nodes : List C.Key) : Prog (Blk C.P.lam) (Array C.Key) :=
  expandB C (C.hidden δ) (List.range (C.P.L - 1))
    (((C.revealed δ).zip nodes).foldl (init := C.noKeys) fun k an => k.setIfInBounds an.1 an.2)

/-- Bits that a leaf key produces. -/
def leafBits : Nat := (if C.P.em then 2 else 4) * C.P.lam

def leafB (uh : BitVec (3 * C.P.lam)) (i : Nat) (r : C.Key) : Prog (Blk C.P.lam) (C.Key × C.Com) :=
  if C.P.em then (prgB r (i + C.P.L - 1) _).bind fun c => .pure (r, c)
  else (prgB r (i + C.P.L - 1) (4 * C.P.lam)).bind fun s =>
    .pure (s.extractLsb' 0 _, (C.leafHash uh (s.extractLsb' 0 _) (s.extractLsb' C.P.lam _)).setWidth _)

def leavesB (uh : BitVec (3 * C.P.lam)) (k : Array C.Key) : Prog (Blk C.P.lam) (List (List (C.Key × C.Com))) :=
  mapList (fun i => mapList (fun j => leafB C uh i (k.getD (C.P.pos i j) 0)) (List.range (C.P.N i))) (List.range C.P.tau)

def streamsB (lv : List (List (C.Key × C.Com))) : Prog (Blk C.P.lam) (List (List C.Stream)) :=
  mapList (fun li => mapList (fun sc => prgB sc.1 (li.2 + 2 ^ 31) _) li.1) lv.zipIdx

def lvB (uh : BitVec (3 * C.P.lam)) (δ : C.Chal) (nodes : List C.Key) : Prog (Blk C.P.lam) (List (List (C.Key × C.Com))) :=
  (openedB C δ nodes).bind (leavesB C uh)

/-- All that `verify` computes with the cipher. -/
def openB (uh : BitVec (3 * C.P.lam)) (δ : C.Chal) (nodes : List C.Key) :
    Prog (Blk C.P.lam) (List (List (C.Key × C.Com)) × List (List C.Stream)) :=
  (lvB C uh δ nodes).bind fun lv => (streamsB C lv).bind fun R => .pure (lv, R)

section values
variable (E : C.Ciph) (iv : Block)

theorem ev_openedB (δ nodes) :
    ev (S := S) E.enc iv (openedB C δ nodes) = .pure ((C.withE E).openedKeys iv δ nodes) := by
  unfold openedB openedKeys expandTree
  show ev _ _ (expandB C _ _ ?k) = .pure (List.foldl _ ?k (List.range (C.P.L - 1)))
  generalize List.foldl _ C.noKeys _ = k
  generalize List.range (C.P.L - 1) = l
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [expandB, List.foldl_cons]
    show _ = Prog.pure (List.foldl _ (if C.hidden δ a = true then _ else _) _)
    split
    · exact ih _
    · rw [ev_bind, ev_prgB]; exact ih _

theorem ev_leafB (uh i r) : ev (S := S) E.enc iv (leafB C uh i r) = .pure ((C.withE E).leafCommit uh iv i r) := by
  unfold leafB leafCommit
  show _ = Prog.pure (if C.P.em = true then _ else _)
  split <;> rw [ev_bind, ev_prgB] <;> rfl

theorem ev_leavesB (uh k) : ev (S := S) E.enc iv (leavesB C uh k) = .pure ((C.withE E).leaves uh iv k) :=
  ev_mapList fun _ _ => ev_mapList fun _ _ => ev_leafB C E iv _ _ _

theorem ev_streamsB (lv) : ev (S := S) E.enc iv (streamsB C lv) = .pure ((C.withE E).streams iv lv) :=
  ev_mapList fun _ _ => ev_mapList fun _ _ => ev_prgB C E iv _ _ _

theorem ev_lvB (uh δ nodes) : ev (S := S) E.enc iv (lvB C uh δ nodes) =
    .pure ((C.withE E).leaves uh iv ((C.withE E).openedKeys iv δ nodes)) := by
  rw [lvB, ev_bind, ev_openedB, pure_bind', ev_leavesB]

theorem ev_openB (uh δ nodes) : ev (S := S) E.enc iv (openB C uh δ nodes) =
    let lv := (C.withE E).leaves uh iv ((C.withE E).openedKeys iv δ nodes)
    .pure (lv, (C.withE E).streams iv lv) := by
  rw [openB, ev_bind, ev_lvB, pure_bind', ev_bind, ev_streamsB]; rfl
end values

/-! ### The queries -/

def nodeOffs (δ : C.Chal) : List (Nat × Nat) :=
  ((List.range (C.P.L - 1)).filter (!C.hidden δ ·)).flatMap fun α => prgSet α (2 * C.P.lam)
def rowOffs (t : Nat → Nat) (m : Nat) : List (Nat × Nat) :=
  (List.range C.P.tau).flatMap fun i => (List.range (C.P.N i)).flatMap fun _ => prgSet (t i) m
/-- The pairs of tweak and counter, in order; they depend on `δ` only. -/
def offs (δ : C.Chal) : List (Nat × Nat) :=
  nodeOffs C δ ++ rowOffs C (· + C.P.L - 1) (leafBits C) ++ rowOffs C (· + 2 ^ 31) C.P.lhat

theorem tr_expandB (M : Nat → Bool) (l : List Nat) (k) :
    Tr (fun _ u => u.map (·.2) = (l.filter (!M ·)).flatMap fun α => prgSet α (2 * C.P.lam)) (expandB C M l k) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [expandB]; split
    · exact (ih _).mono fun _ _ h => by simp [*]
    · exact (tr_prgB ..).bind fun _ u hu => (ih _).mono fun _ _ h => by simp [*, keyed_snd]

theorem tr_leafB (uh i r) :
    Tr (fun a u => (C.P.em = true → a.1 = r) ∧ u = keyed r (i + C.P.L - 1) (leafBits C)) (leafB C uh i r) := by
  unfold leafB leafBits; split
  · exact (tr_prgB ..).bind fun _ u hu => ⟨fun _ => rfl, by simp [*, Params.ncom]⟩
  · exact (tr_prgB ..).bind fun _ u hu => ⟨fun h => absurd h ‹_›, by simp [*]⟩

/-- Keys of the leaves of vector `i`. -/
def rowKeys (k : Array C.Key) (i : Nat) : List C.Key := (List.range (C.P.N i)).map fun j => k.getD (C.P.pos i j) 0

theorem tr_leavesB (uh k) : Tr (fun lv u => lv.length = C.P.tau ∧
    (∀ li ∈ lv.zipIdx, li.1.length = C.P.N li.2 ∧ (C.P.em = true → li.1.map (·.1) = rowKeys C k li.2)) ∧
    u = (List.range C.P.tau).flatMap fun i => (rowKeys C k i).flatMap fun r => keyed r (i + C.P.L - 1) (leafBits C))
    (leavesB C uh k) := by
  refine (Tr.mapList (P := fun i (l : List (C.Key × C.Com)) => l.length = C.P.N i ∧ (C.P.em = true → l.map (·.1) = rowKeys C k i))
    (U := fun i _ => (rowKeys C k i).flatMap fun r => keyed r (i + C.P.L - 1) (leafBits C)) fun i _ => ?_).mono
    fun lv u ⟨h1, h2, h3⟩ => ⟨by simpa using h1, fun li hl => h2 (li.2, li.1) ?_, ?_⟩
  · refine (Tr.mapList fun j _ => tr_leafB C uh i (k.getD (C.P.pos i j) 0)).mono fun l u ⟨h1, h2, h3⟩ =>
      ⟨⟨by simpa using h1, fun he => ?_⟩, ?_⟩
    · refine List.ext_getElem (by simpa [rowKeys] using h1) fun j hj _ => ?_
      have hj : j < l.length := by simpa using hj
      have := h2 (j, l[j]) (List.mem_iff_getElem.2 ⟨j, by simp at *; omega, by simp⟩) he
      simpa [rowKeys] using this
    · rw [h3, flatMap_zip_fst h1 fun j => keyed (k.getD (C.P.pos i j) 0) (i + C.P.L - 1) (leafBits C)]
      simp [rowKeys, List.flatMap_map]
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact List.mem_iff_getElem.2 ⟨j, by simp at hj h1 ⊢; omega, by simp⟩
  · rw [h3]; exact flatMap_zip_fst h1 fun i => (rowKeys C k i).flatMap fun r => keyed r (i + C.P.L - 1) (leafBits C)

theorem tr_streamsB (lv) : Tr (fun _ u => u = lv.zipIdx.flatMap fun li =>
    (li.1.map (·.1)).flatMap fun r => keyed r (li.2 + 2 ^ 31) C.P.lhat) (streamsB C lv) := by
  refine (Tr.mapList (P := fun _ _ => True) (U := fun (li : List (C.Key × C.Com) × Nat) _ =>
    (li.1.map (·.1)).flatMap fun r => keyed r (li.2 + 2 ^ 31) C.P.lhat) fun li _ => ?_).mono fun R u ⟨h1, _, h3⟩ => ?_
  · refine (Tr.mapList (P := fun _ _ => True) (U := fun (sc : C.Key × C.Com) _ => keyed sc.1 (li.2 + 2 ^ 31) C.P.lhat)
      fun sc _ => (tr_prgB ..).mono fun _ _ h => ⟨trivial, h⟩).mono fun l u ⟨h1, _, h3⟩ => ⟨trivial, ?_⟩
    rw [h3, flatMap_zip_fst h1 fun sc : C.Key × C.Com => keyed sc.1 (li.2 + 2 ^ 31) C.P.lhat, List.flatMap_map]
  · rw [h3]; exact flatMap_zip_fst h1 fun li : List (C.Key × C.Com) × Nat =>
      (li.1.map (·.1)).flatMap fun r => keyed r (li.2 + 2 ^ 31) C.P.lhat

/-- The queries for keys `ks i` under the tweaks `t i`. -/
def rows (ks : Nat → List C.Key) (t : Nat → Nat) (m : Nat) : List (BQ C.P.lam) :=
  (List.range C.P.tau).flatMap fun i => (ks i).flatMap fun r => keyed r (t i) m

theorem rows_snd {ks : Nat → List C.Key} (h : ∀ i < C.P.tau, (ks i).length = C.P.N i) (t m) :
    (rows C ks t m).map (·.2) = rowOffs C t m := by
  simp only [rows, rowOffs, List.map_flatMap, keyed_snd]
  refine congrArg List.flatten (List.map_congr_left fun i hi => congrArg List.flatten ?_)
  simp [List.map_const', h i (by simpa using hi)]

/-- Nodes that are not hidden, then `N i` leaf keys and `N i` seeds for each vector; for FAEST-EM these are the same. -/
theorem tr_openB (uh δ nodes) : Tr (fun _ u => ∃ (u0 : List (BQ C.P.lam)) (ks ks' : Nat → List C.Key),
    u0.map (·.2) = nodeOffs C δ ∧ (∀ i < C.P.tau, (ks i).length = C.P.N i ∧ (ks' i).length = C.P.N i ∧
      (C.P.em = true → ks' i = ks i)) ∧
    u = u0 ++ rows C ks (· + C.P.L - 1) (leafBits C) ++ rows C ks' (· + 2 ^ 31) C.P.lhat) (openB C uh δ nodes) := by
  unfold openB lvB
  rw [bind_assoc']
  refine (tr_expandB ..).bind fun k u0 h0 => (tr_leavesB C uh k).bind fun lv u1 ⟨h1, h2, h3⟩ =>
    (tr_streamsB C lv).bind fun R u2 h4 => ⟨u0, rowKeys C k, fun i => (lv.getD i []).map (·.1), h0, fun i hi => ?_, ?_⟩
  · have := h2 (lv[i], i) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    have e : lv.getD i [] = lv[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h1 ▸ hi)]
    simp only [e]
    exact ⟨by simp [rowKeys], by simpa using this.1, this.2⟩
  · rw [h3, h4, List.append_nil, List.append_assoc]
    congr 2
    refine congrArg List.flatten (List.ext_getElem (by simp [h1]) fun i hi _ => ?_)
    have hi : i < lv.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem tr_offs (uh δ nodes) : Tr (fun _ u => u.map (·.2) = offs C δ) (openB C uh δ nodes) :=
  (tr_openB C uh δ nodes).mono fun _ _ ⟨_, _, _, h0, h, e⟩ => by
    rw [e, List.map_append, List.map_append, h0, rows_snd C fun i hi => (h i hi).1, rows_snd C fun i hi => (h i hi).2.1, offs]

theorem length_flatMap_const {α β : Type} {l : List α} {f : α → List β} {n : Nat} (h : ∀ a, (f a).length = n) :
    (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.succ_mul]; omega

theorem nodeOffs_length (δ) : (nodeOffs C δ).length ≤ (C.P.L - 1) * nblk (2 * C.P.lam) := by
  rw [nodeOffs, length_flatMap_const fun _ => prgSet_length ..]
  exact Nat.mul_le_mul_right _ (by simpa using List.length_filter_le _ (List.range (C.P.L - 1)))

variable {C}

theorem rowOffs_length (hP : ParamsOK C.P) (t m) : (rowOffs C t m).length = C.P.L * nblk m := by
  rw [← Params.sum_N hP, rowOffs]
  generalize List.range C.P.tau = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_flatMap_const fun _ => prgSet_length ..]
    simp [Nat.add_mul]

theorem offs_length (hP : ParamsOK C.P) (δ) : (offs C δ).length ≤ C.W := by
  have := nodeOffs_length C δ
  simp only [offs, List.length_append, rowOffs_length hP, W, leafBits, Nat.mul_add]; omega

theorem openB_count (hP : ParamsOK C.P) (uh δ nodes) : (openB C uh δ nodes).AtMost (fun _ => true) C.W :=
  ((tr_offs C uh δ nodes).mono fun _ _ h => by
    have := offs_length hP δ; rwa [← h, List.length_map] at this).atMost

theorem openedB_count (δ nodes) :
    (openedB C δ nodes).AtMost (fun _ => true) ((C.P.L - 1) * nblk (2 * C.P.lam)) :=
  ((tr_expandB ..).mono fun _ _ h => by
    have := nodeOffs_length C δ; rwa [nodeOffs, ← h, List.length_map] at this).atMost

theorem prgB_count {l} (k : BitVec l) (t m) : (prgB k t m).AtMost (fun _ => true) (nblk m) :=
  ((tr_prgB k t m).mono fun _ _ h => by rw [h, keyed_length]; exact Nat.le_refl _).atMost

end Faest.Ideal.Calls
