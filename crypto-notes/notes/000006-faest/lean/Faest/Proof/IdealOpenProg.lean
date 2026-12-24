import Faest.Proof.IdealTreeDefs
/-! The expansion of an opening, as a program that calls the PRG's cipher. -/
namespace Faest.Ideal.Tree.Open
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {α β γ : Type}

/-- Encrypt the block at (tweak, counter) under a key. -/
abbrev PQ (C : Ctx) := C.Key × Nat × Nat
abbrev PSig (C : Ctx) : Sig := ⟨PQ C, fun _ => Block⟩

/-- `Q` holds of every output with the list of queries that led to it. -/
def Runs : (α → List (PQ C) → Prop) → Prog (PSig C) α → Prop
  | Q, .pure a => Q a []
  | Q, .unif _ k => ∀ i, Runs Q (k i)
  | Q, .query q k => ∀ r, Runs (fun a l => Q a (q :: l)) (k r)

theorem Runs.mono {Q Q' : α → List (PQ C) → Prop} {p : Prog (PSig C) α} (h : Runs Q p)
    (hQ : ∀ a l, Q a l → Q' a l) : Runs Q' p := by
  induction p generalizing Q Q' with
  | pure a => exact hQ _ _ h
  | unif n k ih => exact fun i => ih i (h i) hQ
  | query q k ih => exact fun r => ih r (h r) fun a l => hQ _ _

theorem Runs.bind {Q : α → List (PQ C) → Prop} {R : β → List (PQ C) → Prop} {p : Prog (PSig C) α}
    {f : α → Prog (PSig C) β} (h : Runs Q p) (hf : ∀ a l, Q a l → Runs (fun b l' => R b (l ++ l')) (f a)) :
    Runs R (p.bind f) := by
  induction p generalizing Q R with
  | pure a => exact hf _ _ h
  | unif n k ih => exact fun i => ih i (h i) hf
  | query q k ih => exact fun r => ih r (h r) fun a l hq => hf a (q :: l) hq

theorem Runs.atMost {p : Prog (PSig C) α} {n : Nat} (h : Runs (fun _ l => l.length ≤ n) p) :
    p.AtMost (fun _ => true) n := by
  induction p generalizing n with
  | pure a => trivial
  | unif m k ih => exact fun i => ih i (h i)
  | query q k ih =>
    have one : ∀ {p : Prog (PSig C) α}, Runs (fun _ l => l.length + 1 ≤ n) p → 1 ≤ n := by
      intro p hp
      induction p with
      | pure a => exact Nat.le_trans (Nat.le_add_left _ _) hp
      | unif m k ih => exact ih 0 (hp 0)
      | query q k ih => exact ih 0 ((hp 0).mono fun _ l (h : l.length + 1 + 1 ≤ n) => by omega)
    exact atMost_query.2 ⟨fun _ => one (h 0), fun r =>
      ih r ((h r).mono fun _ l (h : l.length + 1 ≤ n) => by simp; omega)⟩

/-- The queries use offsets from `o`, in order, and satisfy `P`. -/
def Tr (o : List (Nat × Nat)) (P : PQ C → Prop) (l : List (PQ C)) : Prop :=
  (l.map (·.2)).Sublist o ∧ ∀ q ∈ l, P q

theorem Tr.nil (o P) : Tr (C := C) o P [] := ⟨List.nil_sublist _, by simp⟩
theorem Tr.append {o o' P l l'} (h : Tr (C := C) o P l) (h' : Tr o' P l') : Tr (o ++ o') P (l ++ l') :=
  ⟨by rw [List.map_append]; exact h.1.append h'.1, fun q hq => (List.mem_append.1 hq).elim (h.2 q) (h'.2 q)⟩
theorem Tr.mono {o o' P P' l} (h : Tr (C := C) o P l) (ho : o.Sublist o') (hP : ∀ q, P q → P' q) : Tr o' P' l :=
  ⟨h.1.trans ho, fun q hq => hP q (h.2 q hq)⟩

theorem runs_mapList {f : α → Prog (PSig C) β} {o : α → List (Nat × Nat)} {P} {φ : β → γ} {ψ : α → γ} {l : List α}
    (h : ∀ a ∈ l, Runs (fun b tr => Tr (o a) P tr ∧ φ b = ψ a) (f a)) :
    Runs (fun bs tr => Tr (l.flatMap o) P tr ∧ bs.map φ = l.map ψ) (mapList f l) := by
  induction l with
  | nil => exact ⟨Tr.nil _ _, rfl⟩
  | cons a l ih =>
    refine (h a (.head _)).bind fun b tr hb => (ih fun x hx => h x (.tail _ hx)).bind fun bs tr' hs => ?_
    exact ⟨by simpa using hb.1.append hs.1, by simp [hb.2, hs.2]⟩

variable (C)

def prgP (k : C.Key) (t m : Nat) : Prog (PSig C) (BitVec m) :=
  (mapList (fun tj => ask (S := PSig C) (k, tj)) (prgSet t m)).bind fun b => .pure (join m 0 b)

def treeP (S : Nat → Bool) : List Nat → Array C.Key → Prog (PSig C) (Array C.Key)
  | [], k => .pure k
  | a :: l, k => if S a then treeP S l k else (prgP C (k.getD a 0) a (2 * C.P.lam)).bind fun s =>
      treeP S l ((k.setIfInBounds (2 * a + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * a + 2) (s.extractLsb' C.P.lam _))

def leafP (uh : BitVec (3 * C.P.lam)) (i : Nat) (r : C.Key) : Prog (PSig C) (C.Key × C.Com) :=
  if C.P.em then (prgP C r (i + C.P.L - 1) _).bind fun y => .pure (r, y)
  else (prgP C r (i + C.P.L - 1) (4 * C.P.lam)).bind fun s =>
    .pure (s.extractLsb' 0 C.P.lam, (C.leafHash uh (s.extractLsb' 0 C.P.lam) (s.extractLsb' C.P.lam _)).setWidth _)

def leavesP (uh : BitVec (3 * C.P.lam)) (k : Array C.Key) : Prog (PSig C) (List (List (C.Key × C.Com))) :=
  mapList (fun i => mapList (fun j => leafP C uh i (k.getD (C.P.pos i j) 0)) (List.range (C.P.N i))) (List.range C.P.tau)

def streamsP (lv : List (List (C.Key × C.Com))) : Prog (PSig C) (List (List (BitVec (128 * nblk C.P.lhat)))) :=
  mapList (fun li : List (C.Key × C.Com) × Nat => mapList (fun sc => prgP C sc.1 (li.2 + 2 ^ 31) _) li.1) lv.zipIdx

def expandP (uh : BitVec (3 * C.P.lam)) (δ : C.Chal) (nodes : List C.Key) : Prog (PSig C) C.Opened :=
  (treeP C (C.hidden δ) (List.range (C.P.L - 1))
    (((C.revealed δ).zip nodes).foldl (init := C.noKeys) fun k an => k.setIfInBounds an.1 an.2)).bind fun k =>
  (leavesP C uh k).bind fun lv => (streamsP C lv).bind fun st => .pure (k, lv, st)

variable {C}

section eval
variable {S : Sig} (E : C.Ciph) (iv : Block)

def ev (q : PQ C) : Prog S Block := .pure (E.enc q.1 (ivAdd iv q.2.1 q.2.2))

theorem mapList_pure (f : α → β) (l : List α) : mapList (S := S) (fun a => .pure (f a)) l = .pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapList, ih]

theorem ev_prg (k t m) : (prgP C k t m).lift (S := PSig C) (ev (S := S) E iv) = .pure ((C.withE E).prg k iv t m) := by
  have e (tj) : (ask (S := PSig C) (k, tj)).lift (S := PSig C) (ev (S := S) E iv) =
      .pure (E.enc k (ivAdd iv tj.1 tj.2)) := rfl
  simp only [prgP, lift_bind, lift_mapList, e, mapList_pure, pure_bind', lift_pure]
  exact congrArg _ (sr_join00 (C := C.withE E) iv k t m)

theorem ev_tree (T l k) : (treeP C T l k).lift (S := PSig C) (ev (S := S) E iv) = .pure (l.foldl (init := k) fun k α =>
    if T α then k else
      let s := (C.withE E).prg (k.getD α 0) iv α (2 * C.P.lam)
      (k.setIfInBounds (2 * α + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * α + 2) (s.extractLsb' C.P.lam _)) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    unfold treeP
    split
    · rw [ih]; simp [*]
    · rw [lift_bind, ev_prg, pure_bind', ih]; simp [*]

theorem ev_leaf (uh i r) :
    (leafP C uh i r).lift (S := PSig C) (ev (S := S) E iv) = .pure ((C.withE E).leafCommit uh iv i r) := by
  unfold leafP leafCommit
  split <;> simp only [lift_bind, ev_prg, pure_bind', lift_pure] <;> rfl

theorem ev_expand (uh δ nodes) : (expandP C uh δ nodes).lift (S := PSig C) (ev (S := S) E iv) =
    .pure (let keys := (C.withE E).openedKeys iv δ nodes
      let lv := (C.withE E).leaves uh iv keys
      (keys, lv, lv.zipIdx.map fun (l, i) => l.map fun sc => (C.withE E).prg sc.1 iv (i + 2 ^ 31) _)) := by
  simp only [expandP, leavesP, streamsP, lift_bind, ev_tree, lift_mapList, ev_leaf, ev_prg, mapList_pure, pure_bind',
    lift_pure]
  rfl

end eval

theorem runs_prg (k : C.Key) (t m) :
    Runs (fun _ tr => Tr (prgSet t m) (fun q => q.1 = k ∧ q.2.1 = t ∧ q.2.2 < nblk m) tr) (prgP C k t m) := by
  have := runs_mapList (C := C) (f := fun tj => ask (S := PSig C) (k, tj)) (o := fun a => [a])
    (P := fun q => q.1 = k ∧ q.2.1 = t ∧ q.2.2 < nblk m) (φ := fun _ => ()) (ψ := fun _ => ()) (l := prgSet t m)
    fun a ha r => ⟨⟨by simp, by simpa using mem_prgSet.1 ha⟩, rfl⟩
  exact this.bind fun _ _ h => by simpa [Runs] using h.1

theorem nblk_whole (m : Nat) : nblk (128 * nblk m) = nblk m := by unfold nblk; omega

theorem runs_whole (k : C.Key) (t m) : Runs (fun _ tr => Tr (prgSet t m)
    (fun q => q.1 = k ∧ q.2.1 = t ∧ q.2.2 < nblk m) tr) (prgP C k t (128 * nblk m)) := by
  simpa only [prgSet, nblk_whole] using runs_prg k t (128 * nblk m)

theorem runs_tree (T l k) : Runs (fun _ tr => Tr (l.flatMap fun a => prgSet a (2 * C.P.lam))
    (fun q => q.2.1 ∈ l ∧ T q.2.1 = false ∧ q.2.2 < nblk (2 * C.P.lam)) tr) (treeP C T l k) := by
  induction l generalizing k with
  | nil => exact Tr.nil _ _
  | cons a l ih =>
    unfold treeP
    split
    · exact (ih k).mono fun _ _ h => h.mono (by simp) fun q hq => ⟨.tail _ hq.1, hq.2⟩
    · refine (runs_prg _ _ _).bind fun s tr h => (ih _).mono fun _ _ h' => ?_
      rw [List.flatMap_cons]
      refine (h.mono (.refl _) fun q hq => ?_).append (h'.mono (.refl _) fun q hq => ⟨.tail _ hq.1, hq.2⟩)
      rw [hq.2.1]; exact ⟨.head _, by simp_all, hq.2.2⟩

def comBits (C : Ctx) : Nat := (if C.P.em then 2 else 4) * C.P.lam

/-- The offsets that the expansion may use. -/
def offs (C : Ctx) : List (Nat × Nat) :=
  (List.range (C.P.L - 1)).flatMap (fun a => prgSet a (2 * C.P.lam)) ++
  ((List.range C.P.tau).flatMap (fun i => (List.range (C.P.N i)).flatMap fun _ => prgSet (i + C.P.L - 1) (comBits C)) ++
  (List.range C.P.tau).flatMap (fun i => (List.range (C.P.N i)).flatMap fun _ => prgSet (i + 2 ^ 31) C.P.lhat))

/-- A query at an internal node that is not hidden, under a leaf key or under a seed. -/
def Kind (δ : C.Chal) (KL KS : Nat → List C.Key) (q : PQ C) : Prop :=
  q.2.2 < 2 ^ 32 ∧ ((q.2.1 < C.P.L - 1 ∧ C.hidden δ q.2.1 = false) ∨
    (∃ i < C.P.tau, q.2.1 = i + C.P.L - 1 ∧ q.1 ∈ KL i) ∨ ∃ i < C.P.tau, q.2.1 = i + 2 ^ 31 ∧ q.1 ∈ KS i)

theorem runs_leaf (uh i r) : Runs (fun b tr => Tr (prgSet (i + C.P.L - 1) (comBits C))
    (fun q => q.1 = r ∧ q.2.1 = i + C.P.L - 1 ∧ q.2.2 < nblk (comBits C)) tr ∧
    (if C.P.em then b.1 else 0) = if C.P.em then r else 0) (leafP C uh i r) := by
  unfold leafP comBits
  split
  · have e : C.P.ncom = 2 * C.P.lam := by simp [Params.ncom, *]
    refine (runs_prg _ _ _).bind fun _ _ h => ⟨?_, rfl⟩
    rw [← e]; simpa using h
  · exact (runs_prg _ _ _).bind fun _ _ h => ⟨by simpa using h, rfl⟩

theorem flatMap_const {l : List α} {l' : List β} (h : l.length = l'.length) (o : List γ) :
    l.flatMap (fun _ => o) = l'.flatMap fun _ => o := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih => cases l' with
    | nil => simp at h
    | cons b l' => simp [ih (l' := l') (by simpa using h)]

theorem runs_expand (hP : ParamsOK C.P) (uh δ nodes) : Runs (fun _ tr => ∃ KL KS : Nat → List C.Key,
    (∀ i < C.P.tau, (KL i).length = C.P.N i ∧ (KS i).length = C.P.N i ∧ (C.P.em = true → KS i = KL i)) ∧
    Tr (offs C) (Kind δ KL KS) tr) (expandP C uh δ nodes) := by
  have hl := hP.lam_le; have hh := hP.lhat_lt
  refine (runs_tree _ _ _).bind fun k t1 h1 => ?_
  let KL (i : Nat) := (List.range (C.P.N i)).map fun j => k.getD (C.P.pos i j) 0
  have hlv : Runs (fun lv tr => Tr _ (fun q => q.2.2 < 2 ^ 32 ∧ ∃ i < C.P.tau, q.2.1 = i + C.P.L - 1 ∧ q.1 ∈ KL i) tr ∧
      lv.map (·.map fun b => if C.P.em then b.1 else 0) = _) (leavesP C uh k) :=
    runs_mapList fun i hi => runs_mapList fun j hj => (runs_leaf uh i _).mono fun _ _ h =>
      ⟨h.1.mono (.refl _) fun q hq => ⟨by have := hq.2.2; unfold comBits nblk at this; split at this <;> omega,
        i, List.mem_range.1 hi, hq.2.1, hq.1 ▸ List.mem_map_of_mem hj⟩, h.2⟩
  refine hlv.bind fun lv t2 h2 => ?_
  have len : lv.length = C.P.tau := by simpa using congrArg List.length h2.2
  have at' (i) (hi : i < C.P.tau) : (lv.getD i []).map (fun b => if C.P.em then b.1 else 0) =
      (List.range (C.P.N i)).map fun j => if C.P.em then k.getD (C.P.pos i j) 0 else 0 := by
    have := congrArg (·[i]?) h2.2
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ hi), hi] using this
  have ln (i) (hi : i < C.P.tau) : (lv.getD i []).length = C.P.N i := by simpa using congrArg List.length (at' i hi)
  let KS (i : Nat) := (lv.getD i []).map (·.1)
  have hst : Runs (fun _ tr => Tr _ (fun q => q.2.2 < 2 ^ 32 ∧ ∃ i < C.P.tau, q.2.1 = i + 2 ^ 31 ∧ q.1 ∈ KS i) tr ∧ _)
      (streamsP C lv) :=
    runs_mapList (φ := fun _ => ()) (ψ := fun _ => ()) fun li hi =>
      (runs_mapList (φ := fun _ => ()) (ψ := fun _ => ()) fun sc hs => (runs_whole _ _ _).mono fun _ _ h =>
        ⟨h.mono (.refl _) fun q hq => ⟨by have := hq.2.2; unfold nblk at this; omega, li.2, by
          have := List.mem_zipIdx' hi; omega, hq.2.1, by
          have := List.mem_zipIdx' hi
          simp only [KS, hq.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this.1, Option.getD_some, ← this.2]
          exact List.mem_map_of_mem hs⟩, rfl⟩).mono fun _ _ h => ⟨h.1, rfl⟩
  refine hst.bind fun st t3 h3 => ⟨KL, KS, fun i hi => ⟨by simp [KL], by simpa [KS] using ln i hi, fun em => ?_⟩, ?_⟩
  · simpa [em, KS, KL] using at' i hi
  · have e : (lv.zipIdx.flatMap fun li => li.1.flatMap fun _ => prgSet (li.2 + 2 ^ 31) C.P.lhat) =
        (List.range C.P.tau).flatMap fun i => (List.range (C.P.N i)).flatMap fun _ => prgSet (i + 2 ^ 31) C.P.lhat := by
      simp only [List.flatMap_def]
      congr 1
      apply List.ext_getElem (by simp [len])
      intro i a b
      have hi : i < C.P.tau := by simpa using b
      have := ln i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ hi), Option.getD_some] at this
      simpa [List.flatMap_def] using flatMap_const (l := lv[i]'(len ▸ hi)) (l' := List.range (C.P.N i)) (by simpa using this) _
    rw [List.append_nil]
    refine (h1.mono (.refl _) fun q hq => ⟨by have := hq.2.2; unfold nblk at this; omega,
      .inl ⟨List.mem_range.1 hq.1, hq.2.1⟩⟩).append ((h2.1.mono (.refl _) fun q hq => ⟨hq.1, .inr (.inl hq.2)⟩).append
      (h3.1.mono (e ▸ .refl _) fun q hq => ⟨hq.1, .inr (.inr hq.2)⟩))

theorem sum_map_mul (l : List α) (f : α → Nat) (c : Nat) : (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]

theorem offs_length (hP : ParamsOK C.P) : (offs C).length ≤ C.W := by
  simp only [offs, List.length_append, List.length_flatMap, prgSet_length, List.map_const', List.sum_replicate_nat,
    List.length_range, sum_map_mul, Params.sum_N hP, W, comBits, Nat.mul_add]
  omega

end Faest.Ideal.Tree.Open
