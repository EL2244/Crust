import Rep3.EndToEnd.BatchShares
/-! The coins of the presigning program are a selection from those of the static game. -/
namespace Faest.Rep3.E2E.Batching
open List (range)
open Parse
variable {α β : Type} [Enum α] [Enum β] {C : Ctx}

/-- The mean over lists of length `n`. -/
noncomputable def mean : Nat → (List α → Rat) → Rat
  | 0, F => F []
  | n + 1, F => avg fun a => mean n fun l => F (a :: l)

theorem mean_add (a b : Nat) (F : List α → Rat) : mean (a + b) F = mean a fun x => mean b fun y => F (x ++ y) := by
  induction a generalizing F with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.add_right_comm]; simp only [mean, ih, List.cons_append]

theorem mean_mono {n} {F G : List α → Rat} (h : ∀ l, l.length = n → F l ≤ G l) : mean n F ≤ mean n G := by
  induction n generalizing F G with
  | zero => exact h _ rfl
  | succ n ih => exact avg_mono fun a => ih fun l e => h _ (congrArg _ e)

theorem mean_vec (n) (F : List α → Rat) : mean n F = avg fun v : Vector α n => F v.toList := by
  induction n generalizing F with
  | zero => rw [avg_vec_zero]; rfl
  | succ n ih => rw [mean_add, ih, avg_vec_succ]; simp only [mean, Vector.toList_push]

theorem mean_select [Nonempty α] {m} {es : List Nat} (nd : es.Nodup) (lt : ∀ n ∈ es, n < m) (z : α) (F : List α → Rat) :
    mean es.length F = avg fun v : Vector α m => F (es.map (v.getD · z)) := by
  have r := Reg.restrict (β := α) (pt := fun i : Fin es.length => (⟨es[i], lt _ (List.getElem_mem _)⟩ : Fin m))
    fun i j e => Fin.ext (by rw [← nd.idxOf_getElem i i.2, ← nd.idxOf_getElem j j.2]; exact congrArg (fun x : Fin m => es.idxOf x.val) e)
  rw [mean_vec, ← Reg.ofFn.comp (r.comp Reg.vecToFun)]
  refine avg_congr fun v => congrArg F (List.ext_getElem (by simp) fun i _ h => ?_)
  rw [List.getElem_map, vget _ _ (lt _ (List.getElem_mem _))]; simp

theorem mean_take [Inhabited α] {m k} (h : k ≤ m) (F : List α → Rat) : mean k F = avg fun v : Vector α m => F (v.toList.take k) := by
  have := mean_select (m := m) (List.nodup_range (n := k)) (fun n hn => by have := List.mem_range.1 hn; omega) default F
  rw [List.length_range] at this
  refine this.trans (avg_congr fun v => congrArg F (List.ext_getElem (by simp [h]) fun i hi _ => ?_))
  have : i < m := by simp at hi; omega
  simp [vget _ _ this]

theorem mean_flatMap {k} {f : β → List α} (h : ∀ F, mean k F = avg fun b => F (f b)) (n) (F : List α → Rat) :
    mean (k * n) F = mean n fun l => F (l.flatMap f) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Nat.add_comm, mean_add, h]; simp only [ih, mean, List.flatMap_cons]

theorem mean_elements (n) (F : (Nat → C.K) → Rat) :
    (avg fun x : BitVec (C.P.lam * n) => F (element C x)) = mean n fun l : List C.K => F (l.getD · 0) := by
  have e (v : Vector C.K n) : element C (ofBits (C.P.lam * n) (bitsK v.toList)) = (v.toList.getD · 0) := funext (element_bitsK _ (by simp))
  have r : Reg fun v : Vector C.K n => ofBits (C.P.lam * n) (bitsK v.toList) :=
    Reg.of_inj_card (by simp [Nat.pow_mul]) fun a b h => Vector.ext fun i hi => by
      have := congrFun (congrArg (element C) h) i
      simpa [e, hi] using this
  rw [mean_vec, ← r]; simp only [e]

/-- What the static game draws for a session: `r`, `iv_pre`, the slopes and `p`. -/
abbrev Draw (C : Ctx) := C.Key × BitVec 128 × Vector (trio C).Ticket 1 × Vector (trio C).Nodes 1 × Vector C.K 7

def coinList (b : Batch) (z : Draw C) : List C.K :=
  ⟨z.1⟩ :: ⟨z.2.1.setWidth _⟩ :: (z.2.2.2.2.toList ++ (ticketPart b z.2.2.1[0] ++ treePart b z.2.2.2.1[0]))

theorem avg_one (f : α → Rat) : avg f = avg fun v : Vector α 1 => f v[0] := by rw [avg_vec_succ, avg_vec_zero]; rfl

theorem mean_coinList (lam : C.P.lam = 128) (hf : Fits C) (b : Batch) (F : List C.K → Rat) :
    mean (9 + b.width C) F = avg fun z : Draw C => F (coinList b z) := by
  rw [show 9 + b.width C = 7 + ((ticketEntries b).length + b.treeWidth C) + 1 + 1 by rw [entries_length, Batch.width]; omega,
    mean, ← Reg.gf_mk, avg_prod]
  refine avg_congr fun r => ?_
  rw [mean, ← Reg.gf_mk.comp (Reg.setWidth (Nat.le_of_eq lam)), avg_prod]
  refine avg_congr fun iv => ?_
  rw [mean_add, mean_vec]
  simp only [mean_add, mean_select (m := 16) (batch_facts b).1 (batch_facts b).2.1 (0 : C.K), mean_take (hf.le b)]
  rw [avg_comm, avg_one, avg_prod]
  refine avg_congr fun rs => ?_
  rw [avg_comm, avg_one, avg_prod]
  rfl

theorem mean_coins (lam : C.P.lam = 128) (hf : Fits C) (b : Batch) (F : (Nat → C.K) → Rat) :
    (avg fun x : BitVec (C.P.lam * b.coinAt C b.size) => F (element C x)) =
      avg fun ω : C.K => mean b.size fun zs => F ((ω :: zs.flatMap (coinList b)).getD · 0) := by
  rw [mean_elements, Batch.coinAt, Nat.add_comm 1, mean]
  simp only [mean_flatMap (mean_coinList lam hf b)]

theorem read_coins (lam : C.P.lam = 128) (hf : Fits C) (R : Presigning C) {ω} {z : Nat → Draw C}
    (h : ∀ n, R.coin n = (ω :: ((range R.batch.size).map z).flatMap (coinList R.batch)).getD n 0) {j} (hj : j < R.batch.size) :
    R.root j = (z j).1 ∧ R.ivpre j = (z j).2.1 ∧ R.p j = (z j).2.2.2.2 ∧
      ∀ c, c < R.batch.width C → R.coin (R.batch.coinAt C j + (9 + c)) = part R.batch (z j).2.2.1[0] (z j).2.2.2.1[0] c := by
  have len (j) : (coinList R.batch (z j)).length = 9 + R.batch.width C := by
    rw [coinList, List.length_cons, List.length_cons, List.length_append, parts_length hf, Vector.length_toList]; omega
  have e (c) (hc : c < 9 + R.batch.width C) : R.coin (R.batch.coinAt C j + c) = (coinList R.batch (z j)).getD c 0 := by
    rw [h, List.flatMap_map]
    exact (((At.refl ([ω] ++ _)).right (k := 1) rfl).each len hj).getD 0 (by rwa [len])
  refine ⟨congrArg GF.val (e 0 (by omega)), ?_, Vector.ext fun c hc => ?_, fun c hc => ?_⟩
  · rw [Presigning.ivpre, e 1 (by omega)]
    show ((z j).2.1.setWidth C.P.lam).setWidth 128 = _
    generalize (z j).2.1 = x
    rw [lam]; simp
  · rw [Presigning.p, Vector.getElem_ofFn, e _ (by show 2 + c < _; omega), Nat.add_comm, coinList, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hc)]
    simp [hc]
  · rw [e _ (by omega), show 9 + c = 0 + 7 + c + 1 + 1 by omega, coinList, List.getD_cons_succ, List.getD_cons_succ]
    exact ((At.refl _).right Vector.length_toList).getD 0 (by rwa [parts_length hf])

end Faest.Rep3.E2E.Batching
