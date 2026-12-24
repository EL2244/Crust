import Aggregate.Kernel.Proof.BytesStep
import Aggregate.Kernel.Proof.Product

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Stack

variable {A : Aux} {s : Side} {sd : ℕ → Side} {L : Terms} {t : Term} {k : ℕ}

theorem chain_terms {a b xs} (h : Chain (fun a t b => b.1 = a.1 + 1 ∧ TermOk A k t ∧ At s a.2 (expand A k t) b.2) a xs b) :
    b.1 = a.1 + xs.length ∧ (∀ t ∈ xs, TermOk A k t) ∧ At s a.2 (xs.flatMap (expand A k)) b.2 := by
  induction h with
  | nil => exact ⟨rfl, nofun, .nil⟩
  | cons p _ ih =>
    exact ⟨by rw [ih.1, p.1, List.length_cons]; omega, List.forall_mem_cons.2 ⟨p.2.1, ih.2.1⟩, p.2.2.append ih.2.2⟩

theorem Segs.sound {c c' ss} (h : Segs A sd k c ss c') : ∃ ts : List Term, Reads (bytesOf ss.flatten) (ts.flatMap encM) ∧
    c' = c + ts.length ∧ k ≤ 16 ∧ (∀ t ∈ ts, k ≤ t.ty ∧ t.ty < 16 ∧ TermOk A t.ty t) ∧
    ∀ j, k ≤ j → j < 16 → (ts.filter fun t => t.ty = j).flatMap (expand A j) = (List.range (sd j).n).map (sd j).full := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, le_rfl, nofun, fun j a b => by omega⟩
  | @cons k c c₁ c' s r k' h _ next ih =>
    obtain ⟨ys, r2, e2, le, ok2, fl⟩ := ih
    obtain ⟨xs, r1, ch⟩ := h.sound term_sound
    obtain ⟨e1, ok1, at1⟩ := chain_terms ch
    subst next
    refine ⟨xs ++ ys, ?_, ?_, by omega, List.forall_mem_append.2 ⟨fun t ht => ?_, fun t ht => ?_⟩, fun j a b => ?_⟩
    · rw [List.flatten_cons, bytesOf, List.flatMap_append, List.flatMap_append]; exact r1.append r2
    · rw [List.length_append]; dsimp only at e1; omega
    · have := (ok1 t ht).1; exact ⟨this.ge, by omega, this ▸ ok1 t ht⟩
    · exact ⟨by have := (ok2 t ht).1; omega, (ok2 t ht).2⟩
    · rw [List.filter_append]
      rcases Nat.eq_or_lt_of_le a with rfl | a
      · rw [List.filter_eq_self.2 fun t ht => decide_eq_true (ok1 t ht).1, List.filter_eq_nil_iff.2 fun t ht => by
          have := (ok2 t ht).1; simp only [decide_eq_true_eq]; omega, List.append_nil, List.range_eq_range']
        obtain ⟨p, q⟩ := at1
        dsimp only at p q
        rw [p, Nat.zero_add]; exact q
      · rw [List.filter_eq_nil_iff.2 fun t ht => by have := (ok1 t ht).1; simp only [decide_eq_true_eq]; omega]
        exact fl j a b

structure Gives (A : Aux) (L : Terms) : Prop where
  val : ∀ i < A.V, pack (L.value valQ i) = A.val i
  tpl : ∀ i < A.T, L.tpls[i]? = some (A.rb i, A.ents i) ∧
    ∀ e ∈ A.ents i, e.1 < 2 ^ 14 ∧ e.1 / 64 % 64 < 2 ^ A.rb i ∧ e.2 < A.V

theorem Gives.template (g : Gives A L) (h : t.tpl < A.T) : L.template t = (A.rb t.tpl, A.ents t.tpl) := by
  rw [Terms.template, Array.getD_eq_getD_getElem?, (g.tpl _ h).1]; rfl

theorem Gives.mul (g : Gives A L) {c v} (hc : c < A.V) (hv : v < A.V) :
    pack (L.value valQ c * L.value valQ v) = nmul (A.val c) (A.val v) := by
  rw [← nmul_pack, g.val _ hc, g.val _ hv]

theorem Gives.fullOf (g : Gives A L) (ok : ∀ t ∈ L.terms, TermOk A t.ty t) :
    Kernel.fullOf L = (L.terms.filter fun t => t.ty = 0).flatMap (expand A 0) := by
  rw [Kernel.fullOf, List.map_eq_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  obtain ⟨ht, h0⟩ := List.mem_filter.1 ht
  obtain ⟨-, tp, -, cf, -, -, f, -⟩ := ok t ht
  have rb := f (of_decide_eq_true h0)
  have es := (g.tpl _ tp).2
  rw [expand, if_pos rfl, g.template tp, g.val _ cf, rb, halfK_eq, List.filter_eq_self.2 fun e he => by
    have := (es e he).2.1; rw [rb] at this; simp only [decide_eq_true_eq]; omega]
  exact congrArg (fun x => [Full.mk _ _ _ _ _ _ _ x]) (List.map_congr_left fun e he => by rw [g.val _ (es e he).2.2]; rfl)

theorem Gives.halves (g : Gives A L) (ok : TermOk A k t) (a : 8 ≤ k) (b : k ≤ 13) (c : k ≠ 10) :
    Kernel.halves L t = expand A k t ∧ fitsIn L t = true := by
  obtain ⟨-, tp, -, cf, -, -, -, -, -, f⟩ := ok
  have es := (g.tpl _ tp).2
  constructor
  · rw [expand, if_neg (by omega), if_neg c, if_neg (by omega), if_pos ⟨a, b⟩, Kernel.halves, Terms.block, g.template tp]
    refine List.map_congr_left fun h _ => congrArg (Full.mk _ _ _ _ _ _ _) ?_
    rw [halfK_eq, List.filter_map, List.map_map]
    refine List.map_congr_left fun e he => ?_
    obtain ⟨he, q⟩ := List.mem_filter.1 he
    have q : e.1 / 64 % 64 / 32 = h := of_decide_eq_true q
    exact Prod.ext (by dsimp only [Function.comp]; omega) (g.mul cf (es e he).2.2)
  · simp only [fitsIn, Terms.block, g.template tp, Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true,
      Function.comp]
    exact ⟨f a b c, fun e he => ⟨by have := (es e he).1; omega, (es e he).2.1⟩⟩

theorem Gives.turned (g : Gives A L) (ok : TermOk A 10 t) :
    let es := ((List.range t.len).flatMap fun i => (L.block valQ t).map (L.moved t i)).map turn
    es.map single = expand A 10 t ∧ ∀ e ∈ es, e.row < 2 ^ 18 := by
  obtain ⟨-, tp, -, cf, -, -, -, f, -⟩ := ok
  have es := (g.tpl _ tp).2
  constructor
  · rw [expand, if_neg (by omega), if_pos rfl, List.map_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [Terms.block, List.map_map, List.map_map, g.template tp]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp, single, turn, Terms.moved, g.template tp, oneFull, g.mul cf (es e he).2.2, Nat.mul_zero,
      Nat.zero_add]
  · simp only [Terms.block, g.template tp, List.mem_map, List.mem_flatMap, List.mem_range]
    rintro _ ⟨_, ⟨i, hi, _, ⟨e, he, rfl⟩, rfl⟩, rfl⟩
    exact f rfl i hi e he

theorem Gives.code (g : Gives A L) (ok : ∀ t ∈ L.terms, TermOk A t.ty t) {D : Dat} (a : 8 ≤ k) (b : k ≤ 13)
    (p : ((L.terms.filter fun t => t.ty = k).flatMap (expand A k)).Perm D.full) : codeAgrees D L k = true := by
  have ok' : ∀ t ∈ L.terms.filter fun t => t.ty = k, TermOk A k t := fun t ht =>
    of_decide_eq_true (List.mem_filter.1 ht).2 ▸ ok t (List.mem_filter.1 ht).1
  unfold codeAgrees
  split_ifs with c
  · subst c
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    rw [Terms.entries, List.map_flatMap, List.map_flatMap, List.flatMap_congr fun t ht => (g.turned (ok' t ht)).1]
    refine ⟨fun e he => ?_, sorted_of_perm p⟩
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
    exact (g.turned (ok' t ht)).2 e he
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    rw [List.flatMap_congr fun t ht => (g.halves (ok' t ht) a b c).1]
    exact ⟨fun t ht => (g.halves (ok' t ht) a b c).2, sorted_of_perm p⟩

theorem Gives.unused (g : Gives A L) (ok : ∀ t ∈ L.terms, TermOk A t.ty t) : ∀ e ∈ L.entries valQ 14, e.col = A.y := by
  simp only [Terms.entries, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
  rintro _ ⟨t, ⟨ht, h⟩, i, hi, x, hx, rfl⟩
  obtain ⟨-, tp, -, -, -, -, -, -, f, -⟩ := ok t ht
  rw [Terms.block, g.template tp] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain rfl : i = 0 := by have := (f h).1; omega
  exact (f h).2 e he

theorem rd_tpl (x : ℕ × Ents) (r : List ℕ) : rdTemplate (encT x ++ r) = some (x, r) := by
  have := many_enc (rd := rdPair) (enc := fun e => [e.1, e.2]) (fun _ _ => rfl) x.2 #[] r
  simp only [encT, List.cons_append, rdTemplate, counted, this]
  simp

theorem read_core {S : Src} {MU M b : ℕ} {ts : List Term}
    (n1 : numsK S.head = some ([MU, M, b] ++ A.dims.flatMap (fun d => [d.1, d.2.1, d.2.2]) ++ [A.V - 1]))
    (n2 : numsK S.nt = some [A.T]) (n3 : numsK S.nm = some [ts.length]) (hb : b ≤ 16) (dl : A.dims.length = 2 ^ b)
    (v1 : 1 ≤ A.V) (v0 : A.val 0 = 1) (dm : ∀ d ∈ A.dims, ((6 ≤ d.1 ∧ d.1 ≤ MU) ∧ d.2.2 ≤ d.2.1) ∧ d.2.1 ≤ M)
    (hv : Run (valStep A) S.vals (1, 0) (A.V, 0)) (ht : Run (tplStep A) S.tpls (0, 0) (A.T, 0))
    (r3 : Reads (bytesOf S.segs.flatten) (ts.flatMap encM)) (ok : ∀ t ∈ ts, t.ty < 2 ^ b ∧ TermOk A t.ty t) :
    ∃ vs ps, Tie.read S.bytes = some ⟨(MU, M, b), A.dims.toArray, vs, ps, ts⟩ ∧
      Gives A ⟨(MU, M, b), A.dims.toArray, vs, ps, ts⟩ := by
  obtain ⟨vs, r1, c1⟩ := hv.sound val_sound
  obtain ⟨ps, r2, c2⟩ := ht.sound tpl_sound
  obtain ⟨e1, V⟩ := Chain.index (P := ValAt A) (fun _ _ _ h => h) c1
  obtain ⟨e2, T⟩ := Chain.index (P := TplAt A) (fun _ _ _ h => h) c2
  dsimp only at e1 e2 V T
  rw [Nat.zero_add] at e2
  let L : Terms := ⟨(MU, M, b), A.dims.toArray, ((1, 0, 0, 0) :: vs).toArray, ps.toArray, ts⟩
  have g : Gives A L := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => rw [v0, show L.value valQ 0 = valQ (1, 0, 0, 0) by simp [Terms.value, L]]; decide +kernel
      | succ i =>
        have hi' : i < vs.length := by omega
        have := (V i _ (List.getElem?_eq_getElem hi')).2
        rw [Nat.add_comm] at this
        rw [← this, Terms.value, Array.getD_eq_getD_getElem?]
        simp [L, hi']
    · have hi' : i < ps.length := by omega
      obtain ⟨p, q⟩ := T i _ (List.getElem?_eq_getElem hi')
      rw [Nat.zero_add] at p
      rw [p] at q
      exact ⟨by simp [L, hi', p], q⟩
  have fm : L.formed = true := by
    simp only [Terms.formed, L, List.all_toArray]
    simp only [Bool.and_eq_true, List.size_toArray, List.all_eq_true, decide_eq_true_eq, List.length_cons]
    refine ⟨⟨⟨List.forall_mem_cons.2 ⟨by norm_num, fun v hv => ?_⟩, dm⟩, fun p hp e he => ?_⟩, fun t h => ?_⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
      have := (V i v hi).1; tauto
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
      have := (T i p hi).2 e he
      exact ⟨⟨this.1, this.2.1⟩, by omega⟩
    · obtain ⟨lt, -, tp, rb, cf, a, b, -⟩ := ok t h
      have e : ps.toArray[t.tpl]? = _ := (g.tpl _ tp).1
      have d : A.dims.toArray[t.ty]? = some (A.dims.getD t.ty (0, 0, 0)) := by simp [dl, lt]
      rw [e, d]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨rb, by omega⟩, rb ▸ a⟩, b⟩
  refine ⟨_, _, ?_, g⟩
  have R := ((numsK_reads n1).append (r1.append ((numsK_reads n2).append (r2.append
    ((numsK_reads n3).append r3))))).varints
  have B : bytesOf (S.head :: (S.vals ++ S.nt :: (S.tpls ++ S.nm :: S.segs.flatten))) = lowBytes S.head.1 S.head.2 ++
      (bytesOf S.vals ++ (lowBytes S.nt.1 S.nt.2 ++ (bytesOf S.tpls ++ (lowBytes S.nm.1 S.nm.2 ++
        bytesOf S.segs.flatten)))) := by simp only [bytesOf, List.flatMap_cons, List.flatMap_append]
  have m0 := many_enc (rd := rdTriple) (enc := fun d => [d.1, d.2.1, d.2.2]) (fun _ _ => rfl) A.dims #[]
  have m1 := many_enc (rd := rdLimbs) (enc := encV) (fun _ _ => rfl) vs #[(1, 0, 0, 0)]
  have m2 := many_enc rd_tpl ps #[]
  have m3 := many_enc (rd := rdTerm) (enc := encM) (fun _ _ => rfl) ts #[] []
  rw [dl] at m0
  rw [List.append_nil] at m3
  have fm' := fm
  rw [show A.V - 1 = vs.length by omega, e2] at R
  simp only [L] at fm'
  simp only [Src.bytes, Tie.read, B, R, List.cons_append, List.nil_append, List.append_assoc, Option.bind_eq_bind,
    Option.bind_some, rdTriple, show ¬ 16 < b by omega, if_false, m0, counted, m1, m2, m3]
  simp [fm']

theorem Gives.stack (g : Gives A L) (ok : ∀ t ∈ L.terms, TermOk A t.ty t) {ly : Lay} {ln : ℕ}
    (st : L.stack = (ly.MU, ly.M, 4)) (y0 : A.y = 2 ^ ly.mu - ly.cut - 2 ^ ly.sl) (mu : ly.mu ≤ ly.MU)
    (y1 : 2 ^ (ln + 2) ≤ A.y) (pm : ∀ k ∈ [8, 9, 10, 11, 12, 13],
      ((L.terms.filter fun t => t.ty = k).flatMap (expand A k)).Perm (sd k).D.full) :
    stackAgrees ([8, 9, 10, 11, 12, 13].map fun k => (sd k).D) ly ln L = true := by
  have c := fun k hk a b => g.code (k := k) ok a b (pm k hk)
  simp only [stackAgrees, unusedOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ← y0]
  refine ⟨⟨⟨st, rfl⟩, fun d hd => ?_⟩, ⟨mu, y1⟩, g.unused ok⟩
  simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact c _ (by simp) (by norm_num) (by norm_num)

theorem read_parts {S : Src} {ln M : ℕ} (h : Tested S A sd (sd 0).D.ly ln M) : ∃ L, Tie.read S.bytes = some L ∧
    (sd 0).D.agrees L = true ∧ stackAgrees ([8, 9, 10, 11, 12, 13].map fun k => (sd k).D) (sd 0).D.ly ln L = true ∧
    Gives A L ∧ (∀ t ∈ L.terms, TermOk A t.ty t) ∧ Reads (bytesOf S.segs.flatten) (L.terms.flatMap encM) := by
  obtain ⟨hd, hv, ht, hs, ho⟩ := h
  simp only [Src.headOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, dl⟩, v1⟩, v0⟩, lty⟩, dm⟩, d0⟩, y0⟩, mu⟩, y1⟩ := hd
  obtain ⟨ts, r3, e3, -, ok, fl⟩ := hs.sound
  rw [Nat.zero_add] at e3
  obtain ⟨vs, ps, rd, g⟩ := read_core n1 n2 (e3 ▸ n3) (by norm_num) dl v1 v0 dm hv ht r3 fun t h => (ok t h).2
  have ok' : ∀ t ∈ ts, TermOk A t.ty t := fun t h => (ok t h).2.2
  have pm : ∀ k ∈ [0, 8, 9, 10, 11, 12, 13],
      ((ts.filter fun t => t.ty = k).flatMap (expand A k)).Perm (sd k).D.full := fun k hk => by
    rw [fl k (Nat.zero_le _) (by simp at hk; omega)]; exact Side.perm _ (ho k hk)
  refine ⟨_, rd, ?_, g.stack ok' rfl y0 mu y1 fun k hk => pm k (List.mem_cons_of_mem _ hk), g, ok', r3⟩
  simp only [Dat.agrees, Bool.and_eq_true, decide_eq_true_eq, lty]
  exact ⟨⟨trivial, by simpa using d0⟩, by rw [g.fullOf ok']; exact sorted_of_perm (pm 0 (by simp))⟩

theorem read_agrees : BytesStmt := fun _ _ _ _ _ h => let ⟨L, a, b, c, _⟩ := read_parts h; ⟨L, a, b, c⟩

end Aggregate.Iop.Fidelity.Kernel
