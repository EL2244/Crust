import NistP.GoSmall.Trace.Link.Total
import NistP.GoSmall.Trace.Link.Runs
/-! # The premises of `Runs` can be met -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words Classical
set_option exponentiation.threshold 600
variable {F : Forms} {C : Curve} {lanes : Bool} {h : Pair C F}

def In.size : In → ℕ
  | .cells l => l.length | .words _ => 9 | _ => 0
def In.fixed : In → Bool
  | .cells _ | .words _ => true | _ => false
def shape (P : Plan) (n : ℕ) : List ℕ := P.cells.map (·.length) ++ (List.range n).map fun j => if j = 0 then P.width else 1

def apart (l : List ℕ) : Bool := l.Nodup

def fits (c : Params) (F : Forms) (P : Plan) (n : ℕ) : Bool :=
  match P.rel with
  | .unit u l => n == 0 && (F.vec.task u (fun _ => 0) l).any fun t => P.cells.map (·.length) == t.lanes.map (·.1.cells.length)
  | .look len off k l => n == 0 && (F.vec.scan len off k l).any fun s => P.cells.map (·.length) == s.lanes.map (·.1.cells.length)
  | .six u a l => n == 0 && F.heaviest == 1 && (wordTask u a l).any fun t => P.cells.map (·.length) == t.lanes.map (·.1.cells.length) && apart (t.lanes.map (·.1.cells)).flatten
  | r => (shape P n).sum == r.out F && r.fine c F (P.ins.map (·.size)).sum && (P.ins.all (·.fixed) || !(r matches .setWords | .words))

def good (c : Params) (F : Forms) (P : Plan) (n : ℕ) : Bool := apart P.cells.flatten && fits c F P n
theorem length_span' (a n) : (span a n).length = n := by simp [span]

theorem chunks {α : Type} : ∀ (l : List ℕ) (y : List α), y.length = l.sum → ∃ z : List (List α), z.map (·.length) = l ∧ z.flatten = y
  | [], y, e => ⟨[], rfl, (List.length_eq_zero_iff.1 e).symm⟩
  | n :: l, y, e => by
    obtain ⟨z, a, b⟩ := chunks l (y.drop n) (by simp [e])
    exact ⟨y.take n :: z, by simp [a, e], by simp [b]⟩

theorem lookup_zip (m : ℕ → W) : ∀ (l : List ℕ) (v : List W), l.Nodup → l.length = v.length → l.map (fun a => ((l.zip v).lookup a).getD (m a)) = v
  | [], [], _, _ => rfl
  | a :: l, w :: v, n, e => by
    rw [List.nodup_cons] at n
    simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons_self, Option.getD_some, List.cons.injEq, true_and]
    refine (List.map_congr_left fun b hb => ?_).trans (lookup_zip m l v n.2 (by simpa using e))
    rw [List.lookup_cons, show (b == a) = false from beq_eq_false_iff_ne.2 fun c => n.1 (c ▸ hb)]

theorem total (h : Pair C F) (T : Total F.vec C.p) {P n} (g : good C.toParams F P n) (mem env) : ∃ y : List (List W), y.map (·.length) = shape P n ∧ Rel.holds C.toParams F P.rel (P.ins.map (·.read mem env)) y := by
  simp only [good, fits, Bool.and_eq_true] at g
  replace g := g.2
  split at g
  · rename_i u l e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at g
    obtain ⟨rfl, t, ht, g⟩ := g
    rw [e, shape, g]
    generalize P.ins.map _ = x
    by_cases c : ∃ m, x = [t.sources.map m]
    · obtain ⟨m, rfl⟩ := c
      obtain ⟨m0, m', a, b⟩ := T.unit u l t m ht
      exact ⟨t.lanes.map (·.1.cells.map m'), by simp [Function.comp_def], fun t' e _ => Option.some.inj (ht.symm.trans e) ▸ ⟨m0, m', by rw [a], rfl, b⟩⟩
    · exact ⟨t.lanes.map (·.1.cells.map fun _ => 0), by simp [Function.comp_def], fun t' e d => absurd (Option.some.inj (ht.symm.trans e) ▸ d) c⟩
  · rename_i len off k l e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at g
    obtain ⟨rfl, s, hs, g⟩ := g
    rw [e, shape, g]
    generalize P.ins.map _ = x
    choose f lf r using fun z : {z // z ∈ s.lanes} => let d := ((x.drop 1).flatten.getD z.1.2.1 0).toNat % 2 ^ 15
      T.sure (h.fine.scans _ _ _ _ _ hs).1 (T.scan _ _ _ _ _ hs _ z.2).2 F.vec.stored (F.vec.entry (x.headD []) 1 (d / 2) z.1.2.2) fun v => if z.1.2.2 = 1 ∧ d % 2 = 1 then -v else v
    refine ⟨s.lanes.attach.map f, List.ext_getElem (by simp) fun i a b => ?_, ?_⟩
    · simpa [lf] using (T.scan _ _ _ _ _ hs _ (List.getElem_mem (by simpa using a))).1.symm
    · rintro s' t ds e rfl - i z hz d - v hv
      cases hs.symm.trans e
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hz
      rw [getD_get _ _ (by simpa using hi), List.getElem_map, List.getElem_attach]
      exact r _ v hv
  · rename_i u a l e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, apart, decide_eq_true_eq] at g
    obtain ⟨⟨rfl, h1⟩, t, ht, g, nd⟩ := g
    rw [e, shape, g]
    generalize P.ins.map _ = x
    by_cases c : ∃ m, x = [t.sources.map m]
    · obtain ⟨m, rfl⟩ := c
      choose f lf r using exists_whole h
      have pl := word_plain ht
      have w : F.words = 6 := six_words h h1
      let y := t.lanes.map fun z => f (z.2.value ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => []) fun s => val 64 (s.cells.map m))
      have ly : (t.lanes.map (·.1.cells)).map (·.length) = y.map (·.length) := by
        simp only [y, List.map_map]; exact List.map_congr_left fun z hz => ((pl z hz).2 _ (.head _)).2.trans (w ▸ lf _).symm
      have := lookup_zip m _ y.flatten nd (by simp only [List.length_flatten]; exact congrArg _ ly)
      generalize (fun a => _) = m' at this
      rw [List.map_flatten] at this
      have q := List.eq_iff_flatten_eq.2 ⟨this, by rw [← ly]; simp [Function.comp_def]⟩
      refine ⟨t.lanes.map (·.1.cells.map m'), by simp [Function.comp_def], fun t' e _ => Option.some.inj (ht.symm.trans e) ▸ ⟨m, m', rfl, rfl, fun ν k z hz => ?_⟩⟩
      simp only [y, List.map_map, List.map_inj_left, Function.comp] at q
      rw [q z hz, value_congr (pl z hz).1 fun s hs => (k s (List.mem_flatMap.2 ⟨z, hz, hs⟩)).2]
      exact (rep_six h h1).1 ((rep_whole (by decide)).2 (r _ 1 one_pos))
    · exact ⟨t.lanes.map (·.1.cells.map fun _ => 0), by simp [Function.comp_def], fun t' e d => absurd (Option.some.inj (ht.symm.trans e) ▸ d) c⟩
  · rename_i n1 n2 n3
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true] at g
    obtain ⟨y, l, r⟩ := flat_total h T P.rel (P.ins.map (·.read mem env)).flatten (by
      rcases g.2 with c | c
      · rw [List.length_flatten, List.map_map, List.map_congr_left (g := (·.size)) fun i hi => by have := c i hi; cases i <;> simp_all [In.read, In.size, In.fixed]]; exact g.1.2
      · have := g.1.2; revert this c; cases P.rel <;> simp [Rel.fine])
    obtain ⟨z, a, rfl⟩ := chunks (shape P n) y (l.trans g.1.1.symm)
    refine ⟨z, a, ?_⟩
    revert r n1 n2 n3; cases P.rel <;> simp [Rel.holds]

theorem behaves_met (T : Total F.vec C.p) {k : Call} {P} (g : good C.toParams F P k.count) (s : St (impl h lanes)) : ∃ (t : St (impl h lanes)) (res : List (List W)),
    Rel.holds C.toParams F P.rel (P.ins.map (·.read s.mem s.env)) (P.cells.map (List.map (β := W) t.mem) ++ res) ∧
    (∀ a, a ∉ P.junk → a ∉ P.cells.flatten → t.mem a = s.mem a) ∧
    res.length = k.count ∧ (∀ j (h : j < res.length), res[j].length = (if j = 0 then P.width else 1) ∧ t.env (k.first + j) = P.rel.data res[j]) ∧
    ∀ i, i < k.first ∨ k.count = 0 → t.env i = s.env i := by
  obtain ⟨y, l, r⟩ := total h T g s.mem s.env
  have nd : P.cells.flatten.Nodup := by
    simp only [good, Bool.and_eq_true, apart, decide_eq_true_eq] at g
    exact g.1
  obtain ⟨u, res, rfl, lu, lr⟩ := List.map_eq_append_iff.1 l
  have ln : res.length = k.count := by simpa using congrArg List.length lr
  refine ⟨⟨fun a => ((P.cells.flatten.zip u.flatten).lookup a).getD (s.mem a), fun i => if k.first ≤ i ∧ i < k.first + k.count then P.rel.data (res.getD (i - k.first) []) else s.env i⟩,
    res, ?_, fun a _ ha => ?_, ln, fun j hj => ⟨?_, ?_⟩, fun i hi => if_neg (by omega)⟩
  · convert r using 2
    refine List.eq_iff_flatten_eq.2 ⟨?_, by simp [lu, Function.comp_def]⟩
    rw [← List.map_flatten]; exact lookup_zip _ _ _ nd (by simp only [List.length_flatten]; exact congrArg _ lu.symm)
  · simp only; rw [List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2 fun c : a = p.1 => ha (c ▸ (List.of_mem_zip hp).1)]; rfl
  · simpa [ln ▸ hj, hj] using congrArg (·[j]?) lr
  · simp only; rw [if_pos (by omega), Nat.add_sub_cancel_left, getD_get _ _ hj]

def Data.told : Data → List ℕ
  | .num n => [n] | .bytes b => Trace.bytes b | .other d => d | .table _ => []
def Data.of : List ℕ → Data
  | [n] => .num n | d => .other d

theorem told {d δ} (i : is F C.p lanes d δ) (t : (∃ n, δ = [n]) ∨ ∃ a, 2 ≤ a ∧ δ.head? = some a) : d.told = δ := by
  match d, δ, i with
  | _, [], _ => simp at t
  | .num _, _ :: _, i => exact i.1.symm
  | .bytes _, _ :: _, i => exact i.1.symm
  | .other _, _ :: _ :: _, i => exact i.1
  | .table _, _ :: _ :: _, i => have := i.1; simp at t; omega

def Typed (δ : List ℕ) : Prop := (∃ n, δ = [n]) ∨ ∃ a, 2 ≤ a ∧ δ.head? = some a

theorem assumed_typed {R Q sh name L} (hn : name ∈ ["PublicKey.standardVerify", "hashReset", "hashWrite", "hashSave", "hashLoad"])
    (p : asks C Q sh name L) : ((∀ δ ∈ L, Typed δ) ∨ ∀ L', gives C R Q name L' = gives C R Q name L) ∧ ∀ j, is F C.p lanes (.of ((gives C R Q name L).getD j [])) ((gives C R Q name L).getD j []) := by
  have all {l : List (List ℕ)} (k : ∀ δ ∈ l, is F C.p lanes (.of δ) δ) (j) : is F C.p lanes (.of (l.getD j [])) (l.getD j []) := by
    rw [List.getD_eq_getElem?_getD]; cases e : l[j]? with
    | none => exact is_junk _
    | some δ => exact k δ (List.mem_of_getElem? e)
  have st {z : List ℕ} (e : z.take 2 = [3, 3]) : ∃ r, z = 3 :: 3 :: r := ⟨z.drop 2, by rw [← List.take_append_drop 2 z, e]; simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · by_cases c : ∃ q a b, L = [q, a, b]
    · obtain ⟨q, a, b, rfl⟩ := c
      exact ⟨.inl (by simpa using ⟨.inr ⟨2, le_rfl, p.1 ▸ rfl⟩, .inr ⟨2, le_rfl, p.2.1⟩, .inr ⟨2, le_rfl, p.2.2.1⟩⟩), all (List.forall_mem_singleton.2 (num_is (by split <;> decide)))⟩
    · rw [asks] at p <;> simp_all
  · exact ⟨.inr fun _ => by rw [gives, gives], by rw [gives]; exact all (List.forall_mem_singleton.2 ⟨rfl, le_rfl⟩)⟩
  · by_cases c : ∃ a b l, L = a :: b :: l
    · obtain ⟨z, k, l, rfl⟩ := c
      obtain ⟨r, rfl⟩ := st p.1
      exact ⟨.inl (List.forall_mem_cons.2 ⟨.inr ⟨3, by decide, rfl⟩, List.forall_mem_cons.2 ⟨.inl ⟨_, p.2.1⟩, fun δ m => .inl ((p.2.2 δ m).imp fun _ => And.right)⟩⟩),
        all (List.forall_mem_singleton.2 ⟨rfl, le_rfl⟩)⟩
    · rw [asks] at p <;> simp_all
  · by_cases c : ∃ a b, L = [a, b]
    · obtain ⟨k, z, rfl⟩ := c
      obtain ⟨r, rfl⟩ := st p.1
      exact ⟨.inl (by simpa using ⟨.inl ⟨_, p.2⟩, .inr ⟨3, by decide, rfl⟩⟩), all (List.forall_mem_map.2 fun b _ => by
        unfold savedByte; split
        · exact num_is ((UInt8.toNat_lt _).trans (by decide))
        · exact ⟨rfl, by decide⟩)⟩
    · rw [asks] at p <;> simp_all
  · by_cases c : ∃ a l, L = a :: l
    · obtain ⟨k, l, rfl⟩ := c
      obtain ⟨rfl, m, rfl⟩ := p
      exact ⟨.inl (List.forall_mem_cons.2 ⟨.inl ⟨_, rfl⟩, List.forall_mem_map.2 fun _ _ => by
        unfold savedByte; split
        · exact .inl ⟨_, rfl⟩
        · exact .inr ⟨4, by decide, rfl⟩⟩), all (List.forall_mem_singleton.2 ⟨rfl, le_rfl⟩)⟩
    · rw [asks] at p <;> simp_all

theorem lent_met {D} {k : Call} (a : k.name = "lent") (c : k.count = 0) : Meets (impl h lanes) D (fun _ s => some s) k := by
  intro known act ι ν s e b
  obtain ⟨name, args, f, n⟩ := k
  obtain rfl : name = _ := a
  have : (∀ x ∈ act.lanes, x.2 = .lin [x.1] []) ∧ act.outs = [] := by
    have e : F.act known _ = _ := e
    have a0 : parts "lent" = ["lent"] := by decide +kernel
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;>
      simp only [Forms.act, a0, forms384, forms521, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, String.reduceAppend, String.reduceEq, if_false, or_self, if_true] at e <;>
      split at e <;> cases e <;> exact ⟨List.forall_mem_map.2 fun _ _ => rfl, rfl⟩
  refine ⟨s, rfl, fun x hx => ?_, fun _ _ _ => rfl, by simp [this.2], fun _ _ => rfl⟩
  simpa [this.1 x hx, Elem.value] using b.srcs x.1 (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hx, by simp [this.1 x hx, Elem.srcs]⟩))

theorem assumed_met {R Q sh} {k : Call} (a : isAssumed k) (nl : k.name ≠ "lent") (nc : k.args.all fun | .dat _ | .const _ | .int _ | .items _ => true | _ => false) :
    Meets (impl h lanes) (ideal C R Q sh) (fun k s => some ⟨s.mem, fun i => if k.first ≤ i ∧ i < k.first + k.count then
      .of ((gives C R Q k.name (k.args.map (·.ideal fun h => (s.env h).told))).getD (i - k.first) []) else s.env i⟩) k := by
  intro known act ι ν s e b
  obtain ⟨name, args, f, n⟩ := k
  have hn := List.contains_iff_mem.1 ((Bool.or_eq_true _ _ ▸ a).resolve_left (by simpa using nl))
  have : act.lanes = [] ∧ act.outs = (List.range n).map (.fn name · args) := by
    have e : F.act known _ = _ := e
    have a0 : ∀ x ∈ ["PublicKey.standardVerify", "hashReset", "hashWrite", "hashSave", "hashLoad"], parts x = [x] := by decide +kernel
    have a3 := act_other h (known := known) (k := ⟨name, args, f, n⟩) ((show _ ⊆ reserved by decide +kernel) hn)
    simp only [List.forall_mem_cons, String.reduceAppend] at a0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp only [forms384, forms521] at a3 <;>
      simp only [Forms.act, a0, a3, forms384, forms521, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, String.reduceAppend, String.reduceEq, if_false, or_self,
        Option.ite_none_left_eq_some, Option.some.injEq] at e <;> obtain ⟨-, rfl⟩ := e <;> exact ⟨rfl, rfl⟩
  refine ⟨_, rfl, by simp [this.1], fun _ _ _ => rfl, fun j o ho => ?_, fun i hi => if_neg (by dsimp only at hi ⊢; omega)⟩
  rw [this.2, List.getElem?_map, Option.map_eq_some_iff] at ho
  obtain ⟨i, hi, rfl⟩ := ho
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  rw [List.length_range] at lt
  obtain ⟨t, r⟩ := assumed_typed (F := F) (lanes := lanes) (R := R) hn (b.outs name j args (this.2 ▸ List.mem_map_of_mem (List.mem_range.2 lt)))
  have same : gives C R Q name (args.map (·.ideal fun h => (s.env h).told)) = gives C R Q name (args.map (·.ideal ι)) := by
    refine t.elim (fun t => congrArg _ (List.map_congr_left fun x hx => ?_)) fun t => t _
    have := List.all_eq_true.1 nc x hx
    cases x <;> first | rfl | exact told (b.data _ (.inl hx)) (t _ (List.mem_map_of_mem (f := (·.ideal ι)) hx)) | cases this
  show is _ _ _ (if f ≤ f + j ∧ f + j < f + n then _ else _) _
  rw [if_pos (by omega), same, Nat.add_sub_cancel_left, List.getElem_range]
  exact r j

def sound (c : Params) (F : Forms) (lanes : Bool) (k : Call) : Bool :=
  match plan c F lanes sizes k with
  | some P => good c F P k.count && !isPlain F lanes k && !isAssumed k
  | none => !(isPlain F lanes k && isAssumed k) && (!isAssumed k || k.name == "lent" && k.count == 0 || k.name != "lent" && k.args.all fun | .dat _ | .const _ | .int _ | .items _ => true | _ => false)

/-- STATUS: the premises on primitives can be met: given `Total`, there are primitives that do what `plan` asks of every call that passes `sound`. -/
theorem met (T : Total F.vec C.p) (R Q sh) : ∃ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), ∀ k, sound C.toParams F lanes k → Does (ideal C R Q sh) sizes Φ k := by
  have one (k : Call) : ∃ φ : Call → St (impl h lanes) → Option (St (impl h lanes)), sound C.toParams F lanes k → Does (ideal C R Q sh) sizes φ k := by
    unfold sound Does
    split <;> rename_i e <;> simp only [e, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, true_and]
    · by_cases g : good C.toParams F ‹_› k.count
      · choose t res H using behaves_met (h := h) (lanes := lanes) T g
        exact ⟨fun _ s => some (t s), fun c => ⟨fun s _ => ⟨t s, res s, rfl, H s⟩, by simp [c.1.2], by simp [c.2]⟩⟩
      · exact ⟨fun _ _ => none, fun c => absurd c.1.1 g⟩
    · by_cases a : isAssumed k
      · by_cases l : k.name = "lent"
        · exact ⟨_, fun c => ⟨fun p => by simp [p, a] at c, fun _ => lent_met l (by simpa [a, l] using c.2)⟩⟩
        · exact ⟨_, fun c => ⟨fun p => by simp [p, a] at c, fun _ => assumed_met a l (by simpa [a, l] using c.2)⟩⟩
      · exact ⟨fun k s => (plain s.mem k (k.args.map (value s.env))).map fun d => ⟨s.mem, fun i => if i = k.first then d else s.env i⟩,
          fun _ => ⟨fun _ s d e => by simp only [e, Option.map_some], fun c => absurd c a⟩⟩
  choose φ H using one
  exact ⟨fun k => φ k k, H⟩

end NistP.GoSmall.Trace.Link
