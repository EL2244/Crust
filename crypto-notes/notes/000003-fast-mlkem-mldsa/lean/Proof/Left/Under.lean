import TCB.Left
import Proof.Top.Worlds
import Proof.Kem.Backs
import Proof.Dsa.Backs
import Proof.Sha3.Final
/-! # Local routines exist, and the claim follows from its parts -/
namespace PQ
open NistP.Edge Top
open Spec.Keccak (little real)

/-! ## Results that do not depend on the bytes past the end of a string -/

/-- For each input, whether `Param.core` drops it. -/
def Param.drops : Param → List Bool
  | .buffer n _ [(0, k), (_, _)] [] [] _ => [false, decide (n ≤ k + 64)]
  | a => (inSize a).map fun _ => false

def Sig.overrun (g : Sig) : List Nat := ((g.params.flatMap Param.drops).zipIdx.filter (·.1)).map (·.2)

/-- The postcondition does not depend on the inputs `D`. -/
def Meaning.Ignores (μ : Meaning) (D : List Nat) : Prop :=
  ∀ i i' o, i.map (·.length) = μ.sig.inSizes → i'.map (·.length) = μ.sig.inSizes → o.map (·.length) = μ.sig.outSizes →
    (∀ j ∉ D, i[j]? = i'[j]?) → μ.post i o → μ.post i' o

theorem Meaning.Ignores.mono {μ : Meaning} {D D'} (h : μ.Ignores D) (k : D'.all D.contains = true) : μ.Ignores D' :=
  fun i i' o a b c e => h i i' o a b c fun j n => e j fun m => n (List.contains_iff_mem.1 (List.all_eq_true.1 k j m))

theorem Meaning.ignores_nil (μ : Meaning) : μ.Ignores [] := fun _ _ _ _ _ _ e p => List.ext_getElem? (fun j => e j List.not_mem_nil) ▸ p

theorem Meaning.Same.ignores {μ ν : Meaning} {D} (h : μ.Same ν) (k : μ.Ignores D) : ν.Ignores D := fun i i' o a b c e p =>
  have s := h.sig
  (h.post _ _ (s ▸ b) (s ▸ c)).1 (k i i' o (s ▸ a) (s ▸ b) (s ▸ c) e ((h.post _ _ (s ▸ a) (s ▸ c)).2 p))

theorem core_one {m m0 m' : Mem} {a x A} (fit : Param.areas m0 a x = some A) :
    (inOf m (a, x)).length = a.drops.length ∧ (inOf m (a.core, x)).length = (inOf m' (a.core, x)).length ∧
    (inOf m (a.core, x) = inOf m' (a.core, x) → ∀ j : Nat, a.drops[j]? ≠ some true → (inOf m (a, x))[j]? = (inOf m' (a, x))[j]?) := by
  unfold Param.drops Param.core
  split
  · obtain ⟨q, rfl, -⟩ := areas_buffer fit
    simp only []
    split
    · refine ⟨rfl, rfl, fun e j n => ?_⟩
      match j with
      | 0 => simpa [inOf] using e
      | 1 => simp [*] at n
      | _ + 2 => rfl
    · exact ⟨rfl, rfl, fun e _ _ => by rw [e]⟩
  · split
    · rename_i h; exact (h _ _ _ _ _ _ rfl).elim
    · refine ⟨?_, ?_, fun e _ _ => by rw [e]⟩ <;> cases a <;> cases x <;> simp only [Param.areas, reduceCtorEq] at fit <;> simp [inOf, inSize]

theorem core_all {m m0 m' : Mem} : ∀ {l : List Param} {args : List Val} {A}, (l.zip args).mapM (fun x => x.1.areas m0 x.2) = some A → args.length = l.length →
    ((l.map Param.core).zip args).flatMap (inOf m) = ((l.map Param.core).zip args).flatMap (inOf m') →
    ∀ j : Nat, (l.flatMap Param.drops)[j]? ≠ some true → ((l.zip args).flatMap (inOf m))[j]? = ((l.zip args).flatMap (inOf m'))[j]?
  | [], _, _, _, _, _, _, _ => rfl
  | a :: l, x :: args, _, e, len, same, j, n => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨A, e1, B, e2, -⟩ := e
    obtain ⟨l1, l2, k⟩ := core_one (m := m) (m' := m') e1
    have l3 := (core_one (m := m') (m' := m') e1).1
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons] at same n ⊢
    obtain ⟨s1, s2⟩ := List.append_inj same l2
    by_cases c : j < a.drops.length
    · rw [List.getElem?_append_left c] at n
      rw [List.getElem?_append_left (l1 ▸ c), List.getElem?_append_left (l3 ▸ c), k s1 j n]
    · rw [List.getElem?_append_right (by omega)] at n
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l1, l3]
      exact core_all e2 (by simpa using len) s2 _ n

theorem core_same {g : Sig} {m m' args} (fits : g.Fits m args true) (e : g.coreCells m args = g.coreCells m' args) :
    ∀ j ∉ g.overrun, (g.inCells m args)[j]? = (g.inCells m' args)[j]? := fun j n =>
  let ⟨len, _, h, _⟩ := fits
  core_all h len e j fun c => n (List.mem_map.2 ⟨(true, j), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 c, rfl⟩, rfl⟩)

/-! ## Local routines -/

def byteIn : Cell → Spec.Byte
  | .byte x => x.toBitVec
  | _ => 0

/-- The inputs, with zeros where memory is not initialised. -/
def Sig.read (g : Sig) (m : Mem) (args : List Val) : List Bytes := (g.inCells m args).map (·.map byteIn)

theorem fills_read {c : List (List Cell)} {i} (h : Fills c i) : Fills c (c.map (·.map byteIn)) := by
  refine ⟨by simp, fun j hj => ?_⟩
  have lt : j < c.length := by simpa using hj
  have f := h.2 j (h.1 ▸ lt)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_map] at f ⊢
  refine ⟨by simp, fun k hk => ?_⟩
  have lk : k < c[j].length := by simpa using hk
  rcases f.2 k (f.1 ▸ lk) with e | e
  · left; rw [List.getElem_map, (List.getElem?_eq_some_iff.1 e).2, e]; rfl
  · exact .inr e

theorem read_of_filled {c : List (List Cell)} {i : List Bytes} (h : filled (fun _ _ => 0) c = i.map cells) : i = c.map (·.map byteIn) := by
  have := congrArg (List.map (·.map byteIn)) h
  have b : ∀ x : Bytes, (cells x).map byteIn = x := fun x => by simp [cells, byteIn, Function.comp_def]
  simp only [List.map_map, Function.comp_def, b, List.map_id'] at this
  refine this ▸ List.ext_getElem (by simp [filled]) fun j _ _ => List.ext_getElem (by simp [filled]) fun k _ _ => ?_
  simp only [filled, List.getElem_map, List.getElem_mapIdx]
  split
  · rename_i e; rw [e]; rfl
  · rfl

/-- A call writes given results, and nothing else. -/
theorem writes {g : Sig} {m args} {outs : List Bytes} (tidy : g.tidy = true) (fits : g.Fits m args true) (len : outs.map (·.length) = g.outSizes) :
    let T := (g.params.zip args).flatMap targets
    ∃ r : Val × Mem, g.outCells r.2 args r.1 = outs.map cells ∧ (if g.status then ∃ n, n < 2 ^ 64 ∧ r.1 = .int n else r.1 = .unset) ∧
      r.2.size = m.size ∧ (∀ b, form r.2 b = form m b) ∧ T.map (fun t => r.2.read t.1 t.2) = (outs.take T.length).map cells ∧
      ∀ b o, r.2.cell b o = m.cell b o ∨ (g.Writes args b o ∧ ∃ x, r.2.cell b o = .byte x) ∧ ∃ t ∈ T, b = t.1.blk ∧ t.1.off ≤ o ∧ o < t.1.off + t.2 := by
  obtain ⟨la, l, e, ok, ap⟩ := fits
  obtain ⟨t1, t2, t3⟩ := targets_ok e (fun x hx => by
    simpa [Sig.tidy] using List.all_eq_true.1 tidy x.1 (List.of_mem_zip hx).1) ap
  have sz : ((g.params.zip args).flatMap targets).map (·.2) ++ (if g.status then [8] else []) = g.outSizes := by
    rw [t2, Sig.outSizes]; congr 1
    exact flatMap_eq (by simp [la]) fun i a b ha hb => by
      cases Option.some.inj (hb.symm.trans (List.getElem?_zip_eq_some.1 ha).1); rfl
  rw [← sz] at len
  obtain ⟨o1, o2, rfl, l1, l2⟩ := List.map_eq_append_iff.1 len
  obtain ⟨m', -, r, s, f, c⟩ := fill_targets _ o1 m l1 t1 fun t ht => by
    obtain ⟨a, ha, _, k⟩ := t3 t ht
    have := (Mem.ok_iff ..).1 (ok a ha).1
    simp only [widen, ite_true] at this
    rw [k.1]; omega
  have oc (v) : g.outCells m' args v = o1.map cells ++ if g.status then [(encode 8 v).getD []] else [] := by
    rw [← r, Sig.outCells, List.map_flatMap]; congr 2
    funext ⟨a, x⟩; cases a <;> cases x <;> simp [targets, spanCells]
  have wr := fun b o => (c b o).imp_right fun ⟨⟨t, ht, k⟩, y⟩ => And.intro (And.intro (show g.Writes args b o by
      obtain ⟨⟨a, x⟩, hz, ht⟩ := List.mem_flatMap.1 ht
      cases a <;> cases x <;> simp only [targets, List.not_mem_nil, List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      simp only [plus] at k
      exact ⟨_, _, _, _, _, _, _, s, hz, List.mem_append_left _ hs, k.1, k.2.1, by omega⟩) y) (Exists.intro t (And.intro ht k))
  have tk : (o1 ++ o2).take ((g.params.zip args).flatMap targets).length = o1 := List.take_left' (by simpa using congrArg List.length l1)
  cases st : g.status <;> simp only [st, ite_true, Bool.false_eq_true, ite_false] at l2 oc
  · cases List.map_eq_nil_iff.1 l2
    exact ⟨(.unset, m'), by simp [oc], by simp, s, f, tk.symm ▸ r, wr⟩
  · obtain ⟨b, rfl, hb⟩ := List.map_eq_singleton_iff.1 l2
    have := word_of_little hb
    exact ⟨(.int (little b), m'), by rw [oc, encode_word, this.2]; simp, by simpa using this.1, s, f, tk.symm ▸ r, wr⟩

/-- As `obeyed`, with local functions: the results are chosen from the arguments and the inputs that `Param.core` keeps. -/
theorem obeyed_locally {R : String → Meaning → Prop} (h : ∀ f μ, R f μ → (μ.Total ∧ μ.sig.tidy = true) ∧ μ.Ignores μ.sig.overrun)
    (one : ∀ f μ μ' m m' args, R f μ → R f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ') :
    ∃ X Λ, ∀ f μ, R f μ → Obeys X f μ ∧ Shows Λ f μ ∧ Local X f μ := by
  classical
  obtain ⟨-, _, Λ, shows⟩ := obeyed (fun f μ r => (h f μ r).1) one
  let Valid (μ : Meaning) m args := μ.sig.Fits m args true ∧ Fills (μ.sig.inCells m args) (μ.sig.read m args) ∧ μ.pre (μ.sig.read m args)
  let Good (μ : Meaning) args c (o : List Bytes) := o.map (·.length) = μ.sig.outSizes ∧
    ∀ m, Valid μ m args → μ.sig.coreCells m args = c → μ.post (μ.sig.read m args) o
  let outs (μ : Meaning) args c := Classical.epsilon (Good μ args c)
  have good : ∀ f μ m args, R f μ → Valid μ m args → Good μ args (μ.sig.coreCells m args) (outs μ args (μ.sig.coreCells m args)) := fun f μ m args r v => by
    obtain ⟨o, lo, p⟩ := (h f μ r).1.1 _ (fills_sizes v.1 v.2.1) v.2.2
    refine Classical.epsilon_spec ⟨o, lo, fun m' v' e => (h f μ r).2 _ _ o (fills_sizes v.1 v.2.1) (fills_sizes v'.1 v'.2.1) lo (fun j n => ?_) p⟩
    simp only [Sig.read, List.getElem?_map, core_same v.1 e.symm j n]
  let Gives (μ : Meaning) m args (r : Val × Mem) := let T := (μ.sig.params.zip args).flatMap targets; let o := outs μ args (μ.sig.coreCells m args)
    μ.sig.outCells r.2 args r.1 = o.map cells ∧ (if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ r.1 = .int n else r.1 = .unset) ∧
      r.2.size = m.size ∧ (∀ b, form r.2 b = form m b) ∧ T.map (fun t => r.2.read t.1 t.2) = (o.take T.length).map cells ∧
      ∀ b o, r.2.cell b o = m.cell b o ∨ (μ.sig.Writes args b o ∧ ∃ x, r.2.cell b o = .byte x) ∧ ∃ t ∈ T, b = t.1.blk ∧ t.1.off ≤ o ∧ o < t.1.off + t.2
  let A f args m r := ∃ μ, R f μ ∧ Valid μ m args ∧ Gives μ m args r
  let X : Outside := fun f args m => if e : ∃ r, A f args m r then some e.choose else none
  have got : ∀ f μ m args r, R f μ → μ.sig.Fits m args true → X f args m = some r → Valid μ m args ∧ Gives μ m args r := fun f μ m args r a fits e => by
    simp only [X] at e
    split at e <;> cases e
    rename_i e
    obtain ⟨μ', r', v, g⟩ := e.choose_spec
    cases one f μ μ' m m args a r' fits v.1
    exact ⟨v, g⟩
  refine ⟨X, Λ, fun f μ r => ⟨fun m args fits ⟨_, fill⟩ pre => ?_, (shows f μ r).2, fun _ _ _ => 0, fun m args v n fits e => ⟨fun ins z _ => ?_, fun m' v' n' fits' e' _ c => ?_⟩⟩⟩
  · have v : Valid μ m args := ⟨fits, fills_read fill, pre _ (fills_read fill)⟩
    have k := good f μ m args r v
    have e : ∃ x, A f args m x := let ⟨x, a⟩ := writes (h f μ r).1.2 fits k.1; ⟨x, μ, r, v, a⟩
    have q : X f args m = some e.choose := by simp only [X, e, dite_true]
    obtain ⟨-, a, b, c, d, -, w⟩ := got f μ m args _ r fits q
    exact ⟨_, _, e.choose.1, e.choose.2, v.2.1, q, k.2 m v rfl, a, b, c, d, fun b o => (w b o).imp_right (·.1)⟩
  · obtain ⟨v, g⟩ := got f μ m args _ r fits e
    have k := good f μ m args r v
    exact ⟨_, read_of_filled z ▸ k.2 m v rfl, k.1, g.1⟩
  · obtain ⟨-, a, -, -, -, t, w⟩ := got f μ m args _ r fits e
    obtain ⟨-, a', -, -, -, t', w'⟩ := got f μ m' args _ r fits' e'
    rw [← c] at a' t'
    have hit : ∀ b o, (∃ t ∈ (μ.sig.params.zip args).flatMap targets, b = t.1.blk ∧ t.1.off ≤ o ∧ o < t.1.off + t.2) → n.cell b o = n'.cell b o := by
      rintro _ o ⟨x, hx, rfl, lo, hi⟩
      have := congrArg (·[o - x.1.off]?) (List.map_inj_left.1 (t.trans t'.symm) x hx)
      simpa only [read_get (show o - x.1.off < x.2 by omega), Option.some.injEq, Nat.add_sub_cancel' lo] using this
    refine ⟨a.trans a'.symm, fun b o => ?_⟩
    rcases w b o with u | u
    · exact (w' b o).symm.imp (hit b o ·.2) (⟨u, ·⟩)
    · exact .inl (hit b o u.2)

theorem Meaning.Same.local {μ ν : Meaning} (h : μ.Same ν) {X f} (k : Local X f ν) : Local X f μ := by
  obtain ⟨g, p, q, s, _⟩ := μ
  obtain ⟨_, _, q', _, _⟩ := ν
  obtain ⟨rfl, rfl, h⟩ : g = _ ∧ p = _ ∧ _ := ⟨h.sig, h.pre, h.post⟩
  obtain ⟨u, k⟩ := k
  refine ⟨u, fun m args v n fits e => ⟨fun i z pre => ?_, (k m args v n fits e).2⟩⟩
  obtain ⟨o, post, lo, oc⟩ := (k m args v n fits e).1 i z pre
  refine ⟨o, (h i o ?_ lo).2 post, lo, oc⟩
  have := congrArg (List.map List.length) z
  rw [show (filled (u args) (g.inCells m args)).map List.length = (g.inCells m args).map List.length from
    List.ext_getElem (by simp [filled]) fun _ _ _ => by simp [filled]] at this
  simp only [List.map_map, Function.comp_def, List.length_map, cells] at this
  obtain ⟨len, l, e1, -⟩ := fits
  rw [← this, inCells_eq, List.map_flatMap]
  refine flatMap_eq (by simp [len]) fun i a b ha hb => ?_
  obtain ⟨y, -, k⟩ := mapM_get e1 i a ha
  obtain ⟨b', x⟩ := a
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans (List.getElem?_zip_eq_some.1 ha).1)
  cases b <;> cases x <;> simp only [Param.areas, reduceCtorEq] at k <;> simp [inOf, spanCells, encode, Function.comp_def, List.map_const']

theorem Build.cleared_of {B : Build} {P C R api opened} (h : B.Formed P C R) (ignores : ∀ π f μ, R π f μ → μ.Ignores μ.sig.overrun)
    (stands : ∀ e ∈ called B.text, B.Stands P C e.1 e.2) (blind : Blind (linked B.text) R api)
    (leaves : ∀ π X Λ, (∀ f μ, R π f μ → Obeys X f μ ∧ Shows Λ f μ ∧ Local X f μ) → ∀ f μ, api π f μ → ∀ g, Like μ.sig g →
      Leaves (linked B.text) X Λ f { μ with sig := g } (opened f)) : B.Cleared api opened :=
  let ⟨Q, a, b, c, d⟩ := h.routines
  ⟨P, C, Q, a, stands, fun π => obeyed (fun f μ h => (b π f μ h).1) (c π),
    blind.mono fun π _ _ o f μ r => let ⟨ν, q, e⟩ := d π f μ r; e.obeyed (o f ν q),
    fun π => ⟨obeyed_locally (fun f μ q => ⟨(b π f μ q).1, let ⟨ν, r, e⟩ := (b π f μ q).2; e.sig ▸ e.ignores (ignores π f ν r)⟩) (c π),
      fun X Λ o => leaves π X Λ fun f μ r => let ⟨ν, q, e⟩ := d π f μ r
        have k := e.obeyed ⟨(o f ν q).1, (o f ν q).2.1⟩; ⟨k.1, k.2, e.local (o f ν q).2.2⟩⟩⟩

end PQ
