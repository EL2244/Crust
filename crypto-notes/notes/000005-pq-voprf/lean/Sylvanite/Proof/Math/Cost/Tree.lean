import Sylvanite.Spec.Math.Cost.Tree
import Sylvanite.Spec.Cost.Machine
import Sylvanite.Proof.Math.Oracle.Basic
/-! Cost with a postcondition, and the laws of `Code.tree`. -/
namespace Sylvanite
namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type} {w : Q → ℕ} {w' : Q' → ℕ}

namespace Bound
theorem mono {c : Comp Q R α} {n m P P'} (h : c.Bound w n P) (e : n ≤ m) (hP : ∀ a, P a → P' a) :
    c.Bound w m P' := by
  induction c generalizing n m with
  | pure a => exact hP a h
  | query q k ih => exact ⟨h.1.trans e, fun r => ih r (h.2 r) (by omega)⟩
  | sample p k ih => exact fun b => ih b (h b) e

theorem cost {c : Comp Q R α} {n P} (h : c.Bound w n P) : c.Cost w n := by
  induction c generalizing n with
  | pure a => exact .pure _ _
  | query q k ih => exact Cost.query' (fun r => ih r (h.2 r)) (by have := h.1; omega)
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h b)

theorem of_cost {c : Comp Q R α} {n} (h : c.Cost w n) : c.Bound w n fun _ => True := by
  induction h with
  | pure a n => trivial
  | query q k n _ ih => exact ⟨by omega, fun r => by simpa using ih r⟩
  | sample p k n _ ih => exact ih

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} {n m k P P'} (h : c.Bound w n P)
    (hf : ∀ a, P a → (f a).Bound w m P') (e : n + m ≤ k) : (c >>= f).Bound w k P' := by
  induction c generalizing n k with
  | pure a => exact (hf a h).mono (by omega) fun _ h => h
  | query q k' ih => exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (by have := h.1; omega)⟩
  | sample p k' ih => exact fun b => ih b (h b) e

theorem map {c : Comp Q R α} {n P} {P' : β → Prop} (h : c.Bound w n P) (f : α → β)
    (hf : ∀ a, P a → P' (f a)) : (f <$> c).Bound w n P' :=
  h.bind (m := 0) hf le_rfl

theorem ask (q : Q) : (ask q : Comp Q R _).Bound w (w q) fun _ => True := ⟨le_rfl, fun _ => trivial⟩

theorem subst {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, (g q).Cost w' (w q)) {c : Comp Q R α} {n P}
    (h : c.Bound w n P) : (c.subst g).Bound w' n P := by
  induction c generalizing n with
  | pure a => exact h
  | query q k ih =>
    exact (of_cost (hg q)).bind (fun r _ => ih r (h.2 r)) (by have := h.1; omega)
  | sample p k ih => exact fun b => ih b (h b)

/-- Through a handler whose bounds hold on states with the invariant `I`, which may count down:
`I m` holds while `m` units of the weight `v` may still be spent. -/
theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} {v : Q → ℕ} (I : ℕ → σ → Prop)
    (hh : ∀ q s m, I (v q + m) s → (h q s).Bound w' (w q) fun o => I m o.2)
    (hI : ∀ m m' s, m ≤ m' → I m' s → I m s)
    {c : Comp Q R α} {n P m} (hc : c.Bound w n P) (hv : c.Cost v m) {s : σ} (hs : I m s) :
    (c.sim h s).Bound w' n fun o => P o.1 ∧ I 0 o.2 := by
  induction c generalizing n m s with
  | pure a => exact ⟨hc, hI _ _ _ (Nat.zero_le _) hs⟩
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hv.of_query
    refine (hh q s (m - v q) (by rwa [Nat.add_sub_cancel' h1])).bind
      (fun o ho => ih o.1 (hc.2 _) (h2 _) ho) (by have := hc.1; omega)
  | sample p k ih => exact fun b => ih b (hc b) (hv.of_sample b) hs

theorem sim' {h : ∀ q, σ → Comp Q' R' (R q × σ)} (I : σ → Prop)
    (hh : ∀ q s, I s → (h q s).Bound w' (w q) fun o => I o.2)
    {c : Comp Q R α} {n P} (hc : c.Bound w n P) {s : σ} (hs : I s) :
    (c.sim h s).Bound w' n fun o => P o.1 ∧ I o.2 :=
  sim (v := fun _ => 0) (fun _ => I) (fun q s _ => hh q s) (fun _ _ _ _ h => h) hc (Cost.zero c)
    (m := 0) hs

end Bound
end Comp

namespace Cost
open Final _root_.Sylvanite.Comp
variable {α : Type} {f : Code α}

/-- The answers recorded, and zero elsewhere. -/
abbrev fill (L : Table) : Bytes → Block := fun b => (L.get b).getD 0

/-- `H`, with ticks ignored. -/
def untick (H : Bytes → Block) : ∀ q : ℕ ⊕ Bytes, SumR (fun _ => Unit) (fun _ => Block) q
  | .inl _ => ()
  | .inr b => H b

theorem Code.Seq.take (hs : f.Seq) (ht : f.Total) {H H'} {i : ℕ}
    (h : ∀ b ∈ (f H).asked.take i, H b = H' b) :
    (f H').asked.take (i + 1) = (f H).asked.take (i + 1) ∧ ((f H).asked.length ≤ i → f H' = f H) := by
  rcases hs H H' (ht H) (ht H') with e | ⟨p, b, s, s', e, e', hb⟩
  · simp [e]
  · have : i ≤ p.length := by
      by_contra hi
      refine hb (h b ?_)
      rw [e, List.take_append]
      obtain ⟨j, hj⟩ : ∃ j, i - p.length = j + 1 := ⟨i - p.length - 1, by omega⟩
      simp [hj]
    refine ⟨?_, fun hl => by rw [e] at hl; simp at hl; omega⟩
    rw [e, e', List.take_append, List.take_append]
    obtain h0 | h0 : i + 1 - p.length = 0 ∨ i + 1 - p.length = 1 := by omega
    all_goals simp [h0]

theorem fill_append (L : Table) (b : Bytes) (a : Block) {x} (hx : x ∈ L.keys) :
    fill (L ++ [⟨b, a⟩]) x = fill L x := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (mt Log.get_eq_none.1 (not_not.2 hx))
  simp only [fill, Log.get, List.dlookup_append] at *
  simp [hr]

theorem fill_new (L : Table) (b : Bytes) (a : Block) (hx : b ∉ L.keys) :
    fill (L ++ [⟨b, a⟩]) b = a := by
  have := Log.get_eq_none.2 hx
  simp only [fill, Log.get, List.dlookup_append] at *
  simp [this]

/-- The strings recorded are the first ones that the code asks. -/
def Code.At (f : Code α) (L : Table) : Prop := L.keys = (f (fill L)).asked.take L.length

theorem Code.At.step (hs : f.Seq) (ht : f.Total) {L : Table} (h : f.At L) {b}
    (hb : (f (fill L)).asked[L.length]? = some b) (a : Block) : f.At (L ++ [⟨b, a⟩]) := by
  have := (hs.take ht (H := fill L) (H' := fill (L ++ [⟨b, a⟩])) (i := L.length)
    fun x hx => (fill_append L b a (h ▸ hx)).symm).1
  rw [Code.At, List.length_append, List.length_singleton, this, List.take_add_one, hb, ← h]
  simp [List.keys]

theorem tree_none (ht : f.Total) {n L} (h : (f (fill L)).asked[L.length]? = none) :
    f.tree n L = .query (.inl (f (fill L)).steps) fun _ => .pure (f (fill L)).val := by
  unfold Code.tree; simp only [h, Option.isNone_eq_false_iff.2 (ht _), Bool.false_eq_true, if_false]

theorem tree_some (ht : f.Total) {n L b} (h : (f (fill L)).asked[L.length]? = some b) :
    f.tree (n + 1) L = .query (.inr b) fun a => f.tree n (L ++ [⟨b, a⟩]) := by
  conv_lhs => unfold Code.tree
  simp only [h, Option.isNone_eq_false_iff.2 (ht _), Bool.false_eq_true, if_false]

/-- On every path, whatever the answers, the tree asks the strings of one run of the code, ticks
its steps and returns its result. `u` weighs steps and `v` strings. -/
theorem tree_bound_aux (hs : f.Seq) (ht : f.Total) {u : ℕ} {v : Bytes → ℕ} {W h : ℕ}
    {P : Option α → Prop} (hh : ∀ H, (f H).asked.length ≤ h)
    (hW : ∀ H, u * (f H).steps + ((f H).asked.map v).sum ≤ W) (hP : ∀ H, P (f H).val) :
    ∀ n (L : Table), f.At L → h ≤ n + L.length →
      (L.keys.map v).sum ≤ W ∧
      (f.tree n L).Bound (Sum.elim (u * ·) v) (W - (L.keys.map v).sum) P := by
  have le : ∀ L : Table, f.At L → (L.keys.map v).sum ≤ ((f (fill L)).asked.map v).sum := fun L hL => by
    rw [hL]; exact ((List.take_sublist _ _).map v).sum_le_sum fun _ _ => Nat.zero_le _
  intro n
  induction n with
  | zero =>
    intro L hL hn
    have := hW (fill L); have := le L hL
    rw [tree_none ht (List.getElem?_eq_none ((hh _).trans (by omega)))]
    exact ⟨by omega, by simp only [Sum.elim_inl]; omega, fun _ => hP _⟩
  | succ n ih =>
    intro L hL hn
    have := hW (fill L); have := le L hL
    refine ⟨by omega, ?_⟩
    cases e : (f (fill L)).asked[L.length]? with
    | none => rw [tree_none ht e]; exact ⟨by simp only [Sum.elim_inl]; omega, fun _ => hP _⟩
    | some b =>
      rw [tree_some ht e]
      have k := fun a => ih _ (hL.step hs ht e a) (by simp; omega)
      simp only [List.keys, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] at k ⊢
      exact ⟨by have := (k 0).1; simp only [Sum.elim_inr]; omega,
        fun a => (k a).2.mono (by simp only [Sum.elim_inr]; omega) fun _ h => h⟩

theorem tree_bound (hs : f.Seq) (ht : f.Total) {u : ℕ} {v : Bytes → ℕ} {W n : ℕ}
    {P : Option α → Prop} (hh : ∀ H, (f H).asked.length ≤ n)
    (hW : ∀ H, u * (f H).steps + ((f H).asked.map v).sum ≤ W) (hP : ∀ H, P (f H).val) :
    (f.tree n []).Bound (Sum.elim (u * ·) v) W P :=
  (tree_bound_aux hs ht hh hW hP n [] (by simp [Code.At]) (by simp)).2

/-- The calls that a coin-free program makes under a fixed function, oldest first. -/
def calls {Q β : Type} {R : Q → Type} (H : ∀ q, R q) : Comp Q R β → List Q
  | .pure _ => []
  | .query q k => q :: calls H (k (H q))
  | .sample _ _ => []

theorem tree_run_aux (hs : f.Seq) (ht : f.Total) (H) :
    ∀ n (L : Table), L.keys = (f H).asked.take L.length → (∀ b ∈ L.keys, fill L b = H b) →
      (f H).asked.length ≤ n + L.length →
      (f.tree n L).eval (untick H) = PMF.pure (f H).val ∧
      calls (untick H) (f.tree n L) =
        ((f H).asked.drop L.length).map .inr ++ [.inl (f H).steps] := by
  have key : ∀ L : Table, L.keys = (f H).asked.take L.length → (∀ b ∈ L.keys, fill L b = H b) →
      (f (fill L)).asked[L.length]? = (f H).asked[L.length]? ∧
      ((f H).asked.length ≤ L.length → f (fill L) = f H) := fun L h1 h2 => by
    have := hs.take ht (H := H) (H' := fill L) (i := L.length) fun b hb => (h2 b (h1 ▸ hb)).symm
    refine ⟨?_, this.2⟩
    have e := congrArg (·[L.length]?) this.1
    simpa [List.getElem?_take] using e
  have fin : ∀ n (L : Table), L.keys = (f H).asked.take L.length → (∀ b ∈ L.keys, fill L b = H b) →
      (f H).asked.length ≤ L.length →
      (f.tree n L).eval (untick H) = PMF.pure (f H).val ∧
      calls (untick H) (f.tree n L) =
        ((f H).asked.drop L.length).map .inr ++ [.inl (f H).steps] := fun n L h1 h2 hl => by
    obtain ⟨k1, k2⟩ := key L h1 h2
    rw [tree_none ht (k1.trans (List.getElem?_eq_none hl)), k2 hl, List.drop_eq_nil_of_le hl]
    exact ⟨rfl, rfl⟩
  intro n
  induction n with
  | zero => exact fun L h1 h2 hn => fin _ L h1 h2 (by omega)
  | succ n ih =>
    intro L h1 h2 hn
    by_cases hl : (f H).asked.length ≤ L.length
    · exact fin _ L h1 h2 hl
    push Not at hl
    have e := List.getElem?_eq_getElem hl
    rw [tree_some ht ((key L h1 h2).1.trans e)]
    have := ih (L ++ [⟨(f H).asked[L.length], H (f H).asked[L.length]⟩])
      (by rw [List.length_append, List.length_singleton, List.take_add_one, e, ← h1]; simp [List.keys])
      (fun b hb => by
        by_cases hb' : b ∈ L.keys
        · rw [fill_append _ _ _ hb', h2 b hb']
        · obtain rfl : b = (f H).asked[L.length] := by simpa [List.keys, show _ ∉ List.map _ _ from hb'] using hb
          exact fill_new _ _ _ hb')
      (by simp; omega)
    refine ⟨this.1, ?_⟩
    rw [List.drop_eq_getElem_cons hl]
    exact congrArg (_ :: ·) (by simpa [untick] using this.2)

/-- Under `H` the tree returns what the code returns. -/
theorem tree_eval (hs : f.Seq) (ht : f.Total) {n H} (hn : (f H).asked.length ≤ n) :
    (f.tree n []).eval (untick H) = PMF.pure (f H).val :=
  (tree_run_aux hs ht H n [] (by simp) (by simp) (by simpa)).1

end Cost
end Sylvanite
