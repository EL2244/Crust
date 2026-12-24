import Refine.Freshet.Proof.Carry.Frame
/-! # The model's steps at a vouch -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {m m' : Dealing.State Y.G} {π : Dealing.Plan Y.G} {α β : Type}

theorem below_then {p : Below Y α} {x : α} (h : below T a k p m = PMF.pure (x, m')) (f : α → Below Y β) :
    below T a k (p >>= f) m = below T a k (f x) m' := by rw [below_bind, h, PMF.pure_bind]
theorem below_discard {p : Below Y α} {x : α} (h : below T a k p m = PMF.pure (x, m')) : below T a k (discard p) m = PMF.pure ((), m') := by
  rw [discard, LawfulFunctor.map_const, Function.comp_apply, below_map, h, PMF.pure_map]
theorem below_each {n : ℕ} {f : Fin n → Below Y Unit} (S : ℕ → Dealing.State Y.G)
    (h : ∀ i : Fin n, below T a k (f i) (S i) = PMF.pure ((), S (i + 1))) : below T a k (each n f) (S 0) = PMF.pure (fun _ => (), S n) := by
  induction n generalizing S with
  | zero => exact congrArg (fun v => PMF.pure (v, S 0)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, below_then (m := S 0) (m' := S (0 + 1)) (h 0), below_then (ih (fun i => S (i + 1)) fun i => h i.succ), below_pure]

theorem put_proc (q : Dealing.Process Y.G) : (m.put κ l q).proc κ l = q := by simp only [Dealing.State.put, update_self]
theorem put_put (q q' : Dealing.Process Y.G) : (m.put κ l q).put κ l q' = m.put κ l q' := by simp only [Dealing.State.put, update_self, update_idem]
theorem put_self : m.put κ l (m.proc κ l) = m := by simp only [Dealing.State.put, update_eq_self]
/-- A new process with the same dealings, decisions, columns and votes. -/
theorem at_put (keys table rows) : Frame.ModelAt κ l m (m.put κ l { m.proc κ l with keys := keys, table := table, rows := rows }) :=
  .put rfl (fun _ => id) (fun _ => id) fun _ _ => id

/-- The key vector that the openings give. -/
def keyFrom (T : Y.Table) (κ : Fin Y.U) (π : Dealing.Plan Y.G) (ops : Fin Y.K → Fin Y.G.D → Op) (c : Fin Y.K) : Vec 6 Fq :=
  π.sum c - ∑ j, (T (.commit (κ, π.place (.inl c) j) (ops c j)) : Dig × _root_.RangeKeys.Cover Y.G.toSetting).2.1
theorem keys_run (hl : l ∉ Y.C) (hp : m.HoldsPlan κ l π) (h0 : (m.proc κ l).keys = fun _ => none) (ops : Fin Y.K → Fin Y.G.D → Op)
    (fit : ∀ c j, (T (.commit (κ, π.place (.inl c) j) (ops c j)) : Dig × _root_.RangeKeys.Cover Y.G.toSetting).1 =
      π.deal.cm (π.place (.inl c) j).1 (π.place (.inl c) j).2) :
    below T a k (each Y.K fun c => discard (ask κ l (.key c (ops c)))) m =
      PMF.pure (fun _ => (), m.put κ l { m.proc κ l with keys := fun c => some (keyFrom T κ π ops c) }) := by
  let S (i : ℕ) := m.put κ l { m.proc κ l with keys := fun c => if c.val < i then some (keyFrom T κ π ops c) else none }
  have s0 : S 0 = m := by
    simp only [S, Nat.not_lt_zero, if_false, ← h0]; exact put_self
  have sK : S Y.K = m.put κ l { m.proc κ l with keys := fun c => some (keyFrom T κ π ops c) } := by
    simp only [S, Fin.is_lt, if_true]
  rw [← sK]
  refine s0 ▸ below_each S fun c => below_discard (x := some ()) ?_
  have hp' : (S c).HoldsPlan κ l π := (at_put _ _ _).holdsPlan hp
  rw [below_ask T a k κ hl, Dealing.act]
  simp only [hp'.1]
  rw [if_pos ⟨hp', by simp only [S, put_proc, lt_irrefl, if_false]⟩,
    Fix.then (Fix.each_pure (v := fun j => T (.commit (κ, π.place (.inl c) j) (ops c j))) fun j => rfl), if_pos (fit c), Fix.pure]
  simp only [S, put_proc, put_put]
  congr 4
  · exact hp.1.symm
  funext c'
  by_cases e : c' = c
  · subst e; simp [keyFrom]
  · have : c'.val < c.val + 1 ↔ c'.val < c.val := by have := Fin.val_ne_of_ne e; omega
    simp only [update_of_ne e, this]
theorem table_run (hl : l ∉ Y.C) (hp : m.HoldsPlan κ l π) {keys : Fin Y.K → Vec 6 Fq} (hk : (m.proc κ l).keys = fun c => some (keys c))
    (h0 : (m.proc κ l).table = none) {entries : Entries Y} (he : π.Entries entries) (tb : Bytes) :
    below T a k (ask κ l (.table entries tb)) m = PMF.pure (some (), m.put κ l { m.proc κ l with
      table := some (T (.g (.table (.ofFn (T (.tab κ π keys) : Dig) ++ tb) (Y.G.ents κ entries))), entries) }) := by
  rw [below_ask T a k κ hl, Dealing.act]
  simp only [hp.1]
  rw [if_pos ⟨hp, fun c => by simp [hk], h0, he⟩]
  rw [show (fun c => ((m.proc κ l).keys c).getD 0) = keys from funext fun c => by simp [hk], ← hp.1]
  rfl
theorem vouch_run (hl : l ∉ Y.C) {keys : Fin Y.K → Vec 6 Fq} (hk : (m.proc κ l).keys = fun c => some (keys c)) {tab : Dig} {entries}
    (ht : (m.proc κ l).table = some (tab, entries)) : ∃ V, m.vouched ⊆ V ∧ (∀ c, (l, (PK.of a (keys c)).encode ++ (.ofFn tab ++ zeros c)) ∈ V) ∧
      below T a k (each Y.K fun c => discard (ask κ l (.vouch c))) m = PMF.pure (fun _ => (), { m with vouched := V }) := by
  let f (c : ℕ) : Party Y × Bytes := (l, if h : c < Y.K then (PK.of a (keys ⟨c, h⟩)).encode ++ (.ofFn tab ++ zeros c) else [])
  let S (i : ℕ) : Dealing.State Y.G := { m with vouched := (List.range i).reverse.map f ++ m.vouched }
  refine ⟨(S Y.K).vouched, List.subset_append_right _ _, fun c => List.mem_append_left _ (List.mem_map.2 ⟨c.val, by simp, by simp [f]⟩), ?_⟩
  refine below_each S fun c => below_discard (x := some ()) ?_
  rw [below_ask T a k κ hl, Dealing.act]
  simp only [S, hk, ht, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.cons_append, f,
    c.is_lt, dif_pos]
  rfl

end Refine.Freshet.Whole.Vouch
