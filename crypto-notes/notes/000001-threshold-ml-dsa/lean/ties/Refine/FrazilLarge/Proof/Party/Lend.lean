import Refine.FrazilLarge.Proof.Party.Fit
/-! # Items that a List names -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)

abbrev Item := ℕ × view.Name
def flat (l : List (Item × Item)) : List Item := l.flatMap fun x => [x.1, x.2]
theorem flat_at : ∀ (l : List (Item × Item)) (i : ℕ), (flat l)[2 * i]? = l[i]?.map (·.1) ∧ (flat l)[2 * i + 1]? = l[i]?.map (·.2)
  | [], _ => by simp [flat]
  | _ :: _, 0 => by simp [flat]
  | _ :: l, i + 1 => by simpa [flat, Nat.mul_add] using flat_at l i
theorem flat_length : ∀ l : List (Item × Item), (flat l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by simpa [flat, Nat.mul_add] using flat_length l
theorem flat_nodup {l : List (Item × Item)} (h : (flat l).Nodup) : (l.map (·.1)).Nodup ∧ (l.map (·.2)).Nodup := by
  have : (l.map (·.1)).Sublist (flat l) ∧ (l.map (·.2)).Sublist (flat l) := by
    clear h
    induction l with
    | nil => exact ⟨.slnil, .slnil⟩
    | cons x l ih => exact ⟨.cons_cons _ (.cons _ ih.1), .cons _ (.cons_cons _ ih.2)⟩
  exact ⟨h.sublist this.1, h.sublist this.2⟩
theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, (f x).isSome
  | [], _, _ => nofun
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, r', hr, -⟩ := e
    simpa [hy] using mapM_all hr

section
variable (m : Memory) (F : ℕ → Option Item)
def Has (i : ℕ) (x : Item) : Prop := if i % 2 = 1 then (m.kitAt x).isSome else (m.attemptAt x).isSome
/-- The first k names are found, distinct and free. -/
def Good (k : ℕ) (l : List Item) : Prop := (List.range k).map F = l.map some ∧ l.Nodup ∧ ∀ i, ∀ x ∈ l[i]?, Has m i x
def pairOf (i : ℕ) : Option (Item × Item) := do pure (← F (2 * i), ← F (2 * i + 1))
variable {m F}
theorem Good.length {k l} (h : Good m F k l) : l.length = k := by simpa using (congrArg List.length h.1).symm
theorem Good.unique {k l l'} (h : Good m F k l) (h' : Good m F k l') : l = l' :=
  List.map_injective_iff.2 (Option.some_injective _) (h.1.symm.trans h'.1)
theorem Good.found {k l} (h : Good m F k l) : ∀ x ∈ l, ∃ i, F i = some x := fun x hx => by
  obtain ⟨i, -, e⟩ := List.mem_map.1 (h.1 ▸ List.mem_map_of_mem (f := some) hx)
  exact ⟨i, e⟩
theorem good_snoc {k l x} : Good m F (k + 1) (l ++ [x]) ↔ Good m F k l ∧ F k = some x ∧ x ∉ l ∧ Has m k x := by
  simp only [Good, List.range_succ, List.map_append, List.map_singleton, List.append_singleton_inj]
  rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩
    have hl : l.length = k := by simpa using (congrArg List.length a).symm
    exact ⟨⟨a, d, fun i y hy => e i y (by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy)⟩, b, c,
      e k x (by simp [← hl])⟩
  · rintro ⟨⟨a, d, e⟩, b, c, g⟩
    have hl : l.length = k := by simpa using (congrArg List.length a).symm
    refine ⟨⟨a, b⟩, ⟨c, d⟩, fun i y hy => ?_⟩
    by_cases z : i < l.length
    · exact e i y (by rwa [Option.mem_def, List.getElem?_append_left z] at hy)
    · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hy
      obtain rfl : i = k := by simp at lt; omega
      simpa [← hl] using g
theorem good_succ {k l} (h : Good m F (k + 1) l) : ∃ l' x, l = l' ++ [x] ∧ Good m F k l' ∧ F k = some x ∧ x ∉ l' ∧ Has m k x := by
  obtain ⟨l', x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simpa using h.length)
  exact ⟨l', x, rfl, good_snoc.1 h⟩
theorem pairs_of : ∀ {n l}, Good m F (2 * n) l → ∃ items, flat items = l ∧ (List.range n).mapM (pairOf F) = some items ∧
    ∀ x ∈ items, (m.attemptAt x.1).isSome ∧ (m.kitAt x.2).isSome
  | 0, l, h => ⟨[], (List.eq_nil_of_length_eq_zero h.length).symm, rfl, nofun⟩
  | n + 1, l, h => by
    obtain ⟨_, y, rfl, h, ey, -, hy⟩ := good_succ (k := 2 * n + 1) h
    obtain ⟨_, x, rfl, h, ex, -, hx⟩ := good_succ h
    obtain ⟨items, rfl, e, a⟩ := pairs_of h
    refine ⟨items ++ [(x, y)], by simp [flat], by simp [List.range_succ, e, pairOf, ex, ey], fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact a z hz
    · cases List.mem_singleton.1 hz
      exact ⟨by simpa [Has] using hx, by simpa [Has, Nat.add_mod] using hy⟩
theorem good_of : ∀ {n items}, (List.range n).mapM (pairOf F) = some items → (∀ x ∈ items, (m.attemptAt x.1).isSome ∧ (m.kitAt x.2).isSome) →
    (flat items).Nodup → Good m F (2 * n) (flat items)
  | 0, items, e, _, _ => by cases e; exact ⟨rfl, .nil, nofun⟩
  | n + 1, items, e, a, d => by
    simp only [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil, pairOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at e
    obtain ⟨l, el, _, ⟨_, ⟨x, ex, y, ey, rfl⟩, _, rfl, rfl⟩, rfl⟩ := e
    have f : flat (l ++ [(x, y)]) = flat l ++ [x] ++ [y] := by simp [flat]
    have last := a (x, y) (by simp)
    rw [f] at d ⊢
    have d1 := (List.nodup_append.1 d).1
    refine good_snoc.2 ⟨good_snoc.2 ⟨good_of el (fun z hz => a z (by simp [hz])) (List.nodup_append.1 d1).1, ex,
      fun c => (List.nodup_append.1 d1).2.2 _ c _ (by simp) rfl, by simpa [Has] using last.1⟩, ey,
      fun c => (List.nodup_append.1 d).2.2 _ c _ (by simp) rfl, by simpa [Has, Nat.add_mod] using last.2⟩
end

theorem find_take (m : Memory) (b : Bytes) {n : ℕ} (h : 10 ≤ n) : m.find (b.take n) = m.find b := by
  simp only [Memory.find, List.take_take, List.drop_take, Nat.min_eq_left (show 8 ≤ n by omega), Nat.min_eq_left (show 2 ≤ n - 8 by omega)]
/-- A name that was found has the digest of its batch, which is the first with this digest. -/
def Found (s : Store) (x : Item) : Prop := ∃ h ∈ s[x.1]?, x.2.batch = h.digest ∧ s.batch (bytes h.digest.val) = some x.1
theorem find_found {m : Memory} {b x} (e : m.find b = some x) : Found m.store x := by
  simp only [Memory.find, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨i, hi, h, hh, rfl⟩ := e
  refine ⟨h, hh, rfl, ?_⟩
  obtain ⟨lt, a, c⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hh
  refine List.findIdx?_eq_some_iff_getElem.2 ⟨lt, by simp, fun k hk z => c k hk ?_⟩
  simp only [decide_eq_true_eq] at a z ⊢
  exact a.trans z
theorem Found.ext {s : Store} {x y : Item} (hx : Found s x) (hy : Found s y) (e : x.1 = y.1) (e' : x.2.index.val = y.2.index.val) : x = y := by
  obtain ⟨i, a, k⟩ := x
  obtain ⟨j, b, l⟩ := y
  obtain ⟨h, h1, h2, -⟩ := hx
  obtain ⟨h', h3, h4, -⟩ := hy
  dsimp only at *
  subst e h2 h4
  cases h1.symm.trans h3
  rw [UScalar.eq_of_val_eq e']

/-- The places of an attempt, a kit and a coin. -/
def aAt (s : Store) (x : Item) := s[x.1]?.bind (·.attempts.val[x.2.index.val]?.join)
def kAt (s : Store) (x : Item) := s[x.1]?.bind (·.kits.val[x.2.index.val]?.join)
def cAt (s : Store) (x : Item) := s[x.1]?.bind (·.coins.val[x.2.index.val]?.join)
theorem at_modify {β : Type} (s : Store) (i k : ℕ) (f : Held → Held) (g : Held → Option β) (h : k = i → ∀ x, g (f x) = g x) :
    (s.modify k f)[i]?.bind g = s[i]?.bind g := by
  rw [List.getElem?_modify]
  cases s[i]? with
  | none => rfl
  | some x => by_cases c : k = i <;> simp [c, h]
theorem lent_at (l : List (Item × Item)) (s : Store) (x : Item) :
    ((∀ y ∈ l, y.1.1 = x.1 → y.1.2.index.val ≠ x.2.index.val) → aAt (l.foldl Memory.lent s) x = aAt s x) ∧
    ((∀ y ∈ l, y.2.1 = x.1 → y.2.2.index.val ≠ x.2.index.val) → kAt (l.foldl Memory.lent s) x = kAt s x) ∧
    cAt (l.foldl Memory.lent s) x = cAt s x := by
  induction l generalizing s with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  | cons y l ih =>
    rw [List.foldl_cons]
    refine ⟨fun h => ((ih _).1 fun z hz => h z (.tail _ hz)).trans ?_, fun h => ((ih _).2.1 fun z hz => h z (.tail _ hz)).trans ?_, (ih _).2.2.trans ?_⟩
    all_goals
      simp only [aAt, kAt, cAt, Memory.lent]
      rw [at_modify, at_modify] <;> intro c _ <;> first | rfl | simp [List.getElem?_set_ne (h y (.head _) c)]
theorem lent_all {p : Profile} (l : List (Item × Item)) (s : Store) (hs : ∀ h ∈ s, FitHeld p h) :
    shape (l.foldl Memory.lent s) = shape s ∧ ∀ h ∈ l.foldl Memory.lent s, FitHeld p h := by
  induction l generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons x l ih =>
    have e : shape (Memory.lent s x) = shape s := by
      rw [Memory.lent, shape_modify, shape_modify] <;> simp
    have a := all_modify x.1.1 hs fun h hh => put_fit (hs h hh) x.1.2.index.val (y := none) nofun
    rw [List.foldl_cons, ← e]
    refine ih _ (all_modify _ a fun h hh => ⟨by simpa using (a h hh).sizes, (a h hh).attempts, fun y hy => ?_⟩)
    rw [putAt_val] at hy
    exact (a h hh).kits y ((List.mem_or_eq_of_mem_set hy).resolve_right nofun)
theorem at_some {β : Type} {s : Store} {i k : ℕ} {g : Held → List (Option β)} {y : β} (e : s[i]?.bind (fun h => (g h)[k]?.join) = some y) :
    ∃ hi : i < s.length, ∃ hk : k < (g s[i]).length, (g s[i])[k] = some y := by
  simp only [Option.bind_eq_some_iff, Option.join_eq_some_iff, List.getElem?_eq_some_iff] at e
  obtain ⟨_, ⟨hi, rfl⟩, hk, e⟩ := e
  exact ⟨hi, hk, e⟩
/-- The position of an attempt and a kit. -/
def placed (m : Memory) (x : Item × Item) : Option Position := do pure ⟨.from [x.1.2, x.2.2] (by simp), ← m.attemptAt x.1, ← m.kitAt x.2⟩
/-- The tests on items, and what follows them. -/
def block (m : Memory) (s : Signer) (S : List ℕ) (μ : Bytes) (coin : Item) (F : ℕ → Option Item) (n : ℕ) : Option (Bytes × Memory) := do
  let κ ← m.coinAt coin
  let items ← (List.range n).mapM (pairOf F)
  let positions ← items.mapM (placed m)
  guard (flat items).Nodup
  let x := starts s S μ (ident coin.2) κ positions
  pure (x.2, { m with store := (items.foldl Memory.lent m.store).modify coin.1 fun h => { h with coins := putAt h.coins coin.2.index.val none }
                      lists := m.lists ++ [x.1] })
theorem block_none {m : Memory} {s S μ coin F n} (h : ¬ ((cAt m.store coin).isSome ∧ ∃ l, Good m F (2 * n) l)) : block m s S μ coin F n = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro y e
  simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff, Memory.coinAt, Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨z, hz, -⟩, items, e1, l, e2, _, e3, -⟩ := e
  refine h ⟨by rw [cAt, Option.bind_eq_some_iff.2 hz]; rfl, _, good_of e1 (fun x hx => ?_) (by by_contra c; simp [guard, c, failure] at e3)⟩
  have := mapM_all e2 x hx
  unfold placed at this
  cases ea : m.attemptAt x.1 <;> cases ek : m.kitAt x.2 <;> simp_all
theorem block_some {m : Memory} {s S μ coin F n z items l} (hz : cAt m.store coin = some z) (e1 : (List.range n).mapM (pairOf F) = some items)
    (e2 : items.mapM (placed m) = some l) (nd : (flat items).Nodup) : block m s S μ coin F n = some ((starts s S μ (ident coin.2) (elK z.val) l).2,
      { m with store := (items.foldl Memory.lent m.store).modify coin.1 fun h => { h with coins := putAt h.coins coin.2.index.val none }
               lists := m.lists ++ [(starts s S μ (ident coin.2) (elK z.val) l).1] }) := by
  have : m.coinAt coin = some (elK z.val) := by rw [Memory.coinAt, show Option.bind _ _ = some z from hz, Option.map_some]
  simp [block, this, e1, e2, guard, nd]
theorem placed_fit {p j} {m : Memory} (h : FitMemory p j m) {x y} (f : Found m.store x.1) (e : placed m x = some y) :
    FitPosition p y ∧ Lent m.store (attemptName y) := by
  simp only [placed, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨a, ha, k, hk, rfl⟩ := e
  obtain ⟨ha, c⟩ := Option.filter_eq_some_iff.1 ha
  obtain ⟨i1, i2, i3⟩ := at_some (g := (·.attempts.val)) ha
  obtain ⟨k1, k2, k3⟩ := at_some (g := (·.kits.val)) hk
  obtain ⟨g, g1, g2, g3⟩ := f
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 g1
  refine ⟨⟨(h.store.2 _ (List.getElem_mem i1)).attempts a (i3 ▸ List.getElem_mem i2), (of_decide_eq_true c).1,
    (h.store.2 _ (List.getElem_mem k1)).kits k (k3 ▸ List.getElem_mem k2)⟩, x.1.1, ?_, _, g1, ?_⟩
  · simpa [attemptName, ident, g2] using g3
  · simpa [attemptName, ident] using i2

end Refine.FrazilLarge.Holder
