import Refine.Frazil.Proof.Fit.Requests
/-! # The entry List as a signer reads it -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf Holder Desk
open frazil.profile (Profile)
open frazil.stock (Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

theorem Joining_ok {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem firsts_facts (l : List Bytes) : (∀ x ∈ l, x ∈ firsts l) ∧ (∀ x ∈ firsts l, x ∈ l) ∧ (firsts l).length ≤ l.length := by
  suffices h : ∀ (l seen : List Bytes), let r := l.foldl (fun seen x => if x ∈ seen then seen else seen ++ [x]) seen
      (∀ x, x ∈ r ↔ x ∈ seen ∨ x ∈ l) ∧ r.length ≤ seen.length + l.length by
    obtain ⟨a, b⟩ := h l []
    exact ⟨fun x hx => (a x).2 (.inr hx), fun x hx => by simpa using (a x).1 hx, by simpa [firsts] using b⟩
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro seen
    obtain ⟨a, b⟩ := ih (if y ∈ seen then seen else seen ++ [y])
    refine ⟨fun x => (a x).trans ?_, b.trans ?_⟩
    · by_cases c : y ∈ seen
      · simp only [c, if_true, List.mem_cons]
        exact ⟨fun h => h.imp_right .inr, fun h => h.elim .inl fun h => h.elim (fun e => .inl (e ▸ c)) .inr⟩
      · simp [c, or_assoc]
    · split <;> simp <;> omega
theorem mapM_range_ok {α : Type} (f : ℕ → Except Abort α) : ∀ (l : List α) (s : ℕ), (∀ (i : ℕ) x, l[i]? = some x → f (s + i) = .ok x) →
    (List.range' s l.length).mapM f = .ok l
  | [], _, _ => rfl
  | a :: l, s, h => by
    rw [List.length_cons, List.range'_succ, List.mapM_cons, show f s = .ok a from h 0 a rfl,
      mapM_range_ok f l (s + 1) fun i x e => by rw [Nat.add_right_comm]; exact h (i + 1) x e]
    rfl
/-- The items of a List in order. -/
def itemsOf (p : Profile) (coin : Ident) (l : List (Ident × Ident)) : List Ident := coin :: l.flatMap fun x => if Three p then [x.1, x.2] else [x.1]
theorem items_facts (p : Profile) (coin : Ident) (l : List (Ident × Ident)) (h : ¬ Three p → ∀ x ∈ l, x.2 = x.1) :
    (itemsOf p coin l).length = 1 + Memory.each p * l.length ∧ Memory.pairs p (itemsOf p coin l) = l := by
  obtain ⟨a, b⟩ := flat_at (fun x : Ident × Ident => if Three p then [x.1, x.2] else [x.1]) (Memory.each p) l fun x _ => by
    unfold Memory.each; split <;> rfl
  have n : (itemsOf p coin l).length = 1 + Memory.each p * l.length := by rw [itemsOf, List.length_cons, a, Nat.add_comm]
  refine ⟨n, ?_⟩
  have he : 0 < Memory.each p := by unfold Memory.each; split <;> omega
  unfold Memory.pairs
  rw [n, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ he]
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  have b := b i _ (List.getElem?_eq_getElem hi) []
  rw [List.append_nil] at b
  have b0 := congrArg (·[0]?) b
  have b1 := congrArg (·[1]?) b
  simp only [List.getElem_map, List.getElem_range, itemsOf, Nat.add_comm 1, Nat.mul_succ, getElem!_def]
  by_cases t : Three p
  · simp only [Memory.each, t, if_true, List.getElem?_take, List.getElem?_drop] at b0 b1 ⊢
    simp only [List.getElem?_cons_succ]
    simp_all
  · simp only [Memory.each, t, if_false, List.getElem?_take, List.getElem?_drop] at b0 ⊢
    simp only [List.getElem?_cons_succ]
    have := h t _ (List.getElem_mem hi)
    simp only [Nat.one_mul, Nat.add_zero, Nat.lt_one_iff, if_true, List.getElem?_cons_zero] at b0 ⊢
    rw [b0]
    exact Prod.ext rfl this.symm

theorem names_read {p : Profile} {m : Memory} {S coin} {l : List (Ident × Ident)} (h1 : 1 ≤ l.length) (h2 : l.length ≤ 16)
    (hl : (itemsOf p coin l).length = 1 + Memory.each p * l.length) (f : ∀ x ∈ itemsOf p coin l, Finds m.store x) :
    m.names p ((listEntry p S coin l).drop 5) = .ok (itemsOf p coin l) := by
  set I := itemsOf p coin l with hI
  set B := firsts (I.map (·.1)) with hB
  obtain ⟨m1, m2, m3⟩ := firsts_facts (I.map (·.1))
  have he : Memory.each p ≤ 2 := by unfold Memory.each; split <;> omega
  have hb : B.length ≤ 33 := by
    rw [List.length_map, hl] at m3
    nlinarith
  obtain ⟨a1, a2⟩ := flat_at (fun x : Bytes => x.take 8) 8 B fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (m2 x hx)
    simp [(f y hy).1.1]
  obtain ⟨c1, c2⟩ := flat_at (fun x : Ident => le 1 (B.idxOf x.1) ++ le 2 x.2) 3 I fun x _ => by simp
  set U := B.flatMap (·.take 8)
  set V := I.flatMap fun x : Ident => le 1 (B.idxOf x.1) ++ le 2 x.2
  have e : (listEntry p S coin l).drop 5 = Fin.ofNat 256 B.length :: (U ++ (Fin.ofNat 256 l.length :: V)) := by
    show (le 1 0 ++ le 4 S ++ le 1 B.length ++ U ++ le 1 l.length ++ V).drop 5 = _
    simp only [List.append_assoc]
    rw [← List.append_assoc, List.drop_left' (by simp), le_one', le_one']
    rfl
  have v0 : byteAt (Fin.ofNat 256 B.length :: (U ++ (Fin.ofNat 256 l.length :: V))) 0 = B.length := Nat.mod_eq_of_lt (by omega)
  have v1 : byteAt (Fin.ofNat 256 B.length :: (U ++ (Fin.ofNat 256 l.length :: V))) (1 + 8 * B.length) = l.length := by
    rw [Nat.add_comm, byteAt_succ, ← a1]
    exact (byteAt_app _ _ 0).trans (Nat.mod_eq_of_lt (by omega))
  unfold Memory.names
  simp only [e, v0, v1]
  rw [show need _ _ = .ok () from need_ok.2 ⟨h1, h2, by simp only [List.length_cons, List.length_append, a1, c1, hl]; omega⟩, ← hl,
    List.range_eq_range']
  refine (Joining_ok _ _).trans (mapM_range_ok _ I 0 fun i x hx => ?_)
  have hm := List.mem_of_getElem? hx
  obtain ⟨w, h, hh, hd⟩ := f x hm
  have ix : B.idxOf x.1 < B.length := List.idxOf_lt_length_of_mem (m1 _ (List.mem_map_of_mem hm))
  have d : (Fin.ofNat 256 B.length :: (U ++ (Fin.ofNat 256 l.length :: V))).drop (2 + 8 * B.length + 3 * (0 + i)) =
      Fin.ofNat 256 (B.idxOf x.1) :: (le 2 x.2 ++ (V.drop (3 * i)).drop 3) := by
    have c := c2 i x hx []
    rw [List.append_nil] at c
    rw [show 2 + 8 * B.length + 3 * (0 + i) = (8 * B.length + (3 * i + 1)) + 1 by omega, List.drop_succ_cons, ← List.drop_drop,
      List.drop_left' a1, List.drop_succ_cons, ← List.take_append_drop 3 (V.drop (3 * i)), c, le_one']
    simp
  have v2 : byteAt (Fin.ofNat 256 (B.idxOf x.1) :: (le 2 x.2 ++ (V.drop (3 * i)).drop 3)) 0 = B.idxOf x.1 := Nat.mod_eq_of_lt (by omega)
  simp only [d, v2]
  rw [show need _ _ = .ok () from need_ok.2 ix, Nat.add_comm 1, List.drop_succ_cons,
    a2 _ x.1 (by rw [List.getElem?_eq_getElem ix, List.getElem_idxOf]) _, show m.store.held (x.1.take 8) = some h from hh,
    List.drop_succ_cons, List.drop_zero, List.take_left' (by simp), number_le, Nat.mod_eq_of_lt (by have := w.2; omega)]
  show Except.ok (bytes h.digest.val, x.2) = _
  rw [hd]

theorem lists_holds : Lists := by
  intro aes s m S coin l g p hS h1 h2 fc fl
  obtain ⟨n, pr⟩ := items_facts p coin l fun t x hx => by simpa [t] using (fl x hx).2
  have nm := names_read (m := m) (S := S) h1 h2 n fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact fc
    · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
      have := fl y hy
      split at hx <;> rename_i t <;> simp only [t, if_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at hx this
      · rcases hx with rfl | rfl
        exacts [this.1, this.2]
      · exact hx ▸ this.1
  refine ⟨⟨_, nm, rfl, pr⟩, fun A digests sg k1 k2 ln fr of sv dg => ?_⟩
  obtain ⟨h, hh, -⟩ := id fr
  refine ⟨h, hh, ?_⟩
  intro w index pulls x
  have sv : m.store.Serve (itemsOf p coin l) S := fun y hy => sv y (by
    simp only [itemsOf, List.mem_cons, List.mem_flatMap] at hy ⊢
    refine hy.imp_right fun ⟨z, hz, k⟩ => ⟨z, hz, ?_⟩
    split at k <;> simp_all)
  obtain ⟨r, e⟩ : ∃ r, listEntry p S coin l = 0 :: (le 4 S ++ r) := ⟨_, by simp only [listEntry, List.append_assoc]; rfl⟩
  rw [e, List.drop_succ_cons, List.drop_left' (by simp)] at nm
  have dg : l.map (fun y => (((m.store.attempt y.1).map (bytes ·.1.d.val)).getD [], y.2)) = digests := by
    clear pr nm n fl of h1 h2 e x sv
    clear sv
    induction dg with
    | nil => rfl
    | cons a _ ih =>
      obtain ⟨a1, z, a2, a3⟩ := a
      rw [List.map_cons, ih, show m.store.attempt _ = some z from a2, ← a1]
      simp [a3]
  refine ⟨⟨(l.foldl (Memory.listed p) (m.store.change coin.1 (coinSpent coin.2))).sweep, m.lists ++ [x.1]⟩, ?_, rfl, rfl,
    padded_length ..⟩
  have st : m.start aes s A (le 4 S ++ r) w index = .ok (x.2, ⟨(l.foldl (Memory.listed p) (m.store.change coin.1 (coinSpent coin.2))).sweep,
      m.lists ++ [x.1]⟩) := by
    unfold Memory.start
    simp only [List.take_left' (le_length 4 S), List.drop_left' (le_length 4 S), number_le, Nat.mod_eq_of_lt (show S < 256 ^ 4 by omega)]
    rw [show need _ _ = .ok () from need_ok.2 (by simp), show need _ _ = .ok () from need_ok.2 ⟨sg, k1, k2, ln⟩, nm]
    simp only [p, g] at pr
    simp only [p, g, Bind.bind, Except.bind, pr, show (itemsOf s.share.group.profile coin l)[0]! = coin from rfl, show m.store.held coin.1 = some h from hh, orElse,
      show need (m.store.Serve (itemsOf s.share.group.profile coin l) S) .Used = .ok () from need_ok.2 sv,
      show need (m.store.FreeCoin coin ∧ m.Offers s.share.group.profile l) .Used = .ok () from need_ok.2 ⟨fr, of⟩, dg]
    rfl
  unfold Memory.sign
  rw [show 1024 = 1023 + 1 from rfl, Memory.settle, e]
  cases index
  · rw [show formEntry false (0 :: (le 4 S ++ r)) = 0 :: (le 4 S ++ r) from rfl, if_pos (.inl (by rw [byteAt_cons]; decide))]
    simp only []
    rw [if_neg (by decide), if_neg (by simp), if_neg (by decide), decide_eq_false (by decide)]
    simp only [Option.elim, st]
  · rw [show formEntry true (0 :: (le 4 S ++ r)) = 5 :: (le 4 S ++ r) from rfl, if_pos (.inr (.inl rfl))]
    simp only []
    rw [if_neg (by decide), if_neg fun c => c.2 (pulls rfl), if_neg (by decide)]
    simp only [Option.elim, st, decide_true]

end Refine.Frazil.Fit
