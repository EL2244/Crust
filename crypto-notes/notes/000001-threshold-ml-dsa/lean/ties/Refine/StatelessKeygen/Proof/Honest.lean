import Refine.StatelessKeygen.Statement.Honest
import Refine.StatelessKeygen.Proof.RoundTripBase
import Refine.StatelessKeygen.Proof.OnceComplaints
import Refine.StatelessKeygen.Proof.Restart
/-! # Honest items open and stand -/
noncomputable section
namespace Refine.StatelessKeygen.Sealed
open Common Rust Classical
open Refine.Stateless (str8)
open Once (map_ok)

theorem trit_small (c a : Fq) (s : ℕ) (h0 : c ≠ 0) (hc : c ^ ((q - 1) / 3) = 1) (ha : a ^ 3 = c) :
    let t := trit (c, s) (fun _ => a) (fun _ => a ^ 2)
    t = 0 ∨ t = 1 ∨ t = -1 := by
  intro t
  have hq : (q - 1) / 3 = 2793472 := by norm_num [q]
  rw [hq] at hc
  set u := c ^ 1862315 with hu
  have u3 : u ^ 3 = c := by
    rw [hu, ← pow_mul, show 1862315 * 3 = 2793472 * 2 + 1 by norm_num, pow_succ, pow_mul, hc, one_pow, one_mul]
  have u0 : u ≠ 0 := pow_ne_zero _ h0
  have k2 : (1898495 : Fq) ^ 2 = -3 := by decide +kernel
  have k0 : (1898495 : Fq) ≠ 0 := by decide +kernel
  have ht : t = (a / u - (a / u) ^ 2) / 1898495 := by
    show 1 / (1898495 * u) * a + -1 / (1898495 * u ^ 2) * a ^ 2 = _
    field_simp
    ring
  set x := a / u with hx
  have x3 : x ^ 3 = 1 := by rw [hx, div_pow, ha, u3, div_self h0]
  have f : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination x3
  rcases mul_eq_zero.1 f with h | h
  · left; rw [ht, sub_eq_zero.1 h]; simp
  · right
    have sq : t ^ 2 = 1 := by
      rw [ht, div_pow, k2, div_eq_one_iff_eq (by rw [← k2]; exact pow_ne_zero _ k0)]
      linear_combination (x - 2) * x3 + h
    exact mul_self_eq_one_iff.1 (by rw [← sq]; ring)

theorem trit_inj (c a b : Fq) (s : ℕ) (h0 : c ≠ 0) (hc : c ^ ((q - 1) / 3) = 1) (ha : a ^ 3 = c) (hb : b ^ 3 = c)
    (e : trit (c, s) (fun _ => b) (fun _ => b ^ 2) = trit (c, s) (fun _ => a) (fun _ => a ^ 2)) : b = a := by
  have hq : (q - 1) / 3 = 2793472 := by norm_num [q]
  rw [hq] at hc
  set u := c ^ 1862315 with hu
  have u3 : u ^ 3 = c := by
    rw [hu, ← pow_mul, show 1862315 * 3 = 2793472 * 2 + 1 by norm_num, pow_succ, pow_mul, hc, one_pow, one_mul]
  have u0 : u ≠ 0 := pow_ne_zero _ h0
  have k0 : (1898495 : Fq) ≠ 0 := by decide +kernel
  have two : (2 : Fq) ≠ 0 := by decide +kernel
  replace e : 1 / (1898495 * u) * b + -1 / (1898495 * u ^ 2) * b ^ 2 = 1 / (1898495 * u) * a + -1 / (1898495 * u ^ 2) * a ^ 2 := e
  field_simp at e
  have f : (b - a) * (u - a - b) = 0 := by linear_combination e
  refine (mul_eq_zero.1 f).elim sub_eq_zero.1 fun g => ?_
  have ub : u = a + b := by linear_combination g
  have a0 : a ≠ 0 := by rintro rfl; exact h0 (by rw [← ha]; ring)
  have b0 : b ≠ 0 := by rintro rfl; exact h0 (by rw [← hb]; ring)
  by_contra ne
  have q1 : a ^ 2 + a * b + b ^ 2 = 0 := by
    have : (b - a) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination hb - ha
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)
  have q2 : u ^ 2 + u * a + a ^ 2 = 0 := by
    have : (u - a) * (u ^ 2 + u * a + a ^ 2) = 0 := by linear_combination u3 - ha
    exact (mul_eq_zero.1 this).resolve_left (by rw [ub]; simpa using b0)
  have : 2 * a * u = 0 := by rw [ub] at q2 ⊢; linear_combination q2 - q1
  exact mul_ne_zero (mul_ne_zero two a0) u0 this

theorem xor_length (x f) : (Stateless.xor x f).length = x.length := by simp [Stateless.xor]
theorem xor_xor (x f) : Stateless.xor (Stateless.xor x f) f = x := by
  refine List.ext_getElem (by simp [Stateless.xor]) fun i h1 h2 => Fin.ext ?_
  have lt : x[i].val ^^^ (f i).val < 256 := Nat.xor_lt_two_pow (n := 8) x[i].isLt (f i).isLt
  simp only [Stateless.xor, List.getElem_map, List.getElem_zipIdx, Fin.val_ofNat, Nat.zero_add, Nat.mod_eq_of_lt lt,
    Nat.xor_xor_cancel_right, Nat.mod_eq_of_lt x[i].isLt]
theorem G_length (C : Calls) (p x) : (C.G p x).length = 64 := by simp [Calls.G, Calls.Gat]
theorem key_length (C : Calls) (k p x) : (C.key k p x).length = 32 := by simp [Calls.key, Mldsa.read]
theorem n4_inj {a b : ℕ} (ha : a < 5) (hb : b < 5) (e : n4 a = n4 b) : a = b := by
  have := congrArg number e
  rwa [n4, n4, number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
theorem code_inj {x y : Item} (a : x.dest < 4) (b : y.dest < 4) (h : x.hk.length = y.hk.length) (c : x.ct.length = y.ct.length)
    (e : x.code = y.code) : x = y := by
  simp only [Item.code, str8, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp [n4])
  obtain ⟨e2, e⟩ := List.append_inj e h
  obtain ⟨e3, e⟩ := List.append_inj e c
  obtain ⟨-, e4⟩ := List.append_inj e (by simp)
  have : x.dest = y.dest := by
    have := congrArg number e1
    rwa [n4, n4, number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  cases x; cases y; simp_all
variable {E : Setting}
/-- An item made under the key of a seed opens under this seed to its body. -/
theorem opens {σ i j seed kind ctx body x} (K : ¬ E.KemFails σ i j seed)
    (e : E.encrypt σ i j (E.kemKey seed) kind ctx body = some x) : E.decrypt seed x kind i ctx = some body ∧ x.ct.length = 1568 := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  have ok : E.decaps seed y.1 = some y.2 ∧ y.1.length = 1568 := by_contra fun n => K ⟨y, hy, n⟩
  exact ⟨by simp only [Setting.decrypt, ok.1, Option.map_some, xor_xor], ok.2⟩
theorem made {σ i j ek kind ctx body x} (e : E.encrypt σ i j ek kind ctx body = some x) : x.dest = j ∧ x.hk = E.keyHash ek := by
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨rfl, rfl⟩
/-- A shown item with the hash of a made one is this one, under the shown seed, or a failure or a collision is at hand. -/
theorem same {σ i j ek kind ctx body x} (e : E.encrypt σ i j ek kind ctx body = some x) (hj : j < 4)
    {y : Item} {seed} (d : y.dest < 4) (k : y.hk = E.keyHash (E.kemKey seed)) (c : y.ct.length = 1568)
    (h : E.itemHash y = E.itemHash x) : (y = x ∧ E.decrypt seed y kind i ctx = some body) ∨
      (y.dest = j ∧ E.KemFails σ i j seed) ∨ E.Collide "item" y.code x.code ∨ E.Collide "kem-key" ek (E.kemKey seed) := by
  by_cases a : y.code = x.code
  swap; · exact .inr (.inr (.inl ⟨a, h⟩))
  have hk : n4 y.dest = n4 x.dest ∧ y.hk = x.hk := by
    simp only [Item.code, List.append_assoc] at a
    obtain ⟨z, a⟩ := List.append_inj a (by simp [n4])
    exact ⟨z, (List.append_inj a (by rw [k, (made e).2, Calls.keyHash, Calls.keyHash, G_length, G_length])).1⟩
  by_cases b : ek = E.kemKey seed
  swap; · exact .inr (.inr (.inr ⟨b, ((made e).2.symm.trans hk.2.symm).trans k⟩))
  subst b
  by_cases K : E.KemFails σ i j seed
  · exact .inr (.inl ⟨(n4_inj (by omega) (by rw [(made e).1]; omega) hk.1).trans (made e).1, K⟩)
  obtain rfl := code_inj d ((made e).1 ▸ hj) (by rw [hk.2]) (c.trans (opens K e).2.symm) a
  exact .inl ⟨rfl, (opens K e).1⟩
theorem dealt {sk σ i d hs g items} (e : E.deal sk σ i d hs = .ok (g, items)) : g.src = i ∧ g.hashes = items.map E.itemHash ∧
    ∀ x ∈ items, x.dest < 4 ∧ x.dest ≠ i ∧ ∃ h ∈ hs.find? (·.src = x.dest), ∃ b,
      E.encrypt σ i x.dest h.keys[i]! "deal" (E.tableHash i g.table) b = some x ∧
      (i < 4 → E.TrueDeal g x.dest b ∧ b.drop 64 = E.part σ x.dest) := by
  obtain ⟨s, -, e⟩ := map_ok e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  obtain ⟨j, hj, e⟩ := List.mem_filterMap.1 hx
  obtain ⟨h, hh, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := (made e).1
  have hj : x.dest < 4 ∧ x.dest ≠ i := by simpa [others] using hj
  refine ⟨hj.1, hj.2, h, hh, _, e, fun hi => ?_⟩
  have c (l) : (E.contribution σ l).length = 32 := key_length ..
  obtain ⟨a, b, o, ha, hb⟩ : ∃ a b, others i x.dest = [a, b] ∧ (a < 4 ∧ a ≠ i) ∧ b < 4 ∧ b ≠ i := by
    obtain ⟨h1, h2⟩ := hj
    generalize x.dest = j at h1 h2
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl h2 | exact ⟨_, _, rfl, by decide, by decide⟩
  have t (l) (h : l < 4 ∧ l ≠ i) : (four fun l => if l = i then zeros 64 else E.entry i l (E.contribution σ l))[l]! =
    E.entry i l (E.contribution σ l) := by simp [four, h.1, h.2]
  have p : (E.part σ x.dest).length = 32 := key_length ..
  simp only [Setting.TrueDeal, o, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, c, p, true_and]
  refine ⟨fun y hy => ?_, List.drop_left' (by simp [c])⟩
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · rw [t a ha, block, List.append_assoc]; exact congrArg _ (List.take_left' (c a))
  · rw [t b hb, block, List.append_assoc, List.drop_left' (by exact c a)]; exact congrArg _ (List.take_left' (c b))
theorem dealt_wide {sk σ i d hs g items} (e : E.deal sk σ i d hs = .ok (g, items)) (l : ℕ) (h : l < 4) :
    g.table[l]!.length = 64 := by
  obtain ⟨s, -, e⟩ := map_ok e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have : (four fun l => if l = i then zeros 64 else E.entry i l (E.contribution σ l))[l]! =
    if l = i then zeros 64 else E.entry i l (E.contribution σ l) := by simp [four, h]
  refine (congrArg List.length this).trans ?_
  split_ifs
  exacts [by simp [zeros], G_length ..]
theorem true_forward {L i j} {b : Held} (hb : ∀ x ∈ needed L i, ∃ y ∈ b x.1 x.2, y.length = 32 ∧ E.Meets L x y) :
    E.TrueForward L i j ((shared L i j).flatMap b.get) := by
  have k (x) (hx : x ∈ shared L i j) : (b.get x).length = 32 ∧ E.Meets L x (b.get x) := by
    obtain ⟨y, hy, g⟩ := hb x (by
      simp only [shared, needed, others, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hx ⊢
      obtain ⟨l, ⟨h1, h2, -⟩, g, ⟨h3, h4⟩, rfl⟩ := hx
      exact ⟨g, h3, l, ⟨h1, Ne.symm h4, h2⟩, rfl⟩)
    rwa [Held.get, show b x.1 x.2 = some y from hy]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [List.length_flatMap, List.map_congr_left fun x hx => (k x hx).1]; simp [Nat.mul_comm]
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
    rw [block, Trip.block_at _ (fun x hx => (k x hx).1) lt, e]
    exact (k _ (List.fst_mem_of_mem_zipIdx hx)).2
/-- Blocks of one length are equal place by place. -/
theorem blocks_inj {α : Type} {f g : α → Bytes} {n : ℕ} : ∀ {l m : List α}, l.length = m.length → (∀ x ∈ l, (f x).length = n) →
    (∀ x ∈ m, (g x).length = n) → l.flatMap f = m.flatMap g → l.map f = m.map g
  | [], [], _, _, _, _ => rfl
  | a :: l, b :: m, e, h, k, z => by
    simp only [List.flatMap_cons] at z
    obtain ⟨z1, z2⟩ := List.append_inj z ((h a (by simp)).trans (k b (by simp)).symm)
    rw [List.map_cons, List.map_cons, z1, blocks_inj (by simpa using e) (fun x m => h x (by simp [m])) (fun x m => k x (by simp [m])) z2]
/-- Two lists with one Λ and no collision have the same dealers and the same entries. -/
theorem alike {L L' : Listed} (v : E.ValidList L) (v' : E.ValidList L') (w : L.Whole) (w' : L'.Whole)
    (e : E.lambda L' = E.lambda L) (n : ¬ E.ListsCollide L L') : L'.map (·.src) = L.map (·.src) ∧
      ∀ x y, x.2 < 4 → x.2 ≠ x.1 → E.Meets L x y → E.Meets L' x y := by
  obtain ⟨n1, n2⟩ := not_or.1 n
  have c := by_contra fun c => n1 ⟨c, e.symm⟩
  simp only [List.append_assoc, List.append_cancel_left_eq] at c
  obtain ⟨c1, c2⟩ := List.append_inj c (by simp [n4])
  have len := n4_inj (by have := v.2.1; omega) (by have := v'.2.1; omega) c1
  have th (h : Header) : (n4 h.src ++ E.tableHash h.src h.table).length = 68 := by simp [n4, Setting.tableHash, G_length]
  have m := blocks_inj len (fun h _ => th h) (fun h _ => th h) c2
  have at' (k) (h : k < L.length) : (L'[k]'(len ▸ h)).src = L[k].src ∧
      E.tableHash L[k].src L[k].table = E.tableHash L[k].src (L'[k]'(len ▸ h)).table := by
    have := congrArg (·[k]?) m
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (len ▸ h : k < L'.length),
      Option.map_some, Option.some.injEq] at this
    obtain ⟨a, b⟩ := List.append_inj this (by simp [n4])
    have s := n4_inj (by have := (w.2 _ (List.getElem_mem h)).1.1; omega)
      (by have := (w'.2 _ (List.getElem_mem (len ▸ h : k < L'.length))).1.1; omega) a
    exact ⟨s.symm, by rw [b, s]⟩
  refine ⟨List.ext_getElem (by simp [len]) fun k h1 h2 => by simpa using (at' k (by simpa using h2)).1, ?_⟩
  rintro ⟨i, l⟩ y l4 li ⟨g, hg, rfl, ey⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨s, t⟩ := at' k hk
  have hg' := List.getElem_mem (len ▸ hk : k < L'.length)
  refine ⟨_, hg', s, ey.trans ?_⟩
  have c := by_contra fun c => n2 ⟨_, hg, _, hg', s, c, t⟩
  simp only [List.append_cancel_left_eq, apart] at c
  have wide {h : Header} (a : h.Whole) (j) (m : j ∈ others L[k].src L[k].src) : (h.table[j]!).length = 64 := by
    have : j < h.table.length := by rw [a.2.2.1]; simpa [others] using (List.mem_filter.1 m).1
    rw [getElem!_pos h.table j this]; exact a.2.2.2.1 _ (List.getElem_mem this)
  exact List.map_inj_left.1 (blocks_inj rfl (wide (w.2 _ hg)) (wide (w'.2 _ hg')) c) l (by simpa [others] using ⟨l4, li⟩)
theorem shared_src (L : Listed) (i j : ℕ) :
    shared L i j = (others i j).flatMap fun l => ((L.map (·.src)).filter (· ≠ l)).map (·, l) := by
  simp only [shared, List.filter_map, List.map_map, Function.comp_def]
theorem moved {L L' : Listed} {i j b} (s : L'.map (·.src) = L.map (·.src))
    (m : ∀ x y, x.2 < 4 → x.2 ≠ x.1 → E.Meets L x y → E.Meets L' x y) (t : E.TrueForward L i j b) : E.TrueForward L' i j b := by
  have e : shared L' i j = shared L i j := by rw [shared_src, shared_src, s]
  refine ⟨e ▸ t.1, fun x hx => ?_⟩
  rw [e] at hx
  have := List.fst_mem_of_mem_zipIdx hx
  simp only [shared, others, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at this
  obtain ⟨l, ⟨h1, -⟩, g, ⟨-, h4⟩, z⟩ := this
  exact m _ _ (z ▸ h1) (z ▸ Ne.symm h4) (t.2 x hx)
open Restart in
theorem own_forward {C : Calls} {j u sk p} (h : Inv C j u sk p) {s w p'} (e : (C.env u).step p s = (.ok (.forward w), p')) :
    ∃ L k, s = .forward L k ∧ (C.env u).ValidList L ∧ k.src < 4 ∧ ∃ b, (C.env u).HoldsTrue L j b ∧ (C.env u).forward sk p.disk.σ j L b k = .ok w := by
  obtain ⟨L, k, rfl⟩ := Once.forward_step e
  have me := h.base.fixed.2.2.2.2.2
  have wide : ∀ b ∈ p.prior ++ (p.view.map (·.bytes)).toList, Wide b := fun b m => by
    rcases List.mem_append.1 m with m | m
    · exact prior_wide h b m
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at m
      obtain ⟨v, hv, rfl⟩ := m
      exact (h.base.view v hv).1.wide
  obtain ⟨a, -⟩ := gathered (E := C.env u) p.disk.σ j p.disk.draw L [] [] wide
  have hsk := h.base.own.1
  subst me
  simp only [Setting.step, Setting.onForward] at e
  split_ifs at e with c1 c2 c3
  · cases e
  · cases e
  · split at e
    · cases e
    · rename_i q hq
      have same : q.sk = p.sk ∧ q.disk = p.disk := by rw [Once.serve_same _ hq]; exact ⟨rfl, rfl⟩
      obtain ⟨z, hz, ez⟩ := Once.map_ok (Prod.mk.inj e).1
      cases ez
      rw [same.1, same.2, hsk] at hz
      refine ⟨L, k, rfl, c1.1, c1.2.2.2.1, _, fun x m => ?_, hz⟩
      have s := not_not.1 (not_or.1 c3).1
      unfold Found.stop at s
      have := (Option.or_eq_none_iff.1 s).2
      split_ifs at this with c
      obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (by simpa using List.filter_eq_nil_iff.1 c x m)
      exact ⟨y, ey, (a _ _ y ey).2⟩
  · cases e

end Refine.StatelessKeygen.Sealed
namespace Refine.StatelessKeygen
open Common Rust Classical Sealed
open Refine.Stateless (str8)

theorem honest_holds : Honest where
  dealOpens E sk σ i d hs g items e v x hx σ' d' key := by
    obtain ⟨rfl, hh, h⟩ := dealt e
    obtain ⟨-, ne, k, hk, b, en, tr⟩ := h x hx
    rw [key k hk] at en
    refine or_iff_not_imp_left.2 fun K => ⟨b, ?_, tr v.2.2.2.1⟩
    rw [Option.mem_def, Setting.openDeal, if_pos ⟨⟨ne.symm, rfl, (made en).2⟩, v, hh ▸ List.mem_map_of_mem hx⟩, (opens K en).1]
  dealStands E sk σ i d hs g items e h L c g' sh src w' th hs' ct pr := by
    have w := dealt_wide e
    obtain ⟨rfl, hh, all⟩ := dealt e
    by_cases a : apart g.src g'.table = apart g.src g.table
    swap; · exact .inr (.inr (.inr ⟨fun q => a (List.append_cancel_left q), th⟩))
    have lt (l) (m : l ∈ others g.src g.src) : l < 4 := (Restart.mem_others.1 m).1
    have t := blocks_inj (n := 64) (l := others g.src g.src) (m := others g.src g.src) (f := (g'.table[·]!))
      (g := (g.table[·]!)) rfl (fun l m => w' l (lt l m)) (fun l m => w l (lt l m)) a
    have t (l) (m : l ∈ others g.src g.src) : g'.table[l]! = g.table[l]! := List.map_inj_left.1 t l m
    obtain ⟨-, -, hs2, vh, seed, de, hk, -, rest⟩ := pr
    rw [sh] at rest
    obtain ⟨ac, -, v, m, bad⟩ := rest
    rw [src, th] at bad
    obtain ⟨x, hx, eq⟩ := List.mem_map.1 (hh ▸ hs' ▸ m)
    obtain ⟨d4, -, k, hk', b, en, tr⟩ := all x hx
    rcases same en d4 (de ▸ hs2 ▸ vh.2.2.1) (by rw [hk, seed]) ct eq.symm with ⟨rfl, o⟩ | ⟨o, K⟩ | o | o
    · have s4 : g.src < 4 := src ▸ v.2.2.2.1
      refine absurd ⟨(tr s4).1.1, fun y my => ?_⟩ (de ▸ bad b o)
      rw [src] at my ⊢
      have := Restart.mem_others.1 (List.fst_mem_of_mem_zipIdx my)
      rw [t y.1 (Restart.mem_others.2 ⟨this.1, this.2.1, this.2.1⟩)]
      exact (tr s4).1.2 y my
    · exact .inl (by rwa [← o, de] at K)
    · exact .inr (.inl ⟨x, hx, o⟩)
    · exact .inr (.inr (.inl ⟨k, List.mem_of_find?_eq_some hk', o⟩))
  ownForward C j u sk p x rq w p' S r rd e := by
    have z : ∀ s ∈ rq.stepList, Restart.Sized s := by
      have := Restart.request_sized rd
      cases rq <;> simpa [Request.stepList, Restart.SizedRequest] using this
    obtain ⟨s, m, q, ⟨h, st⟩, g⟩ := Once.last_step (I := fun q => Restart.Inv C j u sk q ∧ Stays p q)
      ⟨(Restart.reached S r).1, Once.refl p⟩ (fun q s m _ _ a g _ => ⟨by
        have := (Restart.step S a.1 s (z s m)).1.inv
        rwa [g] at this, Once.trans a.2 (Once.stays_of g)⟩) e
    obtain ⟨L, k, rfl, v, a⟩ := own_forward h g
    exact ⟨L, k, m, v, z _ m, st.head.2.2.2.2.2.2 ▸ a⟩
  forwardStands E sk σ i L b k w e k4 hb v wl h L' c s wl' lam sh ac eq ct pr := by
    unfold Setting.forward at e
    split at e
    swap; · cases e
    rename_i x en
    obtain ⟨_, -, rfl⟩ := Once.map_ok e
    obtain ⟨lt, -, hs', vh, seed, de, hk, v', rest⟩ := pr
    rw [sh, lam] at rest
    rcases same en k4 (de ▸ hs' ▸ vh.2.2.1) (by rw [hk, seed]) ct eq with ⟨e, o⟩ | o | o | o
    · refine .inr (.inr (.inr (by_contra fun n => ?_)))
      have j : c.src = k.src := by rw [← de, e, (made en).1]
      have := rest.2 _ (ac ▸ o)
      rw [ac, j] at this
      obtain ⟨a1, a2⟩ := alike v v' wl wl' lam n
      exact this (moved a1 a2 (true_forward hb))
    exacts [.inl o.2, .inr (.inl o), .inr (.inr (.inl o))]
  givenOpens C key kd g P W full set a b c l := by
    have k (x : Bytes) (n) (hn : x.length = n) (y : Given) (e : y = ⟨g, P, W, full,
        C.padded key (Calls.givenCode kd full g P W) full x ++ C.M key "key-tags" (Calls.givenCode kd full g P W ++
          str8 (C.padded key (Calls.givenCode kd full g P W) full x))⟩) (f : n = if full then 76032 else 64) :
        C.openGiven key kd P y = some x := by
      have n' : (C.padded key (Calls.givenCode kd full g P W) full x).length = n := by rw [Calls.padded, xor_length, hn]
      subst e
      unfold Calls.openGiven
      dsimp only
      rw [← f, List.take_left' n', List.drop_left' n', if_pos ⟨rfl, a, b, c, by simp [n', Calls.M], rfl⟩]
      unfold Calls.padded
      rw [xor_xor]
    refine k _ _ rfl _ rfl ?_
    cases full
    exacts [G_length .., l]
  trits cubes f e x hx a sq h3 h2 := by
    unfold factors at e
    dsimp only at e
    split_ifs at e with c
    cases e
    have ne : x.1 ≠ 0 := by simpa using (List.mem_filter.1 (List.mem_of_mem_take hx)).2
    refine ⟨by simpa only [trit, h2] using trit_small x.1 (a x.2) x.2 ne (c.2 x hx) h3, fun a' sq' g3 g2 e => ?_⟩
    exact trit_inj x.1 (a x.2) (a' x.2) x.2 ne (c.2 x hx) h3 g3 (by simpa only [trit, h2, g2] using e)

end Refine.StatelessKeygen
