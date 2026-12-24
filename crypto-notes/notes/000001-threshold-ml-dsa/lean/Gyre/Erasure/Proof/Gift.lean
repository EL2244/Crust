import Gyre.Erasure.Proof.Facts
import Gyre.Party.Proof.HonestParts
/-! # Erasure: an honest gift opens to its value, and decoding finds the true curve -/
noncomputable section
namespace Gyre.Erasure
open Common Classical Polynomial Gyre.Party
variable {O : Oracles} {Q : List (ℕ × Bytes)}

theorem chunk {α β : Type} (F : α → List β) (n : ℕ) : ∀ (l : List α) (k : ℕ) (hk : k < l.length), (∀ x ∈ l, (F x).length = n) →
    ((l.flatMap F).drop (n * k)).take n = F l[k]
  | a :: l, 0, _, h => by simp [List.take_append_of_le_length, h a List.mem_cons_self, List.take_of_length_le]
  | a :: l, k + 1, hk, h => by
    have := chunk F n l k (by simpa using hk) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a List.mem_cons_self)]
    simpa using this
theorem chunk_getD {α β : Type} (F : α → List β) {n : ℕ} (l : List α) {k i : ℕ} (hk : k < l.length) (h : ∀ x ∈ l, (F x).length = n)
    (hi : i < n) (d : β) : (l.flatMap F).getD (n * k + i) d = (F l[k]).getD i d := by
  rw [← chunk F n l k hk h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
theorem cut_inside (b : Bytes) {i m a n : ℕ} (h : a + n ≤ m) : cut (cut b i m) a n = cut b (i + a) n := by
  simp only [cut, List.drop_take, List.take_take, List.drop_drop]; congr 1; omega
theorem head_split (b : Bytes) : b.take 128 = b.take 64 ++ cut b 64 64 := by rw [cut, ← List.take_add]

theorem decoded {f : ℕ} {g : List (ℕ × List Fq)} (nd : (g.map (·.1)).Nodup) (small : ∀ a ∈ g, a.1 < 256) (on : OnCurves f 1280 g)
    (p : ℕ × List Fq → Bool) (many : f < (g.filter p).length) {c : ℕ} (hc : c < 1280) {F : Fq[X]} (low : F.natDegree ≤ f)
    (true : ∀ a ∈ g, p a → a.2.getD c 0 = F.eval (a.1 : Fq)) :
    (through ((g.take (f + 1)).map (·.1)) (g.map (·.2)) 0 1280).getD c 0 = F.eval 0 := by
  obtain ⟨P, hP⟩ := on
  have nd' := nd.sublist ((List.filter_sublist (p := p)).map _)
  have pts : Points ((g.filter p).map (·.1)) := points_of_le nd' fun j hj => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj; exact small y (List.mem_filter.1 hy).1
  have e : P c = F := by
    refine eq_of_degree_sub_lt_of_eval_index_eq _ pts.injOn ?_ fun j hj => ?_
    · rw [List.toFinset_card_of_nodup nd', List.length_map]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast ((natDegree_sub_le ..).trans (max_le (hP c hc).1 low)).trans_lt many)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
      rw [← (hP c hc).2 y (List.mem_filter.1 hy).1, true y (List.mem_filter.1 hy).1 (List.mem_filter.1 hy).2]
  have len : f + 1 ≤ g.length := many.trans_le (List.length_filter_le ..)
  have G : Points ((g.take (f + 1)).map (·.1)) := points_of_le (nd.sublist ((List.take_sublist ..).map _)) fun j hj => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj; exact small y (List.mem_of_mem_take hy)
  have z : ((g.take (f + 1)).map (·.1)).zip (g.map (·.2)) = g.take (f + 1) := by apply List.ext_getElem <;> simp
  have w := weights_eval G (P := F) (by simp only [List.length_map, List.length_take]; omega) 0
  rw [Nat.cast_zero] at w
  rw [List.getD_eq_getElem _ _ (by simpa [through] using hc), ← w]
  simp only [through, List.getElem_map, List.getElem_range, z]
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [(hP c hc).2 a (List.mem_of_mem_take ha), e]; rfl)

/-- A gift whose text an honest giver signed comes from the giver's own task, batch and view, and opens to its value. -/
theorem signed_same (B : Binding O Q) {x y : Task} {b sid V d d' : Bytes} (long : 128 ≤ b.length) (ls : sid.length = 64) (lv : V.length = 64)
    (a : (22, given O y (sid ++ V) d) ∈ Q) (a' : (22, given O x (b.take 128) d') ∈ Q)
    (e : O.digest 22 (given O y (sid ++ V) d) = O.digest 22 (given O x (b.take 128) d')) :
    y.name O = x.name O ∧ sid = b.take 64 ∧ V = cut b 64 64 ∧ d = d' := by
  obtain ⟨e1, dd⟩ := List.append_inj (B.inj a a' e) (by simp [Task.name, B.long, ls, lv]; omega)
  obtain ⟨n, hd⟩ := List.append_inj e1 (by simp only [Task.name, B.long])
  obtain ⟨s, v⟩ := List.append_inj (hd.trans (head_split b)) (by simp [ls]; omega)
  exact ⟨n, s, v, dd⟩
theorem opens_true (B : Binding O Q) {x y : Task} {c d : Committee} {s : Share} {τ} {j i : ℕ} {link b : Bytes} {v : List Fq}
    (hx : x.target = some c) (hy : y.target = some d) (al : Alike d c) (hj : j ∈ c.all) (own : O.kemKey (O.linkKemSeed link) = c.linkKey j)
    (same : digests O s y (b.take 64) (cut b 64 64) τ = cut b i (64 * count x))
    (asked : ∀ p ∈ parcels O s y (b.take 64) (cut b 64 64) τ, (23, p) ∈ Q) (read : (23, cut b (i + proofSize x) (giftSize x - proofSize x)) ∈ Q)
    (kem : ∀ r ∈ linkTo O s.link (O.kemKey (O.linkKemSeed link)), r.1.length = kemBytes ∧ O.decapsulate (O.linkKemSeed link) r.1 = some r.2)
    (e : unwrap O x (count x) j link s.party b i = some v) {k : ℕ} (hk : k < 1280) : v.getD k 0 = (gift c.f s.s1 τ j).getD k 0 := by
  obtain ⟨named, -, u, secret, hu, hs, rfl⟩ := unwrap_some e
  obtain ⟨j1, j2⟩ := mem_all.1 hj
  have cnt : count x = c.keys.length := by simp [count, hx]
  have lp : (parcels O s y (b.take 64) (cut b 64 64) τ).length = c.keys.length := by simp [parcels, hy, Committee.all, upTo, al.keys]
  have hj' : j - 1 < (parcels O s y (b.take 64) (cut b 64 64) τ).length := by omega
  have at' := chunk (O.digest 23) 64 _ (j - 1) hj' fun _ _ => B.long ..
  rw [show List.flatMap _ _ = _ from same, ← cut, cut_inside _ (by rw [cnt]; omega), ← named] at at'
  have sz : cut b (i + proofSize x) (giftSize x - proofSize x) = cut b (i + 64 * count x + sigBytes) (kemBytes + packedLen 1280) := by
    rw [giftSize, proofSize, Nat.add_assoc (64 * count x + sigBytes), Nat.add_sub_cancel_left, Nat.add_assoc i]
  have eq := B.inj (sz ▸ read) (asked _ (List.getElem_mem hj')) at'
  have dj : d.all[j - 1]'(by simp [Committee.all, upTo, al.keys]; omega) = j := by simp [Committee.all, upTo]; omega
  simp only [parcels, hy, Option.elim_some, List.getElem_map, dj, al.link j (al.all ▸ hj), ← own] at eq
  rw [eq] at hu hs ⊢
  cases hl : linkTo O s.link (O.kemKey (O.linkKemSeed link)) with
  | none => rw [hl] at hu; have := (unpack_some hu).2.2; simp [kemBytes] at this
  | some r =>
    obtain ⟨ct, sec⟩ := r
    obtain ⟨lc, dec⟩ := kem _ hl
    simp only [hl, Option.elim_some] at hu hs ⊢
    simp only at lc dec
    rw [List.take_left' lc] at hs ⊢
    cases dec.symm.trans hs
    have un := unpack_pack ct [] ((List.range 1280).map fun i =>
      O.givePad secret (b.take 64) s.party j (cut b 64 64) ct i + (d.all.flatMap (gift d.f s.s1 τ)).getD (1280 * (j - 1) + i) 0)
    rw [List.append_nil, lc, List.length_map, List.length_range] at un
    rw [Option.some.inj (hu.symm.trans un), List.getD_eq_getElem _ _ (by rwa [List.length_mapIdx, List.length_map, List.length_range]), List.getElem_mapIdx, List.getElem_map, List.getElem_range, add_sub_cancel_left,
      chunk_getD _ _ (by simp [Committee.all, upTo, al.keys]; omega) (fun _ _ => by simp only [gift, List.length_ofFn]) hk, dj, al.f]
end Gyre.Erasure
