import Sponge.Path
import Sponge.Law
/-! The graph of the simulator, as long as no collision has come. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

def Sim.used (s : Sim) : List (List (Fin 256)) := inner zero :: s.pairs.flatMap fun e => [inner e.1, inner e.2]
/-- The last 32 bytes of the answer are new. -/
def NewL : Test := fun s p a => inner a ∉ inner p.2 :: s.used
namespace Long
structure Inv (T : List (St × St)) (s : Sim) : Prop where
  ins : (s.pairs.map (·.1)).Nodup
  outs : (s.pairs.map (·.2)).Nodup
  base : T <:+ s.pairs
  caps : (s.nodes.map (inner ·.1)).Nodup
  used : ∀ n ∈ s.nodes, inner n.1 ∈ s.used
  root : (zero, []) ∈ s.nodes
  next : ∀ e ∈ s.pairs, ∀ n ∈ s.nodes, inner e.1 = inner n.1 → (e.2, n.2 ++ [diff e.1 n.1]) ∈ s.nodes
  from_ : ∀ n ∈ s.nodes, n = (zero, []) ∨ ∃ x, ∃ z ∈ s.nodes, (x, n.1) ∈ s.pairs ∧ inner x = inner z.1 ∧ n.2 = z.2 ++ [diff x z.1]
  paths : (s.nodes.map (·.2)).Nodup
/-- The pair that a call and its answer make. -/
def pairOf : PQ → St → St × St
  | (true, x), a => (x, a)
  | (false, y), a => (a, y)
theorem known_mem {s : Sim} {p : PQ} {a : St} (h : s.known p = some a) : pairOf p a ∈ s.pairs := by
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.known, Option.map_eq_some_iff] at h <;> obtain ⟨e, he, rfl⟩ := h
  all_goals
    have m := List.mem_of_find?_eq_some he
    have k := List.find?_some he
    have k := of_decide_eq_true k
    subst k
    exact m
theorem unknown_fwd {s : Sim} {x : St} (h : s.known (true, x) = none) : ∀ e ∈ s.pairs, e.1 ≠ x := by
  simpa [Sim.known] using h
theorem unknown_back {s : Sim} {y : St} (h : s.known (false, y) = none) : ∀ e ∈ s.pairs, e.2 ≠ y := by
  simpa [Sim.known] using h
theorem add_cases (s : Sim) (p : PQ) (a : St) : ((s.known p).isSome ∧ s.add Sim.long p a = s) ∨ s.known p = none ∧
    ((∃ x, p = (true, x) ∧ (∀ n ∈ s.nodes, inner n.1 ≠ inner x) ∧ s.add Sim.long p a = { s with pairs := (x, a) :: s.pairs }) ∨
      (∃ x z q, p = (true, x) ∧ (z, q) ∈ s.nodes ∧ inner z = inner x ∧
        s.add Sim.long p a = ⟨(x, a) :: s.pairs, (a, q ++ [diff x z]) :: s.nodes⟩) ∨
      ∃ y, p = (false, y) ∧ s.add Sim.long p a = { s with pairs := (a, y) :: s.pairs }) := by
  cases e : s.known p with
  | some b => exact .inl ⟨rfl, by simp [Sim.add, e]⟩
  | none =>
    refine .inr ⟨rfl, ?_⟩
    obtain ⟨_ | _, x⟩ := p
    · exact .inr (.inr ⟨x, rfl, by simp [Sim.add, e]⟩)
    · cases f : s.nodes.find? (inner ·.1 = inner x) with
      | none => exact .inl ⟨x, rfl, by simpa using f, by simp only [Sim.add, Sim.long, e, f]; rfl⟩
      | some n =>
        exact .inr (.inl ⟨x, n.1, n.2, rfl, List.mem_of_find?_eq_some f, by simpa using List.find?_some f,
          by simp only [Sim.add, Sim.long, e, f]; rfl⟩)
theorem used_fst {s : Sim} {e : St × St} (h : e ∈ s.pairs) : inner e.1 ∈ s.used :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, h, by simp⟩)
theorem used_snd {s : Sim} {e : St × St} (h : e ∈ s.pairs) : inner e.2 ∈ s.used :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, h, by simp⟩)
theorem used_mono {s t : Sim} (h : ∀ e ∈ s.pairs, e ∈ t.pairs) {c} (hc : c ∈ s.used) : c ∈ t.used := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact List.mem_cons_self
  · obtain ⟨e, he, k⟩ := List.mem_flatMap.1 hc
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, h e he, k⟩)
theorem add_pairs (s : Sim) (p : PQ) (a : St) : ∀ e ∈ s.pairs, e ∈ (s.add Sim.long p a).pairs := fun e he => by
  rcases add_cases s p a with ⟨-, k⟩ | ⟨-, ⟨_, -, -, k⟩ | ⟨_, _, _, -, -, -, k⟩ | ⟨_, -, k⟩⟩ <;> rw [k]
  · exact he
  all_goals exact List.mem_cons_of_mem _ he
theorem add_new {s : Sim} {p : PQ} (a : St) (h : s.known p = none) : pairOf p a ∈ (s.add Sim.long p a).pairs := by
  rcases add_cases s p a with ⟨k, -⟩ | ⟨-, ⟨_, rfl, -, k⟩ | ⟨_, _, _, rfl, -, -, k⟩ | ⟨_, rfl, k⟩⟩
  · rw [h] at k; cases k
  all_goals rw [k]; exact List.mem_cons_self
theorem same_of_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) h.1
    · exact ih h.2 ha' hb'

variable {T : List (St × St)} {O : XQ → Y} {h : His}
theorem inv_one {f K : St} (h1 : inner f = inner zero) (h2 : inner K ≠ inner zero) (h3 : parse [diff f zero] = none) :
    Inv [(f, K)] (.start [(f, K)]) ∧ (Sim.start [(f, K)]).asked = [] := by
  have e : Sim.start [(f, K)] = ⟨[(f, K)], [(K, [diff f zero]), (zero, [])]⟩ := rfl
  rw [e]
  refine ⟨⟨by simp, by simp, List.suffix_refl _, by simpa using h2, by simp [Sim.used], by simp, ?_, ?_, by simp⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ rfl _ (rfl | rfl) k
    · exact absurd (k.symm.trans h1) h2
    · exact .inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact .inr ⟨f, (zero, []), .inr rfl, rfl, h1, rfl⟩
    · exact .inl rfl
  · simp only [Sim.asked, List.flatMap_cons, List.flatMap_nil, shows, h3, parse_nil, List.append_nil]
theorem inv_start (hT : Start T) : Inv T (.start T) ∧ (Sim.start T).asked = [] := by
  rcases hT with rfl | rfl
  · have e : Sim.start [] = ⟨[], [(zero, [])]⟩ := rfl
    rw [e]
    refine ⟨⟨by simp, by simp, List.suffix_refl _, by simp, by simp [Sim.used], by simp, nofun, fun n hn => .inl (by simpa using hn),
      by simp⟩, ?_⟩
    simp only [Sim.asked, List.flatMap_cons, List.flatMap_nil, shows, parse_nil, List.append_nil]
  · exact inv_one inner_first.1 inner_first.2 parse_first
/-- A new pair that meets no node. -/
theorem Inv.loose {s : Sim} (hs : Inv T s) {x y : St} (hx : ∀ e ∈ s.pairs, e.1 ≠ x) (hy : ∀ e ∈ s.pairs, e.2 ≠ y)
    (hn : ∀ n ∈ s.nodes, inner n.1 ≠ inner x) : Inv T { s with pairs := (x, y) :: s.pairs } := by
  refine ⟨List.nodup_cons.2 ⟨fun k => ?_, hs.ins⟩, List.nodup_cons.2 ⟨fun k => ?_, hs.outs⟩, hs.base.trans (List.suffix_cons ..), hs.caps,
    fun n k => used_mono (s := s) (fun _ => List.mem_cons_of_mem _) (hs.used n k), hs.root, fun e he n k j => ?_, fun n k => ?_, hs.paths⟩
  · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact hx e he j
  · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact hy e he j
  · rcases List.mem_cons.1 he with rfl | he
    · exact absurd j.symm (hn n k)
    · exact hs.next e he n k j
  · exact (hs.from_ n k).imp id fun ⟨w, z, a, b, c⟩ => ⟨w, z, a, List.mem_cons_of_mem _ b, c⟩
theorem Inv.add {s : Sim} (hs : Inv T s) {p : PQ} {a : St} (hf : s.Fresh NewL p a) : Inv T (s.add Sim.long p a) := by
  rcases add_cases s p a with ⟨-, k⟩ | ⟨u, c⟩
  · rwa [k]
  have fr : inner a ∉ inner p.2 :: s.used := hf.resolve_left (by rw [u]; nofun)
  rw [List.mem_cons, not_or] at fr
  rcases c with ⟨x, rfl, hn, k⟩ | ⟨x, z, q, rfl, hz, hi, k⟩ | ⟨y, rfl, k⟩ <;> rw [k]
  · exact hs.loose (unknown_fwd u) (fun e he j => fr.2 (j ▸ used_snd he)) hn
  · have ux := unknown_fwd u
    refine ⟨List.nodup_cons.2 ⟨fun k => ?_, hs.ins⟩, List.nodup_cons.2 ⟨fun k => ?_, hs.outs⟩, hs.base.trans (List.suffix_cons ..),
      List.nodup_cons.2 ⟨fun k => ?_, hs.caps⟩, fun n k => ?_, List.mem_cons_of_mem _ hs.root, fun e he n k j => ?_, fun n k => ?_,
      List.nodup_cons.2 ⟨fun k => ?_, hs.paths⟩⟩
    · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact ux e he j
    · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact fr.2 ((show e.2 = a from j) ▸ used_snd he)
    · obtain ⟨n, hn, j⟩ := List.mem_map.1 k; exact fr.2 ((show inner n.1 = inner a from j) ▸ hs.used n hn)
    · rcases List.mem_cons.1 k with rfl | k
      · exact used_snd (e := (x, a)) List.mem_cons_self
      · exact used_mono (s := s) (fun _ => List.mem_cons_of_mem _) (hs.used n k)
    · rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 k with rfl | k
      · exact absurd j.symm fr.1
      · obtain rfl : n = (z, q) := same_of_nodup hs.caps k hz (j.symm.trans hi.symm)
        exact List.mem_cons_self
      · exact absurd ((show inner e.1 = inner a from j) ▸ used_fst he) fr.2
      · exact List.mem_cons_of_mem _ (hs.next e he n k j)
    · rcases List.mem_cons.1 k with rfl | k
      · exact .inr ⟨x, (z, q), List.mem_cons_of_mem _ hz, List.mem_cons_self, hi.symm, rfl⟩
      · exact (hs.from_ n k).imp id fun ⟨w, z, a, b, c⟩ => ⟨w, z, List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b, c⟩
    · obtain ⟨n, hn, j⟩ := List.mem_map.1 k
      have j : n.2 = q ++ [diff x z] := j
      rcases hs.from_ n hn with rfl | ⟨w, v, hv, m, i, e⟩
      · exact absurd j (by simp)
      · obtain ⟨e1, e2⟩ := List.append_inj' (e.symm.trans j) rfl
        obtain rfl : v = (z, q) := same_of_nodup hs.paths hv hz e1
        exact ux _ m (diff_inj (List.cons.inj e2).1 (i.trans hi))
  · exact hs.loose (fun e he j => fr.2 (j ▸ used_fst he)) (unknown_back u) fun n hn j => fr.2 (j ▸ hs.used n hn)
theorem fits_inv (hT : Start T) (hf : Fits Sim.long NewL T O h) : Inv T (replay Sim.long T h) := by
  induction h with
  | nil => exact (inv_start hT).1
  | cons e h ih =>
    obtain ⟨p | p, a | a⟩ := e
    · exact ih hf.2
    · exact hf.elim
    · exact hf.elim
    · exact (ih hf.2.2.2).add hf.2.1
theorem rate_range (d : Dom) : 0 < rate d ∧ rate d ≤ 168 := by cases d <;> decide
theorem mem_shows {n : St × List Bytes} {c} (hc : c ∈ shows n) : ∃ d M i k, parse n.2 = some (d, M, i) ∧ k < rate d ∧
    c = ((d, M, rate d * i + k), n.1 (.ofNat 200 k)) := by
  unfold shows at hc
  split at hc
  · rename_i d M i e
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact ⟨d, M, i, k, e, List.mem_range.1 hk, rfl⟩
  · cases hc
theorem Inv.asked {s : Sim} (hs : Inv T s) : (s.asked.map (·.1)).Nodup := by
  unfold Sim.asked
  rw [List.Nodup, List.pairwise_map, List.pairwise_flatMap]
  refine ⟨fun n _ => ?_, (List.pairwise_map.1 hs.paths).imp fun {n m} ne x hx y hy e => ne ?_⟩
  · unfold shows
    split
    · rw [List.pairwise_map]
      exact List.nodup_range.imp fun ne e => ne (by simpa using e)
    · exact .nil
  · obtain ⟨d, M, i, k, a, b, rfl⟩ := mem_shows hx
    obtain ⟨d', M', i', k', a', b', rfl⟩ := mem_shows hy
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have r := (rate_range d).1
    have e1 : (rate d * i + k) / rate d = i := by rw [Nat.mul_add_div r, Nat.div_eq_of_lt b]; rfl
    have e2 : (rate d * i' + k') / rate d = i' := by rw [Nat.mul_add_div r, Nat.div_eq_of_lt b']; rfl
    obtain rfl : i = i' := by rw [← e1, e, e2]
    rw [← path_parse a, ← path_parse a']
theorem fits_agrees (hT : Start T) (hf : Fits Sim.long NewL T O h) : ∀ c ∈ (replay Sim.long T h).asked, byteAt O c.1 = c.2 := by
  induction h with
  | nil => exact fun c hc => by rw [show replay Sim.long T [] = .start T from rfl, (inv_start hT).2] at hc; cases hc
  | cons e h ih =>
    obtain ⟨p | p, a | a⟩ := e
    · exact ih hf.2
    · exact hf.elim
    · exact hf.elim
    · exact hf.2.2.1
theorem fits_left (hf : Fits Sim.long NewL T O h) {p a} (m : (.inl p, a) ∈ h) : a = .inl (O p) := by
  induction h with
  | nil => cases m
  | cons e h ih =>
    obtain ⟨q | q, b | b⟩ := e
    · rcases List.mem_cons.1 m with k | m
      · cases k; exact congrArg _ hf.1.symm
      · exact ih hf.2 m
    · exact hf.elim
    · exact hf.elim
    · exact ih hf.2.2.2 ((List.mem_cons.1 m).resolve_left nofun)
theorem fits_pair (hf : Fits Sim.long NewL T O h) {p a} (m : (.inr p, a) ∈ h) : ∃ b, a = .inr b ∧ pairOf p b ∈ (replay Sim.long T h).pairs := by
  induction h with
  | nil => cases m
  | cons e h ih =>
    obtain ⟨q | q, b | b⟩ := e
    · exact ih hf.2 ((List.mem_cons.1 m).resolve_left nofun)
    · exact hf.elim
    · exact hf.elim
    · rcases List.mem_cons.1 m with k | m
      · cases k
        refine ⟨b, rfl, ?_⟩
        cases e : (replay Sim.long T h).known p with
        | none => exact add_new b e
        | some c => exact add_pairs _ _ _ _ (hf.1 c e ▸ known_mem e)
      · obtain ⟨c, k1, k2⟩ := ih hf.2.2.2 m
        exact ⟨c, k1, add_pairs _ _ _ _ k2⟩
theorem walk_nodes {s : Sim} (hs : Inv T s) {π : St → St} (hπ : Holds s.pairs π)
    (hh : ∀ x y, (.inr (true, x), .inr y) ∈ h → (x, y) ∈ s.pairs) {p p' : List Bytes} (hp : p' <+: p)
    (hb : ∀ b ∈ p, b.length = 168 ∧ IsBytes b) {z q} (hz : (z, q) ∈ s.nodes) (hc : Chain h z p) : (walk π z p', q ++ p') ∈ s.nodes := by
  induction p' generalizing p z q with
  | nil => rwa [List.append_nil]
  | cons b p' ih =>
    obtain ⟨r, rfl⟩ := hp
    obtain ⟨y, m, hc⟩ := hc
    have m := hh _ _ m
    obtain ⟨d1, d2⟩ := diff_mix z (hb b List.mem_cons_self)
    have n := hs.next _ m _ hz d2
    simp only [d1] at n
    have := ih (List.prefix_append p' r) (fun c hc => hb c (List.mem_cons_of_mem _ hc)) n hc
    rw [List.append_assoc] at this
    have e : π (mix z b) = y := hπ.2 _ m
    show (walk π (π (mix z b)) p', _) ∈ _
    rwa [e]
/-- A permutation that holds the table gives the history. -/
theorem fits_real (hT : Start T) (hf : Fits Sim.long NewL T O h) (hc : Complete Octal h) {π : St → St} (hπ : Holds (replay Sim.long T h).pairs π) :
    ∀ e ∈ h, world π e.1 = e.2 := by
  rintro ⟨⟨d, M, j⟩ | p, a⟩ m
  · obtain ⟨hM, ch⟩ := hc d M j a m
    rw [fits_left hf m]
    refine congrArg Sum.inl (funext fun i => ?_)
    have hi := i.isLt
    have n := walk_nodes (fits_inv hT hf) hπ (fun x y k => by obtain ⟨_, e, k⟩ := fits_pair hf k; cases e; exact k)
      (path_prefix d M (Nat.div_le_div_right (c := rate d) (show 64 * j + i ≤ 64 * j + 63 by omega))) (path_blocks hM) (fits_inv hT hf).root ch
    rw [List.nil_append] at n
    have k := fits_agrees hT hf ((d, M, rate d * ((64 * j + i) / rate d) + (64 * j + i) % rate d), _) (List.mem_flatMap.2 ⟨_, n, by
      simp only [shows, parse_path hM]
      exact List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ (rate_range d).1), rfl⟩⟩)
    dsimp only at k
    rw [sponge_walk, ← k, Nat.div_add_mod]
    show O (d, M, (64 * j + i) / 64) (.ofNat 64 ((64 * j + i) % 64)) = _
    rw [show (64 * j + i) / 64 = j by omega, show (64 * j + i) % 64 = i by omega]
    exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hi))
  · obtain ⟨b, rfl, k⟩ := fits_pair hf m
    have e := hπ.2 _ k
    refine congrArg Sum.inr ?_
    obtain ⟨_ | _, x⟩ := p
    · have e : π b = x := e
      rw [← e]; exact answer_back hπ.1 b
    · exact e
end Long
theorem sound_long {T : List (St × St)} (hT : Start T) : Sound Sim.long NewL Octal T :=
  ⟨(Long.inv_start hT).2, fun _ _ f => have i := Long.fits_inv hT f; ⟨i.ins, i.outs, i.base, i.asked⟩,
    fun _ _ _ f c p => Long.fits_real hT f c p⟩
end Threshold.Sponge
