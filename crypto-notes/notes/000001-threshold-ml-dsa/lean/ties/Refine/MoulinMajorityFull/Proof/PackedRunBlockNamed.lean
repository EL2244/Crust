import Refine.MoulinMajorityFull.Proof.PackedRunBlockStage
import MoulinMajority.Proof.Packed.ShapeAll
open Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
variable {G : Setup} {t : MoulinMajority.Task G} {r : Broadcast G} {n k : ℕ} {κ : Kind} {c c' : packed.program.Packed}

abbrev Entry := Usize × Reveal × packed.program.Ends
def blockCovers (t : MoulinMajority.Task G) (r : Broadcast G) (n b : ℕ) : List ℕ :=
  (List.range (44 * polysPerUnit t)).map fun x => coverOf t r n (44 * polysPerUnit t * b + x)
def NamedAt (t : MoulinMajority.Task G) (r : Broadcast G) (n : ℕ) (κ : Kind) (c : program.Program) (b : ℕ) (e : Entry) : Prop :=
  e.1.val = placesTo t n + 44 * polysPerUnit t * b ∧ e.2.1.kind = κ ∧ e.2.1.covers.val.map (·.val) = blockCovers t r n b ∧
  ∃ f, c.received.val ≤ f ∧ recStart c f = e.1.val ∧ c.claims.val[f]?.map (·.len.val) = some (44 * polysPerUnit t)
structure Leads (t : MoulinMajority.Task G) (r : Broadcast G) (n : ℕ) (κ : Kind) (o k : ℕ) (c : packed.program.Packed) : Prop where
  count : (c.named.val.drop c.next.val).length = k ∧ c.next.val ≤ c.named.val.length
  each : ∀ b (hb : b < (c.named.val.drop c.next.val).length), NamedAt t r n κ c.wide b (c.named.val.drop c.next.val)[b] ∧
    (κ = .Nx → outNumber (c.named.val.drop c.next.val)[b].2.2 = some (o + b))
  old : ∀ e ∈ c.named.val.take c.next.val, ∀ x ∈ e.2.1.covers.val, ∃ m j, 3 ≤ m ∧ m < n ∧ j < openedIn t m ∧ x.val = coverOf t r m j

theorem mem_placed {l : List Reveal} {p : ℕ} {e} (h : e ∈ Packed.placed p l) : e.2 ∈ l := by
  induction l generalizing p with
  | nil => cases h
  | cons s l ih => exact (List.mem_cons.1 h).elim (fun e' => e' ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih h)
theorem leads_zero {seat keeps V vq cov γ mw ms} (h : Packed.Is c t seat keeps V vq cov γ n mw ms) (e : c.next.val = c.named.val.length)
    (κ o) : Leads t (γ 3) n κ o 0 c := by
  refine ⟨⟨by simp [e], e.le⟩, fun b hb => by simp [e] at hb, fun z hz x hx => ?_⟩
  have m1 : (z.1.val, z.2.1) ∈ (c.named.val.take c.next.val).map fun e => (e.1.val, e.2.1) := List.mem_map_of_mem hz
  rw [h.boarded] at m1
  have m2 : (z.2.1.kind, x.val) ∈ Packed.flat c.reveals.val :=
    List.mem_flatMap.2 ⟨_, mem_placed (List.mem_filter.1 m1).1, List.mem_map_of_mem hx⟩
  rw [h.shows] at m2
  obtain ⟨m, hm, m3⟩ := List.mem_flatMap.1 m2
  obtain ⟨j, hj, m4⟩ := List.mem_map.1 m3
  have := List.mem_range'_1.1 hm
  exact ⟨m, j, this.1, by omega, List.mem_range.1 hj, (congrArg Prod.snd m4).symm⟩
theorem NamedAt.grows {p p' : program.Program} {b e} (h : NamedAt t r n κ p b e) (g : p.claims.val <+: p'.claims.val)
    (l : p'.received = p.received) : NamedAt t r n κ p' b e := by
  obtain ⟨h1, h2, h3, f, f1, f2, f3⟩ := h
  obtain ⟨z, hz⟩ := g
  have lt : f < p.claims.val.length := by
    by_contra hf; rw [List.getElem?_eq_none (by omega)] at f3; cases f3
  exact ⟨h1, h2, h3, f, l ▸ f1, by rw [← f2, recStart, recStart, ← hz, List.take_append_of_le_length lt.le],
    by rw [← hz, List.getElem?_append_left lt, f3]⟩
theorem Leads.frame {o} (h : Leads t r n κ o k c) (e : c'.named = c.named) (e' : c'.next = c.next)
    (g : c.wide.claims.val <+: c'.wide.claims.val) (l : c'.wide.received = c.wide.received) : Leads t r n κ o k c' := by
  refine ⟨by rw [e, e']; exact h.count, ?_, by rw [e, e']; exact h.old⟩
  simp only [e, e']
  exact fun b hb => ⟨(h.each b hb).1.grows g l, (h.each b hb).2⟩
theorem rec_all {p : program.Program} {m : Prog} (h : Prog.Is p m) : recStart p p.claims.val.length = m.count := by
  have := congrArg List.length h.claims
  rw [List.length_map, List.length_flatMap] at this
  rw [recStart, List.take_length, Prog.count, ← this]
  exact congrArg List.sum (List.map_congr_left fun x _ => by simp [cw])
theorem Leads.snoc {o} {m : Prog} (h : Leads t r n κ o k c) (hi : Prog.Is c.wide m) (hc : m.count = placesTo t n + 44 * polysPerUnit t * k)
    (e : c'.next = c.next) (a : AddsRecord c c' (44 * polysPerUnit t)) (u : NamesOne c c' m.count κ (blockCovers t r n k))
    (ho : κ = .Nx → (c'.named.val.getLast?.bind fun e => outNumber e.2.2) = some (o + k)) : Leads t r n κ o (k + 1) c' := by
  obtain ⟨⟨z, hz⟩, u⟩ : c.named.val <+: c'.named.val ∧ _ := ⟨u.2, u.1⟩
  obtain ⟨q, a1, a2, a3⟩ := a
  rw [← hz, List.map_append, List.append_cancel_left_eq] at u
  obtain ⟨y, rfl, u⟩ : ∃ y, z = [y] ∧ (y.1.val, y.2.1.kind, y.2.1.covers.val.map (·.val)) = (m.count, κ, blockCovers t r n k) := by
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length u : z.length = 1)
    exact ⟨y, rfl, by simpa using u⟩
  have d : c'.named.val.drop c'.next.val = c.named.val.drop c.next.val ++ [y] := by
    rw [← hz, e, List.drop_append_of_le_length h.count.2]
  refine ⟨⟨by rw [d, List.length_append, h.count.1]; rfl, by rw [← hz, e, List.length_append]; have := h.count.2; omega⟩, ?_,
    by rw [← hz, e, List.take_append_of_le_length h.count.2]; exact h.old⟩
  simp only [d]
  intro b hb
  by_cases hl : b < (c.named.val.drop c.next.val).length
  · rw [List.getElem_append_left hl]
    exact ⟨(h.each b hl).1.grows ⟨_, a1.symm⟩ a3, (h.each b hl).2⟩
  · have hk := h.count.1
    obtain rfl : b = k := by rw [List.length_append, List.length_singleton] at hb; omega
    rw [List.getElem_append_right (by omega)]
    rw [show ∀ h, [y][b - (c.named.val.drop c.next.val).length]'h = y from fun h => by simp]
    replace u : y.1.val = m.count ∧ y.2.1.kind = κ ∧ y.2.1.covers.val.map (·.val) = blockCovers t r n b :=
      by simpa using u
    refine ⟨⟨u.1.trans hc, u.2.1, u.2.2, c.wide.claims.val.length, a3 ▸ hi.landed.1, ?_, by simp [a1, a2]⟩, fun x => ?_⟩
    · rw [u.1, ← rec_all hi, recStart, recStart, a1, List.take_left', List.take_length]; rfl
    · simpa [← hz] using ho x
theorem Leads.covered {o} (h : Leads t r n κ o k c) {x : ℕ} (hx : x ∈ namedCovers c) :
    (∃ m j, 3 ≤ m ∧ m < n ∧ j < openedIn t m ∧ x = coverOf t r m j) ∨ ∃ j < 44 * polysPerUnit t * k, x = coverOf t r n j := by
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
  rw [← List.take_append_drop c.next.val c.named.val, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact .inl (h.old e he y hy)
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem he
    rw [(h.each b hb).1.2.2.1] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have : 44 * polysPerUnit t * (b + 1) ≤ 44 * polysPerUnit t * k := Nat.mul_le_mul_left _ (h.count.1 ▸ hb)
    exact .inr ⟨_, by rw [Nat.mul_succ] at this; have := List.mem_range.1 hj; omega, rfl⟩
theorem block_lt (ht : Ok t) {b x : ℕ} (hb : b < t.attempts / 4) (hx : x < 44 * polysPerUnit t) : 44 * polysPerUnit t * b + x < polysPerVector t := by
  have : 44 * polysPerUnit t * (b + 1) ≤ 44 * polysPerUnit t * (t.attempts / 4) := Nat.mul_le_mul_left _ hb
  rw [Nat.mul_succ, ← ht.facts.B_blocks] at this; omega
theorem ahead_le (hn : n = 5 ∨ n = 6) : Packed.ahead t n = polysPerVector t ∧ polysPerVector t ≤ openedIn t n := by
  rcases hn with rfl | rfl <;> simp [Packed.ahead]
theorem Leads.fresh {o} {γ : ℕ → Broadcast G} (ht : Ok t) (h3 : Packed.Test t γ 3) (hn : n = 5 ∨ n = 6) (h : Leads t (γ 3) n κ o k c)
    (hk : k < t.attempts / 4) : (blockCovers t (γ 3) n k).Nodup ∧ ∀ x ∈ blockCovers t (γ 3) n k, x ∉ namedCovers c := by
  have once := (shaped ht γ h3).once
  have hI : n ∈ Finset.Icc 3 11 := by rcases hn with rfl | rfl <;> simp
  have lt {x} (hx : x < 44 * polysPerUnit t) := (block_lt ht hk hx).trans_le (ahead_le (t := t) hn).2
  refine ⟨List.nodup_range.map_on fun x hx y hy e => ?_, fun x hx hc => ?_⟩
  · have := ((once n hI _ (lt (List.mem_range.1 hx))).2 n hI _ (lt (List.mem_range.1 hy)) e).2; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hy := List.mem_range.1 hy
    rcases h.covered hc with ⟨m, j, m1, m2, hj, e⟩ | ⟨j, hj, e⟩
    · have := ((once n hI _ (lt hy)).2 m (by rw [Finset.mem_Icc] at hI ⊢; omega) j hj e).1; omega
    · have := ((once n hI _ (lt hy)).2 n hI j (by have := lt hy; omega) e).2; omega
theorem NamedAt.len {p b e} (h : NamedAt t r n κ p b e) : e.2.1.covers.val.length = 44 * polysPerUnit t := by
  simpa [blockCovers] using congrArg List.length h.2.2.1
theorem Leads.boardable {o seat V mw} {γ : ℕ → Broadcast G} (ht : Ok t) (hn : n = 5 ∧ κ = .Mixed ∨ n = 6 ∧ κ = .Nx)
    (h : Leads t (γ 3) n κ o (t.attempts / 4) c)
    (hc : ∀ ys, (mw.board ys).drop mw.landed = (showsAt t (γ 3) n).map (evalP V)) (hk : mw.count = mw.landed + openedIn t n) :
    Boardable c t seat V γ n mw ∧ ∀ e ∈ c.named.val.drop c.next.val, e.2.1.covers.val.length = 44 * polysPerUnit t ∧
      ∃ b < t.attempts / 4, e.1.val = placesTo t n + 44 * polysPerUnit t * b := by
  have hn' : n = 5 ∨ n = 6 := hn.imp (·.1) (·.1)
  have c0 := ht.facts.c_pos
  refine ⟨⟨fun ys => hc _, hk, fun e he => ?_, fun j hj hN => ?_⟩, fun e he => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem he
    have N := (h.each b hb).1
    refine ⟨_, N.1, fun x hx => ?_, by rw [N.len]; exact N.2.2.2⟩
    rw [N.len] at hx
    have lt := block_lt ht (h.count.1 ▸ hb) hx
    refine ⟨.inr (.inl ((ahead_le hn').1 ▸ lt)), ?_, ?_⟩
    · rw [N.2.1]; rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [kindAt, lt]
    · have := congrArg (·.getD x 0) N.2.2.1
      have hx' := N.len ▸ hx
      rw [List.getD_eq_getElem _ _ hx']
      rw [List.getD_eq_getElem _ _ (by simpa using hx'), List.getD_eq_getElem _ _ (by simpa [blockCovers] using hx)] at this
      simpa [blockCovers] using this
  · have lt : j < polysPerVector t := by
      rcases hN with e | e | e
      · omega
      · exact (ahead_le hn').1 ▸ e
      · omega
    have hb : j / (44 * polysPerUnit t) < (c.named.val.drop c.next.val).length := by
      rw [h.count.1]; exact Nat.div_lt_of_lt_mul (ht.facts.B_blocks ▸ lt)
    have N := (h.each _ hb).1
    have := Nat.div_add_mod j (44 * polysPerUnit t)
    have := Nat.mod_lt j (show 0 < 44 * polysPerUnit t by omega)
    exact ⟨_, List.getElem_mem hb, by rw [N.1]; omega, by rw [N.1, N.len]; omega⟩
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem he
    exact ⟨(h.each b hb).1.len, b, h.count.1 ▸ hb, (h.each b hb).1.1⟩
theorem went_records {pts p m p' m' q} (g : Went pts p m p' m' q) : p.claims.val <+: p'.claims.val := g.ext.2.2.1
theorem Leads.went {o seat keeps V vq cov γ mw ms p mw' q} (h : Leads t r n κ o k c) (hi : Packed.Is c t seat keeps V vq cov γ n mw ms)
    (g : Went (ptsW t V) c.wide mw p mw' q) : Leads t r n κ o k { c with wide := p } :=
  h.frame rfl rfl (went_records g) (UScalar.eq_of_val_eq ((is_went hi g).records.2.1.trans hi.records.2.1.symm))
theorem products_calls {pts : Bool → ℕ → Fp} {p : program.Program} {m : Prog} (f : m.Fine pts) {x y : program.Wires} {per l : ℕ}
    {fx fy : ℕ → Fp} (hx : Wired p m x (per * l) fx) (hy : Wired p m y (per * l) fy) (l0 : 0 < l) (l1 : l < 2 ^ 32) :
    let m' := (m.showProducts (wv x) (wv y) none l).2
    m.PreShowProducts (wv x) (wv y) none l ∧ m'.Fine pts ∧ (∀ ys, m'.board ys = m.board ys ++
      (List.range l).map fun k => ((List.range per).map fun j => (fx (per * k + j), fy (per * k + j)), 0)) ∧
    m'.count = m.count + l ∧ m'.products = m.products + per * l := by
  have e : (if l = 0 then 0 else (wv x).len / l) = per := by rw [if_neg l0.ne', hx.len, Nat.mul_div_cancel _ l0]
  have ct : (m.showProducts (wv x) (wv y) none l).2.count = m.count + l := by simp [Prog.showProducts, Prog.claim, Prog.count]
  refine ⟨⟨hx.len.trans hy.len.symm, by rw [e, hx.len], by simp,
    ⟨hx.has.made, hy.has.made, (none_ready m).1, hx.ready, hy.ready, (none_ready m).2⟩, l1⟩,
    { f with claims := fun z hz => ?_, shown := f.shown.trans (ct ▸ Nat.le_add_right ..) }, fun ys => ?_, ct, ?_⟩
  · simp only [Prog.showProducts, e, Prog.claim, List.mem_append, List.mem_map, List.mem_range] at hz
    rcases hz with hz | ⟨k, hk, rfl⟩
    · exact f.claims z hz
    refine ⟨?_, by simp [Prog.noWires]⟩
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨(hx.has.val _ (Prog.block_lt hk hj)).1, (hy.has.val _ (Prog.block_lt hk hj)).1⟩
  · simp only [Prog.showProducts, e, Prog.board, Prog.claim, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => congrArg₂ Prod.mk ((List.map_map ..).trans (List.map_congr_left fun j hj => ?_)) rfl
    have := Prog.block_lt (List.mem_range.1 hk) (List.mem_range.1 hj)
    exact congrArg₂ Prod.mk ((hx.has.val _ this).2 ys) ((hy.has.val _ this).2 ys)
  · simp only [Prog.showProducts, e, Prog.products, Prog.claim, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.mul_comm l]
end Refine.MoulinMajorityFull.PackedRun
