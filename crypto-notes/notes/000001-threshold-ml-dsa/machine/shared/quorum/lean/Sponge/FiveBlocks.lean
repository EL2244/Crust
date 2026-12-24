import Sponge.Blocks
import Sponge.FiveShortDef
import Sponge.FivePath
/-! The oracles on chunks and the oracle on blocks. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

/-- The chunks that a function on blocks gives. -/
def chunks (B : XQ → St) (p : XQ) : Y := fun i =>
  B (p.1, p.2.1, (64 * p.2.2 + i) / rate p.1 p.2.1) (.ofNat 200 ((64 * p.2.2 + i) % rate p.1 p.2.1))
theorem chunk_gives (B : XQ → St) (p : XQ) : Gives B (chunk p) (chunks B p) := by
  obtain ⟨d, M, j⟩ := p
  show chunks B (d, M, j) = _
  funext i
  have := i.isLt
  simp only [chunks]
  split
  · rename_i e; rw [e]
  · rename_i e
    rw [show (64 * j + i) / rate d M = (64 * j + 63) / rate d M by rcases rate_cases d M with r | r | r <;> simp only [r] at e ⊢ <;> omega]
theorem under_onBlocks {α : Type} (B : XQ → St) (P : Orc α) (g : α → Rat) : (under B (onBlocks P)).E g = (under (chunks B) P).E g := by
  induction P with
  | ret a => rfl
  | ask p k ih => rw [onBlocks, Orc.under_bind, Orc.gives_under (chunk_gives B p), ih, Orc.under_ask]
  | coin d k ih => simp only [onBlocks, Orc.under_coin, ih]
theorem gives_onBlocks {α : Type} {B : XQ → St} {P : Orc α} {a : α} (h : Gives (chunks B) P a) : Gives B (onBlocks P) a := by
  induction P with
  | ret c => exact h
  | ask p k ih => exact (chunk_gives B p).bind (ih _ h)
  | coin d k ih => exact h.elim

/-- Both give the same law. -/
theorem onBlocks_eq {α : Type} (P : Orc α) (g : α → Rat) :
    (P.run (lazy (MM.univ Y)) []).E (fun r => g r.1) = ((onBlocks P).run (lazy (MM.univ St)) []).E fun r => g r.1 := by
  obtain ⟨l, hl⟩ := Orc.exists_within (MM.univ Y) P
  obtain ⟨xs, nd, sub⟩ := exists_nodup l
  have hP := hl.mono sub
  let A : Orc (Fin xs.length → Y) := (Vecs.askAll xs).map fun v i => v.getD i fun _ => 0
  let G : (Fin xs.length → Y) → Rat := fun v => (under (fun x => if h : x ∈ xs then v ⟨xs.idxOf x, List.idxOf_lt_length_of_mem h⟩ else fun _ => 0) P).E g
  have gA : ∀ O, Gives O A fun i => O xs[i] := fun O => by
    have := (Orc.gives_askAll O xs).map fun v (i : Fin xs.length) => v.getD i fun _ => 0
    rwa [show (fun i : Fin xs.length => (xs.map O).getD i fun _ => 0) = fun i => O xs[i] from funext fun i => by
      simp [List.getD_eq_getElem?_getD]] at this
  have e : ∀ O, (under O P).E g = (under O A).E G := fun O => by
    rw [Orc.gives_under (gA O)]
    exact under_within (fun x hx => by simp [hx]) P hP g
  have inj : ∀ i j : Fin xs.length, xs[i] = xs[j] → i = j := fun i j h => Fin.ext ((List.getElem_inj nd).1 h)
  rw [Orc.lazy_eq_of_under E2E.PF.univ_ne P A [] g G fun O _ => e O,
    Orc.lazy_eq_of_under E2E.PF.univ_ne (onBlocks P) (onBlocks A) [] g G fun B _ => by rw [under_onBlocks, under_onBlocks, e],
    law_unif A (fun c => (xs[c.1], c.2)) (fun a b h => Prod.ext (inj _ _ (Prod.mk.inj h).1) (Prod.mk.inj h).2) gA,
    law_unif (onBlocks A) (fun c => ((xs[c.1].1, xs[c.1].2.1, (64 * xs[c.1].2.2 + c.2) / rate xs[c.1].1 xs[c.1].2.1),
      .ofNat 200 ((64 * xs[c.1].2.2 + c.2) % rate xs[c.1].1 xs[c.1].2.1))) ?_ fun B => gives_onBlocks (gA _)]
  intro ⟨i, a⟩ ⟨j, b⟩ h
  have k : ∀ x y : XQ, ((x.1, x.2.1, (64 * x.2.2 + a) / rate x.1 x.2.1), Fin.ofNat 200 ((64 * x.2.2 + a) % rate x.1 x.2.1)) =
      ((y.1, y.2.1, (64 * y.2.2 + b) / rate y.1 y.2.1), Fin.ofNat 200 ((64 * y.2.2 + b) % rate y.1 y.2.1)) → x = y ∧ a = b := by
    intro ⟨d, M, u⟩ ⟨d', M', v⟩ h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at h ⊢
    obtain ⟨⟨rfl, rfl, h1⟩, h2⟩ := h
    have := a.isLt
    have := b.isLt
    rcases rate_cases d M with r | r | r <;> simp only [r, true_and] at h1 h2 ⊢ <;> omega
  obtain ⟨k1, k2⟩ := k _ _ h
  exact Prod.ext (inj _ _ k1) k2

theorem block_front (B : XQ → St) (q : XQ) : Gives (chunks B) (block q) (front (rate q.1 q.2.1) (B q)) := by
  obtain ⟨d, M, i⟩ := q
  have r := rate_le d M
  have e : front (rate d M) (B (d, M, i)) = (List.range (rate d M)).map fun k => (byteAt (chunks B) (d, M, rate d M * i + k)).val := by
    refine List.ext_getElem (by simp [front]; omega) fun k h1 h2 => ?_
    have hk : k < rate d M := by simpa using h2
    have a : 64 * ((rate d M * i + k) / 64) + (rate d M * i + k) % 64 % 64 = rate d M * i + k := by omega
    simp only [front, List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_range, byteAt, chunks, Fin.val_ofNat, a]
    rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    exact congrArg (fun z => (B (d, M, i) z).val) (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
  exact e ▸ block_gives _ d M i
theorem step_blocks (next : Rule) (B : XQ → St) (s : Sim) (p : PQ) (G : St × Sim → Rat) :
    (under (chunks B) (s.step5 next p)).E G = (under B (s.stepB5 next p)).E G := by
  obtain ⟨_ | _, x⟩ := p
  · rcases e : s.pairs.find? (·.2 = x) with _ | y <;> simp only [Sim.step5, Sim.stepB5, e, Orc.under_coin, Orc.under_ret]
  · rcases e : s.pairs.find? (·.1 = x) with _ | y
    case some => simp only [Sim.step5, Sim.stepB5, e, Orc.under_ret]
    rcases e' : next s x with _ | p
    · simp only [Sim.step5, Sim.stepB5, e, e', Orc.under_coin, Orc.under_ret]
    · rcases e'' : parse p with _ | q
      · simp only [Sim.step5, Sim.stepB5, e, e', e'', Orc.under_coin, Orc.under_map, Option.elim, Orc.under_ret]
      · simp only [Sim.step5, Sim.stepB5, e, e', e'', Orc.under_coin, Orc.under_map, Option.elim, Orc.under_ret, Orc.under_ask,
          Orc.gives_under (block_front B q)]
theorem via_blocks {impl : Sim → XQ ⊕ PQ → Orc ((Y ⊕ St) × Sim)} {implB : Sim → XQ ⊕ PQ → Blocks ((Y ⊕ St) × Sim)}
    (h : ∀ B t q G, (under (chunks B) (impl t q)).E G = (under B (implB t q)).E G) (D : Dis) (t : Sim) (g : Bool → Rat) :
    (D.out ⟨Sim × Table XQ Y, .pure (t, []), wrap impl (lazy (MM.univ Y))⟩).E g =
      (D.run (wrap implB (lazy (MM.univ St))) (t, [])).E fun r => g r.1 := by
  rw [out, E_map, E_bind, E_pure, ← E_run_via, ← E_run_via]
  refine (onBlocks_eq (D.via impl t) fun r => g r.1).trans ?_
  refine Orc.lazy_eq_of_under E2E.PF.univ_ne _ _ [] (fun r : Bool × Sim => g r.1) (fun r : Bool × Sim => g r.1) fun B _ => ?_
  rw [under_onBlocks, Orc.under_via, Orc.under_via]
  exact run_congr (h B) D t _
theorem sysI_blocks (next : Rule) (T : List (St × St)) (D : Dis) (g : Bool → Rat) : (D.out (sysI next T)).E g =
    (D.run (wrap (bothB next fun _ _ _ => True) (lazy (MM.univ St))) (.start T, [])).E fun r => g r.1 := by
  refine via_blocks (fun B t q G => ?_) D _ g
  cases q with
  | inl p => rw [both, bothB, Orc.under_ask, Orc.under_ret, Orc.under_map, Orc.gives_under (chunk_gives B p)]
  | inr p =>
    rw [both, bothB, Orc.under_map, Orc.under_bind, step_blocks]
    exact E_congr _ fun r => by rw [if_pos (.inr trivial), Orc.under_ret]
theorem sysJ_blocks (next : Rule) (New : Test) (T : List (St × St)) (D : Dis) (g : Bool → Rat) : (D.out (sysJ next New T)).E g =
    (D.run (wrap (bothB next New) (lazy (MM.univ St))) (.start T, [])).E fun r => g r.1 := by
  refine via_blocks (fun B t q G => ?_) D _ g
  cases q with
  | inl p => rw [both', bothB, Orc.under_ask, Orc.under_ret, Orc.under_map, Orc.gives_under (chunk_gives B p)]
  | inr p =>
    rw [both', bothB, Orc.under_bind, Orc.under_bind, step_blocks]
    refine E_congr _ fun r => ?_
    split
    · rw [Orc.under_ret, Orc.under_ret]
    · rw [Orc.under_fail, Orc.under_fail]
/-- The blocks that the chunks of l touch. -/
def touched (l : List XQ) : List XQ :=
  l.flatMap fun p => [(p.1, p.2.1, 64 * p.2.2 / rate p.1 p.2.1), (p.1, p.2.1, (64 * p.2.2 + 63) / rate p.1 p.2.1)]
theorem touched_le {l u : List XQ} {n : Nat} (h : Covered l n) (hu : u.Nodup) (hs : ∀ p ∈ u, p ∈ touched l) : u.length ≤ n := by
  obtain ⟨C, h1, h2⟩ := h
  have a := hu.length_le_of_subset (l₂ := C.flatMap fun c => (List.range ((64 * c.2.2 + 63) / rate c.1 c.2.1 + 1)).map fun i => (c.1, c.2.1, i))
    fun p hp => by
      obtain ⟨x, hx, e⟩ := List.mem_flatMap.1 (hs p hp)
      obtain ⟨j, hj, m⟩ := h1 x hx
      have b : ∀ v, v ≤ 64 * x.2.2 + 63 → (x.1, x.2.1, v / rate x.1 x.2.1) ∈
          C.flatMap fun c => (List.range ((64 * c.2.2 + 63) / rate c.1 c.2.1 + 1)).map fun i => (c.1, c.2.1, i) := fun v hv =>
        List.mem_flatMap.2 ⟨_, m, List.mem_map.2 ⟨_, List.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by
          show v ≤ 64 * j + 63; omega))), rfl⟩⟩
      rcases List.mem_cons.1 e with rfl | e
      · exact b _ (by omega)
      · rw [List.mem_singleton.1 e]; exact b _ (Nat.le_refl _)
  refine Nat.le_trans a (Nat.le_trans ?_ h2)
  clear a h1 h2
  induction C with
  | nil => exact Nat.le_refl _
  | cons c C ih =>
    have := padded_pos c.1 c.2.1
    have e : calls c = (padded c.1 c.2.1).length / rate c.1 c.2.1 + (64 * c.2.2 + 63) / rate c.1 c.2.1 := rfl
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.map_cons, List.sum_cons]
    omega
end Threshold.Sponge.Five
