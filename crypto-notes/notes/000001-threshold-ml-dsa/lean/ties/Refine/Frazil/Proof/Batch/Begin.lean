import Refine.Frazil.Proof.Batch.Gives
import Refine.Frazil.Proof.Batch.Words
/-! # What a party gives after Join -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
variable {p : Profile} {o : Order} {L : Layout} {r : Run}

theorem sized_by {ty} {l : List (UScalar ty)} {n m : ℕ} [NeZero m] {x : ℕ → ZMod m} (h : nats l = residues n x) : Sized n m l := by
  refine ⟨by simpa [residues] using congrArg List.length h, fun a ha => ?_⟩
  have : a.val ∈ residues n x := h ▸ List.mem_map_of_mem ha
  obtain ⟨i, -, e⟩ := List.mem_map.1 this
  exact e ▸ ZMod.val_lt _
theorem zip_mem {α : Type} {l : List α} {i : ℕ} (h : i < l.length) : (l[i], i) ∈ l.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]; simp [h]
theorem zip_take {α : Type} {l : List α} {i : ℕ} (h : i < l.length) : l.zipIdx.take (i + 1) = l.zipIdx.take i ++ [(l[i], i)] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]; simp
theorem slot_facts (hp : Loose p) {count s : ℕ} (hs : s < min p.slots.val count) : s < p.slots.val ∧ 0 < inSlot p count s ∧ inSlot p count s ≤ count :=
  ⟨by omega, (lt_inSlot (by omega)).2 (by omega), inSlot_le hp _ _⟩
theorem held_facts (p : Profile) (o : Order) : 1 ≤ heldAt p o (ringBits p 0) ∧ heldAt p o (ringBits p 0) ≤ 22 := by
  have := ringBits_le p
  unfold heldAt; split_ifs <;> omega
theorem held_ring {G : Plan} (h : Laid p o L G) : Plan.held G (word (ringBits p 0)) ⦃ x => x.val = heldAt p o (ringBits p 0) ⦄ := by
  have := ringBits_le p
  have e := h.held (word (ringBits p 0))
  rwa [word_val (by omega)] at e
theorem rows_length {σ : Source} (hσ : σ.deg = deg p) {v : List (alloc.vec.Vec U64)} {c : ℕ → ℕ} {y : (s : ℕ) → ℕ → GR σ.deg 32}
    (h : v.map (nats ·.val) = (List.range p.slots.val).map fun s => planes (c s) (y s)) {s : ℕ} (hs : s < p.slots.val) :
    s < v.length ∧ (v[s]!).val.length = deg p * c s := by
  have hl : v.length = p.slots.val := by simpa using congrArg List.length h
  refine ⟨by omega, ?_⟩
  have e := congrArg (·[s]?) h
  simp only [List.getElem?_map, List.getElem?_range hs, List.getElem?_eq_getElem (show s < v.length by omega), Option.map_some,
    Option.some.injEq] at e
  rw [getElem!_pos v s (by omega), ← nats_length, e, planes_length, hσ]

theorem clone_spec (v : alloc.vec.Vec U64) : alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ w => v = w ⦄ := by
  obtain ⟨w, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

variable [X : Ext]
theorem gammas_loop (sh : Share) (hs : ShareOn Loose sh) (hp : p = sh.group.profile) {σ : Source} {d : draw.Drawn} (hd : σ.Drew p o d)
    (hL : Laid p o L r.plan) (hT : Took p o L r) (h0 : r.done.val = 0) :
    batch.Batch.begin_loop0 ⟨0#usize, alloc.vec.Vec.len L.gammas⟩ r L.gammas d sh ⦃ r' d' sh' => d' = d ∧ sh' = sh ∧ Like r r' ∧
      r' = (L.gammas.val.mapIdx fun y g => (g.1, residues 128 fun i =>
        ((nats sh.gamma.val)[i]! - ((d.attempts.val.map fun x => nats x.gamma.val)[y]!)[i]! : ZMod P))).foldl give r ⦄ := by
  unfold batch.Batch.begin_loop0
  refine index_loop _ (fun k r' => Like r r' ∧ r' = ((L.gammas.val.mapIdx fun y g => (g.1, residues 128 fun i =>
    ((nats sh.gamma.val)[i]! - ((d.attempts.val.map fun x => nats x.gamma.val)[y]!)[i]! : ZMod P))).take k).foldl give r) _ _ _ _
    (by simp) ⟨.refl r, rfl⟩ ?_ ?_
  · rintro y it it' r' hy e ⟨hl, hr⟩
    have hy : y.val < L.gammas.val.length := by simpa using hy
    have hg := hL.shaped.slots.2.2
    have two : ¬ Three p := fun h => by rw [hg, ifTwo, if_pos h] at hy; omega
    have ha : y.val < d.attempts.val.length := by rw [hd.attempts.1]; rwa [hg, ifTwo, if_neg two] at hy
    have hγ := (hd.attempts.2 _ ha).gamma
    rw [ifTwo, if_neg two] at hγ
    have gv := hL.gammas _ (List.getElem_mem hy)
    simp only [batch.Batch.begin_loop0.body, e, bind_tc_ok]
    step as ⟨g, u, hg⟩
    step as ⟨a, ea⟩
    step with gap_spec sh.gamma.deref a.gamma.deref (by rw [dval]; exact hs.vectors.gamma) (by rw [dval, ea]; exact sized_by hγ) as ⟨v, hv⟩
    simp only [dval] at hv
    have eg : g = L.gammas.val[y.val].1 := (congrArg Prod.fst hg)
    obtain ⟨x, hx, -⟩ := id gv
    have lt := (List.getElem?_eq_some_iff.1 hx).1
    step with give_large_spec r' g v (count := 128) (hl.plan ▸ eg ▸ gv) (hl.stage ▸ hT.ready.1) (hl.done ▸ h0) (sized_by hv)
      (by rw [hl.room, hT.room.1, eg]; exact lt) as ⟨r1, h1⟩
    refine ⟨_, rfl, h1 ▸ hl.give (eg ▸ gv) _, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hy), List.foldl_append, ← hr, h1, hv, eg, ea]
    simp [ha]
  · rintro it it' r' e ⟨hl, hr⟩
    simp only [batch.Batch.begin_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, rfl, hl, by rw [hr, List.take_of_length_le (by simp)]⟩

/-- The gifts to the nonces of one slot after Join. -/
def early (p : Profile) (o : Order) (sh : Share) (d : draw.Drawn) (x : Nonces × ℕ) : List (Wire × List ℕ) :=
  [(x.1.minus, planes (256 * tries p o x.2) fun i => -laneG (deg p) (heldAt p o (ringBits p 0)) (256 * tries p o x.2) (d.r.val[x.2]!).val i),
    (x.1.key, planes 2816 (laneG (deg p) (heldAt p o (ringBits p 0)) 2816 (sh.ring.val[x.2]!).val))]
theorem keys_loop (sh : Share) (hs : ShareOn Loose sh) (hp : p = sh.group.profile) {σ : Source} (hσ : σ.deg = deg p) {d : draw.Drawn}
    (hd : σ.Drew p o d) (hL : Laid p o L r.plan) (hT : Took p o L r) (h0 : r.done.val = 0) (r₀ : Run) (h₀ : Like r r₀) :
    batch.Batch.begin_loop1 ⟨0#usize, alloc.vec.Vec.len L.nonces⟩ r₀ L.nonces d sh ⦃ r' d' => d' = d ∧ Like r r' ∧
      r' = (L.nonces.val.zipIdx.flatMap (early p o sh d)).foldl give r₀ ⦄ := by
  have row : Loose p := hp ▸ hs.group.row
  have hh := held_facts p o
  unfold batch.Batch.begin_loop1
  refine index_loop _ (fun k r' => Like r r' ∧ r' = ((L.nonces.val.zipIdx.take k).flatMap (early p o sh d)).foldl give r₀) _ _ _ _
    (by simp) ⟨h₀, rfl⟩ ?_ ?_
  · rintro s it it' r' hs' e ⟨hl, hr⟩
    have hs' : s.val < L.nonces.val.length := by simpa using hs'
    obtain ⟨s1, -, -⟩ := slot_facts row (hL.shaped.slots.1 ▸ hs')
    obtain ⟨-, gk, gm⟩ := hL.nonces _ (zip_mem hs')
    obtain ⟨lr, lr'⟩ := rows_length hσ hd.r s1
    have lk : s.val < sh.ring.val.length := by rw [hs.vectors.ring.1, ← hp]; exact s1
    have lk' := (hs.vectors.ring.2 _ (List.getElem_mem lk)).1
    rw [← hp] at lk'
    rw [getElem!_pos d.r.val _ lr] at lr'
    have lt {w ring c} (h : Given r.plan w ring c) : w.val < r.store.points.val.length := by
      obtain ⟨x, hx, -⟩ := h
      exact hT.room.1 ▸ (List.getElem?_eq_some_iff.1 hx).1
    simp only [batch.Batch.begin_loop1.body, e, bind_tc_ok]
    step as ⟨n, en⟩
    step as ⟨v, ev⟩
    step with minus_spec (m := deg p) (count := 256 * tries p o s.val) v.deref (by rw [dval, ev]; exact lr') as ⟨w, lw, hw⟩
    simp only [dval] at hw
    step with give_wide_spec r' n.minus w (hl.plan ▸ en ▸ gm) (hl.stage ▸ hT.ready.1) (by rw [hl.done, h0]; omega)
      (by rw [hl.small, hT.ready.2, lw]) (hl.plan ▸ held_ring hL) (by omega) (by rw [hl.room, en]; exact lt gm) as ⟨r1, h1⟩
    have l1 : Like r r1 := h1 ▸ hl.give (en ▸ gm) _
    step as ⟨n1, en1⟩
    step as ⟨k, ek⟩
    step with clone_spec as ⟨k1, ek1⟩
    step with give_wide_spec r1 n1.key k1 (l1.plan ▸ en1 ▸ gk) (l1.stage ▸ hT.ready.1) (by rw [l1.done, h0]; omega)
      (by rw [l1.small, hT.ready.2, ← ek1, ek, lk']) (l1.plan ▸ held_ring hL) (by omega) (by rw [l1.room, en1]; exact lt gk) as ⟨r2, h2⟩
    refine ⟨_, rfl, h2 ▸ l1.give (en1 ▸ gk) _, ?_⟩
    rw [zip_take hs', List.flatMap_append, List.foldl_append, ← hr, h2, h1, planes_of row.degree.1 hh.1 lw (hw _ (by omega)),
      planes_of (v := k1.val) row.degree.1 hh.1 (by rw [← ek1, ek, lk']) fun _ _ => rfl, ← ek1, ek, en, en1, ev]
    simp [early, lr, lk]
  · rintro it it' r' e ⟨hl, hr⟩
    simp only [batch.Batch.begin_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, hl, by rw [hr, List.take_of_length_le (by simp)]⟩

theorem begin_spec (B : batch.Batch) (sh : Share) (hs : ShareOn Loose sh) (hp : p = sh.group.profile) {σ : Source} (hσ : σ.deg = deg p)
    (hd : σ.Drew p o B.drawn) (hL : Laid p o B.layout B.run.plan) (hT : Took p o B.layout B.run) (h0 : B.run.done.val = 0) :
    batch.Batch.begin B sh ⦃ B' => Like B.run B'.run ∧ B' = { B with run := (afterJoin p o sh B.layout B.drawn).foldl give B.run } ⦄ := by
  unfold batch.Batch.begin
  step with gammas_loop sh hs hp hd hL hT h0 as ⟨r1, d1, s1, e1, e2, l1, h1⟩
  subst e1 e2
  step with keys_loop s1 hs hp hσ hd hL hT h0 r1 l1 as ⟨r2, d2, e3, l2, h2⟩
  refine ⟨l2, ?_⟩
  rw [e3, h2, h1, afterJoin, List.foldl_append]
  rfl

end Refine.Frazil.Batch
