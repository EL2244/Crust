import Gyre.Async.Quantum.Proof.Hashed.FollowMirrorBase
open Gyre.Async.Base Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Rename.Alg Gyre.Async.Both Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] {I : Coupling.Idx L} {Z : Pairing I} {x : Proc ℕ (V L)}
attribute [local irreducible] own Scene.mid Setup.circuit
theorem valid_names {D : Digs ℕ (V L)} {c : Ctx Fq (V L) ℕ} {way s i H l h lf} (v : valid D c way s i H l h lf = true) :
    (lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l) ∧ lf.h = h ∧ h ∈ s.members := by
  simp only [valid, leads, stub, Bool.and_eq_true, decide_eq_true_eq, Nat.unpair_pair] at v
  obtain ⟨⟨⟨⟨a, ⟨b, d⟩, -⟩, -⟩, -⟩, -⟩ := v
  exact ⟨⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩, a, a ▸ (of_decide_eq_true b).2.2⟩
theorem tested_rebuild_names {c : Ctx Fq (V L) ℕ} {s n i hs z} (h : z ∈ tested c x (.deal (.rebuild s n i hs))) :
    z.1 = s ∧ z.2.1 = i ∧ (∃ y, x.frame s z.2.2.2.2.h (3, none, n, i) = some y) ∧
      ∀ z' ∈ tested c x (.deal (.rebuild s n i hs)), z'.2.2.1 = z.2.2.1 ∧ z'.2.2.2.1 = z.2.2.2.1 := by
  unfold tested at h ⊢
  rcases e : c.live x s with _ | w <;> rcases e' : countedHere .none x s n i with _ | H <;>
    simp only [e, e', Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, List.not_mem_nil] at h ⊢
  obtain ⟨lf, hl, rfl⟩ := List.mem_map.1 h
  refine ⟨rfl, rfl, ?_, fun z' h' => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h'; exact ⟨rfl, rfl⟩⟩
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 (List.mem_of_mem_take hl)
  obtain ⟨y, hy, hj⟩ := Option.bind_eq_some_iff.1 hj
  split at hj
  · obtain ⟨rfl, h'⟩ := Option.ite_none_right_eq_some.1 hj
    cases h'
    exact ⟨_, hy⟩
  · cases hj
theorem tested_forward_names {c : Ctx Fq (V L) ℕ} {s n i l z} (h : z ∈ tested c x (.deal (.forward s n i l))) :
    z.1 = s ∧ z.2.1 = i := by
  obtain ⟨H, -, h1⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 h)
  obtain ⟨y, -, h2⟩ := Option.bind_eq_some_iff.1 h1
  split at h2
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h2; exact ⟨rfl, rfl⟩
  · cases h2
theorem tested_relay_names {c : Ctx Fq (V L) ℕ} {s n i l hs z} (h : z ∈ tested c x (.deal (.relay s n i l hs))) : z.1 = s := by
  unfold tested at h
  rcases e : countedHere .none x s n i with _ | H <;>
    simp only [e, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, List.not_mem_nil] at h
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 h
  obtain ⟨y, -, hj⟩ := Option.bind_eq_some_iff.1 hj
  split at hj <;> cases hj
  rfl
theorem summed_map {c c' : Ctx Fq (V L) ℕ} {x' a} {w : _ → Leaf ℕ (V L)} (ha : ∀ s i H, a ≠ .good s i H)
    (ht : tested c' x' (.deal a) = (tested c x (.deal a)).map fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, w z))
    (hs : stubs x' (.deal a) = stubs x (.deal a)) : summed c' x' (.deal a) = summed c x (.deal a) := by
  cases a <;> first | exact (ha _ _ _ rfl).elim | simp only [summed, ht, hs, List.map_append, List.map_map, Function.comp_def]
theorem keyed_rebuild (B : Z.Base) {s n i hs σ circ way} {w : Leaf ℕ (V L) → Leaf ℕ (V L)}
    (ht : tested (Z.own σ circ) (Z.sh.proc x) (.deal (.rebuild s n i hs)) =
      (tested Z.S.mid x (.deal (.rebuild s n i hs))).map fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, w z.2.2.2.2))
    (hw : ∀ z ∈ tested Z.S.mid x (.deal (.rebuild s n i hs)), let lf := z.2.2.2.2
      lf.sid = z.1 ∧ lf.b = z.2.2.1.b ∧ lf.i = z.2.1 ∧ lf.l = z.2.2.2.1 → w lf = Z.sh.m.leaf lf)
    (g : guard Z.S.mid x way Z.S.dig (.deal (.rebuild s n i hs))) :
    keyed (Z.own σ circ) (Z.sh.proc x) (.deal (.rebuild s n i hs)) = (keyed Z.S.mid x (.deal (.rebuild s n i hs))).map fun z =>
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, Z.sh.m.k0 z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) := by
  have nm := fun z (hz : z ∈ tested Z.S.mid x (.deal (.rebuild s n i hs))) => tested_rebuild_names hz
  have gv := g.1
  simp only [keyed, stubs, List.append_nil, ht]
  generalize tested Z.S.mid x (.deal (.rebuild s n i hs)) = T at hw nm gv
  have e : (T.map fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, w z.2.2.2.2)).map (·.2.2.2.2) =
      (T.map (·.2.2.2.2)).map Z.sh.m.leaf := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun z hz => hw z hz (valid_names (gv z hz)).1
  simp only [e, placesOk, map_h, List.length_map (f := Z.sh.m.leaf), List.head?_map, Faults.none, Bool.false_or,
    Bool.false_eq_true, if_false]
  rcases e1 : T.head? with _ | z
  · rfl
  have hz := List.mem_of_mem_head? e1
  simp only [Option.map_some, Option.filter_some]
  split_ifs with e2
  swap
  · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e2
  simp only [Option.map_some, Option.toList_some, List.map_singleton, own_keyFrom]
  rw [keyFrom_key (rel B) (b := z.2.2.1.b) (i := z.2.1) (l := z.2.2.2.1) (fun lf hl => ?_) e2.1 e2.2,
    key_k0 _ _ _ _ (keyFrom_ne _ _ _), m_keyFrom, hw z hz (valid_names (gv z hz)).1, (Alg.leaf_names z.2.2.2.2).2.2.2.2.1]
  obtain ⟨z', h', rfl⟩ := List.mem_map.1 hl
  obtain ⟨⟨a1, a2, a3, a4⟩, -, a5⟩ := valid_names (gv z' h')
  obtain ⟨b1, b2, -, b3⟩ := nm z hz
  obtain ⟨d1, d2, -, -⟩ := nm z' h'
  exact ⟨a1.trans d1, (b3 z' h').1 ▸ a2, a3.trans (d2.trans b2.symm), a4.trans (b3 z' h').2, (List.mem_filter.1 (d1 ▸ a5)).1⟩
theorem keyed_relay (c c' : Ctx Fq (V L) ℕ) (s n i l hs) : keyed c' (Z.sh.proc x) (.deal (.relay s n i l hs)) =
    (keyed c x (.deal (.relay s n i l hs))).map fun z =>
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, Z.sh.m.k0 z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) := by
  simp only [keyed, frame_proc, countedHere_proc]
  rcases e : countedHere .none x s n i with _ | H
  · rfl
  simp only [Option.map_some, Option.getD_some, List.map_filterMap]
  refine List.filterMap_congr fun h _ => ?_
  rcases e' : x.frame s h (6, none, n, i) with _ | y
  · rfl
  cases y <;> try rfl
  rename_i i' n' key lf
  obtain ⟨rfl, rfl⟩ : n' = n ∧ i' = i := by simpa [Pay.name] using (Opening.frame_mem e').2
  have hb : H.b = n' := DA.countedHere_b e
  simp only [Option.map_some, Option.bind_some, Sh.pay, hb, whole_h]
variable (B : Z.Base) {k : ℕ} (hk : k ≤ Z.n) (hx : x ∈ (Z.σ k).procs) (σ)
include B hk hx
theorem trees_good (s i H) : trees (Z.own σ (Z.S.p.circuit Z.S.u Z.S.H)) (Z.sh.proc x) (.deal (.good s i H)) =
    (trees Z.S.mid x (.deal (.good s i H))).map fun (s, n, i, l, r) => (s, n, i, l, r.map Z.sh.m.leaf) := by
  simp only [trees, frame_proc, live_proc _ _ Z.S.mid, own_mkRoot]
  rcases e : Z.S.mid.live x s with _ | z
  · rfl
  rcases e' : x.frame s i (1, none, H.b, 0) with _ | y
  · rfl
  cases y <;> try rfl
  rename_i H' key item
  have hb : H'.b = H.prev.length + 1 := show H'.b = H.b by simpa [Pay.name] using (Opening.frame_mem e').2
  simp only [Option.map_some, Option.bind_some, Sh.pay, Option.toList_some, List.map_singleton, position_live B hx e, hb]
  rw [root_key B fun a => frame_len B hk hx e' rfl a.2.1]
theorem stubs_confirm (s n i l) : stubs (Z.sh.proc x) (.deal (.confirm s n i l)) = stubs x (.deal (.confirm s n i l)) ∧
    ∀ z ∈ stubs x (.deal (.confirm s n i l)), z.1 = s ∧ ¬ Z.sh.m.At z.1 z.2.1 z.2.2.2.1 := by
  simp only [stubs, countedHere_proc, fun H => (complaint_eq B hk hx s n i H l).1, true_and]
  rcases countedHere .none x s n i with _ | H
  · nofun
  have := (complaint_eq B hk hx s n i H l).2
  simp only [Option.bind_some]
  rcases e : complaintOf .none x s n i H l with _ | zs
  · nofun
  rw [e] at this
  intro z hz
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
  exact ⟨rfl, this rfl⟩
theorem keyed_confirm (circ s n i l) : keyed (Z.own σ circ) (Z.sh.proc x) (.deal (.confirm s n i l)) =
    (keyed Z.S.mid x (.deal (.confirm s n i l))).map fun z =>
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, Z.sh.m.k0 z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) := by
  obtain ⟨e, no⟩ := stubs_confirm B hk hx s n i l
  simp only [keyed, tested, List.nil_append, e]
  generalize stubs x (.deal (.confirm s n i l)) = T at no
  rcases e1 : T.head? with _ | z
  · rfl
  obtain ⟨rfl, a⟩ := no z (List.mem_of_mem_head? e1)
  simp only [Option.filter_some]
  split_ifs
  · simp only [Option.map_some, Option.toList_some, List.map_singleton, k0_other a, own_keyFrom, ← m_keyFrom]
    simp only [Ctx.keyFrom, same_I (rel B)]
  · rfl
omit hk in
theorem vecs_king (c' : Ctx Fq (V L) ℕ) (s st js m) : vecs c' (Z.sh.proc x) (.arith (.mulKing s st js m)) =
    (vecs Z.S.mid x (.arith (.mulKing s st js m))).map fun (s, st, j, k, e) => (s, st, j, k, Z.sh.μ.entry s st j k e) := by
  simp only [vecs, frame_proc, live_proc _ _ Z.S.mid]
  rcases e : Z.S.mid.live x s with _ | z
  · rfl
  simp only [Option.map_some, Option.getD_some, List.map_filterMap]
  refine List.filterMap_congr fun j _ => ?_
  rcases e' : x.frame s j (12, some st, 2, 0) with _ | y
  · rfl
  cases y <;> try rfl
  rename_i st' xs salt
  obtain rfl : st' = st := by simpa [Pay.name] using (Opening.frame_mem e').2
  simp only [Option.map_some, Option.bind_some, Sh.pay, position_live B hx e]
end Gyre.Async.Hashed.Follow.Mir
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Rename.Alg Gyre.Async.Hashed.Follow Gyre.Async.Hashed.Follow.Mir
theorem mirrors {L : Type} [Field L] [Algebra Fq L] : Mirrors L := by
  intro I Z B k y pid x b σ m hA hM
  have hk := (le_n hA).le
  have hx := mem_procs hA
  have off {s : Sid ℕ (V L)} {h : ℕ} {lf : Leaf ℕ (V L)} (e : lf.sid = s ∧ (lf.i = h ∨ lf.l = h)) :
      Z.sh.m.whole (Z.sh.m.c.honest s h) lf = Z.sh.m.leaf lf := whole_of _ fun hh => Alg.leaf_other fun a => by
    obtain ⟨rfl, rfl | rfl⟩ := e
    exacts [Bool.false_ne_true (hh.symm.trans a.2.1), Bool.false_ne_true (hh.symm.trans a.2.2)]
  have plain {b : Async.Local ℕ (V L)} {c' x'} (h1 : tested Z.S.mid x b = []) (h1' : tested c' x' b = [])
      (h2 : stubs x b = []) (h2' : stubs x' b = []) (h3 : summed c' x' b = summed Z.S.mid x b) (h4 : keyed Z.S.mid x b = [])
      (h4' : keyed c' x' b = []) (h5) (h6 : sums c' x' Z.dig b = sums Z.S.mid x Z.S.dig b) (h7) : Z.Mirror Z.S.mid c' x x' b b :=
    ⟨⟨(·.2.2.2.2), by rw [h1, h1']; rfl, by rw [h1]; nofun⟩, ⟨h2'.trans h2.symm, by rw [h2]; nofun⟩, h3,
      fun _ _ => by rw [h4, h4']; rfl, fun _ _ => h5, h6, h7⟩
  cases b with
  | deal a =>
    cases a with
    | deal => exact (hM trivial).elim
    | good s i H =>
      refine plain rfl rfl rfl rfl ?_ rfl rfl (trees_good B hk hx σ s i H) rfl rfl
      simp only [Sh.local, Both.Move₂.act, summed, Mir.live_proc _ _ Z.S.mid, Option.map_map, Function.comp_def]
      rfl
    | forward s n i l =>
      refine ⟨⟨_, tested_forward _ _ s n i l, fun z hz => ⟨whole_names .., fun e => ?_⟩⟩, ⟨rfl, nofun⟩,
        summed_map nofun (tested_forward _ _ s n i l) rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      obtain ⟨h1, h2⟩ := tested_forward_names hz
      exact off ⟨e.1.trans h1, .inl (e.2.2.1.trans h2)⟩
    | rebuild s n i hs =>
      have hw : ∀ z ∈ tested Z.S.mid x (.deal (.rebuild s n i hs)), let lf := z.2.2.2.2
          lf.sid = z.1 ∧ lf.b = z.2.2.1.b ∧ lf.i = z.2.1 ∧ lf.l = z.2.2.2.1 →
            Z.sh.m.whole (Z.sh.m.c.honest s lf.h) lf = Z.sh.m.leaf lf := fun z hz e => by
        obtain ⟨h1, -, ⟨w, hf⟩, -⟩ := tested_rebuild_names hz
        exact whole_of _ fun hh => leaf_cor (rel B) (got_pos B.lifted.good (B.lifted.reach k hk) (List.mem_map_of_mem hx)
          (frame_got B hx hf)) ((e.1.trans h1).symm ▸ hh)
      exact ⟨⟨_, tested_rebuild _ _ s n i hs, fun z hz => ⟨whole_names .., hw z hz⟩⟩,
        ⟨rfl, nofun⟩, summed_map nofun (tested_rebuild _ _ s n i hs) rfl,
        fun _ g => keyed_rebuild (w := fun lf => Z.sh.m.whole (Z.sh.m.c.honest s lf.h) lf) B (tested_rebuild _ _ s n i hs) hw g,
        fun _ _ => rfl, rfl, rfl⟩
    | confirm s n i l =>
      obtain ⟨e, no⟩ := stubs_confirm B hk hx s n i l
      exact ⟨⟨(·.2.2.2.2), rfl, nofun⟩, ⟨e, fun z hz => (no z hz).2⟩, summed_map (w := fun z => z.2.2.2.2) nofun rfl e,
        fun _ _ => keyed_confirm B hk hx σ _ s n i l, fun _ _ => rfl, rfl, rfl⟩
    | relay s n i l hs =>
      exact ⟨⟨_, tested_relay _ _ s n i l hs, fun z hz => ⟨whole_names .., fun e =>
        off ⟨e.1.trans (tested_relay_names hz), .inr e.2.2.2⟩⟩⟩, ⟨rfl, nofun⟩, summed_map nofun (tested_relay _ _ s n i l hs) rfl,
        fun _ _ => keyed_relay _ _ s n i l hs, fun _ _ => rfl, rfl, rfl⟩
    | _ => exact plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | arith a =>
    cases a with
    | mulSend => exact (hM trivial).elim
    | mulKing s st js n => exact plain rfl rfl rfl rfl rfl rfl rfl rfl rfl (vecs_king B hx _ s st js n)
    | _ => exact plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | send => exact ⟨⟨(·.2.2.2.2), rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | _ => exact plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
end Gyre.Async.Hashed
