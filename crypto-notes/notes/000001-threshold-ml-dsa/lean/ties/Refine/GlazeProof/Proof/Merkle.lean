import Refine.GlazeProof.Proof.Hash
import Refine.GlazeProof.Proof.MerkleList
/-! # The root from the opened leaves -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

/-- A short list of small places. -/
def Short (p : List Usize) : Prop := p.length ≤ 64 ∧ ∀ x ∈ p, x.val < 2 ^ 13
theorem nats_drop (p : List Usize) {i : ℕ} (h : i < p.length) : (nats p).drop i = p[i].val :: (nats p).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp [nats]
theorem even_spec (x : Usize) : core.num.Usize.is_multiple_of x 2#usize ⦃ b => b = true ↔ x.val % 2 = 0 ⦄ := by
  step*
theorem siblings_spec (p : Slice Usize) (hp : Short p.val) (i : Usize) (hi : i.val < p.val.length) :
    hash.siblings p i ⦃ b => (b = true ↔ Sib p.val[i.val].val ((nats p.val).drop (i.val + 1))) ∧ (b = true → i.val + 1 < p.val.length) ⦄ := by
  unfold hash.siblings Sib
  have := @usize_big
  have := hp.1
  have := hp.2 _ (List.getElem_mem hi)
  step as ⟨a, ha⟩
  step with even_spec a as ⟨b, hb⟩
  rw [← ha]
  split
  swap; · rename_i c; exact (spec_ok _).2 ⟨⟨nofun, fun x => (c (hb.2 x.1)).elim⟩, nofun⟩
  rename_i c
  step as ⟨j, hj⟩
  split
  · rename_i k
    have k : i.val + 1 < p.val.length := by scalar_tac
    step as ⟨j', hj'⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨?_, fun _ => k⟩
    rw [nats_drop _ k, List.head?_cons, Option.some.injEq, decide_eq_true_iff, UScalar.eq_equiv, hz, hy, hx, ha]
    simp only [hj']
    exact ⟨fun e => ⟨ha ▸ hb.1 c, e⟩, fun e => e.2⟩
  · rename_i k
    refine (spec_ok _).2 ⟨⟨nofun, fun x => ?_⟩, nofun⟩
    rw [List.drop_of_length_le (by simp; scalar_tac)] at x
    cases x.2
theorem parents_spec (p : Slice Usize) (hp : Short p.val) : hash.parents p ⦃ r => nats r.val = ups (nats p.val) ⦄ := by
  unfold hash.parents hash.parents_loop
  have := @usize_big
  have := hp.1
  apply loop.spec_decr_nat (fun x => p.val.length - x.2.val)
    (fun x => x.2.val ≤ p.val.length ∧ x.1.val.length ≤ x.2.val ∧ nats x.1.val ++ ups ((nats p.val).drop x.2.val) = ups (nats p.val))
  · rintro ⟨v, i⟩ ⟨h1, h2, h3⟩
    dsimp only at *
    unfold hash.parents_loop.body
    dsimp only
    split
    · rename_i c
      have c : i.val < p.val.length := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      · cases System.Platform.numBits_eq <;> simp [*]
      step as ⟨v1, hv⟩
      step with siblings_spec p hp i c as ⟨b, hb, hb'⟩
      rw [nats_drop _ c, ups_cons, List.tail_drop] at h3
      have e : nats v1.val = nats v.val ++ [p.val[i.val].val / 2] := by
        rw [hv, nats_append, ← ha, ← pow_one 2, ← Nat.shiftRight_eq_div_pow, ← hu]; rfl
      have l : v1.val.length = v.val.length + 1 := by simp [hv]
      split
      · rename_i k
        have := hb' k
        simp only [bind_tc_ok]
        step as ⟨j, hj⟩
        rw [if_pos (hb.1 k)] at h3
        exact ⟨by omega, by omega, by rw [e, hj, ← h3]; simp, by omega⟩
      · rename_i k
        simp only [bind_tc_ok]
        step as ⟨j, hj⟩
        rw [if_neg (fun x => k (hb.2 x))] at h3
        exact ⟨by omega, by omega, by rw [e, hj, ← h3]; simp, by omega⟩
    · rename_i c
      rw [List.drop_of_length_le (by simp; scalar_tac)] at h3
      simpa [ups] using h3
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
theorem alone_spec (p : Slice Usize) (hp : Short p.val) : hash.alone p ⦃ r => r.val = lone (nats p.val) ⦄ := by
  unfold hash.alone hash.alone_loop
  have := @usize_big
  have := hp.1
  apply loop.spec_decr_nat (fun x => p.val.length - x.2.val)
    (fun x => x.2.val ≤ p.val.length ∧ x.1.val ≤ x.2.val ∧ x.1.val + lone ((nats p.val).drop x.2.val) = lone (nats p.val))
  · rintro ⟨v, i⟩ ⟨h1, h2, h3⟩
    dsimp only at *
    unfold hash.alone_loop.body
    dsimp only
    split
    · rename_i c
      have c : i.val < p.val.length := by scalar_tac
      step with siblings_spec p hp i c as ⟨b, hb, hb'⟩
      rw [nats_drop _ c, lone_cons, List.tail_drop] at h3
      split
      · rename_i k
        have := hb' k
        step as ⟨j, hj⟩
        rw [if_pos (hb.1 k)] at h3
        exact ⟨by omega, by omega, by rw [hj, ← h3], by omega⟩
      · rename_i k
        step as ⟨u, hu⟩
        step as ⟨j, hj⟩
        rw [if_neg (fun x => k (hb.2 x))] at h3
        exact ⟨by omega, by omega, by rw [hj, ← h3]; omega, by omega⟩
    · rename_i c
      rw [List.drop_of_length_le (by simp; scalar_tac)] at h3
      simpa [lone] using h3
  · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩

/-- The hash of two nodes. Below, blank is the digest that stands for a missing node. -/
abbrev nodeOf (L : Level) : Bytes → Bytes → Bytes := fun a b => digest cshake L "glaze-proof/node" (a ++ b)
abbrev blank (L : Level) : Bytes := used L.hash (Array.repeat 64#usize 0#u8)
theorem joined_spec (L : Level) (hL : L.hash ≤ 64) (h : hash.Hasher) (hh : HasherIs h "glaze-proof/node" [] L) (a : Usize) (d s : Digest) :
    hash.joined a d s h ⦃ r => used L.hash r = if a.val % 2 = 0 then nodeOf L (used L.hash d) (used L.hash s)
      else nodeOf L (used L.hash s) (used L.hash d) ⦄ := by
  unfold hash.joined
  step with even_spec a as ⟨b, hb⟩
  split
  · rename_i c; rw [if_pos (hb.1 c)]; exact node_spec h L hL hh d s
  · rename_i c; rw [if_neg fun x => c (hb.2 x)]; exact node_spec h L hL hh s d
theorem climb_spec (L : Level) (hL : L.hash ≤ 64) (h : hash.Hasher) (hh : HasherIs h "glaze-proof/node" [] L) (p : Slice Usize)
    (hp : Short p.val) (known nodes : Slice Digest) (hk : known.val.length = p.val.length) (t : Usize) (ht : t.val ≤ 2 ^ 20) :
    hash.climb p known nodes t h ⦃ r u => u.val = t.val + lone (nats p.val) ∧ r.val.map (used L.hash) =
      above (nodeOf L) (blank L) ((nats p.val).zip (known.val.map (used L.hash))) ((nodes.val.map (used L.hash)).drop t.val) ⦄ := by
  unfold hash.climb hash.climb_loop
  have := @usize_big
  have := hp.1
  set K := known.val.map (used L.hash) with hK
  set N := nodes.val.map (used L.hash) with hN
  have lK : K.length = p.val.length := by rw [hK, List.length_map, hk]
  apply loop.spec_decr_nat (fun x => p.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ p.val.length ∧ x.1.val.length ≤ x.2.2.val ∧ x.2.1.val ≤ t.val + x.2.2.val ∧
      x.2.1.val + lone ((nats p.val).drop x.2.2.val) = t.val + lone (nats p.val) ∧
      x.1.val.map (used L.hash) ++ above (nodeOf L) (blank L) (((nats p.val).drop x.2.2.val).zip (K.drop x.2.2.val)) (N.drop x.2.1.val) =
        above (nodeOf L) (blank L) ((nats p.val).zip K) (N.drop t.val))
  · rintro ⟨v, u, i⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at *
    unfold hash.climb_loop.body
    dsimp only
    split
    · rename_i c
      have c : i.val < p.val.length := by scalar_tac
      step with siblings_spec p hp i c as ⟨b, hb, hb'⟩
      rw [nats_drop _ c, lone_cons, List.tail_drop] at h4
      rw [nats_drop _ c, List.drop_eq_getElem_cons (show i.val < K.length by omega), List.zip_cons_cons, above_cons,
        List.map_fst_zip (by simp; omega)] at h5
      split
      · rename_i k
        have k1 := hb' k
        step as ⟨a, ha⟩
        step as ⟨j, hj⟩
        step as ⟨a1, ha1⟩
        step with node_spec h L hL hh a a1 as ⟨a2, ha2⟩
        step as ⟨v1, hv⟩
        step as ⟨j2, hj2⟩
        rw [if_pos (hb.1 k)] at h4 h5
        rw [nats_drop _ k1, List.drop_eq_getElem_cons (show i.val + 1 < K.length by omega), List.zip_cons_cons] at h5
        refine ⟨by omega, by simp [hv]; omega, by omega, by rw [hj2, ← h4], ?_, by omega⟩
        rw [hv, hj2, ← h5, List.map_append, List.append_assoc, List.map_singleton, ha2, ha, ha1]
        simp [hK, hj]
      · rename_i k
        rw [if_neg (fun x => k (hb.2 x))] at h4 h5
        have pick : (if u < nodes.len then nodes.index_usize u else ok (Array.repeat 64#usize 0#u8) : Result Digest)
            ⦃ s => used L.hash s = (N.drop u.val).headD (blank L) ⦄ := by
          split
          · rename_i q
            have q : u.val < nodes.val.length := by scalar_tac
            step as ⟨s, hs⟩
            rw [List.drop_eq_getElem_cons (show u.val < N.length by simpa [hN] using q), hs]; simp [hN]
          · rename_i q
            rw [List.drop_of_length_le (by simp [hN]; scalar_tac)]
            exact (spec_ok _).2 rfl
        step with pick as ⟨s, hs⟩
        step as ⟨x, hx⟩
        step as ⟨a, ha⟩
        step with joined_spec L hL h hh x a s as ⟨a1, ha1⟩
        step as ⟨v1, hv⟩
        step as ⟨u1, hu⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, by simp [hv]; omega, by omega, by rw [hj, hu, ← h4]; omega, ?_, by omega⟩
        rw [hv, hj, hu, ← h5, List.map_append, List.append_assoc, List.map_singleton, ha1, hs, hx, ha, List.tail_drop]
        simp [hK, hN]
    · rename_i c
      rw [List.drop_of_length_le (show (nats p.val).length ≤ i.val by simp; scalar_tac)] at h4 h5
      exact (spec_ok _).2 ⟨by simpa [lone] using h4, by simpa [above] using h5⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, le_rfl, rfl, rfl⟩
theorem Short.ups {p r : List Usize} {k : ℕ} (e : nats r = ups (nats p)) (l : p.length ≤ 64) (h : ∀ x ∈ p, x.val < 2 ^ (k + 1)) :
    r.length ≤ 64 ∧ ∀ x ∈ r, x.val < 2 ^ k := by
  obtain ⟨h1, -, h2⟩ := ups_le (nats p)
  rw [← e] at h1 h2
  refine ⟨by simp at h1; omega, fun x m => ?_⟩
  obtain ⟨y, m', e'⟩ := h2 _ (mem_nats.1 m)
  obtain ⟨w, m'', rfl⟩ := List.mem_map.1 m'
  have := h w m''
  rw [pow_succ] at this; omega
theorem short_of {L : Level} (hL : Small L) {p : List Usize} (hp : Positions L (nats p)) : Short p :=
  ⟨by have := hp.1; have := hL.queries.2; simp at *; omega, fun x m => hp.2.2 _ (mem_nats.1 m)⟩
theorem rising_spec (p : Slice Usize) (hp : (nats p.val).Pairwise (· < ·)) (hs : Short p.val) (k : U32) (hk : k.val = 13) :
    hash.rising p k ⦃ b => b = true ⦄ := by
  unfold hash.rising hash.rising_loop
  refine index_loop _ (fun _ b => b = true) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' _ hi e rfl
    have hi : i.val < p.val.length := by simpa using hi
    simp only [hash.rising_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, hs'⟩
    · rw [hk]; cases System.Platform.numBits_eq <;> simp [*]
    have : s = 0#usize := UScalar.eq_of_val_eq (by
      rw [hs', hk, Nat.shiftRight_eq_div_pow, ha]; exact Nat.div_eq_of_lt (hs.2 _ (List.getElem_mem hi)))
    rw [if_pos this]
    split
    · simp
    · rename_i c
      have c : 0 < i.val := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      step as ⟨y, hy⟩
      have := List.pairwise_iff_getElem.1 hp j.val i.val (by simp; omega) (by simpa using hi) (by omega)
      simp only [nats, List.getElem_map] at this
      rw [hx, hy]; simpa using this
  · rintro it it' _ e rfl
    simp [hash.rising_loop.body, e]

theorem levels_spec (L : Level) (hL : L.hash ≤ 64) (h : hash.Hasher) (hh : HasherIs h "glaze-proof/node" [] L) (nodes : Slice Digest)
    (p : alloc.vec.Vec Usize) (known : alloc.vec.Vec Digest) (hp : Short p.val) (hl : known.val.length = p.val.length) (k : U32)
    (hk : k.val = 13) : hash.root_from_loop ⟨0#u32, k⟩ nodes h p known 0#usize ⦃ r t => ∃ P : List ℕ, P.length = r.val.length ∧
      (∀ x ∈ P, x < 1) ∧ levelsUp (nodeOf L) ((nats p.val).zip (known.val.map (used L.hash)), nodes.val.map (used L.hash)) 13 =
        if t.val ≤ (nodes.val.map (used L.hash)).length then
          some (P.zip (r.val.map (used L.hash)), (nodes.val.map (used L.hash)).drop t.val) else none ⦄ := by
  unfold hash.root_from_loop
  have := @usize_big
  set N := nodes.val.map (used L.hash)
  refine span_loop steps32 _ (fun j (x : alloc.vec.Vec Usize × alloc.vec.Vec Digest × Usize) => x.2.1.val.length = x.1.val.length ∧
    x.2.2.val ≤ 64 * j ∧ (x.1.val.length ≤ 64 ∧ ∀ y ∈ x.1.val, y.val < 2 ^ (13 - j)) ∧
    levelsUp (nodeOf L) ((nats p.val).zip (known.val.map (used L.hash)), N) j = if x.2.2.val ≤ N.length then
      some ((nats x.1.val).zip (x.2.1.val.map (used L.hash)), N.drop x.2.2.val) else none) _ _ _ _
    ⟨hl, le_rfl, hp, by rw [if_pos (by simp)]; rfl⟩ ?_ ?_
  · rintro j it it' ⟨q, w, t⟩ - hj e ⟨h1, h2, ⟨h3, h4⟩, h5⟩
    dsimp only at *
    have sp : Short q.deref.val := by
      rw [deref_val]; exact ⟨h3, fun x m => (h4 x m).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    simp only [hash.root_from_loop.body, e, bind_tc_ok]
    step with climb_spec L hL h hh q.deref sp w.deref nodes (by simpa using h1) t (by omega) as ⟨w1, t1, a1, a2⟩
    step with parents_spec _ sp as ⟨q1, e1⟩
    simp only [deref_val] at a1 a2 e1
    have := (ups_le (nats q.val)).2.1
    rw [nats_length] at this
    have fst : ((nats q.val).zip (w.val.map (used L.hash))).map (·.1) = nats q.val := List.map_fst_zip (by simp; omega)
    have up := Short.ups (k := 13 - (j.val + 1)) e1 h3 (by rwa [show 13 - (j.val + 1) + 1 = 13 - j.val by omega])
    refine .inl ⟨(q1, w1, t1), rfl, ?_, by dsimp only; omega, up.1, up.2, ?_⟩
    · have := congrArg List.length a2
      rwa [above_length, fst, ← e1, List.length_map, nats_length] at this
    · dsimp only
      rw [levelsUp_succ, h5]
      by_cases c : t.val ≤ N.length
      · rw [if_pos c, Option.bind_some, climb_eq _ (blank L), fst, List.length_drop, List.drop_drop, ← a1, ← a2, ← e1]
        exact if_congr (by omega) rfl rfl
      · rw [if_neg c, if_neg (by omega)]; rfl
  · rintro it it' ⟨q, w, t⟩ e ⟨h1, -, ⟨-, h4⟩, h5⟩
    simp only [hash.root_from_loop.body, e, bind_tc_ok]
    rw [hk, show max (0#u32).val 13 = 13 from rfl] at h4 h5
    refine (spec_ok _).2 ⟨(w, t), rfl, nats q.val, by simpa using h1.symm, fun x m => ?_, h5⟩
    obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exact h4 y m'
@[step] theorem root_from_spec (L : Level) (hL : Small L) (h : hash.Hasher) (hh : HasherIs h "glaze-proof/node" [] L)
    (positions : Slice Usize) (hp : Positions L (nats positions.val)) (leaves nodes : Slice Digest)
    (hl : leaves.length = positions.length) (_hn : nodes.length < 2 ^ 16) (k : U32) (hk : k.val = 13) :
    hash.root_from positions leaves nodes k h ⦃ r => ∀ root, (∃ d ∈ r, used L.hash d = root) ↔
      LeadsTo (fun a b => digest cshake L "glaze-proof/node" (a ++ b)) ((nats positions.val).zip (leaves.val.map (used L.hash)))
        (nodes.val.map (used L.hash)) root ⦄ := by
  unfold hash.root_from
  have hs := short_of hL hp
  have n1 : 1 ≤ positions.val.length := by have := hp.1; have := hL.queries.1; simp at *; omega
  have hl : leaves.val.length = positions.val.length := hl
  step as ⟨b, hb⟩
  rw [if_neg (by rw [hb]; intro e; simp at e; simp [e] at n1)]
  rw [if_neg (by scalar_tac)]
  step with rising_spec positions hp.2.1 hs k hk as ⟨b1, h1⟩
  rw [if_pos h1]
  step as ⟨p0, e0⟩
  have e0 : p0.val = positions.val := by rw [e0]; rfl
  step as ⟨k0, e1⟩
  · exact fun x _ => array_clone x
  have e1 : k0.val = leaves.val := by rw [e1]; rfl
  step with levels_spec L hL.hash h hh nodes p0 k0 (e0 ▸ hs) (by rw [e0, e1, hl]) k hk as ⟨known, t, P, f1, f2, f3⟩
  rw [e0, e1] at f3
  have lN : (nodes.val.map (used L.hash)).length = nodes.val.length := List.length_map _
  show _ ⦃ r => ∀ root, _ ↔ levelsUp (nodeOf L) _ 13 = _ ⦄
  by_cases c : (t != nodes.len) = true
  · rw [if_pos c]
    refine (spec_ok _).2 fun root => ⟨nofun, fun e => ?_⟩
    rw [f3] at e
    split at e
    · have := congrArg List.length (Prod.mk.inj (Option.some.inj e)).2
      rw [List.length_drop, lN, List.length_nil] at this
      scalar_tac
    · cases e
  rw [if_neg c]
  have c : t.val = nodes.val.length := by scalar_tac
  rw [if_pos (by omega), List.drop_of_length_le (by omega)] at f3
  rw [f3]
  by_cases c' : (known.len != 1#usize) = true
  · rw [if_pos c']
    refine (spec_ok _).2 fun root => ⟨nofun, fun e => ?_⟩
    have := congrArg List.length (Prod.mk.inj (Option.some.inj e)).1
    rw [List.length_zip, List.length_map, f1, List.length_singleton] at this
    scalar_tac
  · rw [if_neg c']
    have c' : known.val.length = 1 := by scalar_tac
    step as ⟨a, ha⟩
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.1 c'
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (f1.trans c')
    obtain rfl : x = 0 := by simpa using f2
    obtain rfl : a = d := by rw [ha]; simp [hd]
    simp [hd]
/-- The count of nodes is tested first, and LeadsTo implies it. -/
@[step] theorem nodes_needed_spec (L : Level) (hL : Small L) (positions : Slice Usize) (hp : Positions L (nats positions.val))
    (k : U32) (hk : k.val = 13) : hash.nodes_needed positions k ⦃ n => ∀ node leaves nodes root,
      leaves.map Prod.fst = nats positions.val → LeadsTo node leaves nodes root → nodes.length = n.val ⦄ := by
  unfold hash.nodes_needed hash.nodes_needed_loop
  have := @usize_big
  have hs := short_of hL hp
  step as ⟨p0, e0⟩
  have e0 : p0.val = positions.val := by rw [e0]; rfl
  refine span_loop steps32 _ (fun j (x : alloc.vec.Vec Usize × Usize) => nats x.1.val = ups^[j] (nats positions.val) ∧
    x.2.val = needed (nats positions.val) j ∧ x.2.val ≤ 64 * j ∧ x.1.val.length ≤ 64 ∧ ∀ y ∈ x.1.val, y.val < 2 ^ (13 - j)) _ _ _ _
    ⟨by dsimp only; rw [e0]; rfl, rfl, le_rfl, by dsimp only; rw [e0]; exact hs⟩ ?_ ?_
  · rintro j it it' ⟨p, c⟩ - hj e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at *
    have sp : Short p.deref.val := by
      rw [deref_val]; exact ⟨h4, fun x m => (h5 x m).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    simp only [hash.nodes_needed_loop.body, e, bind_tc_ok]
    step with alone_spec _ sp as ⟨a, ha⟩
    have := (ups_le (nats p.val)).2.1
    rw [deref_val] at ha
    rw [nats_length] at this
    step as ⟨c1, hc⟩
    step with parents_spec _ sp as ⟨p1, e1⟩
    rw [deref_val] at e1
    refine .inl ⟨(p1, c1), rfl, by rw [Function.iterate_succ_apply', e1, h1], by rw [needed, hc, h2, ha, h1], by dsimp only; omega,
      Short.ups e1 h4 (by rwa [show 13 - (j.val + 1) + 1 = 13 - j.val by omega])⟩
  · rintro it it' ⟨p, c⟩ e ⟨-, h2, -⟩
    simp only [hash.nodes_needed_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨c, rfl, fun node l ns root el hl => ?_⟩
    have := (levelsUp_some (k := 13) hl).2
    rw [el] at this
    rw [← this, h2, hk]; simp

end Refine.Glaze.Argument
