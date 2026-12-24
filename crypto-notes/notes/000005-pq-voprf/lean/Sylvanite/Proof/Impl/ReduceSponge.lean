import Sylvanite.Spec.Sponge.Timed
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Impl.ReduceTable
import Sylvanite.Proof.Math.Sponge.Shake
/-! The code of code/reduce/src/sponge.rs holds the tables of `Sponge.sim`. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost.Sim
open Impl Impl.Trie Impl.Table Hash Final
open _root_.Sylvanite.Shake (State Cap lanes lanes_left lanes_right)

theorem wordsV_arr (a : Arr) : wordsV a.val = List.ofFn (lanes (ofArr a)) := by
  have := a.property
  refine List.ext_getElem (by simp [wordsV]) fun i h _ => ?_
  simp only [wordsV, List.length_map] at h
  simp only [wordsV, ofArr, stateV, List.getElem_map, List.getElem_ofFn, Equiv.apply_symm_apply,
    getElem!_pos a.val i h]

theorem ofFn_lanes (s : State) : List.ofFn (lanes s) = List.ofFn s.1 ++ List.ofFn s.2 :=
  List.ofFn_fin_append s.1 s.2

theorem wordsV_cap (a : Arr) : wordsV (a.val.slice 17 25) = List.ofFn (ofArr a).2 := by
  have := congrArg (List.drop 17) ((wordsV_arr a).trans (ofFn_lanes _))
  rw [List.drop_left' (by simp)] at this
  rw [← this, List.slice, List.take_of_length_le (by have := a.property; simp)]
  simp [wordsV]

abbrev keyS (s : State) : Bytes := bytes (List.ofFn (lanes s))
abbrev keyC (c : Cap) : Bytes := bytes (List.ofFn c)
theorem keyS_inj {a b} : keyS a = keyS b ↔ a = b :=
  ⟨fun h => lanes.injective (List.ofFn_injective (bytes_injective h)), congrArg _⟩
theorem keyC_inj {a b} : keyC a = keyC b ↔ a = b :=
  ⟨fun h => List.ofFn_injective (bytes_injective h), congrArg _⟩

@[step] theorem key_spec (w : Slice U64) (h : 8 * w.length ≤ Usize.max) :
    sponge.key w ⦃ k => bytesV k.val = bytes (wordsV w.val) ∧ k.length = 8 * w.length ⦄ := by
  unfold sponge.key
  refine WP.spec_mono (words_to_bytes_spec' w _ (by simpa using h)) fun o ho => ?_
  have e : bytesV o.val = bytes (wordsV w.val) := by simpa [bytesV] using ho
  exact ⟨e, by simpa [bytesV, wordsV] using congrArg List.length e⟩

def flat (p : List Block) : List Word := p.flatMap List.ofFn
theorem length_flat (p : List Block) : (flat p).length = 17 * p.length := by
  induction p <;> simp_all [flat]; omega

def NodeRep (n : sponge.Node) (m : Sponge.Node Block Cap) : Prop :=
  wordsV n.path.val = flat m.path ∧ (ofArr n.at).1 = m.out

abbrev near (l : ℕ) (c : Cap) (n : Sponge.Node Block Cap) : Bool := n.cap = c ∧ n.path.length < l

structure Rep (l : ℕ) (s : sponge.Sim) (t : Sponge.Tab Block Cap) : Prop where
  okF : Ok s.fwd
  okI : Ok s.inv
  okN : Ok s.nodes
  limit : s.limit.val = 17 * l
  fwd : ∀ x, (lookB s.fwd (keyS x)).map ofArr = t.pairs.lookup x
  inv : ∀ y, (lookB s.inv (keyS y)).map ofArr = (t.pairs.find? (·.2 = y)).map Prod.fst
  nodes : ∀ c, Option.Rel NodeRep (lookB s.nodes (keyC c)) (t.nodes.find? (near l c))

variable {l : ℕ} {s : sponge.Sim} {t : Sponge.Tab Block Cap}

theorem grow_spec (h : Rep l s t) (path y p) (hp : wordsV path.val = flat p) :
    sponge.grow s path y ⦃ s' => Rep l s' ⟨t.pairs, ⟨(ofArr y).2, p, (ofArr y).1⟩ :: t.nodes⟩ ⦄ := by
  have hl : path.val.length = 17 * p.length := by
    simpa [wordsV, length_flat] using congrArg List.length hp
  have := h.limit
  unfold sponge.grow
  dsimp only
  split
  · step as ⟨s1, h1, h2⟩
    step as ⟨k, hk, _⟩
    step with setB _ _ _ h.okN as ⟨m, h3, h4⟩
    refine { h with okN := h3, nodes := fun c => ?_ }
    rw [h4, hk, h1, Array.val_to_slice, wordsV_cap, List.find?_cons]
    by_cases e : (ofArr y).2 = c
    · rw [if_pos (by rw [e]), show near l c _ = true from by simp [near, e]; scalar_tac]
      exact .some ⟨hp, rfl⟩
    · rw [if_neg (mt keyC_inj.1 (Ne.symm e)), show near l c _ = false from by simp [near, e]]
      exact h.nodes c
  · refine (WP.spec_ok _).2 { h with nodes := fun c => ?_ }
    rw [List.find?_cons, show near l c _ = false from by simp [near]; scalar_tac]
    exact h.nodes c

theorem start_spec (d : Usize) (h : 17 * d.val ≤ Usize.max) :
    sponge.start d ⦃ s => Rep d.val s Shake.sponge.start ⦄ := by
  unfold sponge.start
  step as ⟨i, hi⟩
  have z : ofArr (Array.repeat 25#usize 0#u64) = Shake.sponge.iv := lanes.symm_apply_eq.2 (by
    funext j; fin_cases j <;> rfl)
  have := grow_spec (l := d.val) (s := ⟨.Empty, .Empty, .Empty, i⟩) (t := ⟨[], []⟩)
    ⟨ok_empty, ok_empty, ok_empty, hi, by simp [lookB], by simp [lookB], by simp [lookB]⟩
    (alloc.vec.Vec.new U64) (Array.repeat 25#usize 0#u64) [] (by simp [wordsV, flat])
  rwa [z] at this

theorem record_spec (h : Rep l s t) (x y) :
    sponge.record s x y ⦃ s' => Rep l s' { t with pairs := (ofArr x, ofArr y) :: t.pairs } ⦄ := by
  unfold sponge.record
  step as ⟨s1, h1⟩
  step as ⟨k, hk, _⟩
  step with setB _ _ _ h.okF as ⟨m, h3, h4⟩
  step as ⟨s2, h2⟩
  step as ⟨k', hk', _⟩
  step with setB _ _ _ h.okI as ⟨m', h5, h6⟩
  rw [hk, h1, Array.val_to_slice, wordsV_arr] at h4
  rw [hk', h2, Array.val_to_slice, wordsV_arr] at h6
  refine { h with okF := h3, okI := h5, fwd := fun z => ?_, inv := fun z => ?_ }
  · rw [h4, List.lookup_cons]
    by_cases e : z = ofArr x
    · rw [if_pos (by rw [e])]; simp [e]
    · rw [if_neg (mt keyS_inj.1 e), h.fwd, beq_false_of_ne e]
  · rw [h6, List.find?_cons]
    by_cases e : z = ofArr y
    · rw [if_pos (by rw [e])]; simp [e]
    · rw [if_neg (mt keyS_inj.1 e), h.inv, decide_eq_false (Ne.symm e)]

theorem extend_spec (h : Rep l s t) (x y path p) (hp : wordsV path.val = flat p) :
    sponge.extend s x y path ⦃ s' => Rep l s'
      ⟨(ofArr x, ofArr y) :: t.pairs, ⟨(ofArr y).2, p, (ofArr y).1⟩ :: t.nodes⟩ ⦄ := by
  unfold sponge.extend
  step with record_spec h as ⟨s1, h1⟩
  exact grow_spec h1 path y p hp

theorem back_spec (h : Rep l s t) (y) :
    sponge.back s y ⦃ o => o.map ofArr = (t.pairs.find? (·.2 = ofArr y)).map Prod.fst ⦄ := by
  unfold sponge.back
  step as ⟨s1, h1⟩
  step as ⟨k, hk, _⟩
  step with getB as ⟨o, ho⟩
  rw [dval, hk, h1, Array.val_to_slice, wordsV_arr] at ho
  rw [← h.inv, ← ho]; cases o <;> simp

theorem extend_u64 (s : Slice U64) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 (alloc.vec.Vec.new U64) s ⦃ r => r.val = s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos (by simp)]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

theorem longer_spec (n : sponge.Node) (x : Arr) (h : n.path.length + 17 ≤ Usize.max) :
    sponge.longer n x ⦃ p => wordsV p.val =
      wordsV n.path.val ++ List.ofFn (Shake.sponge.xor (ofArr n.at).1 (ofArr x).1) ⦄ := by
  unfold sponge.longer sponge.longer_loop
  step with extend_u64 as ⟨p, hp⟩
  refine Std.loop.spec_decr_nat (fun s => 17 - s.2.val) (fun s => s.2.val ≤ 17 ∧ wordsV s.1.val =
    wordsV n.path.val ++ (List.ofFn (Shake.sponge.xor (ofArr n.at).1 (ofArr x).1)).take s.2.val) _ _ _ ?_
    (by simp [hp])
  rintro ⟨q, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  have hq : q.val.length = n.path.val.length + i.val := by
    simpa [wordsV, h1] using congrArg List.length h2
  unfold sponge.longer_loop.body
  split
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, _, hc⟩
    step as ⟨q1, h3⟩
    step as ⟨j, hj⟩
    have hi : i.val < 17 := by scalar_tac
    refine ⟨by omega, ?_, by omega⟩
    rw [hj, List.take_succ_eq_append_getElem (by simpa), ← List.append_assoc, ← h2, h3]
    simp only [wordsV, List.map_append, List.map_cons, List.map_nil, List.getElem_ofFn]
    congr 2
    have l : ∀ z : Arr, (ofArr z).1 ⟨i.val, hi⟩ = (z.val[i.val]!).bv := fun z =>
      (lanes_left (ofArr z) ⟨i.val, hi⟩).symm.trans (congrFun (lanes.apply_symm_apply _) _)
    simp only [Shake.sponge, l, hc, ha, hb]
    rw [getElem!_pos, getElem!_pos]
  · rw [WP.spec_ok]; dsimp only; rw [h2, List.take_of_length_le (by simp; scalar_tac)]

theorem pad_of {B : Bytes} {k j : ℕ} (hn : B.length = 136 * (k + 1)) (h1 : 136 * k ≤ j)
    (h2 : j + 1 < B.length) (h3 : B[j]? = some 0x1f) (h4 : B[B.length - 1]? = some 0x80)
    (h5 : ∀ i, j < i → i + 1 < B.length → B[i]? = some 0) : Fips202.pad 136 0x1f (B.take j) = B := by
  have hl : (B.take j).length = j := by simp; omega
  rw [Fips202.pad, hl, if_neg (by omega)]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_append, List.length_append, hl, List.length_singleton,
    List.length_replicate, List.getElem?_take, List.getElem?_replicate, List.getElem?_singleton]
  split_ifs <;> try omega
  · rfl
  · rw [show i = j by omega, h3]
  · rw [h5 i (by omega) (by omega)]; rfl
  · rw [show i = B.length - 1 by omega, h4]; rfl
  · rw [List.getElem?_eq_none (by omega)]

theorem pad_one {B : Bytes} {k : ℕ} (hn : B.length = 136 * (k + 1))
    (h : B[B.length - 1]? = some 0x9f) : Fips202.pad 136 0x1f (B.take (B.length - 1)) = B := by
  have hl : (B.take (B.length - 1)).length = B.length - 1 := by simp
  rw [Fips202.pad, hl, if_pos (by omega)]
  conv_rhs => rw [← List.take_length (l := B), show B.length = B.length - 1 + 1 by omega,
    List.take_add_one, h]
  rfl

theorem of_pad (m : Bytes) (B : Bytes) (e : Fips202.pad 136 0x1f m = B) :
    B[B.length - 1]? = some 0x9f ∨ B[B.length - 1]? = some 0x80 ∧ B.length - 136 ≤ m.length ∧
      m.length + 1 < B.length ∧ B[m.length]? = some 0x1f ∧
      ∀ i, m.length < i → i + 1 < B.length → B[i]? = some 0 := by
  subst e
  simp only [Fips202.pad]
  split
  · left; simp
  · right
    simp only [List.getElem?_append, List.length_append, List.length_singleton,
      List.length_replicate, List.getElem?_replicate, List.getElem?_singleton]
    refine ⟨?_, by omega, by omega, ?_, fun i h h' => ?_⟩ <;> split_ifs <;> first | omega | rfl

theorem unpad_spec (b : Slice U8) {k : ℕ} (hn : b.length = 136 * (k + 1)) :
    sponge.unpad b ⦃ o => (∀ m, o = some m → Fips202.pad 136 0x1f (bytesV m.val) = bytesV b.val ∧
      m.length < b.length) ∧ (o = none → ∀ m, Fips202.pad 136 0x1f m ≠ bytesV b.val) ⦄ := by
  have hB : (bytesV b.val).length = b.length := by simp [bytesV]
  have g : ∀ i (h : i < b.val.length), (bytesV b.val)[i]? = some b.val[i].bv := fun i h => by
    simp [bytesV, h]
  have tk : ∀ j, bytesV (b.val.slice 0 j) = (bytesV b.val).take j := fun j => by
    simp [bytesV, List.slice, List.map_take]
  unfold sponge.unpad
  step as ⟨j, hj⟩
  step as ⟨x, hx⟩
  have hj' : j.val = (bytesV b.val).length - 1 := by scalar_tac
  have last := g j.val (by scalar_tac)
  rw [← hx, hj'] at last
  split
  · rename_i e
    step as ⟨j1, h1⟩
    have : sponge.unpad_loop b b.len j1 ⦃ r => 136 * k ≤ r.val ∧ r.val + 1 < b.length ∧
        (r.val = 136 * k ∨ (bytesV b.val)[r.val]? ≠ some 0) ∧
        ∀ i, r.val < i → i + 1 < b.length → (bytesV b.val)[i]? = some 0 ⦄ := by
      unfold sponge.unpad_loop
      refine Std.loop.spec_decr_nat (·.val) (fun r => 136 * k ≤ r.val ∧ r.val + 1 < b.length ∧
        ∀ i, r.val < i → i + 1 < b.length → (bytesV b.val)[i]? = some 0) _ _ _ ?_
        ⟨by scalar_tac, by scalar_tac, fun _ _ _ => by scalar_tac⟩
      rintro r ⟨a1, a2, a3⟩
      unfold sponge.unpad_loop.body
      step as ⟨i, hi⟩
      split
      · step as ⟨y, hy⟩
        have gy := g r.val (by scalar_tac)
        rw [← hy] at gy
        split
        · rename_i z
          step as ⟨r1, hr⟩
          refine ⟨by scalar_tac, by scalar_tac, fun i c c' => ?_, by scalar_tac⟩
          by_cases i = r.val
          · subst i; rw [gy, z]; rfl
          · exact a3 i (by scalar_tac) c'
        · rename_i z
          refine (WP.spec_ok _).2 ⟨a1, a2, .inr ?_, a3⟩
          rw [gy]; exact fun c => z (UScalar.eq_of_val_eq (congrArg BitVec.toNat (Option.some.inj c)))
      · exact (WP.spec_ok _).2 ⟨a1, a2, .inl (by scalar_tac), a3⟩
    step with this as ⟨r, a1, a2, a3, a4⟩
    step as ⟨y, hy⟩
    have gy := g r.val (by scalar_tac)
    rw [← hy] at gy
    split
    · rename_i z
      step as ⟨s, hs, hs'⟩
      step with extend_u8 as ⟨m, hm⟩
      refine ⟨?_, nofun⟩
      rintro _ ⟨⟩
      have hm' : m.val = b.val.slice 0 r.val := by simpa [hs] using hm
      refine ⟨?_, by have := congrArg List.length hm; clear hs hm' hm; simp at this; scalar_tac⟩
      rw [hm', tk]
      exact pad_of (hB.trans hn) a1 (hB ▸ a2) (by rw [gy, z]; rfl) (by rw [last, e]; rfl) (hB ▸ a4)
    · rename_i z
      refine (WP.spec_ok _).2 ⟨nofun, fun _ m c => ?_⟩
      rcases of_pad m _ c with d | ⟨-, d1, d2, d3, d4⟩
      · rw [last, e] at d; cases d
      · rcases lt_trichotomy r.val m.length with l | l | l
        · rw [a4 _ l (hB ▸ d2)] at d3; cases d3
        · rw [← l, gy] at d3
          exact z (UScalar.eq_of_val_eq (congrArg BitVec.toNat (Option.some.inj d3)))
        · exact a3.elim (by omega) fun a => a (d4 _ l (hB ▸ a2))
  · rename_i e
    split
    · rename_i z
      step as ⟨s, hs, hs'⟩
      step with extend_u8 as ⟨m, hm⟩
      refine ⟨?_, nofun⟩
      rintro _ ⟨⟩
      have hm' : m.val = b.val.slice 0 j.val := by simpa [hs] using hm
      refine ⟨?_, by have := congrArg List.length hm; clear hs hm' hm; simp at this; scalar_tac⟩
      rw [hm', tk, hj']
      exact pad_one (hB.trans hn) (by rw [last, z]; rfl)
    · rename_i z
      refine (WP.spec_ok _).2 ⟨nofun, fun _ m c => ?_⟩
      rcases of_pad m _ c with d | ⟨d, -⟩ <;> rw [last] at d
      exacts [z (UScalar.eq_of_val_eq (congrArg BitVec.toNat (Option.some.inj d))),
        e (UScalar.eq_of_val_eq (congrArg BitVec.toNat (Option.some.inj d)))]

theorem bytes_flat (p : List Block) : bytes (flat p) = p.flatMap fun b => bytes (List.ofFn b) := by
  simp only [bytes, flat, List.flatMap_assoc]

theorem flat_inj {p q : List Block} (h : flat p = flat q) : p = q := by
  induction p generalizing q with
  | nil => have := congrArg List.length h; rw [length_flat, length_flat] at this
           exact (List.length_eq_zero_iff.1 (by rw [List.length_nil] at this; omega)).symm
  | cons a p ih =>
    cases q with
    | nil => have := congrArg List.length h; rw [length_flat, length_flat] at this; simp at this
    | cons b q =>
      obtain ⟨x, y⟩ := List.append_inj (show List.ofFn a ++ flat p = List.ofFn b ++ flat q from h)
        (by rw [List.length_ofFn, List.length_ofFn])
      rw [List.ofFn_injective x, ih y]

theorem unpad_eq {p m} : Shake.unpad p = some m ↔ Fips202.pad 136 0x1f m = bytes (flat p) := by
  rw [Shake.unpad_iff, ← Shake.bytes_pad, ← bytes_flat]
  exact ⟨fun e => by rw [e], fun e => flat_inj (bytes_injective e)⟩

/-- The plan is the branch that `Sponge.sim` takes. -/
def Plans (l : ℕ) (t : Sponge.Tab Block Cap) (x : State) : sponge.Plan → Prop
  | .Known y => t.pairs.lookup x = some (ofArr y)
  | .Loose => t.pairs.lookup x = none ∧ t.nodes.find? (near l x.2) = none
  | .Extend p m => t.pairs.lookup x = none ∧ ∃ n, t.nodes.find? (near l x.2) = some n ∧
      wordsV p.val = flat (n.path ++ [Shake.sponge.xor n.out x.1]) ∧
      m.map (bytesV ·.val) = Shake.unpad (n.path ++ [Shake.sponge.xor n.out x.1]) ∧
      ∀ v, m = some v → v.length < 136 * l

theorem probe_spec (h : Rep l s t) (hl : 136 * l ≤ Usize.max) (x) :
    sponge.probe s x ⦃ Plans l t (ofArr x) ⦄ := by
  unfold sponge.probe
  step as ⟨s1, h1⟩
  step as ⟨k, hk, _⟩
  step with getB as ⟨o, ho⟩
  rw [dval, hk, h1, Array.val_to_slice, wordsV_arr] at ho
  have f := h.fwd (ofArr x)
  rw [← ho] at f
  cases o with
  | some y => exact (WP.spec_ok _).2 f.symm
  | none =>
    step as ⟨s3, h3, _⟩
    step as ⟨k1, hk1, _⟩
    step with getB as ⟨o1, ho1⟩
    rw [dval, hk1, h3, Array.val_to_slice, wordsV_cap] at ho1
    have g := h.nodes (ofArr x).2
    rw [← ho1] at g
    generalize e : t.nodes.find? _ = on at g
    cases g with
    | none => exact (WP.spec_ok _).2 ⟨f.symm, e⟩
    | @some n m g =>
      have d : m.path.length < l := (of_decide_eq_true (List.find?_some (p := near l _) e)).2
      have ln : n.path.val.length = 17 * m.path.length := by
        simpa [wordsV, length_flat] using congrArg List.length g.1
      step with longer_spec as ⟨p, hp⟩
      have hp' : wordsV p.val = flat (m.path ++ [Shake.sponge.xor m.out (ofArr x).1]) := by
        rw [hp, g.1, g.2]; simp only [flat, List.flatMap_append, List.flatMap_singleton]
      have lp : p.val.length = 17 * (m.path.length + 1) := by
        simpa [wordsV, length_flat] using congrArg List.length hp'
      have ld : p.deref.length = p.val.length := congrArg List.length (dval p)
      step with key_spec p.deref (by scalar_tac) as ⟨v, hv, hv'⟩
      have lv : v.deref.length = v.val.length := congrArg List.length (dval v)
      step with unpad_spec v.deref (k := m.path.length) (by scalar_tac) as ⟨u, u1, u2⟩
      rw [dval, hv, dval, hp'] at u1 u2
      refine ⟨f.symm, m, e, hp', ?_, fun w c => by have := (u1 w c).2; scalar_tac⟩
      cases u with
      | some w => exact (unpad_eq.2 (u1 w rfl).1).symm
      | none => exact (Option.eq_none_iff_forall_ne_some.2 fun w c => u2 rfl w (unpad_eq.1 c)).symm

end Sylvanite.Cost.Sim
