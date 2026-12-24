import Selection.Proof.Sdith.Tree
import Selection.Proof.Ratio.Fresh
import Faest.Proof.AvgReg
/-! The labels meet the suppositions of the bound for an ideal cipher. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds
open Faest.Prog hiding pure bind
open Eval (ev)
variable {P : Params}

theorem encrypts_encAll (H : Hashes P) {m} (E k) (xs : Blocks 128 m) :
    withFns ((cipherIn H).fns E) (encAll k xs) = pure (xs.map (E.enc k)) := by
  rw [withFns_det (det_encAll ..), ev_encAll]; rfl

theorem label_salt (salt family tweak) :
    (label P salt family tweak).extractLsb' 24 P.saltBits = salt.extractLsb' 24 P.saltBits := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  unfold label Params.saltBits at *
  split at hi <;> rename_i h <;>
    simp only [h, ite_true, Bool.false_eq_true, ite_false, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;>
    simp [hi, show ¬24 + i < 24 by omega]

theorem label_inj {salt family family' tweak tweak'} (h : tweak < 2 ^ 24) (h' : tweak' < 2 ^ 24)
    (e : label P salt family tweak = label P salt family' tweak') : family = family' ∧ tweak = tweak' := by
  have e1 := congrArg (·.getLsbD (24 + P.saltBits)) e
  have e2 := congrArg (fun x : Block => x.toNat % 2 ^ 24) e
  have key {n} (a : BitVec n) (t : Nat) (ht : t < 2 ^ 24) : (a ++ BitVec.ofNat 24 t).toNat % 2 ^ 24 = t := by
    rw [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.shiftLeft_eq, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt ht]
    omega
  unfold label Params.saltBits at *
  split at e <;> rename_i hc <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at e1 e2
  · exact ⟨by simp only [BitVec.getLsbD_append] at e1; simpa using e1, (key _ _ h).symm.trans (e2.trans (key _ _ h'))⟩
  · exact ⟨by simp only [BitVec.getLsbD_append] at e1; simpa using e1, (key _ _ h).symm.trans (e2.trans (key _ _ h'))⟩

theorem spread_label (family tweak) (x : Block) :
    (do pure (label P (← bits 128) family tweak == x) : Prog Sig.empty Bool).prob ≤ 1 / 2 ^ P.saltBits := by
  rw [prob_eq, bind_eq, expect_bind, expect_bits]
  have h := (Reg.extract (m := 128) 24 P.saltBits (by cases P <;> decide)).ind_eq (x.extractLsb' 24 P.saltBits)
  rw [card_bitVec, Rat.natCast_pow] at h
  refine Rat.le_trans (avg_mono fun salt => ind_mono fun e => ?_) (Ratio.le_of_eq' h)
  rw [← label_salt salt family tweak, beq_iff_eq.1 e]

theorem leafLabels_get (salt v) (b : Nat) (hb : b < 11) : (leafLabels P salt v)[b] =
    label P salt (b < 2) (if b < 2 then 2 * v + b else 2 ^ 16 * ((v - P.leaves) % P.tau) + (b - 2)) := by
  simp only [leafLabels, Vector.getElem_ofFn, Fin.lt_def]
  by_cases h : b < 2 <;> simp [h]

theorem nodeLabels_get (salt v) (b : Nat) (hb : b < 2) : (nodeLabels P salt v)[b] = label P salt true (2 * v + b) := by
  simp [nodeLabels]

theorem small (P : Params) : P.leaves < 2 ^ 15 ∧ P.tau ≤ 18 := by cases P <;> decide

/-- Lists of distinct nodes without a common label. -/
theorem apart_of {nodes : List Nat} (hn : nodes.Nodup) (g : Nat → List Block) (hg : ∀ v ∈ nodes, (g v).Nodup)
    (h : ∀ v ∈ nodes, ∀ v' ∈ nodes, ∀ x ∈ g v, x ∈ g v' → v = v') : Apart (nodes.map g) 1 := by
  refine ⟨by simpa using hg, fun x => ?_⟩
  rw [List.countP_map, List.countP_eq_length_filter]
  have hn := hn.filter ((fun l => decide (x ∈ l)) ∘ g)
  have hm : ∀ v ∈ nodes.filter ((fun l => decide (x ∈ l)) ∘ g), v ∈ nodes ∧ x ∈ g v := by simp
  generalize nodes.filter _ = l at hn hm
  match l with
  | [] | [_] => simp
  | a :: b :: l =>
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have := h a ha.1 b hb.1 x ha.2 hb.2
    simp [this] at hn

/-- The family and tweak of label `b` of node `v`. -/
def tweakOf (P : Params) (v b : Nat) : Bool × Nat :=
  (b < 2, if b < 2 then 2 * v + b else 2 ^ 16 * ((v - P.leaves) % P.tau) + (b - 2))

def labelsAt (P : Params) (salt : Block) (v : Nat) : List Block :=
  (List.range (if v < P.leaves then 2 else 11)).map fun b => label P salt (tweakOf P v b).1 (tweakOf P v b).2

theorem tweak_inj (i : Indices P) {salt v v' b b'} (hv : v ∈ i.paths.inner ++ i.paths.leaves)
    (hv' : v' ∈ i.paths.inner ++ i.paths.leaves) (hb : b < if v < P.leaves then 2 else 11)
    (hb' : b' < if v' < P.leaves then 2 else 11)
    (e : label P salt (tweakOf P v b).1 (tweakOf P v b).2 = label P salt (tweakOf P v' b').1 (tweakOf P v' b').2) :
    v = v' ∧ b = b' := by
  have ⟨s1, s2⟩ := small P
  have range {v} (hv : v ∈ i.paths.inner ++ i.paths.leaves) :
      v < P.leaves ∨ ∃ e < P.tau, v = P.leaves + i.get e * P.tau + e ∧ v < 2 * P.leaves ∧
        (v - P.leaves) % P.tau = e := by
    refine (List.mem_append.1 hv).imp (fun h => (inner_range i h).2) fun h => ?_
    obtain ⟨e, he, h'⟩ := mem_leaves.1 ((mem_paths_leaves i).1 h)
    refine ⟨e, he, h', (leaves_range i h).2, ?_⟩
    rw [show v - P.leaves = i.get e * P.tau + e by omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he]
  have m1 := Nat.mod_lt (v - P.leaves) (tau_pos P)
  have m2 := Nat.mod_lt (v' - P.leaves) (tau_pos P)
  have r := range hv
  have r' := range hv'
  have ⟨e1, e2⟩ := label_inj (by unfold tweakOf; grind) (by unfold tweakOf; grind) e
  simp only [tweakOf, decide_eq_decide] at e1 e2
  by_cases h : b < 2
  · rw [ite_eq_left h, ite_eq_left (e1.1 h)] at e2; have := e1.1 h; omega
  · have h' : ¬b' < 2 := fun a => h (e1.2 a)
    rw [ite_eq_right h, ite_eq_right h'] at e2
    obtain ⟨a, -, ha, -, ha'⟩ := r.resolve_left (by grind)
    obtain ⟨c, -, hc, -, hc'⟩ := r'.resolve_left (by grind)
    have : a = c ∧ b = b' := by grind
    exact ⟨by rw [ha, hc, this.1], this.2⟩

theorem apart_labels (i : Indices P) (salt) :
    Apart (labelsOf (nodeLabels P) salt i.paths.inner ++ labelsOf (leafLabels P) salt i.paths.leaves) 1 := by
  have : labelsOf (nodeLabels P) salt i.paths.inner ++ labelsOf (leafLabels P) salt i.paths.leaves =
      (i.paths.inner ++ i.paths.leaves).map (labelsAt P salt) := by
    rw [List.map_append]
    congr 1 <;> refine List.map_congr_left fun v hv => ?_
    · rw [labelsAt, ite_eq_left (inner_range i hv).2]
      refine List.ext_getElem (by simp) fun b hb _ => ?_
      have : b < 2 := by simpa using hb
      simp [nodeLabels_get, tweakOf, this]
    · rw [labelsAt, ite_eq_right (Nat.not_lt.2 (leaves_range i hv).1)]
      refine List.ext_getElem (by simp) fun b hb _ => ?_
      simp [leafLabels_get, tweakOf]
  rw [this]
  refine apart_of ((shape P i).2.2.2) _ (fun v hv => ?_) fun v hv v' hv' x hx hx' => ?_
  · exact List.pairwise_map.2 (List.nodup_range.imp_of_mem fun ha hb hne e =>
      hne (tweak_inj i hv hv (List.mem_range.1 ha) (List.mem_range.1 hb) e).2)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', hb', e⟩ := List.mem_map.1 hx'
    exact (tweak_inj i hv hv' (List.mem_range.1 hb) (List.mem_range.1 hb') e.symm).1

theorem labelsFit : LabelsFit := fun P H =>
  ⟨fun E k _ _ => encrypts_encAll H E k _, fun E k _ _ => encrypts_encAll H E k _,
    fun v b x => by simpa only [Fin.getElem_fin, nodeLabels_get] using spread_label _ _ x,
    fun v b x => by simpa only [Fin.getElem_fin, leafLabels_get] using spread_label _ _ x, apart_labels⟩

end Selection.Sdith
