import Rep3.Circuit.ForestAes
import Faest.Proof.SufWalk2
import Faest.Proof.CSOwf
/-! The layers compute the tree, the leaves and the witness. -/
namespace Faest.Rep3.Trees
attribute [local irreducible] keyExpansion sboxAffine encrypt
variable {C : Ctx} {W : Wiring C} {v : Bytes} {job : Job} {n : Nat}

theorem aes_inverse : (W.aes v job).inverse = fun c => v (job, c) := by cases job <;> rfl

theorem mem_boxes {c} : (job, c) ∈ (W.layer n).boxes ↔
    job ∈ W.jobs ∧ job.level C.P = n / 10 ∧ c ∈ cells (!(job = .owf && C.P.em)) (W.blocks job) (n % 10) := by
  simp only [Wiring.layer, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.mk.injEq, decide_eq_true_eq]
  exact ⟨by rintro ⟨_, h, _, k, rfl, rfl⟩; exact ⟨h.1, h.2, k⟩, fun h => ⟨_, ⟨h.1, h.2.1⟩, _, h.2.2, rfl, rfl⟩⟩

theorem cells_round {sch blocks r c} (h : c ∈ cells sch blocks r) : c.round = r ∧ ∀ i, c ≠ .given i := by
  rcases mem_cells.1 h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [cell, Cell.round]

theorem eval_other {c : Cell} (h : 10 * job.level C.P + c.round ≠ n) : (W.layer n).eval v (job, c) = v (job, c) := by
  rw [Layer.eval, ite_eq_right]
  · exact ite_eq_right h
  · intro m
    obtain ⟨_, _, k⟩ := mem_boxes.1 m
    have := (cells_round k).1
    omega

theorem eval_given (i) : evalLayers W.layer v n (job, .given i) = v (job, .given i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evalLayers, Layer.eval, ite_eq_right fun m => (cells_round (mem_boxes.1 m).2.2).2 i rfl, ← ih]
    generalize evalLayers W.layer v n = u
    simp only [Wiring.layer, Aes.input, aes_inverse, ite_self]

theorem job_good (hj : job ∈ W.jobs) {S pk}
    (hA : ∀ n, 10 * job.level C.P ≤ n → W.aes (evalLayers W.layer v n) job = ⟨S, pk, fun c => evalLayers W.layer v n (job, c)⟩)
    (hs : pk.isNone = !(job = .owf && C.P.em)) (shape : ∀ y, Aes.Shape ⟨S, pk, y⟩ (W.blocks job)) (hn : 10 * job.level C.P + 10 ≤ n) :
    (W.aes (evalLayers W.layer v n) job).Good (W.blocks job) 10 := by
  have all (d) : Aes.Good ⟨S, pk, fun c => evalLayers W.layer v (10 * job.level C.P + d) (job, c)⟩ (W.blocks job) (min d 10) := by
    induction d with
    | zero => exact ⟨shape _, fun _ _ h => by omega, fun _ h => by omega⟩
    | succ d ih =>
      rw [← Nat.add_assoc, evalLayers]
      by_cases lt : d < 10
      · rw [Nat.min_eq_left (by omega)] at ih ⊢
        refine ih.step lt (fun c h => eval_other (by omega)) fun c h => ?_
        have rd := (cells_round h).1
        rw [Layer.eval, ite_eq_left (mem_boxes.2 ⟨hj, by omega, by rwa [← hs, show (10 * job.level C.P + d) % 10 = d by omega]⟩), ← sbox_affine,
          ← hA _ (by omega)]
        exact congrArg sbox (ite_eq_left (congrArg _ rd))
      · rw [Nat.min_eq_right (by omega)] at ih ⊢
        exact ih.keep fun c h => eval_other (by omega)
  have := all (n - 10 * job.level C.P)
  rwa [Nat.min_eq_right (by omega), show 10 * job.level C.P + (n - 10 * job.level C.P) = n by omega, ← hA _ (by omega)] at this

/-- A parameter set with AES-128. -/
structure Std (C : Ctx) : Prop where
  lam : C.P.lam = 128
  cipher : C.E = aes _
  params : Ctx.ParamsOK C.P

theorem blocks_length (h : job ≠ .owf) : ∀ b ∈ W.blocks job, b.1.length = 16 := by
  have e (iv t m) : ∀ b ∈ prgBlocks iv t m, b.1.length = 16 := fun b hb => by
    obtain ⟨_, _, rfl⟩ := mem_tab.1 hb; exact length_bytesOf _
  cases job <;> simp only [Wiring.blocks]
  · exact absurd rfl h
  · refine List.forall_mem_append.2 ⟨e _ _ _, ?_⟩; split; exact e _ _ _; nofun
  · split; exact List.forall_mem_append.2 ⟨e _ _ _, e _ _ _⟩; exact e _ _ _
  · exact e _ _ _

theorem job_prg (hC : Std C) (hj : job ∈ W.jobs) (ho : job ≠ .owf) {key : C.Key}
    (hA : ∀ n, 10 * job.level C.P ≤ n → W.aes (evalLayers W.layer v n) job = under (evalLayers W.layer v n) job key)
    (hn : 10 * job.level C.P + 10 ≤ n) {iv t m} (sub : prgBlocks iv t m ⊆ W.blocks job) :
    (W.aes (evalLayers W.layer v n) job).prg iv t m = C.prg key iv t m := by
  have len : (bytesOf key).length = 16 := by rw [length_bytesOf, hC.lam]
  have g := job_good hj hA (by simp [ho]) (fun _ => ⟨len, len, fun b hb => ⟨blocks_length ho b hb, nofun⟩⟩) hn
  refine bv_ext fun i hi => ?_
  have k : C.P.lam / 32 = 4 := by rw [hC.lam]
  rw [Aes.prg, getLsbD_bvOfFn, Ctx.prg, Ctx.suf_getLsbD_joinBlocks _ _ hi, hC.cipher, aes_eq_encrypt (.inl hC.lam), getLsbD_ofBytes,
    g.output (sub (mem_tab.2 ⟨i / 128, by omega, rfl⟩)) (by omega) (by omega), hA _ (by omega), k, decide_eq_true hi,
    decide_eq_true (show i % 128 < 128 by omega), show i % 128 % 8 = i % 8 by omega]
  rfl

theorem given_eq (hC : Std C) {key : C.Key} (h : ∀ i, v (job, .given i) = (bytesOf key).getD i 0) :
    givenKey C.P.lam (evalLayers W.layer v n) job = key := by
  rw [givenKey, Enc.tab_eq 0 (length_bytesOf key) fun i _ => (eval_given i).trans (h i), ofBytes_bytesOf (by rw [hC.lam])]

theorem log2_parent {α : Nat} (h : α ≠ 0) : (α + 1).log2 = ((α - 1) / 2 + 1).log2 + 1 := by
  rw [Nat.log2_def, ite_eq_left (by omega), show (α + 1) / 2 = (α - 1) / 2 + 1 by omega]

theorem log2_le_height {α : Nat} (h : α < 2 * C.P.L - 1) : (α + 1).log2 ≤ height C.P := by
  have := Nat.lt_log2_self (n := C.P.L - 1)
  refine Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).2 ?_)
  rw [height, Nat.pow_succ]; omega

section
variable (hC : Std C) (k : C.Key) (root : Nat → C.Key) {j : Nat} (hj : j < W.size)
include hC hj

local notation "V" => evalLayers W.layer (load W.size k root)

theorem node_eq {α} (hα : α < 2 * C.P.L - 1) (hn : 10 * (α + 1).log2 ≤ n) : W.node (V n) j α = (C.fullKeys (W.iv j) (root j)).getD α 0 := by
  induction α using Nat.strongRecOn generalizing n with | _ α ih =>
  rw [Wiring.node]
  by_cases z : α = 0
  · rw [ite_eq_left z, z, Ctx.fullKeys_zero hC.params]
    exact given_eq hC fun i => ite_eq_left hj
  · rw [ite_eq_right z, Ctx.fullKeys_child _ _ (by omega) hα, Ctx.childKey]
    refine congrArg _ (job_prg (W := W) (job := .node j ((α - 1) / 2)) hC ?_ nofun
      (fun n h => congrArg (under _ _) (ih _ (by omega) (by omega) h)) ?_ (List.subset_append_left ..))
    · exact .tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_left _ (mem_tab.2 ⟨_, by omega, rfl⟩)⟩)
    · rw [log2_parent z] at hn; rw [Job.level]; omega

theorem uhi_eq (hn : 10 ≤ n) : W.uhi (V n) j = C.prg (root j) (W.iv j) (2 ^ 31 - 1) _ := by
  have := Params.L_ge hC.params
  have := hC.params.tau_ge
  refine job_prg (job := .node j 0) hC ?_ nofun
    (fun n h => congrArg (under _ _) ((node_eq hC k root hj (by omega) h).trans (Ctx.fullKeys_zero hC.params ..))) hn ?_
  · exact .tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_left _ (mem_tab.2 ⟨_, by omega, rfl⟩)⟩)
  · rw [Wiring.blocks, ite_eq_left rfl]; exact List.subset_append_right ..

variable {i l : Nat} (hi : i < C.P.tau) (hl : l < C.P.N i)
include hi hl

theorem leaf_prg (hn : 10 * height C.P + 10 ≤ n) {t m} (sub : prgBlocks (W.iv j) t m ⊆ W.blocks (.leaf j i l)) :
    (W.aes (V n) (.leaf j i l)).prg (W.iv j) t m = C.prg ((C.fullKeys (W.iv j) (root j)).getD (C.P.pos i l) 0) (W.iv j) t m := by
  have lt := Params.pos_lt hC.params hi hl
  have := log2_le_height lt
  refine job_prg (job := .leaf j i l) hC ?_ nofun (fun n h => congrArg (under _ _) (node_eq hC k root hj lt (by rw [Job.level] at h; omega))) hn sub
  exact .tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_right _
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_left _ (mem_tab.2 ⟨_, hl, rfl⟩)⟩)⟩)

theorem leaf_eq (uh) (hn : 10 * (height C.P + if C.P.em then 1 else 2) ≤ n) :
    W.commitment (V n) uh j i l = (C.leafAt uh (W.iv j) (C.fullKeys (W.iv j) (root j)) i l).2 ∧
    W.stream (V n) j i l = C.stream (W.iv j) i (C.leafAt uh (W.iv j) (C.fullKeys (W.iv j) (root j)) i l).1 := by
  by_cases em : C.P.em = true
  · simp only [Wiring.commitment, Wiring.stream, Ctx.leafAt, Ctx.leafCommit, Ctx.stream, ite_eq_left em] at hn ⊢
    exact ⟨leaf_prg hC k root hj hi hl (by omega) (by rw [Wiring.blocks, ite_eq_left em]; exact List.subset_append_left ..),
      leaf_prg hC k root hj hi hl (by omega) (by rw [Wiring.blocks, ite_eq_left em]; exact List.subset_append_right ..)⟩
  · simp only [Wiring.commitment, Wiring.stream, Ctx.leafAt, Ctx.leafCommit, Ctx.stream, ite_eq_right em] at hn ⊢
    have e {n} (hn : 10 * height C.P + 10 ≤ n) : W.drawn (V n) j i l (4 * C.P.lam) = _ :=
      leaf_prg hC k root hj hi hl hn (by rw [Wiring.blocks, ite_eq_right em]; exact List.Subset.refl _)
    refine ⟨by rw [e (by omega)], job_prg (job := .seed j i l) hC ?_ nofun (fun n h => by rw [Wiring.aes, e (by rw [Job.level] at h; omega)])
      (by rw [Job.level]; omega) (List.Subset.refl _)⟩
    exact .tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_right _
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ (by rw [ite_eq_right em]; exact mem_tab.2 ⟨_, hl, rfl⟩)⟩)⟩)
end

/-! ## The one-way function -/

theorem owf_bytes {A : Aes} {x : List B8} {em : Bool} (g : A.Good [(x, 16)] 10) (hp : A.publicKey = if em then some x else none) :
    (tab 16 fun p => A.output x p + if em then A.secret.getD p 0 else 0) = OWF.eval ⟨128, em⟩ x A.secret ∧
    A.secret ++ (if em then [] else (List.range 10).flatMap fun r => tab 4 fun i => A.keyByte (16 * (r + 1) + i)) ++
      ((List.range 4).flatMap fun r => tab 16 fun p => A.sub (2 * r + 1) (shifted p) x) = OWF.extend ⟨128, em⟩ x A.secret := by
  have nums : let p : OWF := ⟨128, em⟩; p.Nk = 4 ∧ p.Nst = 4 ∧ p.R = 10 ∧ p.beta = 1 ∧ p.step = 4 := by cases em <;> decide
  have len : (encrypt 4 10 A.kbar (A.plain x)).length = 16 := by
    rw [encrypt, addBytes_len, subShift_length, length_roundKey g.kbar (Nat.le_refl _)]; rfl
  have tr : ((List.range 4).flatMap fun r => tab 16 fun p => A.sub (2 * r + 1) (shifted p) x) = OWF.trace ⟨128, em⟩ A.kbar (A.plain x) := by
    simp only [OWF.trace, nums, List.flatMap_def]
    exact congrArg _ (tab_congr (n := 4) fun r hr => g.trace (.head _) (by omega))
  have one (f : Nat → List B8) : (tab 1 f).flatten = f 0 := by simp [tab]
  have sl := g.secret
  rw [tr, OWF.eval_eq (p := ⟨128, em⟩) (.inl rfl) ((g.block _ (.head _)).1.trans (by cases em <;> rfl)) (by dsimp only; omega)]
  cases em
  · have e1 : keyExpansion 4 4 10 A.secret = A.kbar := by rw [Aes.kbar, hp]; rfl
    have e2 : OWF.block x 0 = A.plain x := by rw [Aes.plain, hp]; rfl
    simp only [OWF.extend, OWF.expand, nums, one, e1, e2, Bool.false_eq_true, ite_false, GF.add_zero]
    refine ⟨Enc.tab_eq 0 len fun p lt => g.output (.head _) lt lt, ?_⟩
    rw [show A.kbar.take (4 * 4) = A.secret from e1 ▸ (expansion sl).2.1, List.flatMap_def]
    refine congrArg (_ ++ List.flatten · ++ _) (tab_congr (n := 10) fun r hr => ?_)
    rw [word_eq _ _ (by rw [g.kbar]; omega), tab_congr fun i hi => g.keyByte (n := 16 * (r + 1) + i) (Nat.le_refl _) (by omega),
      show 4 * (4 + 4 * r) = 16 * (r + 1) by omega]
    rfl
  · have e1 : keyExpansion 4 4 10 x = A.kbar := by rw [Aes.kbar, hp]; rfl
    have e2 : A.plain x = A.secret := by rw [Aes.plain, hp]; rfl
    rw [e2] at len
    simp only [OWF.extend, OWF.expand, nums, e1, e2, ite_true, List.append_nil, and_true]
    refine Enc.tab_eq 0 (by rw [addBytes_len]; omega) fun p lt => ?_
    rw [g.output (.head _) lt lt, getD_addBytes (by omega) (by omega), e2]

theorem owf_eq (hC : Std C) (hx : C.P.nx = 128) (size) (k : C.Key) (root) (hn : 10 ≤ n) :
    W.image (evalLayers W.layer (load size k root) n) = ofBytes _ (OWF.eval ⟨128, C.P.em⟩ (bytesOf W.x) (bytesOf k)) ∧
    W.witness (evalLayers W.layer (load size k root) n) = ofBytes _ (OWF.extend ⟨128, C.P.em⟩ (bytesOf W.x) (bytesOf k)) := by
  have len : (bytesOf k).length = 16 := by rw [length_bytesOf, hC.lam]
  have lx : (bytesOf W.x).length = 16 := by rw [length_bytesOf, hx]
  have hA (n) : W.aes (evalLayers W.layer (load size k root) n) .owf =
      ⟨bytesOf k, if C.P.em then some (bytesOf W.x) else none, fun c => evalLayers W.layer (load size k root) n (.owf, c)⟩ := by
    simp only [Wiring.aes, under]; rw [given_eq (key := k) hC fun _ => rfl]
  have g := job_good (.head _) (fun n _ => hA n) (by cases C.P.em <;> rfl)
    (fun _ => ⟨len, by cases C.P.em <;> assumption, fun b hb => by
      cases List.mem_singleton.1 hb; exact ⟨lx, by cases C.P.em <;> simp⟩⟩) hn
  have := owf_bytes (em := C.P.em) g rfl
  rw [← show _ = bytesOf k from congrArg Aes.secret (hA n), ← this.1, ← this.2]
  exact ⟨rfl, rfl⟩

end Faest.Rep3.Trees
