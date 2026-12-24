import GyreHelped.Engine.Witness.Paths
import GyreHelped.Engine.Witness.Forms
import GyreHelped.Engine.Proof.Deal.Maps
/-! # Controls for the check: its joining, its folds and its last opening

Each of the first four controls removes one part of the check and keeps the others. On zero tapes one false result then passes on
true lists at all coins off the nodes, so no sets of bad coins within the check's budget give soundness (`Paths.SoundOf`). Their twin
is `Paths.batch_sound`.

* **No test of `f(ρ) g(ρ) = H(ρ)`** (`no_lane_test`).
* **The test on the sum of the lanes** (`summed_lanes`): errors `1` and `-1` in two lanes cancel.
* **One weight for all shows** (`equal_weights`): errors `1` and `-1` in two shows cancel.
* **`H(K)` kept like the other nodes** (`free_node`), for a batch of one product: the fold, written anew with 16 more masks and covers than
  the check deals, no longer reads the claim.
* **A fold's coin known before its kept values** (`coin_first`): on the check itself and zero tapes, for all coins off the nodes some
  lanes of the kept values let any lanes of the show pass on true lists. A coin that comes later, or that hashes these lanes, is not
  known first.
* **A coin known before the values that it combines** (`relation_after_coin`): seventeen errors, not all zero, cancel at any given
  coin. The twin is `Check.combination`.
* **A coin on one of the nodes 1 to `K`** (`node_shows`): the opened `f(ρ)` is a chunk of the data, whatever the random chunk is. Off the
  nodes 0 to `K` the random chunk gives it any value (`off_node_masks`).
* **No random chunk, no mask** (`no_chunk_shows`, `no_mask_shows`): the last opening of a fold of one chunk, and a combination of one
  value, fix the data.
* **No count on a round's lanes** (`short_reply`): an empty reply leaves the show out of the check, which then passes on true answers.
* **No degree test** (`no_degree_test`): on zero tapes, the helpers pass with any points of a sharing that no show reads. With the test,
  points that do not fit pass for at most `n` coins (`degree_bound`).
* **No check** (`unchecked_any`): the rounds alone end with any lanes. -/
noncomputable section
namespace GyreHelped.Engine.Witness.Folds
open Classical Finset Function Common Polynomial OwnPoint Paths
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false

/-! ## Zero tapes -/

section Zero
variable {S : Type} [AddCommGroup S] [Module Fq S]
theorem act_zero (r : Ext Fq) : r.act (0 : Ext S) = 0 := by funext k; simp [Ext.act]
theorem interp_zero {lo n : ℕ} {v : ℕ → Ext S} (h : ∀ c, v c = 0) (r : Ext Fq) : interp lo n v r = 0 := by
  simp [interp, h, act_zero]
theorem chunk_zero (K len c p : ℕ) : chunk K len (0 : ℕ → Ext S) 0 c p = 0 := by simp [chunk]
theorem read_zero (i : ℕ) : Ext.read (0 : ℕ → S) i = 0 := rfl
theorem scale_zero' (r : Ext Fq) : r.scale (0 : S) = 0 := by funext k; simp [Ext.scale]
theorem of_zero : Ext.of (0 : S) = 0 := by funext k; simp [Ext.of]
theorem getD_zero (i : ℕ) : [(0 : Ext S)].getD i 0 = 0 := by cases i <;> simp
theorem getD_replicate {A : Type} [Zero A] (n i : ℕ) : (List.replicate n (0 : A)).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
/-- On a zero tape and zero lanes of the kept values, `H(ρ)` is the weight of node 1 times the claim's right side. -/
theorem interp_nodeVals (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (i : ℕ) (z : Ext S) (ρ : Ext Fq) :
    interp 0 3 (nodeVals g pub 0 i z (List.replicate 32 0)) ρ = (nodeWeight 0 3 1 ρ).act z := by
  have h : ∀ c, c ≠ 1 → nodeVals g pub 0 i z (List.replicate 32 0) c = 0 := fun c hc => by
    funext k; simp only [nodeVals, if_neg hc, kept, getD_replicate]; simp
  rw [interp, sum_eq_single 1 (fun c _ hc => by rw [h c hc, act_zero]) (by simp)]
  simp [nodeVals]
end Zero

variable {κ : ℕ}
/-- Zeros for a coin's list. -/
abbrev zs (κ : ℕ) : List Fq[X] := List.replicate (coinShares κ) 0
theorem lanes_zs (g : Geometry) (i : ℕ) : LanesOf (coinList g (0 : ℕ → Fin g.κ → Fq) i) (zs g.κ) := by
  refine ⟨by simp [coinList], fun j hj s => ?_⟩
  rw [getD_replicate, List.getD_eq_getElem _ _ hj]
  simp [coinList]

/-- In the clear on zero tapes, a round of shows whose left factors are zero passes on true lists, if the test of the last
opening accepts `f(ρ) = 0` beside the value of `H(ρ)`. -/
theorem passes_zero (g : Geometry) (hκ : g.κ ≤ q) {w : Ext Fq → ℕ → Ext Fq} {test : List Fq[X] → Prop} {n nC m : ℕ} {α : Type}
    {v : List (Show (Fin g.κ → Fq))} {r : List (Fin g.κ → Fq) → α} {os fs : List (Fin g.κ → Fq)} {γ ρ : Ext Fq} (δ : Ext Fq)
    (hn : n + nC ≤ 2 ^ 24) (hl : os.length = v.length) (hv : n + v.length ≤ 2 ^ 24)
    (hm : ((v.zip os).map (·.1.pairs.length)).sum = m) (hm1 : m ≤ 1) (hρ : ¬ IsNode 0 3 ρ) (hfs : fs.length = 32)
    (hU : joinU g w γ (v.zip os) = 0)
    (ht : ∀ qs, (∀ s, laneExt qs 0 s = 0 ∧ laneExt qs 32 s = (interp 0 3 (nodeVals g LinearMap.id 0 (coinShares g.κ + 32)
      (joinZ g LinearMap.id w γ (v.zip os)) fs) ρ).lane s) → test qs) :
    ∃ qs, Goes LanesOf (batchBy g LinearMap.id w test n nC 0 0 (.ask v fun o => .ret (r o)))
      (toLast os (zs g.κ) γ fs (zs g.κ) ρ δ ++ [.listed qs, .echoed]) (r os) := by
  refine ⟨_, goes_through hn hl hv hm hm1 hρ hfs (by simp) (by simp) (lanes_zs g _) (lanes_zs g _)
    (goes_lastWith (by simp [lanePolys, lastList]) (lanesOf_lanePolys hκ _) (ht _ fun s => ?_) goes_pass)⟩
  obtain ⟨h1, -, h3⟩ := lastOpen_lane (lanesOf_lanePolys hκ _) s
  refine ⟨h1.trans ?_, h3⟩
  rw [hU, read_zero, interp_zero fun c => chunk_zero _ _ _ _]; rfl

theorem joinU_one (g : Geometry) (w : Ext Fq → ℕ → Ext Fq) (γ : Ext Fq) (o : Fin g.κ → Fq) :
    joinU g w γ ([(⟨[(0, 0)], 0⟩ : Show (Fin g.κ → Fq))].zip [o]) = 0 := by
  funext i; simp [joinU, scale_zero', getD_zero]
theorem joinZ_one (g : Geometry) (w : Ext Fq → ℕ → Ext Fq) (γ : Ext Fq) (o : Fin g.κ → Fq) :
    joinZ g LinearMap.id w γ ([(⟨[(0, 0)], 0⟩ : Show (Fin g.κ → Fq))].zip [o]) = (w γ 0).scale o := by simp [joinZ]
theorem mul_zero_left (x : Ext Fq) : (0 : Ext Fq).mul x = 0 := Ext.ev_injective (by simp)
/-- The same for the one show `x y + l` on zero tapes, answered by the lanes `o`. -/
theorem passes_one (g : Geometry) (hκ : g.κ ≤ q) {test : List Fq[X] → Prop} {o : Fin g.κ → Fq} {fs : List (Fin g.κ → Fq)}
    {γ ρ : Ext Fq} (δ : Ext Fq) (hρ : ¬ IsNode 0 3 ρ) (hfs : fs.length = 32)
    (ht : ∀ qs, (∀ s, laneExt qs 0 s = 0 ∧ laneExt qs 32 s = (interp 0 3 (nodeVals g LinearMap.id 0 (coinShares g.κ + 32)
      ((powers γ 0).scale o) fs) ρ).lane s) → test qs) :
    ∃ qs, Goes LanesOf (batchBy g LinearMap.id powers test 3 1 0 0 (oneShow 0))
      (toLast [o] (zs g.κ) γ fs (zs g.κ) ρ δ ++ [.listed qs, .echoed]) [o] :=
  passes_zero g hκ (v := [⟨[(0, 0)], 0⟩]) (r := id) (m := 1) δ (by norm_num) rfl (by norm_num) rfl le_rfl hρ hfs
    (joinU_one _ _ γ _) fun qs hq => ht qs (by rwa [joinZ_one] at hq)

/-! ## The test of the last opening -/

/-- **No test in the lanes.** -/
theorem no_lane_test : ¬ SoundOf fun g n nC τ τ' _ c => batchBy g LinearMap.id powers (fun _ => True) n nC τ τ' c :=
  not_sound_of ⟨1, 0, 1⟩ 3 1 0 0 (oneShow 0) (a := [1]) (by simp [oneShow, Circ.run, Show.value]) [1] (List.replicate 32 0) _ _
    (by simp) fun _ _ δ hρ => passes_one ⟨1, 0, 1⟩ (by norm_num [q]) δ hρ (by simp) fun _ _ => trivial

/-- The test on the sum of all lanes. -/
def sumTest (κ : ℕ) (ps : List Fq[X]) : Prop :=
  ∑ s : Fin κ, (laneExt ps 0 s).mul (laneExt ps 16 s) = ∑ s : Fin κ, laneExt ps 32 s
theorem opposite_lanes (a r : Ext Fq) : ∑ s : Fin 2, (a.act (r.scale (![1, -1] : Fin 2 → Fq))).lane s = 0 :=
  Ext.ev_injective (by simp [Fin.sum_univ_two])
/-- **The test on the sum of the lanes.** -/
theorem summed_lanes : ¬ SoundOf fun g n nC τ τ' _ c => batchBy g LinearMap.id powers (sumTest g.κ) n nC τ τ' c := by
  refine not_sound_of ⟨5, 1, 2⟩ 3 1 0 0 (oneShow 0) (a := [![1, -1]]) (fun h => ?_) [![1, -1]] (List.replicate 32 0) _ _
    (by simp) fun γ ρ δ hρ => passes_one ⟨5, 1, 2⟩ (by norm_num [q]) δ hρ (by simp) fun qs hq => ?_
  · have := congrArg (fun l => l.getD 0 0 (0 : Fin 2)) h
    simp [oneShow, Circ.run, Show.value] at this
  · rw [interp_nodeVals] at hq
    unfold sumTest
    rw [sum_congr rfl fun s _ => by rw [(hq s).1, mul_zero_left], sum_congr rfl fun s _ => (hq s).2, sum_const_zero]
    exact (opposite_lanes _ _).symm

/-! ## The joining -/

/-- Two shows on zeros, with their lanes as the result. -/
def twoShows : Circ 1 (Fin 1 → Fq) (List (Fin 1 → Fq)) := .ask [⟨[(0, 0)], 0⟩, ⟨[], 0⟩] .ret
/-- **One weight for all shows.** -/
theorem equal_weights : ¬ SoundOf fun g n nC τ τ' _ c => batchBy g LinearMap.id (fun γ _ => γ) (laneTest g.κ) n nC τ τ' c := by
  refine not_sound_of ⟨1, 0, 1⟩ 3 2 0 0 twoShows (a := [1, -1]) (by simp [twoShows, Circ.run, Show.value]) [1, -1]
    (List.replicate 32 0) _ _ (by simp) fun γ ρ δ hρ => passes_zero ⟨1, 0, 1⟩ (by norm_num [q]) (r := id) (m := 1) δ (by norm_num)
      rfl (by norm_num) rfl le_rfl hρ (by simp) ?_ fun qs hq s => ?_
  · funext i; simp [joinU, scale_zero', getD_zero]
  · have hz : joinZ ⟨1, 0, 1⟩ LinearMap.id (fun γ _ => γ) γ
        ([(⟨[(0, 0)], 0⟩ : Show (Fin 1 → Fq)), ⟨[], 0⟩].zip [1, -1]) = 0 := by
      funext k; simp [joinZ, Ext.scale]
    rw [(hq s).1, (hq s).2, mul_zero_left, interp_nodeVals, hz, act_zero]; rfl

/-- **A coin known first.** For every coin there are seventeen values, not all zero, whose combination at that coin is zero. -/
theorem relation_after_coin (δ : Ext Fq) : ∃ e : ℕ → Fq, (∃ u < 17, e u ≠ 0) ∧ combine 0 e 17 δ = 0 := by
  have hdep : ¬ LinearIndependent Fq fun u : Fin 17 => δ.pow (u + 1) := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, u, hu⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨fun u => if h : u < 17 then c ⟨u, h⟩ else 0, ⟨u, u.2, by simpa using hu⟩, ?_⟩
  rw [combine, zero_add, Finset.sum_range, ← hc]
  refine sum_congr rfl fun u _ => funext fun k => ?_
  simp [Ext.scale, mul_comm]

/-! ## The folds -/

section Free
variable {S α : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- A last fold of one chunk that keeps `H` at all three nodes, node 1 among them, and so does not read the claim's right side. -/
def foldFree (τ' : ℕ → S) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (k : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) :
    Plan g.κ S α :=
  let at' (w : ℕ → Ext S) (mask : Ext S) (x : Ext Fq) : Ext S := interp 0 2 (fun c => chunk 1 len w mask c 0) x
  .show (([0, 1, 2] : List ℕ).flatMap fun (c : ℕ) => List.ofFn fun kk : Fin 16 =>
      prodShow [(at' u a (.of ((c : ℕ) : Fq)), at' v b (.of ((c : ℕ) : Fq)))] (τ' (i + 16 * c + kk)) kk) fun o =>
    .echo <| coinPlan g τ' (i + 48) (.coin 1) fun r => if IsNode 0 3 r then .stop else
      k (i + 48 + coinShares g.κ) (at' u a r) (at' v b r)
        (interp 0 3 (fun c kk => kept pub (τ' (i + 16 * c + kk)) (o.getD (16 * c + kk) 0)) r)
/-- The batch, with that fold when the program has at most one product. -/
def batchFree (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) : Plan g.κ S α :=
  batchWith g n nC (fun a => checkWith g pub powers (fun len u v z =>
    let last (i : ℕ) (F G H : Ext S) := lastWith g (laneTest g.κ) n τ τ' i F G H (.pass a)
    let i := coinShares g.κ
    if len ≤ 1 then foldFree g pub τ' (Ext.read τ' i) (Ext.read τ' (i + 16)) (i + 32) len u v last
    else folds g pub τ' last 0 i len u v z) n τ') c
end Free

theorem goes_foldFree {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S}
    {ok : List (S × ℕ) → List Fq[X] → Prop} {V : List (Input g.κ)} {a : α} {i : ℕ} {v : ℕ → Ext S}
    {k : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} {ρ : Ext Fq} {ps : List Fq[X]} (hρ : ¬ IsNode 0 3 ρ)
    (hl : ps.length = coinShares g.κ) (hok : ok (coinList g 0 (i + 48)) ps)
    (h : Goes ok (k (i + 48 + coinShares g.κ) 0 (interp 0 2 (fun c => chunk 1 1 v 0 c 0) ρ) 0) V a) :
    Goes ok (foldFree g pub 0 0 0 i 1 0 v k) (.shown (List.replicate 48 0) :: .echoed :: .listed ps :: .coin ρ :: V) a := by
  unfold foldFree
  dsimp only
  refine goes_show (by simp) (goes_echo (goes_list (by simpa using hl) hok (goes_coin ?_)))
  rw [if_neg hρ, interp_zero (v := fun c => chunk 1 1 0 0 c 0) fun c => chunk_zero _ _ _ _,
    interp_zero (lo := 0) (n := 3) fun c => funext fun kk => by simp only [kept, getD_replicate]; simp]
  exact h

/-- **`H(K)` kept like the other nodes.** -/
theorem free_node : ¬ SoundOf fun g n nC τ τ' _ c => batchFree g LinearMap.id n nC τ τ' c := by
  have hκ : (⟨1, 0, 1⟩ : Geometry).κ ≤ q := by norm_num [q]
  refine not_sound_of ⟨1, 0, 1⟩ 3 1 0 0 (oneShow 0) (a := [1]) (by simp [oneShow, Circ.run, Show.value]) [1]
    (List.replicate 48 0) (zs 1) (zs 1) (by simp) fun γ ρ δ hρ => ?_
  have key : ∀ i G, ∃ qs, Goes LanesOf (lastWith ⟨1, 0, 1⟩ (laneTest 1) 3 (0 : ℕ → Fin 1 → Fq) 0 i 0 G 0 (.pass [1]))
      [.echoed, .coin δ, .listed qs, .echoed] ([1] : List (Fin 1 → Fq)) := fun i G => by
    refine ⟨_, goes_lastWith (by simp [lanePolys, lastList]) (lanesOf_lanePolys hκ _) (fun s => ?_) goes_pass⟩
    obtain ⟨h1, -, h3⟩ := lastOpen_lane (lanesOf_lanePolys hκ _) s
    erw [h1, h3]
    exact mul_zero_left _
  refine Exists.imp (fun qs h => ?_) (key (coinShares 1 + 32 + 48 + coinShares 1)
    (interp 0 2 (fun c => chunk 1 1 (joinV ⟨1, 0, 1⟩ ([⟨[(0, 0)], 0⟩].zip [1])) 0 c 0) ρ))
  refine goes_one (v := [⟨[(0, 0)], 0⟩]) (r := id) (by norm_num) rfl
    (goes_checkWith (m := 1) rfl (by norm_num) (by norm_num) (by simp) (lanes_zs _ _) ?_)
  dsimp only
  rw [if_pos le_rfl, joinU_one, read_zero, read_zero]
  exact goes_foldFree hρ (by simp) (lanes_zs ⟨1, 0, 1⟩ _) h

/-- Off the nodes, each Lagrange weight is nonzero. -/
theorem weight_ne_zero {lo n j : ℕ} (hn : lo + n ≤ q) (hj : j ∈ Ico lo (lo + n)) {ρ : Ext Fq} (hρ : ¬ IsNode lo n ρ) :
    (nodeWeight lo n j ρ).ev ≠ 0 := by
  rw [ev_weight]
  refine prod_ne_zero_iff.2 fun i hi => mul_ne_zero (inv_ne_zero (sub_ne_zero.2 fun e => ?_)) (sub_ne_zero.2 fun e => ?_)
  · simp only [mem_erase, mem_Ico] at hi hj
    exact hi.1 (cast_F16_inj (by omega) (by omega) e).symm
  · exact hρ ⟨i, mem_of_mem_erase hi, Ext.ev_injective (by rw [e, Ext.ev_of_nat])⟩

/-- **A fold's coin known first.** On zero tapes, where the show's true lanes are zero, any lanes `o` pass on true lists at any given
coins off the nodes, for lanes `fs` of the fold's kept values that are chosen from the coins. -/
theorem coin_first (g : Geometry) (hκ : g.κ ≤ q) (o : Fin g.κ → Fq) (γ δ : Ext Fq) {ρ : Ext Fq} (hρ : ¬ IsNode 0 3 ρ) :
    ∃ fs qs, Goes LanesOf (small g LinearMap.id 0 0) (toLast [o] (zs g.κ) γ fs (zs g.κ) ρ δ ++ [.listed qs, .echoed]) [o] := by
  have h0 := weight_ne_zero (lo := 0) (n := 3) (j := 0) (by norm_num [q]) (by simp) hρ
  let z : Ext (Fin g.κ → Fq) := (powers γ 0).scale o
  let e (s : Fin g.κ) : Ext Fq := toF16.symm (-((nodeWeight 0 3 1 ρ).ev * (z.lane s).ev) / (nodeWeight 0 3 0 ρ).ev)
  let E : Ext (Fin g.κ → Fq) := fun kk s => e s kk
  rw [small, batch_eq]
  refine ⟨List.ofFn E ++ List.replicate 16 0, passes_one g hκ δ hρ (by simp) fun qs hq s => ?_⟩
  have n0 : ∀ i, nodeVals g LinearMap.id 0 i z (List.ofFn E ++ List.replicate 16 0) 0 = E := fun i => funext fun kk => by
    simp only [nodeVals, kept, List.getD_eq_getElem?_getD]
    rw [if_neg (by omega), List.getElem?_append_left (by simp), List.getElem?_ofFn]
    simp
  have n2 : ∀ i, nodeVals g LinearMap.id 0 i z (List.ofFn E ++ List.replicate 16 0) 2 = 0 := fun i => funext fun kk => by
    simp only [nodeVals, kept, List.getD_eq_getElem?_getD]
    rw [if_neg (by omega), List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD, getD_replicate]
    simp
  have he : (E.lane s).ev = -((nodeWeight 0 3 1 ρ).ev * (z.lane s).ev) / (nodeWeight 0 3 0 ρ).ev := toF16.apply_symm_apply _
  rw [(hq s).1, (hq s).2, mul_zero_left]
  refine Ext.ev_injective ?_
  rw [interp, show Ico 0 (0 + 3) = {0, 1, 2} by decide, sum_insert (by decide), sum_pair (by decide), n0, n2, act_zero]
  simp only [nodeVals, if_true, add_zero, Ext.lane_add, Ext.lane_act, Ext.ev_add, Ext.ev_act, Ext.ev_zero, he]
  field_simp
  ring

/-- **A coin on a node.** At a node `c` from 1 to `K` the last fold's `f(ρ)` is entry `c - 1` of the data, whatever the random chunk `a` is. -/
theorem node_shows {K len c : ℕ} (hK : K ≤ 16) (h1 : 1 ≤ c) (h2 : c ≤ K) (hlen : c ≤ len) (u : ℕ → Ext Fq) (a : Ext Fq) :
    interp 0 (K + 1) (fun c => chunk K len u a c 0) (.of (c : Fq)) = u (c - 1) := by
  rw [interp_node (by norm_num [q]; omega) (by simp; omega), chunk, if_neg (by omega), if_pos (by omega), zero_mul, zero_add]
/-- **The twin.** Off the nodes 0 to `K`, the random chunk gives `f(ρ)` any value. -/
theorem off_node_masks {K len : ℕ} (hK' : K ≤ 16) (u : ℕ → Ext Fq) {ρ : Ext Fq} (hρ : ¬ IsNode 0 (K + 1) ρ) (y : Ext Fq) :
    ∃ a, interp 0 (K + 1) (fun c => chunk K len u a c 0) ρ = y := by
  have h0 := weight_ne_zero (lo := 0) (n := K + 1) (j := 0) (by norm_num [q]; omega) (by simp) hρ
  let rest := ∑ j ∈ Ico 1 (0 + (K + 1)), (nodeWeight 0 (K + 1) j ρ).act (chunk K len u 0 j 0)
  refine ⟨toF16.symm ((y.ev - rest.ev) / (nodeWeight 0 (K + 1) 0 ρ).ev), Ext.ev_injective ?_⟩
  generalize ha : toF16.symm ((y.ev - rest.ev) / (nodeWeight 0 (K + 1) 0 ρ).ev) = a
  have hev : a.ev = (y.ev - rest.ev) / (nodeWeight 0 (K + 1) 0 ρ).ev := ha ▸ toF16.apply_symm_apply _
  have hr : ∑ j ∈ Ico (0 + 1) (0 + (K + 1)), (nodeWeight 0 (K + 1) j ρ).act (chunk K len u a j 0) = rest :=
    sum_congr rfl fun j hj => by
      have : j ≠ 0 := by simp at hj; omega
      simp only [chunk, if_neg this]
  rw [interp, sum_eq_sum_Ico_succ_bot (by omega), hr, Ext.ev_add, Ext.ev_act, show chunk K len u a 0 0 = a from rfl, hev]
  field_simp
  ring

/-- **No random chunk.** With zero in its place, the value of `f` at a coin off the nodes fixes the data of a fold of one chunk. -/
theorem no_chunk_shows {ρ : Ext Fq} (hρ : ¬ IsNode 0 2 ρ) {u u' : ℕ → Ext Fq}
    (h : interp 0 2 (fun c => chunk 1 1 u 0 c 0) ρ = interp 0 2 (fun c => chunk 1 1 u' 0 c 0) ρ) : u 0 = u' 0 := by
  have h1 := weight_ne_zero (lo := 0) (n := 2) (j := 1) (by norm_num [q]) (by simp) hρ
  have f : ∀ w : ℕ → Ext Fq, (interp 0 2 (fun c => chunk 1 1 w 0 c 0) ρ).ev = (nodeWeight 0 2 1 ρ).ev * (w 0).ev := fun w => by
    rw [interp, show Ico 0 (0 + 2) = {0, 1} by decide, sum_pair (by decide)]
    simp [chunk]
  have e := congrArg Ext.ev h
  rw [f, f] at e
  exact Ext.ev_injective (mul_left_cancel₀ h1 e)
/-- **No mask.** With zero in its place, the combination of one value at a nonzero coin fixes the value. -/
theorem no_mask_shows {δ : Ext Fq} (hδ : δ ≠ 0) {y y' : Fq} (h : combine 0 (fun _ => y) 1 δ = combine 0 (fun _ => y') 1 δ) :
    y = y' := by
  have e := congrArg Ext.ev h
  simp only [combine, zero_add, range_one, sum_singleton, Ext.ev_scale, Ext.ev_pow, pow_one] at e
  exact (algebraMap Fq F16).injective (mul_left_cancel₀ (Ext.ev_ne_zero hδ) e)

/-! ## The count of a round's lanes -/

/-- One show of `x y + l`, with the lanes read at its place as the result. -/
def firstLanes (τ : ℕ → Fin κ → Fq) : Circ κ (Fin κ → Fq) (Fin κ → Fq) := .ask [⟨[(τ 0, τ 1)], τ 2⟩] fun o => .ret (o.getD 0 0)
/-- **No count on a round's lanes.** The true result is `x y + l`. A helper that went on after an empty reply would read zero, and true
answers to the check never stop it and reach the pass with that result. The plan stops on the empty reply. -/
theorem short_reply (g : Geometry) (τ τ' : ℕ → Fin g.κ → Fq) : (firstLanes τ).run.2 = τ 0 * τ 1 + τ 2 ∧
    ∃ v k, (batch g LinearMap.id 3 1 τ τ' (firstLanes τ)).run [.dealt, .taken] = .show v k ∧ Live (· = 0) (k []) ∧
      (Plan.show v k).after (.shown []) = .stop := by
  refine ⟨by simp [firstLanes, Circ.run, Show.value], [⟨[(τ 0, τ 1)], τ 2⟩],
    fun o => check g LinearMap.id 3 τ τ' ([] ++ [⟨[(τ 0, τ 1)], τ 2⟩].zip o) (.pass (o.getD 0 0)), ?_, ?_, by simp⟩
  · unfold batch
    rw [if_neg (by norm_num)]
    rfl
  · exact live_check g 3 τ τ' [] _ _ (live_pass rfl) (by simp) (by norm_num) (by simp)

/-- **No check.** The rounds alone end with any lanes that the coordinator names. -/
theorem unchecked_any {S : Type} [AddCommGroup S] [Module Fq S] (τ : ℕ → S) (o : Fin κ → Fq) :
    ((oneShow τ).plan (fun a _ => Plan.pass a) []).run [.shown [o]] = .pass [o] := rfl

/-! ## The degree test -/

section Degree
variable {S α : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- The last opening without the degree test. -/
def lastNoDegree (F G H : Ext S) (k : Plan g.κ S α) : Plan g.κ S α :=
  .echo <| .list ((List.ofFn F ++ List.ofFn G ++ List.ofFn H).map (·, g.D₀)) fun ps => if laneTest g.κ ps then .echo k else .stop
/-- The batch without the degree test. -/
def batchNoDegree (n nC : ℕ) (τ' : ℕ → S) (c : Circ g.κ S α) : Plan g.κ S α :=
  batchWith g n nC (fun a => checkWith g pub powers
    (folds g pub τ' (fun _ F G H => lastNoDegree g F G H (.pass a)) 0 (coinShares g.κ)) n τ') c
/-- One show of `x y + l`, with a fourth random sharing, which no show reads, as the result. -/
def spare (τ : ℕ → S) : Circ κ S S := .ask [⟨[(τ 0, τ 1)], τ 2⟩] fun _ => .ret (τ 3)
end Degree

variable {p : Setup}
theorem reads_of_zero (j : Fin p.M) {v : List (Fq × ℕ)} (hv : ∀ x ∈ v, x.1 = 0) {n : ℕ} (hn : n = v.length) :
    Reads (Opens j) v (List.replicate n 0) := by
  subst hn
  refine ⟨zeros v.length, (opens_iff j _ _).2 ⟨opensNoOwn_zeros v, ?_⟩, (polysOf_zeros _).symm⟩
  exact (List.eq_replicate_iff.2 ⟨by simp, fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hv y hy⟩).symm

/-- **No degree test.** Let the helpers hold any points `y` of the fourth sharing and zeros elsewhere. On one view, each helper accepts
every list by the game's test and passes with its point, whether or not the points fit degree `D₀`. -/
theorem no_degree_test (p : Setup) (y : Fin p.M → Fq) (γ : Ext Fq) {ρ : Ext Fq} (hρ : ¬ IsNode 0 3 ρ) (j : Fin p.M) :
    Goes (Reads (Opens j)) (batchNoDegree p.toGeometry (pubAt j) 4 1 0 (spare (Pi.single 3 (y j))))
      (toJoin [0] (zs p.κ) ++ .coin γ :: (toFold (List.replicate 32 0) (zs p.κ) ++
        [.coin ρ, .echoed, .listed (List.replicate 48 0), .echoed])) (y j) := by
  have e : spare (κ := p.κ) (Pi.single 3 (y j) : ℕ → Fq) = .ask [⟨[(0, 0)], 0⟩] fun _ => .ret (y j) := by simp [spare]
  have hc : ∀ i, Reads (Opens j) (coinList p.toGeometry (0 : ℕ → Fq) i) (zs p.κ) := fun i =>
    reads_of_zero j (by simp [coinList]) (by simp [coinList])
  have hU : joinU p.toGeometry powers γ ([(⟨[(0, 0)], 0⟩ : Show Fq)].zip [0]) = 0 := by
    funext i; simp [joinU, scale_zero', getD_zero]
  have hV : joinV p.toGeometry ([(⟨[(0, 0)], 0⟩ : Show Fq)].zip [0]) = 0 := by funext i; simp [joinV, of_zero, getD_zero]
  have hZ : joinZ p.toGeometry (pubAt j) powers γ ([(⟨[(0, 0)], 0⟩ : Show Fq)].zip [0]) = 0 := by simp [joinZ, scale_zero']
  rw [e]
  refine goes_through (m := 1) (by norm_num) rfl (by norm_num) rfl le_rfl hρ (by simp) (by simp) (by simp) (hc _) (hc _) ?_
  rw [hU, hV, hZ, interp_nodeVals, act_zero, read_zero, read_zero, interp_zero fun c => chunk_zero _ _ _ _]
  refine goes_echo (goes_list (by simp) (reads_of_zero j (by simp) (by simp)) ?_)
  rw [if_pos (ZeroLanes.test fun P hP s => by rw [List.eq_of_mem_replicate hP, eval_zero])]
  exact goes_echo goes_pass
/-- Some points do not fit, when more than `d + 1` helpers hold them. -/
theorem misfit {M d : ℕ} (hM : M ≤ 1024) (hd : d + 2 ≤ M) : ∃ y : Fin M → Fq, ¬ FitsOn univ d y :=
  ⟨_, fun ⟨P, h1, h2⟩ => malformed hM d [] hd ⟨P, h1, h2, by simp⟩⟩
/-- **The twin.** If the points of one of `n` sharings do not fit degree `d` on the helpers `J`, at most `n` coins make all sixteen
coordinates of the degree test fit there. -/
theorem degree_bound {M d n : ℕ} (hM : M ≤ q) {J : Finset (Fin M)} (hd : d < #J) (mask : Ext (Fin M → Fq)) (R : ℕ → Fin M → Fq)
    (h : ∃ u < n, ¬ FitsOn J d (R u)) : #{δ : Ext Fq | ∀ k, FitsOn J d (combine mask R n δ k)} ≤ n := by
  obtain ⟨u, hu, hR⟩ := h
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (mt (residue_eq_zero_iff hM hd _).1 hR)
  refine (card_le_card fun δ hδ => ?_).trans
    (Check.combination (LinearMap.proj a ∘ₗ residue J d) mask R n (.inl ⟨u, hu, ha⟩))
  simp only [mem_filter, mem_univ, true_and] at hδ ⊢
  exact fun k => congrFun ((residue_eq_zero_iff hM hd _).2 (hδ k)) a
end GyreHelped.Engine.Witness.Folds
