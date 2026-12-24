import Rime.Estimates.Repair.Witness.Live.KeyEval
import Rime.Estimates.Repair.Witness.Live.World
import Rime.Witness.Live.KeySteps
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
variable (y : Toy)
def e1 (j : Party y.G) : FirstEntry := ⟨0, 0, .replicate (above j).length 0⟩
def e3 (j : Party y.G) : ThirdEntry y.G :=
  ⟨.replicate (above j).length 0, .replicate (dealtBy j).length 0, if dealtBy j = [] then none else some (0, .replicate (dealtBy j).length 1)⟩
def pub0 : Public y.G := ⟨0, 0, fun j => .replicate (dealtBy j).length 0, fun _ => 0⟩
def cert0 (j : Party y.G) : _root_.Rime.Box × y.G.W.identity.Sig := ((.replicate (32 * secretLength j) 1, 0), sig0 y j "certify" 0)
def rec0 : RecoveryData y.G := ⟨0, pub0 y, cert0 y⟩
def group0 : Group y.G := ⟨⟨0, 0, 0, fun _ => 0, fun _ => none⟩, 0⟩
def held0 (i : Party y.G) : Held y.G := ⟨⟨i, 0, fun _ => 0⟩, 0, fun _ => 0, fun _ => 0⟩
def in1 (i : Party y.G) : Run y.G := .one 0 0 (e1 y i)
def in2 (i : Party y.G) : Run y.G := .two 0 0 0 (e1 y) (e2 y i)
def in3 (i : Party y.G) : Run y.G := .three 0 0 0 0 (e1 y) 0 0 (fun _ => 0) (e3 y i)
def in4 (i : Party y.G) : Run y.G := .four 0 0 0 0 0 0 (e3 y) (fun _ => 0) (got0 y i) (e4 y i)
def m3 (i : Party y.G) : Message y.G := .three (e3 y i) ((above i).map fun j => parcel0 y j i) (.replicate (dealtBy i).length 0)
variable {y}
def Ready (T : Signer y.G) (sess : (x : T.P) → T.A x) (i : Party y.G) : Prop :=
  T.ready i (fun _ => 0) (blocks (held0 y i) (T.label 0 (sess (T.tag 0)))) = true
variable {T : Signer y.G} {cd : Dig → Party y.G → Key → Coin} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem secret_le' (i : Party y.G) : secretLength i ≤ y.G.width := by
  have := List.length_filter_le (fun C : PieceSet y.G => decide (i ∉ C.1)) (pieceSets y.G)
  unfold secretLength Setting.width held; omega
theorem val_hostSign (s c m r) : val (α := no_index _) (coinTable T cd sess fips) (identitySign s c m r) = some (s, context c, m.bytes) := by
  simp [identitySign, coinTable, toyH]
theorem val_payload (rs i j) : val (coinTable T cd sess fips) (dealSeeds rs i j) = some (.replicate (sent i j).length 0) := by
  rw [dealSeeds, val_mapM _ _ _ (fun _ => 0) fun _ _ => rfl, List.map_const']
theorem val_view (V k es) : val (coinTable T cd sess fips) (view V k es) = some 0 := by
  rw [view, val_bind, val_mapM _ _ _ (fun _ => 0) fun _ _ => rfl]; rfl
theorem val_start (p s i) (hc : cd 0 i 0 = 0) : val (coinTable T cd sess fips) (start p s i) = some (.one (e1 y i), in1 y i) := by
  have h : ∀ q : PMF Key, val (coinTable T cd sess fips) (OptionT.lift (sample q)) = some q.support_nonempty.some := fun _ => rfl
  simp only [start, val_bind, val_H, h, Option.bind_some]
  rw [val_mapM _ _ _ (fun _ => (0 : Dig)) fun j _ => by simp [val_payload, coinTable, toyH, zeroAns]]
  simp [coinTable, toyH, zeroAns, e1, in1, hc]
theorem val_one (i) : val (coinTable T cd sess fips) ((in1 y i).step (p0 y) (toySeed y.n i) i (.one (e1 y))) =
    some (.two (e2 y i), some (in2 y i)) := by
  simp +contextual [in1, Run.step, val_test, val_all, val_view, val_hostSign, coinTable, toyH, zeroAns, e1, FirstEntry.deal, in2, e2,
    sig0, mem_above, above_idx]
theorem val_two (hy : y.Fit) (hc : ∀ j, cd 0 j 0 = 0) (i) :
    val (coinTable T cd sess fips) ((in2 y i).step (p0 y) (toySeed y.n i) i (.two (e2 y))) = some (m3 y i, some (in3 y i)) := by
  simp [in2, Run.step, val_test, val_all, val_view, coinTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM', hc,
    val_payload, val_piece _ hy, val_seedId, mapM_some, hide_zeros, sent_le, m3, in3, e3, parcel0, comp_def,
    or_not, b_one, wide_one]
  have h₁ : (above i).map (fun _ => (0 : Dig)) = .replicate (above i).length 0 := List.map_const'
  have h₂ : (fun j => (((above i)[(above i).idxOf j]?).map fun _ => (0 : Dig)).getD 0) = fun _ => 0 :=
    funext fun _ => map_const_getD _ _
  have h₃ : List.zipWith Wide.xor (List.replicate (dealtBy i).length 0) (List.ofFn (1 : Fin (dealtBy i).length → Wide)) =
      .replicate (dealtBy i).length 1 := List.ext_getElem (by simp) fun _ _ _ => by simp
  by_cases hl : dealtBy i = [] <;> simp only [hl, h₁, h₂, h₃, if_true, if_false]
theorem img_length (j : Party y.G) : (e3 y j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length := by
  unfold e3; split <;> simp
theorem getD_zeros (k n : ℕ) : (List.replicate k (0 : Key)).getD n 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem pub0_id (hy : y.Fit) (C : PieceSet y.G) : (pub0 y).id C = some 0 := by
  obtain ⟨j, hj⟩ := lead_some hy.one hy.le C
  simp [Public.id, hj, pub0, get_idx (mem_led hj)]
theorem val_three (i) : val (coinTable T cd sess fips) ((in3 y i).step (p0 y) (toySeed y.n i) i (.three (e3 y) (parcel0 y i))) =
    some (.four (e4 y i), some (in4 y i)) := by
  have h₁ : ∀ j, (e3 y j).tags = .replicate (above j).length 0 := fun _ => rfl
  have h₂ : ∀ j, Listed j (e3 y j).pairIds := fun j => by simp [Listed, e3]
  simp only [in3, Run.step, val_bind, val_H, val_test, val_all, val_view, val_mapM', Option.bind_some, ite_bind, val_pure]
  rw [if_pos ⟨fun j => by simp [h₁], fun j _ => by simp [parcel0], trivial⟩,
    mapM_eq _ _ (fun a => (.replicate (sent a i).length 0, 0)) fun a ha => by
      simp [h₁, coinTable, toyH, zeroAns, parcel0, above_idx (mem_below.1 ha), hide_ones, sent_le],
    Option.bind_some, if_pos fun j => ⟨h₂ j, img_length j⟩, if_pos fun a ha => by
      obtain ⟨h, e⟩ := mem_zip_map (a := a.1) (x := a.2) ha
      simp [coinTable, toyH, zeroAns, FirstEntry.deal, e1, above_idx (mem_below.1 h)]]
  simp [coinTable, toyH, in4, e4, comp_def, map_const_getD]
  split <;> rfl
theorem rep_getD (l n : ℕ) : (Option.map (fun x : Fin 64 × Pair => x.2) (List.replicate l ((0 : Fin 64), (0 : Pair)))[n]?).getD 0 = 0 := by
  rw [List.getElem?_replicate]; split <;> rfl
theorem val_load (hy : y.Fit) (i k) : val (coinTable T cd sess fips) (load (pub0 y) i (.replicate k 0)) =
    if Ready T sess i then some (held0 y i) else none := by
  have n := ev_noise (coinTable T cd sess fips) (held0 y i) (T.tag 0) (T.label 0)
  simp only [load, val_bind, val_H, val_expand, val_seedId, val_test, val_mapM', Option.bind_some, ite_bind, val_pure,
    val_piece _ hy, mapM_some, hy.check, val_all, val_lift, coinTable, toyH, zeroAns, take_zero, pub0_id hy, Live.image_zero,
    getD_zeros, ite_self, List.map_const', rep_getD, shareOf_zero]
  simp only [if_true, implies_true]
  rw [if_pos (show ∀ C ∈ held i, (0 : Vec 6 Fq) = (pub0 y).img C from fun _ _ => rfl)]
  have e : ∀ j : ℕ, (List.map (fun _ => (0 : Key)) (parties y.G)).getD j 0 = 0 := fun j => by rw [List.map_const', getD_zeros]
  simp only [e, ite_self]
  exact if_congr (by rw [Ready, ← show _ = blocks _ (T.label 0 (sess (T.tag 0))) from n]; rfl) rfl rfl
theorem val_unbox (s gid i) (x : Bytes) (k : ℕ) (h : xorBytes x (1 : B (32 * y.G.width)).bytes = .replicate k 0) :
    val (coinTable T cd sess fips) (unbox s gid i (x, 0)) = some (.replicate k 0) := by
  simp [unbox, val_test, coinTable, toyH, h, zero_fun]
theorem secret_pos' (hy : y.Fit) (i : Party y.G) : secretLength i ≠ 0 := by
  have hn : y.G.t - 1 ≤ #((univ : Finset (Party y.G)).erase i) := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; have := hy.le; have := hy.one; show y.t - 1 ≤ y.n - 1; omega
  obtain ⟨C, sub, e⟩ := exists_subset_card_eq hn
  have hC : (⟨C, e⟩ : PieceSet y.G) ∈ held i := by
    simp only [held, List.mem_filter, mem_parts, true_and, decide_eq_true_eq]
    exact fun h => (notMem_erase i univ) (sub h)
  unfold secretLength; exact (List.length_pos_of_mem hC).ne'
theorem image0 (hy : y.Fit) (C : PieceSet y.G) : (do
    let j ← dealer C; let k := (dealtBy j).idxOf C
    Wide.read (Wide.xor (← (← (e3 y j).images).2[k]?)
      (← (← ((parties y.G).map fun j => List.replicate (dealtBy j).length (1 : Wide))[j.val]?)[k]?))) = some (0 : Vec 6 Fq) := by
  obtain ⟨j, hj⟩ := lead_some hy.one hy.le C
  have := mem_led hj
  simp [hj, e3, List.ne_nil_of_mem this, parties, get_idx this]
theorem val_four (hy : y.Fit) (i) (hr : Ready T sess i) : val (coinTable T cd sess fips)
    ((in4 y i).step (p0 y) (toySeed y.n i) i (.four (e4 y))) = some (.certification 0 (pub0 y) (cert0 y i), none) := by
  simp only [in4, Run.step, val_bind, val_H, val_test, val_view, val_mapM', Option.bind_some, ite_bind]
  rw [if_pos ⟨trivial, fun j => by unfold e4; split <;> simp [*]⟩,
    mapM_eq _ _ (fun j => .replicate (dealtBy j).length 1) fun j _ => by
      unfold e4 e3; split <;> simp [*, val_test, coinTable, toyH]
      exact List.ofFn_const ..]
  simp only [Option.bind_some, image0 hy, Option.isSome_some, implies_true, if_true, Option.getD_some, val_pure, coinTable,
    toyH, zeroAns, val_hostSign]
  have h : 32 * secretLength i ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le' i)
  rw [mapM_eq (held i) _ (fun _ => 0) fun C _ => by
      obtain ⟨j, hj⟩ := lead_some (G := y.G) hy.one hy.le C
      simp only [hj, val_ite, val_H, val_pure, got0_getD]; split <;> rfl]
  simp only [Option.bind_some, List.map_const', show (held i).length = secretLength i from rfl, flat_zero, sum_zeros, zero_fun,
    xor_zeros h, val_unbox _ _ _ _ _ (xor_ones h), keys_zero, val_discard]
  have p : ({ rho := 0, sid := 0, ids := fun j => (e3 y j).pairIds, img := fun _ => 0 } : Public y.G) = pub0 y := rfl
  have q : List.replicate (32 * secretLength i) (1 : Fin 256) ≠ List.replicate (32 * secretLength i) 0 := fun e => by
    have := congrArg List.head? e
    rw [List.head?_replicate, List.head?_replicate, if_neg (by have := secret_pos' hy i; omega)] at this
    simp at this
  rw [p, val_load hy, if_pos hr]
  simp only [Option.map_some, Option.bind_some, if_pos q]; rfl
theorem val_check : val (coinTable T cd sess fips) (check (p0 y) (rec0 y)) = some (group0 y) := by
  simp [check, val_test, val_all, coinTable, toyH, zeroAns, rec0, pub0, cert0, sig0, p0, Listed, group0]
theorem val_recover (hy : y.Fit) (i : Party y.G) (hr : Ready T sess i) :
    val (coinTable T cd sess fips) (recover (p0 y) (toySeed y.n i) i (rec0 y)) = some (group0 y, held0 y i) := by
  have h : 32 * secretLength i ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le' i)
  rw [recover, val_bind, val_check]
  simp only [val_bind, Option.bind_some, rec0, cert0]
  rw [val_unbox _ _ _ _ _ (xor_ones h), Option.bind_some, keys_zero]
  erw [val_load hy, if_pos hr]; rfl
end Rime.Estimates.Repair.Live
