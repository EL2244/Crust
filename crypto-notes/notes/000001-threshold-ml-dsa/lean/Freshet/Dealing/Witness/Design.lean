import Freshet.Dealing.Witness.Layout
import RangeKeys.Proof.Sampler
import Common.Tools.Encoding
import Common.Tools.Calls
import Freshet.Proof.RowsRaw
/-! # The design meets the premises (proofs of `DesignFit` and `JoinedFit`) -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

theorem row8_mem : row8 ∈ Rows.rows := List.mem_cons_self
theorem numOf_bytesOf (n : ℕ) : numOf (bytesOf n) = n := by
  unfold numOf bytesOf
  rw [List.map_map]
  have : (Nat.digits 256 n).map (Fin.val ∘ fun d : ℕ => (⟨d % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256)) =
      Nat.digits 256 n := by
    conv_rhs => rw [← List.map_id (Nat.digits 256 n)]
    refine List.map_congr_left fun d hd => ?_
    simp only [comp_apply, id]
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)
  rw [this, Nat.ofDigits_digits]

variable {U K : ℕ} {pre : Bytes} {first : Fin U → ℕ}

theorem design_f : (design U K pre first).f = 8 := by simp [design, RangeKeys.Setting.f]
theorem design_card_C : (design U K pre first).C.card = (design U K pre first).f := by
  rw [design_f]; show (univ.filter fun i : Fin 25 => i.val < 8).card = 8; decide

/-- The points of the parties, `1, …, 25`, are distinct in the lock's field. -/
theorem design_x_injective : Function.Injective (design U K pre first).x := by
  intro i j h
  have h' := (algebraMap Fq Field9).injective h
  have hi : (i : ℕ) < 25 := i.isLt
  have hj : (j : ℕ) < 25 := j.isLt
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h'
  have e1 : ((i : ℕ) + 1) % Common.q = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by norm_num [Common.q]; omega)
  have e2 : ((j : ℕ) + 1) % Common.q = (j : ℕ) + 1 := Nat.mod_eq_of_lt (by norm_num [Common.q]; omega)
  exact Fin.ext (by omega)
/-- The points of the parties are nonzero. -/
theorem design_x_ne (i : Fin 25) : (design U K pre first).x i ≠ 0 := by
  intro h
  have h' : (((i : ℕ) + 1 : ℕ) : Fq) = 0 := (algebraMap Fq Field9).injective (h.trans (map_zero _).symm)
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (Nat.succ_pos _) h'
  have hi := i.isLt
  norm_num [Common.q] at this
  omega

/-- **The sampler has the lots' distributions** (`RangeKeys.Sampler.shape_law`). -/
theorem design_sampler (a : Fin (design U K pre first).Λ) :
    (PMF.uniformOfFintype (design U K pre first).Bits).map ((design U K pre first).shape a) =
      if a.val < (design U K pre first).ks then (design U K pre first).share else (design U K pre first).nonce := by
  show (unif RangeKeys.Sampler.Blocks).map (if a.val < keyLots K then _ else _) = if a.val < keyLots K then _ else _
  split
  · exact RangeKeys.Sampler.shape_law _ _ (by decide) (by decide)
  · exact RangeKeys.Sampler.shape_law _ _ (by decide) (by decide)

/-- **The design meets the sizes of the claims.** -/
theorem design_valid (hK : 1 ≤ K) : (design U K pre first).Valid :=
  ⟨by simp [design], by simp [design], design_card_C, hK, by simp [design], by simp [design],
    by simp [design, RangeKeys.Setting.f, Common.q], by simp [design, row8], field9Basis.equivFun.injective,
    design_sampler, layOf_rows _ _ _⟩

/-- **The design meets the sizes of the views game.** -/
theorem design_views_valid : (design U K pre first).views.Valid :=
  ⟨by simp [design, Setting.views, RangeKeys.Setting.f], design_card_C, design_x_injective, design_x_ne,
    by simp [design, Setting.views], by simp [design, Setting.views],
    by simp [design, Setting.views, RangeKeys.Setting.f], by simp [design, Setting.views, Common.q],
    by simp [design, Setting.views, Views.Setting.L, row8]⟩

/-- **A vouch names its key and its terms.** The prefix is fixed and the key's encoding has 1,952 bytes. -/
theorem design_str (pk : PK) (terms : Bytes) (pk' : PK) (terms' : Bytes)
    (h : (design U K pre first).str pk terms = (design U K pre first).str pk' terms') : pk.encode = pk'.encode ∧ terms = terms' := by
  have h1 : pk.encode ++ terms = pk'.encode ++ terms' := by simpa [design] using h
  exact List.append_inj h1 (by rw [PK.length_encode, PK.length_encode])

/-- **Terms cover only their key's views.** The terms of key `k` of session `s`, after any table digest, cover view `v`
only if `v` is one of the `L` views of range `first s + k`. -/
theorem design_covers (s : Fin U) (k : Fin K) (tab : Dig) (v : ℕ)
    (h : (design U K pre first).covers (List.ofFn tab ++ (design U K pre first).terms s k) v) :
    v / (design U K pre first).L = (design U K pre first).first s + k.val := by
  change v / row8.L = numOf ((List.ofFn tab ++ bytesOf (first s + k.val)).drop 64) at h
  rw [List.drop_left' (List.length_ofFn), numOf_bytesOf] at h
  exact h

/-- The views game's signer at the design is the row's signer. -/
theorem design_signer : (design U K pre first).views.S = row8.signer := rfl

theorem design_D : (design U K pre first).D = 9 := by simp [RangeKeys.Setting.D, design_f]
/-- The first nine of the 25 parties. -/
def firstNine : Fin (design U K pre first).D ↪ Party (design U K pre first) :=
  ⟨fun i => (⟨i.val, by have := i.isLt; have := design_D (U := U) (K := K) (pre := pre) (first := first); omega⟩ :
    Fin 25), fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
theorem keptLots_pos (hK : 1 ≤ K) : 0 < keptLots K := by
  have : row8.L = 1024 := rfl
  unfold keptLots; rw [this]; omega

/-- A deal that counts all dealers, keeps the first lot of group `k` for key `k`, and the first nonce lots in order. -/
def fullDeal (hK : 1 ≤ K) : Deal (design U K pre first) :=
  ⟨univ, 0, 0, fun _ k => ⟨k.val * (1 + 15), by
      have : k.val < K := k.isLt
      change _ < keyLots K + keptLots K + 48; unfold keyLots; omega⟩,
    fun _ n => ⟨keyLots K + n.val, by
      have : n.val < keptLots K + 1 := n.isLt
      change _ < keyLots K + keptLots K + 48; omega⟩⟩
theorem fullDeal_ok (hK : 1 ≤ K) : (fullDeal (U := U) (pre := pre) (first := first) hK).Ok := by
  refine ⟨by rw [design_f]; show 25 - 8 ≤ (univ : Finset (Fin 25)).card; simp, fun i => ⟨fun k => ?_, fun k k' e => ?_,
    fun n => by change keyLots K ≤ keyLots K + _; omega, fun n hn n' hn' e => ?_⟩⟩
  · have : k.val < K := k.isLt
    change k.val * (1 + 15) < keyLots K; unfold keyLots; omega
  · have e' : k.val * (1 + 15) = k'.val * (1 + 15) := congrArg Fin.val e
    exact Fin.ext (by omega)
  · have e' : keyLots K + min n (keptLots K) = keyLots K + min n' (keptLots K) := congrArg Fin.val e
    have h1 : n < keptLots K := hn
    have h2 : n' < keptLots K := hn'
    omega

/-- **A well-formed plan exists**: all 25 dealers pass, and the first nine make each key. -/
theorem design_plan (hK : 1 ≤ K) : ∃ π : Plan (design U K pre first),
    π.Ok ∧ π.deal.Ok ∧ π.r + 1 = 25 ∧ ∀ i k, (π.deal.key i k).val / (1 + 15) = k.val :=
  ⟨⟨fullDeal hK, 24, Function.Embedding.refl (Fin 25), fun _ => firstNine, 0, 0⟩,
    ⟨fun _ => mem_univ _, fun _ _ => ⟨_, rfl⟩⟩, fullDeal_ok hK, rfl, fun _ k => Nat.mul_div_cancel _ (by norm_num)⟩

/-- **The supply covers all views exactly when all 25 dealers pass.** -/
theorem design_supply (hK : 1 ≤ K) (π : Plan (design U K pre first)) :
    π.size = (design U K pre first).V ↔ π.r + 1 = 25 := by
  have hr : π.r + 1 ≤ 25 := by
    have := Fintype.card_le_of_injective _ π.P.injective
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  unfold Plan.size
  rw [design_D]
  change min (K * 1024) ((π.r + 1) * ((K * 1024 * 9 + 24) / 25) / 9) = K * 1024 ↔ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    have h1 : (π.r + 1) * ((K * 1024 * 9 + 24) / 25) ≤ 24 * ((K * 1024 * 9 + 24) / 25) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [h]; omega

/-- An output for an adversary that makes no move. -/
def blank : Forgery (design U K pre first) :=
  ⟨⟨0, 0, 0⟩, [], firstNine, fun _ => (⟨[], 0, fun _ => false⟩ : Sig), [], 0, ⟨[], 0, fun _ => false⟩⟩
/-- An adversary that makes no move. -/
theorem design_adversary : ∃ (𝒜 : Adversary (design U K pre first)) (Q : ℕ), ∀ i, (𝒜 i).Calls Move.isDealing Q :=
  ⟨fun _ => .ret blank, 0, fun _ => trivial⟩

/-- **The design meets the premises.** -/
theorem design_fit : DesignFit := fun _ _ _ _ hK =>
  ⟨design_valid hK, design_plan hK, design_supply hK, design_adversary, design_views_valid, design_signer, design_str,
    design_covers⟩

/-- The identity scheme makes a key with no call of `H`, and signs with at most two calls a pass and two more. -/
theorem design_calls : (design U K pre first).SchemeCalls 2002 :=
  ⟨fun _ _ => trivial, fun k m => Prog.Calls.sign (k := 1) (fun x => Prog.Calls.call_one x) 55 1000 k.1 k.2 m⟩
/-- **The design meets the premises of the joined claims.** -/
theorem joined_fit : JoinedFit := fun _ _ _ _ hK =>
  ⟨⟨design_valid hK, design_views_valid, design_str, design_covers⟩, design_calls,
    (Rows.rowsFit_core row8 row8_mem).1, by unfold Rows.imageE; norm_num, Rows.rowsImageNear_core row8 row8_mem,
    ⟨Rows.rowsRawNear_core.2.1, Rows.rowsRawNear_core.1 row8 row8_mem⟩, ⟨(0, 0)⟩,
    ⟨fun _ => .ret blank, 0, 0, fun _ => trivial, fun _ => trivial⟩,
    ⟨fun _ => .ret blank, 0, 0, fun _ => trivial, fun _ => trivial⟩⟩
/-- A named block of view `v` of its session, as the views game reads it. -/
theorem named_at {G : Setting} {κ : Fin G.U} {v : Fin G.V} {M : Bytes} (h : G.view M = G.global κ v) :
    G.views.view (Names.named κ M) = κ.val * G.K * G.L + v.val ∧ G.views.body (Names.named κ M) = M := Names.place_named h
/-- **Two sessions may serve the same views.** -/
theorem shared_views : SharedViews := by
  have fit := (joined_fit 2 1 [] (fun _ => 0) le_rfl).1
  have hU : (design 2 1 [] fun _ => 0).U = 2 := rfl
  have hK : (design 2 1 [] fun _ => 0).K = 1 := rfl
  have hL : (design 2 1 [] fun _ => 0).L = 1024 := rfl
  have hf : ∀ κ, (design 2 1 [] fun _ => 0).first κ = 0 := fun _ => rfl
  have h0 : (design 2 1 [] fun _ => 0).view [] = 0 := by
    show numOf (([] : Bytes).take 8).reverse = 0
    simp [numOf]
  unfold SharedViews
  generalize (design 2 1 [] fun _ => 0) = G at *
  have hV : 0 < G.V := by simp [Setting.V, hK, hL]
  have hv : ∀ κ, G.view [] = G.global κ ⟨0, hV⟩ := fun κ => by simp [Setting.global, hf, h0]
  refine ⟨fit, [], ⟨0, hV⟩, hv, fun e => ?_, fun κ => ⟨?_, (named_at (hv κ)).2⟩⟩
  · have := ((named_at (hv ⟨0, by omega⟩)).1.symm.trans e).trans (named_at (hv ⟨1, by omega⟩)).1
    simp [hK, hL] at this
  · rw [(named_at (hv κ)).1]
    simp [Setting.offset, hL]

end Freshet.Dealing.Witness
