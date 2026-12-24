import Refine.QuorumLock.Witness.Run
/-! # The game on the code has a stage at each setting -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Polynomial Common Function Rust
open quorum_lock (Params)
open _root_.QuorumLock hiding Params Vote
open scoped Classical

/-- Bytes, added bit by bit. -/
def Bits := BitVec 8
instance : Add Bits := ⟨BitVec.xor⟩
instance : Zero Bits := ⟨(0 : BitVec 8)⟩
instance : Neg Bits := ⟨id⟩
instance : AddCommGroup Bits where
  add_assoc := BitVec.xor_assoc
  zero_add _ := BitVec.zero_xor
  add_zero _ := BitVec.xor_zero
  add_comm := BitVec.xor_comm
  neg_add_cancel _ := BitVec.xor_self
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Finite Bits := .of_injective BitVec.toFin fun _ _ => BitVec.eq_of_toFin_eq
instance : Finite Design := have := (AdjoinRoot.powerBasis' monic).finite; Module.finite_of_finite (ZMod 8380417)

/-- The model with the slots σ, the setting p and the corrupt set C. Its messages are the digests. -/
@[reducible] noncomputable def digests (σ : Type) [Fintype σ] (p : Params) (v : Valid p) (C : Finset (Fin p.n.val)) :
    _root_.QuorumLock.Params where
  F := Design
  finF := .ofFinite _
  Slot := σ
  Party := Fin p.n.val
  x i := pt i.val
  x_inj i j h := have := v.most; Fin.ext (design_root.pt_inj (by omega) (by omega) h)
  x_ne i := have := v.most; design_root.pt_ne (by omega)
  Corrupt := C
  Msg := Fin 48 → Fin 256
  Salt := Fin 16 → Fin 256
  Seed := Fin 32 → Fin 256
  Payload := Fin (p.payload.val + 32) → Bits
  finPayload := .ofFinite _
  K := p.terms.val
  f := p.f.val

theorem arr_fixed (N : Usize) (a : Std.Array U8 N) : arr N (fixed N.val a.val) = a :=
  (Std.Array.eq_iff _ _).2 (bytes_injective ((bytes_arr N _).trans (ofFn_fixed _ _ (by simp))))
theorem arr_bijective (N : Usize) : Bijective (arr N) :=
  ⟨fun a b h => by rw [← fixed_arr N a, h, fixed_arr], fun a => ⟨_, arr_fixed N a⟩⟩

theorem design_card : Nat.card Design = q ^ 9 := by
  have := (AdjoinRoot.powerBasis' monic).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 8380417), (AdjoinRoot.powerBasis' monic).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_X_pow_sub_C, Nat.card_zmod]

variable (σ : Type) [Fintype σ] (p : Params) (v : Valid p) (C : Finset (Fin p.n.val))

/-- For each setting, corrupt set, function for digests and choice of an owner for each digest there is a good and exact
stage, on which each payload can be locked. -/
theorem stage_exists (inst : σ → Seed) (D : Seed → List U8 → Digest) (owner : Digest → σ) :
    ∃ S : Stage (digests σ p v C), S.Good ∧ S.Exact ∧ S.p = p ∧ S.digest = D ∧ S.R.inst = inst ∧ Fits S.U S.R p ∧
      (∀ d, (S.R.names d).1 = owner d) ∧ ∀ y : List U8, y.length = p.payload.val → ∃ x, S.R.Fills p x y := by
  let R : Reading (digests σ p v C) := ⟨Fin.val, fun _ => rfl, inst, fun d => (owner d, fixed 48 d.val), arr 32#usize,
    arr 16#usize, fun x => List.ofFn fun i => ⟨x i⟩, fun a b => List.ext_getElem (by simp [xor]) fun i _ _ => by
      simp only [xor, List.getElem_zipWith, List.getElem_ofFn]
      exact congrArg UScalar.mk (BitVec.xor_comm _ _)⟩
  have fits : Fits (AdjoinRoot.root _ : Design) R p := ⟨Fin.val_injective, (arr_bijective 32#usize).1, (arr_bijective 16#usize).1,
    fun a b h => funext fun i =>
      congrArg UScalar.bv (congrFun (List.ofFn_injective (a₁ := fun i => (⟨a i⟩ : U8)) (a₂ := fun i => ⟨b i⟩) h) i),
    fun x => by simp only [R, List.length_ofFn]; omega, design_onto⟩
  have onto : ∀ l : List U8, l.length = p.payload.val + 32 → ∃ x, R.string x = l := fun l h =>
    ⟨fun i => (l[i.val]'(i.isLt.trans_eq h.symm)).bv, List.ext_getElem (List.length_ofFn.trans h.symm) fun i _ _ => by
      simp only [R, List.getElem_ofFn]⟩
  have N : (digests σ p v C).N = p.n.val := Fintype.card_fin _
  have sized : Sized p (digests σ p v C).K ((digests σ p v C).N - (digests σ p v C).f) (digests σ p v C).f := ⟨v, rfl, rfl, by rw [N]⟩
  choose X hX using (tables_play _ _ R p D v v.terms fits).1
  choose words hw using fun Φ : Polys (digests σ p v C) => (dealer_draws.2 _ _ _ _ _ Φ design_root design_onto).exists
  obtain ⟨-, -, -, -, -, b⟩ := sized.bounds
  refine ⟨⟨_, R, p, D, X, fun Φ => .from (words Φ) (by rw [(hw Φ).1.1]; scalar_tac)⟩,
    ⟨design_root, sized, Fin.range_val, hX, fun Φ => by simpa using hw Φ⟩, ⟨fun a b h => ?_, arr_bijective 32#usize,
      arr_bijective 16#usize, fits.string, fun x l h => onto l (h.trans List.length_ofFn)⟩, rfl, rfl, rfl, fits, fun _ => rfl,
    fun y h => ?_⟩
  · rw [← arr_fixed _ a, ← arr_fixed _ b]
    exact congrArg (arr 48#usize) (congrArg Prod.snd h)
  · obtain ⟨x, e⟩ := onto (y ++ List.replicate 32 0#u8) (by simp [h])
    exact ⟨x, h, 32, e⟩

/-- For each function for digests, take slots with strings on which the digests of two slots do not meet. Some good and exact
stage offers the locks on all of them. With one slot these are all strings. -/
theorem stages [Nonempty σ] (inst : σ → Seed) (D : Seed → List U8 → Digest) (A : Set (σ × List U8))
    (apart : ∀ a ∈ A, ∀ b ∈ A, D (inst a.1) a.2 = D (inst b.1) b.2 → a.1 = b.1) :
    ∃ S : Stage (digests σ p v C), S.Good ∧ S.Exact ∧ S.p = p ∧ S.digest = D ∧ S.R.inst = inst ∧
      ∀ a ∈ A, (S.R.names (S.digest (S.R.inst a.1) a.2)).1 = a.1 := by
  obtain ⟨S, h1, h2, h3, h4, h5, -, h6, -⟩ := stage_exists σ p v C inst D fun d =>
    if h : ∃ a ∈ A, D (inst a.1) a.2 = d then h.choose.1 else Classical.arbitrary σ
  refine ⟨S, h1, h2, h3, h4, h5, fun a ha => ?_⟩
  have h : ∃ b ∈ A, D (inst b.1) b.2 = D (inst a.1) a.2 := ⟨a, ha, rfl⟩
  rw [h6, h4, h5, dif_pos h]
  exact apart _ h.choose_spec.1 a ha h.choose_spec.2

/-- The loss at the design's sizes leaves room, from one call on, for the chance that one of 200 seeds is zero. -/
theorem loss_with_room (P : _root_.QuorumLock.Params) (Q : ℕ) (hP : P.Valid) (hF : Fintype.card P.F = q ^ 9) (hK : P.K = 5)
    (hS : Fintype.card P.Seed = 2 ^ 256) (hN : P.N ≤ 200) (hQ : Q ≤ 2 ^ 192) : loss P Q Q + Q * (200 / 2 ^ 256) ≤ Q / 2 ^ 206 := by
  have h := sum_at_field Q P.N P.f P.g hQ hP.1 hP.2.1 hN
  have hQ' : (Q : ℝ) ≤ 2 ^ 192 := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  rw [loss, hF, hK, hS]
  have h3 : spanSum (q ^ 9) 5 P.N P.f P.g Q ≤ Q * (2 : ℝ)⁻¹ ^ 256 := by
    refine le_trans h ?_
    have : (Q : ℝ) / 2 ^ 192 ≤ 1 := (div_le_one (by positivity)).2 hQ'
    calc (2 : ℝ)⁻¹ ^ 112 * ((Q : ℝ) / 2 ^ 192) ^ 2 ≤ (2 : ℝ)⁻¹ ^ 112 * ((Q : ℝ) / 2 ^ 192) := by
          rw [sq]; gcongr; exact mul_le_of_le_one_left (by positivity) this
      _ = (Q : ℝ) * ((2 : ℝ)⁻¹ ^ 112 / 2 ^ 192) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) h0
  have h4 : ((q ^ 9 : ℕ) : ℝ)⁻¹ + ((2 ^ 256 : ℕ) : ℝ)⁻¹ + (2 : ℝ)⁻¹ ^ 256 + 200 / 2 ^ 256 ≤ (2 ^ 206)⁻¹ := by norm_num
  calc _ ≤ Q * (((q ^ 9 : ℕ) : ℝ)⁻¹ + ((2 ^ 256 : ℕ) : ℝ)⁻¹ + (2 : ℝ)⁻¹ ^ 256 + 200 / 2 ^ 256) := by
        rw [mul_add, mul_add, mul_add, ← div_eq_mul_inv, ← div_eq_mul_inv]; linarith
    _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h4 h0

/-- At the design's five multipliers the bound is Q / 2^206, with votes counted by the names of digests, if different seeds
of the model read as different strings. -/
theorem at_design (hC : C.card ≤ p.f.val) (hK : p.terms.val = 5) (S : Stage (digests σ p v C)) (G : S.Good) (E : S.R.seed.Injective)
    (A : Prog (Ask S) (fun _ => Reply _) Prop) (Q : ℕ) (hQ : Q ≤ 2 ^ 192) (h1 : A.Calls (Ask.isHash S) Q)
    (h2 : A.Calls (Ask.isMult S) Q) : |(played S).Pr A - (idealDealt _).Pr (A.via (toModel S))| ≤ Q / 2 ^ 206 := by
  have N : (digests σ p v C).N = p.n.val := Fintype.card_fin _
  have card : @Fintype.card _ (digests σ p v C).finF = q ^ 9 := (@Fintype.card_eq_nat_card _ (digests σ p v C).finF).trans design_card
  have valid : (digests σ p v C).Valid := ⟨N ▸ v.f_lt, hC, by rw [card]; norm_num⟩
  have seeds : @Fintype.card _ (digests σ p v C).finSeed = 2 ^ 256 := by simp [Fintype.card_fun]
  have room := loss_with_room _ Q valid card hK seeds (N ▸ v.most) hQ
  rcases Q with _ | Q
  · rw [no_lock G A h2]
    exact (model_hides A 0 0 valid h1 h2).trans (by simpa using room)
  refine ((code_hides _ S A G).2 _ _ valid h1 h2).trans (le_trans (add_le_add_right ?_ _) room)
  have one : {s | ∀ y ∈ (S.R.seed s).val, y = 0#u8}.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb =>
    E (Std.Array.ext _ _ (((List.eq_replicate_iff (n := 32)).2 ⟨by simp, ha⟩).trans (List.eq_replicate_iff.2 ⟨by simp, hb⟩).symm))
  have most : ((digests σ p v C).N : ℝ) ≤ 200 := by exact_mod_cast N ▸ v.most
  have one' : ({s | ∀ y ∈ (S.R.seed s).val, y = 0#u8}.ncard : ℝ) ≤ 1 := by exact_mod_cast one
  rw [Stage.erased, seeds, Nat.cast_pow, Nat.cast_ofNat]
  have two : (0 : ℝ) ≤ 2 ^ 256 := pow_nonneg zero_le_two _
  refine (mul_le_mul most (div_le_div_of_nonneg_right one' two) (div_nonneg (Nat.cast_nonneg _) two) (by norm_num)).trans ?_
  rw [mul_one_div]
  exact le_mul_of_one_le_left (div_nonneg (by norm_num) two) (by exact_mod_cast Nat.succ_pos Q)

/-- On a good stage each honest party gets a share, and its lock sends a string if its seed is not zero. -/
theorem locks_reply {P} {S : Stage P} (G : S.Good) (w : World P) (hw : w.φ = 0) (s Φ i) (m payload : Slice U8) (x)
    (h : S.R.Fills S.p x payload.val) (named : (S.R.names (S.digest (S.R.inst s) m.val)).1 = s) :
    (S.dealt w s Φ i).isSome ∧
      ((∃ y ∈ (S.R.seed (w.seed i)).val, y ≠ 0#u8) → ((S.dealt w s Φ i).bind (S.locked w i m payload)).isSome) := by
  refine ⟨let ⟨_, e, _⟩ := G.dealt w s Φ i; e ▸ rfl, fun nz => ?_⟩
  obtain ⟨b, -, e, -⟩ := G.locked (st := { ψ := fun _ => some (asFunctions Φ) }) (s := s) (i := i) h named hw rfl rfl nz
  rw [e]; rfl

/-- A control: when all parties are honest and lock one string under seeds that are not zero, Open on the strings that the game sends gives each payload. -/
theorem game_opens {P} {S : Stage P} (G : S.Good) (hC : P.Corrupt = ∅) (w : World P) (s Φ) (m : Slice U8)
    (x : Fin S.p.n.val → Slice U8) (hx : ∀ k, (x k).val.length = S.p.payload.val)
    (nz : ∀ i, ∃ y ∈ (S.R.seed (w.seed i)).val, y ≠ 0#u8) :
    ∃ (sent : Slice (alloc.vec.Vec U8)) (o : _), (∀ k : Fin S.p.n.val, ∃ i : P.Honest, S.R.index i = k ∧
        (S.dealt w s Φ i).bind (S.locked w i m (x k)) = sent.val[k.val]?.map (·.val)) ∧
      @quorum_lock.open.open (S.X w) S.p (S.R.inst s) m sent = ok (.Ok o) ∧
      ∀ k : Fin S.p.n.val, (o.payloads.val[k.val]?.bind id).map (·.val) = some (x k).val := by
  obtain ⟨H, a1, -, a3⟩ := G.reads w
  let _ := S.X w
  have locks : ∀ k : Fin S.p.n.val, ∃ (b : _) (i : P.Honest), S.R.index i = k ∧
      (S.dealt w s Φ i).bind (S.locked w i m (x k)) = some b.val ∧
      ∀ l : List _, l[k.val]? = some b → SentLock S.U Φ S.p (S.R.inst s) m (x k) l k := fun k => by
    obtain ⟨i, hi⟩ : k.val ∈ Set.range S.R.index := G.parties ▸ k.isLt
    obtain ⟨share, e, h1, h2, h3, h4⟩ := G.dealt w s Φ ⟨i, by simp [hC]⟩
    obtain ⟨b, e'⟩ := lock_ok m (x k) (S.R.seed (w.seed ⟨i, by simp [hC]⟩)) G.root (h1 ▸ a1) h4 (a3 _).mults (h1 ▸ hx k) (nz _)
    exact ⟨b, ⟨i, _⟩, hi, by rw [e, Option.bind_some, Stage.locked, e', value_ok],
      fun l hl => ⟨share, _, b, h4, h1, h2, h3.trans hi, e', hl⟩⟩
  choose b i l1 l2 l3 using locks
  have := G.sized.1.most
  let sent : Slice (alloc.vec.Vec U8) := .from (List.ofFn b) (by simp; scalar_tac)
  have hs : ∀ k : Fin S.p.n.val, sent.val[k.val]? = some (b k) := fun k => by simp [sent]
  obtain ⟨o, e, h⟩ := all_open G.root G.sized a1 (a3 _).mults (sent := sent) (by simp [sent]) fun k => l3 k _ (hs k)
  exact ⟨sent, o, fun k => ⟨i k, l1 k, by rw [l2, hs, Option.map_some]⟩, e, h⟩

end Refine.QuorumLock
