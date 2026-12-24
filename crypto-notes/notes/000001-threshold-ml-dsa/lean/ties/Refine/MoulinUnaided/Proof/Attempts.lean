import Refine.MoulinUnaided.Proof.Messages
import Refine.MoulinUnaided.Proof.Lifting
import Refine.MoulinUnaided.Proof.OpenW
import Refine.MoulinUnaided.Proof.OpenV
import Refine.MoulinUnaided.Proof.Respond
import Refine.MoulinUnaided.Proof.Assemble
import Fips204.Proof.RoundTrips
/-! # The messages of a batch and of an attempt on code are the model's -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

theorem mapM_eq {α β : Type} {f : α → Result β} {g : α → β} (h : ∀ a, f a ⦃ b => b = g a ⦄) :
    ∀ l : List α, l.mapM f ⦃ r => r = l.map g ⦄
  | [] => spec.ret rfl
  | a :: l => by
    rw [List.mapM_cons]
    exact spec_bind (h a) fun _ e => spec_bind (mapM_eq h l) fun _ e' => spec.ret (by rw [e, e']; rfl)
theorem exists_array {ty : UScalarTy} {m n : ℕ} [NeZero m] (hm : m ≤ 2 ^ ty.numBits) (x : Fin n → ZMod m) {N : Usize}
    (h : n = N.val) : ∃ a : Array (UScalar ty) N, Below m a.val x :=
  to_array (p := fun l => Below m l x) (exists_below hm x) fun _ hl => hl.upto.1.trans h
theorem count_ofFn : ∀ {n : ℕ} (f : Fin n → Bool), (Vector.ofFn f).count true = ∑ k, if f k then 1 else 0 := fun f => by
  rw [← Vector.count_toList, Vector.toList_ofFn]
  induction ‹ℕ› with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.count_cons, ih, Fin.sum_univ_succ, add_comm]; cases f 0 <;> rfl
theorem weight_ofFn {n : ℕ} (h : Vec n Bool) :
    Fips204.weight (Vector.ofFn fun i : Fin n => Vector.ofFn fun k => h (finProdFinEquiv (i, k))) = #{i | h i} := by
  rw [Fips204.weight, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn, card_filter, sum_places]
  exact sum_congr rfl fun i _ => by rw [Function.comp_apply, count_ofFn]
theorem readSig_sigBytes {σ : Sig} (ct : σ.ct.length = 48) (z : size (centred σ.z) < 524288) (h : weight σ.h ≤ 55) :
    readSig (sigBytes σ) = σ := by
  have stock : Fips204.Stock Fips204.ml65 := .inr (.inl rfl)
  have count := weight_ofFn σ.h
  have e := (Fips204.sigDecode_sigEncode stock σ.ct
    (Vector.ofFn fun (i : Fin 5) => Vector.ofFn fun k => centred σ.z (finProdFinEquiv (i, k)))
    (Vector.ofFn fun (i : Fin 6) => Vector.ofFn fun k => σ.h (finProdFinEquiv (i, k))) ct (fun i j => by
      have := (Finset.le_sup (f := fun n => (centred σ.z n).natAbs) (mem_univ (finProdFinEquiv (m := 5) (i, j)))).trans_lt z
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
      show (-524288 : ℤ) < centred σ.z (finProdFinEquiv (m := 5) (i, j)) ∧ centred σ.z (finProdFinEquiv (m := 5) (i, j)) ≤ 524288
      omega) (count.trans_le h)).2
  have back {n α} (v : Vec n α) : Fips204.toVec (Vector.ofFn fun i : Fin n => Vector.ofFn fun k => v (finProdFinEquiv (i, k))) = v :=
    funext fun i => by
      simp only [Fips204.toVec, Fin.getElem_fin, Vector.getElem_ofFn]
      exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  rw [readSig, sigBytes, e]
  exact congrArg₂ (Sig.mk σ.ct) ((congrArg modq (back _)).trans (modq_centred _)) (back σ.h)
theorem readSig_assembled {H pk msg p W' pub y Z σ} (g : Gives H (assemble call pk msg p W' pub y Z) (some σ)) :
    readSig (sigBytes σ) = σ := by
  have e := g.unique (Gives.bind (Gives.bind (Gives.bind (Gives.bind (Gives.bind (.call _) (Gives.bind (.call _) (.pure _)))
    (Gives.bind (.call _) (.pure _))) (Gives.bind (.call _) (.pure _))) (.pure _)) (.pure _))
  split_ifs at e with ok
  obtain rfl := Option.some.inj e
  exact readSig_sigBytes (by rw [ok.1.2, take, List.length_take, List.length_ofFn]; rfl) (ok.1.1.trans (by norm_num)) ok.2
theorem PickIs.pickOf {s : online.SentV} {A w y} (h : PickIs s.pick A w y) : Code.pickOf s = y := by
  obtain ⟨o, ct, c⟩ := y
  obtain ⟨h1, -, h2, h3, -⟩ := h
  simp only [Code.pickOf, Pick.mk.injEq]
  exact ⟨Fin.ext (by rw [h1]; exact Nat.mod_eq_of_lt o.isLt), h2, funext fun j => h3.upto.2 j j.isLt⟩

namespace Code
variable (σ : Setup) {me : Fetched} (first : Bool) (k : Size) (pk : PK) (i : Slot) (D : Auth) (dw : Fin 768 → Fp)
theorem params_are : ParamsAre (params σ k) k := σ.holds (fun p => ParamsAre p k) (exists_params k)
theorem rows_are (d : KeyVec) : RowsAre (settingOf me true first k pk d dw i) (me.pub i) (rows σ me first k pk i) :=
  have h := σ.holds _ (exists_rows (settingOf me true first k pk 0 0 i) (me.pub i))
  ⟨h.digits, h.test, h.ties, h.cells, h.cover⟩
theorem ints_are {n : ℕ} (x : Fin n → ℤ) (h : size x ≤ 2 ^ 62) (hn : n ≤ 2 ^ 31 := by norm_num) :
    IntsAre (ints (ty := .I64) σ x).val x :=
  σ.holds (fun s : Slice I64 => IntsAre s.val x) (exists_intSlice x (h.trans_lt (by decide)) hn)
variable [X : Ext]
theorem key_is : KeyIs (key σ pk) pk := by
  obtain ⟨v, hv⟩ := exists_vecQ (scaleUp pk.t1) (by norm_num)
  obtain ⟨t, h1, h2⟩ := σ.holds (fun v : alloc.vec.Vec U32 => ∃ t, Below q v.val t ∧ high t = pk.t1) ⟨v, _, hv, high_scaleUp _⟩
  exact must_of (key_new (matrix_is σ pk.rho pk.A) h1 h2)
variable (fit : Fits me)
include fit
theorem hidden_is : hidden σ me first k pk i ⦃ r => Below q r.1.val (me.lifted first k i).1 ∧
    Below P r.2.val (packed pk.A (me.lifted first k i) - (me.batch.2.2 i).2.2) ⦄ :=
  (lifting me true first k pk 0 0 i _ (params_are σ k)).1 _ _ _ _ _ (key_is σ pk).1 (rows_are σ first k pk i 0 0) (sliceP σ _)
    (ints_are σ _ (fit i).1) (ints_are σ _ (fit i).2) (fit i).1 (fit i).2
theorem batchFirst_eq (l : Fp) (dealt D₀ : Auth) : batchFirst σ me first k pk l dealt D₀ ⦃ v =>
    v = me.batch.first (l • (dealt + D₀)) fun a => packed pk.A (me.lifted first k a) ⦄ := by
  refine spec_bind (load_eq σ first (kept_is σ first me) l dealt D₀) ?_
  rintro _ rfl
  refine spec_bind (mapM_eq (g := fun a => Field.dw.of (Pi.single a (packed pk.A (me.lifted first k a) - (me.batch.2.2 a).2.2)))
    (fun a => spec_bind (hidden_is σ first k pk a fit) fun r hr => spec.ret (by rw [readAs_eq hr.2])) _) ?_
  rintro _ rfl
  refine spec.ret (congrArg _ ?_)
  rw [Finset.sum_map_toList]
  exact (map_sum (AddMonoidHom.single Field.T .dw) _ _).symm.trans (congrArg _ (Finset.univ_sum_single _))
theorem sentW_is (d : KeyVec) : sentW σ me first k pk i dw ⦃ r => SentWIs (settingOf me true first k pk d dw i) r.1 ∧
    Below P r.2.val ((me.attempt first k pk.A i).openW first dw) ⦄ :=
  spec_bind (hidden_is σ first k pk i fit) fun _ hr =>
    spec_bind ((lifting me true first k pk d dw i _ (params_are σ k)).2.1 _ _ _ (rows_are σ first k pk i dw d) (fun _ => hr.1)
      (sliceP σ dw)) fun t ht => MoulinUnaided.openW _ t ht
theorem openW_eq : openW σ me first k pk i dw ⦃ v => v = Field.W.of ((me.attempt first k pk.A i).openW first dw) ⦄ :=
  spec_bind (sentW_is σ first k pk i dw fit 0) fun _ hr => spec.ret (by rw [readAs_eq hr.2])
omit X fit in
theorem values_take : Below P ((slice (ty := .U64) σ (authValues D)).val.take 2944) D.1.values := by
  have h := (sliceP σ (authValues D)).upto
  refine Upto.below ⟨by simp [h.1], fun j _ => ?_⟩
  have := j.isLt
  have e : ((slice (ty := .U64) σ (authValues D)).val.take 2944)[j.val]! = (slice (ty := .U64) σ (authValues D)).val[j.val]! := by
    rw [getElem!_pos _ _ (by simp [h.1]), getElem!_pos _ _ (by rw [h.1]; omega), List.getElem_take]
  rw [e]
  refine (h.2 ⟨j, by omega⟩ (by simp; omega)).congr ?_
  rw [authValues, append_left' _ _ (by omega), append_left' _ _ (by omega)]
  rfl
theorem openV_is {H} (hH : Reads H) {msg : Bytes} (hm : msg.length ≤ Usize.max) (W' : Fin 768 → Fp) :
    openV σ me first D k pk i dw msg W' ⦃ r => ∃ mu m, Gives H (digest call pk msg) mu ∧
      Gives H ((me.attempt first k pk.A i).openV first call k.row D.1 pk.A mu W') m ∧
      Option.Rel (fun r m => SentVIs (settingOf me true first k pk D.1 dw i) H mu W' m.1 r.1 ∧ Word r.2 m.2) r m ⦄ := by
  refine spec_bind (sentW_is σ first k pk i dw fit D.1) fun r hr => ?_
  refine spec_bind ((lifting me true first k pk D.1 dw i _ (params_are σ k)).2.2 _ _ (key_is σ pk) (values_take σ D)) fun l hl => ?_
  refine spec_bind (mu_spec hH (key_is σ pk) _) fun mu hmu => ?_
  rw [σ.holds (fun s : Slice U8 => bytes s.val = msg) (exists_message hm)] at hmu
  have hw := σ.holds (fun w : Array U64 768#usize => Below P w.val W') (exists_array p_fits W' rfl)
  exact spec_mono (MoulinUnaided.openV H hH _ _ l mu _ W' hr.1 hl hw) fun _ ⟨m, h1, h2⟩ => ⟨_, m, hmu, h1, h2⟩
omit fit
theorem gather_is {H} (hH : Reads H) {msg : Bytes} (hm : msg.length ≤ Usize.max) (pub W' Z) : gather σ k pk pub msg W' Z ⦃ r =>
    Gives H (do
      let mu ← digest call pk msg
      let p ← pick call pk.A mu (unpack W' + pubDigits k pk.A pub)
      p.mapM fun p => assemble call pk msg p W' (pubDigits k pk.A pub) (liftVec k.lift₁ pub.1 0) Z) r ⦄ := by
  let me : Fetched := { (default : Fetched) with pub := fun _ => pub }
  have lifts := lifting me false false k pk 0 0 0 _ (params_are σ k)
  have rows := rows_are (me := me) σ false k pk 0 0 0
  refine spec_bind (lifts.2.1 _ _ _ ⟨rows.digits, rows.test, rows.ties, rows.cells, rows.cover⟩ (by simp) (sliceP σ 0)) fun t ht => ?_
  refine spec_bind (MoulinUnaided.openW _ t ht) fun r hr => ?_
  refine spec_bind (lifts.2.2 _ _ (key_is σ pk) (values_take σ 0)) fun l hl => ?_
  refine spec_bind (mu_spec hH (key_is σ pk) _) fun mu hmu => ?_
  rw [σ.holds (fun s : Slice U8 => bytes s.val = msg) (exists_message hm)] at hmu
  have hw := σ.holds (fun w : Array U64 768#usize => Below P w.val W') (exists_array p_fits W' rfl)
  refine spec_bind (MoulinUnaided.openV H hH _ _ l mu _ W' hr.1 hl hw) ?_
  rintro o ⟨m, h1, h2⟩
  cases h2 with
  | none =>
    have g := gives_pick (H := H) pk.A (bytes mu.val) (unpack W' + pubDigits k pk.A pub)
    have e := Option.map_eq_none_iff.1 (h1.unique (g.bind (.pure _))).symm
    rw [e] at g
    exact spec.ret (hmu.bind (g.bind (.pure _)))
  | @some r' m h =>
    obtain ⟨s, v⟩ := r'
    refine spec_bind (MoulinUnaided.openCheck _ H _ W' m.1 s _ v m.2 h.1 (params_are σ k) h.2) fun c hc => ?_
    refine spec_bind (assembles H hH _ msg W' m.1 c.1 _ mu _ Z hc.1 (key_is σ pk) hmu
      (σ.holds (fun z : Array U64 1280#usize => Below P z.val Z) (exists_array p_fits Z rfl))) ?_
    rintro y ⟨y', g, e⟩
    refine spec.ret (hmu.bind (h.1.pick.gives.bind ?_))
    have : (y.map fun y => readSig (bytes y.val)) = y' := by
      rw [show (y.map fun y => readSig (bytes y.val)) = (y.map fun b => bytes b.val).map readSig by cases y <;> rfl, e]
      cases y' with
      | none => rfl
      | some σ' => exact congrArg some (readSig_assembled g)
    rw [this]
    exact g.map some
variable {c : Setting} {H mu W' p} {s : online.SentV} (h : SentVIs c H mu W' p s)
include h
theorem openCheck_eq (v' : Fp) :
    openCheck σ c.k s v' ⦃ y => y = Field.masked.of (c.a.openCheck c.k.row c.d p.c c.dw W' v') ⦄ :=
  spec_bind (MoulinUnaided.openCheck c H mu W' p s _ _ v' h (params_are σ c.k) (wordP σ v')) fun _ hr => spec.ret (by rw [readF_one hr.2])
theorem respond_eq (party : c.party) (me : Fetched) (v' : Fp) (σ' : F) (l : Fq) (dealt : Vec 5 Fq) (dq : Vec 5 ℤ) :
    respond σ me c.k s v' σ' l dealt dq ⦃ y => y = Field.z.of (c.a.respond p.c (l • (dealt + modq dq) + me.pads.2) σ') ⦄ := by
  refine spec_bind (sharings.2.1 _ _ _ _ _ (take_all (sliceQ σ dealt)) (sliceQ σ (modq dq))) fun sq hq => ?_
  refine spec_bind (loads.2.1 _ l sq.deref _ (wordQ σ l) (by simpa using hq)) fun ks hk => ?_
  refine spec_bind (MoulinUnaided.openCheck c H mu W' p s _ _ v' h (params_are σ c.k) (wordP σ v')) fun r hr => ?_
  rw [readAs_eq hk]
  refine spec_bind (MoulinUnaided.respond c H mu W' p r.1 _ σ' _ _ hr.1 party (σ.holds _ (exists_elt σ'))
    (σ.holds (fun x : Array U32 1280#usize => Below q x.val _) (exists_array q_fits _ rfl))) fun z hz => ?_
  exact spec.ret (by rw [readAs_eq hz])
end Code
end Refine.MoulinUnaided
