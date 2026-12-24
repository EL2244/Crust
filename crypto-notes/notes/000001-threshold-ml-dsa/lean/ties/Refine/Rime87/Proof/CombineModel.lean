import Refine.Rime87.Statement.Coordinator
import Refine.Rime87.Proof.SteerModel
import Refine.Rime87.Proof.Transform
import Rime.Mldsa87.Standard.Proof
/-! # The model's Combine and FIPS 204's Assemble and Verify -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Combine
variable [Form]
set_option linter.unusedSectionVars false
open Classical Finset Common Refine.Mldsa
open Fips204 (toVec ml87 Rq R Xof)
variable {n : ℕ} {α : Type}

theorem toVec_polys (v : Vec n α) : toVec (polys v) = v := funext fun i => by
  simp only [toVec, polys, Fin.getElem_fin, Vector.getElem_ofFn]; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
theorem polys_toVec (v : Vector (Vector α 256) n) : polys (toVec v) = v := Vector.ext fun i hi => Vector.ext fun j hj => by
  have e := finProdFinEquiv.symm_apply_apply ((⟨i, hi⟩, ⟨j, hj⟩) : Fin n × Fin 256)
  have e1 := congrArg (·.1.val) e; have e2 := congrArg (·.2.val) e
  simp only [finProdFinEquiv_symm_apply] at e1 e2
  simp only [polys, toVec, Vector.getElem_ofFn, Fin.getElem_fin, e1, e2]
theorem toVec_inj {u v : Vector (Vector α 256) n} : toVec u = toVec v ↔ u = v :=
  ⟨fun h => by rw [← polys_toVec u, h, polys_toVec], fun h => h ▸ rfl⟩
/-- The matrix whose transform is B. -/
def toMat (B : Vector (Vector Rq 7) 8) : Mat := fun r s k => (Fips204.intt B[r][s])[k]
theorem toPK_encode (k : PK) {B : Vector (Vector Rq 7) 8} (h : toMat B = k.A) : Standard.keyOf k.encode B = k :=
  (Fips204.Mldsa87.key_back k B h.symm).2
theorem weight_toVec (h : Vector Fips204.R2 8) : #{p | toVec h p} = Fips204.weight h := by
  rw [Fips204.weight_eq_card]
  refine Finset.card_equiv finProdFinEquiv.symm fun x => ?_
  rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  rfl

/-- Assemble after its samplers is Combine, encoded. -/
theorem on_combine (k : PK) (t : Vec 8 Fq) (ht : k.t1 = high t) {B : Vector (Vector Rq 7) 8} (hB : toMat B = k.A) (c : R) (ct : Bytes)
    (z : Vec 7 Fq) (w1 : Vec 8 (ZMod 16)) : assembleOn ml87 B c k.encode ct (polys z) (polys fun i => ((w1 i).val : ℤ)) =
      (combine k.A t w1 ct c.get z).map sigBytes := by
  have hz : Common.modq (toVec (Fips204.centre (polys z))) = z := by
    rw [Fips204.toVec_eq, ← Fips204.flat_modq, Fips204.modq_centre, ← Fips204.toVec_eq, toVec_polys]
  have hv : toVec (Fips204.approximation ml87 B (Fips204.centre (polys z)) c (Fips204.pkDecode ml87 k.encode).2) =
      k.A.app z - scale c.get fun i => ((high t i).val * 2 ^ 13 : Fq) := by
    rw [Fips204.approximation, Fips204.toVec_sub, ← Fips204.Mldsa87.app_toMat k.encode, ← Fips204.Mldsa87.scale_toPK B, toPK_encode k hB, hz, ht]
  unfold assembleOn combine
  generalize Fips204.approximation ml87 B _ c _ = v at hv
  rw [← hv]
  have use (b r) : Fips204.useHint ml87 b r = (useHint b r).val := Fips204.useHint_eq rfl b r
  have cast (a b : ZMod 16) : ((a.val : ℤ) = b.val) ↔ a = b := by rw [Nat.cast_inj]; exact (ZMod.val_injective 16).eq_iff
  have hh : toVec (Fips204.hintFor ml87 (polys fun i => ((w1 i).val : ℤ)) v) = fun p => decide (useHint false (toVec v p) ≠ w1 p) := by
    funext p
    have := congrFun (toVec_polys fun i => ((w1 i).val : ℤ)) p
    simp only [toVec, Fin.getElem_fin] at this
    simp only [toVec, Fips204.hintFor, Fin.getElem_fin, Vector.getElem_zipWith, this,
      show ∀ r, Fips204.highBits ml87 r = Fips204.useHint ml87 false r by simp [Fips204.highBits, Fips204.useHint], use, ne_eq, cast]
    exact decide_eq_decide.2 Iff.rfl
  have c1 : Vector.zipWith (Vector.zipWith (Fips204.useHint ml87)) (Fips204.hintFor ml87 (polys fun i => ((w1 i).val : ℤ)) v) v =
      polys (fun i => ((w1 i).val : ℤ)) ↔ ∀ p, useHint (decide (useHint false (toVec v p) ≠ w1 p)) (toVec v p) = w1 p := by
    rw [← toVec_inj, toVec_polys, funext_iff]
    refine forall_congr' fun p => ?_
    have := congrFun hh p
    simp only [toVec, Fin.getElem_fin] at this
    simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith, this, use, cast]
  have c2 : Fips204.norm (Fips204.centre (polys z)) = size (centred z) := by
    rw [Fips204.norm_eq_size, Fips204.flat_centre, ← Fips204.toVec_eq, toVec_polys]
  have c3 := weight_toVec (Fips204.hintFor ml87 (polys fun i => ((w1 i).val : ℤ)) v)
  have c4 : Fips204.centre (polys z) = polys (centred z) := by
    rw [← toVec_inj, toVec_polys, Fips204.toVec_eq, Fips204.flat_centre, ← Fips204.toVec_eq, toVec_polys]
  rw [hh] at c3
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, c1, c2, ← c3]
  rw [apply_ite (Option.map sigBytes), Option.map_some, sigBytes, ← c4]
  refine if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩ ?_ rfl
  exact congrArg (fun h => some (Fips204.sigEncode ml87 ct _ h)) (toVec_inj.1 (hh.trans (toVec_polys _).symm))

/-- Where RejNTTPoly ends within its bound, it gives what the model reads from 1,344 bytes. -/
theorem rej_out (X : Xof) (y : Bytes) {a : Rq} (e : Fips204.rejNTTPoly X used y = some a) :
    Vector.ofFn (Wide.rej (Encoding.Stream.cut (X.G y) 0 1344)) = a := by
  set x : Wide.Stream := Encoding.Stream.cut (X.G y) 0 1344
  let f (t : ℕ) := Fips204.coeffFromThreeBytes (X.G y (3 * t)) (X.G y (3 * t + 1)) (X.G y (3 * t + 2))
  have one (j : Fin 448) : f j = if Wide.triple x j < q then some (Wide.triple x j : Fq) else none := by
    have b (e : Fin 3) : Wide.byte x j e = (X.G y (3 * j + e)).val := by simp [Wide.byte, x, Encoding.Stream.cut]
    have := (X.G y (3 * j + 2)).isLt
    have t : Wide.triple x j = 2 ^ 16 * (if (X.G y (3 * j + 2)).val > 127 then (X.G y (3 * j + 2)).val - 128 else (X.G y (3 * j + 2)).val) +
        2 ^ 8 * (X.G y (3 * j + 1)).val + (X.G y (3 * j)).val := by
      rw [Wide.triple, b, b, b]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]; split_ifs <;> omega
    rw [t]; exact Fips204.coeffFromThreeBytes_form ..
  have all : (List.range 448).filterMap f = (Wide.taken x).map fun j => (Wide.triple x j : Fq) := by
    rw [← List.map_coe_finRange_eq_range, List.filterMap_map, Wide.taken]
    simp only [Function.comp_def, one]
    induction List.finRange 448 with
    | nil => rfl
    | cons j l ih => by_cases c : Wide.triple x j < q <;> simp [List.filterMap_cons, List.filter_cons, c, ih]
  have := Fips204.first256_prefix (l' := (List.range 448).filterMap f)
    ((List.prefix_iff_eq_take.2 (by rw [List.length_range, List.take_range]; rfl) : List.range 336 <+: List.range 448).filterMap f) e
  rw [all, Fips204.first256] at this
  (rewrite [Wide.rej_fun]; beta_reduce)
  generalize Wide.taken x = L at this
  split at this
  · rename_i l
    rw [← Option.some.inj this]
    refine congrArg Vector.ofFn (funext fun k => ?_)
    have hk : k.val < L.length := by have := k.isLt; simp only [List.length_map] at l; omega
    simp [List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD]
  · cases this
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ)
theorem matrix_out (rho : Key) {B : Vector (Vector Rq 7) 8} (e : Fips204.expandA ml87 (xof O) used rho.bytes = some B) :
    toMat B = O.matrix rho := by
  funext r s k
  have := rej_out (xof O) _ ((Fips204.every_eq_some _ _).1 ((Fips204.every_eq_some _ _).1 e r) s)
  have b : rho.bytes ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1 = spotBytes (rho, r, s) := by
    simp [spotBytes, Fips204.integerToBytes]
  rw [b] at this
  rw [toMat, ← this, ← Transform.ntt_intt, Fips204.intt_ntt]
  exact Vector.getElem_ofFn ..
/-- A challenge of 60 places comes from a run of SampleInBall that ends within 256 bytes. -/
theorem ball_in (X : Xof) (ct : Bytes) (h : admissible (sampleInBall (X.out ct))) :
    ∃ c, Fips204.sampleInBall ml87 X used ct = some c ∧ c.get = sampleInBall (X.out ct) := by
  cases e : Fips204.sampleInBall ml87 X used ct with
  | some c => exact ⟨c, rfl, (Fips204.Mldsa87.ball_out le_rfl e).symm⟩
  | none =>
    exfalso
    have same (k : Fin 256) : sampleInBall (X.out ct) k = (Fips204.ballAfter 60 (X.H ct) 256).1 k := by
      have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
        List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
          fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Fips204.Xof.out, one_mul]
      unfold sampleInBall Fips204.ballAfter
      rw [l]
      generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
      refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 196) L).1 k) ?_
      funext ⟨c, i⟩ j
      unfold Fips204.ballStep
      by_cases h : i < 256 ∧ j.val ≤ i
      · have e2 : X.out ct (Fin.ofNat 256 ((i - 196) / 8)) = X.H ct ((i - (256 - 60)) / 8) :=
          congrArg (X.H ct) (Nat.mod_eq_of_lt (by omega))
        simp only [if_pos h, e2]
      · simp only [h, if_false]
    have w : (∀ k, ((Fips204.ballAfter 60 (X.H ct) 256).1 k).natAbs ≤ 1) ∧
        ∑ k ∈ range 256, ((Fips204.ballAfter 60 (X.H ct) 256).1 k).natAbs + (256 - 60) = (Fips204.ballAfter 60 (X.H ct) 256).2 :=
      by
        unfold Fips204.ballAfter
        generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
        exact Fips204.ballStep_weight 60 (X.H ct) L (fun _ => 0, 256 - 60) (by simp) (by simp) (by simp)
    have iff := Fips204.sampleInBall_eq_some (p := ml87) (X := X) (b := used) (show 60 ≤ 64 by omega) ct
    rw [show ml87.tau = 60 from rfl, show used.ball = 256 from rfl] at iff
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, same] at h
    generalize Fips204.ballAfter 60 (X.H ct) 256 = s at w iff h
    have sum : ∑ k ∈ range 256, (s.1 k).natAbs = 60 := by
      rw [← Fin.sum_univ_eq_sum_range fun k => (s.1 k).natAbs, ← h.1.2, card_filter]
      refine sum_congr rfl fun k _ => ?_
      have := w.1 k
      split_ifs with c <;> omega
    have := (iff (Vector.ofFn fun k => s.1 k)).2 ⟨by omega, fun k => Vector.getElem_ofFn ..⟩
    rw [e] at this; cases this
theorem least_mem {l : List α} {f : α → ℤ} {x : α} (h : least l f = some x) : x ∈ l := by
  have : ∀ (l : List α) (b : Option α), l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) b = some x →
      x ∈ l ∨ b = some x := fun l => by
    induction l with
    | nil => exact fun b e => .inr e
    | cons a l ih =>
      intro b e
      obtain e | e := ih _ e
      · exact .inl (.tail _ e)
      · cases b with
        | none => cases e; exact .inl (.head _)
        | some b => simp only [Option.elim_some, Option.some.injEq] at e; split_ifs at e <;> subst e <;> simp
  exact (this l none h).resolve_right nofun
theorem value_hash (v : Unit) (y : Bytes) : value (oracle O) v (hf y) = (xof O).out y := by
  funext i; show O.shake256 y (0 + i) = _; rw [Nat.zero_add]; rfl
variable (g : Group (G φ κ)) (d : Desk φ κ) (k : Fin ρ.K) {x : Pick}
/-- A pick is the point of one candidate, with its hash and an admissible challenge. -/
theorem pick_facts (h : d.pick O g k = some x) : ∃ j, admissible x.c ∧
    x = pickOf (xof O).out (d.mu O g) ((cells g.A ρ.hidden (d.opened k)).w1 j) := by
  rw [Desk.pick, value_steer, funext (value_hash O ()), steerAt_eq] at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨j, by simpa using (List.mem_filter.1 (least_mem hj)).2, rfl⟩
theorem mu_eq : d.mu O g = (xof O).h ((xof O).h g.pk.encode 64 ++ format d.ctx d.msg) 64 := by
  simp only [Desk.mu, digest, value_bind, value_pure, value_hash, Fips204.take_out _ (show 64 ≤ 256 by decide)]
theorem combined_eq {j : Fin 8} (h : x.point = d.mu O g ++ w1Encode ((cells g.A ρ.hidden (d.opened k)).w1 j)) (z : Vec 7 Fq) :
    d.combined O g k x z = combine g.A g.key ((cells g.A ρ.hidden (d.opened k)).w1 j) x.ctilde x.c
      (z + shiftOf (cells g.A ρ.hidden (d.opened k)).shift) := by
  unfold Desk.combined
  dsimp only
  obtain ⟨j', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, decide_eq_true h⟩ :
    ((List.finRange 8).find? fun j => decide (x.point = d.mu O g ++ w1Encode ((cells g.A ρ.hidden (d.opened k)).w1 j))).isSome)
  have := List.find?_some e
  rw [decide_eq_true_eq] at this
  rw [e, Option.bind_some, w1Encode_injective (List.append_cancel_left (this.symm.trans h))]
theorem w1Encode_polys (w : Vec 8 (ZMod 16)) : Fips204.w1Encode ml87 (polys fun i => ((w i).val : ℤ)) = w1Encode w := by
  obtain ⟨r, hr⟩ : ∃ r : ZMod 16 → Fq, ∀ a, useHint false (r a) = a := ⟨fun a => (a.val * 523776 : ℕ), by decide +kernel⟩
  have := Fips204.Mldsa87.w1Encode_toVec (polys fun _ => false) (polys fun i => r (w i))
  simp only [toVec_polys, hr] at this
  rw [← this]; congr 1
  refine toVec_inj.1 ?_
  rw [toVec_polys]; funext p
  have a := congrFun (toVec_polys (n := 8) fun _ => false) p; have b := congrFun (toVec_polys fun i => r (w i)) p
  simp only [toVec, Fin.getElem_fin] at a b
  simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith, a, b, Fips204.useHint_eq (p := ml87) rfl, hr]
theorem assemble_on {X : Xof} {pk ct z w1 B c} (hB : Fips204.expandA ml87 X used (Fips204.pkDecode ml87 pk).1 = some B)
    (hc : Fips204.sampleInBall ml87 X used ct = some c) : Fips204.assemble ml87 X used pk ct z w1 = assembleOn ml87 B c pk ct z w1 := by
  rw [Fips204.assemble_eq, hB, hc, assembleOn]
  simp only [Option.bind_some]
  generalize Fips204.approximation ml87 B _ c _ = v
  generalize ml87.gamma1 - ml87.beta = m
  generalize Vector.zipWith (Vector.zipWith (Fips204.useHint ml87)) _ v = u
  generalize Fips204.weight _ = a
  generalize Fips204.norm _ = b
  by_cases h1 : b < m <;> by_cases h2 : u = w1 <;> by_cases h3 : a ≤ ml87.omega <;> simp [h1, h2, h3, not_le.2, not_lt.2, le_of_not_gt, lt_of_not_ge]
theorem assembles : Assembles := by
  intro φ ρ κ O g d k x z hA hc hx
  obtain ⟨j, ad, ex⟩ := pick_facts O g d k hx
  rw [Desk.signature, combined_eq O g d k (congrArg Pick.point ex)]
  generalize cells g.A ρ.hidden (d.opened k) = C at ex ⊢
  have e1 : x.ctilde = take 64 ((xof O).out (d.mu O g ++ w1Encode (C.w1 j))) := by rw [ex, pickOf]
  have e2 : x.c = sampleInBall ((xof O).out x.ctilde) := by rw [e1, ex, pickOf]
  clear ex
  refine ⟨fun s hs => ?_, fun full => ?_⟩
  · simp only [combine, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := hs
    simp only [Fin.getElem_fin, Vector.getElem_ofFn] at h2 h3
    simp only [accepts, verify, recompute, value_bind, value_pure, value_hash, Fin.getElem_fin, Vector.getElem_ofFn, ← e2]
    exact ⟨⟨h1, e1.trans (congrArg (fun w => take 64 ((xof O).out (d.mu O g ++ w1Encode w))) (funext h2).symm)⟩, h3⟩
  · obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 full
    obtain ⟨c, e, ec⟩ := ball_in (xof O) x.ctilde (e2 ▸ ad)
    have rho : (Fips204.pkDecode ml87 g.pk.encode).1 = g.rho.bytes := by
      exact Fips204.Mldsa87.rho_encode g.pk
    have on := on_combine g.pk g.key rfl ((matrix_out O _ hB).trans hA.symm) c x.ctilde (z + shiftOf C.shift) (C.w1 j)
    rw [ec, ← e2] at on
    cases hs : (combine g.A g.key (C.w1 j) x.ctilde x.c (z + shiftOf C.shift)).map sigBytes with
    | none => rfl
    | some s =>
    refine Option.filter_some_pos (decide_eq_true ?_)
    have := Fips204.assembleSound ml87 (.inr (.inr rfl)) (xof O) used g.pk.encode (d.mu O g) _ (polys (z + shiftOf C.shift))
      (polys fun i => ((C.w1 j i).val : ℤ)) s g.pk.length_encode (by rw [w1Encode_polys, e1]; exact Fips204.take_out (m := 64) _ (by omega))
      ((assemble_on (rho ▸ hB) e).trans (on.trans hs))
    rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, show Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes d.ctx.length 1 ++
      d.ctx ++ d.msg = format d.ctx d.msg by simp [Fips204.integerToBytes, format], ← mu_eq, this]; rfl
end Rime.Mldsa87.MaskedForm.Tie.Combine
