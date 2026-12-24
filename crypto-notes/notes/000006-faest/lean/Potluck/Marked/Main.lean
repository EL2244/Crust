import Potluck.Marked.Entropy
import Faest.QProof.TreeMuQ
import Faest.Proof.SimCount
import Faest.Proof.TreeMuValid
/-! The marked-key hybrid for a fixed hash function `H` and any function `g` of `(pub, a)`:
`hybrid_zero`, `marked_real`, `marked_ideal`, `hybrid_last`, and the query bounds. -/
namespace Faest.Quantum.Marked
open Ctx Enum
open Prog hiding pure bind
variable {C : Ctx} {α : Type}

variable (C) in
/-- A presignature in which the first `J` marked keys have uniform expansions. -/
def hybrid (J : Nat) (k : C.Key) (pk : PK C.P) : Prog C.O (C.Pub × Vector C.K 7) := do
  let ivpre ← bits 128
  let lbl ← C.label pk
  let iv ← C.hash .H4 (C.zH4 ivpre lbl) 128
  let uh ← C.uhash iv
  let r ← bits C.P.lam
  let f ← vec C.randomKeyOut (3 * C.P.L)
  C.presigFrom k pk lbl ivpre iv <| C.leafData <| C.outAt iv uh r (C.P.marked.take J) fun q => f.getD q (0, 0, 0)

/-- Draw `iv_pre` and hash it. -/
noncomputable def header (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (g : C.Pub × Vector C.K 7 → Rat)
    (F : BitVec 128 → BitVec (3 * C.P.lam) → (C.LeafData → Rat) → Rat) : Rat :=
  avg fun ivpre => (C.label pk).ev H fun lbl => (C.hash .H4 (C.zH4 ivpre lbl) 128).ev H fun iv => (C.uhash iv).ev H fun uh =>
    F iv uh fun x => (C.presigFrom k pk lbl ivpre iv x).ev H g

theorem header_avg {β : Type} [Enum β] (H k pk g) (F : β → _) :
    avg (fun b => header (C := C) H k pk g (F b)) = header H k pk g fun iv uh G => avg fun b => F b iv uh G := by
  simp only [header, ev_avg]; exact avg_comm _

theorem ev_outs (H : Fn C.P.M) (n f) : (vec (C.randomKeyOut (S := C.O)) n).ev H f = avg f :=
  EUnif.vec (fun H f => by simp only [randomKeyOut, bind_eq, pure_eq, ev_bind, ev_bits, ev_pure, avg_prod]) n H f

theorem ev_hybrid (H J k pk g) :
    (hybrid C J k pk).ev H g = header H k pk g fun iv uh => hyb iv uh (C.P.marked.take J) := by
  simp only [hybrid, header, hyb, avgF, bind_eq, ev_bind, ev_bits, ev_outs]

theorem hybrid_zero (hP : ParamsOK C.P) (hM : OK C.P) (H k pk g) :
    (hybrid C 0 k pk).ev H g = (C.freshPresig k pk).ev H fun p => g (p.pub, p.a) := by
  simp only [ev_hybrid, List.take_zero]
  unfold hyb
  simp only [avgF, leafData_nil hP hM, avg_const]
  rw [← header_avg]
  simp only [header, freshPresig, preSign, presigFrom, bind_eq, pure_eq, ev_bind, ev_bits, ev_pure]

theorem hybrid_last (hP : ParamsOK C.P) (hM : OK C.P) (hT : C.TablesOK) (hW : C.WtreeInjective) (H k pk)
    {g : C.Pub × Vector C.K 7 → Rat} (h0 : ∀ x, 0 ≤ g x) {N : Rat} (hN : ∀ pub, lsum elems (fun a => g (pub, a)) ≤ N) :
    (hybrid C C.nMarked k pk).ev H g ≤ N / 2 ^ (5 * C.P.lam) := by
  rw [ev_hybrid, nMarked, List.take_length]
  exact avg_le fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => hyb_entropy hP hM hT hW _ _ _ _ _ _ _ h0 hN

theorem take_next {J} (h : J < C.nMarked) : C.P.marked.take (J + 1) = C.P.marked.take J ++ [C.P.marked.getD J 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem lift_real (κ) (p : Prog C.O α) : (p.lift (S := C.O) C.prpRO).lift (C.qPrpRealOracle κ) = p := by
  rw [lift_lift]; exact lift_id p

theorem sim_ideal (p : Prog C.O α) (t) :
    (p.lift (S := C.O) C.prpRO).simulate C.qPrpIdealOracle t = p.bind fun a => .pure (a, t) := by
  rw [simulate_lift]
  exact (simulate_forward (S := C.O) (ask (S := C.O)) p t).trans (by rw [lift_id])

theorem join_enc (κ : C.Key) (iv t m) (pre post : List (Nat × Nat)) :
    join m pre.length ((pre ++ prgSet t m ++ post).map fun tj => C.E κ (ivAdd iv tj.1 tj.2)) = C.prg κ iv t m := by
  refine bv_ext fun i hi => ?_
  have : i / 128 < nblk m := by unfold nblk; omega
  rw [si_join_bit _ _ _ _ hi, prg_bit, List.getD_eq_getElem?_getD, List.getElem?_map, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by rwa [si_len])]
  simp [prgSet, this, hi]

/-- With AES under a uniform key, `markedPresig J` is hybrid `J`. -/
theorem marked_real (hP : ParamsOK C.P) (hM : OK C.P) {J} (hJ : J < C.nMarked) (H k pk g) :
    avg (fun κ => ((C.markedPresig J k pk).lift (C.qPrpRealOracle κ)).ev H g) = (hybrid C J k pk).ev H g := by
  rw [ev_hybrid]
  rw [show (fun iv uh => hyb (C := C) iv uh (C.P.marked.take J)) = _ from
    funext fun iv => funext fun uh => funext (hyb_real hP (hM.next J hJ)), ← header_avg, ← take_next hJ]
  refine avg_congr fun κ => ?_
  have e (iv) (l : List (Nat × Nat)) (f) :
      ((mapList (fun tj => ask (S := C.QPrpSig) (.prp (ivAdd iv tj.1 tj.2))) l).lift (C.qPrpRealOracle κ)).ev H f =
        f (l.map fun tj => C.E κ (ivAdd iv tj.1 tj.2)) := by
    rw [lift_mapList]; exact ev_mapList (fun _ _ _ => rfl) f
  have j1 (iv t m post) := join_enc κ iv t m [] post
  have j2 (iv t m t' m') := join_enc κ iv t m (prgSet t' m') []
  simp only [List.length_nil, List.nil_append, List.append_nil, si_len] at j1 j2
  simp only [markedPresig, bind_eq, ↓lift_real, lift_bind, lift_bits, ev_bind, ev_bits, ev_outs, e, j1, j2]
  rfl

/-- The price of replacing 32 distinct blocks by independent ones. -/
def gamma : Rat := ((2 ^ 128 : Rat) / (2 ^ 128 - (32 : Nat))) ^ 32

theorem gamma_range : 1 ≤ gamma ∧ gamma ≤ 1 + 1 / 2 ^ 117 := by decide +kernel

theorem ev_embed {m} (H : Fn m) (p : Prog Sig.empty α) (f) : (p.embed : Prog (RO m) α).ev H f = p.expect f := by
  induction p with
  | pure a => rfl
  | unif n k ih => rw [expect_unif]; exact avg_congr ih
  | query q => exact nomatch q

theorem perm_blocks (H : Fn C.P.M) (iv) {t t' m m'} (ht : t < t') (ht' : t' < 2 ^ 32) (hm : nblk m + nblk m' ≤ 32)
    {G : BitVec m → BitVec m' → Rat} (hG : ∀ x y, 0 ≤ G x y) :
    ((mapList (fun tj => ask (S := C.QPrpSig) (.prp (ivAdd iv tj.1 tj.2))) (prgSet t m ++ prgSet t' m')).simulate
      C.qPrpIdealOracle []).ev H (fun r => G (join m 0 r.1) (join m' (nblk m) r.1)) ≤ gamma * avg fun x => avg (G x) := by
  have hl : (prgSet t m ++ prgSet t' m').length = nblk m + nblk m' := by simp [si_len]
  have hn := prgSet_append_nodup (Nat.ne_of_lt ht) m m'
  have hb : ∀ x ∈ prgSet t m ++ prgSet t' m', x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32 := by
    intro x hx; simp only [List.mem_append, mem_prgSet] at hx; omega
  generalize prgSet t m ++ prgSet t' m' = l at hl hn hb
  rw [show mapList (fun tj : Nat × Nat => ask (S := C.QPrpSig) (.prp (ivAdd iv tj.1 tj.2))) l =
    (mapList (fun tj : Nat × Nat => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) l).lift (S := PrpSig) C.inj by
      rw [lift_mapList]; rfl, sim_inj_ideal, ev_embed]
  refine Rat.le_trans (pi_perm_list (fun tj : Nat × Nat => ivAdd iv tj.1 tj.2) (n := 32) (by decide) l [] ?_ (fun _ _ => rfl)
    (by simp; omega) (fun b => G (join m 0 b) (join m' (nblk m) b)) fun _ => hG _ _) ?_
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb' h e => h ?_) hn
    have := pi_ivAdd_inj iv (hb a ha).1 (hb a ha).2 (hb b hb').1 (hb b hb').2 e
    exact Prod.ext this.1 this.2
  · rw [show mapList (fun _ => bits 128) l = unifSet l from rfl, si_two l m m' (by omega)]
    exact Rat.mul_le_mul_of_nonneg_right (pi_pow_mono (by decide +kernel) (by omega))
      (avg_nonneg fun _ => avg_nonneg (hG _))

/-- With a random permutation, it is hybrid `J + 1` up to the factor `gamma`. -/
theorem marked_ideal (hM : OK C.P) {J} (hJ : J < C.nMarked) (H k pk) {g : C.Pub × Vector C.K 7 → Rat} (h0 : ∀ x, 0 ≤ g x) :
    ((C.markedPresig J k pk).simulate C.qPrpIdealOracle []).ev H (fun r => g r.1) ≤
      gamma * (hybrid C (J + 1) k pk).ev H g := by
  obtain ⟨hlt, -, -, -, h1, h2⟩ := hM.next J hJ
  simp only [ev_hybrid, header, markedPresig, bind_eq, simulate_bind, sim_ideal, simulate_bits, ev_bind, ev_bits, ev_pure, ev_outs]
  rw [← avg_mul_left]
  refine avg_mono fun ivpre => ?_
  iterate 3 rw [← ev_mul_left]; refine ev_mono _ _ fun _ => ?_
  rename_i lbl iv uh
  rw [← hyb_ideal hlt, ← avg_keyOut (uh := uh) (C.P.marked.getD J 0)]
  exact perm_blocks H iv h1 h2 hM.blocks
    (G := fun s t => mid iv uh (C.P.marked.take (J + 1)) (C.P.marked.getD J 0)
      (fun x => (C.presigFrom k pk lbl ivpre iv x).ev H g) (C.keyOut uh (C.P.marked.getD J 0) s t))
    fun _ _ => avg_nonneg fun _ => avg_nonneg fun _ => ev_nonneg _ _ h0

/-- Adding up the steps. `P J` is the value in hybrid `J`, and `I J` that with a random permutation. -/
theorem chain {n : Nat} {P I : Nat → Rat} {η : Rat} (hη : 0 ≤ η) (h : ∀ J, J < n → I J ≤ gamma * P (J + 1)) :
    P 0 ≤ ((1 + η) * gamma) ^ n * (P n + sumTo n fun J => max 0 (P J - (1 + η) * I J)) :=
  chain_le (Rat.le_trans gamma_range.1 (pi_one_le_mul (by grind) (by have := gamma_range.1; grind)))
    (fun _ => by grind) n fun J hJ => le_of_adv hη gamma_range.1 (h J hJ)

theorem factor_le {n : Nat} (h : n ≤ 207) : ((1 + 1 / 2 ^ 14) * gamma) ^ n ≤ 51 / 50 ∧ ((1 + 0) * gamma) ^ n ≤ 101 / 100 := by
  have key (c b : Rat) (h1 : 1 ≤ c) (h2 : c ≤ b) : c ^ n ≤ b ^ 207 := by
    refine Rat.le_trans ?_ (pi_pow_mono (Rat.le_trans h1 h2) h)
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Rat.pow_succ, Rat.pow_succ]
      exact mul_le_mul' ih h2 (by grind) (Rat.pow_nonneg (by grind))
  exact ⟨Rat.le_trans (key _ (1 + 1 / 16000) (by decide +kernel) (by decide +kernel)) (by decide +kernel),
    Rat.le_trans (key _ (1 + 1 / 32000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)⟩

/-! ## Query bounds -/

theorem zero_bind {S : Sig} {β : Type} {p : S.Q → Bool} {a : Prog S α} {f : α → Prog S β} {n} (h : a.AtMost p 0)
    (hf : ∀ x, (f x).AtMost p n) : (a.bind f).AtMost p n := by simpa using h.bind hf

theorem marked_prp_queries (hM : OK C.P) (J k pk) : (C.markedPresig J k pk).AtMost QPrpQ.isPrp 32 := by
  have z {α : Type} (p : Prog C.O α) : (p.lift (S := C.O) C.prpRO).AtMost QPrpQ.isPrp 0 :=
    atMost_lift_zero (fun q => atMost_ask (S := C.QPrpSig) (p := QPrpQ.isPrp) (.ro q)) p
  refine zero_bind (atMost_bits _ 0) fun _ => zero_bind (z _) fun _ => zero_bind (z _) fun iv => zero_bind (z _) fun _ => ?_
  refine ((atMost_mapList (n := 1) fun (tj : Nat × Nat) _ =>
    atMost_ask (S := C.QPrpSig) (p := QPrpQ.isPrp) (.prp (ivAdd iv tj.1 tj.2))).bind fun _ => z _).mono ?_
  simpa [si_len] using hM.blocks

variable (C) in
/-- The hash queries of one presignature. -/
def hashCost : Tag → Nat
  | .H1 => C.P.tau + 1
  | .H5 => 2 * C.P.nmult
  | .Hlbl | .H4 | .H0 | .H21 | .H22 => 1
  | _ => 0

/-- `p` is the test for the hash queries with tag `t`, for example `isPrpRO t`. -/
theorem marked_hash_queries (t : Tag) {p : QPrpQ → Bool} (h1 : ∀ q, p (.ro q) = decide (q.tag = t)) (h2 : ∀ x, p (.prp x) = false)
    (J k pk) : (C.markedPresig J k pk).AtMost p (hashCost C t) := by
  have z {α : Type} {a : Prog C.O α} {n} (h : a.AtMost (S := C.O) (hasTag t) n) : (a.lift (S := C.O) C.prpRO).AtMost p n :=
    h.lift fun q => by have := atMost_ask (S := C.QPrpSig) (p := p) (.ro q); rwa [h1] at this
  have o : (C.randomKeyOut (S := C.O)).AtMost (hasTag t) 0 :=
    zero_bind (atMost_bits _ 0) fun _ => zero_bind (atMost_bits _ 0) fun _ => (atMost_bits _ 0).map _
  have b (lbl ivpre iv out) : (C.presigFrom k pk lbl ivpre iv (C.leafData out)).AtMost (hasTag t)
      ((C.P.tau + 1) * tg .H1 t + (C.P.nmult * (tg .H5 t + tg .H5 t) + (tg .H21 t + tg .H22 t))) := by
    refine ((atMost_hashComs ..).bind fun _ => (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ =>
      (atMost_hash ..).map _).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
    simp [leafData, labels_length]
  have m (iv) (l : List (Nat × Nat)) : (mapList (fun tj => ask (S := C.QPrpSig) (.prp (ivAdd iv tj.1 tj.2))) l).AtMost p 0 :=
    atMost_mapList (n := 0) fun tj _ => by
      have := atMost_ask (S := C.QPrpSig) (p := p) (.prp (ivAdd iv tj.1 tj.2)); rwa [h2] at this
  refine zero_bind (atMost_bits _ 0) fun _ => AtMost.mono (AtMost.bind (z (atMost_hash ..)) fun _ =>
    AtMost.bind (z (atMost_hash ..)) fun iv => AtMost.bind (z (atMost_uhash ..)) fun _ => zero_bind (m iv _) fun _ =>
    z (zero_bind (atMost_bits _ 0) fun _ => zero_bind (atMost_vec0 o _) fun _ => b _ _ _ _)) ?_
  cases t <;> simp [tg, hashCost, Nat.mul_comm]

end Faest.Quantum.Marked
