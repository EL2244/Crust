import Potluck.BlackBox.Serve
import Potluck.Single.Detach
/-! From the real game to a signer with a pool of presignatures (game G₁ of the paper). -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig play realPlay realSigner epsIv)
variable {C : Ctx} {α ι τ : Type} {N m : Nat} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat}

theorem EH_div (l) (F : Hash m → Rat) (c : Rat) : EH l (fun H => F H / c) = EH l F / c := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih => simp only [EH, ih, avg_div]

theorem Mean.avg [Enum ι] {F : ι → Hash m → Rat} {x : ι → Rat} (h : ∀ i, Mean (F i) (x i)) :
    Mean (fun H => avg (F · H)) (avg x) :=
  (Mean.lsum h Enum.elems).imp fun _ e l hl => by unfold Faest.avg; rw [EH_div, e l hl]

theorem probMixed_keyGen (H₀ : Hash C.P.M) (g : C.Key × PK C.P → Prog C.O Bool) :
    probMixed H₀ (C.keyGen.bind g) = (C.keyGen (S := Sig.empty)).expect fun kp => ex (mixed H₀ (g kp)) fun b => ind (b = true) := by
  rw [probMixed_eq, ex, mixed, lift_bind, wp_bind]; rfl

def preBody (strong : Bool) (A : C.PreForger) (k : C.Key) (pk : PK C.P) : Prog C.O Bool :=
  ((A pk).simulate (C.preOracles k pk) {}).bind fun r => (C.verifyBits' pk r.1.1 r.1.2).bind fun ok =>
    .pure (ok && C.isFresh strong r.2.signed r.1.1 r.1.2)

theorem preGame_eq (strong) : C.preGame strong A = C.keyGen.bind fun kp => preBody strong A kp.1 kp.2 := by
  simp only [Ctx.preGame, preBody, bind_eq, pure_eq]

def Wins (k : C.Key) (o : Single.Outcome C) : Prop := o.won = true ∨ k ∈ o.guesses

open Single Single.Detach in
theorem detach_from (hC : C.OK) (hA : C.PreBounded A q qs qp) (strong k pk) {c : Cache C.P.M}
    (hc : ∀ e ∈ c, isRandom e.1.tag = false) :
    wp (preBody strong A k pk) c (fun r => ind (r.1 = true)) ≤
      wp (realPlay C strong A k pk) c (fun r => ind (Wins k r.1)) + epsIv C q qs := by
  simp only [preBody, Wins, realPlay, play, bind_eq, pure_eq, lift_bind, lift_pure, Detach.lift_viaRO, lift_simulate,
    Detach.lift_serve, wp_bind, wp_pure]
  refine Rat.le_trans (sim_le (F := fun r => wp (C.verify' pk r.1.1.1 (Signature.read C.P r.1.1.2)) r.2 fun v =>
      ind ((v.1 && C.isFresh strong r.1.2.signed r.1.1.1 (Signature.read C.P r.1.1.2).toBits) = true ∨ k ∈ r.1.2.guesses))
    hC.params (fun _ => wp_le _ _ fun _ => ind_le_one _) (fun _ => wp_nonneg _ _ fun _ => ind_nonneg _)
    (fun r hr => ?_) (fun a s b L c d hc hs => ?_) qs (A pk) qs [] {} {} c c (hA pk).2.1 (by simp)
    ⟨fun _ _ => rfl, fun _ _ => lookup_eq_none_iff'.2 fun _ h => (nomatch hc _ h), fun _ _ h => by cases h⟩ ⟨rfl, fun _ h => (nomatch h), fun _ => by simp⟩ rfl) ?_
  · simp only [ind_true (Or.inr hr), wp_const, Rat.le_refl]
  · simp only [Ctx.verifyBits']
    cases e : Signature.parse C.P a.2 with
    | none =>
      simp only [wp_pure]
      rw [ind_false (by simp)]
      exact wp_nonneg _ _ fun _ => ind_nonneg _
    | some σ =>
      have e' : a.2 = σ.toBits := by have := Signature.parse_eq_some.1 e; simp only [this]
      simp only [e', Signature.read_toBits, hs]
      exact hc.step ((det_verify _ _ _).toOpen L) fun _ _ _ _ => ind_mono Or.inl
  · rw [← wp_const ((A pk).simulate (Detach.ideal k pk) {}) c (epsIv C q qs), ← wp_add]
    refine wp_mono_on (run_count .H7 (ideal_H7 ((hA pk).1 .H7) _) c) fun r hr => ?_
    have h0 : count .H7 c = 0 := List.countP_eq_zero.2 fun e he h => by
      have := hc e he; rw [of_decide_eq_true h] at this; cases this
    rw [h0] at hr
    have h1 : (seeds r.2).length ≤ q .H7 := by simpa [seeds, count, List.countP_eq_length_filter] using hr
    simp only [pay, lsum_nil, Rat.add_zero]
    refine Rat.add_le_add_left.2 ?_
    rw [epsIv, Rat.div_def, Rat.mul_assoc, ← Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_left
      (div_le_div_right' (Detach.two_pow_nonneg _) (Rat.add_le_add_right.2 (Rat.natCast_le_natCast.2 h1))) Rat.natCast_nonneg

theorem detach_mixed (hC : C.OK) (hA : C.PreBounded A q qs qp) (H₀ strong k pk) :
    ex (mixed H₀ (preBody strong A k pk)) (fun b => ind (b = true)) ≤
      ex (mixed H₀ (realPlay C strong A k pk)) (fun o => ind (Wins k o)) + epsIv C q qs := by
  rw [ex_mixed H₀ (List.subset_append_left (Transfer.queries (preBody strong A k pk)) (Transfer.queries (realPlay C strong A k pk))),
    ex_mixed H₀ (List.subset_append_right (Transfer.queries (preBody strong A k pk)) (Transfer.queries (realPlay C strong A k pk)))]
  refine detach_from hC hA strong k pk fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  simpa using (List.mem_filter.1 hx).2

abbrev Seeds (C : Ctx) := C.Key × BitVec 128

def presigOf (H : Hash C.P.M) (k : C.Key) (pk : PK C.P) (x : Seeds C) : C.Presig := ev H (C.preSign k pk x.1 x.2)

theorem presigOf_merge (H₀ H : Hash C.P.M) (k pk) : presigOf (merge H₀ H) k pk = presigOf H₀ k pk :=
  funext fun _ => ev_congr (fixed_preSign ..) fun q (h : _ = _) => by simp [merge, h]

variable [NeZero N]

def counting (H : Hash C.P.M) (tok : Fin N → τ) (pub : τ → C.Pub) (F : τ → C.Mu → Vector C.K 7 × Option (Signature C.P)) :
    Handler (SignerSig C τ) Sig.empty Nat
  | .ro q, n => .pure (H q, n)
  | .pre, n => .pure ((pub (tok (Fin.ofNat N n)), tok (Fin.ofNat N n)), n + 1)
  | .fin t mu, n => .pure (F t mu, n)

theorem forget (H : Hash C.P.M) (pub F) (X : Prog (SignerSig C (Fin N)) α) (f : α → Rat) (s : Nat × Log C N) :
    (X.simulate (purePool pub (fun _ => H) F) s).expect (f ·.1) = (X.simulate (counting H id pub F) s.1).expect (f ·.1) := by
  induction X generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, expect_unif, ih]
  | query q k ih => cases q <;> exact ih _ _

theorem upFront {H : Hash C.P.M} {g : (q : SignerQ C C.Presig) → Prog C.O ((SignerSig C C.Presig).R q)}
    {P : Seeds C → C.Presig} {F} (h0 : ∀ q f, val H (g (.ro q)) f = f (H q))
    (h1 : ∀ f, val H (g .pre) f = avg fun x => f ((P x).pub, P x)) (h2 : ∀ p mu f, val H (g (.fin p mu)) f = f (F p mu))
    (X : Prog (SignerSig C C.Presig) α) (f : α → Rat) :
    ∀ n b (φ : (Fin N → Seeds C) → Fin N → Seeds C), X.AtMost SignerQ.isPre b → n + b ≤ N → (∀ v (i : Fin N), n ≤ i.val → φ v i = v i) →
      val H (X.lift g) f = avg fun v => (X.simulate (counting H (fun j => P (φ v j)) (·.pub) F) n).expect (f ·.1) := by
  induction X with
  | pure a => exact fun _ _ _ _ _ _ => (avg_const (f a)).symm
  | unif m k ih =>
    intro n b φ hX hn hφ
    simp only [lift_unif, val_unif, simulate_unif, expect_unif]
    rw [avg_comm]; exact avg_congr fun i => ih i n b φ (hX i) hn hφ
  | query q k ih =>
    intro n b φ hX hn hφ
    have ⟨a1, a2⟩ := atMost_query.1 hX
    rw [lift_query, val_bind]
    cases q with
    | ro q => exact (h0 _ _).trans (ih _ n b φ (a2 _) hn hφ)
    | fin p mu => exact (h2 _ _ _).trans (ih _ n b φ (a2 _) hn hφ)
    | pre =>
      have := a1 rfl
      have e : (Fin.ofNat N n).val = n := (ofNat_eq (by omega) _).1 rfl
      rw [h1, avg_upd (Fin.ofNat N n), avg_comm]
      refine avg_congr fun x => (ih _ (n + 1) (b - 1) (fun v => φ (upd v (Fin.ofNat N n) x)) (a2 _) (by omega)
        fun v i hi => (hφ _ i (by omega)).trans (upd_ne _ _ (by rintro rfl; omega))).trans (avg_congr fun v => ?_)
      have e' := (hφ (upd v (Fin.ofNat N n) x) (Fin.ofNat N n) (by omega)).trans (upd_same ..)
      generalize φ _ = w at e'
      subst e'; rfl

theorem val_realPlay (hA : C.PreBounded A q qs qp) (hN : qs + qp ≤ N) (H strong k pk f) :
    val H (realPlay C strong A k pk) f = avg fun v : Fin N → Seeds C =>
      ((play C (Fin N) strong A pk).simulate (realPure H fun j => presigOf H k pk (v j)) (0, [])).expect (f ·.1) := by
  have e (F : C.Presig → C.Mu → _) (P : Fin N → C.Presig) :=
    (forget H (P · |>.pub) (fun j => F (P j)) (play C (Fin N) strong A pk) f (0, [])).trans
      (Single.defer (h' := counting H P (·.pub) F) (fun j => .pure (P j)) (fun _ _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ => rfl) strong A pk 0 _)
  refine (upFront (N := N) (P := presigOf H k pk) (F := fun p mu => finAt H p mu mu) (fun _ _ => rfl) (fun f => ?_)
    (fun p mu f => ?_) _ f 0 _ id (Single.play_pre hA strong pk) (by omega) fun _ _ _ => rfl).trans
    (avg_congr fun v => (e (fun p mu => finAt H p mu mu) _).symm)
  · rw [avg_prod]
    simp only [realSigner, Ctx.freshPresig, bind_eq, val_bind, val_bits, val_det H (fixed_preSign ..), val_pure, presigOf]
  · simp only [realSigner, finish_eq, val_bind, val_det H (any_challenge ..), val_pure, finAt]

/-- Game G₁, for given coins of the presignatures. -/
def pooled (H₀ : Hash C.P.M) (strong : Bool) (A : C.PreForger) (k : C.Key) (pk : PK C.P) (v : Fin N → Seeds C) :=
  (play C (Fin N) strong A pk).simulate (realHand H₀ fun j => presigOf H₀ k pk (v j)) (0, [])

theorem val_pooled (H₀ H strong k pk) (v : Fin N → Seeds C) (f) : val H (pooled H₀ strong A k pk v) f =
    ((play C (Fin N) strong A pk).simulate (realPure (merge H₀ H) fun j => presigOf H₀ k pk (v j)) (0, [])).expect f := by
  rw [val, pooled, fix_hand H₀ H _ _ (fun _ _ => rfl) fun _ _ _ => rfl]

theorem start (hC : C.OK) (hA : C.PreBounded A q qs qp) (hN : qs + qp ≤ N) (H₀ strong k pk) :
    ex (mixed H₀ (preBody strong A k pk)) (fun b => ind (b = true)) ≤
      (avg fun v : Fin N → Seeds C => ex (pooled H₀ strong A k pk v) fun r => ind (Wins k r.1)) + epsIv C q qs := by
  rw [← (mean_mixed H₀ (realPlay C strong A k pk) fun o => ind (Wins k o)).eq
    (Mean.avg fun v : Fin N → Seeds C => mean_ex (pooled H₀ strong A k pk v) fun r => ind (Wins k r.1))
    fun H => by simp only [val_realPlay hA hN, val_pooled, presigOf_merge]]
  exact detach_mixed hC hA ..

end Faest.BlackBox
