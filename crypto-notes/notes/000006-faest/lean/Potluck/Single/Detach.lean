import Potluck.Single.DetachBase
import Faest.Proof.Wire
/-! The ordinary signer may be replaced by a presignature that is finished at once. -/
namespace Faest.Single
open Prog hiding pure bind
namespace Detach
variable {C : Ctx} {α β : Type} (k : C.Key) (pk : PK C.P)

/-- `serve` over a signer that presigns with `P` and finishes with `F`. -/
def served (P : Prog C.O C.Presig) (F : C.Presig → C.Mu → Prog C.O (Option (Signature C.P))) :
    Handler C.PreSig C.O (Book C C.Presig)
  | .ro q, b => (ask (S := C.O) q).bind fun a => .pure (a, { b with guesses := guessOf C q ++ b.guesses })
  | .sign msg rho, b => (C.digest pk msg).bind fun mu =>
    match b.memo.lookup (mu, rho) with
    | some σ => .pure (σ, { b with signed := (msg, σ) :: b.signed })
    | none => P.bind fun p => (F p mu).bind fun σ =>
      .pure (σ, { b with memo := ((mu, rho), σ) :: b.memo, signed := (msg, σ) :: b.signed })
  | .pre, b => P.bind fun p => .pure (p.pub, { b with presigs := b.presigs ++ [some p] })
  | .fin j msg, b =>
    match b.presigs.getD j none with
    | none => .pure (none, b)
    | some p => (C.digest pk msg).bind fun mu => (F p mu).bind fun σ =>
      .pure (some (p.a, σ), { b with presigs := b.presigs.set j none, signed := (msg, σ) :: b.signed })

abbrev ideal : Handler C.PreSig C.O (Book C C.Presig) := served pk (C.freshPresig k pk) C.finish

variable {k pk}

theorem lift_viaRO (p : Prog C.O α) : (viaRO C p).lift (realSigner C k pk) = p := by
  induction p with
  | pure a => rfl
  | unif n g ih => exact congrArg (Prog.unif n) (funext ih)
  | query q g ih => exact congrArg (Prog.query (S := C.O) q) (funext ih)

theorem lift_pre : Prog.lift (α := C.Pub × C.Presig) (realSigner C k pk) (ask (S := SignerSig C C.Presig) .pre) =
    (C.freshPresig k pk).bind fun p => .pure (p.pub, p) :=
  (lift_ask (S := SignerSig C C.Presig) (realSigner C k pk) .pre).trans (by simp only [realSigner])

theorem lift_fin (p mu) : Prog.lift (α := Vector C.K 7 × Option (Signature C.P)) (realSigner C k pk)
    (ask (S := SignerSig C C.Presig) (.fin p mu)) = (C.finish p mu).bind fun σ => .pure (p.a, σ) :=
  (lift_ask (S := SignerSig C C.Presig) (realSigner C k pk) (.fin p mu)).trans (by simp only [realSigner])

theorem lift_served {g : (q : SignerQ C C.Presig) → Prog C.O ((SignerSig C C.Presig).R q)}
    {P : Prog C.O C.Presig} {F : C.Presig → C.Mu → Prog C.O (Option (Signature C.P))}
    (h0 : ∀ q, Prog.lift (α := C.Ans) g (ask (S := SignerSig C C.Presig) (.ro q)) = ask (S := C.O) q)
    (h1 : ∀ p : Prog C.O C.Mu, (viaRO C p).lift g = p)
    (h2 : Prog.lift (α := C.Pub × C.Presig) g (ask (S := SignerSig C C.Presig) .pre) = P.bind fun p => .pure (p.pub, p))
    (h3 : ∀ p mu, Prog.lift (α := Vector C.K 7 × Option (Signature C.P)) g (ask (S := SignerSig C C.Presig) (.fin p mu)) =
      (F p mu).bind fun σ => .pure (p.a, σ)) :
    (fun q b => (serve C pk q b).lift g) = served pk P F := by
  funext q b
  cases q with
  | ro q => simp only [serve, served, bind_eq, pure_eq, lift_bind, lift_pure, h0]
  | sign msg rho =>
    simp only [serve, served, bind_eq, pure_eq, lift_bind, h1]
    refine congrArg _ (funext fun mu => ?_)
    cases b.memo.lookup (mu, rho) <;> simp only [lift_bind, lift_pure, h2, h3, bind_assoc', pure_bind']
  | pre => simp only [serve, served, bind_eq, pure_eq, lift_bind, lift_pure, h2, bind_assoc', pure_bind']
  | fin j msg =>
    simp only [serve, served, bind_eq, pure_eq]
    cases b.presigs.getD j none <;> simp only [lift_bind, lift_pure, h1, h3, bind_assoc', pure_bind']

theorem lift_serve : (fun q b => (serve C pk q b).lift (realSigner C k pk)) = ideal k pk :=
  lift_served (fun _ => rfl) lift_viaRO lift_pre lift_fin

theorem all_after {S : Sig} {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) :
    All P (p.bind f) := all_bind.2 (all_of_forall h _)

theorem ideal_guess (q b) (h : k ∈ b.guesses) : All (fun r => k ∈ r.2.guesses) (ideal k pk q b) := by
  cases q <;> simp only [served]
  · exact all_after fun _ => all_pure.2 (List.mem_append_right _ h)
  · refine all_after fun _ => ?_
    split
    · exact h
    · exact all_after fun _ => all_after fun _ => h
  · exact all_after fun _ => h
  · split
    · exact h
    · exact all_after fun _ => all_after fun _ => h

theorem ideal_H7 {X : Prog C.PreSig α} {n} (h : X.AtMost (Ctx.PreQ.isRO .H7) n) (b) :
    AtMost (S := C.O) (fun q : Query => q.tag = .H7) (X.simulate (ideal k pk) b) n := by
  have fp : AtMost (S := C.O) (fun q : Query => q.tag = .H7) (C.freshPresig k pk) 0 := by
    simp only [Ctx.freshPresig, bind_eq]
    exact (atMost_bits _ 0).bind (m := 0) fun _ => (atMost_bits _ 0).bind (m := 0) fun _ => (det_preSign _ _ _ _).noH7
  refine (atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun q b => ?_) h h b).mono (by omega)
  cases q with
  | ro q => exact ((atMost_ask (S := C.O) q).map _).mono (Nat.le_add_right _ _)
  | sign msg rho =>
    refine AtMost.mono (n := 0) ?_ (Nat.zero_le _)
    simp only [served]
    refine (det_digest _ _).noH7.bind (m := 0) fun _ => ?_
    split
    · trivial
    · exact fp.bind (m := 0) fun _ => (det_finish _ _).noH7.map _
  | pre =>
    refine AtMost.mono (n := 0) ?_ (Nat.zero_le _)
    simp only [served]
    exact fp.map _
  | fin j msg =>
    refine AtMost.mono (n := 0) ?_ (Nat.zero_le _)
    simp only [served]
    split
    · trivial
    · exact (det_digest _ _).noH7.bind (m := 0) fun _ => (det_finish _ _).noH7.map _

/-! ### The relation between the two games -/

variable (k pk) in
structure RelC (L : List C.Mu) (memo : List ((C.Mu × C.Key) × Option (Signature C.P))) (c d : Cache C.P.M) : Prop where
  agree : Agree (Open k pk L) c d
  new : ∀ x, memo.lookup x = none → c.lookup (q3 k pk x) = none
  old : ∀ x σ, memo.lookup x = some σ → evalIn c (signPost k pk x) = some σ

theorem RelC.step {L memo c d} (h : RelC k pk L memo c d) {p : Prog C.O α} (hp : Det (Open k pk L) p)
    {f g : α × Cache C.P.M → Rat} (hfg : ∀ a c' d', RelC k pk L memo c' d' → f (a, c') ≤ g (a, d')) :
    wp p c f ≤ wp p d g :=
  lockstep hp h.agree fun a c' d' h1 h2 h3 _ => hfg a c' d'
    ⟨h1, fun x hx => (h3 _ (not_open_q3 _ x)).trans (h.new x hx), fun x σ hx => (evalIn_ext h2 (h.old x σ hx)).1⟩

structure RelP (l : List α) (used : List Nat) (l' : List (Option α)) : Prop where
  len : l'.length = l.length
  lt : ∀ j ∈ used, j < l.length
  get : ∀ j, l'[j]?.getD none = if j ∈ used then none else l[j]?

theorem RelP.push {l : List α} {u l'} (h : RelP l u l') (p) : RelP (l ++ [p]) u (l' ++ [some p]) := by
  refine ⟨by simp [h.len], fun j hj => by have := h.lt j hj; simp; omega, fun j => ?_⟩
  rw [List.getElem?_append, List.getElem?_append, h.len]
  by_cases hj : j < l.length
  · rw [ite_eq_left hj, ite_eq_left hj]; exact h.get j
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right fun e => hj (h.lt j e)]
    cases j - l.length <;> rfl

theorem RelP.use {l : List α} {u l'} (h : RelP l u l') {i} (hi : i < l.length) : RelP l (i :: u) (l'.set i none) := by
  refine ⟨by simp [h.len], fun j hj => (List.mem_cons.1 hj).elim (fun e => e ▸ hi) (h.lt j), fun j => ?_⟩
  by_cases e : j = i
  · subst e; simp [h.len, hi]
  · rw [List.getElem?_set_ne (Ne.symm e), h.get j]; simp [e]

/-! ### The payoff of the second game -/

def rate (N : Nat) (c : Cache C.P.M) : Rat := (((seeds c).length : Rat) + N) / 2 ^ (2 * C.P.lam)

theorem two_pow_nonneg (n : Nat) : (0 : Rat) ≤ 2 ^ n := Rat.le_of_lt (Rat.pow_pos (by decide))

theorem rate_nonneg (N) (c : Cache C.P.M) : 0 ≤ rate N c := by
  have := div_le_div_right' (two_pow_nonneg (2 * C.P.lam))
    (Rat.add_nonneg (Rat.natCast_nonneg (a := (seeds c).length)) (Rat.natCast_nonneg (a := N)))
  rwa [Rat.div_def, Rat.zero_mul] at this

/-- `F`, plus 1 for each secret in `L` that was guessed, plus the chance of this for `n` later secrets. -/
noncomputable def pay (F : β × Cache C.P.M → Rat) (N : Nat) (L : List C.Mu) (n : Nat) (r : β × Cache C.P.M) : Rat :=
  F r + lsum L (fun s => ind (s ∈ seeds r.2)) + n * rate N r.2

theorem le_pay (F : β × Cache C.P.M → Rat) (N L n r) : F r + lsum L (fun s => ind (s ∈ seeds r.2)) ≤ pay F N L n r := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (rate_nonneg N r.2)
  unfold pay; grind

theorem le_pay' (F : β × Cache C.P.M → Rat) (N L n r) : F r ≤ pay F N L n r := by
  have := le_pay F N L n r
  have := lsum_nonneg (l := L) (f := fun s => ind (s ∈ seeds r.2)) fun _ _ => ind_nonneg _
  grind

theorem pay_hit {F : β × Cache C.P.M → Rat} (h0 : ∀ r, 0 ≤ F r) {N L n s} {c : Cache C.P.M} (hL : s ∈ L)
    (hs : s ∈ seeds c) (p : Prog C.O β) : 1 ≤ wp p c (pay F N L n) :=
  le_expect_on (run_suffix p c) fun r hr => by
    have h1 := le_pay F N L n r
    have h2 : ind (s ∈ seeds r.2) ≤ _ :=
      le_lsum_of_mem (f := fun s => ind (s ∈ seeds r.2)) (fun _ _ => ind_nonneg _) hL
    rw [ind_true (seeds_mono hr.1 hs)] at h2
    have := h0 r
    grind

theorem avg_mem (L : List C.Mu) : avg (fun s : C.Mu => ind (s ∈ L)) ≤ L.length / 2 ^ (2 * C.P.lam) := by
  simpa using avg_ind_setWidth_mem (Nat.le_refl _) L

theorem pay_avg (F : β × Cache C.P.M → Rat) {N} {L : List C.Mu} (hL : L.length ≤ N) (n) (p : Prog C.O β) (c) :
    avg (fun s : C.Mu => ind (s ∈ L) + wp p c (pay F N (s :: L) n)) ≤ wp p c (pay F N L (n + 1)) := by
  have e : ∀ s : C.Mu, ind (s ∈ L) + wp p c (pay F N (s :: L) n) =
      wp p c fun r => ind (s ∈ L) + pay F N (s :: L) n r := fun s => by rw [wp_add, wp_const]
  rw [avg_congr e, ← wp_avg_comm p c fun r (s : C.Mu) => ind (s ∈ L) + pay F N (s :: L) n r]
  refine wp_mono _ _ fun r => ?_
  have h1 := Rat.le_trans (avg_mem L) (div_le_div_right' (two_pow_nonneg _) (Rat.natCast_le_natCast.2 hL))
  have h2 := avg_mem (seeds r.2)
  have h3 : rate N r.2 = ((seeds r.2).length : Rat) / 2 ^ (2 * C.P.lam) + (N : Rat) / 2 ^ (2 * C.P.lam) := by
    simp only [rate, Rat.div_def, Rat.add_mul]
  have h4 : ((n + 1 : Nat) : Rat) * rate N r.2 = n * rate N r.2 + rate N r.2 := by simp [Rat.add_mul]
  simp only [pay, lsum_cons, avg_add, avg_const]
  rw [h4]
  generalize (n : Rat) * rate N r.2 = z at *
  generalize ((seeds r.2).length : Rat) / 2 ^ (2 * C.P.lam) = u at *
  generalize (N : Rat) / 2 ^ (2 * C.P.lam) = v at *
  clear e h4
  grind

/-! ### The hop -/

theorem sim_le (hP : Ctx.ParamsOK C.P) {G : (α × C.PreState) × Cache C.P.M → Rat}
    {F : (α × Book C C.Presig) × Cache C.P.M → Rat} (hG : ∀ r, G r ≤ 1) (h0 : ∀ r, 0 ≤ F r)
    (h1 : ∀ r, k ∈ r.1.2.guesses → 1 ≤ F r)
    (hGF : ∀ a s b L c d, RelC k pk L b.memo c d → s.signed = b.signed → G ((a, s), c) ≤ F ((a, b), d))
    (N : Nat) (X : Prog C.PreSig α) :
    ∀ (n : Nat) (L : List C.Mu) (s : C.PreState) (b : Book C C.Presig) (c d : Cache C.P.M),
      X.AtMost Ctx.PreQ.isSign n → L.length + n ≤ N → RelC k pk L b.memo c d →
      RelP s.presigs s.used b.presigs → s.signed = b.signed →
      wp (X.simulate (C.preOracles k pk) s) c G ≤ wp (X.simulate (ideal k pk) b) d (pay F N L n) := by
  induction X with
  | pure a => exact fun n L s b c d _ _ hc _ hs => Rat.le_trans (hGF a s b L c d hc hs) (le_pay' F N L n _)
  | unif j g ih =>
    intro n L s b c d hX hN hc hp hs
    simp only [simulate_unif, wp_unif]
    exact avg_mono fun i => ih i n L s b c d (hX i) hN hc hp hs
  | query q g ih =>
    intro n L s b c d hX hN hc hp hs
    have hq := atMost_query.1 hX
    have hg : ∀ r, (g r).AtMost Ctx.PreQ.isSign n := fun r => (hq.2 r).mono (by split <;> omega)
    rw [simulate_query, simulate_query, wp_bind, wp_bind]
    cases q with
    | ro q =>
      simp only [Ctx.preOracles, served, bind_eq, pure_eq, wp_bind, wp_pure]
      by_cases ho : Open k pk L q
      · exact hc.step (p := ask (S := C.O) q) ⟨ho, fun _ => trivial⟩ fun a c' d' hc' =>
          ih a n L _ _ c' d' (hg a) hN hc' hp hs
      refine Rat.le_trans (wp_le _ _ fun _ => wp_le _ _ hG) ?_
      refine le_expect_on (P := fun r => r.2.lookup q = some r.1)
        (by rw [run_ask]; exact (lazyRO_lookup q d).mono fun _ h => h.1) fun r hr => ?_
      by_cases h3 : ∃ x, q = q3 k pk x
      · obtain ⟨x, hx⟩ := h3
        refine le_expect_on ((all_simulate (h := ideal k pk) (I := fun b => k ∈ b.guesses) ideal_guess _ ?_).simulate _ _)
          fun y hy => Rat.le_trans (h1 y hy) (le_pay' F N L n y)
        exact List.mem_append_left _ (by rw [hx]; exact guess_q3 x)
      · have h7 : q.tag = .H7 ∧ ofBits (2 * C.P.lam) q.inp ∈ L :=
          Classical.byContradiction fun h => ho ⟨fun x e => h3 ⟨x, e⟩, fun e m => h ⟨e, m⟩⟩
        exact pay_hit h0 h7.2 (mem_seeds hr h7.1) _
    | sign msg rho =>
      simp only [Ctx.preOracles, served, sign_eq, bind_eq, pure_eq, wp_bind, wp_pure]
      refine hc.step ((det_digest _ _).toOpen L) fun mu c d hc => ?_
      dsimp only
      cases hm : b.memo.lookup (mu, rho) with
      | some σ =>
        rw [wp_of_evalIn (hc.old _ _ hm)]
        simp only [wp_pure]
        exact ih σ n L _ _ c d (hg σ) hN hc hp (congrArg _ hs)
      | none =>
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hq.1 rfl; omega⟩
        have nn : ∀ (p : Prog C.O (α × Book C C.Presig)) c L, 0 ≤ wp p c (pay F N L n) :=
          fun p c L => wp_nonneg _ _ fun r => Rat.le_trans (h0 r) (le_pay' F N L n r)
        have l1 : ∀ {a x y : Rat}, 0 ≤ x → a ≤ y → a ≤ x + y := fun hx h =>
          Rat.le_trans h (by simpa only [Rat.zero_add] using Rat.add_le_add_right.2 hx)
        refine Rat.le_trans (fresh_le hP hc.agree (hc.new _ hm) (fun y t => ind (t ∈ L) +
          wp ((g y.1).simulate (ideal k pk)
            { b with memo := ((mu, rho), y.1) :: b.memo, signed := (msg, y.1) :: b.signed }) y.2 (pay F N (t :: L) n))
          (fun _ => wp_le _ _ hG) (fun t y hb => ?_) fun t σ c' d' a1 a2 a3 a4 => ?_) ?_
        · rcases hb with hb | hb
          · rw [ind_true hb, Rat.add_comm]; exact l1 (nn _ _ _) Rat.le_refl
          · exact l1 (ind_nonneg _) (pay_hit h0 List.mem_cons_self hb _)
        · refine l1 (ind_nonneg _) (ih σ n (t :: L) _ _ c' d' (hq.2 σ) (by rw [List.length_cons]; omega)
            ⟨a1, fun x hx => ?_, fun x σ' hx => ?_⟩ hp (congrArg _ hs))
          all_goals
            simp only [List.lookup_cons] at hx
            split at hx
          · cases hx
          · next e => exact (a3 x (ne_of_beq_false e)).trans (hc.new x hx)
          · next e => rw [eq_of_beq e, ← hx]; exact a4
          · exact (evalIn_ext a2 (hc.old x σ' hx)).1
        · simp only [Ctx.freshPresig, body, bind_eq, wp_bind, wp_bits, wp_pure]
          exact avg_mono fun _ => avg_mono fun _ => wp_mono _ _ fun _ => wp_mono _ _ fun _ =>
            pay_avg F (by omega) n _ _
    | pre =>
      simp only [Ctx.preOracles, served, Ctx.freshPresig, bind_eq, pure_eq, wp_bind, wp_pure, wp_bits]
      exact avg_mono fun _ => avg_mono fun _ => hc.step ((det_preSign _ _ _ _).toOpen L) fun p c' d' hc' =>
        ih p.pub n L _ _ c' d' (hg _) hN hc' (hp.push p) hs
    | fin j msg =>
      have stop := ih none n L s b c d (hg _) hN hc hp hs
      simp only [Ctx.preOracles, served, List.getD_eq_getElem?_getD, hp.get j, List.contains_eq_mem]
      by_cases hu : j ∈ s.used <;> cases hj : s.presigs[j]? <;>
        simp only [hu, decide_true, decide_false, ite_true, ite_false, bind_eq, pure_eq, wp_bind, wp_pure]
      · exact stop
      · exact stop
      · exact stop
      · exact hc.step ((det_digest _ _).toOpen L) fun mu c d hc => hc.step ((det_finish _ _).toOpen L) fun σ c d hc =>
          ih _ n L _ _ c d (hg _) hN hc (hp.use (List.getElem?_eq_some_iff.1 hj).1) (congrArg _ hs)

end Detach
open Detach
variable {C : Ctx} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat}

theorem detach (hC : C.OK) (hA : C.PreBounded A q qs qp) (strong) :
    probROM (C.preGame strong A) ≤ (C.keyGen (S := Sig.empty)).expect (fun kp =>
      wp (realPlay C strong A kp.1 kp.2) [] fun r => ind (r.1.won = true ∨ kp.1 ∈ r.1.guesses)) + epsIv C q qs := by
  rw [probROM_eq, ← expect_const (C.keyGen (S := Sig.empty)) (epsIv C q qs), ← expect_add]
  simp only [Ctx.preGame, realPlay, play, bind_eq, pure_eq, lift_bind, lift_pure, Detach.lift_viaRO, lift_simulate,
    Detach.lift_serve, wp_bind, wp_pure, Ctx.wp_keyGen]
  refine expect_mono _ fun ⟨k, pk⟩ => ?_
  dsimp only
  refine Rat.le_trans (sim_le (F := fun r => wp (C.verify' pk r.1.1.1 (Signature.read C.P r.1.1.2)) r.2 fun v =>
      ind ((v.1 && C.isFresh strong r.1.2.signed r.1.1.1 (Signature.read C.P r.1.1.2).toBits) = true ∨ k ∈ r.1.2.guesses))
    hC.params (fun _ => wp_le _ _ fun _ => ind_le_one _) (fun _ => wp_nonneg _ _ fun _ => ind_nonneg _)
    (fun r hr => ?_) (fun a s b L c d hc hs => ?_) qs (A pk) qs [] {} {} [] [] (hA pk).2.1 (by simp)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => by cases h⟩ ⟨rfl, fun _ h => (nomatch h), fun _ => by simp⟩ rfl) ?_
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
  · rw [← wp_const ((A pk).simulate (Detach.ideal k pk) {}) [] (epsIv C q qs), ← wp_add]
    refine wp_mono_on (run_count .H7 (ideal_H7 ((hA pk).1 .H7) _) []) fun r hr => ?_
    have h1 : (seeds r.2).length ≤ q .H7 := by simpa [seeds, count, List.countP_eq_length_filter] using hr
    simp only [pay, lsum_nil, Rat.add_zero]
    refine Rat.add_le_add_left.2 ?_
    rw [epsIv, Rat.div_def, Rat.mul_assoc, ← Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_left
      (div_le_div_right' (Detach.two_pow_nonneg _) (Rat.add_le_add_right.2 (Rat.natCast_le_natCast.2 h1))) Rat.natCast_nonneg

end Faest.Single
