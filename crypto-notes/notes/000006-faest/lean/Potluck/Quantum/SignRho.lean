import Potluck.Quantum.SignRhoTape
/-! A secret `ρ` hides the points of `H₃` that the signer reads. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Rho
variable (strong : Bool) (k : C.Key) (pk : PK C.P) {n q3' : Nat}

theorem not_h3 (x : Query) (o : Other x) : hasTag .H3 x = false := decide_eq_false o.1

theorem over_zero (ov) {a : Prog C.O α} (h : Det Other a) : (a.lift (S := C.O) (askOver C ov)).AtMost (hasTag .H3) 0 :=
  Prog.AtMost.lift (S := C.O) (Count.askOver_count _ ov) (det_zero not_h3 h)

theorem tabled_count {ss : List (Session C)} (hs : ∀ x ∈ ss, ∀ mu, (x.fin mu).AtMost (hasTag .H3) 0) (T) (ω : C.Mu × Fin n → C.Key)
    {p : Run C d} {j} (h : p.AtMost (Ctx.PreQ.isRO .H3) (hasTag .H3) j) (s) :
    (tabled strong k pk ss (priv T) ω p s).AtMost (hasTag .H3) (hasTag .H3) j := by
  induction p generalizing j s with
  | pure a =>
    refine QProg.atMost_ofProg (Prog.AtMost.mono (n := 0) (Prog.AtMost.map ?_ _) (Nat.zero_le _))
    unfold Ctx.verifyBits'; split
    · trivial
    · exact over_zero _ (det_verify ..)
  | unif _ f ih => exact fun i => ih i (h i) s
  | gate U _ f ih => exact ih h s
  | measure b f ih => exact fun r => ih r (h r) s
  | qquery x put _ f ih => obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h; exact QProg.atMost_qquery.2 ⟨a, ih b s⟩
  | query q f ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 h
    cases q with
    | pre => exact ih _ (b _) _
    | ro x =>
      rw [tabled]
      refine (QProg.AtMost.bind (QProg.atMost_ofProg ((Count.askOver_count (hasTag .H3) _ x).map _)) fun (r : C.Ans × Live C) => ih r.1 (b r.1) _).mono ?_
      by_cases e : x.tag = .H3 <;> simp [Ctx.PreQ.isRO, e] at a ⊢; omega
    | fin i msg =>
      refine (QProg.atMost_ofProg ?_).bind0 fun r => ih r.1 (b _) _
      simp only [oracles]; split
      · trivial
      · rename_i x hx
        exact Ctx.AtMost.bind0 (det_zero not_h3 (det_digest ..)) fun mu =>
          (hs x (List.mem_of_getElem? (Option.ite_none_right_eq_some.1 hx).2) mu).map _
    | sign msg ρ =>
      rw [tabled]
      refine (QProg.atMost_ofProg (det_zero not_h3 (det_digest ..))).bind0 fun mu => ?_
      split
      · trivial
      refine (QProg.atMost_ofProg ?_).bind0 fun r => ih r.1 (b _) _
      unfold reply; split
      · trivial
      · exact Ctx.AtMost.bind0 ((atMost_ask (S := C.O) (p := hasTag .H3) (q7 _ _)).map _) fun _ => (over_zero _ (det_body ..)).map _

def full (qp : Nat) (p : Run C d) (g : Req C → Prog C.O (Coin C)) (ω : C.Mu × Fin n → C.Key) : QProg C.O C.P.M d Bool :=
  (QProg.ofProg (vec (C.freshPresig k pk) qp)).bind fun ps => tabled strong k pk (ps.toList.map (session C true)) g ω p {}

theorem run_full (qp) (p : Run C d) (g) (ω : C.Mu × Fin n → C.Key) (H ψ) : (full strong k pk qp p g ω).run H ψ b2r =
    (vec (C.freshPresig k pk) qp).ev H fun ps => val' strong k pk (ps.toList.map (session C true)) H g ω p {} ψ := runK_ofProg_bind ..

theorem run_guarded (qp) {p : Run C d} (hp : ∀ msg, p.AtMost (isSignOf C msg) (fun _ => false) n) (g z H ψ) :
    (given g (guarded strong k pk qp (rem p []))).run H ψ b2r =
      avg fun ω : C.Mu × Fin n → C.Key => (full strong k pk qp p (fun x => g (x.1, x.2 ^^^ z)) ω).run H ψ b2r := by
  simp only [run_full, ← ev_avg]
  simp only [given, guarded, QProg.lift_bind (S := KS C), QProg.lift_ofProg (S := KS C), up_lift, QProg.run, runK_ofProg_bind]
  exact congrArg _ (funext fun ps => tape (n := n) (t := {}) strong k pk _ H g z p
    ⟨rfl, rfl, fun _ => Iff.rfl, fun _ h => (List.not_mem_nil h).elim, fun _ _ _ => rfl, fun _ _ h => absurd rfl h⟩ (fun m _ => hp m) ψ)

theorem full_count (qp) {p : Run C d} (h : p.AtMost (Ctx.PreQ.isRO .H3) (hasTag .H3) q3') (T) (ω : C.Mu × Fin n → C.Key) :
    (full strong k pk qp p (priv T) ω).AtMost (hasTag .H3) (hasTag .H3) q3' := by
  refine (QProg.atMost_ofProg ((atMost_vec (Count.fresh_count .H3 k pk) qp).mono (by simp [Count.costPre, tg]))).bind0 fun ps =>
    tabled_count strong k pk (fun x hx mu => ?_) T ω h _
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact (Count.session_count .H3 true y mu).mono (by simp [tg])

theorem q3_len (x) : (q3 k pk x).inp.length ≤ 16 + C.P.nx + 4 * C.P.lam := by
  simp only [q3, List.length_append, toBits_length, Ctx.zH3_length]; split <;> omega

theorem hop_table (qp) {p : Run C d} (h3 : p.AtMost (Ctx.PreQ.isRO .H3) (hasTag .H3) q3')
    (hp : ∀ msg, p.AtMost (isSignOf C msg) (fun _ => false) n) {t : Rat} (ht : 0 < t) :
    probQROM (given (hashed k pk) (guarded strong k pk qp (rem p []))) ≤
      (1 + t) * probQROM (given seeded (guarded strong k pk qp (rem p []))) + (1 + 1 / t) * (4 * q3' ^ 2 * n / 2 ^ C.P.lam) := by
  classical
  obtain ⟨L, -, hL, w, w'⟩ := exists_list (given (hashed k pk) (guarded strong k pk qp (rem p [])))
    (given seeded (guarded strong k pk qp (rem p []))) (16 + C.P.nx + 4 * C.P.lam)
  let P (ω : C.Mu × Fin n → C.Key) (T) := full strong k pk qp p (priv T) ω
  let B (ω : C.Mu × Fin n → C.Key) (z : C.Key) (i : Fin n) (q : Query) : Bool := decide (∃ mu, q = q3 k pk (mu, ω (mu, i) ^^^ z))
  let c : Rat := (1 + 1 / t) * (2 * 2 * q3')
  have c0 : 0 ≤ c := Rat.mul_nonneg (by have := one_div_pos ht; clear w w'; grind) (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
  have ideal : probQROM (given seeded (guarded strong k pk qp (rem p []))) =
      avg fun ω => E0 L fun H => avg fun T => (P ω T).run H (qinit d) b2r := by
    rw [probQROM_eq w', E0]; simp only [E0, ← Es_avg]
    refine Es_congr fun H => (run_guarded strong k pk qp hp seeded 0 H _).trans (avg_congr fun ω => ?_)
    simp only [P, run_full, ← ev_avg]
    exact congrArg _ (funext fun ps => lazy' ..)
  have one : ∀ z ω, (E0 L fun H => (full strong k pk qp p (fun x => hashed k pk (x.1, x.2 ^^^ z)) ω).run H (qinit d) b2r) ≤
      E0 L fun H => avg fun T => (1 + t) * (P ω T).run H (qinit d) b2r +
        c * lsum (List.finRange n) fun i => mass (B ω z i) H (P ω T) (qinit d) := fun z ω => by
    let idx (q : Query) : Option (Req C) :=
      if h : ∃ i : C.Mu × Fin n, q = q3 k pk (i.1, ω i ^^^ z) then some (h.choose.1, ω h.choose) else none
    have hi : ∀ q x, idx q = some x → q = q3 k pk (x.1, x.2 ^^^ z) := fun q x e => by
      simp only [idx] at e; split at e <;> cases e
      exact Exists.choose_spec ‹_›
    rw [E0, H3.Es_ovr idx _ hi fun _ => hL _ (q3_len ..), ← Es_avg]
    refine Es_mono fun G => avg_mono fun T => ?_
    generalize hH : ovr (fun q => (idx q).map T) G = H
    have e : (full strong k pk qp p (fun x => hashed k pk (x.1, x.2 ^^^ z)) ω).run H (qinit d) b2r = (P ω T).run H (qinit d) b2r := by
      simp only [P, run_full]
      refine congrArg _ (funext fun ps => future strong k pk _ H p _ _ (fun _ _ => rfl) fun i _ F => ?_)
      have y : idx (q3 k pk (i.1, ω i ^^^ z)) = some (i.1, ω i) := by
        cases e : idx (q3 k pk (i.1, ω i ^^^ z)) with
        | none => simp only [idx] at e; rw [dite_eq_left ⟨i, rfl⟩] at e; cases e
        | some x =>
          obtain ⟨a, b⟩ := Prod.mk.inj (Single.Detach.q3_inj (hi _ _ e))
          rw [a, (BitVec.xor_left_inj z).1 b]
      rw [hashed, ev_bind, ev_ask, show H (q3 k pk (i.1, ω i ^^^ z)) = T (i.1, ω i) by rw [← hH, ovr, y]; rfl]; rfl
    rw [e]
    refine Rat.le_trans (hidden (B := fun q => (List.finRange n).any fun i => B ω z i q) (H := G) (T := hasTag .H3)
      (fun q e => List.any_eq_false.2 fun i _ b => by obtain ⟨_, rfl⟩ := of_decide_eq_true b; cases e)
      (fun q e => by
        rw [← hH, ovr, show idx q = none from dite_eq_right fun ⟨i, b⟩ =>
          List.any_eq_false.1 e i.2 (List.mem_finRange _) (decide_eq_true ⟨i.1, b⟩)]; rfl)
      (full_count strong k pk qp h3 T ω) _ t ht)
      (Rat.add_le_add_left.2 (Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (mass_any _ (B ω z) G (P ω T) _) c0)))
    simp only [c, Rat.mul_assoc]; exact Rat.le_refl
  have hM : ∀ ω T H i, (avg fun z => mass (B ω z i) H (P ω T) (qinit d)) ≤ q3' / 2 ^ C.P.lam := fun ω T H i => by
    rw [show (2 : Rat) ^ C.P.lam = (card C.Key : Nat) by rw [card_bitVec, Rat.natCast_pow]; rfl]
    refine div_le_div_right' Rat.natCast_nonneg (Rat.le_trans (mass_sum (fun q => ?_) H (full_count strong k pk qp h3 T ω) _) ?_)
    · by_cases h : ∃ z mu, q = q3 k pk (mu, ω (mu, i) ^^^ z)
      · obtain ⟨z, mu, rfl⟩ := h
        rw [ind_true (p := hasTag .H3 _ = true) rfl]
        exact lsum_ind_le_length (s := [z]) Enum.nodup fun b _ hb => by
          obtain ⟨mu', e⟩ := of_decide_eq_true hb
          obtain ⟨rfl, e⟩ := Prod.mk.inj (Single.Detach.q3_inj e)
          exact List.mem_singleton.2 ((BitVec.xor_right_inj _).1 e).symm
      · rw [lsum_congr fun z _ => ind_false fun b => h ⟨z, of_decide_eq_true b⟩, lsum_zero]; exact ind_nonneg _
    · have := Rat.mul_le_mul_of_nonneg_left (qnorm_init_le d) (Rat.natCast_nonneg (a := q3')); rwa [Rat.mul_one] at this
  rw [← avg_const (α := C.Key) (probQROM (given (hashed k pk) _)), probQROM_eq w]
  refine Rat.le_trans (avg_mono fun z => ?_) (?_ : (avg fun z => avg fun ω => E0 L fun H => avg fun T => (1 + t) * (P ω T).run H (qinit d) b2r +
        c * lsum (List.finRange n) fun i => mass (B ω z i) H (P ω T) (qinit d)) ≤ _)
  · rw [E0, Es_congr fun H => run_guarded strong k pk qp hp (hashed k pk) z H _, Es_avg]
    exact avg_mono (one z)
  rw [ideal, avg_comm, ← avg_mul_left, ← avg_const (α := C.Mu × Fin n → C.Key) ((1 + 1 / t) * _), ← avg_add]
  refine avg_mono fun ω => ?_
  simp only [E0]
  rw [← Es_avg, ← Es_mul_left, ← Es_const L ((1 + 1 / t) * _) fun _ => 0, ← Es_add]
  refine Es_mono fun H => ?_
  rw [avg_comm, ← avg_mul_left, ← avg_const (α := Req C → C.Ans) ((1 + 1 / t) * _), ← avg_add]
  refine avg_mono fun T => ?_
  rw [avg_add, avg_const, avg_mul_left, avg_lsum]
  refine Rat.add_le_add_left.2 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (lsum_le_length_mul fun i _ => hM ω T H i) c0) ?_)
  simp only [c, List.length_finRange, Rat.div_def]
  clear hM one ideal c0 w w'
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = u; generalize t⁻¹ = v
  grind

end Rho

variable {A : C.QPreForger} {q3 qp : Nat} (strong : Bool) (k : C.Key) (pk : PK C.P)

theorem rho_hop {qrep : Nat} (h3 : Seeks C A q3) (hr : Repeats C A qrep) {t : Rat} (ht : 0 < t) :
    probQROM (given (hashed k pk) (guarded strong k pk qp ((remembered C (randomised C A)).run pk))) ≤
      (1 + t) * probQROM (given seeded (guarded strong k pk qp ((remembered C (randomised C A)).run pk))) +
        (1 + 1 / t) * (4 * q3 ^ 2 * qrep / 2 ^ C.P.lam) := Rho.hop_table strong k pk qp (h3 pk) (hr pk) ht

end Faest.Quantum.Sign
