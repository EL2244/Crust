import Faest.QProof.IcmPerm
import Faest.QProof.IcmPrp
/-! A2 with a loss for each key. -/
namespace Faest.QI.Keys
open Prog hiding pure bind
open Ideal Ctx
attribute [local irreducible] permStep lazyPerm
variable {Ω : Type} {κ : Nat}

def reps (μ : Prog Sig.empty Ω) : Nat → Prog Sig.empty (List Ω)
  | 0 => .pure []
  | r + 1 => μ.bind fun a => (reps μ r).bind fun v => .pure (a :: v)

theorem reps_length (μ : Prog Sig.empty Ω) (r) : All (·.length = r) (reps μ r) := by
  induction r with
  | zero => rfl
  | succ r ih => exact all_bind.2 (all_of_forall (fun a => ih.bind fun v h => all_pure.2 (congrArg (· + 1) h)) _)

theorem draw {τ β : Type} (μ : Prog Sig.empty Ω) (g : τ → Ω → β) (ts : List τ) (r : Nat) (F : List β → List Ω → Rat) :
    (mapList (fun t => μ.bind fun a => .pure (g t a)) ts).expect (fun bs => (reps μ r).expect (F bs)) =
      (reps μ (r + ts.length)).expect fun v => F (List.zipWith g ts v) (v.drop ts.length) := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih =>
    show _ = (reps μ (r + ts.length + 1)).expect _
    simp only [mapList, reps, expect_bind, expect_pure, List.zipWith_cons_cons, List.length_cons, List.drop_succ_cons]
    congr 1; funext a
    exact ih fun bs v => F (g t a :: bs) v

theorem lazy_list (xs : List Block) {T : Tab κ 128} (hT : WF T) (f : List Block → Rat) :
    cexp T (fun E => f (xs.map (E.enc 0))) =
      ((mapList (ask (S := PrpSig)) xs).simulate lazyPerm (Prp.own 0 T)).expect fun r => f r.1 := by
  induction xs generalizing T f with
  | nil => exact cexp_const hT (f [])
  | cons x xs ih =>
    refine (cexp_step hT ⟨true, 0, x⟩ fun y E => f (y :: xs.map (E.enc 0))).trans ?_
    simp only [mapList, ask, Prog.bind, Prog.simulate, expect_bind]
    rw [Prp.lazy_own]
    refine expect_congr_on (all_lazyE hT _) fun r hr => ?_
    rw [ih hr.1 fun l => f (r.1 :: l), simulate_bind, expect_bind]
    rfl

theorem perm_eq (κ : Nat) (xs : List Block) (f : List Block → Rat) :
    (drawPerm xs).expect f = ((idealCipher κ 128).bind fun E => .pure (xs.map (E.enc 0))).expect f := by
  have := lazy_list (κ := κ) xs WF.nil f
  rw [cexp_nil] at this
  rw [drawPerm, expect_bind, expect_bind]
  exact this.symm

theorem mapList_congr {τ β : Type} {p p' : τ → Prog Sig.empty β} (h : ∀ t f, (p t).expect f = (p' t).expect f)
    (ts : List τ) (f) : (mapList p ts).expect f = (mapList p' ts).expect f := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => simp only [mapList, expect_bind, h, ih]

/-- The keys in `v` get the permutations in `Es`. -/
def setKeys (E : Cipher κ 128) : List (BitVec κ) → List (Cipher κ 128) → Cipher κ 128
  | k :: v, E' :: Es => setKey (setKeys E v Es) k E' 0
  | _, _ => E

theorem icm_setKeys {v : List (BitVec κ)} (hv : v.Nodup) (F : List (Block → Block) → Cipher κ 128 → Rat) :
    icm (fun E => F (v.map E.enc) E) = icm fun E => (reps (idealCipher κ 128) v.length).expect fun Es =>
      F (Es.map (·.enc 0)) (setKeys E v Es) := by
  induction v generalizing F with
  | nil => rfl
  | cons k v ih =>
    obtain ⟨hk, hv⟩ := List.nodup_cons.1 hv
    rw [← icm_setKey k (0 : BitVec κ)]
    have e (E E' : Cipher κ 128) : (k :: v).map (setKey E k E' 0).enc = E'.enc 0 :: v.map E.enc := by
      simp only [List.map_cons, setKey, ite_true, List.cons.injEq, true_and]
      exact List.map_congr_left fun j hj => ite_eq_right fun (e : j = k) => hk (e ▸ hj)
    simp only [e, List.length_cons, reps, expect_bind, expect_pure, List.map_cons, setKeys]
    unfold icm
    rw [expect_comm, expect_comm (idealCipher κ 128) (idealCipher κ 128)
      (fun E E' => (reps (idealCipher κ 128) v.length).expect _)]
    congr 1; funext E'
    exact ih hv fun ps E => F (E'.enc 0 :: ps) (setKey E k E' 0)

theorem setKeys_answer (E : Cipher κ 128) {c : CipherQ κ 128} : ∀ (v Es), c.key ∉ v → (setKeys E v Es).answer c = E.answer c
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: v, E' :: Es, h => by
    have := setKeys_answer E v Es fun m => h (List.mem_cons_of_mem _ m)
    have n : c.key ≠ k := fun e => h (e ▸ List.mem_cons_self ..)
    simpa only [setKeys, Cipher.answer, setKey, ite_eq_right n] using this

theorem reps_mem (k : BitVec κ) (r : Nat) : (reps (bits κ) r).expect (fun v => ind (k ∈ v)) ≤ r * (1 / 2 ^ κ) := by
  induction r with
  | zero => simp only [reps, expect_pure]; rw [ind_false (by simp)]; simp
  | succ r ih =>
    simp only [reps, expect_bind, expect_pure, expect_bits]
    refine Rat.le_trans (avg_mono (g := fun a => ind (a = k) + r * (1 / 2 ^ κ)) fun a => ?_) ?_
    · refine Rat.le_trans (expect_mono _ (g := fun v => ind (a = k) + ind (k ∈ v)) fun v => ?_) ?_
      · refine Rat.le_trans (ind_mono fun h => ?_) (ind_or_le _ _)
        exact (List.mem_cons.1 h).imp_left Eq.symm
      · rw [expect_add, expect_const]; grind
    · rw [avg_add, avg_const, avg_ind_eq, card_bitVec, Rat.natCast_pow, Rat.natCast_add]
      simp only [Rat.natCast_ofNat]; grind

theorem reps_dup (r : Nat) : (reps (bits κ) r).expect (fun v => ind (¬v.Nodup)) ≤ r * r * (1 / 2 ^ κ) := by
  have z : (0 : Rat) ≤ 1 / 2 ^ κ := Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))
  induction r with
  | zero => simp only [reps, expect_pure]; rw [ind_false (by simp)]; simp
  | succ r ih =>
    simp only [reps, expect_bind, expect_pure]
    refine expect_le _ fun a => Rat.le_trans (expect_mono _ (g := fun v => ind (a ∈ v) + ind (¬v.Nodup)) fun v => ?_) ?_
    · refine Rat.le_trans (ind_mono fun h => ?_) (ind_or_le _ _)
      rw [List.nodup_cons] at h; grind
    · have := reps_mem a r
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := r)) z
      rw [expect_add, Rat.natCast_add]
      simp only [Rat.natCast_ofNat]; grind

variable (C : Ctx) (H : Fn C.P.M) {d : Nat}

/-- The state lists the permutations for the coming challenges. -/
def hList : Handler C.MuSig Sig.empty (List (Block → Block))
  | .ro q, ps => .pure (H q, ps)
  | .new mu sets, ps => (bits 128).bind fun ivpre =>
      .pure ((ivpre, List.zipWith (fun s π => (ins (ivOf C H ivpre mu) s).map π) sets ps), ps.drop sets.length)

/-- `O` answers each challenge with a fresh permutation. -/
def Fresh (O : (q : MuQ C) → Prog C.O (C.MuSig.R q)) (μ : Prog Sig.empty Ω) (π : Ω → Block → Block) : Prop :=
  (∀ q, O (.ro q) = ask (S := C.O) q) ∧ ∀ mu sets f, (O (.new mu sets)).ev H f = avg fun ivpre =>
    (mapList (fun s => μ.bind fun a => .pure ((ins (ivOf C H ivpre mu) s).map (π a))) sets).expect fun bs => f (ivpre, bs)

variable {C H}

theorem presample {O μ} {π : Ω → Block → Block} (hO : Fresh C H O μ π) (E : C.Ciph) (B : C.QAdv C.MuSig d Bool) {n : Nat} :
    ∀ (j r : Nat) (ψ), B.Asks C.isNew j → B.Asks (C.badNew n) 0 → C.P.tau * j ≤ r →
    runC H (flat (S := C.MuSig) H O) (ans E) (ans E) B () ψ Kb =
      (reps μ r).expect fun v => runC H (hList C H) (ans E) (ans E) B (v.map π) ψ Kb := by
  induction B with
  | pure a => intro j r ψ _ _ _; exact (expect_const _ _).symm
  | unif u k ih =>
    intro j r ψ h1 h2 hr
    simp only [runC]
    rw [expect_avg_comm]
    exact avg_congr fun i => ih i j r ψ (h1 i) (h2 i) hr
  | gate U hU k ih => intro j r ψ h1 h2 hr; exact ih j r _ h1 h2 hr
  | measure b k ih =>
    intro j r ψ h1 h2 hr
    simp only [runC]
    rw [expect_add, ih true j r _ (h1 _) (h2 _) hr, ih false j r _ (h1 _) (h2 _) hr]
  | qquery x put hk k ih =>
    intro j r ψ h1 h2 hr
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h1 h2
    exact ih j r _ h1 h2 hr
  | query q k ih =>
    intro j r ψ h1 h2 hr
    cases q with
    | call c => exact ih _ j r ψ (h1 _) (h2 _) hr
    | super u => exact ih _ j r _ (h1 _) (h2 _) hr
    | ask q =>
      cases q with
      | ro q =>
        simp only [runC, flat, hO.1]
        exact ih _ j r ψ (h1 _) (h2 _) hr
      | new mu sets =>
        have h1' : 1 ≤ j ∧ ∀ a, (k a).Asks C.isNew (j - 1) := h1
        have hb : C.badNew n (.new mu sets) = false := by
          cases e : C.badNew n (.new mu sets)
          · rfl
          · simp only [QProg.Asks, QProg.AtMost, e, ite_true] at h2; omega
        have h2' : ∀ a, (k a).Asks (C.badNew n) 0 := by
          simp only [QProg.Asks, QProg.AtMost, hb, Bool.false_eq_true, ite_false] at h2; exact h2
        have hs : sets.length ≤ C.P.tau := by
          simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1.1.1
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.mul_succ] at hr
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + sets.length := ⟨r - sets.length, by omega⟩
        simp only [runC, flat, hList, expect_bind, expect_pure, expect_fixH, hO.2, expect_bits]
        rw [expect_avg_comm]
        refine avg_congr fun ivpre => ?_
        simp only [← List.map_drop, List.zipWith_map_right]
        rw [← draw μ (fun s a => (ins (ivOf C H ivpre mu) s).map (π a)) sets r fun bs v =>
          runC H (hList C H) (ans E) (ans E) (k (ivpre, bs)) (v.map π) ψ Kb]
        congr 1; funext bs
        exact ih (ivpre, bs) i r ψ (h1'.2 _) (h2' _) (by omega)

theorem ev_sets (E : C.Ciph) (iv : Block) (sets : List (List (Nat × Nat))) (f) :
    Prog.ev H (mapList (fun s => (C.withE E).encSet iv s) sets) f =
      (mapList (fun s => (bits C.P.lam).bind fun k => .pure ((ins iv s).map (E.enc k))) sets).expect f := by
  induction sets generalizing f with
  | nil => rfl
  | cons s sets ih =>
    simp only [mapList, encSet, ev_bind, ev_bits, ev_pure, expect_bind, expect_pure, expect_bits, ins, List.map_map] at ih ⊢
    simp only [ih]; rfl

theorem fresh_real (E : C.Ciph) : Fresh C H (C.muReal E) (bits C.P.lam) E.enc := by
  refine ⟨fun _ => rfl, fun mu sets f => ?_⟩
  simp only [muReal, muOracle, bind_eq, pure_eq, ev_bind, ev_bits, ev_pure, ite_true, ev_sets]
  rfl

theorem fresh_perm : Fresh C H C.muPerm (idealCipher C.P.lam 128) (·.enc 0) := by
  refine ⟨fun _ => rfl, fun mu sets f => ?_⟩
  simp only [muPerm, bind_eq, pure_eq, ev_bind, ev_bits, ev_pure, Ctx.ev_hash, Perm.ev_perm]
  exact avg_congr fun ivpre => mapList_congr (fun t g => perm_eq _ _ g) sets _

theorem fixed {B : C.QAdv C.MuSig d Bool} {p c qs n : Nat} (hc : B.Calls p c) (hq : B.Asks C.isNew qs)
    (hn : B.Asks (C.badNew n) 0) :
    Close (icm fun E => valF C H (C.muReal E) B E) (icm fun E => valF C H C.muPerm B E)
      (C.P.tau * qs * (16 * p * p + 2 * c + C.P.tau * qs) / 2 ^ C.P.lam) := by
  obtain ⟨r, hr⟩ : ∃ r, r = C.P.tau * qs := ⟨_, rfl⟩
  let V (ps) (E : C.Ciph) := runC H (hList C H) (ans E) (ans E) B ps (qinit d) Kb
  have V01 (ps E) : 0 ≤ V ps E ∧ V ps E ≤ 1 := ⟨runC_nonneg (fun a s => (Kb_QF a s).nonneg) .., Rat.le_trans
    (runC_le_mul (c := 1) (by decide) (fun a s ψ => by rw [Rat.one_mul]; exact (Kb_QF a s).le ψ) ..)
    (by rw [Rat.one_mul]; exact qn_qinit)⟩
  let X (v : List C.Key) := icm fun E => V (v.map E.enc) E
  let Y (v : List C.Key) := icm fun E => (reps (idealCipher C.P.lam 128) r).expect fun Es => V (Es.map (·.enc 0)) (setKeys E v Es)
  have z : (0 : Rat) ≤ 1 / 2 ^ C.P.lam := Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))
  have e1 : icm (fun E => valF C H (C.muReal E) B E) = (reps (bits C.P.lam) r).expect X := by
    simp only [valF, fun E => presample (fresh_real (H := H) E) E B qs r (qinit d) hq hn (by omega)]
    exact expect_comm ..
  have e2 : icm (fun E => valF C H C.muPerm B E) =
      icm fun E => (reps (idealCipher C.P.lam 128) r).expect fun Es => V (Es.map (·.enc 0)) E := by
    simp only [valF, fun E => presample (fresh_perm (H := H)) E B qs r (qinit d) hq hn (by omega)]; rfl
  have xy (v : List C.Key) (hv : v.length = r) : X v ≤ Y v + ind (¬v.Nodup) ∧ Y v ≤ X v + ind (¬v.Nodup) := by
    by_cases h : v.Nodup
    · have : X v = Y v := by subst hv; exact icm_setKeys h V
      rw [this, ind_false (fun n => n h), Rat.add_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
    · have : 0 ≤ X v := expect_nonneg _ fun _ => (V01 ..).1
      have : X v ≤ 1 := expect_le _ fun _ => (V01 ..).2
      have : 0 ≤ Y v := expect_nonneg _ fun _ => expect_nonneg _ fun _ => (V01 ..).1
      have : Y v ≤ 1 := expect_le _ fun _ => expect_le _ fun _ => (V01 ..).2
      rw [ind_true h]; constructor <;> grind
  have a1 := expect_mono_on (reps_length (bits C.P.lam) r) fun v hv => (xy v hv).1
  have a2 := expect_mono_on (reps_length (bits C.P.lam) r) fun v hv => (xy v hv).2
  rw [expect_add] at a1 a2
  have a3 := reps_dup (κ := C.P.lam) r
  have a4 : Close ((reps (bits C.P.lam) r).expect Y)
      (icm fun E => (reps (idealCipher C.P.lam 128) r).expect fun Es => V (Es.map (·.enc 0)) E)
      (r * (1 / 2 ^ C.P.lam) * (16 * p * p + 2 * c)) := by
    have e : (reps (bits C.P.lam) r).expect Y = icm fun E => (reps (idealCipher C.P.lam 128) r).expect fun Es =>
        (reps (bits C.P.lam) r).expect fun v => V (Es.map (·.enc 0)) (setKeys E v Es) := by
      simp only [Y, icm]
      rw [expect_comm]; congr 1; funext E; exact expect_comm ..
    rw [e]
    refine close_expect _ fun E => close_expect _ fun Es => ?_
    have rare : Rare (σ := List (Block → Block)) (reps (bits C.P.lam) r) (fun v => ans (setKeys E v Es)) (ans E)
        (r * (1 / 2 ^ C.P.lam)) := fun _ x => Rat.le_trans (expect_mono _ fun v => ind_mono fun h =>
      Classical.byContradiction fun m => h (setKeys_answer E v Es m)) (reps_mem x.key r)
    have w := Rat.mul_nonneg (Rat.natCast_nonneg (a := r)) z
    have pp := Rat.mul_nonneg w (sq_pos (p : Rat))
    have cc := Rat.mul_nonneg w (Rat.natCast_nonneg (a := c))
    have := o2h (H := H) (h := hList C H) rare hc (Es.map (·.enc 0)) (qinit d)
    generalize (r : Rat) * (1 / 2 ^ C.P.lam) = y at *
    exact close_init this (by split <;> grind) (by split <;> grind)
  rw [e1, e2, ← Rat.natCast_mul, ← hr, Rat.div_def, ← Rat.one_mul (_⁻¹), ← Rat.div_def 1]
  obtain ⟨b1, b2⟩ := a4
  constructor <;> grind

end Faest.QI.Keys

namespace Faest
open QI

theorem qIdealMUKeys : QIdealMUKeys := by
  intro s T w d B p c qs n hc hq hn
  generalize faest s T w = C at *
  obtain ⟨N1, h1⟩ := prob_large (B := B) C.muReal
  obtain ⟨N2, h2⟩ := prob_large (B := B) fun _ => C.muPerm
  obtain ⟨L, -, hL⟩ := exists_covers (N1 + N2)
  rw [h1 L (hL.mono (by omega)), h2 L (hL.mono (by omega))]
  exact close_E0 L fun H => Keys.fixed hc hq hn

end Faest
