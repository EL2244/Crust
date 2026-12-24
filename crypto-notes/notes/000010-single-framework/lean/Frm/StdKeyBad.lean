import Frm.StdKeyAny
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In X K Out HX HY α : Type} {δ ε : Rat}

/-- One distribution cannot be close to the point mass at each of many values. -/
theorem guess_bound {ks : List K} (hn : ks.Nodup) (h0 : ks ≠ []) (d : Dist α) (val : α → Option K)
    (h : ∀ k ∈ ks, 1 ≤ d.E (fun a => ind (decide (val a = some k))) + ε) : 1 - 1 / (ks.length : Rat) ≤ ε := by
  have a := lsum_le h
  rw [lsum_add, lsum_const, lsum_const, ← E_lsum] at a
  have b : d.E (fun x => lsum ks fun k => ind (decide (val x = some k))) ≤ 1 := E_le_const _ (by decide) fun x _ => by
    cases e : val x with
    | none => simp [lsum_zero]
    | some y =>
      by_cases m : y ∈ ks
      · rw [lsum_congr (g := fun k => if y = k then 1 else 0) fun k _ => by by_cases q : y = k <;> simp [q]]
        exact le_of_eq' (lsum_ite_eq hn m fun _ => 1)
      · rw [lsum_congr (g := fun _ => 0) fun k hk => by
          have : y ≠ k := fun q => m (q ▸ hk)
          simp [this], lsum_zero]; decide
  have n : (0 : Rat) < ks.length := Rat.natCast_pos.2 (List.length_pos_iff.2 h0)
  have c : (ks.length : Rat) - 1 ≤ ks.length * ε := by grind
  have := Rat.mul_le_mul_of_nonneg_left c (inv_nonneg' (Rat.le_of_lt n))
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_lt n).symm, Rat.one_mul, Rat.sub_eq_add_neg, Rat.mul_add,
    Rat.inv_mul_cancel _ (Rat.ne_of_lt n).symm] at this
  rw [Rat.div_def]; grind

/-- The keys ks can be drawn, and have one public key and one algorithm. -/
structure Alike (F : Alg X Pb In Out HX HY) (ks : List X) : Prop where
  nodup : ks.Nodup
  ne : ks ≠ []
  supp : ∀ k ∈ ks, F.gen.Supp k
  same : ∀ k ∈ ks, ∀ k' ∈ ks, F.pub k = F.pub k' ∧ F.eval k = F.eval k'

variable {F : Alg X Pb In Out HX HY} {ks : List X} {uY : List HY}
theorem Alike.pick (h : Alike F ks) : ∃ k0, ∀ k ∈ ks, F.pub k = F.pub k0 ∧ F.eval k = F.eval k0 := by
  cases ks with
  | nil => exact absurd rfl h.ne
  | cons a l => exact ⟨a, fun k hk => h.same k hk a List.mem_cons_self⟩

/-- A program on one-time slots with a drawn record that opens the key. -/
def leakOnce (W : List Pt) (o0 : X) : Prg Pt Pb In Nat X X HX HY :=
  ⟨true, fun g => [0, g + 1], fun _ _ => some W, fun _ _ _ vs => .ret (match vs with | [] => some (fun v => v 0) | _ => none), o0⟩

theorem at_eqv (F : Alg X Pb In Out HX HY) {k k0 : X} (h : F.pub k = F.pub k0 ∧ F.eval k = F.eval k0) (P : Pol Pt) (once : Bool)
    (T : Prog (Ev.TQ Pt In HX) (Ev.TA Pt Pb In Out HY) α) :
    Eqv (T.out (Alg.res ⟨.pure (), fun _ => F.pub k0, fun _ => F.eval k0⟩ P once uY).sys) (T.out ((F.at k).res P once uY).sys) :=
  eqv_of_map (R := Alg.res ⟨.pure (), fun _ => F.pub k0, fun _ => F.eval k0⟩ P once uY) (R' := (F.at k).res P once uY)
    (fun s => (k, s.2)) (fun G => (E_map _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)).symm))
    (fun s q G => by
      rcases q with x | a | i
      · refine (E_map _ _ _).trans (Eq.symm ?_)
        exact E_map (fun r : HY × Table HX HY => ((.y r.1 : SB Pb HY), (s.1, r.2, s.2.2))) _ _
      · exact (E_pure _ _).trans (E_pure _ _).symm
      · refine (E_pure _ _).trans (Eq.trans ?_ (E_pure _ _).symm); simp only [Alg.at, h.1]; rfl)
    (fun s q G => by
      rcases q with x | _ | _ | i | m
      · refine (E_map _ _ _).trans (Eq.symm ?_)
        exact E_map (fun r : HY × Table HX HY => ((.y r.1 : FC Pt Pb In Out HY), (s.1, r.2, s.2.2))) _ _
      · exact (E_pure _ _).trans (E_pure _ _).symm
      · refine (E_pure _ _).trans (Eq.trans ?_ (E_pure _ _).symm); simp only [Alg.at, h.1]; rfl
      · exact (E_pure _ _).trans (E_pure _ _).symm
      · simp only [Alg.res, Alg.at, h.2]; split
        · refine (E_map _ _ _).trans (Eq.symm ?_); exact E_map _ _ _
        · rfl) T

/-- Approve m, load the key for the party i, bind and open. -/
def openKey (i : Pt) (W : List Pt) (m : In) : Prog (Qu Pt In (List Pt) HX) (Ans Pt Pb In X HY) (Option X) :=
  .ask (.inl (.approve (i, m, none))) fun _ => .ask (.inr (.inr (.inl (.give i)))) fun _ => .ask (.inr (.inl (.hold i 0))) fun _ =>
  .ask (.inr (.inl (.bind W m))) fun _ => .ask (.inr (.inl (.opn W m))) fun a => match a with
    | .inr (.inl (.val o)) => .ret o
    | _ => .ret none
/-- **Key by key, the program that opens the key does not realize the oracle**: a simulator that serves all keys of ks errs by
1 − 1/|ks|. -/
theorem leak_fails (G : Prg Pt Pb In (List Pt) X X HX HY) (h : Alike F ks) {P : Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W)
    (hi : i ∈ W) (hc : P.cor i = false) (m : In) (x0 : X) (D mk n) {σ}
    (r : ∀ k ∈ ks, Realizes δ (ideal (leak G) P x0 uY (stdSrc (.pure k) F.pub D mk n)) σ ((F.at k).res P false uY)) :
    1 - 1 / (ks.length : Rat) ≤ δ := by
  obtain ⟨k0, e⟩ := h.pick
  refine guess_bound h.nodup h.ne ((σ.absorb (openKey i W m)).out
    (Alg.res ⟨.pure (), fun _ => F.pub k0, fun _ => F.eval k0⟩ P false uY).sys) id fun k hk => ?_
  have := r k hk _ (openKey i W m) _ (test_ind fun o => decide (o = some k))
  rw [out_absorb, ← at_eqv F (e k hk)] at this
  refine Rat.le_trans (le_of_eq' ?_) this
  have s : P.Signed false [(i, m, none)] m := ⟨W, hW, i, hi, hc, .inl List.mem_cons_self⟩
  simp [openKey, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind, stdSrc, leak, inL, inR,
    HP.prog, read1, Prg.name, put, Cache.keep, Cache.val, Dist.map, ESt.Ready, pubs, s, hc]

end Frm.Std
