import Model.PE.SoundC
import Model.PE.FactsPass
set_option exponentiation.threshold 400
set_option linter.unusedSectionVars false
namespace E2E.PE.Snd
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.plc Par.zp

noncomputable def clamp (R : Par) (v : Val) : {v // InP R v} :=
  if h : InP R v then ⟨v, h⟩ else ⟨.inr 0, by simp only [InP]; omega⟩
theorem clamp_val {R : Par} {v : Val} (h : InP R v) : (clamp R v).1 = v := by unfold clamp; rw [dif_pos h]
theorem low_in {R : Par} {v : Val} (h : LowP R v) : InP R v := by
  cases v <;> simp only [LowP, InP, Par.c1] at h ⊢ <;> omega
noncomputable def logS (R : Par) (cs : List Common) : Log {v // InP R v} FP :=
  toLog (fun p => clamp R (R.plc cs p)) (R.rounds cs).flatten (R.zp cs)
noncomputable def csAt (m : Nat) (tr : Id → List Reply) : List Common :=
  if h : ∃ j, (tr j).length = m then (tr (choose h)).map (·.com) else []
def workS (R : Par) (t : Nat) : {v // InP R v} := ⟨.inl (t % R.c1), Nat.mod_lt _ (by unfold Par.c1; omega)⟩
def outS (R : Par) (t : Nat) : {v // InP R v} := ⟨.inr (t % (R.nP + 12)), Nat.mod_lt _ (by omega)⟩
def oblS (R : Par) (k : Nat) : {v // InP R v} := ⟨.inr (R.nP + k % 12), by simp only [InP]; omega⟩
def outQ (R : Par) (t : Nat) : {v // InQ R v} := ⟨.inr (t % (R.nq + 32)), Nat.mod_lt _ (by omega)⟩
def oblQ (R : Par) (k : Nat) : {v // InQ R v} := ⟨.inr (R.nq + k % 32), by simp only [InQ]; omega⟩

section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare)
include h hk
theorem ren_logS (cs : List Common) : renL Subtype.val (logS R cs) = R.log cs :=
  renL_toLog _ _ fun x hx p hp => clamp_val (low_in ((log_facts h hk cs).2.2 x hx p hp))
theorem hon_sub (l : List Id) : R.hon l ⊆ l := List.filter_sublist.subset
theorem HD_len : R.f + 1 ≤ (R.hon R.D).length := by have := hon_len h (D_nodup h) (D_sub h); have := D_len h; omega
theorem HS_len : R.f + 1 ≤ (R.hon R.S).length := by have := hon_len h (S_nodup h) fun _ x => x; have := h.S_len; omega
theorem HD_HS : R.hon R.D ⊆ R.hon R.S := fun _ hi => mem_hon.2 ⟨D_sub h (mem_hon.1 hi).1, (mem_hon.1 hi).2⟩

noncomputable def staticS : CheckS FP EP Id {v // InP R v} Om Unit where
  A := dealtP h hk
  L := layS R
  ok := let o := layout_ok h hk; ⟨o.M1_pos, o.M2_pos, o.zeta, o.p2_inj⟩
  f := R.f
  D := R.D
  S := R.S
  HD := R.hon R.D
  HS := R.hon R.S
  HD_D := hon_sub h hk _
  HS_S := hon_sub h hk _
  HD_HS := HD_HS h hk
  HD_dist := distinct_sub h hpP ((D_nodup h).filter _) fun _ x => D_sub h (hon_sub h hk _ x)
  HS_dist := distinct_sub h hpP ((S_nodup h).filter _) (hon_sub h hk _)
  HD_len := HD_len h hk
  nw := R.c1 - 12
  work := workS R
  no := R.nP
  out := outS R
  oblind := oblS R
  deg_eq _ := rfl
  good_work _ _ := rfl
  good_el _ _ _ := rfl
  good_out _ _ := rfl
  good_oblind _ _ := rfl
  cover n := by
    have hd : (layS R).X.dim = 12 := Setting.dimP
    rw [hd]
    match n with
    | ⟨.inl n, hn⟩ =>
      have hn' : n < R.c1 := hn
      by_cases c : n < R.c1 - 12
      · exact .inl ⟨n, c, Subtype.ext (congrArg Sum.inl (Nat.mod_eq_of_lt hn'))⟩
      · refine .inr (.inl ⟨n - (R.c1 - 12), by omega, Subtype.ext (congrArg Sum.inl ?_)⟩)
        show R.nsm + 12 * min (2 * 972 + 2 * R.M2 + 3) (2 * 972 + 2 * R.M2 + 3) + (n - (R.c1 - 12)) % 12 = n
        unfold Par.c1 at *; omega
    | ⟨.inr n, hn⟩ =>
      have hn' : n < R.nP + 12 := hn
      by_cases c : n < R.nP
      · exact .inr (.inr (.inl ⟨n, c, Subtype.ext (congrArg Sum.inr (Nat.mod_eq_of_lt hn'))⟩))
      · refine .inr (.inr (.inr ⟨n - R.nP, by omega, Subtype.ext (congrArg Sum.inr ?_)⟩))
        show R.nP + (n - R.nP) % 12 = n
        omega
  coin_sep c hc e k k' h1 h2 x := by
    have hd : (layS R).X.dim = 12 := Setting.dimP
    rw [hd] at h1 h2
    have : R.nsm + 12 * min e (2 * 972 + 2 * R.M2 + 3) + k % 12
        = R.nsm + 12 * min c (2 * 972 + 2 * R.M2 + 3) + k' % 12 := Sum.inl.inj (congrArg Subtype.val x)
    omega
  Rmax := 2 ^ 22
theorem logS_ok (cs : List Common) : (staticS h hk).LogOk (logS R cs) := by
  have a := log_facts h hk cs
  refine ⟨a.1, toLog_takes _ (R.zp cs) rfl rfl a.2.1, fun t _ n hn c _ ⟨k, _, e⟩ => ?_⟩
  have : ((R.log cs).rel t).Reads n.1 := by
    rw [← ren_logS h hk]
    rcases hn with ⟨p, hp, x⟩ | ⟨u, hu, x⟩
    · refine .inl ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, x.imp (fun ⟨u, hu, x⟩ => ?_) fun ⟨u, hu, x⟩ => ?_⟩
      · exact ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, congrArg Subtype.val x⟩
      · exact ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, congrArg Subtype.val x⟩
    · exact .inr ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, congrArg Subtype.val x⟩
  have l := log_reads h hk cs this
  rw [← e] at l
  have l' : R.nsm + 12 * min c (2 * 972 + 2 * R.M2 + 3) + k % 12 < R.nsm := l
  omega

omit h hk in
theorem shAt_congr {ω ω' : Om} {t t' : RunSt} (e : t'.tr = t.tr ∧ t'.join = t.join) (j : Id) :
    ∃ J, shAtP R ω' t' j = R.shP (view R.C ω' j J) j (t.tr j) ∧ shAtP R ω t j = R.shP (view R.C ω j J) j (t.tr j) ∧
      shAtQ R ω' t' j = R.shQ (view R.C ω' j J) j (t.tr j) ∧ shAtQ R ω t j = R.shQ (view R.C ω j J) j (t.tr j) :=
  ⟨_, by unfold shAtP Par.viewAt; rw [e.1, e.2], rfl, by unfold shAtQ Par.viewAt; rw [e.1, e.2], rfl⟩
theorem mem_recv {v : Val} {j : Id} (hj : j ∈ rcvH R v) : j ∈ R.recv (keptOf v) := by
  rw [← recv_eq hk] at hj; exact (mem_hon.1 hj).1

variable (adv : Skel.Hist RunIn RunOut → RunIn) (N : Nat)
theorem aft_P {c m : Nat} (hc : c ≤ 2) (h0 : 0 < m) (hm : m ≤ R.k + 2 * c) {δ : {v // InP R v} → FP → FP}
    (hδ : (dealtP h hk).Adm δ) (hs : ∀ n, ¬ (layS R).IsCoord c n → ∀ x, δ n x = 0) (ω : Om) :
    (aft R m adv N ((dealtP h hk).shift δ ω)).tr = (aft R m adv N ω).tr ∧
    (aft R m adv N ((dealtP h hk).shift δ ω)).join = (aft R m adv N ω).join :=
  aft_inv adv h hk ((sendInv_P h hk hc hδ hs ω).mono hm) h0 (by omega) N
noncomputable def KP : CheckP FP EP Id {v // InP R v} Om Unit where
  toCheckS := staticS h hk
  sh ω v j := shAtP R ω (aft R R.k adv N ω) j v.1
  sh_moves c hc δ hδ hs ω v j hj := by
    obtain ⟨J, e1, e2, -⟩ := shAt_congr (R := R) (ω := ω) (ω' := (dealtP h hk).shift δ ω)
      (aft_P h hk adv N hc (k_pos R) (by omega) hδ hs ω) j
    refine (congrFun e1 v.1).trans (.trans ?_ (congrArg (· + _) (congrFun e2 v.1).symm))
    rw [(shiftP h hk hδ ω j J).2.2.2.2 _ _ (mem_recv h hk hj), extD_val]; rfl
  lg ω := logS R (csAt R.k (aft R R.k adv N ω).tr)
  s2 ω := R.s2 (csAt (R.k + 2) (aft R (R.k + 2) adv N ω).tr)
  s4 ω := R.s4 (csAt (R.k + 4) (aft R (R.k + 4) adv N ω).tr)
  lg_ok _ := logS_ok h hk _
  lg_blind c hc δ hδ hs ω := congrArg (fun x => logS R (csAt R.k x)) (aft_P h hk adv N hc (k_pos R) (by omega) hδ hs ω).1
  s2_blind c hc δ hδ hs ω := congrArg (fun x => R.s2 (csAt (R.k + 2) x))
    (aft_P h hk adv N (c := c) (m := R.k + 2) (by omega) (by omega) (by omega) hδ hs ω).1
  s4_blind δ hδ hs ω := congrArg (fun x => R.s4 (csAt (R.k + 4) x))
    (aft_P h hk adv N (c := 2) (m := R.k + 4) (by omega) (by omega) (by omega) hδ hs ω).1
noncomputable def KQ : CheckQ Fq EQ Id {v // InQ R v} Om Unit where
  A := dealtQ h hk
  X := XQ
  f := R.f
  D := R.D
  S := R.S
  HD := R.hon R.D
  HS := R.hon R.S
  HD_D := hon_sub h hk _
  HS_S := hon_sub h hk _
  HS_dist := distinct_sub h hpQ ((S_nodup h).filter _) (hon_sub h hk _)
  HS_len := HS_len h hk
  coin := coinS R
  no := R.nq
  out := outQ R
  oblind := oblQ R
  deg_eq _ := rfl
  good_coin _ _ := rfl
  good_out _ _ := rfl
  good_oblind _ _ := rfl
  cover n := by
    rw [Setting.dimQ]
    match n with
    | ⟨.inl n, hn⟩ => exact .inl ⟨n, hn, Subtype.ext (congrArg Sum.inl (Nat.mod_eq_of_lt hn))⟩
    | ⟨.inr n, hn⟩ =>
      have hn' : n < R.nq + 32 := hn
      by_cases c : n < R.nq
      · exact .inr (.inl ⟨n, c, Subtype.ext (congrArg Sum.inr (Nat.mod_eq_of_lt hn'))⟩)
      · refine .inr (.inr ⟨n - R.nq, by omega, Subtype.ext (congrArg Sum.inr ?_)⟩)
        show R.nq + (n - R.nq) % 32 = n
        omega
  coin_inj k k' h1 h2 e := by
    rw [Setting.dimQ] at h1 h2
    have : k % 32 = k' % 32 := Sum.inl.inj (congrArg Subtype.val e)
    omega
  sh ω v j := shAtQ R ω (aft R R.k adv N ω) j v.1
  sh_moves δ hδ hs ω v j hj := by
    obtain ⟨J, -, -, e1, e2⟩ := shAt_congr (R := R) (ω := ω) (ω' := (dealtQ h hk).shift δ ω)
      (aft_inv adv h hk (sendInv_Q h hk hδ hs ω) (k_pos R) (by omega) N) j
    show shAtQ R ((dealtQ h hk).shift δ ω) _ j v.1 = shAtQ R ω _ j v.1 + _
    rw [e1, e2, (shiftQ h hk hδ ω j J).2.2.2.2 _ _ (mem_recv h hk hj), extD_val]; rfl
theorem check_bound : PrLe (fun ω => ((KP h hk adv N).Bad ω ∨ (KQ h hk adv N).Bad ω) ∧ (KP h hk adv N).Pass ω ∧
    (KQ h hk adv N).Pass ω) 1 (2 ^ 384) :=
  have z := sz h hk
  (check_384 _ _ z.work z.nP (Nat.le_refl _) z.fold z.nq).weaken (Nat.two_pow_pos _) (by decide +kernel)
end

end E2E.PE.Snd
