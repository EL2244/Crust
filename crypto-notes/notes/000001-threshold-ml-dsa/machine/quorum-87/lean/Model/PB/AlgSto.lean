import Model.PB.AlgLin
import Model.PF.Prod
namespace E2E.PB.Alg
open Lean.Grind MM Fields Classical Skel Skel.Dist
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo tab

theorem form_key_congr' (E : Env) (o : Sec) {b b' : Sec} (hp : ∀ n, n < 3968 → b.p n = b'.p n)
    (hq : ∀ n, n < 1792 → b.q n = b'.q n) (w : What) : form E o b w = form E o b' w := by
  cases w with
  | load ρ K => simp only [form]; exact vec_ext (tab_congr fun n hn => by rw [hp n (by omega)]) rfl
  | v st I L =>
    simp only [form]
    refine vec_ext (List.map_congr_left fun x _ => ?_) rfl
    simp only [vShare]
    rw [hp 3840 (by omega), sum127_congr _ (Γ := polyP b.p 3840 0) (Γ' := polyP b'.p 3840 0) fun j hj => by
      rw [polyP, polyP, Sig.NP.coeff_ofCoeffs _ (by omega), Sig.NP.coeff_ofCoeffs _ (by omega), hp _ (by omega)]]
  | _ => rfl
theorem form_nokey' (E : Env) (o b b' : Sec) : form E o b .seed = form E o b' .seed ∧
    (∀ ρ d, form E o b (.tz ρ d) = form E o b' (.tz ρ d)) ∧ ∀ V, form E o b (.tee V) = form E o b' (.tee V) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem hk_p_out (k : FKey) {n : Nat} (h : ¬ n < 3968) : (hk k).p n = 0 := by
  simp only [hk]; rw [if_neg (by omega), if_neg h]
theorem hk_q_out (k : FKey) {n : Nat} (h : ¬ n < 1792) : (hk k).q n = 0 := by simp only [hk]; rw [if_neg h]
theorem plus_sec' {v : Vec} (hv : v.Len (3968, 1792)) (k : FKey) (C : List Id) (i : Id) :
    (v.plus (hk k).vec C i).sec = v.sec.add ((hk k).at C i) ∧ (v.plus (hk k).vec C i).Len (3968, 1792) := by
  obtain ⟨h1, h2⟩ := hv
  simp only [] at h1 h2
  refine ⟨sec_ext (fun n => ?_) fun n => ?_, ?_, ?_⟩
  · simp only [Vec.sec, Vec.plus, Sec.vec, Sec.add, Sec.at]
    rw [getD_zip _ _ (by grind) (by rw [tab_len, h1]), tab_getD]
    split
    · rfl
    · rw [hk_p_out k ‹_›]
  · simp only [Vec.sec, Vec.plus, Sec.vec, Sec.add, Sec.at]
    rw [getD_zip _ _ (by grind) (by rw [tab_len, h2]), tab_getD]
    split
    · rfl
    · rw [hk_q_out k ‹_›]
  · simp only [Vec.plus, Sec.vec, List.length_zipWith, tab_len, h1]; rfl
  · simp only [Vec.plus, Sec.vec, List.length_zipWith, tab_len, h2]; rfl
theorem stored_len' (kd : Kind) (o : Sec) (d : Vec) : (stored kd o d).Len (3968, 1792) := by
  unfold stored; split <;> exact ⟨tab_len _ _, tab_len _ _⟩
theorem stored_plus' (kd : Kind) (o a : Sec) (d : Vec) (k : FKey) (hp : ∀ n, n < 3968 → a.p n = (hk k).p n)
    (hq : ∀ n, n < 1792 → a.q n = (hk k).q n) (C : List Id) (i : Id) :
    stored kd (o.add (a.at C i)) d = (stored kd o d).plus (hk k).vec C i := by
  unfold stored
  split <;> simp only [Vec.plus, Sec.vec] <;>
    refine vec_ext (tab_zip _ fun n hn => ?_) (tab_zip _ fun n hn => ?_) <;> simp only [conved, Sec.add, Sec.at]
  · rw [hp n hn]
  · rw [hq n hn]; grind
  · rw [hp n hn]; grind
  · rw [hq n hn]; grind
theorem stored_fit' (kd : Kind) {f : Nat} {H : List Id} {o : Id → Sec} {a : Sec} (ho : FitS f H o a) (d : Vec) :
    FitS f H (fun j => (stored kd (o j) d).sec) (stored kd a d).sec := by
  unfold stored
  split <;> refine ⟨fun n => ?_, fun n => ?_⟩ <;> simp only [Vec.sec, tab_getD] <;> split
  · exact ho.1 n
  · exact Fit.const _ _ _ _
  · exact (ho.2 n).add (Fit.const _ _ _ _)
  · exact Fit.const _ _ _ _
  · exact (ho.1 n).add (Fit.const _ _ _ _)
  · exact Fit.const _ _ _ _
  · exact (ho.2 n).add (Fit.const _ _ _ _)
  · exact Fit.const _ _ _ _

theorem visK_add' (k : FKey) (a : Sec) (w0 w : Nat → Int) :
    (visK a w0 (xOf k w) k.sd).1.add (hidK k w) = newK a w0 ⟨k.s, k.sd, w⟩ ∧
    (visK a w0 (xOf k w) k.sd).2 = (leadK a w0 ⟨k.s, k.sd, w⟩, fun _ => 0) := by
  refine ⟨sec_ext (fun n => ?_) fun n => ?_, Prod.ext (funext fun n => ?_) rfl⟩
  · simp only [visK, Sec.add, hidK, newK, hk]
    by_cases h1 : n < 3840
    · simp only [h1, show n < 5504 by omega, show n < 3968 by omega, if_true]; grind
    by_cases h2 : n < 3968
    · simp only [h1, h2, show n < 5504 by omega, if_true, if_false]; grind
    by_cases h3 : n < 5504
    · simp only [h1, h2, h3, if_true, if_false]; grind
    by_cases h4 : n < 5506
    · simp only [h1, h2, h3, h4, if_true, if_false]; grind
    by_cases h6 : n < 5518
    · simp only [h1, h2, h3, h4, h6, if_true, if_false]; grind
    by_cases h7 : n < 5604
    · simp only [h1, h2, h3, h4, h6, h7, if_true, if_false]
      rw [Ring.intCast_sub]; grind
    · simp only [h1, h2, h3, h4, h6, h7, if_false]; grind
  · simp only [visK, Sec.add, hidK, newK, xOf]
    by_cases h1 : n < 3840
    · simp only [h1, show n < 3926 by omega, if_true, Ring.intCast_sub]; grind
    by_cases h2 : n < 3926
    · simp only [h1, h2, if_true, if_false, Ring.intCast_sub]; grind
    · simp only [h1, h2, if_false]; grind
  · simp only [visK, leadK, xOf]
    by_cases h1 : n < 3840
    · simp only [h1, if_true]
    · simp only [h1, if_false]

theorem cast_flip (a : Int) (b : Nat) : ((((a - b) % 16291530649).toNat : Nat) : FP) = (a : FP) - (b : FP) := by
  have h : ((((a - b) % 16291530649).toNat : Nat) : Int) = (a - b) % 16291530649 := Int.toNat_of_nonneg (by omega)
  rw [← Ring.intCast_natCast, h]
  have := Sig.ZP.intCast_emod (p := 16291530649) (a - b)
  rw [show ((16291530649 : Nat) : Int) = 16291530649 from rfl] at this
  rw [this, Ring.intCast_sub, Ring.intCast_natCast]
theorem visB_add' (k : FKey) (f K : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (yk : Nat → Fq) (d : BatchDraw) :
    (visB K yk d.sh).add (hidB k f K live ins xk d) = newB f K live ins xk yk (flip k d) := by
  refine sec_ext (fun n => ?_) fun n => ?_
  · simp only [visB, Sec.add, hidB]
    by_cases h : n < 3840
    · simp only [h, if_true, newB, flip]; rw [cast_flip]; grind
    · simp only [h, if_false]
      rw [show (newB f K live ins xk (fun _ => 0) (flip k d)).p n = (newB f K live ins xk yk (flip k d)).p n from rfl]; grind
  · simp only [visB, Sec.add, hidB, newB]
    split <;> grind

theorem newB_congr (f K : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (yk : Nat → Fq) {sh sh' : Nat → Nat} (x dt nonceKit ex)
    (h : ∀ n, n < 3840 → (sh n : FP) = (sh' n : FP)) :
    newB f K live ins xk yk ⟨sh, x, dt, nonceKit, ex⟩ = newB f K live ins xk yk ⟨sh', x, dt, nonceKit, ex⟩ := by
  refine sec_ext (fun n => ?_) fun n => rfl
  have e : ∀ (F : Nat → FP) (k' : Nat), Sig.sumTo 15 (fun i => F i * slotL k' fun j => (sh (256 * i + j) : FP))
      = Sig.sumTo 15 (fun i => F i * slotL k' fun j => (sh' (256 * i + j) : FP)) := fun F k' =>
    Sig.sumTo_congr fun i hi => congrArg (F i * ·) (Sig.sumTo_congr fun j hj => congrArg (om ^ (k' * j) * ·) (h _ (by omega)))
  have hn : BatchDraw.nonce ⟨sh, x, dt, nonceKit, ex⟩ = BatchDraw.nonce ⟨sh', x, dt, nonceKit, ex⟩ := rfl
  simp only [newB, e, hn]
  by_cases c : n < 3840
  · simp only [c, if_true]; exact h n c
  · simp only [c, if_false]
theorem prodF_map {J α β : Type} [DecidableEq J] (k : J → Dist α) (φ : J → α → β) (e₀ : J → α) (u : List J)
    (G : (J → β) → Rat) : (prodF k e₀ u).E (fun e => G fun j => φ j (e j))
      = (prodF (fun j => (k j).map (φ j)) (fun j => φ j (e₀ j)) u).E G := by
  induction u generalizing G with
  | nil => simp only [prodF, E_pure]
  | cons a u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ fun x => ?_
    rw [← ih fun e => G (setAt e a (φ a x))]
    refine E_congr _ fun e => congrArg G (funext fun j => ?_)
    unfold setAt; split
    · subst_vars; rfl
    · rfl
theorem prodF_default {J α : Type} [DecidableEq J] (k : J → Dist α) (e₀ e₁ : J → α) (u : List J) (G : (J → α) → Rat)
    (hG : ∀ e e', (∀ j ∈ u, e j = e' j) → G e = G e') : (prodF k e₀ u).E G = (prodF k e₁ u).E G := by
  induction u generalizing G with
  | nil => simp only [prodF, E_pure]; exact hG _ _ fun _ h => nomatch h
  | cons a u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ fun x => ih _ fun e e' h => hG _ _ fun j hj => ?_
    unfold setAt; split
    · rfl
    · exact h j ((List.mem_cons.1 hj).resolve_left ‹_›)
theorem unif_flip (c : FP) : Eqv ((unifNat 16291530649).map fun x : Nat => c - (x : FP))
    ((unifNat 16291530649).map fun x : Nat => (x : FP)) := fun g => by
  rw [E_map, E_map]
  have a := PF.unifNat_Zp Fields.P (fun y : FP => g (c - y))
  have b := PF.unifNat_Zp Fields.P g
  exact a.trans ((PF.unifT_inj (fun y : FP => c - y) (fun a b h => by grind) g).trans b.symm)
attribute [local irreducible] unifNat
theorem flip_core (N : Nat) (c : Nat → Int) (F : (Nat → Nat) → Rat)
    (hF : ∀ sh sh' : Nat → Nat, (∀ n, n < N → (sh n : FP) = (sh' n : FP)) → F sh = F sh') :
    (draws (unifNat 16291530649) 0 N).E F
      = (draws (unifNat 16291530649) 0 N).E fun sh => F fun n => ((c n - sh n) % 16291530649).toNat := by
  have hΨ : ∀ e e' : Nat → FP, (∀ j ∈ List.range N, e j = e' j) → F (fun n => (e n).val) = F fun n => (e' n).val :=
    fun e e' h => hF _ _ fun n hn => by rw [h n (List.mem_range.2 hn)]
  have l : ∀ sh : Nat → Nat, F sh = F fun n => ((sh n : Nat) : FP).val :=
    fun sh => hF _ _ fun n _ => (Sig.ZP.natCast_val _).symm
  have r : ∀ sh : Nat → Nat, F (fun n => ((c n - sh n) % 16291530649).toNat) = F fun n => ((c n : FP) - (sh n : FP)).val :=
    fun sh => hF _ _ fun n _ => (cast_flip _ _).trans (Sig.ZP.natCast_val _).symm
  rw [E_congr _ l, E_congr _ r]
  unfold draws
  have a := prodF_map (fun _ => unifNat 16291530649) (fun _ (x : Nat) => (x : FP)) (fun _ => 0) (List.range N)
    fun e => F fun n => (e n).val
  have b := prodF_map (fun _ => unifNat 16291530649) (fun n (x : Nat) => (c n : FP) - (x : FP)) (fun _ => 0) (List.range N)
    fun e => F fun n => (e n).val
  exact a.trans ((prodF_default _ _ (fun _ => 0) _ _ hΨ).trans ((prodF_congr _ (fun j _ => unif_flip (c j)) _).symm.trans
    ((prodF_default _ _ _ _ _ hΨ).trans b.symm)))
attribute [local irreducible] draws newB
theorem flip_law' (k : FKey) (f K f' K' : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (yk : Nat → Fq) (G : Sec → Rat) :
    (batchDraw f K).E (fun d => G (newB f' K' live ins xk yk d)) =
      (batchDraw f K).E fun d => G (newB f' K' live ins xk yk (flip k d)) := by
  simp only [batchDraw, E_bind, E_map]
  generalize rowL.blockLaw = D1
  generalize draws (dtLaw f) (fun _ => (fun _ => 0, fun _ => 0)) K = D2
  generalize draws kitDraw ⟨0, fun _ => 0, fun _ => 0⟩ (nKit K) = D3
  generalize draws (unifNat 16291530649) 0 262144 = D4
  exact flip_core 3840 k.s (fun sh => D1.E fun x => D2.E fun dt => D3.E fun nonceKit => D4.E fun ex =>
      G (newB f' K' live ins xk yk ⟨sh, x, dt, nonceKit, ex⟩))
    fun sh sh' h => E_congr _ fun x => E_congr _ fun dt => E_congr _ fun nonceKit => E_congr _ fun ex =>
      congrArg G (newB_congr _ _ _ _ _ _ _ _ _ _ h)

end E2E.PB.Alg
