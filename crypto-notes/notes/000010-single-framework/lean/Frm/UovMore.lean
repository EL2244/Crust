import Frm.UovReuse
import Frm.StdKeyMix
namespace Frm.Oil
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Key Arith Unif
open Frm.Ov (cond tries)
set_option linter.unusedSectionVars false
attribute [local instance 5000] Classical.propDecidable

section
variable {K Key Pk Sa Vn U V J Pt In : Type} [CommRing K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]
/-- The premise on right inverses can always be met. -/
theorem inv_exists (S : Oil K Key Pk Sa Vn U V J) : ∃ col, S.Inv col :=
  ⟨fun k v i => if f : S.Full k v then (f fun j => if j = i then 1 else 0).choose else 0, fun k v f i j => by
    simp only [dif_pos f]; exact congrFun (f fun j => if j = i then 1 else 0).choose_spec j⟩

/-- **The verifier tests the target**: on a message and salt not yet hashed, it accepts with the probability that H gives P(σ). -/
theorem vf_fresh (S : Oil K Key Pk Sa Vn U V J) (p : Pk) (m : In) (σ : Sa × V) {uY τ} (e : look τ (m, σ.1) = none) :
    ((S.vf (Pt := Pt) (.inl p) m σ).run (lazy uY) τ).E (fun r => ind r.1) = (unif uY).Pr fun t => decide (S.P p σ.2 = t) := by
  simp only [vf, E_ask, E_ret, E_lazy_none e]; rfl

/-- The probability that one draw of vinegar values does not give full rank under the key k. -/
noncomputable def fails (S : Oil K Key Pk Sa Vn U V J) (k : Key) : Rat := (unifT Vn).Pr fun v => decide (¬ S.Full k (S.vin v))
/-- The signer that gives up, with no output, after r draws of vinegar values without full rank. -/
noncomputable def capped (S : Oil K Key Pk Sa Vn U V J) (Pt In : Type) (r : Nat) :
    Alg (MX Sa (J → V) V Key) (Pk ⊕ List Pt) In (Sa × V) (In × Sa) (J → K) :=
  { S.alg Pt In with
    eval := fun x m => let k := x.2.2.2
      .coin S.salt fun s => .ask (m, s) fun t => .coin (tries (fun v => S.Full k (S.vin v)) r) fun v =>
        .coin (cond fun y => S.P (S.pub k) (S.vin v + S.oil k y) = t) fun y => .ret (s, S.vin v + S.oil k y) }

variable {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col)
include h hc
/-- A slot (salt, M, v') signs each target: v' + M t is a preimage of t. -/
theorem slot_signs (k) {x} (hx : ((S.mayo col).slot K k).Supp x) (t : J → K) : S.P (S.pub k.2.2.2) (x.2.2.1 + app x.2.1 t) = t := by
  obtain ⟨s, -, hx⟩ := supp_bind hx
  obtain ⟨d, hd, rfl⟩ := supp_map hx
  obtain ⟨v, hv, hd⟩ := supp_bind hd
  obtain ⟨y, hy, rfl⟩ := supp_map hd
  have f := Ov.supp_cond hv
  have z := Ov.supp_cond hy
  funext j
  show S.P _ (S.vin v + S.oil k.2.2.2 (sub K y (app (col k.2.2.2 (S.vin v)) (S.P (S.pub k.2.2.2) (S.vin v)))) +
    app (fun i => S.oil k.2.2.2 (col k.2.2.2 (S.vin v) i)) t) j = _
  rw [← lin_app (h.lin _), Mod.add_assoc (K := K), ← lin_add (h.lin _), P_oil h, lin_add (A_lin h _ _), sub, A_lin h,
    A_inv h hc f, A_inv h hc f, z]
  show _ + (0 + -1 * S.P (S.pub k.2.2.2) (S.vin v) j + t j) = _
  grind

/-- The weighted sum of a list of vectors. -/
def comb {W : Type} [Mod K W] : List (K × W) → W | [] => 0 | (r, w) :: l => comb l + Mod.smul r w
omit h hc in
theorem comb_aff (v : V) (M : J → V) (l : List (K × (J → K))) :
    comb (l.map fun p => (p.1, v + app M p.2)) = Mod.smul (Arith.lsum l (·.1)) v + app M (comb l) := by
  have lin : ∀ (x y : J → K) (r : K), app M (x + Mod.smul r y) = app M x + Mod.smul r (app M y) := fun x y r => by
    unfold app
    rw [Lss.smul_msum, ← Lss.msum_add]
    exact Lss.msum_congr fun i _ => (Mod.add_smul (x i) (r * y i) _).trans (by rw [Mod.mul_smul])
  induction l with
  | nil => simp only [List.map_nil, comb, Arith.lsum_nil]; rw [lin_zero lin, Mod.zero_smul, Mod.zero_add (K := K)]
  | cons p l ih =>
    simp only [List.map_cons, comb, Arith.lsum_cons]
    have sw : ∀ a b c d : V, a + b + (c + d) = c + a + (b + d) := fun a b c d => by
      rw [Mod.add_comm (K := K) c a, Mod.add_assoc (K := K), Mod.add_assoc (K := K), ← Mod.add_assoc (K := K) b,
        Mod.add_comm (K := K) b c, Mod.add_assoc (K := K)]
    rw [ih, lin, Mod.smul_add, Mod.add_smul, sw]
/-- **Signatures on one slot combine**: for weights that add up to 1, the weighted sum of the values opened for some targets is a
preimage of the weighted sum of the targets, for each key. -/
theorem reuse_span (k) {x} (hx : ((S.mayo col).slot K k).Supp x) (l : List (K × (J → K))) (one : Arith.lsum l (·.1) = 1) :
    S.P (S.pub k.2.2.2) (comb (l.map fun p => (p.1, x.2.2.1 + app x.2.1 p.2))) = comb l := by
  rw [comb_aff, one, Mod.one_smul]; exact slot_signs h hc k hx _

/-- The difference of the two values is a non-zero vector of the oil space of k. -/
def Leaks (S : Oil K Key Pk Sa Vn U V J) (k : Key) (o : Option ((Sa × V) × (Sa × V))) : Prop :=
  ∃ a b y, o = some (a, b) ∧ sub K a.2 b.2 = S.oil k y ∧ S.oil k y ≠ 0
/-- **A reusable slot gives an oil vector**, for each key with some system of full rank, unless the two targets are equal. -/
theorem reuse_oil (hs : S.salt.mass = 1) {P : Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W) (hP : P.cor i = false)
    {m m' : In} (ne : m ≠ m') (uY : List (J → K)) (k : Key) (f : ∃ v, S.Full k (S.vin v)) :
    (unif uY).E (fun t => (unif uY).Pr fun t' => decide (t ≠ t')) ≤
      ((twice i W m m').out (S.reusable In col P uY k).sys).Pr fun o => decide (S.Leaks k o) := by
  unfold Pr
  rw [twice_run col hW hi hP ne]
  refine Rat.le_trans (le_of_eq' ?_) (E_mono_supp (f := fun _ => (unif uY).E fun t => (unif uY).E fun t' => ind (decide (t ≠ t')))
    fun x hx => E_mono _ fun t => E_mono _ fun t' => ?_)
  · rw [E_const, slot_mass h hs col (S.record k) f, Rat.one_mul]
  · by_cases e : t ≠ t'
    · obtain ⟨y, a, b⟩ := reuse h hc _ hx e
      rw [decide_eq_true e]; exact le_of_eq' (congrArg ind (decide_eq_true (p := S.Leaks k _) ⟨_, _, y, rfl, a, b⟩)).symm
    · rw [decide_eq_false e]; exact ind_nonneg _

/-- The signature formed by the two opened values. -/
def join (l : List (Sa × V)) : Option (Sa × V) := match l with | [a, b] => some (a.1, b.2) | _ => none
/-- **The program signs**: on a fresh slot for a key with some system of full rank, it opens two values, which form a signature
that the verifier accepts with probability 1. -/
theorem opened_verifies (hs : S.salt.mass = 1) {uY : List (J → K)} (hY : uY ≠ []) (k) (f : ∃ v, S.Full k.2.2.2 (S.vin v))
    (a : Nat) (W : List Pt) (m : In) (τ) :
    ((S.mayo col).slot K k).E (fun x =>
      (((trace ((S.mayo col).prog K) a [(S.alg Pt In).pub k, .inr W] m (two k x) 2 []).prog.bind fun l =>
        match join l with | some σ => S.vf ((S.alg Pt In).pub k) m σ | none => .ret false).run (lazy uY) τ).E fun r => ind r.1) = 1 := by
  refine (E_congr_supp fun x hx => ?_).trans (slot_mass h hs col k f)
  simp only [trace, Mayo.prog, hbind, HP.prog, two, List.nil_append, List.cons_append, Prog.bind, E_ask, E_ret, join, alg, vf]
  refine (E_congr_supp fun y hy => ?_).trans (lazy_mass hY τ (m, x.1))
  rw [E_lazy_some (Run.lazy_ext hy).1]
  exact congrArg ind (decide_eq_true (slot_signs h hc k hx y.1))

omit h hc in
theorem cond_le_tries {α : Type} [FinT α] (p : α → Prop) (r : Nat) {f : α → Rat} (hf : Test f) {ε : Rat} (h0 : 0 ≤ ε)
    (hε : (unifT α).Pr (fun a => decide (¬ p a)) ^ r ≤ ε) : (cond p).E f ≤ (tries p r).E f + ε := by
  by_cases e : ∃ a, p a
  · rw [Ov.tries_eq e]
    have a := E_test_le_one (cond p) hf
    have b : 0 ≤ (unifT α).Pr (fun a => decide (¬ p a)) ^ r := Rat.pow_nonneg (E_nonneg _ fun _ => ind_nonneg _)
    have := Rat.mul_le_mul_of_nonneg_left a b
    grind
  · have a : (cond p).E f = 0 := (E_congr_supp fun a ha => absurd ⟨a, Ov.supp_cond ha⟩ e).trans (E_zero _)
    have := E_nonneg (tries p r) fun a => (hf a).1
    grind
omit h hc in
theorem _root_.Frm.Mix.realizes_avg {κ H B A C A' C' : Type} {d : Dist κ} {R : Res H B A C} {Rk : κ → Res H B A C}
    {I : Res H B A' C'} {Ik : κ → Res H B A' C'} (hR : Mix d R Rk) (hI : Mix d I Ik) {σ : Simu A C A' C'} {δ : κ → Rat}
    (h : ∀ k, d.Supp k → Realizes (δ k) (Rk k) σ (Ik k)) : Realizes (d.E δ) R σ I := fun α T g hg => by
  rw [hR, hI.simu σ, ← E_add]
  exact E_mono_supp fun k hk => h k hk α T g hg
omit h hc in
theorem fails_nn (S : Oil K Key Pk Sa Vn U V J) (k) : 0 ≤ S.fails k := E_nonneg _ fun _ => ind_nonneg _
omit h hc in
theorem fails_pow (S : Oil K Key Pk Sa Vn U V J) (k) (i : Nat) : S.fails k ^ i ≤ 1 := by
  induction i with
  | zero => exact le_of_eq' (Rat.pow_zero _)
  | succ i ih =>
    have := Rat.mul_le_mul_of_nonneg_left (show S.fails k ≤ 1 from E_test_le_one _ (test_ind _)) (Rat.pow_nonneg (n := i) (S.fails_nn k))
    rw [Rat.pow_succ]; grind
theorem outSim_capped (uY) (r : Nat) (k : Key) : OutSim ((S.mayo col).prog K (Pt := Pt) (In := In))
    ((S.capped Pt In r).at (0, 0, 0, k)) ((S.mayo col).slot K) Sum.inr some 2 uY (Mayo.sim K) (S.fails k ^ r) where
  key _ _ _ _ _ e := nomatch e
  slot x a g W m τ hk e G hG := by
    obtain rfl := supp_pure hk
    have h0 : 0 ≤ S.fails k ^ r := Rat.pow_nonneg (S.fails_nn k)
    have := (outSim (S := S.fix k) ⟨h.quad, h.lin, h.vanish⟩ hc uY).slot (0, 0, 0, k) a g W m τ
      ⟨1 * 1, List.mem_singleton.2 rfl, by grind⟩ e G hG
    rw [Rat.add_zero] at this
    refine Rat.le_trans this ?_
    simp only [alg, capped, fix, Alg.at, Mayo.sim, Prog.bind, E_coin, E_ask, E_ret]
    have up : ∀ {β : Type} (d : Dist β) (f f' : β → Rat), (∀ b, f b ≤ f' b + S.fails k ^ r) → d.E f ≤ d.E f' + S.fails k ^ r :=
      fun d f f' l => Rat.le_trans (E_mono d l) (by rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ h0 fun _ _ => Rat.le_refl))
    exact up _ _ _ fun s => up _ _ _ fun y => cond_le_tries _ r
      (fun v => ⟨E_nonneg _ fun _ => (hG _).1, E_test_le_one _ fun _ => hG _⟩) h0 Rat.le_refl
/-- **The signer with a bound on the number of draws**: a forgery on any MPC layer for linear maps is an EUF-CMA forgery against
the signer that gives up after r draws, up to δ + n ε, where ε is the probability, over key and draws, that r draws fail. -/
theorem capped_cma {δ : Rat} {A' C' : Type} (r : Nat) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List (J → K)} (hY : uY ≠ [])
    {R : Res (BH Pt (Lab Nat In) (MX Sa (J → V) V Key) (Sa × V)) (BB (Pk ⊕ List Pt) (Sa × V)) A' C'} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n))) (T) :
    forge P true S.vf (scheme ((S.mayo col).prog K) P uY R) T ≤ cma (S.capped Pt In r) S.vf uY (Ev.toCma
      (((((σ.left _ _).right _ _).comp (simRun ((S.mayo col).prog K) P (linBox K P.cor Q) _ _)).comp
        (simStd ((S.mayo col).prog K) P Sum.inr some n (Mayo.sim K))).absorb T)) + (δ + n * S.gen.E fun k => S.fails k ^ r) := by
  have m := Std.mixes (uY := uY) ((S.mayo col).prog K) (S.capped Pt In r) P 0 ((S.mayo col).slot K) Sum.inr n
  have a := m.1.realizes_avg m.2 (σ := simStd ((S.mayo col).prog K) P Sum.inr some n (Mayo.sim K))
    (δ := fun x => n * S.fails x.2.2.2 ^ r) fun x hx => by
      obtain ⟨k, -, rfl⟩ := supp_map (show (S.gen.map fun k => ((0, 0, 0, k) : MX Sa (J → V) V Key)).Supp x from hx)
      exact sim_realizes (F := (S.capped Pt In r).at (0, 0, 0, k)) P 0 n hY (Rat.pow_nonneg (S.fails_nn k)) ((S.mayo col).shape K) (outSim_capped h hc uY r k)
  have e : (S.capped Pt In r).gen.E (fun x => (n : Rat) * S.fails x.2.2.2 ^ r) = n * S.gen.E fun k => S.fails k ^ r :=
    (E_map (fun k => ((0, 0, 0, k) : MX Sa (J → V) V Key)) S.gen _).trans (E_mul_left _ _ _)
  rw [e] at a
  exact Ev.realizes_cma P true S.vf _ uY (master ((S.mayo col).prog K) P (linBox K P.cor Q) rfl (lin_reads _ _) uY hR a) T
omit h hc in
/-- **Keys without a system of full rank** are at most as likely as r failed draws. -/
theorem none_full (S : Oil K Key Pk Sa Vn U V J) [Nonempty Vn] (r : Nat) :
    S.gen.Pr (fun k => decide (¬ ∃ v, S.Full k (S.vin v))) ≤ S.gen.E fun k => S.fails k ^ r := E_mono _ fun k => by
  by_cases f : ∃ v, S.Full k (S.vin v)
  · simp only [f, not_true_eq_false, decide_false, ind_false]; exact Rat.pow_nonneg (S.fails_nn k)
  · have : S.fails k = 1 := (E_congr _ fun v => congrArg ind (decide_eq_true (p := ¬ S.Full k (S.vin v)) fun x => f ⟨v, x⟩)).trans (unifT_mass Vn)
    have e : (1 : Rat) ^ r = 1 := by induction r with | zero => rfl | succ r ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [this, e]; exact ind_le_one _
omit h hc in
/-- **The term of capped_cma with good keys**: at most the bound for the keys in G plus the probability of the other keys. -/
theorem capped_term (S : Oil K Key Pk Sa Vn U V J) (r : Nat) (G : Key → Prop) {ε : Rat} (h0 : 0 ≤ ε)
    (hG : ∀ k, G k → S.fails k ^ r ≤ ε) : S.gen.E (fun k => S.fails k ^ r) ≤ ε + S.gen.Pr fun k => decide (¬ G k) := by
  have one : ∀ k, S.fails k ^ r ≤ 1 := fun k => S.fails_pow k r
  refine Rat.le_trans (E_mono _ (g := fun k => ε + ind (decide (¬ G k))) fun k => ?_) ?_
  · by_cases g : G k
    · have := hG k g; have := ind_nonneg (decide (¬ G k)); grind
    · have := one k; rw [decide_eq_true g, ind_true]; grind
  · rw [E_add]; exact Rat.add_le_add_right.2 (E_le_const _ h0 fun _ _ => Rat.le_refl)
end

section
variable {K Sa : Type} [Field K] [FinT K] [Mod K Sa] {v m : Nat}
/-- **A draw fails with probability 1 / |K| for the key of uov_full, and always for the zero key.** So no bound below 1 holds for all
keys of UOV, while the term of capped_cma is |K|^(−r) plus the probability of the other keys. -/
theorem uov_fails (gen : Dist (UKey K (v + 1) (m + 1) (m + 1))) (salt : Dist Sa) (O : Mat K (v + 1) (m + 1)) (r : Nat) :
    let S := uov gen salt; let k := key O fun j a => a = j
    S.fails k = 1 / card K ∧ S.fails (key O fun _ _ => False) = 1 ∧
      gen.E (fun k => S.fails k ^ r) ≤ (1 / card K) ^ r + gen.Pr fun k' => decide (k' ≠ k) := by
  intro S k
  have A : ∀ x y j, S.A k (S.vin x) y j = x 0 * y j := fun x y j => by
    rw [key_A, lsum_one j fun a n => by simp only [n, if_false]]; simp only [if_true]
  have nz : (1 : K) ≠ 0 := fun e => Field.zero_ne_one e.symm
  have f : ∀ x, ¬ S.Full k (S.vin x) ↔ x 0 = 0 := fun x =>
    ⟨fun n => Classical.byContradiction fun z => n fun t => ⟨fun j => (x 0)⁻¹ * t j, funext fun j => by
        rw [A]; have := Field.mul_inv_cancel z; grind⟩,
     fun z F => by obtain ⟨y, e⟩ := F fun _ => 1; have := congrFun e 0; rw [A, z] at this; exact nz (by grind)⟩
  have sh : ∀ c : K, (unifT (Fin (v + 1) → K)).E (fun x => ind (decide (c = x 0))) = S.fails k := fun c => by
    refine Eq.trans (E_congr _ fun x => ?_) (unifT_bij (fun x i => x i - c) (fun x i => x i + c)
      (fun _ => funext fun _ => by grind) (fun _ => funext fun _ => by grind) fun x => ind (decide (¬ S.Full k (S.vin x))))
    exact congrArg ind (decide_eq_decide.2 (by rw [f]; constructor <;> intro <;> grind))
  haveI : Nonempty K := ⟨0⟩
  haveI : Nonempty (Fin (v + 1) → K) := ⟨fun _ => 0⟩
  have a : S.fails k = 1 / card K := by
    have e := E_comm (unifT K) (unifT (Fin (v + 1) → K)) fun c x => ind (decide (c = x 0))
    simp only [sh, Comp.Mac.unif_point, E_const, unifT_mass, Rat.one_mul] at e
    exact e
  refine ⟨a, (E_congr _ fun x => congrArg ind (decide_eq_true (p := ¬ S.Full _ (S.vin x)) fun F => ?_)).trans
    (unifT_mass (Fin (v + 1) → K)), ?_⟩
  · obtain ⟨y, e⟩ := F fun _ => 1
    have := congrFun e 0
    rw [key_A, show (sum (Fin (m + 1)) fun a => if False then y a else 0) = 0 from lsum_eq_zero fun _ _ => if_neg id] at this
    exact nz (by grind)
  · exact S.capped_term r (· = k) (a ▸ Rat.pow_nonneg (S.fails_nn k)) fun k' e => le_of_eq' (by rw [e, a])
end

variable {K Sa Pt In : Type} [CommRing K] [FinT K] [Mod K Sa] {v o m κ : Nat}
/-- **UOV and MAYO key by key**: one simulator, made for the keys of gen, serves each key k. UOV is the case of S with o = m. -/
theorem uov_mayo_key (gen : Dist (UKey K v o m)) (salt : Dist Sa) (E : Fin κ → Fin κ → Mat K m m) (P : Pol Pt) (n : Nat)
    {uY : List (Fin m → K)} (hY : uY ≠ []) (k : UKey K v o m) : let S := uov gen salt; let S' := S.whip κ E
    (∀ col, S.Inv col → Realizes 0
      (ideal ((S.mayo col).prog K) P 0 uY (stdSrc ((S.fix k).alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n))
      (simStd ((S.mayo col).prog K) P Sum.inr some n (Mayo.sim K)) (((S.fix k).alg Pt In).res P true uY)) ∧
    ∀ col, S'.Inv col → Realizes 0
      (ideal ((S'.mayo col).prog K) P 0 uY (stdSrc ((S'.fix k).alg Pt In).gen (S'.alg Pt In).pub ((S'.mayo col).slot K) Sum.inr n))
      (simStd ((S'.mayo col).prog K) P Sum.inr some n (Mayo.sim K)) (((S'.fix k).alg Pt In).res P true uY) :=
  ⟨fun _ hc => oil_realizes_key (uov_ok gen salt) hc P n hY k, fun _ hc => oil_realizes_key (whip_ok (uov_ok gen salt) κ E) hc P n hY k⟩
end Frm.Oil
