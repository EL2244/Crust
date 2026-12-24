import Frm.InvPin
import Frm.InvRuns
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Live
variable {Pt Ky Pk Sp In Out HX HY K G G₂ Gt : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt]

/-- Compute the signature from the values delivered to the first party after the echo, and verify it under the public key. -/
noncomputable def check {O : Type} (vf : Pub Pt Pk Unit → In → Out → Prog HX HY Bool) (out : List O → Out) (m : In) :
    Pub Pt Pk Unit ⊕ Bool → List (List (Option O)) → Prog HX HY Bool
  | .inl pk, _ :: l => vf pk m (out (l.filterMap fun r => r.head?.join))
  | _, _ => .ret false
/-- For each allowed set with an honest member and each complete layer for linear maps over the standard source, the network that
delivers gets values whose image under out passes the verifier with probability at least c, up to the error of the layer. -/
def Cls.SignsStd (D : Cls Ky Pk Unit In (V K) (W K G) HX HY) (key : V K → Ky) (vf : ∀ Pt, Pub Pt Pk Unit → In → Out → Prog HX HY Bool)
    (out : List (W K G) → Out) (c : Rat) : Prop :=
  ∀ (Pt A C : Type) (P : Pol Pt) (Q : List Pt → Prop) (S : List Pt), P.ok S → Q S → S.Nodup → (∃ i ∈ S, P.cor i = false) →
    ∀ uY : List HY, uY ≠ [] → ∀ n g, g < n → ∀ (m : In) (δ : Rat) (R : Res _ _ A C) ρ,
      Complete δ (Ev.linBox K P.cor Q z4) (D.stdSrc key n) R ρ → let U := S.filter fun i => !P.cor i
      c ≤ Ev.pr (scheme D.std P uY R)
        (((ρ.left HX HY).right _ _).absorb (honestRun (setup U S (some g)) true U none g m D.d (check (vf Pt) out m))) + δ
/-- The same with the public part of the slot, which the source returns beside the public key. -/
noncomputable def checkSrc {O : Type} (vf : Pub Pt Pk Sp → In → Out → Prog HX HY Bool) (out : Sp → List O → Out) (m : In) :
    SC Pk Sp × SC Pk Sp → List (List (Option O)) → Prog HX HY Bool
  | (.pk y, .sp s), l => vf (.key y) m (out s (l.tail.filterMap fun r => r.head?.join))
  | _, _ => Prog.fail
/-- The same for the program and the source of Plain.Secure, whose slots are drawn at the outset and may have a public part. -/
def Cls.SignsSrc (D : Cls Ky Pk Sp In (V K) (W K G) HX HY) (vf : ∀ Pt, Pub Pt Pk Sp → In → Out → Prog HX HY Bool)
    (out : Sp → List (W K G) → Out) (c : Rat) : Prop :=
  ∀ (Pt A C : Type) (P : Pol Pt) (Q : List Pt → Prop) (S : List Pt), P.ok S → Q S → S.Nodup → (∃ i ∈ S, P.cor i = false) →
    ∀ uY : List HY, uY ≠ [] → ∀ n g, g < n → ∀ (m : In) (δ : Rat) (R : Res _ _ A C) ρ,
      Complete δ (Ev.linBox K P.cor Q z4) (D.src n) R ρ → let U := S.filter fun i => !P.cor i
      c ≤ Ev.pr (scheme D.prg P uY R)
        (((ρ.left HX HY).right _ _).absorb (honestRun (setupSrc U S g) true U none g m D.d (checkSrc (vf Pt) out m))) + δ
/-- Sessions give valid signatures on both sources. -/
def Cls.Signs (D : Cls Ky Pk Unit In (V K) (W K G) HX HY) (key : V K → Ky) (vf : ∀ Pt, Pub Pt Pk Unit → In → Out → Prog HX HY Bool)
    (out : List (W K G) → Out) (c : Rat) : Prop := D.SignsStd key vf out c ∧ D.SignsSrc vf (fun _ => out) c

theorem first_rows {O : Type} (i : Pt) (U : List Pt) : ∀ (d : Nat) (l : List O), l.length ≤ d →
    ((rows (i :: U) d l).filterMap fun r => r.head?.join) = l
  | 0, [], _ => rfl
  | d + 1, [], _ => by simpa [rows] using first_rows (O := O) i U d [] (Nat.zero_le _)
  | d + 1, a :: l, h => by simpa [rows] using first_rows i U d l (Nat.le_of_succ_le_succ h)
theorem go_length {Sp X O : Type} (C : Cls Ky Pk Sp In X O HX HY) (k e m h) : ∀ j vs, (C.go k e m h j vs).length ≤ j
  | 0, _ => Nat.le_refl _
  | j + 1, vs => by rw [Cls.go]; split; exact Nat.succ_le_succ (go_length C k e m h j _); exact Nat.zero_le _

theorem honest_cons {cor : Pt → Bool} {S : List Pt} (h : ∃ i ∈ S, cor i = false) : ∃ i l, (S.filter fun i => !cor i) = i :: l := by
  obtain ⟨i, a, b⟩ := h
  exact List.exists_cons_of_ne_nil (List.ne_nil_of_mem (a := i) (by simp [a, b]))
/-- What a class needs for its sessions to give signatures that pass the test t with probability c. -/
structure Passes (D : Cls Ky Pk Sp In (V K) (W K G) HX HY) (t : Pk → In → HY → Out → Prop) (out : Sp → List (W K G) → Out) (c : Rat)
    (gen : Dist Ky) : Prop where
  depth : 0 < D.d
  echo : D.o0 = (0, 0, 0)
  lin : ∀ y s m z vs ψ a, D.nx y s m z vs = some ψ → Lin K [0, a + 1] fun v => ψ (v 0) (v (a + 1))
  keys : gen.mass = 1
  slots : ∀ k, gen.Supp k → (D.slot k).mass = 1
  pass : ∀ k, gen.Supp k → ∀ m y, c ≤ (D.slot k).E fun e => ind (decide (t (D.pk k) m y (out e.1 (D.go k e m y D.d []))))
theorem Passes.opens {D : Cls Ky Pk Sp In (V K) (W K G) HX HY} {t : Pk → In → HY → Out → Prop} {out c gen} (h : Passes D t out c gen)
    {P : Pol Pt} {Q : List Pt → Prop} {S : List Pt} (ok : P.ok S) (q : Q S) (nd : S.Nodup) (hon : ∃ i ∈ S, P.cor i = false) (g m y s x z) :
    Opens D.prg P (Ev.linBox K P.cor Q z4) g m (recs (.key y, x) (.slot S s, z)) S (S.filter fun i => !P.cor i) := by
  refine ⟨rfl, fun _ _ h => h.reads, rfl, ok, q, fun i => by simp, nd.filter _, ?_, fun _ => ⟨fun _ _ r => ?_, fun _ _ _ => rfl⟩,
    fun vs y φ e => ?_⟩
  · obtain ⟨i, a, b⟩ := hon; exact List.ne_nil_of_mem (a := i) (by simp [a, b])
  · show D.o0 = D.o0 + Mod.smul r D.o0
    rw [h.echo]; exact ((Mod.zero_add (K := K) _).trans (Lss.smul_zero (K := K) r)).symm
  · obtain ⟨ψ, k, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h.lin _ _ _ _ _ _ g k
theorem Passes.src {D : Cls Ky Pk Sp In (V K) (W K G) HX HY} {t : Pk → In → HY → Out → Prop} {out c} (h : Passes D t out c D.gen)
    {vf : ∀ Pt, Pub Pt Pk Sp → In → Out → Prog HX HY Bool}
    (hv : ∀ Pt y m o, vf Pt (.key y) m o = .ask (D.pt m) fun z => .ret (decide (t y m z o))) : D.SignsSrc vf out c :=
    fun Pt A C P Q S ok q nd hon uY hY n g lt m δ R ρ cp => by
  intro U
  have e : checkSrc (vf Pt) out m = D.after m fun y s z l => .ret (decide (t y m z (out s (l.tail.filterMap fun r => r.head?.join)))) :=
    funext fun ⟨a, b⟩ => funext fun l => by cases a <;> cases b <;> first | exact hv _ _ _ _ | rfl
  rw [e]
  refine Rat.le_trans ?_ (Cls.complete (o := none) h.depth h.slots cp lt (fun k e => h.opens ok q nd hon g m _ _ _ _) (.inl rfl) _ _ Ev.test_id)
  obtain ⟨i, l, e⟩ := honest_cons hon
  simp only [E_bind, E_map, E_ret]
  refine Rat.le_trans (le_of_eq' (by rw [E_const, h.keys, Rat.one_mul] : D.gen.E (fun _ => c) = c).symm) (E_mono_supp fun k hs => ?_)
  rw [E_comm]
  refine Rat.le_trans (le_of_eq' (by rw [E_const, Std.lazy_mass hY, Rat.one_mul] :
    (lazy uY [] (D.pt m)).E (fun _ => c) = c).symm) (E_mono _ fun r => Rat.le_trans (h.pass k hs m r.1) (le_of_eq' (E_congr _ fun x => ?_)))
  simp only [rows, e, List.tail, first_rows i l _ _ (go_length D k x m r.1 _ _), id]
theorem Passes.signs {D : Cls Ky Pk Unit In (V K) (W K G) HX HY} {t : Pk → In → HY → Out → Prop} {out : List (W K G) → Out} {c}
    (h : Passes D t (fun _ => out) c D.gen) {key : V K → Ky} (hk : ∀ k, key (D.kval k) = k)
    {vf : ∀ Pt, Pub Pt Pk Unit → In → Out → Prog HX HY Bool}
    (hv : ∀ Pt y m o, vf Pt (.key y) m o = .ask (D.pt m) fun z => .ret (decide (t y m z o))) : D.Signs key vf out c := by
  refine ⟨fun Pt A C P Q S ok q nd hon uY hY n g lt m δ R ρ cp => ?_, h.src hv⟩
  intro U
  refine Rat.le_trans ?_ (std_complete (Γ := D.std) (W := S) (V := U) (P := P) (uY := uY) (m := m) (o := none) cp rfl lt (fun x k _ _ => ?_)
    ((std_shape D).depth g · m) (.inl rfl) (check (vf Pt) out m) _ Ev.test_id)
  · obtain ⟨i, l, e⟩ := honest_cons hon
    simp only [E_bind, E_map, hk, E_run_bind]
    refine Rat.le_trans (le_of_eq' (by rw [E_const, h.keys, Rat.one_mul] : D.gen.E (fun _ => c) = c).symm) (E_mono_supp fun k hs => ?_)
    refine Rat.le_trans ?_ (le_of_eq' ((E_congr _ fun x => run_trace D h.depth k x g S m uY [] _).trans (E_comm _ _ _)).symm)
    refine Rat.le_trans (le_of_eq' (by rw [E_const, Std.lazy_mass hY, Rat.one_mul] :
      (lazy uY [] (D.pt m)).E (fun _ => c) = c).symm) (E_mono_supp fun r hr => Rat.le_trans (h.pass k hs m r.1) (le_of_eq' (E_congr _ fun x => ?_)))
    have o : (D.std (Pt := Pt)).once = true := rfl
    simp only [delivered, o, if_true, rows, U, e, check, List.tail, first_rows i l _ _ (go_length D k x m r.1 _ _), hv, E_ask,
      E_lazy_some (Run.lazy_ext hr).1, E_ret]
  · have o := h.opens ok q nd hon g m (D.pk (key x)) () x k
    refine ⟨o.cor, o.reads, o.set, o.ok, o.q, o.mem, o.nodup, o.ne, o.echo, fun vs => ?_⟩
    simp only [Cls.std]
    split
    · exact fun _ h => nomatch h
    · exact o.adm vs
theorem Passes.withKeys {D : Cls Ky Pk Unit In (V K) (W K G) HX HY} {t : Pk → In → HY → Out → Prop} {out c gen} (h : Passes D t out c gen) :
    Passes (D.keys gen) t out c (D.keys gen).gen :=
  ⟨h.depth, h.echo, h.lin, h.keys, h.slots, fun k u m y => by simp only [go_keys]; exact h.pass k u m y⟩
theorem Forms.lin {D : Cls Ky Pk Sp In (V K) (W K G) HX HY} (h : Forms D) (y s m z vs ψ a) (e : D.nx y s m z vs = some ψ) :
    Lin K [0, a + 1] fun v => ψ (v 0) (v (a + 1)) := by
  obtain ⟨c₁, c₂, c₃, B, rfl⟩ := h _ _ _ _ _ _ e
  exact form_lin c₁ c₂ c₃ B a

variable (E : Pairing K G G₂ Gt) {u : List K} (hu : All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX)
include hu
theorem ge_one {p : K → Prop} {a : K} (h : ∀ e, e ≠ a → p e) : 1 - (u.length : Rat)⁻¹ ≤ (unif u).E fun e => ind (decide (p e)) := by
  rw [← pr_ne u hu (p := (· ≠ a)) fun _ => Iff.rfl]
  exact E_mono _ fun e => by by_cases c : e = a <;> simp [c, h, ind_nonneg]
theorem ge_two {F : K → Rat} {a : K} {c : Rat} (h0 : ∀ e, 0 ≤ F e) (h : ∀ e, e ≠ a → c ≤ F e) :
    (1 - (u.length : Rat)⁻¹) * c ≤ (unif u).E F := by
  rw [← pr_ne u hu (p := (· ≠ a)) fun _ => Iff.rfl, ← E_mul_right]
  exact E_mono _ fun e => by by_cases c : e = a <;> simp [c, h, h0]
omit hu in
theorem unmask {ρ : K} (h : ρ ≠ 0) (w : K) (B : G) : (ρ * w)⁻¹ •• ρ •• B = w⁻¹ •• B := by
  rw [← Mod.mul_smul, Field.inv_mul]; congr 1; grind

/-- The signature from the opened values: μ⁻¹ R from μ = ω w and R = ω B, with the exponents. -/
def bbOut : List (W K G) → G | [v] => v.1⁻¹ •• v.2.2 | _ => 0
def bbsOut : List (W K G) → G × K | [a, v] => (v.1⁻¹ •• v.2.2, a.1) | [v] => (v.2.2, v.1) | _ => (0, 0)
def bbsPlusOut : List (W K G) → G × K × K | [a, v] => (v.1⁻¹ •• v.2.2, a.1, a.2.1) | [v] => (v.2.2, v.1, v.2.1) | _ => (0, 0, 0)
def bbFullOut : List (W K G) → G × K | [v] => (v.2.1⁻¹ •• v.2.2, v.1) | _ => (0, 0)
include hg

theorem bb_passes {g : G} (h1 : g ≠ 0) (sc : In → HY → K) {gen : Dist K} (hm : gen.mass = 1) :
    Passes (bbCls u g₂ pt g sc) (fun y m h σ => bbTest E g₂ g σ (y + sc m h •• g₂)) (fun _ => bbOut) (1 - (u.length : Rat)⁻¹) gen :=
  ⟨Nat.one_pos, rfl, (bb_forms u g₂ pt g sc).lin, hm, fun _ _ => (Unif.map_mass _ _).trans (mass_all hu), fun x _ m h => by
    simp only [bbCls, E_map]
    refine ge_one hu (a := 0) fun ρ c => ?_
    have : form (sc m h, 1, 0, 0) z4 (1, 0, 0, 0) g (x, 0, 0, 0) (ρ, ρ * x, 0, 0) = (ρ * (x + sc m h), 0, ρ •• g) :=
      w_ext (by unfold dot; grind) (by unfold dot; grind) (congrArg (· •• g) (by unfold dot; grind))
    simp only [Cls.go, this, bbOut, unmask c]
    rw [← Mod.add_smul]; exact (bb_unique E g₂ g hg h1 _ _).2 rfl⟩
/-- **The parties produce weak Boneh-Boyen signatures**: the opened values give a valid signature unless ω = 0. -/
theorem bb_signs {g : G} (h1 : g ≠ 0) (sc : In → HY → K) :
    (bbCls u g₂ pt g sc).Signs (·.1) (bbVf E g₂ pt g sc) bbOut (1 - (u.length : Rat)⁻¹) :=
  (bb_passes E hu hg pt h1 sc (mass_all hu)).signs (fun _ => rfl) fun _ _ _ _ => rfl
omit hu hg in
theorem exps (x ρ e s : K) : form (G := G) (0, 0, 1, 0) (0, 0, 0, 1) z4 0 (x, 0, 0, 0) (ρ, ρ * x, e, s) = (e, s, 0) :=
  w_ext (by unfold dot; grind) (by unfold dot; grind) (smul_zero' _)
theorem bbs_passes (B : In → HY → G) {gen : Dist K} (hm : gen.mass = 1) :
    let t := fun y m h (o : G × K) => E.e o.1 (y + o.2 •• g₂) = E.e (B m h) g₂
    Passes (bbsTwoCls u g₂ pt B) t (fun _ => bbsOut) ((1 - (u.length : Rat)⁻¹) * (1 - (u.length : Rat)⁻¹)) gen ∧
      Passes (bbsOneCls u g₂ pt B) t (fun _ => bbsOut) (1 - (u.length : Rat)⁻¹) gen := by
  have m1 := mass_all hu
  refine ⟨⟨Nat.succ_pos 1, rfl, Forms.lin (D := bbsTwoCls u g₂ pt B) fun y s m h vs ψ e => bbs_forms u g₂ pt (fun m h _ => B m h) y s m h vs ψ e,
      hm, fun _ _ => mass_bind_supp m1 fun _ _ => (Unif.map_mass _ _).trans m1, fun x _ m h => ?_⟩,
    ⟨Nat.one_pos, rfl, fun _ _ _ _ vs _ a e => ?_, hm, fun _ _ => (Unif.map_mass _ _).trans m1, fun x _ m h => ?_⟩⟩
  · simp only [bbsTwoCls, bbsCls, E_map, E_bind]
    refine ge_two hu (a := -x) (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun e c => ge_one hu (a := 0) fun ρ d => ?_
    simp only [Cls.go, List.nil_append, exps, inv_val, bbsOut, unmask d]
    rw [← Mod.add_smul]; exact (pair_own E g₂ hg _ _).2 (.inl (by grind))
  · match vs, e with | [], e => cases e; exact oneMap_lin _ _ a
  · simp only [bbsOneCls, bbsOne, E_map]
    refine ge_one hu (a := -x) fun e c => ?_
    simp only [Cls.go, oneMap, bbsOut, smul_zero', Lss.madd_zero (K := K)]
    rw [← Mod.add_smul]; exact (pair_own E g₂ hg _ _).2 (.inl (by grind))
/-- **The parties produce BBS signatures**: at depth two unless ω = 0 or x + θ = 0, and at depth one unless x + θ = 0. -/
theorem bbs_signs (B : In → HY → G) :
    (bbsTwoCls u g₂ pt B).Signs (·.1) (bbsVf E g₂ pt B) bbsOut ((1 - (u.length : Rat)⁻¹) * (1 - (u.length : Rat)⁻¹)) ∧
      (bbsOneCls u g₂ pt B).Signs (·.1) (bbsVf E g₂ pt B) bbsOut (1 - (u.length : Rat)⁻¹) :=
  have h := bbs_passes E hu hg pt B (mass_all hu)
  ⟨h.1.signs (fun _ => rfl) fun _ _ _ _ => rfl, h.2.signs (fun _ => rfl) fun _ _ _ _ => rfl⟩
theorem bbsPlus_passes (B : In → HY → G) (P₀ : G) {gen : Dist K} (hm : gen.mass = 1) :
    let t := fun y m h (o : G × K × K) => E.e o.1 (y + o.2.1 •• g₂) = E.e (B m h + o.2.2 •• P₀) g₂
    Passes (bbsCls u g₂ pt fun m h s => B m h + s •• P₀) t (fun _ => bbsPlusOut) ((1 - (u.length : Rat)⁻¹) * (1 - (u.length : Rat)⁻¹)) gen ∧
      Passes (bbsOne u g₂ pt B P₀) t (fun _ => bbsPlusOut) (1 - (u.length : Rat)⁻¹) gen := by
  have ne := List.ne_nil_of_mem (hu.mem 0)
  have m1 := mass_all hu
  refine ⟨⟨Nat.succ_pos 1, rfl, (bbs_forms u g₂ pt _).lin, hm,
      fun _ _ => mass_bind_supp m1 fun _ _ => mass_bind_supp m1 fun _ _ => (Unif.map_mass _ _).trans m1, fun x _ m h => ?_⟩,
    ⟨Nat.one_pos, rfl, fun _ _ _ _ vs _ a e => ?_, hm, fun _ _ => mass_bind_supp m1 fun _ _ => (Unif.map_mass _ _).trans m1,
      fun x _ m h => ?_⟩⟩
  · simp only [bbsCls, E_map, E_bind]
    refine ge_two hu (a := -x) (fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _) fun e c =>
      Rat.le_trans (le_of_eq' (E_one ne _).symm) (E_mono _ fun s => ge_one hu (a := 0) fun ρ d => ?_)
    simp only [Cls.go, List.nil_append, exps, inv_val, bbsPlusOut, unmask d]
    rw [← Mod.add_smul]; exact (pair_own E g₂ hg _ _).2 (.inl (by grind))
  · match vs, e with | [], e => cases e; exact oneMap_lin _ _ a
  · simp only [bbsOne, E_map, E_bind]
    rw [← Rat.mul_one (1 - _)]
    refine ge_two hu (a := -x) (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun e c =>
      Rat.le_trans (le_of_eq' (E_one ne _).symm) (E_mono _ fun s => le_of_eq' (ind_of ?_).symm)
    simp only [Cls.go, oneMap, bbsPlusOut]
    rw [Mod.mul_smul, ← Mod.smul_add, ← Mod.add_smul]; exact (pair_own E g₂ hg _ _).2 (.inl (by grind))
/-- **The parties produce BBS+ signatures**, with the same probabilities. -/
theorem bbsPlus_signs (B : In → HY → G) (P₀ : G) :
    (bbsCls u g₂ pt fun m h s => B m h + s •• P₀).Signs (·.1) (bbsPlusVf E g₂ pt B P₀) bbsPlusOut
        ((1 - (u.length : Rat)⁻¹) * (1 - (u.length : Rat)⁻¹)) ∧
      (bbsOne u g₂ pt B P₀).Signs (·.1) (bbsPlusVf E g₂ pt B P₀) bbsPlusOut (1 - (u.length : Rat)⁻¹) :=
  have h := bbsPlus_passes E hu hg pt B P₀ (mass_all hu)
  ⟨h.1.signs (fun _ => rfl) fun _ _ _ _ => rfl, h.2.signs (fun _ => rfl) fun _ _ _ _ => rfl⟩
/-- **The same for each distribution of keys** of mass 1, in the order of keys_secure. -/
theorem keys_signs {gen : Dist K} (hm : gen.mass = 1) {g : G} (h1 : g ≠ 0) (P₀ : G) (sc : In → HY → K) (B : In → HY → G) :
    let c := 1 - (u.length : Rat)⁻¹
    ((bbCls u g₂ pt g sc).keys gen).Signs (·.1) (bbVf E g₂ pt g sc) bbOut c ∧
      ((bbsTwoCls u g₂ pt B).keys gen).Signs (·.1) (bbsVf E g₂ pt B) bbsOut (c * c) ∧
      ((bbsCls u g₂ pt fun m h s => B m h + s •• P₀).keys gen).Signs (·.1) (bbsPlusVf E g₂ pt B P₀) bbsPlusOut (c * c) ∧
      ((bbsOneCls u g₂ pt B).keys gen).Signs (·.1) (bbsVf E g₂ pt B) bbsOut c ∧
      ((bbsOne u g₂ pt B P₀).keys gen).Signs (·.1) (bbsPlusVf E g₂ pt B P₀) bbsPlusOut c :=
  have a := bbs_passes E hu hg pt B hm
  have b := bbsPlus_passes E hu hg pt B P₀ hm
  ⟨(bb_passes E hu hg pt h1 sc hm).withKeys.signs (fun _ => rfl) fun _ _ _ _ => rfl, a.1.withKeys.signs (fun _ => rfl) fun _ _ _ _ => rfl,
    b.1.withKeys.signs (fun _ => rfl) fun _ _ _ _ => rfl, a.2.withKeys.signs (fun _ => rfl) fun _ _ _ _ => rfl,
    b.2.withKeys.signs (fun _ => rfl) fun _ _ _ _ => rfl⟩
/-- **The parties produce full Boneh-Boyen signatures** unless ω = 0 or x + m + θ y = 0. -/
theorem bbStd_signs (g : G) (sc : In → HY → K) : (bbStdCls u g₂ pt g sc).Signs (fun v => (v.1, v.2.1)) (bbFullVf E g₂ pt g sc) bbFullOut
    ((1 - (u.length : Rat)⁻¹) * (1 - (u.length : Rat)⁻¹)) := by
  refine Passes.signs (t := fun y m h o => E.e o.1 (y.1 + sc m h •• g₂ + o.2 •• y.2) = E.e g g₂) ⟨Nat.one_pos, rfl,
    Forms.lin (D := bbStdCls u g₂ pt g sc) fun y s m h vs ψ e => bbFull_forms u g₂ pt g sc y s m h vs ψ e,
    mass_bind_supp (mass_unif (nz_ne hu)) fun _ _ => (Unif.map_mass _ _).trans (mass_unif (nz_ne hu)),
    fun _ _ => mass_bind_supp (mass_all hu) fun _ _ => (Unif.map_mass _ _).trans (mass_all hu), fun k hk m h => ?_⟩
    (fun _ => rfl) fun _ _ _ _ => rfl
  have y := std_key u g₂ pt g sc hk
  simp only [bbStdCls, bbFullCls, E_map, E_bind]
  refine ge_two hu (a := -(k.1 + sc m h) * k.2⁻¹) (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun t c => ge_one hu (a := 0) fun r d => ?_
  have : form (1, 0, 0, 0) (0, sc m h, 1, 0) (0, 1, 0, 0) g (k.1, k.2, 0, 0) (t, r, r * (k.1 + t * k.2), 0) =
      (t, r * (k.1 + t * k.2 + sc m h), r •• g) :=
    w_ext (by unfold dot; grind) (by unfold dot; grind) (congrArg (· •• g) (by unfold dot; grind))
  simp only [Cls.go, this, bbFullOut, unmask d]
  rw [full_point]; exact (pair_own E g₂ hg _ _).2 (.inl fun z => c (by grind))
end Frm.Inv
