import Frm.ConBadSplit
import Frm.ConKeys
import Frm.ConWit
import Frm.ConRunsTwo
import Frm.CmaLevel
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig
open Frm.Mod (smul)

section key
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY) (P : Pol Pt) (uY : List HY)
/-- The split with the fixed secret x. -/
def Split.at (Y : Split Pt A X Pb S) (x : X) : Split Pt A X Pb S := { Y with gen := .pure x }
/-- **Contributed values, secret by secret.** One simulator serves every secret, so the distinguisher may know the secret. -/
theorem con_realizes_key (Y : Split Pt A X Pb S) (DA' : Dist A) {vis : A → Pt → S}
    (hv : ∀ a x j, P.cor j = true → Y.sh a x j = vis a j) (x : X) :
    Realizes 0 (real L P (DA'.map fun a => (Y.pub a x, Y.sh a x)) uY) (simC P.cor DA' vis) (execC L P (Y.at x) uY) :=
  con_realizes L P _ _ uY ⟨fun G => by simp only [Split.at, E_bind, E_map, E_pure], hv⟩

/-- A policy that accepts fewer inputs is forged at least as often. -/
theorem forge_anti {Out C : Type} {P Q : Pol Pt} {once : Bool} (h : ∀ (l : List (Appr Pt In)) m, Q.Signed once l m → P.Signed once l m)
    (vf : Pb → In → Out → Prog HX HY Bool) (R : Res (SH Pt In HX) (SB Pb HY) A C) (T) :
    forge P once vf R T ≤ forge Q once vf R T := by
  unfold forge Pr
  rw [E_out, E_out, Ev.game_last, Ev.game_last]
  refine E_mono _ fun s => ?_
  rw [E_run_bind, E_run_bind]
  refine E_mono _ fun r => ?_
  unfold Ev.last
  rw [E_ask, E_ask]
  refine E_mono _ fun a => ?_
  rcases a with ⟨(_ | _ | (_ | k)) | _, s⟩ <;> try exact Rat.le_refl
  dsimp only
  by_cases c : P.Signed once r.1.2 r.1.1.2.1
  · rw [if_pos c, E_ret]; exact E_nonneg _ fun _ => ind_nonneg _
  · rw [if_neg c, if_neg fun x => c (h _ _ x)]; exact Rat.le_refl
theorem signed_more (Z : Pt → Bool) (l : List (Appr Pt In)) (m) : (more P Z).Signed false l m → P.Signed false l m :=
  fun ⟨W, o, i, a, c, e⟩ => ⟨W, o, i, a, by simp only [more, Bool.or_eq_false_iff] at c; exact c.1, e⟩
/-- **What passes through drop_known.** A realization of the machine that counts Z as corrupt bounds forgery of an input that no
honest party approved, and forgery of an input that is not accepted once the parties of Z count as corrupt. -/
theorem forge_dropped {Out A' C' C : Type} (Z : Pt → Bool) {R : Res (SH Pt In HX) (SB Pb HY) A' C'}
    {I : Res (SH Pt In HX) (SB Pb HY) A C} {σ} (h : Realizes 0 R σ I) (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P false vf R T ≤ forge (more P Z) false vf I (σ.absorb T) ∧
      forge (more P Z) true vf R T ≤ forge (more P Z) true vf I (σ.absorb T) := by
  have a := fun Q o => Ev.forge_absorb Q o vf σ I T ▸ Ev.forge_mono Q o vf h T
  have b := forge_anti (signed_more P Z) vf I (σ.absorb T)
  have c := a P false; have d := a (more P Z) true
  constructor <;> grind
end key

section two
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (uY : List HY)
  (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX) (lam : List Pt → Pt → K) (Z : Pt → Bool)
  (hs : ∀ (t : X) (G : X → Rat), (Dist.unif S.uX).E (fun z => G (z + t)) = (Dist.unif S.uX).E G) (pt γ : Pt → K) (C : List Pt)
  (hC : ∀ i, (more P Z).cor i = true → i ∈ C) (hγ : ∀ c ∈ C, ∀ x : X, Mod.smul (1 + γ c * pt c) x = 0)
/-- The simulator of twoNonce_keys. -/
noncomputable def simTwo := (simKeys S P (fun i => ell γ C (pt i))
  ((coinsJ K S.uX (List.range C.length)).map (row (fun i j => pt i ^ (j + 1)) (List.range C.length)))).comp
    (simD (twoNonce S bind lam) P Z fun a j => a j)
include hs hC hγ
/-- **Two nonces on Shamir shares, key by key.** -/
theorem twoNonce_keys_key (x : X) :
    Realizes 0 (realKeys S (twoNonce S bind lam) P
        (linDeal (.pure x) S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range C.length) fun _ => (1 : K)) uY)
      (simTwo S P bind lam Z pt γ C) (execC (twoNonce S bind lam) (more P Z) (linSplit (.pure x) S.φ fun i => ell γ C (pt i)) uY) :=
  have h := shamir_splits (more P Z).cor (.pure x) S.φ hs pt γ C hC hγ
  ((keys_realizes { S with gen := .pure x } _ P _ uY ⟨h.law, fun a x j c => h.vis a x j (by simp [more, c])⟩).trans
    (drop_known _ uY P _ Z fun a x j z => h.vis a x j (by simp [more, z]))).mono (by decide +kernel)
/-- **Two nonces: forgery of an input that no honest party approved** is at most such forgery in the single-key game. -/
theorem twoNonce_forge (T) :
    forge P false (fun y => S.vf (Pt := Pt) (.key y)) (realKeys S (twoNonce S bind lam) P
        (linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range C.length) fun _ => (1 : K)) uY) T ≤
      forge (more P Z) false (fun y => S.vf (Pt := Pt) (.key y))
        (twoNonceGame S bind lam (fun i => ell γ C (pt i)) (more P Z) uY) ((simTwo S P bind lam Z pt γ C).absorb T) :=
  (forge_dropped P Z (twoNonce_keys S P uY bind lam Z hs pt γ C hC hγ) _ T).1
end two

section weights
variable {K Pt : Type} [Field K] {pt : Pt → K} (hp : Points pt)
include hp
/-- Outside C the shares of the machine read the key. -/
theorem root_ne {C : List Pt} {i : Pt} (h : i ∉ C) : root pt C i ≠ 0 := by
  induction C with
  | nil => show (1 : K) ≠ 0; grind
  | cons c C ih =>
    have a := ih fun e => h (List.mem_cons_of_mem _ e)
    have b : pt i ≠ pt c := fun e => h (hp.inj _ _ e ▸ List.mem_cons_self)
    have u := hp.unit c
    show (1 + -(pt c)⁻¹ * pt i) * root pt C i ≠ 0
    grind
theorem lagrange_ne (W : List Pt) (i : Pt) : lagrange pt W i ≠ 0 := by
  have : ∀ l : List Pt, (∀ j ∈ l, j ≠ i) → Arith.lprod l (fun j => (0 - pt j) * (pt i - pt j)⁻¹) ≠ 0 := fun l h => by
    induction l with
    | nil => show (1 : K) ≠ 0; grind
    | cons j l ih =>
      have a := ih fun k e => h k (List.mem_cons_of_mem _ e)
      have b : pt i - pt j ≠ 0 := fun e => h j List.mem_cons_self (hp.inj _ _ (by grind))
      have c := hp.ne j
      have d := Field.mul_inv_cancel b
      rw [Arith.lprod_cons]; grind
  exact this _ fun j h => by simpa using (List.mem_filter.1 h).2
end weights

namespace Bad
variable {K X Y In HX HY Pt : Type}
section
variable [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (uY : List HY)
  (b : Y → List Pt → In → (Pt → Y × Y) → HX) (lam : List Pt → Pt → K)
theorem one_answer_tf (P : Pol Pt) (tf) (μ : Pt → K) {W : List Pt} {i j : Pt} (m : In) {w : K} (hX : S.uX ≠ []) (hY : uY ≠ [])
    (ok : P.ok W) (hn : W.Nodup) (hi : i ∈ W) (hj : j ∈ W) (ne : j ≠ i) (ci : P.cor i = false) (ns : ¬ tf [(i, m, some W)] m)
    (hw : w * (lam W i * μ i) = 1) :
    Ev.forgeTf tf (fun y => S.vf (Pt := Pt) (.key y)) (twoNonceGame S (fun y W m B _ => b y W m B) lam μ P uY)
      (oneAnswer S b W i j m w) = S.gen.mass := by
  have lm := lazy_one (HX := HX) uY hY
  unfold Ev.forgeTf Pr
  refine (E_out _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ?_)))))
  show (Prog.run (gS uY (frost2 S b lam) P (linSplit S.gen S.φ μ)) _ ({}, ([], []))).E won = _
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ((E_coin _ _ _ _ _).trans (E_congr _ fun x => (E_ret _ _ _ _).trans ?_)))
  dsimp only
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ((E_ret _ _ _ _).trans ?_))
  dsimp only
  refine (E_ask _ _ _ _ _).trans ((g_hon _ _ _ _ _ _ _ _).trans ((m_appr _ _ _ _ _ _ _ _).trans ?_))
  dsimp only
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ((E_ret _ _ _ _).trans ?_))
  dsimp only
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ?_)
  dsimp only
  rw [n_act _ _ _ _ i _ (fun _ => 0, x) ci List.mem_cons_self rfl, E_run_map, act_draw _ _ _ rfl]
  refine (E_congr _ fun n => ?_).trans (law_mass S b lam hX)
  refine (E_ask _ _ _ _ _).trans ((g_hash _ _ _ _ _ _ _ _ _).trans ((E_congr_supp fun r hr => ?_).trans (lm [] (b (S.φ x) W m (scaled i j w (S.φ n.1, S.φ n.2))))))
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ?_)
  dsimp only
  rw [n_act _ _ _ _ i _ (fun _ => 0, x) ci List.mem_cons_self rfl, E_run_map]
  refine (act_begin S uY b lam P (n := n) (lazy_keep hr).1 (by simp only [put_self]) (by simp only [put_self]) ok hi (.inr List.mem_cons_self)
    (if_pos rfl) _).trans ((E_congr_supp fun t ht => ?_).trans (lm _ _))
  refine (E_ask _ _ _ _ _).trans ((g_hon _ _ _ _ _ _ _ _).trans ((m_key _ _ _ _ _ _ _ _).trans ?_))
  dsimp only
  rw [if_pos List.mem_cons_self]
  refine (congrArg (fun T => (Prog.run _ T _).E _) (if_neg ns)).trans ?_
  refine (vf_run S uY (fun τ => (_, (_, τ))) (g_hash uY _ _ _ _ _) _ _ _ _).trans ((E_lazy_some (lazy_keep ht).1 _).trans ?_)
  refine ind_of ?_
  dsimp only
  show S.φ (smul w (_ + smul (S.chal t.1 * lam W i) (0 + smul (μ i) x))) = joint W (scaled i j w (S.φ n.1, S.φ n.2)) (S.chal r.1) + smul (S.chal t.1) (S.φ x)
  rw [joint_scaled hn hi hj ne, Sig.phi_smul, S.lin, S.lin, Mod.zero_add (K := K), Sig.phi_smul, Mod.smul_add (K := K) (M := Y) w (_ + _), ← Mod.mul_smul (K := K) (M := Y) (S.chal t.1 * _), ← Mod.mul_smul (K := K) (M := Y) w (_ * _),
    show w * (S.chal t.1 * lam W i * μ i) = S.chal t.1 by grind]

end
/-- **The machine for FROST2 on Shamir shares loses the game of TS-UF-1** as soon as two honest signers are needed: C is the list
at which the split vanishes, Cs lists the corrupt parties, and i is a member of W outside C. -/
theorem one_answer_level1 [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (uY : List HY)
    (b : Y → List Pt → In → (Pt → Y × Y) → HX) {pt : Pt → K} (hp : Points pt) (P : Pol Pt) {Cs C W : List Pt} {T : Nat} {i j : Pt}
    (m : In) (hX : S.uX ≠ []) (hY : uY ≠ []) (hT : Cs.length + 2 ≤ T) (ok : P.ok W) (hn : W.Nodup) (hi : i ∈ W) (hj : j ∈ W)
    (ne : j ≠ i) (ci : P.cor i = false) (hC : i ∉ C) :
    Ev.forgeTf (Ev.tf1 Cs T) (fun y => S.vf (Pt := Pt) (.key y))
      (twoNonceGame S (fun y W m B _ => b y W m B) (lagrange pt) (root pt C) P uY)
      (oneAnswer S b W i j m (lagrange pt W i * root pt C i)⁻¹) = S.gen.mass := by
  refine one_answer_tf S uY b _ P _ _ m hX hY ok hn hi hj ne ci (fun ⟨V, n, c, s⟩ => ?_) ?_
  · have := Late.len_le (m := [i]) n fun k hk => by obtain ⟨_, o, a⟩ := s k hk; simp at a; simp [a.1]
    simp at this; omega
  · have a := lagrange_ne hp W i; have c := root_ne hp hC
    have := Field.mul_inv_cancel (show lagrange pt W i * root pt C i ≠ 0 by grind); grind
end Bad

end Frm.Con
