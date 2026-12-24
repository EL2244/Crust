import WordProgramProof.HashSignerUnforgeability
/-! The rows: the attacker picks every witness and knows every key; one word v of the mask calls is drawn fresh and not shown. A simulator without witness answers all requests. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open FamilyFormats CosetLeafHiding PT
attribute [local irreducible] instFintypeQ
variable {π : Par} {Key Tk Rq Rl Sd Θ : Type} {IM J : Rq → Type}
namespace Sgn
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype Θ]
/-- THE SIMULATED GAME: a request draws the answers h of all columns and a tape, releases sm, and writes the opened columns into the function -/
noncomputable def SG (nm : ∀ r, FamilyFormats.St → IM r ⊕ J r) (opn : ∀ r, Rl → J r → Prop) (pt : ∀ r, Rl → J r → FamilyFormats.St) (f0 : (ro π).Ω) (sm : ∀ r, (J r → Bn π) → Θ → Rl) : Gm π Rq Rl Bool → (ro π).Ω → ℝ
  | .ret b, _ => if b then 1 else 0
  | .ask z k, f => SG nm opn pt f0 sm (k ((ro π).ans (mix f0 f) z)) f
  | .sign r k, f => av fun h => av fun θ => SG nm opn pt f0 sm (k (sm r h θ)) (ov f (tbl nm opn pt r h (sm r h θ)))
theorem unl {S : Sgn π Key Rq Rl IM J Sd} {F : Key → Tk} {lab nm opn pt p ℓ} (o : S.OK F lab nm opn pt p ℓ) (p0 : 0 ≤ p) (f0 a) {sm : ∀ r, (J r → Bn π) → Θ → Rl}
    (law : ∀ r h (G : Rl → ℝ), (av fun g => G (S.vw f0 a r g h).1) = av fun θ => G (sm r h θ)) {A : Gm π Rq Rl Bool} {q n} (b : A.Bd q n) :
    |pr (fun x : (ro π).Ω × (Fin n → Sd) => ∃ y, S.res (mix f0 x.1) a A (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true) - av (SG nm opn pt f0 sm A)| ≤ n * (2 * q + n * ℓ) * p := by
  let gs : Bool × List Rq × Finset (Ent π) → List Key := fun y => if y.1 then [a] else []
  have g : ∀ y, a ∈ gs y ↔ y.1 = true := fun y => by simp [gs]
  have e : ∀ R D f, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a a A R D) f = SG nm opn pt f0 sm A f := by
    clear b; induction A with
    | ret x => exact fun _ _ _ => by simp only [hy, ShapeFamily.VS, SG, g, Bool.decide_eq_true]
    | ask z _ ih => intro R D f; rw [SG, show (ro π).ans (mix f0 f) z = _ from ans_mix (g := fun _ => f (.inl (own π z).1)) rfl fun _ x => if_neg x]; exact ih _ _ _ _
    | sign r k ih =>
      intro R D f
      refine .trans ?_ (congrArg av (funext fun h => law r h fun l => SG nm opn pt f0 sm (k l) (ov f (tbl nm opn pt r h l))))
      rw [← av_sum2]; refine (av_prod _).trans ((av_const (X := Sd) _).symm.trans (congrArg av (funext fun s => congrArg av (funext fun g => ?_)))).symm
      rw [show (S.sch nm opn f0 (a, r)).sim () (s, g) = _ from out_eq o (a, r) s g]; exact (ih _ _ _ _).symm
  have := ShapeFamily.zk (sch_ok (f0 := f0) o) (fun r => Fintype.card_sum.trans_le (o.len r.2)) p0 (hy_bd (f0 := f0) (gs := gs) (a := a) (b := a) b [] ∅)
  rw [funext (e [] ∅)] at this
  rw [pr_avg]; simp only [← g, hy_real o b]; exact this
theorem OK.seed {S : Sgn π Key Rq Rl IM J Sd} {F : Key → Tk} {lab nm opn pt p p' ℓ} (o : S.OK F lab nm opn pt p ℓ) (l : p ≤ p') {mp : ∀ r, Θ → IM r → FamilyFormats.St}
    (km : ∀ r s i, kind π (mp r s i) = 5 ∧ nm r (mp r s i) = .inl i) (ms : ∀ r i z, pr (mp r · i = z) ≤ p') : (⟨mp, S.cp, S.pub⟩ : Sgn π Key Rq Rl IM J Θ).OK F lab nm opn pt p' ℓ :=
  ⟨o.len, km, o.kc, o.pub, ms, fun a r j u => (o.new a r j u).trans l, o.pt, fun f a r h v j u x => (o.hid f a r h v j u x).trans (mul_le_mul_of_nonneg_right l (pr_nonneg _)), o.wi⟩
end Sgn
namespace Dev
variable {s : Sh} {P : Prog} {M : ℕ} (d : Dev π s P Unit Unit Rq M)
/-- the signer on a fresh word v, followed in the mask calls by the request's own lanes nu; the request holds the witness; k = ANY function of request and v -/
noncomputable def sgU (k : Rq → Rows.D → Rows.D × Rows.D) : Sgn π Unit Rq (Dev.Rl π s) (fun _ => Fin (M + 1)) (fun _ => Fin (s.t * 2 ^ s.d)) Rows.D :=
  { mp r v i := pnt ((k r v).1.l ++ (k r v).2.l ++ v.l ++ d.nu r) 5 i, cp := d.sgn.cp, pub := d.sgn.pub }
variable (P M) in
/-- the simulator reads the program, the public lanes x, the label and the public calls; no witness, no key, no mask -/
noncomputable def simU (pg : Rq → Prog) (x : Rq → ℕ → W) (lab : Rq → Rows.D) (co : Rq → (Fin (s.t * 2 ^ s.d) → Bn π) → List (List Q) → Cell0 π → OP FamilyFormats.St (Ent π) (Cell0 π)) (f0 : (ro π).Ω) : Gm π Rq (Dev.Rl π s) Bool → (ro π).Ω → ℝ :=
  Sgn.SG (IM := fun _ => Fin (M + 1)) (fun _ z => if h : kind π z = 2 ∧ ii π z < s.t * 2 ^ s.d then .inr ⟨_, h.2⟩ else .inl (.ofNat _ (ii π z))) (fun _ l j => ∃ v u, l.1 = some v ∧ (C0 π s 0).ps v.2 u = j)
    (fun r l j => pnt (colB ((lab r).l.getD · 0) ((((l.1.elim [] (·.1)).getLastD []).drop (j / 2 ^ s.d * (s.w + 3))).take (s.w + 3))) 2 j) f0
    fun r h (τ : (F0 π s P 0).Tp (C0 π s 0)) => (play (stg (co r h) ((ro π).ans f0)) ((F0 π s (pg r) (x r)).gp ((F0 π s (pg r) (x r)).sim (C := C0 π s (x r)) τ)) [], h)
variable {d}
attribute [local irreducible] Fr.gp Fr.colH colB Fr.hon Fr.mask Fr.sim cmb play pr stg in
/-- ROWS HIDE from holders of all keys: q calls, n rows, ANY function f0 off columns and masks, refusals included -/
theorem row_unl (o : s.ok P = true) (p : ∀ r, (d.wp r).ok = true ∧ s.ok (d.wp r) = true ∧ s.hz (d.wp r) = true) (c : d.OK) (k f0) {A : Gm π Rq (Dev.Rl π s) Bool} {q n} (b : A.Bd q n) :
    |pr (fun x : (ro π).Ω × (Fin n → Rows.D) => ∃ y, (d.sgU k).res (mix f0 x.1) () A (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true) - av (simU P M d.wp (d.x ()) d.lab (d.co ()) f0 A)| ≤
      n * (2 * q + n * (M + 1 + s.t * 2 ^ s.d)) * (1 / 2 ^ 256) := by
  have w := sgn_ok o p c; obtain ⟨kf, m, -, d0⟩ := c.num
  have l : (1 : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 256 := by gcongr <;> norm_num
  have : Nonempty ((F0 π s P 0).Tp (C0 π s 0)) := ⟨(0, 0, 0, 0, 0, 0, 0)⟩
  refine (Sgn.unl (S := d.sgU k) (w.seed l (fun r u i => ?_) fun r i u => (pr_mono fun x e => e ▸ rfl).trans (one (d4 u 8) BlakeCipher.card_D.ge)) (by positivity) f0 () (fun r h G => ?_) b).trans_eq (by simp)
  · have := pnt_tag kf ((k r u).1.l ++ (k r u).2.l ++ u.l ++ d.nu r) (kd := 5) (i := i) (by omega) (by omega)
    exact ⟨this.1, (dif_neg fun x => absurd (this.1.symm.trans x.1) (by omega)).trans (congrArg _ (Fin.ext ((congrArg (· % _) this.2).trans (Nat.mod_eq_of_lt i.2))))⟩
  show (av fun g => G (d.sgn.vw f0 () r g h).1) = _
  simp only [d.vw_eq c]
  refine av_law none (fun | none, n => (n rfl).elim | some v, _ => ?_) fun v => G (v, h)
  obtain ⟨j, y⟩ : ∃ j, ∀ u, (C0 π s 0).ps v.2 u ≠ j := by
    by_contra n; push Not at n
    exact (Fintype.card_le_of_surjective (α := Fin s.t) (β := Fin (s.t * 2 ^ s.d)) _ n).not_gt (by
      simpa using (Nat.lt_mul_iff_one_lt_right (Sh.el o).1.2.2.2.2.2.2.2.2.1).2 (Nat.one_lt_two_pow d0.ne'))
  have e := row_hide (p r).1 (p r).2.1 (p r).2.2 (d.x () r) (c.rel () r) (stg (d.co () r h) ((ro π).ans f0)) v.1 v.2 (x0 := j) y fun _ => True
  rw [show pr (fun _ : Fin (s.w + 1) → Q => True) = 1 by rw [pr_eq]; simp [av_const]] at e; simp only [and_true, mul_one] at e
  exact (c.dec.pr fun ω => play _ (d.tree () r ω) [] = some v).trans ((pr_inst ..).trans (e.trans (pr_inst ..)))
/-- rows of two devices with the same public lanes: any two choices of witnesses and keys -/
theorem row_unl2 {d' : Dev π s P Unit Unit Rq M} (e : (d.wp = d'.wp ∧ d.x = d'.x) ∧ d.lab = d'.lab ∧ d.co = d'.co) (o : s.ok P = true) (p : ∀ r, (d.wp r).ok = true ∧ s.ok (d.wp r) = true ∧ s.hz (d.wp r) = true) (c : d.OK) (c' : d'.OK) (k k' f0) {A : Gm π Rq (Dev.Rl π s) Bool} {q n} (b : A.Bd q n) :
    |pr (fun x : (ro π).Ω × (Fin n → Rows.D) => ∃ y, (d.sgU k).res (mix f0 x.1) () A (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true) -
      pr (fun x : (ro π).Ω × (Fin n → Rows.D) => ∃ y, (d'.sgU k').res (mix f0 x.1) () A (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true)| ≤ 2 * (n * (2 * q + n * (M + 1 + s.t * 2 ^ s.d)) * (1 / 2 ^ 256)) := by
  have a := row_unl o p c k f0 b; rw [e.1.1, e.1.2, e.2.1, e.2.2] at a
  exact (abs_sub_le ..).trans ((add_le_add a ((abs_sub_comm ..).trans_le (row_unl o (e.1.1 ▸ p) c' k' f0 b))).trans_eq (two_mul _).symm)
#print axioms row_unl2
end Dev
end TowerProofs.SlotPrograms
