import TowerProofs.ShakeLeafWeights
import TowerProofs.UniformCellCoins
/-! The calls under a random FUNCTION (SHAKE128 on 167 bytes as a random oracle; all 25 lanes shown): the step stK, forward calls only. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
namespace Ideal
variable {Qy Ent α β : Type} (I : Ideal Qy Ent) (ω : I.Ω)
theorem log_bnd (p : OP Qy Ent α) (f : α → OP Qy Ent β) : ∀ D, I.log ω (p.bind f) D = I.log ω (f (p.run (I.ans ω))) (I.log ω p D) := by
  induction p with
  | ret => exact fun _ => rfl
  | ask q k ih => exact fun _ => ih _ _
theorem log_cup (p : OP Qy Ent α) : ∀ D, I.log ω p D = D ∪ I.log ω p ∅ := by
  induction p with
  | ret => simp [log]
  | ask q k ih => intro D; rw [log, log, ih, ih _ (insert _ _)]; simp
end Ideal
namespace FamilyFormats
open TowerField Rows TowerProofs.BlakeCipher
attribute [-instance] instDecidableEqD
variable (π : Par)
@[reducible] noncomputable def pwF (M : ℕ) : Pw (St ⊕ St) (Bn π) 1 M where
  Ω := St ⊕ St → Bn π
  fin := inferInstance
  fw ω := ω
  fwd D z y _ f := by
    have := (Nat.cast_le (α := ℝ)).mpr (rf_fresh D z f {y})
    rw [card_singleton, one_mul, Nat.cast_mul] at this; rw [one_mul]
    refine le_trans (le_of_eq (congrArg (fun s : Finset _ => (#s : ℝ) * _) (Finset.ext fun ω => ?_))) (this.trans (le_of_eq (congrArg (fun s : Finset _ => (#s : ℝ)) (Finset.ext fun ω => ?_)))) <;>
      simp only [mf, mem_univ, true_and, (rf _ _).mem_con, forall_mem_insert, mem_singleton, and_comm]
noncomputable def twoF : (pwF π (2 ^ 131)).Two St St := ⟨.inl, Sum.inl_injective, sq π, fun _ z => (own π z).1, fun _ _ _ _ => rfl⟩
/-- THE MODEL: a uniform function; a call shows its answer, further coins, and after a step the seeds on its digest -/
@[reducible] noncomputable def ro := (twoF π).ideal
def fn (ω : (ro π).Ω) (z : St) : St := ω (.inl (own π z).1) (own π z).2
theorem shows_fn (ω z) : Shows π ((ro π).ans ω z) (z, fn π ω z) := ⟨rfl, rfl⟩
/-- the function that the calls show is uniform -/
theorem fn_unif (p : (St → St) → Prop) : pr (fun ω => p (fn π ω)) = pr p := by
  convert unif_add (fn π) (fun _ _ => rfl) (fun g => ⟨fun x j => g (Function.invFun (own π) (x.elim id id, j)), funext fun z => congrArg g (Function.leftInverse_invFun (own_inj π) z)⟩) p
theorem lawF {ω B} (h : ∀ e, B e → (ro π).Gr ω e) : Law π B := fun e e' m m' s => by
  rw [← h e' m']; rw [← h e m] at s ⊢; exact congrArg ω s
theorem fineF (hJ : π.J + 1 ≤ 2 ^ 16) {Bad : Log St (Cell π) → St × Cell π → Prop} {ε : ℝ} (e0 : 0 ≤ ε) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π)) (hw : ∀ B e, Bad B e → Wf π e.1)
    {Q : ℕ} (q0 : Q ≤ 2 ^ 130) {α} (A : OP St (St × Cell π) α) (hQ : ∀ ω, (A.calls ((ro π).ans ω)).length ≤ Q) :
    (ro π).Pr (fun ω => (sig π).Rb Bad ((ro π).log ω A ∅)) ≤ Q * ε + 3 / 4 * Q ^ 2 / 2 ^ 256 := by
  rw [← Ideal.PrC_empty]
  refine ((twoF π).hue (fun z => Fin.ofNat 2 (jj π z)) (p := 1 / 2 ^ 256) le_rfl e0 (by positivity) (Wf π) (fun z => .inl ⟨(own π z).1, fun _ => rfl⟩) (fun D z n f => ?_) (fun D z c j f h => ?_) Sig.not_rb_empty (by rw [card_empty]; omega) A hQ).trans
    (le_of_eq (by rw [Fintype.card_fin, card_empty]; ring))
  · convert hue_dens (by positivity) (wt π).hp (fun z => Fin.ofNat 2 (jj π z)) (chg π z) (fun e _ => chg_card π z e) (hB ((sig π).Reach (· ∈ D) ((sig π).W z)) z) fun c m => or_iff_not_imp_right.mpr fun g =>
      ((Sig.flip (n := (z, c)) fun l => g (L1_chg π l)).mp (Or.resolve_right (b := (twoF π).Late D z c.1) m fun l => g (late_chg π hJ f l))).resolve_left n
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      replace j : sq π z' y = .inl z := j
      unfold sq at j; split_ifs at j
      have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
    exact ((Sig.flip (n := (z, c)) (L1_none π s f)).mp h).resolve_right fun b => s (hw _ _ b)
variable {π}
/-- a collision of names, or a coin that leaves the safe set -/
def KFm.Brk (N : KFm π) {γ} (p : N.X → IOP St (Cell0 π) (List K) γ) (Φ : N.X → List (Tab (List K)) → γ → Prop) (ε : ℝ) (D : Finset (St × Cell π)) : Prop := (sig π).Rb (N.fmt.Bad ε (fun f => up (p f)) Φ) D
theorem KFm.read {N : KFm π} {γ} {p : N.X → IOP St (Cell0 π) (List K) γ} {Φ ε D} (n : ¬ N.Brk p Φ ε D) : ¬ (sig π).Col (· ∈ D) ∧ ∀ f tr a, (p f).Safe ε (Φ f) [] → N.fmt.Acc (· ∈ D) f (up (p f)) [] tr a → Φ f (N.fmt.tabs (· ∈ D) f tr) a :=
  ⟨fun c => n (.inl c), fun _ _ _ s => N.fmt.readout (ver := fun f => up (p f)) (fun _ _ => id) n (up_safe s)⟩
theorem KFm.rbF (N : KFm π) (hJ : π.J + 1 ≤ 2 ^ 16) {γ} (p : N.X → IOP St (Cell0 π) (List K) γ) (Φ) {ε : ℝ} (e0 : 0 ≤ ε) {Q : ℕ} (q0 : Q ≤ 2 ^ 130) {α} (A : OP St (St × Cell π) α) (hQ : ∀ ω, (A.calls ((ro π).ans ω)).length ≤ Q) :
    (ro π).Pr (fun ω => N.Brk p Φ ε ((ro π).log ω A ∅)) ≤ Q * ε + 3 / 4 * Q ^ 2 / 2 ^ 256 :=
  fineF π hJ e0 (fun B x => by convert N.fmt.bad_density _ Φ e0 B x) (fun _ _ ⟨_, _, _, c, _⟩ => (N.chain_w c).1) q0 A hQ
theorem KFm.know {N : KFm π} (hJ : π.J + 1 ≤ 2 ^ 16) {γ} {p : N.X → IOP St (Cell0 π) (List K) γ} {Φ ε D} (n : ¬ N.Brk p Φ ε D) (l : Law π (· ∈ D)) (s : ∀ f, (p f).Safe ε (Φ f) []) : N.Know p Φ D :=
  fun f _ e => (e.acc hJ l).imp fun _ k => ⟨k, (KFm.read n).2 f _ _ (s f) k⟩
/-- a one-call column keyed by s is read from nodes and columns under s alone -/
theorem down_cut (k : π.kf = false) {B B' : Log St (Cell π)} {s : Rows.D} (h : ∀ e, B e → B' e ∨ kind π e.1 ≠ 2 ∧ kind π e.1 ≠ 3 ∨ kind π e.1 = 2 ∧ d4 e.1 0 ≠ s) {i c} (u : ∀ j < 4, c.getD j 0 = s.l.getD j 0) :
    ∀ n d, (down π 0 i n d).Reads B c → (down π 0 i n d).Reads B' c := fun n => by
  have cl : ∀ {z a b x}, (sig π).cls z = .inl (a, b, x) → kind π z = a ∧ jj π z = b := fun {z _ _ _} e => by
    simp only at e; split at e; exacts [have := Sum.inl.inj e; ⟨congrArg (·.1) this, congrArg (·.2.1) this⟩, nomatch e]
  have st : ∀ {z l}, ¬ (kind π z = 2 ∧ jj π z ≠ 0) → (links π).mode.Ev B l z → l = [z] ∧ (links π).mode.Ev B' [z] z := fun {z l} n e => by
    have r : (links π).role z = .start := if_neg n
    refine ⟨?_, Links.Den.start r⟩
    cases e with
    | start => rfl
    | more a => cases r.symm.trans a
    | join a => cases r.symm.trans a
  induction n with
  | zero =>
    intro d r; obtain ⟨l, z, y, a, b, e, f, r⟩ := r.inv
    obtain ⟨rfl, a'⟩ := st (fun n => n.2 (cl e).2) a
    cases r
    refine .look' a' ((h _ b).resolve_right ?_) e f .ret
    rintro (x | x); · exact x.1 (cl e).1
    have t : (TL π).1 = 20 := by simp [TL, k]
    simp only [words, List.flatMap_singleton, (cl e).2, if_true, t] at u
    exact x.2 (congr (congr (congr (congrArg Rows.D.mk (u 0 (by omega))) (u 1 (by omega))) (u 2 (by omega))) (u 3 (by omega)))
  | succ n ih =>
    intro d r; obtain ⟨l, z, y, a, b, e, f, r⟩ := r.inv
    have k3 := (cl e).1
    obtain ⟨rfl, a'⟩ := st (by omega) a
    refine .look' a' ((h _ b).resolve_right (by simp only; omega)) e f ?_
    simp only at r ⊢; split_ifs at r ⊢; exacts [ih _ r, nomatch r]
#print axioms fineF
#print axioms down_cut
end FamilyFormats
end TowerProofs
