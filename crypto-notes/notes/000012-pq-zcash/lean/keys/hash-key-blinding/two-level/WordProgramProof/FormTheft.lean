import WordProgramProof.FormSealedStep
import WordProgramProof.LastRowTrace
import WordProgramProof.OneWorldTheft
import WordProgramProof.HashSignerUnforgeability
/-! Rows without a link: StepK with honest devices inside, for V and r row formats; one key signs under every format. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotPrograms
open FamilyFormats CosetLeafHiding SliceQuantum
section
variable {V S : Lf} (v : V.Ok) (k : Lp) (R : ℕ → Rx) (r : ℕ) {Key Tk Rq Rl Sd ι α : Type} {IM J : Rq → Type} (lab : Rq → Rows.D) (key : ℕ → (ℕ → TowerField.K) → Key)
/-- THE GOOD EVENT: keys a, requests U, leaked devices L, the attacker's calls D0, all calls D -/
def GoodP (a : ι → Key) (U : List (ι × Rq)) (L : List ι) (D0 D : V.Lg) : Prop := D0 ⊆ D ∧ KnowBlock v D ∧
  ∀ n < r, ∀ u, (R n).Pass D0 u (k.PR n) → let x := (R n).dec D0 D u; (R n).Rel x (fun j => (u.take 12).getD (4 + j) 0) ∧ Unf lab (key n) a U L (lab4 u) x
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
  {G : Sgn V.κ Key Rq Rl IM J Sd} {F : Key → Tk} {A : (ι → Tk) → GmN V.κ ι (Key × List Sd) Rq Rl α} {k R r lab} {nm opn pt} {p : ℝ} {ℓ n q Q : ℕ}
attribute [local irreducible] KFm.Brk Ideal.log Sgn.game Ideal.PrC Ideal.con pr Rx.dec OP.run Sig.Col KnowBlock KFm.Know Unf in
theorem stepTP {lb c0} (o : OkP V S k (fun n => (R n).toRw) r lb c0) (g : G.OK F lab nm opn pt p ℓ) (p0 : 0 ≤ p) {x} (s : ∀ n < r, ((R n).Keyed ∧ (R n).Head) ∧ (R n).Safe x) (u : x ≤ 4 + V.nl.mx) (h : G.Cap F A n q Q)
    {Z ω0} (a : ω0 ∈ (ro V.κ).con Z) (b : ∀ e ∈ Z, kind V.κ e.1 = 0 ∨ 5 < kind V.κ e.1) (c : #Z + Q ≤ 2 ^ 130) :
    pr (fun z : (ι → Key × (Fin n → Sd)) × (ro V.κ).Ω => z.2 ∈ (ro V.κ).con Z ∧ ∃ y, (G.play F A z.1).run ((ro V.κ).ans z.2) = some y ∧ ¬ GoodP v k R r lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 y.2.2.2 ((ro V.κ).log z.2 (G.play F A z.1) Z)) ≤
    (Q * (1 / 2 ^ (128 + x)) + 5 / 6 * (#Z + Q) ^ 2 / 2 ^ 256 + r * (Fintype.card ι * (n * (2 * q + n * ℓ) * p + Fintype.card Tk * Q / Fintype.card Key))) * pr (· ∈ (ro V.κ).con Z) := by
  have b' : ∀ e ∈ Z, ¬ Wf V.κ e.1 ∧ kind V.κ e.1 ≠ 2 ∧ kind V.κ e.1 ≠ 3 := fun e m => have := b e m; ⟨fun w => by have := w.1; omega, by omega⟩
  have t := fun z => pr_con _ (i := inferInstance) (@brkB V.κ Lf.hK (Fin r) _ _ (fun n => {(R n).cid}) (fun n => (R n).hd) (fun n => (R n).N) (fun n _ => (R n).tree) (fun n _ => (R n).Φ) V.N (fun _ => V.tree) (fun _ => Lf.Φ8 v)
    (fun n m _ _ e => Fin.ext ((o.cid n n.2).2 m m.2 e)) (fun n _ _ => (o.cid n n.2).1.1.symm) 0 (fun n => (o.cid n n.2).1.2) (1 / 2 ^ (128 + x)) (by positivity) _ _ a (fun e m => (b' e m).1) _ c _ _ (h z).2) (by positivity)
  rw [add_mul]
  refine (pr_or (p := fun z => z.2 ∈ (ro V.κ).con Z ∧ let D := (ro V.κ).log z.2 (G.play F A z.1) Z; (∃ n : Fin r, (R n).N.Brk (fun _ => (R n).tree) (fun _ => (R n).Φ) (1 / 2 ^ (128 + x)) D) ∨ V.N.Brk (fun _ => V.tree) (fun _ => Lf.Φ8 v) (1 / 2 ^ (128 + x)) D)
    (q := fun z => z.2 ∈ (ro V.κ).con Z ∧ ∃ n : Fin r, let D := (ro V.κ).log z.2 (G.play F A z.1) Z; ∃ y, (G.play F A z.1).run ((ro V.κ).ans z.2) = some y ∧
      ¬ (sig (R n).κ).Col (· ∈ D) ∧ ∃ u, (R n).Pass y.2.2.2 u (k.PR n) ∧ ¬ Unf lab (key n) (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) ((R n).dec y.2.2.2 D u)) fun z ⟨m, y, e, d⟩ => and_or_left.1 ⟨m, or_iff_not_imp_left.2 fun c => ?_⟩).trans
    (add_le_add (pr_prod (mul_nonneg (by positivity) (pr_nonneg _)) t) ?_)
  swap
  · have w := (Sgn.game_sub _ _ _ _ _ Z e).2 (empty_subset _)
    have l := Ideal.log_gr _ z.2 (G.play F A z.1) _ ((Ideal.mem_con _).1 m)
    exact by_contra fun u' => d ⟨w, knowLeaf _ (KFm.know Lf.hK (fun u => c (.inr u)) (lawF V.κ l) fun _ => (Lf.safeY v u).2), fun i m j f => have n := fun u => c (.inl ⟨⟨i, m⟩, u⟩)
      ⟨Rx.dec_rel (f.on (o.row i m) fun e m => l e (w m)) (s i m).2 n w, by_contra fun x => u' ⟨⟨i, m⟩, y, e, (KFm.read n).1, j, f, x⟩⟩⟩
  · rw [pr_mix, pr_eq, ← av_mul]
    refine av_le fun f0 => ?_
    simp only [con_mix b]; split
    · exact (pr_mono fun _ x => x.2).trans ((pr_any fun i : Fin r => Sgn.unf (key i) g p0 (o.row i i.2) (s i i.2).1 h b' f0).trans_eq (by rw [Fintype.card_fin, mul_one]))
    · exact (pr_false fun _ x => ‹¬ _› x.1).trans_le (mul_zero _).ge
end
open LedgerRules.ChainCircuits LedgerRules.Safe
variable {π : FamilyFormats.Par} {s : Sh} {X : Type} {M r : ℕ} (P : ℕ → Prog) (n : ℕ → ℕ) (net : UInt64) (chid : W4)
  (dec : (Fin (M + 1) → Bn π) → (F0 π s (P 0) 0).Om (C0 π s 0)) (co : Rows.D → Req (Fin r × X) → (Fin (s.t * 2 ^ s.d) → Bn π) → List (List Q) → Cell0 π → OP FamilyFormats.St (Ent π) (Cell0 π))
/-- the device of the variant without a link: a request names its position in the chain, and the last position ends the hash -/
noncomputable def devP : Dev π s (P 0) (Rows.D × Rows.D) Rows.D (Req (Fin r × X)) M :=
  ⟨fun a => wD (tkOf net chid (dW a.1, dW a.2)), fun q => wD q.s, fun q => P q.x.1, fun e q i => if i < 4 then (encW q.s).l.getD i 0 else pubR (encW q.c) (encW ((if q.x.1 + 1 = r then stepL else step) q.c q.al (dW e))) (i - 4),
    fun a q => (if q.x.1 + 1 = r then Prog.traceL else Prog.trace) (P q.x.1) (n q.x.1) (tagCv net chid Ttk) (dW a.1) (dW a.2) q.al q.c, Req.nu, dec, co⟩
variable {P n net chid dec co}
theorem devP_ok (t : ∀ i < r, ((P i).ok = true ∧ s.ok (P i) = true ∧ s.hz (P i) = true) ∧ (if i + 1 = r then Prog.fullL else Prog.full) (P i) (n i) (tagCv net chid Ttk) = true) (r0 : 0 < r)
    (u : π.kf = false ∧ M < 2 ^ 31 ∧ 3 ≤ s.w ∧ 0 < s.d) (h1 : Unif dec) (h2 : ∀ e q h, Calls (co e q h)) : let d := devP P n net chid dec co; ∃ nm opn pt, d.sgn.OK d.F d.lab nm opn pt (1 / 2 ^ 512) (M + 1 + s.t * 2 ^ s.d) := by
  refine ⟨_, _, _, Dev.sgn_ok (t 0 r0).1.2.1 (fun q => (t _ q.x.1.2).1) ⟨fun _ _ _ l => if_pos l, fun a q => ?_, h1, h2, u⟩⟩
  have e : tkOf net chid (dW a.1, dW a.2) = ByteBridge.cmp 0 (ByteBridge.lf 64 10) (tagCv net chid Ttk) (dW a.1) (dW a.2) := by rw [tkOf, hashT_short _ _ (by simp) (by simp)]; rfl
  have := (t _ q.x.1.2).2
  simp only [devP, show ∀ j, ¬ 4 + j < 4 from fun _ => by omega, if_false, Nat.add_sub_cancel_left, show ∀ x, dW (wD x) = x from fun _ => rfl, e]
  split_ifs at this ⊢; exacts [Prog.traceL_holds this _ _ _ _, Prog.trace_holds this _ _ _ _]
#print axioms stepTP
#print axioms devP_ok
end TowerProofs.SlotPrograms
