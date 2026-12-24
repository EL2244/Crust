import WordProgramProof.AbstractUnforgeability
/-! StepK with honest devices inside, in ONE world (a random function on the slice): V and L decode, rows decode, and no row holds the key of a shut device that never signed its label. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
namespace TowerProofs
namespace FamilyFormats
open TowerField Rows TowerProofs.BlakeCipher
attribute [-instance] instDecidableEqD
variable {π : Par}
variable (hJ : π.J + 1 ≤ 2 ^ 16) {C : Finset Rows.D} {h : ℕ} {ι α α' : Type} {Cs : ι → Finset Rows.D} {hs : ι → ℕ} (M : ∀ i, KFm (π.alt (Cs i) (hs i))) (q : ∀ i, (M i).X → IOP St (Cell0 π) (List K) α) (Ψ : ∀ i, (M i).X → List (Tab (List K)) → α → Prop)
  (N : KFm (π.alt C h)) (p : N.X → IOP St (Cell0 π) (List K) α') (Φ) in
include hJ in
/-- families M at one place mod 4 and a family N, all cids different, given set-up calls Z: the errors do not add -/
theorem brkA (ne : ∀ i j f g, (M i).cid f = (M j).cid g → i = j) (ne' : ∀ i f g, (M i).cid f ≠ N.cid g) (hm : ∀ i, hs i % ns π = π.hd % ns π) {ε : ℝ} (e0 : 0 ≤ ε) {Z ω0} (g : ω0 ∈ (ro π).con Z) (o : ∀ e ∈ Z, ¬ Wf π e.1)
    {Q : ℕ} (q0 : #Z + Q ≤ 2 ^ 130) {β} (A : OP St (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ro π).ans ω)).length ≤ Q) :
    (ro π).PrC Z (fun ω => let D := (ro π).log ω A Z; (∃ i, (M i).Brk (q i) (Ψ i) ε D) ∨ N.Brk p Φ ε D) ≤ Q * ε + 5 / 6 * (#Z + Q) ^ 2 / 2 ^ 256 := by
  have nc : ¬ (sig π).Col (· ∈ Z) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
  have hB : ∀ B x, (#{y | N2 π C h (BA M q Ψ ε) (B2 N p Φ ε) B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := fun B x => by
    by_cases a : ∃ y, BA M q Ψ ε ((sig π).Reach B ((sig π).W x)) (x, y)
    · obtain ⟨_, i, _, f, _, ⟨_, v, _⟩, _⟩ := a
      replace v := (Tx.alt (π := π) v).mono fun _ r => r.mem
      refine le_trans (Fmt.card_mono fun y m => ?_) (by convert (M i).fmt.bad_density (fun f => up (π := π.alt (Cs i) (hs i)) (q i f)) (Ψ i) e0 ((sig π).Reach B ((sig π).W x)) x)
      obtain ⟨j, b⟩ | b := m.2
      · have ⟨_, g, _, ⟨_, w, _⟩, _⟩ := b
        exact ne j i g f (Tx.uniq m.1 ((Tx.alt (π := π) w).mono fun _ r => r.mem) v).1 ▸ b
      · obtain ⟨g, _, w⟩ := bad_tx (π := π.alt C h) (N := N) b; exact (ne' i f g (Tx.uniq m.1 v (Tx.alt (π := π) (C := C) (h := h) w)).1).elim
    · exact le_trans (Fmt.card_mono fun y m => m.2.resolve_left fun b => a ⟨y, b⟩) (by convert N.fmt.bad_density (fun f => up (π := π.alt C h) (p f)) Φ e0 ((sig (π.alt C h)).Reach B ((sig (π.alt C h)).W x)) x)
  refine (Ideal.PrC_mono _ fun ω _ => .imp_left fun ⟨i, x⟩ => (congrArg (Sig.Rb · _ _) (sig_mod (hm i))).mp (x.imp_right (.imp fun _ => .imp_right fun b => ⟨i, b⟩))).trans
    (((twoF π).hue (R := R2 π C h (BA M q Ψ ε) (B2 N p Φ ε)) (col3 π) (p := 1 / 2 ^ 256) le_rfl e0 (by positivity) (Wf π) (fun z => .inl ⟨(own π z).1, fun _ => rfl⟩)
    (fun D z n f => ?_) (fun D z c j f r => ?_) (fun r => r.elim (·.elim nc fun ⟨e, m, b⟩ => o e m b.wf) (·.elim nc fun ⟨e, m, b⟩ => o e m (B2.wf b))) (by omega) A hQ).trans (le_of_eq (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; ring)))
  · convert hue_dens (by positivity) (wt π).hp (col3 π) _ (fun e _ => chg2 π C h z e) (hB (· ∈ D) z) fun c m => or_iff_not_imp_right.mpr fun g =>
      ((evtAlt π C h _ _).into D (z, c) (fun l => g ((mem_union.1 l).elim (fun l => (L1_chg π l).imp fun _ x => ⟨x.1, mem_union_left _ x.2⟩) fun l => (L1_chg (π.alt C h) l).imp fun _ x => ⟨x.1, mem_union_right _ x.2⟩))
        (Or.resolve_right (a := R2 π C h (BA M q Ψ ε) (B2 N p Φ ε) (insert (z, c) D)) (b := (twoF π).Late D z c.1) m fun l => g (Exists.imp (fun _ x => And.imp_right (mem_union_left _) x) (late_chg π hJ (c := c) f l)))).resolve_left n
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      replace j : sq π z' y = .inl z := j
      unfold sq at j; split_ifs at j
      have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
    exact r.imp (fun r => ((Sig.flip (n := (z, c)) (L1_none π s f)).mp r).resolve_right fun b => s b.wf) fun r => ((Sig.flip (σ := sig (π.alt C h)) (n := (z, c)) (L1_none (π.alt C h) s f)).mp r).resolve_right fun b => s (B2.wf b)
/-- the same with N at the first place and the families M at another -/
theorem brkB (hJ : π.J + 1 ≤ 2 ^ 16) {ι α α' : Type} {Cs : ι → Finset Rows.D} {hs : ι → ℕ} (M : ∀ i, KFm (π.alt (Cs i) (hs i))) (q : ∀ i, (M i).X → IOP St (Cell0 π) (List K) α) (Ψ : ∀ i, (M i).X → List (Tab (List K)) → α → Prop)
    (N : KFm π) (p : N.X → IOP St (Cell0 π) (List K) α') (Φ)
    (ne : ∀ i j f g, (M i).cid f = (M j).cid g → i = j) (ne' : ∀ i f g, (M i).cid f ≠ N.cid g) (h : ℕ) (hm : ∀ i, hs i % ns π = h % ns π) {ε : ℝ} (e0 : 0 ≤ ε) {Z ω0} (g : ω0 ∈ (ro π).con Z) (o : ∀ e ∈ Z, ¬ Wf π e.1)
    {Q : ℕ} (q0 : #Z + Q ≤ 2 ^ 130) {β} (A : OP St (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ro π).ans ω)).length ≤ Q) :
    (ro π).PrC Z (fun ω => let D := (ro π).log ω A Z; (∃ i, (M i).Brk (q i) (Ψ i) ε D) ∨ N.Brk p Φ ε D) ≤ Q * ε + 5 / 6 * (#Z + Q) ^ 2 / 2 ^ 256 := by
  have := fun ω0 g => @brkA (π.alt π.C0 h) hJ π.C0 π.hd ι α α' Cs hs M q Ψ N p Φ ne ne' hm ε e0 Z ω0 g o Q q0 β A
  rw [show ro (π.alt π.C0 h) = ro π from rfl] at this; exact this _ g hQ
theorem pr_con {A B} (I : Ideal A B) {i : Fintype I.Ω} {Z E} {b : ℝ} (h : I.PrC Z E ≤ b) (b0 : 0 ≤ b) : @pr _ i (fun ω => ω ∈ I.con Z ∧ E ω) ≤ b * @pr _ i (· ∈ I.con Z) := by
  rw [pr, pr, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans (Nat.cast_le.2 (card_le_card (t := {ω ∈ I.con Z | E ω}) fun _ m => mf.2 (mf.1 m).2)) (le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card (s := I.con Z) fun _ m => mf.2 ⟨mem_univ _, m⟩)) b0))) (by positivity)
  obtain e | n := (I.con Z).eq_empty_or_nonempty; exacts [by simp [e], (div_le_iff₀ (by exact_mod_cast n.card_pos)).1 h]
end FamilyFormats
namespace SlotPrograms
open FamilyFormats CosetLeafHiding SliceQuantum
theorem con_mix {π Z f0 f} (h : ∀ e ∈ Z, kind π e.1 = 0 ∨ 5 < kind π e.1) : mix f0 f ∈ (ro π).con Z ↔ f0 ∈ (ro π).con Z := by
  rw [Ideal.mem_con, Ideal.mem_con]
  refine forall₂_congr fun e m => Eq.congr_left ?_
  have := h e m; have o := own_plain π (z := e.1) (by omega)
  have := ans_mix (f := f0) (g := f) (z := e.1) (if_neg (by rw [o]; simp; omega)).symm fun _ _ => rfl
  simpa only [twoF, o] using (congrArg (·.2) this).symm
variable {V S : Lf} {k : Lk} {R : Rx} {r : ℕ} {lb : List TowerField.K} {Key Tk Rq Rl Sd ι α : Type} {IM J : Rq → Type}
/-- keys, requests, leaked devices, the attacker's calls, all calls -/
structure Wd (R : Rx) (ι Key Rq : Type) where
  a : ι → Key
  U : List (ι × Rq)
  L : List ι
  (D0 D : Finset (Ent R.κ))
variable (v : V.Ok) (o : OkS V S k R.toRw r lb) (lab : Rq → Rows.D) (key : (ℕ → TowerField.K) → Key)
/-- THE GOOD EVENT -/
def Good (w : Wd R ι Key Rq) : Prop := w.D0 ⊆ w.D ∧ KnowBlock v w.D ∧ KnowBlock o.L w.D ∧
  ∀ u, R.Pass w.D0 u k.PR → let x := R.dec w.D0 w.D u; R.Rel x (fun j => (u.take 12).getD (4 + j) 0) ∧ Unf lab key w.a w.U w.L (lab4 u) x
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
  {G : Sgn R.κ Key Rq Rl IM J Sd} {F : Key → Tk} {A : (ι → Tk) → GmN R.κ ι (Key × List Sd) Rq Rl α} {lab} {nm opn pt} {p : ℝ} {ℓ n q Q : ℕ}
attribute [local irreducible] KFm.Brk Ideal.log Sgn.game Ideal.PrC Ideal.con pr Rx.dec OP.run Sig.Col KnowBlock KFm.Know Unf in
/-- THE STEP WITH DEVICES, given the set-up calls Z -/
theorem stepT (g : G.OK F lab nm opn pt p ℓ) (p0 : 0 ≤ p) (y : R.Keyed ∧ R.Head) {x} (s : R.Safe x) (u : x ≤ 4 + V.nl.mx ∧ x ≤ 4 + S.nl.mx) (h : G.Cap F A n q Q) {Z ω0} (a : ω0 ∈ (ro R.κ).con Z) (b : ∀ e ∈ Z, kind R.κ e.1 = 0 ∨ 5 < kind R.κ e.1) (c : #Z + Q ≤ 2 ^ 130) :
    pr (fun z : (ι → Key × (Fin n → Sd)) × (ro R.κ).Ω => z.2 ∈ (ro R.κ).con Z ∧ ∃ y, (G.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧ ¬ Good v o lab key ⟨fun j => (z.1 j).1, y.2.1, y.2.2.1, y.2.2.2, (ro R.κ).log z.2 (G.play F A z.1) Z⟩) ≤
    (Q * (1 / 2 ^ (128 + x)) + 5 / 6 * (#Z + Q) ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * q + n * ℓ) * p + Fintype.card Tk * Q / Fintype.card Key)) * pr (· ∈ (ro R.κ).con Z) := by
  have b' : ∀ e ∈ Z, ¬ Wf R.κ e.1 ∧ kind R.κ e.1 ≠ 2 ∧ kind R.κ e.1 ≠ 3 := fun e m => have := b e m; ⟨fun w => by have := w.1; omega, by omega⟩
  have t := fun {X Y : Lf} (v : X.Ok) (w : Y.Ok) (e : X.cid ≠ Y.cid ∧ X.cid ≠ R.cid ∧ R.cid ≠ Y.cid) (m : R.hd % 4 = X.hd % 4) z => pr_con _ (i := inferInstance) (@brkA R.κ (show 63 + 1 ≤ _ by norm_num) {Y.cid} Y.hd Bool _ _ (cond · {X.cid} {R.cid}) (cond · X.hd R.hd)
    (fun | true => X.N | false => R.N) (fun | true => fun _ => X.tree | false => fun _ => R.tree) (fun | true => fun _ => Lf.Φ8 v | false => fun _ => R.Φ) Y.N (fun _ => Y.tree) (fun _ => Lf.Φ8 w)
    (fun | true, true, _, _, _ | false, false, _, _, _ => rfl | true, false, _, _, c => (e.2.1 c).elim | false, true, _, _, c => (e.2.1 c.symm).elim)
    (fun | true, _, _ => e.1 | false, _, _ => e.2.2) (fun | true => m.symm | false => rfl) (1 / 2 ^ (128 + x)) (by positivity) _ _ a (fun e m => (b' e m).1) _ c _ _ (h z).2) (by positivity)
  rw [add_mul]
  refine (pr_or (p := fun z => z.2 ∈ (ro R.κ).con Z ∧ let D := (ro R.κ).log z.2 (G.play F A z.1) Z; R.N.Brk (fun _ => R.tree) (fun _ => R.Φ) (1 / 2 ^ (128 + x)) D ∨ (lfL S k.PL).N.Brk (fun _ => (lfL S k.PL).tree) (fun _ => Lf.Φ8 o.L) (1 / 2 ^ (128 + x)) D ∨
      V.N.Brk (fun _ => V.tree) (fun _ => Lf.Φ8 v) (1 / 2 ^ (128 + x)) D) (q := fun z => z.2 ∈ (ro R.κ).con Z ∧ let D := (ro R.κ).log z.2 (G.play F A z.1) Z; ∃ y, (G.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧
      ¬ (sig R.κ).Col (· ∈ D) ∧ ∃ u, R.Pass y.2.2.2 u k.PR ∧ ¬ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) (R.dec y.2.2.2 D u)) fun z ⟨m, x', e, d⟩ => and_or_left.1 ⟨m, or_iff_not_imp_left.2 fun c => ?_⟩).trans
    (add_le_add (pr_prod (mul_nonneg (by positivity) (pr_nonneg _)) fun z => o.cid.2.2.elim (fun m => (pr_mono fun _ => .imp_right (·.elim (.inl ⟨false, ·⟩) (·.elim .inr (.inl ⟨true, ·⟩)))).trans (t v o.L o.cid.1 m z))
      fun m => (pr_mono fun _ => .imp_right (·.elim (.inl ⟨false, ·⟩) (·.elim (.inl ⟨true, ·⟩) .inr))).trans (t o.L v ⟨o.cid.1.1.symm, o.cid.1.2.2.symm, o.cid.1.2.1.symm⟩ m z)) ?_)
  swap
  · have w := (Sgn.game_sub _ _ _ _ _ Z e).2 (empty_subset _)
    have l := Ideal.log_gr _ z.2 (G.play F A z.1) _ ((Ideal.mem_con _).1 m)
    refine ⟨x', e, (KFm.read fun u => c (.inl u)).1, by_contra fun u' => d ⟨w, knowLeaf _ (KFm.know Lf.hK (fun u => c (.inr (.inr u))) (lawF R.κ l) fun _ => (Lf.safeY v u.1).2),
      knowLeaf _ (KFm.know Lf.hK (fun u => c (.inr (.inl u))) (lawF R.κ l) fun _ => (Lf.safeY o.L u.2).2), fun j f => ⟨Rx.dec_rel (f.on o.row fun e m => l e (w m)) s (fun u => c (.inl u)) w, by_contra fun m => u' ⟨j, f, m⟩⟩⟩⟩
  · rw [pr_mix, pr_eq, ← av_mul]
    refine av_le fun f0 => ?_
    simp only [con_mix b]; split
    · exact (pr_mono fun _ x => x.2).trans ((Sgn.unf key g p0 o.row y h b' f0).trans_eq (mul_one _).symm)
    · exact (pr_false fun _ x => ‹¬ _› x.1).trans_le (mul_zero _).ge
#print axioms stepT
end SlotPrograms
end TowerProofs
