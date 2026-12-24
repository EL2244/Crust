import WordProgramProof.AbstractUnforgeability
/-! Honest devices inside, in ONE world (a random function on the slice): V and L decode, rows decode, and no row holds the key of a shut device that never signed its label. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
namespace TowerProofs
namespace FamilyFormats
open TowerField Rows TowerProofs.BlakeCipher
attribute [-instance] instDecidableEqD
variable {π : Par}
variable (hJ : π.J + 1 ≤ 2 ^ 16) {C C' : Finset Rows.D} {h h' : ℕ} {N : KFm π} {N' : KFm (π.alt C h)} {M : KFm (π.alt C' h')} {α α' γ : Type} (p : N.X → IOP St (Cell0 π) (List K) α) (Φ) (p' : N'.X → IOP St (Cell0 π) (List K) α') (Φ') (q : M.X → IOP St (Cell0 π) (List K) γ) (Ψ) in
include hJ in
/-- three formats in one slice (knowRows), given set-up calls Z -/
theorem fmt3 (hm : h' % ns π = π.hd % ns π) (ne : ∀ f g, N.cid f ≠ M.cid g) {ε : ℝ} (e0 : 0 ≤ ε) {Z ω0} (g : ω0 ∈ (ro π).con Z) (o : ∀ e ∈ Z, ¬ Wf π e.1) {Q : ℕ} (q0 : #Z + Q ≤ 2 ^ 130) {β} (A : OP St (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ro π).ans ω)).length ≤ Q) :
    (ro π).PrC Z (fun ω => let D := (ro π).log ω A Z; N.Brk p Φ ε D ∨ N'.Brk p' Φ' ε D ∨ M.Brk q Ψ ε D) ≤ Q * (ε + ε) + 5 / 6 * (#Z + Q) ^ 2 / 2 ^ 256 := by
  have nc : ¬ (sig π).Col (· ∈ Z) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
  let Bad := fun B e => N.fmt.Bad ε (fun f => up (p f)) Φ B e ∨ M.fmt.Bad ε (fun f => up (π := π.alt C' h') (q f)) Ψ B e
  let Bad' := N'.fmt.Bad ε (fun f => up (π := π.alt C h) (p' f)) Φ'
  have hw : ∀ B e, Bad B e → Wf π e.1 := fun _ _ b => b.elim (fun ⟨_, _, _, c, _⟩ => (N.chain_w c).1) fun ⟨_, _, _, c, _⟩ => (M.chain_w c).1
  have hw' : ∀ B e, Bad' B e → Wf π e.1 := fun _ _ ⟨_, _, _, c, _⟩ => (N'.chain_w c).1
  have hB' : ∀ B x, (#{y | Bad' B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := fun B x => by convert N'.fmt.bad_density _ Φ' e0 B x
  have hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := fun B x => by
    by_cases u : ∃ y, N.fmt.Bad ε (fun f => up (p f)) Φ B (x, y)
    · obtain ⟨_, c, f, _, ⟨_, u, -⟩, -⟩ := u
      exact le_trans (Fmt.card_mono fun y b => Or.resolve_right b fun ⟨_, _, _, ⟨_, v, _⟩, _⟩ => ne _ _ (u.uniq c v.alt).1) (by convert N.fmt.bad_density (fun f => up (p f)) Φ e0 B x)
    · exact le_trans (Fmt.card_mono fun y b => Or.resolve_left b fun v => u ⟨y, v⟩) (by convert M.fmt.bad_density (fun f => up (π := π.alt C' h') (q f)) Ψ e0 B x)
  refine (Ideal.PrC_mono _ fun ω _ => ?_).trans (((twoF π).hue (R := fun D => (sig π).Rb Bad D ∨ (sig (π.alt C h)).Rb Bad' D) (col3 π) (p := 1 / 2 ^ 256) le_rfl (add_nonneg e0 e0) (by positivity) (Wf π) (fun z => .inl ⟨(own π z).1, fun _ => rfl⟩)
    (fun D z n f => ?_) (fun D z c j f r => ?_) (fun r => r.elim (·.elim nc fun ⟨e, m, b⟩ => o e m (hw _ _ b)) (·.elim nc fun ⟨e, m, b⟩ => o e m (hw' _ _ b))) (by omega) A hQ).trans (le_of_eq (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; ring)))
  · rintro (x | x | x)
    exacts [.inl (x.imp_right (.imp fun _ => .imp_right .inl)), .inr x, .inl ((congrArg (Sig.Rb · _ _) (sig_mod hm)).mp (x.imp_right (.imp fun _ => .imp_right .inr)))]
  · have s := add_le_add (hB ((sig π).Reach (· ∈ D) ((sig π).W z)) z) (hB' ((sig (π.alt C h)).Reach (· ∈ D) ((sig (π.alt C h)).W z)) z)
    rw [← add_mul, ← Nat.cast_add] at s
    convert hue_dens (by positivity) (wt π).hp (col3 π) _ (fun e _ => chg2 π C h z e) (Nw := fun y => Bad ((sig π).Reach (· ∈ D) ((sig π).W z)) (z, y) ∨ Bad' ((sig (π.alt C h)).Reach (· ∈ D) ((sig (π.alt C h)).W z)) (z, y))
      (le_trans (Nat.cast_le.mpr ((card_le_card fun y m => by simp only [mf, mem_univ, true_and, mem_union] at m ⊢; exact m).trans (card_union_le _ _))) s) fun c m => or_iff_not_imp_right.mpr fun g =>
      (Or.resolve_right (a := (sig π).Rb Bad (insert (z, c) D) ∨ (sig (π.alt C h)).Rb Bad' (insert (z, c) D)) (b := (twoF π).Late D z c.1) m fun l => g (Exists.imp (fun _ x => And.imp_right (mem_union_left _) x) (late_chg π hJ (c := c) f l))).imp (fun r => ((Sig.flip (n := (z, c)) fun l => g ((L1_chg π l).imp fun _ x => ⟨x.1, mem_union_left _ x.2⟩)).mp r).resolve_left fun x => n (.inl x))
        fun r => ((Sig.flip (σ := sig (π.alt C h)) (n := (z, c)) fun l => g ((L1_chg (π.alt C h) l).imp fun _ x => ⟨x.1, mem_union_right _ x.2⟩)).mp r).resolve_left fun x => n (.inr x)
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      replace j : sq π z' y = .inl z := j
      unfold sq at j; split_ifs at j
      have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
    exact r.imp (fun r => ((Sig.flip (n := (z, c)) (L1_none π s f)).mp r).resolve_right fun b => s (hw _ _ b)) fun r => ((Sig.flip (σ := sig (π.alt C h)) (n := (z, c)) (L1_none (π.alt C h) s f)).mp r).resolve_right fun b => s (hw' _ _ b)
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
def Good (w : Wd R ι Key Rq) : Prop := w.D0 ⊆ w.D ∧ Lf.Know v w.D ∧ Lf.Know o.L w.D ∧
  ∀ u, R.Pass w.D0 u k.PR → let x := R.dec w.D0 w.D u; R.Rel x (fun j => (u.take 12).getD (4 + j) 0) ∧ Unf lab key w.a w.U w.L (lab4 u) x
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
  {G : Sgn R.κ Key Rq Rl IM J Sd} {F : Key → Tk} {A : (ι → Tk) → GmN R.κ ι (Key × List Sd) Rq Rl α} {lab} {nm opn pt} {p : ℝ} {ℓ n q Q : ℕ}
attribute [local irreducible] KFm.Brk Ideal.log Sgn.game Ideal.PrC Ideal.con pr Rx.dec OP.run Sig.Col Lf.Know KFm.Know Unf in
/-- THE STEP WITH DEVICES, given the set-up calls Z -/
theorem stepT (g : G.OK F lab nm opn pt p ℓ) (p0 : 0 ≤ p) (y : R.Keyed ∧ R.Head) (s : R.Safe) (h : G.Cap F A n q Q) {Z ω0} (a : ω0 ∈ (ro R.κ).con Z) (b : ∀ e ∈ Z, kind R.κ e.1 = 0 ∨ 5 < kind R.κ e.1) (c : #Z + Q ≤ 2 ^ 130) :
    pr (fun z : (ι → Key × (Fin n → Sd)) × (ro R.κ).Ω => z.2 ∈ (ro R.κ).con Z ∧ ∃ y, (G.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧ ¬ Good v o lab key ⟨fun j => (z.1 j).1, y.2.1, y.2.2.1, y.2.2.2, (ro R.κ).log z.2 (G.play F A z.1) Z⟩) ≤
    (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (#Z + Q) ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * q + n * ℓ) * p + Fintype.card Tk * Q / Fintype.card Key)) * pr (· ∈ (ro R.κ).con Z) := by
  have b' : ∀ e ∈ Z, ¬ Wf R.κ e.1 ∧ kind R.κ e.1 ≠ 2 ∧ kind R.κ e.1 ≠ 3 := fun e m => have := b e m; ⟨fun w => by have := w.1; omega, by omega⟩
  have t := fun z => pr_con _ (i := inferInstance) (@fmt3 R.κ (show 63 + 1 ≤ _ by norm_num) {S.cid} {V.cid} S.hd V.hd R.N (lfL S k.PL).N V.N _ _ _ (fun _ => R.tree) (fun _ => R.Φ) (fun _ => (lfL S k.PL).tree) (fun _ => Lf.Φ o.L) (fun _ => V.tree) (fun _ => Lf.Φ v)
    o.cid.2.symm (fun _ _ => o.cid.1.symm) (1 / 2 ^ 132) (by positivity) _ _ a (fun e m => (b' e m).1) _ c _ _ (h z).2) (by positivity)
  rw [add_mul]
  refine (pr_or (p := fun z => z.2 ∈ (ro R.κ).con Z ∧ let D := (ro R.κ).log z.2 (G.play F A z.1) Z; R.N.Brk (fun _ => R.tree) (fun _ => R.Φ) (1 / 2 ^ 132) D ∨ (lfL S k.PL).N.Brk (fun _ => (lfL S k.PL).tree) (fun _ => Lf.Φ o.L) (1 / 2 ^ 132) D ∨
      V.N.Brk (fun _ => V.tree) (fun _ => Lf.Φ v) (1 / 2 ^ 132) D) (q := fun z => z.2 ∈ (ro R.κ).con Z ∧ let D := (ro R.κ).log z.2 (G.play F A z.1) Z; ∃ y, (G.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧
      ¬ (sig R.κ).Col (· ∈ D) ∧ ∃ u, R.Pass y.2.2.2 u k.PR ∧ ¬ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) (R.dec y.2.2.2 D u)) fun z ⟨m, x, e, d⟩ => and_or_left.1 ⟨m, or_iff_not_imp_left.2 fun c => ?_⟩).trans
    (add_le_add (pr_prod (mul_nonneg (by positivity) (pr_nonneg _)) t) ?_)
  swap
  · have w := (Sgn.game_sub _ _ _ _ _ Z e).2 (empty_subset _)
    have l := Ideal.log_gr _ z.2 (G.play F A z.1) _ ((Ideal.mem_con _).1 m)
    refine ⟨x, e, (KFm.read fun u => c (.inl u)).1, by_contra fun u => d ⟨w, Lf.know _ (KFm.know Lf.hK (fun u => c (.inr (.inr u))) (lawF R.κ l) fun _ => Lf.safe v),
      Lf.know _ (KFm.know Lf.hK (fun u => c (.inr (.inl u))) (lawF R.κ l) fun _ => Lf.safe o.L), fun j f => ⟨Rx.dec_rel (f.on o.row fun e m => l e (w m)) s (fun u => c (.inl u)) w, by_contra fun m => u ⟨j, f, m⟩⟩⟩⟩
  · rw [pr_mix, pr_eq, ← av_mul]
    refine av_le fun f0 => ?_
    simp only [con_mix b]; split
    · exact (pr_mono fun _ x => x.2).trans ((Sgn.unf key g p0 o.row y h b' f0).trans_eq (mul_one _).symm)
    · exact (pr_false fun _ x => ‹¬ _› x.1).trans_le (mul_zero _).ge
#print axioms stepT
end SlotPrograms
end TowerProofs
