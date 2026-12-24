import Rime.Proof.Sessions.HideTop
import Rime.Proof.Sessions.Redraw
import Rime.Turns.Proof.Whole.Final
/-! # The third win: openings drawn late, values drawn again, and distinct marks -/
open Common.Hop Common.PadGame Common.SmallRange
noncomputable section
namespace Rime.Turns.Whole
open Classical Function Shared.Games Common Rime.Share
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (B : Share.Player ρ W)
def toSeal : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output Unit (SealReply ρ) Bool :=
  ⟨Share.State ρ W, Share.Low ρ W, Low.Ans, Low.law false, fun _ => begin, Share.answer C' sealing, final sealing false⟩
theorem seal_chance (late : Bool) :
    PadGame.chance (Y := Share.Cell ρ) (fun _ => unif _) W.qC late ((toSeal C').run B ()) =
      (avg (lawWith (sealHost W late) (play begin (Share.answer C' sealing) (final sealing false) B) (.empty, fun _ => none, fun _ => none))
        fun r => if r.1 = true ∨ late = false ∧ ¬ r.2.1.shown.Nodup then 1 else 0).toReal := by
  unfold PadGame.chance
  congr 1
  show lazy _ (_ <$> (Prod.fst <$> (play begin (Share.answer C' sealing) (final sealing false) B).serve (keeps _) _).serve _ _) _ _ = _
  rw [map_eq_bind Prod.fst, show ∀ p f s, Prog.serve _ (p >>= f) s = _ from Law.serve_bind, lazy_map, lazy_eq_map]
  erw [lazyT_bind, law_beneath]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_apply, avg]
  refine tsum_congr fun r => congrArg _ ?_
  show PMF.map _ (PMF.map _ (PMF.pure _)) _ = _
  simp only [PMF.pure_map, PMF.pure_apply, eq_iff_iff, true_iff]
theorem seals (T : Tools) (v : Gains) (N : ℕ) (hv : v.Bounds Share.isOra B) (hN : Sends Share.isOra B N) : let μ : ℝ := W.qC / 2 ^ 384
    ∃ p : ℝ, 0 ≤ p ∧ (stored C' false early false).chance B ≤ p + W.qC ^ 2 / 2 ^ 385 ∧
      Near p ((stored C' false Share.late false).chance B) (v.hideX 1 (mine ρ N) μ) (v.hideE 1 (mine ρ N) μ) := by
  intro μ
  have own : (toSeal C').Own Share.isOra (onBelow (· matches .ask _)) B (mine ρ N) :=
    (T.owns _ _ _ _ _ _ _ _ (toSeal C') Share.isOra _ B N hN).1 _ _ (steps_of _ (fun _ => calls_begin)
      (calls_answer (sealing_few _) C') (calls_final (sealing_few _) false))
  have pass := (T.passes _ _ _ _ _ _ _ _ (toSeal C') Share.isOra _ _ (Share.profile C' true)).1 ⟨⟨⟨0, 0, 0, none, none, fun _ => none, false, none,
    fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩⟩ B v _ own hv
  have look : Law.Calls (· matches .look _) ((toSeal C').run B ()) 0 := Law.calls_map.2 (no_look _ (none_play sealing_none C' false B) _)
  have res := T.hides _ _ _ _ ((toSeal C').run B) (v.under (max · 1) (mine ρ N)) 0 μ (by positivity)
    (by refine cast (congrArg (Gains.Bounds _ · _) ?_) pass; funext x; cases x <;> rfl)
    (calls_sub (fun x h => by cases x <;> first | rfl | cases h) look)
  obtain ⟨Z, V, C, out, ok, hid, e1, e2⟩ := PadGame.carry (Stem ρ) Seed (Share.Cell ρ) (fun _ => unif _) W.qC ((toSeal C').run B ())
  rw [card_seed] at hid e1
  have near := res Z V C out ok hid
  simp only [Gains.under, max_self, one_mul, zero_add] at near
  refine ⟨_, ENNReal.toReal_nonneg, le_trans ?_ (e1.trans (le_of_eq ?_)), chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (e2.trans ?_) _) le_rfl near⟩
  · rw [stored, chance_lazy T, seal_chance]
    refine ENNReal.toReal_mono (avg_ne_top _ fun _ => by split <;> simp) ?_
    have := fits_play C' fits_early (t := fun _ => none) (t' := (.empty, fun _ => none, fun _ => none))
      ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, le_rfl, fun _ h => h.elim⟩ false B
    refine this (fun r => indB r.1) _ fun a _ a' _ e => ?_
    subst e; cases a' <;> simp [indB]
  · rw [show (2 : ℝ) * 2 ^ 384 = 2 ^ 385 from (pow_succ' 2 384).symm]; rfl
  · rw [stored, chance_lazy T, seal_chance]
    refine ENNReal.toReal_mono (avg_ne_top _ fun _ => ind_le_one _) ?_
    have := fits_play C' fits_late (t' := fun _ => none) (t := (.empty, fun _ => none, fun _ => none))
      ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, rfl, le_rfl, fun _ h => h.elim⟩ false B
    refine this _ (fun r => indB r.1) fun a _ a' _ e => ?_
    subst e; cases a' <;> simp [indB]

theorem redraws (T : Tools) : (stored C' false Share.late false).chance B ≤ (stored C' false (redrawn false) false).chance B := by
  rw [stored, stored, chance_lazy T, chance_lazy T]
  refine ENNReal.toReal_mono (avg_ne_top _ fun _ => ind_le_one _) ?_
  have same {σ σ' : Type} (a : Bool) (_ : σ) (a' : Bool) (_ : σ') (e : a' = a) : indB a ≤ indB a' := by rw [e]
  have one := fits_play C' fits_first (t := fun _ => none) (t' := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ h => h.elim⟩ false B (fun r => indB r.1) (fun r => indB r.1) same
  have three := fits_play C' fits_third (t := fun _ => none) (t' := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h.elim⟩ false B (fun r => indB r.1) (fun r => indB r.1) same
  refine one.trans (le_trans ?_ three)
  rw [law_lazy, law_lazy, ← avg_map' _ Prod.fst indB, ← avg_map' _ Prod.fst indB, ← lazy_eq_map, ← lazy_eq_map]
  refine averaged _ _ _ _ (widerLaw ρ W) _ _ indB indB fun g => ?_
  show avg _ indB ≤ avg _ indB
  rw [Quantum.fixed_eq_lawWith, Quantum.fixed_eq_lawWith, avg_map', avg_map']
  exact fits_play C' (fits_second g) (fun _ h => h.elim) false B _ _ same

theorem parts (T : Tools) (v : Gains) (N : ℕ) (hv : v.Bounds Share.isOra B) (hN : Sends Share.isOra B N) :
    (stored C' false (redrawn false) false).chance B ≤
      (stored C' false (redrawn false) true).chance B + v.collide 1 (mine ρ N) (1 / 2 ^ 512) := by
  let m : Sim ρ W Low.Ans := redrawn false
  let l (o : Dealt.Output) (s : Share.State ρ W) := closing m o s.base (fun x => waits (s.links x)) s.kept
  have h := on_split (Low.law false) begin (Share.answer C' m) l B (fun r => r.1 && (!false || decide r.2.Apart))
    (fun r => r.1 && (!true || decide r.2.Apart)) (fun r => decide ¬ r.2.Apart) fun r h => by
      by_cases a : r.2.Apart <;> simp_all
  refine h.trans (add_le_add_right ?_ _)
  refine collide_le _ _ _ B watchL T Share.isOra _ markL (fun (s : Share.State ρ W) L => Share.Held s.kept L) (fun _ _ _ _ he => nomatch he)
    (fun x s L o c => ?_) (fun x s L o c => ?_) (fun a s L c => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv
    (fun z z' y' w _ _ => ?_) ((T.owns _ _ _ _ _ _ _ _ _ _ _ B N hN).1 _ _ (steps_of _ (fun _ => calls_lower _ calls_begin)
      (fun x s => calls_lower _ (calls_answer (few_redrawn false) C' x s)) fun a s => calls_lower _ (Law.calls_map.2 ?_)))
  · exact leaves_imp (answer_keeps C' m x s fun _ _ _ _ e => by subst e; cases o) fun r e => e ▸ c
  · by_cases e : ∀ i l free y, x ≠ .request i l free y
    · exact leaves_imp (leaves_logger watchL (answer_keeps C' m x s e) L) fun r a => a.1 ▸ c.mono a.2
    · push Not at e
      obtain ⟨i, l, free, y, rfl⟩ := e
      rw [Share.answer]
      split
      · show Leaves _ ((Prog.bind _ _).serve _ _)
        rw [Law.serve_bind]
        exact leaves_bind ((cov_step ..).run _ L c) fun _ a => a
      · exact c
  · show Leaves _ ((Prog.bind _ _).serve _ _)
    rw [Law.serve_bind]
    refine leaves_bind (P := fun r => Share.Held r.1.2 r.2) ((cov_closing ..).run _ L c)
      fun r c e A => of_decide_eq_true e fun a ha b hb ab => ?_
    obtain ⟨y, m, e⟩ := c a ha; obtain ⟨y', m', e'⟩ := c b hb
    exact A _ m _ m' (e.trans (ab.trans e'.symm))
  · cases x with
    | s x =>
      refine ⟨lower (Share.reads call false s.kept.cells x), Hop.via_map _ _ _, fun _ => ?_⟩
      cases x with
      | commit gid i sd =>
        simp only [Share.reads]
        cases s.kept.cells ((gid, i), sd) with
        | none => exact ⟨le_rfl, fun _ => trivial⟩
        | some v => trivial
      | _ => exact weigh_side _ le_rfl
    | f y => exact ⟨call (Sum.inr (Low.f y)), rfl, fun _ => weigh_side _ le_rfl⟩
    | _ => cases o
  · cases z with
    | s x => exact mass_dig _ (Share.mark x) (law_mark x) _
    | f y => exact mass_dig _ head unif_head _
    | tok n => exact mass_dig _ id (PMF.map_id _) _
    | _ => cases w
  · exact (kc_closing (few_redrawn false) ..).run _

section Factor
open Rime.Share.Fac
def toFactor : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output Unit (Fac.Pairs ρ) Bool :=
  { Fac.toFactor C' true with last := fun o s => (final (redrawn false) true o s).via lifted }
def whole {Q : Type} {R : Q → Type} (m : Sim ρ W R) : Prog Q R Bool := play begin (Share.answer C' m) (final m true) B
theorem whole_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (m : Sim ρ W R) :
    (whole C' B m).via r = whole C' B (m.via r) := by
  unfold whole
  rw [via_play]
  simp only [answer_via, final_via]
  rfl
theorem play_toFactor : play ((toFactor C').first ()) (toFactor C').host (toFactor C').last B =
    (whole C' B (redrawn false)).via lifted := (via_play lifted begin _ _ B).symm
theorem through (T : Tools) (b : Bool) {Zb : Type} {Vb : Zb → Type} (ν : (z : Zb) → PMF (Vb z))
    (g : (x : Stem ρ × Seed) → Prog Zb Vb (Dig × Masked.Wraps ρ)) (e : Zb ⊕ Rest ρ W → Share.Low ρ W)
    (m : (z : Zb ⊕ Rest ρ W) → (e z).Ans → Two Vb Rest.Ans z) (he : Injective e)
    (hm : ∀ z, (Low.law false (e z)).map (m z) = Common.laws ν (toFactor C').ν z)
    (cm : ∀ x, ((call (R := Two (Fac.Pairs ρ) Rest.Ans) (Sum.inl x)).via (both g)).via (fun z => m z <$> call (e z)) = readCm b x)
    (rest : ∀ z, ((call (R := Two (Fac.Pairs ρ) Rest.Ans) (Sum.inr z)).via (both g)).via (fun z => m z <$> call (e z)) = call z.1) :
    (Hop.box ν () (fun x u => (·, u) <$> g x) fun _ => True).chance ((toFactor C').run B) =
      (stored C' false (redrawn b) true).chance B := by
  have key := T.tables.1 _ _ _ (Two Vb Rest.Ans) _ _ (Low.law false) e m
    (((whole C' B (redrawn false)).via lifted).via (both g)) he hm
  rw [box_route, play_toFactor, stored, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (key.symm.trans ?_)
  congr 1
  rw [via_via, via_via]
  have : (fun z => (lifted z).via fun y => (both g y).via fun z => m z <$> call (e z)) = route (readCm b) fun z => call z.1 := by
    unfold lifted
    rw [route_via]
    congr 1
    · funext x; rw [← cm, via_via]
    · funext z; rw [← rest, via_via]
  rw [this, whole_via, redrawn_route]; rfl
theorem factors (T : Tools) (v : Gains) (N : ℕ) (hv : v.Bounds Share.isOra B) (hN : Sends Share.isOra B N) :
    (stored C' false (redrawn false) true).chance B ≤ (stored C' false (redrawn true) true).chance B + v.factor 1 (mine ρ N) (2 ^ 512) := by
  have pr : (toFactor C').Profile Share.isOra (fun _ => true) (max · 1) := fun x s o => by
    cases x with
    | s x =>
      refine ⟨(Share.reads call false s.kept.cells x).via lifted, Hop.via_map _ _ _, fun k => ?_⟩
      cases x with
      | commit gid i sd =>
        simp only [Share.reads]
        cases s.kept.cells ((gid, i), sd) with
        | none => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
        | some v => trivial
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    | f y => exact ⟨(call (Low.f y)).via lifted, Hop.via_map _ _ _, fun k => ⟨le_max_right _ _, fun _ => trivial⟩⟩
    | _ => cases o
  have own := (T.owns _ _ _ _ _ _ _ _ (toFactor C') Share.isOra (onBelow fun _ => true) B N hN).1 _ _ (steps_of _ (fun _ => calls_begin)
    (fun x s => Law.calls_mono (calls_via (calls_answer (few_redrawn false) C' x s) (calls_lifted _)) (one_mul _).le)
    fun a s => Law.calls_mono (calls_via (calls_final (few_redrawn false) true a s) (calls_lifted _)) (one_mul _).le)
  have h := T.factors _ _ Dig (fun _ : Stem ρ => Masked.Wraps ρ) Prod.fst ((toFactor C').run B) _ (2 ^ 512) false (Nat.two_pow_pos _)
    card_dig.ge ((T.passes _ _ _ _ _ _ _ _ _ _ _ _ pr).1
      ⟨⟨⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩⟩ B v _ own hv)
  have e0 := through C' B T false (fun _ => unif _) call before (fun | .inl _, v => v | .inr _, v => v) before_inj
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _) (fun _ => rfl) fun _ => rfl
  have e1 := through C' B T true (Vb := SmallRange.Cell (Stem ρ × Seed) Dig fun _ : Stem ρ => Masked.Wraps ρ)
    (fun | .inl _ => unif Dig | .inr _ => unif (Masked.Wraps ρ)) (factored Prod.fst) Fac.behind
    (fun | .inl (.inl _), v => v.1 | .inl (.inr _), v => v | .inr _, v => v) behind_inj
    (fun | .inl (.inl _) => unif_fst | .inl (.inr _) => PMF.map_id _ | .inr _ => PMF.map_id _) (fun _ => rfl) fun _ => rfl
  have f0 : (factoring Dig (fun _ : Stem ρ => Masked.Wraps ρ) Prod.fst false).chance ((toFactor C').run B) = _ := e0
  have f1 : (factoring Dig (fun _ : Stem ρ => Masked.Wraps ρ) Prod.fst true).chance ((toFactor C').run B) =
      (stored C' false (redrawn true) true).chance B := by
    refine Eq.trans ?_ e1
    simp only [factoring]
    congr 2
    funext z; cases z <;> rfl
  simp only [Gains.under, max_self, zero_add, one_mul, Bool.not_false, f0, f1] at h
  unfold mine
  generalize 2 ^ 512 = M at h ⊢
  exact h
end Factor
end Rime.Turns.Whole
