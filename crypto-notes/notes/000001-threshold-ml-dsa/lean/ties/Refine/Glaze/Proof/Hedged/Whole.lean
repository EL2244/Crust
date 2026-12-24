import Refine.Glaze.Proof.Hedged.Hop
import Refine.Glaze.Proof.Carried.StartText
import Refine.Glaze.Witness.Carried.Tools
/-! # The hop on whole streams -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory Common
open scoped ENNReal
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

theorem seeded_whole : Seeded := fun Y K h g dealt y s => by
  rcases y with y | ⟨i, S, x⟩ | _
  · exact (PMF.bind_const _ _).symm
  swap
  · exact (PMF.bind_const _ _).symm
  by_cases a : HasSigner i S
  · cases x <;> simp only [wholeAt, Request.step, a, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, and_false, and_self,
      if_false, if_true, not_true_eq_false, PMF.bind_const] <;> simp only [hostWhole, hostBytes, hostTold, a, not_true_eq_false, if_false] <;> rfl
  · cases x <;> simp only [wholeAt, a, false_and, if_false, if_true, not_false_eq_true, PMF.bind_const] <;>
      simp only [hostWhole, hostBytes, hostTold, a, not_false_eq_true, if_true]

/-- The seed reaches the prover alone. -/
theorem leaf_seed {O Γ κ} (p : Pool) (n k rho bd sent a) :
    (∀ x, p.openLeaf O Γ κ n k rho bd sent x = p.openLeaf O Γ κ n k rho bd sent a) ∨
      ∀ e, (p.openLeaf O Γ κ n k rho bd sent a).run = some (.error e) → e = .nobody := by
  unfold Pool.openLeaf
  cases bd.picks[k]! with
  | none => exact .inl fun _ => rfl
  | some pick =>
  by_cases c : sent[p.place]! = bd.scores[k]! ∧ InWindow Γ sent
  swap; · simp only [need, if_neg c]; exact .inl fun _ => rfl
  simp only [need, if_pos c]
  cases p.toss with
  | none => exact .inl fun _ => rfl
  | some t =>
  have ob {α β : Type} (a : α) (u : α → Run β) : ((monadLift (Except.ok a : Except Abort α) : Run α) >>= u) = u a := rfl
  have sb {α β : Type} (a : α) (u : α → Run β) : ((monadLift (some a : Option α) : Run α) >>= u) = u a := rfl
  have cb {α β : Type} (a : α) (e) (u : α → Run β) : (Run.call (some (some a)) e >>= u) = u a := rfl
  simp only [orElse, Option.elim_some, liftM, ob]
  rcases O.leaf _ _ _ with _ | _ | values
  · exact .inl fun _ => rfl
  · exact .inl fun _ => rfl
  simp only [cb]
  rcases p.statement _ _ _ _ _ _ _ _ _ _ _ _ with _ | st
  · exact .inl fun _ => rfl
  simp only [sb]
  refine .inr fun e => ?_
  rcases O.prove _ _ _ _ a with _ | _ | π
  · exact nofun
  · exact fun h => (Except.error.inj (Option.some.inj h)).symm
  · exact nofun
/-- A refusal of Prove with another reason than the prover's comes on each seed. -/
theorem prove_early {O Γ κ} (σ : Signer) (m a b e σ') (h : σ.step O Γ κ (.prove m a) = some (.error e, σ')) (ne : e ≠ .nobody) :
    σ.step O Γ κ (.prove m b) = some (.error e, σ') := by
  rw [← h]
  simp only [Signer.step, Signer.onPool] at h ⊢
  rcases hp : σ.pool with _ | p
  · rfl
  simp only [hp, Pool.prove] at h ⊢
  rcases hc : p.called Γ m with _ | ⟨n, k, sent, drawn, bd⟩
  · rfl
  simp only [hc] at h ⊢
  rcases leaf_seed (O := O) (Γ := Γ) (κ := κ) p n k drawn[k]!.1.rho bd sent a with l | l
  · rw [l b]
  rw [Run.keep, ExceptT.run_bind] at h
  revert h l
  rcases (p.openLeaf O Γ κ n k drawn[k]!.1.rho bd sent a).run with _ | e' | y <;> intro h l
  · cases h
  · cases h; exact (ne (l _ rfl)).elim
  · cases h
theorem unseeded_whole : Unseeded := fun Y K h g dealt y s v z hz early v' => by
  rcases y with y | ⟨i, S, x⟩ | _
  · exact early.elim
  swap
  · exact early.elim
  cases x with
  | prove m =>
    by_cases a : HasSigner i S
    · simp only [wholeAt, Request.step, a, Option.isSome_some, and_self, if_true, runsTold, Request.call, PMF.pure_map, Bool.false_eq_true,
        if_false, PMF.support_pure, Set.mem_singleton_iff] at hz ⊢
      subst hz
      revert early
      rcases e : Signer.step _ _ _ (s.signers i S) (.prove m (str v)) with _ | ⟨r | r, σ'⟩ <;> intro early
      · exact early.elim
      · rw [prove_early _ _ _ (str v') _ _ e early]
      · exact early.elim
    · simp only [wholeAt, a, false_and, if_false, hostWhole, hostBytes, hostTold, not_false_eq_true, if_true, PMF.support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact early.elim
  | _ => exact early.elim

/-- The input of the hash for a party, a step, a message and the caller's bytes. -/
def pointAt (group : Party Y.ρ → Bytes) (own : Party Y.ρ → B32) (p : Hop.Label Y) (u : B32) : Bytes :=
  Glaze.strings (hedgeParts (str (own p.1)) (group p.1) p.1 p.2.1 p.2.2 (str u))
theorem point_inj (row : Y.ρ ∈ rows) {group : Party Y.ρ → Bytes} (lg : ∀ i, (group i).length = 64) {own own' p u p' u'}
    (f : Hop.Fine Asked.draws p) (f' : Hop.Fine Asked.draws p') (e : pointAt group own p u = pointAt group own' p' u') :
    (p, u) = (p', u') ∧ own p.1 = own' p'.1 := by
  have small {p : Hop.Label Y} (f : Hop.Fine Asked.draws p) : p.2.1 < 256 ^ 1 := by
    obtain ⟨y, e⟩ := f.1
    rcases y with _ | ⟨i, S, x⟩ | _ <;> simp only [Asked.draws, reduceCtorEq] at e
    split at e
    · cases x <;> simp only [Request.step, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at e <;> subst e <;> norm_num
    · cases e
  have short {own : Party Y.ρ → B32} {p : Hop.Label Y} {u : B32} (f : Hop.Fine Asked.draws p) :
      ∀ x ∈ hedgeParts (str (own p.1)) (group p.1) p.1 p.2.1 p.2.2 (str u),
      x.length < 2 ^ 61 := by
    have := f.2
    simpa [hedgeParts, two, lg] using this
  have l := Reader.strings_inj (short (own := own) f) (short (own := own') f') e
  simp only [hedgeParts, List.cons.injEq, str_inj, and_true] at l
  obtain ⟨a, -, b, c, d, rfl⟩ := l
  have N := (row_facts row).2.1
  have b := Reader.le_inj (n := 2) (by have := p.1.2; omega) (by have := p'.1.2; omega) b
  exact ⟨by rw [show p = p' from Prod.ext (Fin.ext b) (Prod.ext (Reader.le_inj (small f) (small f') c) d)], a⟩
theorem point_guess (row : Y.ρ ∈ rows) {group : Party Y.ρ → Bytes} (lg : ∀ i, (group i).length = 64) (x : Bytes) :
    mean (unif (Party Y.ρ → B32)) (fun own => ind (Hop.Hit Asked.draws (pointAt group) own x)) ≤ 1 / 2 ^ 256 := by
  by_cases some : ∃ own, Hop.Hit Asked.draws (pointAt group) own x
  swap
  · exact mean_le _ fun own _ => by rw [ind_neg fun h => some ⟨own, h⟩]; exact zero_le
  obtain ⟨own₀, p, u, f, rfl⟩ := some
  refine (mean_mono _ (g' := fun own => ind ((Equiv.funSplitAt p.1 B32 own).1 = own₀ p.1)) fun own _ => ind_mono ?_).trans ?_
  · rintro ⟨p', u', f', e⟩
    obtain ⟨a, b⟩ := point_inj row lg f' f e
    cases a; exact b
  rw [mean_unif_congr (Equiv.funSplitAt p.1 B32) fun z => ind (z.1 = own₀ p.1), mean_unif_prod]
  simp only [mean_const, mean_ind_eq, unif_apply]
  have : Fintype.card B32 = 256 ^ 32 := by simp [B32]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul, one_div]
theorem hedged_eq (K : Funs Y) (h g dealt own) : hostHedged K h g dealt own = Hop.host Asked.draws Asked.refused Asked.fresh Asked.Early
    (hostWhole K h g dealt)
    (wholeAt K h g dealt) (pointAt fun i => (keyFor ((K.over h).X g 0) (dealt i) i ∅).group) own := by
  funext y ⟨s, e, used⟩
  rcases y with x | ⟨y, u⟩
  · rfl
  simp only [hostHedged, Hop.host]
  rcases y.draws with _ | ⟨i, n, m⟩ <;> rcases y.refused with _ | no <;> rfl
theorem winsHedged_le (K : Funs Y) (A : Hedger Y (Asked Y) (Shown₆ Y)) (n : ℕ) (row : Y.ρ ∈ rows) (c : ∀ x, Law.Calls Sum.isLeft (A x) n) (t) :
    winsHedged K A t ≤ winsWhole K A.reader t + n / 2 ^ 256 := by
  unfold winsHedged winsWhole
  simp only [← mean_ind_true, mean_bind, mean_map]
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun d _ => ?_
  have lg (i) : (keyFor ((K.over t.1).X t.2 0) (d.2.1 i).1.1.1 i ∅).group.length = 64 := by simp [keyFor, digest, Mldsa.read]
  have := Hop.hop Asked.draws Asked.refused Asked.fresh Asked.Early _ _ _ (unif (Party Y.ρ → B32)) (fun r => ind (Wins t.2 d.1.1 r.1 r.2)) (fun _ => ind_le_one _)
    (seeded_whole Y K t.1 t.2 fun i => (d.2.1 i).1.1.1) (unseeded_whole Y K t.1 t.2 fun i => (d.2.1 i).1.1.1) (fun _ _ _ _ _ f f' e => (point_inj row lg f f' e).1) (point_guess row lg) _ n {}
    (fun _ => none, ∅) (fun _ _ => none) (fun _ => True) (c (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  simp only [ind_pos trivial, one_mul, mul_one_div] at this
  simp only [hedged_eq, Hedger.reader, Hedger.alone, mean_lawWith_map]
  exact this
theorem hedged_le (K : Funs Y) (A : Hedger Y (Asked Y) (Shown₆ Y)) (n : ℕ) (row : Y.ρ ∈ rows) (c : ∀ x, Law.Calls Sum.isLeft (A x) n) :
    chanceHedged K A ≤ chanceWhole K A.reader + n / 2 ^ 256 := by
  haveI : IsProbabilityMeasure flows := by unfold flows; infer_instance
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  have fin : (n / 2 ^ 256 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have val : (n / 2 ^ 256 : ℝ≥0∞).toReal = n / 2 ^ 256 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow]; norm_num
  unfold chanceHedged chanceWhole
  rw [← val]
  refine toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top ((iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans
    ((iInf_le _ fun _ => PMF.coe_le_one _ _).trans (by simp))))) fin ?_
  simp only [ENNReal.iInf_add]
  refine le_iInf fun u => le_iInf fun mu => le_iInf fun lu => (iInf_le _ fun t => u t + n / 2 ^ 256).trans
    ((iInf_le _ (mu.add measurable_const)).trans ((iInf_le _ fun t => (winsHedged_le K A n row c t).trans (add_le_add (lu t) le_rfl)).trans ?_))
  rw [lintegral_add_left mu]; simp

/-! ## Counts -/
section
variable {Q α : Type} {R : Q → Type}
theorem hedge_costs_mono {c : Q → ℕ} {p : Prog Q R α} : ∀ {n m}, CostsAtMost c p n → n ≤ m → CostsAtMost c p m := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw _ _ ih => exact fun h l b hb => ih b (h b hb) l
  | ask _ _ ih => exact fun h l => ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem hedge_costs_iff {o : Q → Bool} {c : Q → ℕ} (e : ∀ x, c x = (o x).toNat) {p : Prog Q R α} : ∀ {n}, CostsAtMost c p n ↔ Law.Calls o p n := by
  induction p with
  | ret => exact Iff.rfl
  | draw _ _ ih => exact forall₂_congr fun b _ => ih b
  | ask x _ ih => exact by simp only [CostsAtMost, Law.Calls, e, ih, implies_true]
theorem costs_alone (draws refused fresh Early) (c : Q → ℕ) (p : Prog (Bytes ⊕ Q × B32) (Two (fun _ => B32) fun y : Q × B32 => R y.1) α) :
    ∀ n (t : HedgeCells Y), CostsAtMost (Sum.elim (fun _ => 0) (c ·.1)) p n → CostsAtMost c (Prod.fst <$> p.serve (hedging draws refused fresh Early) t) n := by
  induction p with
  | ret => exact fun _ _ _ => trivial
  | draw _ _ ih => exact fun n t h b hb => ih b n t (h b hb)
  | ask y k ih =>
    intro n t h
    rcases y with x | ⟨y, u⟩
    · exact fun b _ => ih _ n _ (h.2 _)
    simp only [Prog.serve, hedging]
    split
    · split
      · exact hedge_costs_mono (ih _ _ _ (h.2 _)) (Nat.sub_le ..)
      · exact ⟨h.1, fun r => ih _ _ _ (h.2 r)⟩
    · exact ⟨h.1, fun r => ih _ _ _ (h.2 r)⟩
theorem calls_alone (draws refused fresh Early) (o : Q → Bool) (p : Prog (Bytes ⊕ Q × B32) (Two (fun _ => B32) fun y : Q × B32 => R y.1) α) (n) (t : HedgeCells Y)
    (h : Law.Calls (Sum.elim (fun _ => false) (o ·.1)) p n) : Law.Calls o (Prod.fst <$> p.serve (hedging draws refused fresh Early) t) n :=
  (hedge_costs_iff fun _ => rfl).1 (costs_alone draws refused fresh Early (fun y => (o y).toNat) p n t ((hedge_costs_iff (by rintro (_ | _) <;> rfl)).2 h))
end
theorem unhedged_whole : Unhedged := fun _ K A n row c =>
  ⟨winsHedged_le K A n row c, hedged_le K A n row c, fun o q _ h => calls_alone _ _ _ _ o _ q _ h⟩

theorem wide_reader (A : Hedger Y (Asked₈ Y) (Shown₈ Y)) : A.wide.reader = A.chunker.wide := by
  funext x
  simp only [Hedger.reader, Hedger.alone, Hedger.wide, Hedger.chunker, Chunker.wide, serve_via, via_map, via_serve]
  congr 2
  funext y t
  rcases y with z | ⟨y | ⟨s, c⟩, u⟩
  · rfl
  · simp only [serve_call, hedging, Sum.elim_inl]
    rcases y.1.draws with _ | p <;> rcases y.1.refused with _ | no <;> try rfl
    dsimp only
    by_cases c : (p, Asked.fresh u y.1) ∈ t.2 ∨ 2 ^ 61 ≤ p.2.2.length
    · rw [if_pos c]; erw [if_pos c]; rfl
    · rw [if_neg c]; erw [if_neg c]; rfl
  · rfl
theorem wide_calls (A : Hedger Y (Asked₈ Y) (Shown₈ Y)) {n x} (h : Law.Calls Sum.isLeft (A x) n) : Law.Calls Sum.isLeft (A.wide x) n := by
  unfold Hedger.wide
  generalize A x = p at h
  induction p generalizing n with
  | ret => trivial
  | draw _ _ ih => exact fun b hb => ih b (h b hb)
  | ask y _ ih => rcases y with z | ⟨y | ⟨s, c⟩, u⟩ <;> exact ⟨h.1, fun r => ih _ (h.2 _)⟩
theorem secureHedged_whole : SecureHedged := fun _ K A n row c =>
  ⟨wide_reader A ▸ hedged_le K A.wide n row fun x => wide_calls A (c x),
    fun q M h x => ⟨costs_alone _ _ _ _ _ _ q _ (h x).1, calls_alone _ _ _ _ _ _ M _ (h x).2⟩⟩
theorem closedHedged_of (closed : ClosedCrate) : ClosedHedged := by
  intro a b st ρ row listed L C Qa Qs Qr q M ha hs hr Y tot K A U j n hC cnt c hn
  have one := (secureHedged_whole Y K.toFuns.crate A n row c).1
  have two := (closed a b st ρ row listed L C Qa Qs Qr q M ha hs (tot.trans (by norm_num)) K A.chunker U j hC cnt).2.1 tot hr
  have : (n : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 128 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
    calc (n : ℝ) * 2 ^ 128 ≤ 2 ^ 128 * 2 ^ 128 := by gcongr
      _ = 1 * 2 ^ 256 := by rw [← pow_add, one_mul]
  linarith
end Refine.Glaze.Play
