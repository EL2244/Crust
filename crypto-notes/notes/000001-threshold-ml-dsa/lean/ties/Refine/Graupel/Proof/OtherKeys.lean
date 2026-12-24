import Refine.Graupel.Release
import Refine.Graupel.Proof.Release
import Refine.Graupel.Statement.Start
import Common.Hops.Proof.ExpandA.Exact
import Common.Threshold.Proof.Average
import Graupel.KeySeed.Proof
/-! # The crate graupel on other keys: the proofs for Statement.Start -/
noncomputable section
namespace Refine.Graupel
open Classical Common Common.Threshold _root_.Graupel Finset Function MeasureTheory
open _root_.Graupel.KeySeed (Expand expand keyFrom atRelease unseeded loss)
open Common.Threshold.Witness (fixed_bind)
theorem anyStart_of (h : Parties) : AnyStart := fun D C A O t x k hA => by
  have := D.released_from O h C A (d := D.resting t x k) fun i => ⟨⟨rfl, rfl, hA⟩, rfl, rfl, rfl, rfl, rfl⟩
  unfold Deployment.fromStart Env.Pr
  simp only []
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [fixed_bind, mean_bind]
  exact this
section
variable {Z Z' Q σ α : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} (W : (z : Z ⊕ Z') → Two V V' z)
theorem fixed_low (p : Prog Z V α) : Common.fixed W (p.via fun z => call (Sum.inl z)) = Common.fixed (fun z => W (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_high (p : Prog Z' V' α) : Common.fixed W (p.via fun z => call (Sum.inr z)) =
    Common.fixed (fun z => W (.inl z)) (p.via fun z => pure (W (.inr z))) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_both (h : (x : Q) → σ → Prog Z V (R x × σ)) {h' : (y : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' y × σ)}
    {r : (y : Q ⊕ Z') → Prog Q R (Two R V' y)} (a : ∀ x s, h' (.inl x) s = (h x s).via fun z => call (Sum.inl z))
    (b : ∀ z s, h' (.inr z) s = (·, s) <$> call (Sum.inr z)) (c : ∀ x, r (.inl x) = call x) (d : ∀ z, r (.inr z) = pure (W (.inr z)))
    (p : Prog (Q ⊕ Z') (Two R V') α) (s : σ) : Common.fixed W (p.serve h' s) = Common.fixed (fun z => W (.inl z)) ((p.via r).serve h s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask y k ih =>
    show Common.fixed W (h' y s >>= _) = Common.fixed _ (Prog.serve h (r y >>= _) s)
    rcases y with x | z
    · rw [a, c]
      exact (fixed_bind ..).trans ((congrArg₂ PMF.bind (fixed_low W (h x s)) (funext fun r : R x × σ => ih r.1 r.2)).trans (fixed_bind ..).symm)
    · rw [b, d]; exact ih _ s
end
theorem relay_at (D : Deployment) (A : D.Searcher) (e : (z : Expand) → z.Ans) {r r'} (a : ∀ x, r (.inl x) = call x) (b : ∀ z, r (.inr z) = pure (e z))
    (a' : ∀ x, r' (.inl x) = call x) (b' : ∀ z, r' (.inr z) = pure (e z)) (v) :
    (D.relaySearcher A v).via r = D.relay (fun v => (A v).via r') v := by
  unfold Deployment.relaySearcher Deployment.relay
  rw [via_map, via_serve, serve_via]
  congr 2
  funext y w
  rcases y with x | z
  · have same {β : Type} (p : Prog (Move (scheme D.F D.T D.N)) Move.Reply β) : ((p.via fun y => (call (Sum.inl y) :
        Prog (_ ⊕ Expand) (Two Move.Reply Expand.Ans) _)).via r) = p := by
      induction p with
      | ret a => rfl
      | draw d k ih => exact congrArg _ (funext ih)
      | ask y k ih => exact (congrArg (· >>= _) (a y)).trans (congrArg _ (funext ih))
    rw [a']; exact (same _).trans (bind_pure _).symm
  · rw [b']; exact congrArg (· >>= _) (b z)
theorem carried_seeded (h : Parties) : CarriedSeeded := by
  intro D C A qH qS M n hA B
  have : ∀ z, Countable (Two Oracle.Ans Expand.Ans z) := by rintro (z | (_ | _)) <;> infer_instance
  have : ∀ z, DiscreteMeasurableSpace (Two Oracle.Ans Expand.Ans z) := fun _ => ⟨fun _ => trivial⟩
  let G := atRelease D.F D.T D.N C
  let low {β : Type} (p : Prog Oracle Oracle.Ans β) : Prog (Oracle ⊕ Expand) (Two Oracle.Ans Expand.Ans) β := p.via fun z => call (Sum.inl z)
  let P : Prog (Oracle ⊕ Expand) (Two Oracle.Ans Expand.Ans) Prop := do
    let k ← (firstSome expand n).via fun z => call (Sum.inr z)
    k.elim (pure True) fun k => do
      let y ← low ((keyFrom k.1 k.2).via G.up >>= G.start)
      let r ← (D.relaySearcher A y.1).serve (fun | .inl x, s => low (G.answer x s) | .inr z, s => (·, s) <$> call (Sum.inr z)) y.2
      low (G.win r.1 r.2)
  have meas := Common.Threshold.Witness.measurable_fixed P True
  have : IsProbabilityMeasure bothTables := by unfold bothTables; infer_instance
  have counts (c : D.Moves → Bool) (c' : Move (scheme D.F D.T D.N) → Bool) (b : Bool) (m) (u : ∀ x w, (D.host x w).Calls c' (1 * (c x).toNat))
      (a : ∀ v, (A v).Calls (Sum.elim c fun _ => b) m) (v) : Law.Calls (Sum.elim c' fun _ => b) (D.relaySearcher A v) m := by
    refine (Prog.Calls.map ((one_mul m) ▸ Prog.Calls.serve (k := 1) (fun y w => ?_) (a _) _)).law
    rcases y with x | z
    · have via {β : Type} {p : Prog (Move (scheme D.F D.T D.N)) Move.Reply β} {j} (q : p.Calls c' j) :
          (p.via fun y => (call (Sum.inl y) : Prog (_ ⊕ Expand) (Two Move.Reply Expand.Ans) _)).Calls (Sum.elim c' fun _ => b) j := by
        induction p generalizing j with
        | ret a => trivial
        | draw d k ih => exact fun x => ih x (q x)
        | ask y k ih => exact ⟨q.1, fun r => ih r (q.2 r)⟩
      exact via (u x w)
    · exact ⟨by simp, fun _ => trivial⟩
  have keep := (KeySeed.transfer _ _ _ _ _ _ G (D.relaySearcher A)).2
  have quiet (x : D.Moves) (w) : (D.host x w).Calls (fun _ => false) (1 * false.toNat) := by
    induction D.host x w with
    | ret a => trivial
    | draw d k ih => exact ih
    | ask y k ih => exact ⟨le_rfl, ih⟩
  have seeds (v) : Law.Calls Sum.isRight (D.relaySearcher A v) qS := by
    have e {Q : Type} : (Sum.isRight : Q ⊕ Expand → Bool) = Sum.elim (fun _ => false) fun _ => true := funext fun y => by cases y <;> rfl
    rw [e]; exact counts (fun _ => false) _ true qS quiet (fun v => e ▸ (hA v).2.2) v
  have bound := ((KeySeed.transfer _ _ _ _ _ _ G (D.relaySearcher A)).1 qS n seeds).trans
    (add_le_add (KeySeed.tied D.E D.F D.T D.N C B).1.le le_rfl)
  refine ⟨fun x => ⟨keep _ _ _ (counts _ _ false qH D.host_oracle_calls (fun v => (hA v).1) x),
      keep _ _ _ (counts _ _ false M D.host_other_calls (fun v => (hA v).2.1) x)⟩, ?_⟩
  refine ⟨fun W => (Common.fixed W P True).toReal, Integrable.of_bound meas.ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun W => ?_),
    fun W => ?_, le_trans (le_of_eq ?_) bound⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  · unfold Deployment.forgeSeeded Env.Pr
    simp only []
    rw [Env.law_fixed]
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    rw [← mean_ind_true, ← mean_ind_true]
    simp only [P, fixed_bind, mean_bind, fixed_high]
    refine mean_mono _ fun k _ => ?_
    rcases k with _ | ⟨ρ, s⟩
    · exact le_rfl
    simp only [Option.elim, low, fixed_bind, fixed_low, mean_bind, G, atRelease]
    refine mean_mono _ fun κ m => mean_mono _ fun a _ => mean_mono _ fun K _ => ?_
    have hA : κ.table.A = W (.inl (.expandA κ.table.ρ)) := by
      simp only [keyFrom, fixed_bind, PMF.mem_support_bind_iff] at m
      obtain ⟨_, -, A', a, m⟩ := m
      iterate 8 obtain ⟨_, -, m⟩ := m
      cases (PMF.mem_support_pure_iff ..).1 m
      exact (PMF.mem_support_pure_iff ..).1 a
    refine le_of_le_of_eq ?_ (mean_pure ..).symm
    have := D.released_from (fun z => W (.inl z)) h C (fun v => (A v).via fun | .inl x => call x | .inr z => pure (W (.inr z)))
      (d := D.resting κ.table (fun i => ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k) fun i j => K (min i j, max i j))
      fun i => ⟨⟨rfl, rfl, hA⟩, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Deployment.fromStart, fixed_bind, mean_bind]
    refine le_of_le_of_eq this (congrArg (mean · _) (Eq.symm ?_))
    exact (fixed_both W (Release.answer D.F D.T D.N) (r := fun | .inl x => call x | .inr z => pure (W (.inr z))) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) _ _).trans (congrArg (fun p => Common.fixed _ (Prog.serve _ p _))
      (relay_at D A (fun z => W (.inr z)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _))
  · rw [integral_toReal meas.aemeasurable (ae_of_all _ fun W => PMF.apply_lt_top _ _)]
    refine congrArg ENNReal.toReal ((Common.Threshold.Witness.lazy_eq_lintegral (laws Oracle.dist Expand.dist) P True fun _ => none).symm.trans ?_)
    refine congrArg (fun p : PMF Prop => p True) ((ExpandA.Swap.lazy_aside Oracle.dist Expand.dist P).symm.trans ((Env.law_random ..).symm.trans
      (congrArg (fun q => (Env.random Oracle.dist).law (aside Expand.dist q)) (bind_congr fun k => ?_))))
    rcases k with _ | k
    · rfl
    exact bind_congr fun y => congrArg (· >>= _) (congrArg (Prog.serve · _ _) (funext fun x => funext fun s => by cases x <;> rfl))
theorem seededWith {x y} (w : Release.UnforgeableWith x y) : SeededWith x y := fun D C ε A qH qS M n hC hε hE hA => by
  obtain ⟨b, g, i, le, m⟩ := carried_seeded Main.parties D C A qH qS M n hA
  exact ⟨g, i, le, m.trans (add_le_add (w D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE b) le_rfl)⟩
theorem anySetup : AnySetup := fun D C V A S hS => by
  refine ⟨fun O => ?_, measurable_pr_oracle _, integral_pr_oracle _⟩
  unfold Env.Pr
  simp only []
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [Deployment.fromStart, fixed_bind, mean_bind]
  exact mean_mono _ fun s m => D.released_from O Main.parties C (A s.1) (d := D.resting s.2.1 s.2.2.1 s.2.2.2)
    fun i => ⟨⟨rfl, rfl, hS O s m⟩, rfl, rfl, rfl, rfl, rfl⟩
section
open _root_.Graupel.Control Refine.Graupel.Witness
theorem start_won (D : Deployment) (O : Table') (t x k) (opens : ∃ s, Control.Opens t.pk s) :
    Sure O (D.fromStart ∅ (breakerOn D) O (D.resting t x k)) id := by
  set M := D.modelWith (D.step (D.X O))
  set w : Log (D.schemeWith (D.step (D.X O))) := ⟨t, (∅ : Finset Party).toList.map .corrupt⟩
  show Sure O (M.forged 4 (fun w f => ∀ y z, M.New w (D.Released _ (D.resting t x k).2 [] w y z) true 4 f)
    (forged D.T D.N O t.pk []) ⟨w, fun i => D.machine ((D.resting t x k).2 i).secrets, ()⟩) id
  have he : w.events = [] := by simp [w]
  have honest (h : Holding types) (c : Party) : M.Honest w h c :=
    ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, hc, _⟩ => by simp [Log.Corrupt, he] at hc⟩
  have few (h : Holding types) (h0 : h.com.T = D.T) (P : Party → Prop) (hP : ∀ c, ¬ P c) : ¬ M.Enough w h P := fun e => by
    have := D.sizes.1
    simp only [Model.Enough, hP, honest, not_true, or_self, filter_false, card_empty, h0] at e
    omega
  have idle (i run c) : ¬ w.Started i run c := by simp [Log.Started, he]
  have still {h new : _} (h0 : h.com.T = D.T) : ¬ M.Agreed w (strictAt 4) h new := fun ⟨aux, a⟩ =>
    few h h0 _ (fun c ⟨i, _, run, s⟩ => idle i run _ s) a
  refine sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v => ⟨⟨v, .inl rfl, fun h reach => ?_⟩, ?_⟩))
  · have : h.com.T = D.T := by
      induction reach with
      | first => rfl
      | next _ a ih => exact (still ih a).elim
    show #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T
    have := D.sizes.1
    simp only [honest, not_true, filter_false, card_empty]; omega
  · have new (P : Party → Request types → Prop) (hP : ∀ c r, ¬ P c r) :
        M.New w P true 4 (forged D.T D.N O t.pk []) := fun h line => by
      have : h.com.T = D.T := by
        induction line with
        | first => rfl
        | next _ a _ _ ih => exact (still ih a).elim
      exact fun ⟨r, _, enough, _⟩ => few h this _ (fun c => hP c r) enough
    exact fun y z => new _ fun c r ⟨⟨_, run, _, _, s, _⟩, _⟩ => idle c run _ s
theorem opens_stock (ρ A) {s : Pair} (m : s ∈ Stock.key.support) : Control.Opens ⟨ρ, A, high (_root_.Common.image A s)⟩ (modq s.1) := by
  have r := Proof.Sign.mem_stockKey.1 m
  have h : size s.1 ≤ 900 ∧ size s.2 ≤ 900 :=
    ⟨size_le_iff.2 fun i => by have := abs_le.1 (r.1 i); omega, size_le_iff.2 fun i => by have := abs_le.1 (r.2 i); omega⟩
  refine ⟨(size_modq h.1).trans (by decide), ?_⟩
  have e : (A.app (modq s.1) - fun i => ((high (_root_.Common.image A s) i).val * 2 ^ 13 : Fq)) =
      (fun i => _root_.Common.image A s i - ((high (_root_.Common.image A s) i).val * 2 ^ 13 : Fq)) + -modq s.2 := by
    funext i; simp only [_root_.Common.image, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have low : size (centred fun i => _root_.Common.image A s i - ((high (_root_.Common.image A s) i).val * 2 ^ 13 : Fq)) ≤ 4096 :=
    size_le_iff.2 (low_short _)
  have := size_modq h.2
  exact e ▸ (size_add ..).trans (by rw [size_neg]; omega)
def searching (D : Deployment) : D.Searcher := fun v => (breakerOn D v).via fun x => call (Sum.inl x)
theorem sure_first {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (e : (z : Z') → V' z) {α} (p : Prog Z' V' (Option α)) (P : α → Prop)
    (h : Sure e p fun o => ∀ a ∈ o, P a) (n) : Sure g ((firstSome p n).via fun z => (pure (e z) : Prog Z V _)) fun o => ∀ a ∈ o, P a := by
  refine Sure.via (g := e) (fun _ => rfl) ?_
  induction n with
  | zero => exact fun _ h => by cases h
  | succ n ih =>
    refine Sure.bind h fun o ho => ?_
    cases o with
    | none => exact ih
    | some a => exact ho
/-- The seeded game can be won at each number of seeds, at each table whose keys have the right range, with no call on seeds. -/
theorem seeded_won (D : Deployment) : ∃ A : D.Searcher, (∀ v, (A v).Calls (fun _ => true) 4 ∧ (A v).Calls Sum.isRight 0) ∧
    ∀ n W, (∀ d, W (.inr (.key d)) ∈ Stock.key.support) → D.forgeSeeded n ∅ A W = 1 := by
  refine ⟨searching D, fun _ => ⟨⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ =>
    ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩, fun n W hW => fixed_one _ ?_⟩
  refine Sure.bind (sure_first _ (fun z => W (.inr z)) expand (fun k => k.2 ∈ Stock.key.support) (fun ξ _ a ha => ?_) n) fun o ho => ?_
  · have : (if KeyTest (W (.inr (.key (W (.inr (.seed ξ))).2))) then some ((W (.inr (.seed ξ))).1, W (.inr (.key (W (.inr (.seed ξ))).2))) else none) = some a := ha
    split at this
    · cases this; exact hW _
    · cases this
  · cases o with
    | none => trivial
    | some k =>
      exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => start_won D _ _ _ _ ⟨_, opens_stock _ _ (ho k rfl)⟩
end
end Refine.Graupel
