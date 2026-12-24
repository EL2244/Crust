import Refine.Glaze.Proof.Hedged.Whole
import Refine.Glaze.Witness.Chunks
import Refine.Glaze.Proof.Honest.Block
/-! # Witnesses and controls for the game with hedged seeds -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory Common
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

theorem hedgerCounts : HedgerCounts := fun Y i S a => by
  let A : Hedger Y (Asked Y) (Shown₆ Y) := fun _ => .ask (.inl []) fun v => .ask (.inr (.inr (.send i S (.start [])), 0)) fun _ => .ret (str v, [])
  have count (o : Asked Y → Bool) (q) (h : (o (.inr (.send i S (.start [])))).toNat ≤ q) (x) : Law.Calls o (A.reader x) q :=
    calls_alone _ _ _ _ o _ q _ ⟨Nat.zero_le _, fun _ => ⟨h, fun _ => trivial⟩⟩
  refine ⟨A, fun x => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun h => Nat.not_succ_le_zero 0 h.1, fun h => ?_, _, _, rfl⟩,
    fun x => ⟨count _ 0 le_rfl x, count _ 0 le_rfl x, count _ 1 le_rfl x⟩⟩
  obtain ⟨b, hb⟩ := (cell (fun _ => none) []).support_nonempty
  have h := h b hb
  simp only [Prog.bind, comp_apply, Prog.serve, hedging, Asked.draws, Asked.refused, Request.step, if_pos a, Option.map_some,
    Finset.notMem_empty, List.length_nil, false_or] at h
  rw [if_neg (by norm_num)] at h
  exact Nat.not_succ_le_zero 0 h.1

/-- A program with 32 zero bytes beside each call. -/
def zeroed {α : Type} (p : Prog (Asked Y) (Shown₆ Y) α) :
    Prog (Bytes ⊕ Asked Y × B32) (Two (fun _ => B32) fun y : Asked Y × B32 => Shown₆ Y y.1) α :=
  p.via fun y => call (R := Two (fun _ => B32) fun y : Asked Y × B32 => Shown₆ Y y.1) (.inr (y, 0))
theorem zeroed_calls {α : Type} {o : Asked Y → Bool} {o' : Bytes ⊕ Asked Y × B32 → Bool} (e : ∀ y, (o' (.inr (y, 0))).toNat ≤ (o y).toNat)
    {p : Prog (Asked Y) (Shown₆ Y) α} : ∀ {n}, Law.Calls o p n → Law.Calls o' (zeroed p) n := by
  induction p with
  | ret => exact fun _ => trivial
  | draw _ _ ih => exact fun h b hb => ih b (h b hb)
  | ask y _ ih => exact fun h => ⟨(e y).trans h.1, fun r => (hedge_costs_iff fun _ => rfl).1
      (hedge_costs_mono ((hedge_costs_iff fun _ => rfl).2 (ih r (h.2 r))) (Nat.sub_le_sub_left (e y) _))⟩
theorem zeroed_law {α : Type} (K : Funs Y) (h g dealt own) (φ : α × Hosted Y → ENNReal) {p : Prog (Asked Y) (Shown₆ Y) α} :
    ∀ s t, Law.Calls Sum.isRight p 0 → mean (lawWith (hostHedged K h g dealt own) (zeroed p) (s, t)) (fun r => φ (r.1, r.2.1)) =
      mean (lawWith (hostWhole K h g dealt) p s) φ := by
  induction p with
  | ret => exact fun _ _ _ => by simp only [zeroed, Prog.via, lawWith, mean_pure]
  | draw l k ih =>
    intro s t c
    show mean (l.bind _) _ = mean (l.bind _) _
    rw [mean_bind, mean_bind]; exact mean_congr _ fun b hb => ih b s t (c b hb)
  | ask y k ih =>
    intro s t c
    rcases y with y | m
    · show mean (((hostWhole K h g dealt (.inl y) s).map _).bind _) _ = mean ((hostWhole K h g dealt (.inl y) s).bind _) _
      rw [mean_bind, mean_map, mean_bind]; exact mean_congr _ fun z _ => ih z.1 z.2 t (c.2 _)
    · exact absurd c.1 (by simp)
theorem wonHedged : WonHedged := fun Y hp => by
  obtain ⟨c, -⟩ : (forgeBytes Y).Counted 3 0 0 ∧ True := ⟨fun _ => ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, trivial⟩
  refine ⟨fun x => zeroed (forgeBytes Y x), fun x => zeroed_calls (fun _ => Nat.zero_le _) (c x).2.2, fun x =>
    ⟨calls_alone _ _ _ _ _ _ _ _ (zeroed_calls (fun _ => le_rfl) (c x).1), calls_alone _ _ _ _ _ _ _ _ (zeroed_calls (fun _ => le_rfl) (c x).2.1),
      calls_alone _ _ _ _ _ _ _ _ (zeroed_calls (fun _ => le_rfl) (c x).2.2)⟩, fun K => ?_⟩
  have one (t) : winsHedged K (fun x => zeroed (forgeBytes Y x)) t = 1 := by
    rw [← wins_one hp K t]
    unfold winsHedged winsWhole
    simp only [← mean_ind_true, mean_bind, mean_map]
    refine (mean_congr _ fun own _ => ?_).trans (mean_const _ _)
    refine mean_congr _ fun d _ => ?_
    exact zeroed_law K _ _ _ own (fun r => ind (Wins t.2 d.1.1 r.1 r.2)) _ _ (c _).2.2
  have : IsProbabilityMeasure flows := by unfold flows; infer_instance
  have : IsProbabilityMeasure streams := by unfold streams; infer_instance
  unfold chanceHedged
  rw [ENNReal.toReal_eq_one_iff]
  refine le_antisymm (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le (fun t => (one t).le) (by simp)))) ?_
  refine le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_
  calc (1 : ENNReal) = ∫⁻ _, 1 ∂streams.prod (Measure.infinitePi fun z : Y.Point => (Streams.oracles Y.N z).toMeasure) := by simp
    _ ≤ _ := lintegral_mono fun t => (one t).ge.trans (hu t)
theorem knownOwn : KnownOwn := by
  intro Y K h g dealt own i S x n m u s e used a st short fresh z r hr
  simp only [hostHedged, cell, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨v, -, rfl⟩, rfl⟩ := hr
  simp only [hostHedged, Asked.draws, Asked.refused, Asked.fresh, if_pos a, st, Option.map_some, cell]
  erw [if_neg (not_or.2 ⟨fresh, not_le.2 short⟩)]
  by_cases idle : ∀ z ∈ (hostWhole K h g dealt (.inr (.send i S x)) s).support, Asked.Early (.inr (.send i S x)) z.1
  · erw [if_pos idle]
    obtain ⟨w, hw⟩ := (wholeAt K h g dealt (.inr (.send i S x)) v s).support_nonempty
    have all := unseeded_whole Y K h g dealt _ s v w hw (idle w (by
      rw [seeded_whole]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨v, by simp [unif_apply], hw⟩))
    rw [seeded_whole, show (wholeAt K h g dealt (.inr (.send i S x)) · s) = fun _ => .pure w from funext all, PMF.bind_const, all v]
    simp only [PMF.pure_map]
  erw [if_neg idle]
  rw [show update e z (some v) _ = some v from update_self ..]
  simp only [Option.elim, PMF.pure_map, PMF.pure_bind, PMF.map_comp]
  exact PMF.map_id _
theorem earlyMet : EarlyMet := by
  intro Y K h g dealt own i S m u e a z hz
  have said : ∀ w ∈ (hostWhole K h g dealt (.inr (.send i S (.prove m))) {}).support, w.1 = some (.error .coordinator) := by
    intro w hw
    rw [seeded_whole] at hw
    obtain ⟨v, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    simp only [wholeAt, Request.step, a, Option.isSome_some, and_self, if_true, runsTold, PMF.pure_map, Bool.false_eq_true, if_false,
      PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl
  simp only [hostHedged, Asked.draws, Asked.refused, Request.step, if_pos a, Option.map_some] at hz
  erw [if_neg (by simp), if_pos fun w hw => by
    obtain ⟨r, s⟩ := w
    obtain rfl : r = _ := said _ hw
    exact nofun] at hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact ⟨said w hw, rfl⟩
theorem late_leaf {O Γ κ} (p : Pool) (n k rho bd sent a pick t) (h1 : bd.picks[k]! = some pick)
    (c : sent[p.place]! = bd.scores[k]! ∧ InWindow Γ sent) (h3 : p.toss = some t) :
    ∀ e, (p.openLeaf O Γ κ n k rho bd sent a).run = some (.error e) → e = .nobody := by
  unfold Pool.openLeaf
  simp only [h1, h3, need, if_pos c]
  have ob {α β : Type} (a : α) (u : α → Run β) : ((monadLift (Except.ok a : Except Abort α) : Run α) >>= u) = u a := rfl
  have sb {α β : Type} (a : α) (u : α → Run β) : ((monadLift (some a : Option α) : Run α) >>= u) = u a := rfl
  have cb {α β : Type} (a : α) (e) (u : α → Run β) : (Run.call (some (some a)) e >>= u) = u a := rfl
  simp only [orElse, Option.elim_some, liftM, ob]
  intro e
  rcases O.leaf _ _ _ with _ | _ | values
  · exact nofun
  · exact fun h => (Except.error.inj (Option.some.inj h)).symm
  simp only [cb]
  rcases p.statement _ _ _ _ _ _ _ _ _ _ _ _ with _ | st
  · exact nofun
  simp only [sb]
  rcases O.prove _ _ _ _ a with _ | _ | π
  · exact nofun
  · exact fun h => (Except.error.inj (Option.some.inj h)).symm
  · exact nofun
theorem lateMet : LateMet := by
  intro Y K h g dealt own i S u e a pos lv pick w
  let bd : Bound := ⟨[], [], [], [], [some pick], [lv]⟩
  let p : Pool := ⟨.replicate 32 0, [0], 0, 1, [], [], [], [], [], [], [], [], [], [], [], [], [], .ready, some ⟨[], 0, []⟩, [.bound [] bd]⟩
  let m : Bytes := p.id ++ two 0 ++ two 0 ++ putF [lv]
  let s : Hosted Y := { signers := fun _ _ => ⟨none, some p, none⟩ }
  have hc : p.called (Y.numbers ((K.over h).X g 0) (dealt i).1) m = .ok (0, 0, [lv], [], bd) :=
    Honest.called_eq [lv] (by simp [p]) (by simp [p]) (by norm_num) pos (by norm_num) rfl rfl (by simp [bd])
  have late : ¬ ∀ z ∈ (hostWhole K h g dealt (.inr (.send i S (.prove m))) s).support, Asked.Early (.inr (.send i S (.prove m))) z.1 := by
    intro all
    obtain ⟨z, hz⟩ := (wholeAt K h g dealt (.inr (.send i S (.prove m))) 0 s).support_nonempty
    have early := all z (by
      rw [seeded_whole]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, by simp [Common.unif_apply], hz⟩)
    simp only [wholeAt, Request.step, a, Option.isSome_some, and_self, if_true, runsTold, Request.call, PMF.pure_map, Bool.false_eq_true,
      if_false, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    revert early
    simp only [s, Signer.step, Signer.onPool, Pool.prove, hc, Run.keep, ExceptT.run_bind]
    have l := late_leaf (O := programsFor ((K.over h).X g 0) (dealt i) i S fun _ => 0) (Γ := Y.numbers ((K.over h).X g 0) (dealt i).1)
      (κ := keyFor ((K.over h).X g 0) (dealt i) i S) p 0 0 (([] : List (Latent × Nonce))[0]!.1.rho) bd [lv] (str (0 : B32)) pick _ rfl ⟨rfl, w⟩ rfl
    revert l
    rcases (p.openLeaf _ _ _ 0 0 _ bd [lv] (str (0 : B32))).run with _ | e' | y <;> intro l early
    · exact early
    · exact early (l _ rfl)
    · exact early
  refine ⟨s, m, fun z hz => ?_⟩
  simp only [hostHedged, Asked.draws, Asked.refused, Request.step, if_pos a, Option.map_some] at hz
  erw [if_neg (by
    rintro (q | q)
    · simp at q
    · exact absurd (lt_of_le_of_lt (List.length_take_le 36 m) (by norm_num)) (not_lt.2 q)), if_neg late] at hz
  obtain ⟨r, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact Finset.insert_ne_empty _ _
end Refine.Glaze.Play
