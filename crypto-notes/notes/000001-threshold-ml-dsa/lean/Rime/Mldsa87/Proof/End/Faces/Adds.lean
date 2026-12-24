import Rime.Mldsa87.Proof.End.Faces.Spec
import Rime.Mldsa87.Proof.ForgeRow
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.End Rime.Tool
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
theorem weights : Weights := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨fun ⟨a, ans, c, e, r, u, v⟩ => ⟨a, ans, c, e, r, fun _ => u, fun i A q d h => ⟨(v i A q d h).1, fun _ => (v i A q d h).2⟩⟩,
    fun ⟨a, ans, c, e, r, u, v⟩ => ⟨a, ans, c, e, r, u trivial, fun i A q d h => ⟨(v i A q d h).1, (v i A q d h).2 trivial⟩⟩⟩,
  fun _ ⟨a, ans, c, e, r, _, v⟩ => ⟨a, ans, c, e, r, False.elim, fun i A q d h => ⟨(v i A q d h).1, False.elim⟩⟩⟩
theorem Made.solverAt (tl : Tools) {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits c w k} (m₀ : ℕ)
    (h : Made L o o' data fits c w k True) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) (hk : 2 ≤ k)
    (few : c (k + 1) < (m₀ + 1) * (k + 1)) : SolverAt m₀ L o o' F data fits k w := by
  obtain ⟨ans, Inv, r, s, f, a⟩ := h
  subst hc
  refine ⟨hF, ans, c, rfl, r, fun t x hx => weigh_once (r.weigh t x _ hx) few,
    fun i A q d n => ⟨fun N hA hN => ?_, fun code u v hA => ?_⟩⟩
  · rw [hF]; exact ((tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.2 fits Inv w N i f s).2 A q d n hA hN
  obtain ⟨side, i', b⟩ := a trivial _ code
  have inj : ∀ y, Reached o ans y → Injective (codes (fun y => code (R' y)) side y) := fun
    | .inl y, hy => v (.inl y) hy
    | .inr z, hz => i' u z (v (.inr z) hz)
  have mk : ∀ y, Reached o ans y → Sum.elim o' (fun _ => true) y = true := fun y ⟨t, x, hx, e⟩ =>
    ends_called (b t x hx) fun g => e (Law.calls_map.1 g)
  have m : (A.wrap (L.wrap fits ans data i)).Meets (fun _ => false)
      (Ends (decide <| Reached o ans ·) (codes (fun y => code (R' y)) side) · (c 1)) q d 0 :=
    Quantum.wrap_meets (L.wrap fits ans data i) hA fun g t ⟨x, hx, e⟩ => by
      have : Prod.fst <$> g.serve L.host t = code (R x) <$> ans (data t) x := by
        subst e
        show Prod.fst <$> (L.host x t).bind _ = _
        rw [r.host t x hx]; exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
      exact this ▸ ends_on (b (data t) x hx) fun y e => decide_eq_true ⟨data t, x, hx, fun g => e (Law.calls_map.2 g)⟩
  obtain ⟨B, e, h1, h2, h3, h4⟩ := unrollLast _ _ _ _ _ _ _ _ q d 0 _ hk (fun y hy => inj y (of_decide_eq_true hy)) m.1 m.2
  have still {σ : Type} (host : ∀ y, σ → PMF (Two R' L.V y × σ)) (t) (p : Quantum.Still (Sum.elim o' fun _ => true) host) :=
    h4 () σ host t fun y z hy => p y z (mk y (of_decide_eq_true hy))
  refine ⟨B, e, side, fun y hy => ⟨mk y hy, inj y hy⟩, ⟨h1, h2⟩, h3 (), fun N hN => ((h3 ()).calls_iff _).2 ?_, fun _ => still,
    fun ν K => lazy_of_fixed tl.tables ν fun g => ?_⟩
  · refine (congrArg (Law.Calls _ · _) ((Quantum.skel_after _ _).trans (congrArg (Prog.bind (L.first i))
      (funext fun y => Quantum.skel_served L.host L.last (A.tree y.1) y.2)))).mpr ?_
    refine Law.calls_bind.2 ((((tl.owns _ _ _ _ _ _ _ _ L o _ _ N hN).1 Inv w s i).add _).imp fun y j ⟨l, p, e⟩ => e ▸ ?_)
    exact mine_calls (fun x t hx => ⟨_, r.host t x hx, (Pass.weigh_plain (r.weigh _ x 1 hx)).calls⟩) p (hA.2 y.1).skel
  · exact (fixed_bind ..).trans (.trans (congrArg (PMF.bind · _) ((Quantum.fixed_eq_lawWith g _).trans (.trans
      (congrArg (PMF.map _) (still _ _ fun y _ _ => ⟨g y, rfl⟩)) (Quantum.fixed_eq_lawWith g _).symm))) (fixed_bind ..).symm)
theorem Made.adding {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {fits c w j ans} (h : Made L o o' data fits c w j False)
    (r : L.Reads o o' data ans c) (a : Added o o' ans j) : Made L o o' data fits c w j True :=
  let ⟨_, Inv, _, s, f, _⟩ := h; ⟨ans, Inv, r, s, f, fun _ => a⟩
theorem ends_renamed {Y G : Type} [AddCommGroup G] {U : Y → Type} {m : Y → Bool} {enc : ∀ y, U y → G} {e : Out → G}
    {f : Bytes → Prog Y U Out} (hf : ∀ y, ∃ (z : Y) (g : U z → Out), f y = .ask z (fun r => .ret (g r)) ∧ m z ∧ ∀ r, e (g r) = enc z r) (tr y : Bytes)
    {j : ℕ} (hj : 2 ≤ j) : Ends m enc (e <$> (renamed tr y).via f) j := by
  have one (y) (n) (hn : 1 ≤ n) : Ends m enc (e <$> (f y >>= Prog.ret)) n := by
    obtain ⟨z, g, a, b, c⟩ := hf y
    rw [a]; refine ⟨b, ?_⟩
    split_ifs
    exacts [⟨0, fun r => congrArg Prog.ret ((c r).trans (zero_add _).symm)⟩, ⟨by omega, fun _ => trivial⟩]
  unfold renamed; split_ifs
  · obtain ⟨z, g, a, b, -⟩ := hf (tr ++ format [] (y.take 64))
    change Ends m enc (e <$> (f _ >>= fun o => f (take 64 o ++ y.drop 64) >>= Prog.ret)) j
    rw [a]; refine ⟨b, ?_⟩
    rw [if_neg (by omega)]; exact ⟨by omega, fun r => one _ _ (by omega)⟩
  · exact one y j (by omega)
theorem added_over {Z₁ : Type} {V₁ : Z₁ → Type} {o' : Q' → Bool} {ans : T → Bytes → Prog (Q' ⊕ Z₁) (Two R' V₁) Out}
    (hf : ∀ t y, ∃ (z : _) (g : Two R' (Two Nothing V₁) z → Out), (readsBoth (V₀ := Nothing) ans t (.inl y) >>= Prog.ret) = .ask z (fun r => .ret (g r)) ∧
      Sum.elim o' (fun _ => true) z = true ∧ ∀ (G : Type) (code : (β : Type) → β → G) r,
        code Out (g r) = codes (fun y => code (R' y)) (fun z => code (Two Nothing V₁ z)) z r) {j : ℕ} (hj : 2 ≤ j) :
    Added (fun _ => true) o' (fun (t : Bytes × T) x => (up (renamed t.1 x)).via (readsBoth ans t.2)) j := fun G _ code =>
  ⟨fun z => code _, fun _ _ h => h, fun t x _ => by
    beta_reduce; rw [up, End.via_via]
    exact ends_renamed (fun y => let ⟨z, g, a, b, c⟩ := hf t.2 y; ⟨z, g, a, b, c G code⟩) t.1 x hj⟩
theorem steps_digest (c : Bytes ⊕ Empty → Bool) {w : ℕ} (b : ∀ y, (c (.inl y)).toNat ≤ w) :
    renamer.Steps (fun _ => true) c (List.length · ≤ 64) w :=
  ⟨fun _ => ⟨b _, fun _ => List.length_take_le ..⟩, fun _ _ h => (h rfl).elim, fun _ _ _ => trivial⟩
theorem leads_digest (j : ℕ) : Leads renamer (fun _ => true) (fun _ => true) id (List.length · ≤ 64) (2 * ·) 1 0 j False :=
  ⟨_, _, reads_renamer, steps_digest _ fun _ => le_rfl, steps_digest _ fun _ => le_rfl, fun _ h => h, False.elim⟩
variable {j : ℕ}
theorem adds_renamer (hj : 2 ≤ j) : Made renamer (fun _ => true) (fun _ => true) id (List.length · ≤ 64) (2 * ·) 1 j True :=
  (leads_digest j).made.adding reads_renamer fun _ _ code => ⟨fun z => z.elim, fun _ z => z.elim, fun t x _ =>
    ends_renamed (U := Two Hash Nothing) (e := code Out) (f := fun y => call (Sum.inl y))
      (fun y => ⟨Sum.inl y, id, rfl, rfl, fun _ => rfl⟩) t x hj⟩
theorem adds_fill (hj : 2 ≤ j) : Made (renamer.comp filling) (fun _ => true) (fun _ => true) (fun s => (s.1, ())) (·.1.length ≤ 64)
    (fun k => 2 * id k) 5 j True :=
  ((Made.comp tools lasts (by omega) (leads_digest j) (leads_filling j).made).mono (by simp) fun _ d => d.1).adding
    ((tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads_renamer).2.1 _ _ _ _ _ _ _ _ _ _ reads_filling)
    (added_over (fun _ y => ⟨.inl y, id, rfl, rfl, fun _ _ _ => rfl⟩) hj)
theorem adds_judge (hj : 2 ≤ j) : Made (renamer.comp (judging id)) (fun _ => true) (fun _ => false) (fun s => (s.1, ()))
    (·.1.length ≤ 64) (fun _ => 2 * 1) 5 j True :=
  ((Made.comp tools lasts (by omega) (leads_digest j) (made_judging id j)).mono (by simp) fun _ d => d.1).adding
    ((tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads_renamer).2.1 _ _ _ _ _ _ _ _ _ _ (reads_judging id))
    (added_over (fun _ y => ⟨.inr (.inr y), id, rfl, rfl, fun _ _ _ => rfl⟩) hj)
theorem adds_hide (hj : 2 ≤ j) : Made (renamer.comp (filling.comp (judging shownHigh))) (fun _ => true) (fun _ => false)
    (fun s => (s.1, (), ())) (·.1.length ≤ 64) (fun _ => 2 * id 1) 5 j True :=
  ((Made.comp tools lasts (by omega) (leads_digest j) (.comp tools lasts (by omega) (leads_filling j)
    (made_judging shownHigh j))).mono (by simp) fun _ d => d.1).adding
    ((tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads_renamer).2.1 _ _ _ _ _ _ _ _ _ _
      ((tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads_filling).2.1 _ _ _ _ _ _ _ _ _ _ (reads_judging shownHigh)))
    (added_over (fun _ y => ⟨.inr (.inr (.inr y)), id, rfl, rfl, fun _ _ _ => rfl⟩) hj)
theorem adds_mu (F : Core.Frame) (hj : 2 ≤ j) : Leads (Core.toMu F) Core.Call.isOra (fun _ => true) (fun s => (s.g, s.set))
    (Written F.na) id (16 * (F.tries + 1)) 0 j True :=
  ⟨_, _, Core.reads_mu F, (show (Sum.elim (fun _ => true) fun _ => true) = fun _ : Bytes ⊕ Empty => true from
    funext fun | .inl _ | .inr _ => rfl) ▸ Core.steps_mu F, steps_none quiet (Core.steps_mu F),
    fun _ h => one_mul F.na ▸ written h, fun _ => ⟨((Core.coded j (by omega)).2 F.t).2, fun y _ => ⟨.f y, rfl, rfl⟩⟩⟩
theorem endFlat : EndFlat := ⟨fun _ z => z.elim, fun z => z.elim, fun z => z.elim, fun _ _ => ⟨inferInstanceAs (Fintype Out), inferInstanceAs (Nonempty Out), rfl⟩⟩
end Rime.Mldsa87.MaskedForm.Bound
