import Common.Hops.Proof.ExpandA.Hide
import Common.Hops.Proof.ExpandA.SwapBase
import Refine.MoulinMajorityFull.Proof.ClaimCombinedWhole
/-! # From the transfer to the bound at level 0

combinedOnCode_ofCombined gives CombinedOnCode from a bound of the form that transfer_besideCombined
(Proof.ClaimFedCombined) gives: the chance on code is at most that of the layer of approvals over the combined game,
for the relay's attacker, plus the stops. That chance is at most the whole game's, since its coordinator never starts
and its log of calls only adds to the verdict. Proof.ClaimCombinedWhole bounds the whole game. -/
open Common.ExpandA.Short Common.Hop MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Common (Gains)
variable {G : Setup}

/-- The relay's last step for the whole game: the aim that finCombined gives, with no account of a coordinator and no rare
answer. -/
def finEnd (o : Named G) (s : St G) : Dn G (End G) := (fun a => (a, none, false)) <$> finCombined o s
/-- The user's test on the named output, as the whole game makes it. -/
def outEnd (o : End G) : D G (Bool × Win) := OnBytes.tested o.1
theorem coordinator_links : links (coordinator (G := G) 0) = [] := by rfl
theorem aside_empty {Q' β : Type} {R' : Q' → Type} (ν : (z : Empty) → PMF (Nothing z))
    (p : Prog (Q' ⊕ Empty) (Two R' Nothing) β) : aside ν p = p.via (strip fun x => .ask x .ret) := by
  rw [← ExpandA.Swap.via_call (aside ν p), aside_via]

theorem serve_bind_ret {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) (g : α → β) (s : σ) :
    (p.bind fun a => .ret (g a)).serve h s = (p.serve h s).bind fun r => .ret (g r.1, r.2) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s).bind _ = ((h x s).bind _).bind _
    rw [Law.bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem aside_bind_ret {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z))
    (p : Prog (Z ⊕ Z') (Two V V') α) (g : α → β) :
    aside ν' (p.bind fun a => .ret (g a)) = (aside ν' p).bind fun a => .ret (g a) := by
  unfold aside
  rw [serve_bind_ret]
  show Prog.bind _ _ = Prog.bind (Prog.bind _ _) _
  rw [Law.bind_assoc, Law.bind_assoc]
  rfl

theorem run_last_bind {I Q α I' Q' α' β : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (g : α' → β)
    (A : I → Prog Q R α) (i : I') :
    (⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, fun a s => (L.last a s).bind fun b => .ret (g b)⟩ : Layer I R α I' R' β).run A i =
      (L.run A i).bind fun b => .ret (g b) := by
  unfold Layer.run
  rw [← aside_bind_ret]
  congr 1
  show Prog.bind _ _ = Prog.bind (Prog.bind _ _) _
  rw [Law.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  show Prog.bind _ _ = Prog.bind (Prog.bind _ _) _
  rw [Law.bind_assoc]

theorem run_finEnd (k : Kit G) (N : ℕ) (A : Attacker G (Named G)) (pk : Party G → Bytes) :
    (relay k N (finEnd (G := G))).run A pk = ((relay k N (finCombined (G := G))).run A pk).bind fun a => .ret (a, none, false) :=
  run_last_bind (relay k N (finCombined (G := G))) (fun a => (a, none, false)) A pk

def liftPlay {α : Type} (Y : Prog (Call G) (Reply (G := G)) α) : Prog (Play G) Play.Reply α :=
  Y.via fun x => .ask (.inl x) .ret

theorem noAct_run {α : Type} (X : (Party G → Bytes) → Prog (Call G) (Reply (G := G)) α) (pk : Party G → Bytes) :
    (noAct (G := G) α).run X pk = liftPlay (X pk) := by
  unfold Layer.run
  simp only [noAct]
  rw [aside_empty]
  show Prog.via _ (Prog.bind (Prog.serve _ (X pk) ()) fun r => Prog.ret r.1) = liftPlay (X pk)
  generalize X pk = Y
  induction Y with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)

theorem after_odd (k : Kit G) (s : Log G) (x : Call G) (y : Reply x) : (s.after k x y).odd = s.odd := by
  unfold Log.after; split <;> rfl

theorem passed_nil (k : Kit G) (x : Call G) (s : Log G) :
    OnBytes.passed k [] x s = .ask x fun y => .ret (y, s.after k x y) := by
  rcases x with w | x
  · rfl
  · cases x <;> simp [OnBytes.passed, ByteBlame.Holds]

theorem meet_lift (k : Kit G) {α : Type} (Y : Prog (Call G) (Reply (G := G)) α) (s : Log G) :
    meet k (liftPlay Y) (coordinator 0) s = Y.bind fun a => .ret (a, none, s.odd) := by
  induction Y generalizing s with
  | ret a => rfl
  | draw q g ih => exact congrArg _ (funext fun b => ih b s)
  | ask x g ih =>
    show meet k (.ask (.inl x) fun r => liftPlay (g r)) (coordinator 0) s = _
    rw [meet_call, coordinator_links, passed_nil]
    show Prog.ask x (fun y => meet k (liftPlay (g y)) (coordinator 0) (s.after k x y)) = _
    exact congrArg _ (funext fun y => by rw [ih y, after_odd])

theorem met_adversary (k : Kit G) (N : ℕ) (A : Attacker G (Named G)) (pk : Party G → Bytes) :
    met k 0 (adversary k N A) pk = ((relay k N (finCombined (G := G))).run A pk).bind fun a => .ret (a, none, false) := by
  show meet k (adversary k N A pk) (coordinator 0) {} = _
  rw [adversary, noAct_run, meet_lift]

theorem bind_ret' {Q α : Type} {R : Q → Type} (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem map_true_mono {β : Type} (μ : PMF β) {f g : β → Bool} (h : ∀ b, f b = true → g b = true) :
    μ.map f true ≤ μ.map g true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hf : f b = true
  · simp [hf, h b hf]
  · simp [hf]

theorem odds_bind_mono {β : Type} (p : Prog Empty Nothing β) {f g : β → Bool} (h : ∀ b, f b = true → g b = true) :
    Common.odds (p.bind fun b => .ret (f b)) ≤ Common.odds (p.bind fun b => .ret (g b)) := by
  unfold Common.odds
  rw [fixed_bind', fixed_bind']
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e (k : β → Bool) : ((fixed (fun _ => ()) p).bind fun a => fixed (fun _ => ()) (Prog.ret (k a) : Prog Empty Nothing Bool)) =
      (fixed (fun _ => ()) p).map k := by
    rw [PMF.map]; rfl
  rw [e, e]
  exact map_true_mono _ h

theorem chance_raise {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (r : α → Γ.σ → Bool → Bool)
    (hr : ∀ a s b, b = true → r a s b = true) (A : I → Prog Q R α) :
    Γ.chance A ≤ Game.chance (⟨Γ.σ, Γ.Z, Γ.V, Γ.ν, Γ.first, Γ.host, fun a s => (Γ.last a s).bind fun b => .ret (r a s b)⟩ : Game I R α) A := by
  unfold Game.chance Layer.run
  let P2 := (Γ.first ()).bind fun y => ((A y.1).serve Γ.host y.2).bind fun z =>
    (Γ.last z.1 z.2).bind fun b => (.ret (b, r z.1 z.2 b) : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) (Bool × Bool))
  have e1 : ((Γ.first ()).bind fun y => ((A y.1).serve Γ.host y.2).bind fun z => Γ.last z.1 z.2) =
      P2.bind fun p => .ret p.1 := by
    simp only [P2, Law.bind_assoc]
    refine congrArg _ (funext fun y => congrArg _ (funext fun z => ?_))
    conv_lhs => rw [← bind_ret' (Γ.last z.1 z.2)]
    rfl
  have e2 : ((Γ.first ()).bind fun y => ((A y.1).serve Γ.host y.2).bind fun z =>
      (Γ.last z.1 z.2).bind fun b => .ret (r z.1 z.2 b)) = P2.bind fun p => .ret (p.1 || p.2) := by
    simp only [P2, Law.bind_assoc]
    refine congrArg _ (funext fun y => congrArg _ (funext fun z => congrArg _ (funext fun b => ?_)))
    show Prog.ret (r z.1 z.2 b) = Prog.ret (b || r z.1 z.2 b)
    cases b
    · rfl
    · rw [hr _ _ _ rfl]; rfl
  show Common.odds (aside Γ.ν (Prog.bind (Γ.first ()) fun y => Prog.bind (Prog.serve Γ.host (A y.1) y.2) fun z => Γ.last z.1 z.2)) ≤
    Common.odds (aside Γ.ν (Prog.bind (Γ.first ()) fun y => Prog.bind (Prog.serve Γ.host (A y.1) y.2) fun z =>
      Prog.bind (Γ.last z.1 z.2) fun b => Prog.ret (r z.1 z.2 b)))
  rw [e1, e2, aside_bind_ret, aside_bind_ret]
  exact odds_bind_mono _ fun p h => by simp [h]

theorem logged_ge {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (o : Q → Bool) (watch : Γ.Z → Bool)
    (E : Seen Γ.V → Prop) (A : I → Prog Q R α) :
    Γ.chance A ≤ Game.chance (Γ.logged o watch fun b _ l => b ∨ E l) A := by
  rw [← Rule.logged_same Γ o watch A tools.plays tools.fixes,
    Rule.chance_logged Γ o watch A tools.fixes (fun b _ => b),
    Rule.chance_logged Γ o watch A tools.fixes (fun b l => b ∨ E l)]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e (F : Bool × Seen Γ.V → Bool) : lazy Γ.ν ((Rule.theLog Γ o watch A).bind fun r => .ret (F r))
      (fun _ => none) = (lazy Γ.ν (Rule.theLog Γ o watch A) fun _ => none).map F := lazy_map _ _ _
  refine le_trans (le_of_eq (DFunLike.congr_fun (e fun r => @decide (r.1 = true) (Classical.propDecidable _)) true))
    (le_trans (map_true_mono _ ?_) (le_of_eq (DFunLike.congr_fun (e fun r => @decide (r.1 = true ∨ E r.2) (Classical.propDecidable _)) true).symm))
  intro r h; simp_all

theorem gate_one_le_whole (k : Kit G) (X : (Party G → Bytes) → Prog (Call G) (Reply (G := G)) (End G)) :
    Game.chance ((approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) X ≤ (OnBytes.whole k 0).chance X := by
  let Γ1 : Game (Party G → Bytes) (Reply (G := G)) (End G) :=
    (approvalLayer k fun o => OnBytes.tested o.1).comp (OnBytes.game k 0)
  simp only [OnBytes.whole]
  refine le_trans ?_ (logged_ge _ isOra (fun _ => true) _ X)
  exact chance_raise Γ1 (fun o _ b => o.2.2 || b) (fun a s b h => by simp [h]) X

theorem gate_one_le_whole_adversary (k : Kit G) (N : ℕ) (A : Attacker G (Named G)) :
    Game.chance ((approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N (finEnd (G := G))).run A) ≤
      (OnBytes.whole k 0).chance (met k 0 (adversary k N A)) := by
  have e : met k 0 (adversary k N A) = (relay k N (finEnd (G := G))).run A :=
    funext fun pk => (met_adversary k N A pk).trans (run_finEnd k N A pk).symm
  rw [e]
  exact gate_one_le_whole k _

theorem combinedOnCode_ofCombined {N : ℕ} {P : (G : Setup) → Program G}
    (hT : ∀ (G : Setup) (k : Kit G), k.Ok → k.Takes → ∀ r (A : Attacker G (Named G)) (v : Gains) M, Reach k M →
      v.Bounds Move.isOra A → Common.Sends Move.isOra A M →
      chance k N (P G) r (fun g o w => Lost k g o w) A ≤
        Game.chance ((approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N (finEnd (G := G))).run A) +
          (stops v M + clashes k)) : CombinedOnCode N P := by
  intro G k M ok tk caps reach r
  refine ⟨fun A q d h hA hq hd hh hs Y Z hZ hY => ?_, fun A h hA hh hs Y Z hZ hY => ?_⟩
  · have t := hT G k ok tk r A.shadow (Mix.mixed q d h) M reach (Mix.claim _ _ _ _ _ A q d h hA) hs
    have w := whole_adversary (N := N) ok caps hA hq hd hh hs hZ hY
    have b := gate_one_le_whole_adversary k N A.shadow
    push_cast at w ⊢
    linarith
  · have t := hT G k ok tk r A (Gains.counted h) M reach ((tools.meets _ _ _ _ _).1 A h hA) hs
    have w := whole_adversary_counted (N := N) ok caps hA hh hs hZ hY
    have b := gate_one_le_whole_adversary k N A
    push_cast at w ⊢
    linarith

end Refine.MoulinMajorityFull
