import Selection.Proof.Compose.Swap
import Selection.Proof.Compose.Transfer
import Selection.Proof.Threshold.Main
import Selection.Proof.Threshold.Callers
import Selection.Proof.Single.Main
/-! The statements of `Spec/Composition.lean`. -/
namespace Selection.Protocol
open Faest Selection.Thr
open Faest.Prog hiding pure bind

theorem deployed_le {G : Protocol} (hG : G.Valid) (hc : G.corrupt.length < G.t) {B : Box} (hB : B.Fits G) (rule F f)
    {A : G.BoxForger B} {q : Nat} (hA : ∀ pk sh, (A pk sh).AtMost BoxCall.isCheck q) :
    G.S.probWith F (G.deployed B rule f A) ≤
      G.S.probWith F (G.game f (G.behind rule (G.ofBox B A))) + ((B.degree * q : Nat) : Rat) / 2 ^ G.S.lam := by
  have h := keyCheckSound G hG hc B hB F f (fun pk sh => do pure (← (A pk sh).simulate (G.boxCallers B rule pk) []).1) q
    (fun pk sh => (boxCallers_checks B rule pk (hA pk sh) []).map _) G.forged
  rwa [ofBox_behind, (rulesGiveSingleUse G hG hc rule F f _).2] at h

theorem deployedUnforgeable : DeployedUnforgeable := fun G hG hc B hB rule F f A q q₂ hA => by
  have a := deployed_le hG hc hB rule F f fun pk sh => (hA pk sh).1
  have b := unforgeable G hG hc F f (G.behind rule (G.ofBox B A)) q₂ fun pk =>
    behind_count rule pk (fun _ => rfl) ((wrapperCalls G).1 B A _ _ (fun pk sh => (hA pk sh).2) pk)
  rw [Rat.natCast_add]
  grind

theorem deployedIsWon : DeployedIsWon := fun G hG ht B victims nd len hv rule F f msg => by
  have pass {α} (pk) (p : Prog G.S.All α) (s) : (p.lift (S := G.S.All) fun q => ask (S := G.BoxApi B) (.fn q)).simulate
      (G.boxCallers B rule pk) s = (p.lift (S := G.S.All) fun q => ask (S := G.BoxApi B) (.fn q)).bind fun x => .pure (x, s) :=
    simulate_forward' (fun _ => rfl) p
  have fwd {α} (pk w a) (p : Prog G.S.All α) (s) : (p.lift (S := G.S.All) fun q => ask (S := G.BoxApi B) (.fn q)).simulate
      (G.boxOracles B pk w a) s = (G.call p).bind fun x => .pure (x, s) :=
    simulate_forward' (fun _ => rfl) p
  rw [← Sanity.thiefWins G hG ht B victims nd len hv F f msg]
  simp only [probWith_eq, deployed, boxGame, Sanity.thief, bind_eq, ex_bind, ex_withPrf, boxPlay, pure_eq, X_bind, X_pure,
    X_call F (passes_real f), simulate_bind, simulate_pure, pass, fwd, wins, ex_pure, singleUse, List.all_nil, Bool.and_true]

theorem unforgeableROM : UnforgeableROM := fun G hG hc o f sim p hp A q hA => by
  have a := Transfer.transfer (f := o) [(1, G.withRandom (G.experiment A)), (-1, G.S.preGame (G.reduction A)),
    (-1, G.crGame (G.collisionFinder A))] (ε := (q.round2 : Rat) / 2 ^ G.S.lam) fun F => by
      have := random_bound hG hc F fun pk => (hA pk).2.2.2.2
      simp only [lsum_cons, lsum_nil]
      grind
  have pre (pk) := ((reductionCalls G (fun _ => false) A { q with fn := 0 } ⟨0, 0, 0, 0, 0, 0, 0⟩
    (fun pk => ⟨Count.congr (atMost_false _ _) fun q => by cases q <;> rfl, (hA pk).2⟩)
    ⟨atMost_false _ _, fun _ _ _ => atMost_false _ _, fun _ => atMost_false _ _, fun _ _ => atMost_false _ _,
      fun _ _ _ => atMost_false _ _, fun _ _ _ _ _ => atMost_false _ _, fun _ _ _ => atMost_false _ _⟩).1 pk).1
  have b := Single.preFromKeyOnlyKinds G.S o sim p hp (G.reduction A) _ _ fun pk => ⟨reductionHashCalls G A q hA pk, pre pk⟩
  simp only [lsum_cons, lsum_nil] at a
  simp only [boundROM, game]
  grind

theorem bounded_behind {G : Protocol} {B} (rule) {A : G.BoxForger B} {checks q} (hA : BoxBounded A checks q) :
    Bounded Scheme.Query.isHash (G.behind rule (G.ofBox B A)) q := by
  have keep (r : Call G → Bool) (n) (hr : ∀ q, r (.fn (.other q)) = false)
      (h : ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo r) n) (pk) : (G.behind rule (G.ofBox B A) pk).AtMost r n :=
    behind_count rule pk hr ((wrapperCalls G).1 B A _ _ h pk)
  exact fun pk =>
    ⟨keep _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.1) pk, keep _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.1) pk,
      keep _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.2.1) pk, keep _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.2.2.1) pk,
      keep _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.2.2.2) pk⟩

theorem deployedROM : DeployedROM := fun G hG hc B hB rule o f sim p hp A checks q hA => by
  have a := Transfer.transfer (f := o) [(1, G.deployed B rule f A), (-1, G.game f (G.behind rule (G.ofBox B A)))]
    (ε := ((B.degree * checks : Nat) : Rat) / 2 ^ G.S.lam) fun F => by
      have := deployed_le hG hc hB rule F f fun pk sh => (hA pk sh).1
      simp only [lsum_cons, lsum_nil]
      grind
  have b := unforgeableROM G hG hc o f sim p hp (G.behind rule (G.ofBox B A)) q (bounded_behind rule hA)
  simp only [lsum_cons, lsum_nil] at a
  grind

/-- With one algorithm for presignatures, the sessions can be given as a list. -/
theorem ask_eq_list {G : Protocol} (h : G.S.preOwner = G.S.pre) {B} (rule o sim) {A : G.BoxForger B} {checks q}
    (hA : BoxBounded A checks q) :
    G.S.advAsk o G.S.preBy sim (q.presign + q.sign) (G.S.asker sim (G.reduction (G.behind rule (G.ofBox B A)))) =
      G.S.advZk o sim (q.presign + q.sign) (G.S.distinguisher sim (G.reduction (G.behind rule (G.ofBox B A)))) := by
  exact (Single.askerOnList G.S sim _).2 o _ h fun pk => ((reductionCalls G _ _ _ _ (Bounded.none (bounded_behind rule hA)) hold_none).1 pk).1

theorem deployedROM_list (G : Protocol) (h : G.S.preOwner = G.S.pre) (hG : G.Valid) (hc : G.corrupt.length < G.t) (B : Box)
    (hB : B.Fits G) (rule o f sim p) (hp : G.S.Unpredictable o sim p) (A : G.BoxForger B) (checks q)
    (hA : BoxBounded A checks q) : let A' := G.behind rule (G.ofBox B A)
    G.S.probROM o (G.deployed B rule f A) ≤ G.S.probROM o (G.S.nmaGame (G.S.nmaForger sim (G.reduction A'))) +
      G.S.advZk o sim (q.presign + q.sign) (G.S.distinguisher sim (G.reduction A')) +
      G.S.guessTerm (q.fn + (G.S.d + G.S.c) * (q.presign + q.sign)) (q.presign + q.sign) p +
      G.S.probROM o (G.crGame (G.collisionFinder A')) +
      (G.S.probROM o (G.withPrf f (G.experiment A')) - G.S.probROM o (G.withRandom (G.experiment A'))) +
      (q.round2 : Rat) / 2 ^ G.S.lam + ((B.degree * checks : Nat) : Rat) / 2 ^ G.S.lam := by
  dsimp only
  rw [← ask_eq_list h rule o sim hA]
  exact deployedROM G hG hc B hB rule o f sim p hp A checks q hA

end Selection.Protocol
