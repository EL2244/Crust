import SpongeKem.Top
import SpongeKem.TimePoint
import SpongeJoin.TimeTop
/-! Security over five oracles, with the clock. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX E2E.AC Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
open Perm (SpreadAt advOpenAt meet)
open E2E.Fig

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {C : Clock}
theorem padT_mix {α β : Type} (E τ j) (A : AdvA (Timed XQ) α) (f : α → Shade → β) :
    padTA code room C W A f (mixJ τ j) E = padTA code room C W A f τ E := by
  have e : redTA code room C E (mixJ τ j) = redTA code room C E τ := by
    funext x c; unfold redTA redTC redC redF; rw [red_mix, askR_mix]
  unfold padTA; rw [e]
theorem innerT_within (O : Tbl) (D : E2E.RO.Clock) {B : CAdvA K Out} {h r u a : Nat} (w : CWithinA B h r u a) :
    WithinA (fun E => convA O (clockedA D (fun E => routedT O (B E)) E)) (h + 2 * u + 2) r u a := fun E =>
  cAdvA_within (κ := real) (tabled O) (fun _ => (hopTimed K D _ _ _ _ _ _ fun E => routedT_within O (fun _ => w E) E).2 E) E
attribute [local irreducible] AG.koAll2 rprogA convA routedT padTA clockedA timedA AG.simP tblLaw envLaw kemProgA
theorem secureT_of (hR : ∀ _ : Kit, ∃ Rep, Refines code room Rep ∧ Blind Rep) {m q ν : Nat} {z : Size} {γ ε : Rat}
    (hm : Stays W m) (hγ : SpreadAt γ ε) (hq : q ≤ 2 ^ 252) (hz : z.q ≤ q) (hn : z.n ≤ 2 ^ 59) (hT : 0 < C.per)
    (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (A : AdvA (Timed XQ) Forgery) (h0 : A.Budget (costT Cmd.isXof 0) q)
    (hh : A.Budget (costT isHead 0) z.q) (h1 : A.Budget (costT Cmd.isCall 1) z.n) (h2 : A.Budget (costT Cmd.isMake 0) z.k)
    (h3 : A.Budget (costT Cmd.isKeyRun 0) z.r) (h4 : A.Budget (costT Cmd.isKeygen 0) z.g) (h5 : A.Budget (costT Cmd.isFirst 0) z.u) :
    let few := z.q + 2 ^ 34 * (z.n + 1); let all := q + 2 ^ 34 * (z.n + 1); let R := reduceT code room m W C A z
    chance (stepTA (codeMachine code) C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A ≤
      21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds few z.n) +
        checks z ν + advOpenAt z.k z.r R.kem + deltaA γ all z.n (z.k * z.r) + meet z.k few + ε) ∧
    (∀ sb M t, (R.solve sb M t).Budget (fun _ => 1) few) ∧ ∀ O, (R.kem O).Budget OQ.isUse (2 ^ 9 * z.n) ∧ (R.kem O).Budget OQ.isTest all := by
  have hC := cost_of hR
  have fit := fun d => (hW d).1
  have w := fun O => padT_within (room := room) (W := W) C A hC (fun o x => forgery o x.s) O h0 hh h1
  have w' := fun O => innerT_within O C.model (w O)
  have t := model_leT C.model (cap := z.cap) (c := ⟨z.n, z.k, z.r⟩) hT ⟨hm.1, stays_setup fit hm.2⟩ (by dsimp only; omega) hγ
    (gamePA (overT C) code W {} · · A (judge (·.2.1.flag) (okT code C) Orc.strict)) _ (fun E τ j => padT_mix E τ j A _) w
    fun E τ Ω hE hτ => (hR (kit (kor τ Ω))).elim fun _ x =>
      @game_underT code room _ W C A (kit (kor τ Ω)) x.1 x.2 E τ Ω hE ⟨hτ, rfl⟩ fit z h1 h2 h3 h4 h5
  have b := fun O => (AG.hopsA (mlkemAt O)).refB codec (setupOf W) (z.per m).cap z.n z.k z.r false _ _ _ _ _ _ (w' O)
  obtain ⟨x, e, s, y⟩ := AG.lower AG.hopsL End.one_ok (sets_wide (setsOf hW) (z.per m).cap) (z.per m).cap
    (A := fun E => .coin (tblLaw padLaw E) fun O => AG.simP (mlkemAt O) codec (setupOf W) (z.per m).cap z.n z.k z.r false
      (fun E => convA O (clockedA C.model (fun E => routedT O (padTA code room C W A (fun o x => forgery o x.s) O E)) E)) E)
    fun E => ⟨fun O _ => (b O E).1, fun O _ => (b O E).2⟩
  simp only [succ3, prog3N_one] at y
  rw [checks_eq] at s
  refine ⟨arT (to_ptT C A hC fit h0 h1) (factor_le (by omega)) (mean_nn _) (bytes_nn ..) t
    (arC Rat.natCast_nonneg (AG.tail holds1025 tier62 (show 8 * z.n ≤ _ by omega) (by omega) _ x e s y) (seeds3_le (by omega))
      (le_of_eq' (Rat.add_zero _).symm))
    (arA (Rat.le_trans (Rat.add_le_add_left.2 (byteLoss_le (by omega) (by omega))) (smallA_le hγ.1 (by omega)))) (meets_le _ (by omega)),
    fun sb M v => ((AG.asks2 a1025 _ _ x (Nat.le_refl _)).2.1 sb M v).mono (by omega), fun O => ?_⟩
  have H := AG.hopsU (mlkemAt O)
  have n := fun E => H.count (setupOf W) z.cap z.n false (fun _ _ => False) _
    (fun E => stopA (convA O (clockedA C.model (fun E => routedT O (padTA code room C W A (fun o x => forgery o x.s) O E)) E)))
    (fun _ _ _ _ => .ret false) E _ _ (fun _ _ _ _ => trivial) (AG.stopA_bud (w' O E).2.1) (AG.stopA_bud (w' O E).2.2.1)
  simp only [← AG.map_false] at n
  exact ⟨((H.bud codec (.coin envLaw _) _).2.2 fun E _ => (n (envOf O E)).2.2.2).mono (by omega),
    ((H.bud codec (.coin envLaw _) _).1 fun E _ => (n (envOf O E)).2.1).2.2.mono (by omega)⟩
end Threshold.Moulin.Ora
