import Sylvanite.Proof.Math.Passwords.Crowd.Cast
import Sylvanite.Proof.Math.Passwords.InstRom
/-! The lazy parties stand in for those of the specification. -/
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk
open Sylvanite.Comp hiding pure
variable {Leak : Type} {M : Model Bytes H} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

theorem affords_of {Leak₀} {S : Scheme Bytes H Leak₀} {X a b c d e v} (f : Leak₀ → Leak) (hard) (c' : S.Costs X a b c d e v) :
    Affords (S.mapLeak f) hard (fun _ => 1) { block := 1, gen := a, load := b, start := c, eval := d, fin := e } := by
  intro q l
  rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _)
  case block => exact (Cost.ask _).map _
  case rand => exact (Cost.coin ..).map _
  case hard | corrupt => exact .pure ..
  case gen =>
    exact (Cost.bind (n := 0) (Cost.coin ..) fun _ => ((c'.keyGen _).map _).bind (m := 0) fun _ => .pure ..).mono
      (by simp [Price.of])
  case evaluate => exact ((c'.blindEval ..).map _).map _
  case validate => exact ((c'.validate ..).map _).map _
  case blind => exact ((c'.blind ..).map _).map _
  case finalize => exact ((c'.finalize ..).map _).map _

theorem steady_of {Leak₀} {S : Scheme Bytes H Leak₀} (f : Leak₀ → Leak) (h : ∀ O, S.KeyLaws O) : Steady (S.mapLeak f) :=
  fun O pk r => let ⟨_, e⟩ := (h O).load.validate pk (some r)
    ⟨_, (eval_map ..).trans ((congrArg _ e).trans (PMF.pure_map ..))⟩

theorem stand_lazy (s : Std T) (f : ℕ → Leak) (hard) {ok} (p : M.Pointwise ok) :
    Stand ((lazyScheme T).mapLeak f) hard fun g => g.play (M := M) (specOf T f) hard where
  play l A := play_lazy s f p hard l A
  point := ⟨_, p⟩
  steady := steady_of f fun O => (s.setting.laws O).key
  affords := affords_of f hard s.setting.costs

end Sylvanite.Pw
