import Ml87.Nilas.Statement.LeakWhole
import Ml87.Nilas.Proof.LeakMoves
-- A copy of `Nilas.Proof.LeakFamily` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Requests to a run, as one family over the numbers of runs -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat)

/-- A family of requests, one for each number of a run, with one step. -/
def OnRuns {β : Type} (ans : ℕ → List (I.PK × I.SK) → State P I → PMF (β × State P I)) : Prop := ∃ (no : β)
  (act : (Bytes → PMF (Option I.Sig)) → Run I.PK P.b → PMF (β × Run I.PK P.b × List (Vouch × Bytes))),
  (∀ ℓ K g, g.runs ℓ = none → ans ℓ K g = .pure (no, g)) ∧
  (∀ ℓ K g r, g.runs ℓ = some r → r.p ∈ g.corrupt → ans ℓ K g = .pure (no, g)) ∧
  (∀ ℓ K g r, g.runs ℓ = some r → r.p ∉ g.corrupt →
    ans ℓ K g = (act (signs γ K r.p) r).map fun y => (y.1, stepped g ℓ r.p y.2.1 y.2.2)) ∧
  ∀ sg q r, act sg (renumber q r) = (act sg r).map fun y => (y.1, renumber q y.2.1, y.2.2)
theorem onRuns_open (S ds salt sum τ) : OnRuns γ (β := Except Abort Seed) fun ℓ K g => answers γ a K (.open ℓ S ds salt sum τ) g :=
  ⟨.error .state, fun _ r => (fixed γ («open» P S ds salt sum τ r)).map fun y => (y.1, y.2, []),
    fun ℓ K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun ℓ K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun ℓ K g r h c => by simp only [answers, Nilas.host, onRun_live h c, fixed_map, PMF.map_comp]; rfl,
    fun _ q r => by simp only [blind_open S ds salt sum τ q r, fixed_map, PMF.map_comp]; rfl⟩
theorem onRuns_answer (k ops) : OnRuns γ (β := Except Abort (Vec 7 ℤ)) fun ℓ K g => answers γ a K (.answer ℓ k ops) g :=
  ⟨.error .state, fun _ r => (fixed γ (answer P a k ops r)).map fun y => (y.1, y.2, []),
    fun ℓ K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun ℓ K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun ℓ K g r h c => by simp only [answers, Nilas.host, onRun_live h c, fixed_map, PMF.map_comp]; rfl,
    fun _ q r => by simp only [blind_answer a k ops q r, fixed_map, PMF.map_comp]; rfl⟩
theorem onRuns_commit : OnRuns γ (β := Except Abort (Dig × Pad P.b)) fun ℓ K g => answers γ a K (.commit ℓ) g :=
  ⟨.error .state, fun _ r => P.nonce.bind fun y => (unif Seed).bind fun op =>
      (fixed γ (commit P a y op r)).map fun y => (y.1, y.2, []),
    fun ℓ K g h => by
      simp only [answers, Nilas.host, onRun_none h, via_bind, via_sample, via_pure, fixed_seq, fixed_sample, fixed_pure,
        PMF.bind_const],
    fun ℓ K g r h c => by
      simp only [answers, Nilas.host, onRun_corrupt h c, via_bind, via_sample, via_pure, fixed_seq, fixed_sample, fixed_pure,
        PMF.bind_const],
    fun ℓ K g r h c => by
      simp only [answers, Nilas.host, via_bind, via_sample, onRun_live h c, fixed_seq, fixed_sample, fixed_map, PMF.map_bind,
        PMF.map_comp]
      rfl,
    fun _ q r => by simp only [blind_commit a _ _ q r, fixed_map, PMF.map_bind, PMF.map_comp]; rfl⟩
theorem onRuns_finish (ops) : OnRuns γ (β := Except Abort I.Sig) fun ℓ K g => answers γ a K (.finish ℓ ops) g :=
  ⟨.error .state, fun sg r => (fixed γ (finish P a ops r)).bind fun y => match y.1 with
      | .ok m => (sg m).map fun σ => (σ.elim (.error .identity) .ok, y.2, [])
      | .error e => .pure (.error e, y.2, []),
    fun ℓ K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun ℓ K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun ℓ K g r h c => by
      simp only [answers, Nilas.host, via_bind, onRun_live h c, bind_map_left, fixed_seq, PMF.map_bind, h]
      refine congrArg _ (funext fun y => ?_)
      obtain ⟨e | m, r'⟩ := y
      · simp only [via_pure, fixed_pure, PMF.pure_map]
      · simp only [signBy, via_bind, via_call, via_pure, fixed_seq, fixed_pure, PMF.map_comp, signs]
        rfl,
    fun _ q r => by
      simp only [blind_finish a ops q r, fixed_map, PMF.map_bind, PMF.bind_map]
      refine congrArg _ (funext fun y => ?_)
      obtain ⟨e | m, r'⟩ := y
      · simp only [comp, PMF.pure_map]
      · simp only [comp, PMF.map_comp]; rfl⟩
theorem onRuns_reveal (k salt ds sum ctx M) : OnRuns γ (β := Except Abort Seed) fun ℓ K g => answers γ a K (.reveal ℓ k salt ds sum ctx M) g :=
  ⟨.error .state, fun _ r => (fixed γ (reveal P a k salt ds sum ctx M r)).map fun y => (y.1, y.2, match y.1, y.2.vouch a with
      | .ok _, some v => [(v, formatted ctx M)]
      | _, _ => []),
    fun ℓ K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun ℓ K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun ℓ K g r h c => by
      simp only [answers, Nilas.host, via_bind, via_pure, onRun_live h c, bind_map_left, bind_pure_comp, via_map, Functor.map_map,
        fixed_map, PMF.map_comp, h]
      refine congrArg (PMF.map · _) (funext fun y => ?_)
      obtain ⟨e | m, r'⟩ := y
      · rfl
      · simp only [comp, stepped, update_self, Option.bind_eq_bind, Option.bind_some]
        cases r'.vouch a <;> rfl,
    fun _ q r => by simp only [blind_reveal a k salt ds sum ctx M q r, fixed_map, PMF.map_comp]; rfl⟩
end Nilas.Leak
