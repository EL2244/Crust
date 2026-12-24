import Ml87.Nilas.Proof.LeakSplit
import Ml87.Nilas.Proof.Calls
-- A copy of `Nilas.Proof.LeakRuns` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Requests to a run read that run alone, and not its party's number -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat) {α : Type}

/-- The run under another number of its party. -/
abbrev renumber (q : ℕ) (r : Run I.PK P.b) : Run I.PK P.b := { r with p := q }
/-- A step does not read the number of the party. -/
def Blind (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) : Prop :=
  ∀ q r, f (renumber q r) = (fun y => (y.1, renumber q y.2)) <$> f r
theorem blind_open (S ds salt sum τ) : Blind (I := I) («open» P S ds salt sum τ) := fun q r => by
  unfold «open»
  exact ite_map rfl (ite_map rfl (ite_map rfl (ite_map rfl (by simp only [_root_.map_bind, map_pure]))))
theorem blind_commit (y op) : Blind (I := I) (commit P a y op) := fun q r => by
  unfold commit
  dsimp only
  split
  · exact ite_map (by simp only [_root_.map_bind, map_pure]) rfl
  · rfl
theorem blind_finish (ops) : Blind (I := I) (finish P a ops) := fun q r => by
  unfold finish
  dsimp only
  split
  · refine ite_map rfl ?_
    rw [_root_.map_bind]
    exact congrArg _ (funext fun got => ite_map rfl rfl)
  · rfl
theorem blind_reveal (k salt ds sum ctx M) : Blind (I := I) (reveal P a k salt ds sum ctx M) := fun q r => by
  unfold reveal
  dsimp only
  split
  · exact ite_map rfl (ite_map rfl (ite_map rfl (ite_map rfl (by simp only [_root_.map_bind, map_pure]))))
  · rfl
theorem blind_answer (k ops) : Blind (I := I) (answer P a k ops) := fun q r => by
  unfold answer
  dsimp only
  split
  · refine ite_map rfl (ite_map rfl ?_)
    rw [_root_.map_bind]
    refine congrArg _ (funext fun got => ite_map rfl ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun x => ite_map rfl rfl)
  · rfl

/-- The answer of the game with no Leak to a move, at fixed oracles, with the identity keys `K`. -/
def answers (K : List (I.PK × I.SK)) (x : Move P I) (g : State P I) : PMF (x.Reply × State P I) :=
  fixed γ ((Nilas.host P I a x g).via (signing P I K))
/-- The signatures of number `p`. -/
def signs (K : List (I.PK × I.SK)) (p : ℕ) (m : Bytes) : PMF (Option I.Sig) := fixed γ (signing P I K (.inr (p, m)))
/-- The state after a step of run `ℓ` of party `p`. -/
def stepped (g : State P I) (ℓ p : ℕ) (r : Run I.PK P.b) (new : List (Vouch × Bytes)) : State P I :=
  { g with runs := update g.runs ℓ (some r), log := new.map (p, ·) ++ g.log }
/-- The move is a request to run `ℓ`. -/
def OnRun (x : Move P I) (ℓ : ℕ) : Prop := ∃ (no : x.Reply)
  (act : (Bytes → PMF (Option I.Sig)) → Run I.PK P.b → PMF (x.Reply × Run I.PK P.b × List (Vouch × Bytes))),
  (∀ K g, g.runs ℓ = none → answers γ a K x g = .pure (no, g)) ∧
  (∀ K g r, g.runs ℓ = some r → r.p ∈ g.corrupt → answers γ a K x g = .pure (no, g)) ∧
  (∀ K g r, g.runs ℓ = some r → r.p ∉ g.corrupt →
    answers γ a K x g = (act (signs γ K r.p) r).map fun y => (y.1, stepped g ℓ r.p y.2.1 y.2.2)) ∧
  ∀ sg q r, act sg (renumber q r) = (act sg r).map fun y => (y.1, renumber q y.2.1, y.2.2)

section
variable {K : List (I.PK × I.SK)} {ℓ : ℕ} {g : State P I} {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} {r : Run I.PK P.b}
theorem onRun_none (h : g.runs ℓ = none) : onRun P I ℓ g f = pure (.error .state, g) := by simp only [onRun, h]
theorem onRun_corrupt (h : g.runs ℓ = some r) (c : r.p ∈ g.corrupt) : onRun P I ℓ g f = pure (.error .state, g) := by
  simp only [onRun, h, if_pos c]
theorem onRun_live (h : g.runs ℓ = some r) (c : r.p ∉ g.corrupt) : (onRun P I ℓ g f).via (signing P I K) =
    (fun y => (y.1, stepped g ℓ r.p y.2 [])) <$> f r := by
  simp only [onRun, h, if_neg c, via_bind, lift_via, via_pure, bind_pure_comp, via_map]; rfl
end
theorem onRun_open (ℓ S ds salt sum τ) : OnRun γ a (.open ℓ S ds salt sum τ) ℓ :=
  ⟨.error .state, fun _ r => (fixed γ («open» P S ds salt sum τ r)).map fun y => (y.1, y.2, []),
    fun K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun K g r h c => by simp only [answers, Nilas.host, onRun_live h c, fixed_map, PMF.map_comp]; rfl,
    fun _ q r => by simp only [blind_open S ds salt sum τ q r, fixed_map, PMF.map_comp]; rfl⟩
theorem onRun_answer (ℓ k ops) : OnRun γ a (.answer ℓ k ops) ℓ :=
  ⟨.error .state, fun _ r => (fixed γ (answer P a k ops r)).map fun y => (y.1, y.2, []),
    fun K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun K g r h c => by simp only [answers, Nilas.host, onRun_live h c, fixed_map, PMF.map_comp]; rfl,
    fun _ q r => by simp only [blind_answer a k ops q r, fixed_map, PMF.map_comp]; rfl⟩
theorem onRun_commit (ℓ) : OnRun γ a (.commit ℓ) ℓ :=
  ⟨.error .state, fun _ r => P.nonce.bind fun y => (unif Seed).bind fun op =>
      (fixed γ (commit P a y op r)).map fun y => (y.1, y.2, []),
    fun K g h => by
      simp only [answers, Nilas.host, onRun_none h, via_bind, via_sample, via_pure, fixed_seq, fixed_sample, fixed_pure,
        PMF.bind_const],
    fun K g r h c => by
      simp only [answers, Nilas.host, onRun_corrupt h c, via_bind, via_sample, via_pure, fixed_seq, fixed_sample, fixed_pure,
        PMF.bind_const],
    fun K g r h c => by
      simp only [answers, Nilas.host, via_bind, via_sample, onRun_live h c, fixed_seq, fixed_sample, fixed_map, PMF.map_bind,
        PMF.map_comp]
      rfl,
    fun _ q r => by simp only [blind_commit a _ _ q r, fixed_map, PMF.map_bind, PMF.map_comp]; rfl⟩
theorem onRun_finish (ℓ ops) : OnRun γ a (.finish ℓ ops) ℓ :=
  ⟨.error .state, fun sg r => (fixed γ (finish P a ops r)).bind fun y => match y.1 with
      | .ok m => (sg m).map fun σ => (σ.elim (.error .identity) .ok, y.2, [])
      | .error e => .pure (.error e, y.2, []),
    fun K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun K g r h c => by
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
theorem onRun_reveal (ℓ k salt ds sum ctx M) : OnRun γ a (.reveal ℓ k salt ds sum ctx M) ℓ :=
  ⟨.error .state, fun _ r => (fixed γ (reveal P a k salt ds sum ctx M r)).map fun y => (y.1, y.2, match y.1, y.2.vouch a with
      | .ok _, some v => [(v, formatted ctx M)]
      | _, _ => []),
    fun K g h => by simp only [answers, Nilas.host, onRun_none h]; rfl,
    fun K g r h c => by simp only [answers, Nilas.host, onRun_corrupt h c]; rfl,
    fun K g r h c => by
      simp only [answers, Nilas.host, via_bind, via_pure, onRun_live h c, bind_map_left, bind_pure_comp, via_map, Functor.map_map,
        fixed_map, PMF.map_comp, h]
      refine congrArg (PMF.map · _) (funext fun y => ?_)
      obtain ⟨e | m, r'⟩ := y
      · rfl
      · simp only [comp, stepped, update_self, Option.bind_eq_bind, Option.bind_some]
        cases r'.vouch a <;> rfl,
    fun _ q r => by simp only [blind_reveal a k salt ds sum ctx M q r, fixed_map, PMF.map_comp]; rfl⟩
end Nilas.Leak
