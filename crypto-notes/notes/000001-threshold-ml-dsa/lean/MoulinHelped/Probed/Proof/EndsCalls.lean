import MoulinHelped.Probed.Proof.Ends
/-! # Counts of calls in the game with tests, and two messages with one mu -/
open Common.Hop MoulinMajority MoulinMajority.IdealSigner MoulinHelped.Sim
noncomputable section
namespace MoulinHelped
open MoulinHelped.Fast.Top
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common (Gains)
open Common.Hop.Pass (spends_up)
open Shared.Gauss.Share (calls_lower)
variable {G : Setup} {α : Type}

section
variable {Q : Type} {R : Q → Type} {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b F : ℕ} (hη : η.Counts c a b)
include hη
theorem calls_peekProbed (r : OnlineRun G) (s : State G) (y : Vals) (p : PostCommit G Unit) : ∀ n, Fine p n (fun _ _ => True) →
    Law.Calls c (State.peekProbed η r s y p) (a * n) := by
  induction p with
  | ask z k ih =>
    intro n hp
    have e : a * n = a * z.cost + a * (n - z.cost) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
    exact Law.calls_bind.2 (Law.spends_of_calls (hη.lift _ _ (calls_serve s r z)) (by omega) fun y m h =>
      Law.calls_mono (ih y.1 _ (hp.2 y.1)) (by omega))
  | _ => exact fun _ _ => trivial
theorem spends_hostProbed (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares))
    (hf : ∀ w r κ, r.transcript.task.Ok → Law.Calls c (first w r κ) F) (hF : F ≤ a * 1024 + b) (x : Move G) (z : GameState G)
    (hz : z.1.Oks ∧ z.2.Tame) : Law.Spends c (host (modeProbed η first) x z) (a * 1024 + b) fun y _ => y.2.1.Oks ∧ y.2.2.Tame := by
  obtain ⟨i, r, rfl⟩ | h := peek_or x
  swap; · rw [hostProbed_other _ _ h]; exact spends_host hη first hf hF x z hz
  rw [hostProbed_peek]
  refine Law.spends_map.2 ?_
  rw [answerProbed_peek]
  rcases e : z.2.runs[i]? with _ | run
  · exact hz
  rcases e' : z.2.fast.waits.lookup i with _ | k
  · exact hz
  have mem : (i, k) ∈ z.2.fast.waits := by
    obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.1 e'
    rw [h]; simp
  exact Law.spends_map.2 (Law.spends_of_calls (calls_peekProbed hη run z.2 _ _ 1024 (hz.2.waits _ mem r 0)) (Nat.le_add_right _ _) fun _ _ _ => hz)
end
theorem steps_simProbed {c : Call ⊕ Empty → Bool} {A B w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (simulatorProbed G).Steps Move.isOra c (fun z => z.1.Oks ∧ z.2.Tame) w where
  first _ := calm_init
  host x s _ hs := spends_lowered (spends_up (spends_hostProbed (counts_sim (e := fun y => c (.inl y)) ha hb) firstCommit (F := 8 * B)
    (fun w r κ hr => calls_first (e := fun y => c (.inl y)) hb w r κ hr) (by omega) x s hs) hw fun _ _ _ h _ => h)
  last := (steps_sim ha hb hw).last
theorem reads_simProbed : (simulatorProbed G).Reads Move.isOra Call.isOra (fun _ => ()) ansSim id := by
  refine ⟨fun s x h => ?_, reads_sim.2⟩
  cases x with
  | online y => cases y <;> first | rfl | cases h
  | _ => cases h
theorem profilesP : ProfilesP := fun G => ⟨⟨ansSim, reads_simProbed⟩, _,
  steps_simProbed (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num),
  steps_simProbed (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)⟩

theorem splitProbed (A : Adversary G Win) :
    (gameProbed (adversaryWins false)).chance A ≤ (gameProbed (adversaryWins true)).chance A + (gameProbed clash).chance A := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have F (last : Win → State G → Box.X Bool) := tools.fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), GameState.init)) (coreProbed (G := G))
    (fun a z => last a z.2) A
  have e (last : Win → State G → Box.X Bool) : (gameProbed last).chance A =
      (lazy Box.Ora.law (play (pure ((), GameState.init)) coreProbed (fun a z => last a z.2) A) (fun _ => none) true).toReal :=
    (F last).2.1
  have := (F (adversaryWins false)).2.2
    (play (pure ((), GameState.init)) coreProbed (fun a z => adversaryWins false a z.2) A)
    (play (pure ((), GameState.init)) coreProbed (fun a z => adversaryWins true a z.2) A)
    (play (pure ((), GameState.init)) coreProbed (fun a z => clash a z.2) A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top
    fun O => by
      simp only [play, pure_bind, one_mul, add_zero, Up.fixed_bind, bind_true]
      rw [← Shared.Gauss.Core.avg_add]
      exact Shared.Gauss.Core.avg_mono fun r => verdict_le O r.1 r.2.2
  rw [e, e, e]
  simpa only [ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this
theorem modeGood_probed : ModeGood (G := G) (modeProbed realHooks fun _ _ _ => pure 0) :=
  { modeGood_real with
    after := fun x s => by
      cases x with
      | peek c r =>
        show Good s (State.answerProbed realHooks (.peek c r) s)
        dsimp only [State.answerProbed]
        split
        · exact good_map fun _ => rfl
        · exact good_pure _ rfl
      | _ => exact good_stateAnswer _ s }
theorem hostProbed_logged (x : Move G) (z : GameState G) (L) (h : Logged z.2 L) :
    Leaves (fun r => Logged r.1.2.2 r.2) ((coreProbed x z).serve (logger Up.watched) L) := by
  have := goodT_answer modeGood_probed Task.plan x z.1 z.2 L h
  simp only [coreProbed, host, map_eq_pure_bind, Up.serve_bind]
  exact leaves_bind this fun r hr => hr
theorem clashProbed_le (A : Adversary G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    (gameProbed clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  show (Game.on Ora.law (pure ((), GameState.init)) coreProbed (fun a z => clash a z.2)).chance A ≤ _
  refine Tools.collide_le Ora.law (pure ((), GameState.init)) coreProbed A Up.watched tools Move.isOra (fun a z => clash a z.2)
    Up.mark (fun z L => Logged z.2 L) (fun _ h => nomatch h) ?_ (fun x s L _ h => hostProbed_logged x s L h)
    (fun o z L h => last_logged o z L h) v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · intro x s L hx h
    cases x with
    | online y =>
      cases y with
      | ora z => exact fun _ => h
      | _ => cases hx
    | _ => cases hx
  · intro x s hx
    cases x with
    | online y =>
      cases y with
      | ora z => exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | _ => cases hx
    | _ => cases hx
  · intro z z' y a b _
    cases z <;> first | exact Up.take_mass _ | cases a
  · refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun z : GameState G => z.1.Oks ∧ z.2.Tame) 1024 ⟨?_, ?_, ?_⟩
    · intro _
      exact calm_init
    · intro x s _ hs
      exact spends_lower (spends_hostProbed (counts_real Up.watched) (fun _ _ _ => pure 0) (F := 0) (fun _ _ _ _ => trivial) (Nat.zero_le _) x s hs)
    · intro o s _
      exact calls_lower _ (calls_clash o s.2)
theorem clashesP : ClashesP := fun _ A v M hv hM => (splitProbed A).trans (add_le_add le_rfl (clashProbed_le A v M hv hM))
end MoulinHelped
