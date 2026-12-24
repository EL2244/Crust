import MoulinMajority.Live.Proof.Keygen.Top
import MoulinMajority.Live.Proof.KeyStarts
import MoulinMajority.Live.Proof.NoFinding.Top
import MoulinMajority.Sessions.Statement
import Moulin.Proof.Gauss.Four.Base
/-! # Key generation alone: its moves, and the chance that it leaves a key with each honest party -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Sessions (startsBatch)
variable {G : Setup} {α β : Type}

def Batchless (p : Coordinator G α) : Prop := ∀ m, Law.Calls (Sum.elim startsBatch fun _ => false) (p m) 0
namespace Batchless
variable {p p' : Coordinator G α} {t : Task G}
theorem pure (a : α) : Batchless (Pure.pure a : Coordinator G α) := fun _ => trivial
theorem bind {f : α → Coordinator G β} (h : Batchless p) (hf : ∀ a, Batchless (f a)) : Batchless (p >>= f) := fun s =>
  calls_plus (n := 0) (m := 0) (h s) fun a => hf a.1 a.2
theorem map (f : α → β) (h : Batchless p) : Batchless (f <$> p) := fun s => Law.calls_map.2 (h s)
theorem ite {c : Prop} [Decidable c] (h : Batchless p) (h' : Batchless p') : Batchless (if c then p else p') := by split_ifs; exacts [h, h']
theorem move (x : Move G) (h : startsBatch x = false) : Batchless (MoulinMajority.move x) := fun _ =>
  ⟨by show (startsBatch x).toNat ≤ 0; rw [h]; rfl, fun _ => trivial⟩
theorem hear (v : View G) : Batchless (askCorrupt v) := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem drawn (p : PMF α) : Batchless (MoulinMajority.drawn p : Coordinator G α) := fun _ _ _ => trivial
theorem oracles (p : X α) : Batchless (MoulinMajority.oracles p : Coordinator G α) := fun _ =>
  Law.calls_map.2 (calls_via_zero (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (h := fun z => call (Sum.inl (Move.online (.ora z))))
    (fun _ => And.intro le_rfl fun _ => trivial) p)
theorem each {n : ℕ} {f : Fin n → Coordinator G α} (h : ∀ j, Batchless (f j)) : Batchless (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure _
theorem visit {x : Coordinator G (Response G)} (h : Batchless x) : Batchless (MoulinMajority.visit x) :=
  bind (move .look rfl) fun _ => bind (move (.online .look) rfl) fun _ => bind h fun _ => bind (move .look rfl) fun _ =>
    bind (move (.online .look) rfl) fun _ => bind (fun _ => trivial) fun _ => pure _
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j, Batchless (x j)) : Batchless (MoulinMajority.gather t v opens x) :=
  bind (p := visits t x) (each fun j => ite (h j).visit (pure _)) fun _ => bind (hear _) fun _ => bind (fun _ => trivial) fun _ => pure _
theorem ending (h : RoundLog G) (c) : Batchless (h.discloseAndReplay t c) := by
  rw [ending_eq]; exact (gather fun j => move (.abort _) rfl).bind fun _ => pure _
theorem early {ρ} (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c, Batchless (coordBeforeCommit (.keygen ρ) key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => pure _
  | fail => exact fun h _ c => (ending h c).map _
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine bind ?_ fun y => ite (pure _) (bind (ite (drawn _) (pure _)) fun h₁ => bind (ite ((oracles _).map _) (ite (pure _) ?_)) fun r =>
      ite (pure _) (ite ((ending _ _).map _) (ih _ _ _ _ _)))
    · exact gather fun j => by rw [RoundLog.hand]; exact ite (move _ rfl) (move _ rfl)
    · rcases h.rounds.length with _ | _ | _ | _ | n
      exacts [pure _, pure _, drawn _, (oracles _).map _, pure _]
theorem lateD (keep i S) (p : PostCommit G β) : ∀ v x new opens c due, (∀ j, Batchless (x j)) → Batchless (coordAfterCommitWith keep t i S p v x new opens c due) := by
  induction p with
  | ask y k ih => intro v x new opens c due h; rw [coordAfterCommitWith]; exact (oracles _).bind fun _ => ih _ _ _ _ _ _ _ h
  | done b => intro v x new opens c due h; rw [lateD_done]; exact (gather h).bind fun _ => pure _
  | fail => intro v x new opens c due h; rw [lateD_fail]; exact (gather h).bind fun _ => pure _
  | send f k ih =>
    intro v x new opens c due h
    rw [lateD_fly]
    refine (gather h).bind fun y => ite (pure _) (ite (pure _) ?_)
    cases tested t f (bodies y.2.1)
    · exact pure _
    · exact ite (pure _) (ih _ _ _ _ _ _ _ _ fun _ => move (.online (.next ..)) rfl)
theorem making (D : Driver G) (i) : Batchless (coordKeygen D i) := by
  rw [coordKeygen]
  refine bind (early _ _ _ _ _) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _
  refine (gather fun _ => move (.reply ..) rfl).bind fun y => ite (pure _) (bind (lateD _ _ _ _ _ _ _ _ _ _ fun _ => move (.online (.next ..)) rfl) fun r => ?_)
  rcases r with r | ⟨_ | b, c⟩
  exacts [pure _, pure _, (move (.online .look) rfl).bind fun _ => (gather fun _ => move (.online (.next ..)) rfl).bind fun _ => pure _]
end Batchless
theorem batchless_serve (D : Driver G) {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} :
    ∀ {k s}, Law.Calls (Sum.elim startsBatch fun _ => false) p k → Law.Calls startsBatch
      (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => FaithfulState.answer D s x.2) s) k := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p f ih => exact fun h b hb => ih b (h b hb)
  | ask x f ih =>
    intro k s h
    rcases x with x | x
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact Law.calls_mono (calls_plus (calls_via_zero (R' := Move.Reply) (h := fun x => call (Move.online (G := G) (.ora x)))
        (fun _ => And.intro le_rfl fun _ => trivial) _) fun r => ih r.1 (h.2 r.1)) (by simp)
/-- Key generation starts no batch. -/
theorem batchless_keyed (D : Driver G) (i) : ∀ (k : ℕ) (s : FaithfulState G), Law.Calls startsBatch (FaithfulState.keygenRuns D i k s) 0
  | 0, _ => trivial
  | k + 1, s => by
    rw [FaithfulState.keygenRuns]
    refine calls_plus (n := 0) (m := 0) (batchless_serve D (Batchless.making D i {})) fun y => ?_
    cases y.1.1
    exacts [batchless_keyed D i k _, trivial]
/-- With no batch the network is its key generation. -/
theorem network_zero (D : Driver G) {i} (hi : ((G.members D.committee).sort (· ≤ ·)).head? = some i) : ∃ f : FaithfulState G → Output G,
    (∀ s, (f s).1.1 = s.key) ∧ network D 0 () = f <$> FaithfulState.keygenRuns D i D.runs { left := 1 } := by
  refine ⟨fun s => ((s.key, { queue := D.late.sort (· ≤ ·) }, [], ∅), [], []), fun _ => rfl, ?_⟩
  rw [network, Cheaters.withRecords, besideT_drop, drop_bind, drop_hearS]
  change Prog.bind (Prog.bind (Prog.serve _ (Prog.ask (R := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (Sum.inr ({}, {}))
    fun a : CorruptReply G => Prog.ret ((a.key, ((startFrom a, []), [])), ({} : CoordRuns G))) _) _) _ = _
  rw [Prog.serve]
  dsimp only [faithful]
  have e (a) (s : FaithfulState G) : ((G.members D.committee).sort (· ≤ ·)).head?.elim a (fun i => FaithfulState.keygenRuns D i D.runs s) =
      FaithfulState.keygenRuns D i D.runs s := by rw [hi]; rfl
  rw [if_pos ⟨rfl, rfl, rfl⟩, e _ { left := 0 + 1 }]
  simp only [Prog.serve]
  generalize FaithfulState.keygenRuns D i D.runs _ = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- Each honest member has stored a share of the key. -/
def Holds (ρ : ℕ) (key : KeyInfo) (z : State G) : Prop := key.committee = ρ ∧ ∀ j ∈ G.members ρ \ G.corrupt, ∃ v, (j, key, v) ∈ z.stored
theorem keyed_holds (hG : G.Ok) (D : Driver G) {i} (hi : ((G.members D.committee).sort (· ≤ ·)).head? = some i) {ε : ℝ} (h : KeyEnds D 0 ε) :
    (game fun (s : FaithfulState G) z => pure (decide ¬ Holds D.committee s.key z)).chance
      (fun _ => FaithfulState.keygenRuns D i D.runs { left := 1 }) ≤ ε + checkError G := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  obtain ⟨f, hf, e⟩ := network_zero D hi
  set A : Adversary G (FaithfulState G) := fun _ => FaithfulState.keygenRuns D i D.runs { left := 1 }
  have a : (game fun (s : FaithfulState G) _ => pure (decide (s.key.committee ≠ D.committee))).chance A ≤ ε := by
    refine le_trans (le_of_eq ?_) h
    rw [game, game, chance_on, chance_on, play, play]
    simp only [pure_bind, e, serve_map', bind_map_left, hf, A]
  have b := chance_le hG A (fun s z => s.key.committee = D.committee ∧ ¬ Holds D.committee s.key z) (fun _ _ _ => .rfl) fun g r hr kept ⟨home, n⟩ => by
    rcases keyed_rule earlyRule keyDoor keyAlike hG (planned G hG) ((mem_sort _).1 (List.mem_of_mem_head? hi)) _ .refl r hr with l | l | ⟨-, u, held, -⟩
    · rw [kept] at l; cases l
    · exact l home
    · exact n ⟨home, fun j hj => ⟨_, held.1 j (home ▸ hj)⟩⟩
  have c := Shared.Gauss.Four.last_le Ora.law (f := pure ((), GameState.init)) (h := Sessions.core)
    (l := fun (s : FaithfulState G) z => pure (decide ¬ Holds D.committee s.key z.2))
    (l' := fun s _ => pure (decide (s.key.committee ≠ D.committee))) (l'' := fun s z => pure (decide (s.key.committee = D.committee ∧ ¬ Holds D.committee s.key z.2)))
    (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun g s z _ => by by_cases u : s.key.committee = D.committee <;> by_cases v : Holds D.committee s.key z.2 <;> simp [fixed_pure, u, v]) A
  unfold game at a b ⊢
  linarith
end MoulinMajority.Live
