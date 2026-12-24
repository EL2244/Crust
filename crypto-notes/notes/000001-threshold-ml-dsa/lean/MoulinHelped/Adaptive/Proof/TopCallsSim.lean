import MoulinHelped.Adaptive.Proof.TopCallsMove
import MoulinHelped.Adaptive.Proof.TopPlan
import MoulinHelped.Adaptive.Static.Proof.TopCallsProfiles
/-! # The calls of the simulator's hooks -/
open MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Calls
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one calls_add calls_le calls_sample calls_call calls_each calls_pure weigh_below)
open Common.Hop.Pass (spends_up)
variable {G : Setup} {α : Type} {e : Call → Bool} {A B : ℕ} {K : List (Party G × Transcript G)}

section
variable [Bad] (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include hb in
theorem calls_opening (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) (ω : Coins G) (ok : a.transcript.task.Ok) :
    Law.Calls e (Sim.opening w a κ k ω) (8 * B) := by
  obtain ⟨-, -, -, hk⟩ := ok
  unfold Sim.opening
  dsimp only
  split
  · split
    · refine Law.calls_mono (n := B + (B + (B + (B + (B + 0))))) ?_ (by omega)
      refine calls_add (calls_call _ (hb _ rfl)) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      trivial
    · next S key K heq =>
      rw [heq] at hk
      obtain ⟨K, k, w'⟩ := K
      obtain ⟨-, hK, -⟩ := hk
      refine calls_le (m := 0) (calls_each fun b => Law.calls_map.2 (calls_under hb _ _)) (fun _ => trivial) ?_
      have : K / 4 ≤ 8 := by omega
      have := Nat.mul_le_mul_right B this
      dsimp only
      omega
    · trivial
  · exact calls_pure _
include hb in
theorem calls_step (key : KeyInfo) (a : OnlineRun G) (request : List ℕ × Bytes) (secret : OutputShares) (x : Step) (M : Mat) :
    Law.Calls e (Sim.step key a request secret x M) (if x.costly then 32 * B else 0) := by
  unfold Sim.step
  dsimp only
  refine calls_le (m := 0) (calls_each (n := if x.costly then B else 0) fun τ => ?_) (fun _ => trivial) (by split <;> simp)
  cases x with
  | w A img =>
    show Law.Calls e _ B
    dsimp only; split; exacts [Law.calls_map.2 (calls_under hb _ _), trivial]
  | testValue c =>
    show Law.Calls e _ B
    dsimp only; cases c τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
  | accept g =>
    show Law.Calls e _ B
    dsimp only; cases g τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
  | other => exact True.intro
  | commit => exact True.intro
  | release => exact True.intro
  | tag => exact True.intro
include ha hb in
theorem pays_ahead (a : OnlineRun G) (x : Step) (s : State G) (hs : Calm K s) :
    Pays e (Sim.ahead a x s) (A * extra x + if x.costly then 32 * B else 0) (Calm K) := by
  intro n
  show Law.Spends e (Sim.ahead a x s n) _ _
  unfold Sim.ahead
  split
  · split
    · next key _ _ _ y _ =>
      have rest (M : Mat) (k : ℕ) (hk : (if x.costly then 32 * B else 0) ≤ k) : Law.Spends e (Sim.step key a (a.transcript.past.getD 1 {}).request y.secret x M >>= fun v =>
          pure (({ s with runs := s.runs.map fun b => if b.own.1 = a.own.1 then
              { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b } : State G),
            ({ n with moved := n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v } } : Notes G))) k fun y _ => Calm K y.1 :=
        Law.spends_bind.2 (Law.spends_of_calls (calls_step hb ..) hk fun v _ _ => calm_runs hs _ rfl (fun b => .inl (by split <;> rfl)) (fun _ h => h) rfl)
      have one := calls_boxed ha (calls_one (c := fun _ => true) (Ora.a key.rho))
      have fork {p q : OverIdeal (State G × Notes G)} {k : ℕ} {P} (b : Bool) (h : b = true → Law.Spends e p k P)
          (h' : ¬ b = true → Law.Spends e q k P) : Law.Spends e (if b = true then p else q) k P := by
        split; exacts [h ‹_›, h' ‹_›]
      refine fork _ (fun h => ?_) fun _ => ?_
      · have u : extra x = 1 := by cases x <;> first | rfl | cases h
        rw [u]
        exact Law.spends_bind.2 (Law.spends_of_calls one (Nat.le_add_right _ _) fun M k hk => rest M k (by omega))
      · rw [pure_bind]
        exact rest _ _ (Nat.le_add_left _ _)
    · exact hs
  · exact hs
include ha hb in
theorem pays_close (a : OnlineRun G) (f : Outgoing G OutputShares) (s : State G) : Pays e (Sim.close a f s) (A + 32 * B) fun _ => True := by
  intro n
  refine Law.calls_iff.1 ?_
  show Law.Calls e (Sim.close a f s n) _
  unfold Sim.close
  dsimp only
  split
  · split
    · next key _ _ _ y _ =>
      have rest {β : Type} (M : Mat) (k : OutputShares → β) :
          Law.Calls e (Sim.step key a (a.transcript.past.headD {}).request (y.secret + n.extra a.own.1) f.step M >>= fun v => pure (k v)) (32 * B) :=
        calls_le (m := 0) (calls_step hb ..) (fun _ => trivial) (by split <;> omega)
      have one := calls_boxed ha (calls_one (c := fun _ => true) (Ora.a key.rho))
      have fork {p q : OverIdeal (Vals × Notes G)} {k : ℕ} (b : Bool) (h : Law.Calls e p k) (h' : Law.Calls e q k) :
          Law.Calls e (if b = true then p else q) k := by split; exacts [h, h']
      refine fork _ (calls_le one (fun M => rest M _) (by omega)) ?_
      rw [pure_bind]
      exact Law.calls_mono (rest _ _) (Nat.le_add_left _ _)
    · trivial
  · trivial
include ha hb in
theorem pays_say (u : Vals) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (hs : Calm K s) :
    (s.Last a → Pays e (Sim.say u a f x s) (A + 32 * B) fun y => Calm K y.2 ∧ ¬ Open G.corrupt (keys y.2) a.transcript) ∧
      (¬ s.Last a → Pays e (Sim.say u a f x s) 0 fun y => Calm K y.2) := by
  unfold Sim.say
  dsimp only
  refine ⟨fun last => ?_, fun last => ?_⟩
  · rw [if_pos last]
    refine (Pays.bind (m := 0) ((pays_close ha hb a f s).bind (m := 0) (P' := fun _ => True) (fun _ _ _ => trivial) le_rfl)
      (fun y _ _ => ⟨hs.formed .., fun ⟨i, hi, u⟩ => u ?_⟩) le_rfl)
    by_cases c : i = a.party
    · rw [c]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (last i (Finset.mem_erase.2 ⟨c, hi⟩))
  · rw [if_neg last]
    exact fun _ => hs.formed ..
end
theorem corrupt_at (D : Finset (Party G)) : @Setup.corrupt (Bad.of D) G = D := by ext j; simp [Setup.corrupt, Bad.mem, Fin.val_inj]
theorem pays_spend (a : OnlineRun G) (k) : Pays e (Sim.spend a k) 0 fun _ => True := fun _ => trivial

section
variable (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha hb
theorem counts_hooks (D : Finset (Party G)) : Counts (Sim.hooksAt D) e A (32 * B) :=
  let _ := Bad.of D
  { lift := fun _ _ _ h l _ => Law.spends_map.2 (spends_of_both (calls_boxed ha h) (leaves_via l) le_rfl fun _ _ h _ => h)
    wide := fun _ => pays_pure trivial
    before := fun _ r x s hs => pays_ahead ha hb r x s hs
    pad := fun _ _ _ _ _ hs => pays_pure hs }
theorem counts_mode (F D : Finset (Party G)) (K) : ModeCounts K (Sim.modeAt F D) e (8 * B) (A * 1024 + 32 * B) where
  table w s hs n := Law.spends_map.2 (Law.spends_of_calls (calls_sample (n := 0) _) le_rfl fun _ _ _ => hs)
  dith w a s hs n := hs
  takes t j s hs := pays_pure hs
  first w a κ s ok hs n := by
    show Law.Spends e (Option.elim _ _ _) _ _
    cases (w.index a.transcript).bind fun k => n.coins[k]?.map (k, ·) with
    | none => exact hs
    | some y => exact Law.spends_map.2 (Law.spends_of_calls (@calls_opening G e B (Bad.of D) hb _ a κ y.1 y.2 ok) le_rfl fun _ _ _ => hs)
  enter x s hs n := @pays_enter G _ _ _ e K (Bad.of F) _ _ _ (counts_hooks ha hb D) _ s hs n
  after x s hs := @pays_answer G _ _ _ e K (Bad.of F) _ _ _ (counts_hooks ha hb D) x s hs
theorem counts_rounds (F D : Finset (Party G)) : RoundCounts (Sim.roundsAt F D) e D (A + 32 * B) where
  fresh a := (pays_spend a _).bind (m := 0) (fun _ _ _ => trivial) le_rfl
  pad K π a f x s hs := by
    have go {n : ℕ} {P : Vals × State G → Prop} (h : ∀ u, Pays e (Sim.roundAt F D u π a f x s) n P) :
        Pays e ((Sim.roundsAt F D).pad π a f x s) n P := (pays_spend a _).bind (m := n) (fun v _ => h _) (by omega)
    by_cases c : a.party ∈ D
    · exact .inl (go fun u => by rw [Sim.roundAt, if_pos c]; exact pays_pure (hs.formed ..))
    let _ := Bad.of D
    by_cases last : s.Last a
    · refine .inr (go fun u => ?_)
      rw [Sim.roundAt, if_neg c]
      have := (pays_say ha hb u a f (x + padAmong π (insert a.party ((a.transcript.task.signers ∩ D) \ F)) a.party) s hs).1 last
      rwa [corrupt_at] at this
    · exact .inl (go fun u => by rw [Sim.roundAt, if_neg c]; exact (pays_say ha hb u a f _ s hs).2 last)
end

end MoulinHelped.Adaptive.Calls
