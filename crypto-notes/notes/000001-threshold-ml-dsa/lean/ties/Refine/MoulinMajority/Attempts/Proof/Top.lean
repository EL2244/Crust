import Refine.MoulinMajority.Attempts.Proof.Steps
import Refine.MoulinMajority.Attempts.Proof.Until
import Refine.MoulinMajority.Join.Plain
import Refine.MoulinMajority.Join.Read
import Refine.MoulinMajority.Witness.Wide
open Common MoulinMajority MoulinMajority.Clean MoulinMajority.CleanOnBytes MoulinMajority.ManyKeys
/-! # The tie holds until the count of attempts is passed -/
noncomputable section
namespace Refine.Moulin.Attempts
open Rust hiding le
open Refine.MoulinMajority.Attempts Refine.Moulin.Fed Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {α : Type} {k : Kit G} {X : Tables} {Ready : sign.Batch → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Here G → OutputShares → ReadyBatch → sign.Signing → Stage G (Last Bool) → Prop} {S a n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

variable (k X Ready Signs) in
/-- The tie after n starts: the game holds at most n runs before the commit point, and no more attempts than the code has opened. -/
def Counted (n : ℕ) (w : World G) (t : Count × List (Seen G)) (s : OnState G) : Prop :=
  (∃ m, Tied k X Ready Signs m w t s) ∧ s.1.2.2.1.runs.length ≤ n ∧ s.1.2.2.2.attemptsSpent ≤ inPhases w
theorem counted_step (E : Env k X Ready Signs 0) (room : Room G S a) (C : Counted k X Ready Signs n w t s) (ha : inPhases w ≤ a) (x : Call G)
    (hn : isStart x → n < S) : let y := relayAt k X ch x t s ⟨List.ofFn u, 0⟩
    (World.move k X u x w).1 = y.1.1 ∧ Counted k X Ready Signs (n + (isStart x).toNat) (World.move k X u x w).2 y.1.2 y.2.1 := by
  obtain ⟨⟨m, T⟩, runs, met⟩ := C
  obtain ⟨r1, r2, r3, r4⟩ := room
  have more := inPhases_le k X w u x
  have go (K : Kept' k X Ready Signs m w t s ch u x) (A : Adds (isStart x).toNat s (relayAt k X ch x t s ⟨List.ofFn u, 0⟩).2.1) :
      (World.move k X u x w).1 = (relayAt k X ch x t s ⟨List.ofFn u, 0⟩).1.1 ∧ Counted k X Ready Signs (n + (isStart x).toNat) (World.move k X u x w).2
        (relayAt k X ch x t s ⟨List.ofFn u, 0⟩).1.2 (relayAt k X ch x t s ⟨List.ofFn u, 0⟩).2.1 :=
    ⟨K.1, ⟨_, K.2⟩, A.1.trans (Nat.add_le_add_right runs _), A.2.le.trans (met.trans more)⟩
  cases x with
  | ora z => exact go (tied_ora T _) (.refl ..)
  | fn g => exact go (tied_fn T _) (adds_fn ..)
  | committee ρ y => exact go (tied_committee E T _ _) (adds_committee ..)
  | reply c y => exact go (tied_reply E T _ _) (adds_reply T ..)
  | stop c => exact go (tied_stop E T _) (adds_stop ..)
  | start j task =>
    have hn := hn rfl
    refine go (tied_start' E T j task ⟨by omega, fun _ t₀ _ _ _ c => ?_⟩) (adds_start T ..)
    have := List.countP_le_length (p := fun a : PrepRun G => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t₀.cap.1) (l := s.1.2.2.1.runs)
    rcases t₀ with _ | _ | _
    · exact absurd rfl c
    all_goals show _ < _; simp only [Task.cap] at this ⊢; omega
  | sign c request =>
    have K : Kept' k X Ready Signs m w t s ch u (.sign c request) := tied_sign' E T c request (by omega)
    rcases adds_sign (ch := ch) T c request ⟨List.ofFn u, 0⟩ (by omega) with A | ⟨b1, b2, b3⟩
    · exact go K A
    refine ⟨K.1, ⟨_, K.2⟩, by rw [b1]; exact runs, ?_⟩
    have l1 := T.started.length_eq
    have l2 := K.2.started.length_eq
    rcases move_signed k X w u (.sign c request) with h | ⟨_, _, e, ⟨⟩, he, h⟩
    · rw [h, b2] at l2; omega
    · rw [b3 e he, inPhases, h, List.map_cons, List.sum_cons, Nat.add_comm]
      exact Nat.add_le_add_left met _
theorem carried (h : PartyClaim) (bits : System.Platform.numBits = 64) (ok : k.Ok) (laid : Laid G) (sized : Sized k.K)
    {win : Tables → World G → α → Prop} {last : α → State G → Box.X Bool} (hl : ∀ a z, NoDraw (last a z))
    (hw : ∀ X Ready Signs n w t s a, Tied k X Ready Signs n w t s → win X w a → Tables.valueOf X.ora (last a s.1.2.2.2) = true) :
    MoulinMajority.Attempts.Carried k win last := by
  intro r A S a room hS
  refine Fed.upper_le k (relayed k) ({}, []) last r A _ fun d => ?_
  obtain ⟨h1, h2, ⟨Ready, Signs, h3, h4⟩, h5⟩ := h bits G (Tables.of k r d) laid sized
  have E : Env k (Tables.of k r d) Ready Signs 0 := ⟨bits, ok, laid, sized, rfl, by simp [Reach], h1, h2, h3, h4, h5⟩
  simp only [play, distOn_eq]
  exact Fed.play_until k (relayed k) ({}, []) last (Tables.of k r d) 2 S isStart (World.move k (Tables.of k r d))
    (fun s => { seeds := s }) (fun y w => inPhases w ≤ a ∧ (w.broke ∨ win (Tables.of k r d) w y)) (Counted k (Tables.of k r d) Ready Signs) hl
    (a < inPhases ·) (fun u x w h => h.trans_le (inPhases_le k _ w u x)) (fun _ _ h => not_lt.2 h.1)
    (fun seeds => ⟨⟨0, tied_first seeds⟩, le_rfl, Nat.zero_le _⟩) (fun ch x u n w t s C ha hn => counted_step E room C (not_lt.1 ha) x hn)
    (fun y n w t s ⟨⟨m, T⟩, _⟩ hb => hw _ _ _ m w t s y T (hb.2.resolve_left (by simp [T.whole]))) A hS
theorem transfer_of (h : PartyClaim) : MoulinMajority.Attempts.Transfer := fun bits _ _ ok laid sized =>
  ⟨fun b => carried h bits ok laid sized (verdict_noDraw b) fun _ _ _ _ _ _ _ a T => tied_won T b a,
    carried h bits ok laid sized broken_noDraw fun _ _ _ _ _ _ _ _ T => tied_broken T⟩
theorem allRead_of (h : PartyClaim) : MoulinMajority.Attempts.AllRead := fun bits G k ok laid sized α r A S a room hS =>
  le_antisymm ((carried (last := fun (_ : α) _ => pure false) h bits ok laid sized (fun _ _ => .ret _) (fun X _ _ _ w _ _ _ T ⟨x, hx, no⟩ => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨y, v, -, -, m⟩ := T.at hi
    exact absurd ⟨_, _, T.reading m⟩ no) r A S a room hS).trans_eq (never G k _)) ENNReal.toReal_nonneg
theorem unforgeable_of (h : PartyClaim) : Unforgeable := fun bits G k r M S a b ok laid sized room sizes =>
  ⟨fun A _ hn hM hS hc => ((transfer_of h bits G k ok laid sized).1 b r A S a room hS).trans
      (CleanOnBytes.againstClassical G k (2 * M) _ _ ok sizes hc (relay_calls k hn hM) (relay_sends k hM) b).1,
    fun A n d q hA hM hS hc => ((transfer_of h bits G k ok laid sized).1 b r _ S a room hS).trans
      (quantum_of k (2 * M) n d _ _ ok sizes hc (mixed_under .. ▸ relay_gains k (Mix.claim _ _ _ _ _ A n d q hA) hM)
        (relay_sends k hM) b).1⟩
theorem fromKeyOnly_of (h : PartyClaim) : FromKeyOnly := fun bits G k r M S a all b ok laid sized room sizes =>
  have C : MoulinMajority.Attempts.Carried k (fun X w y => w.Won X b y ∧ KeyOnly.Counts all y) (KeyOnly.stock all b) :=
    carried h bits ok laid sized (fun y s => (verdict_noDraw b y s).map _) fun _ _ _ _ _ _ _ y T w => by
      rw [KeyOnly.stock, ev_map', tied_won T b y w.1, decide_eq_true w.2]; rfl
  ⟨fun A _ hn hM hS hc => (C r A S a room hS).trans
      ((CleanOnBytes.againstClassical G k (2 * M) _ _ ok sizes hc (relay_calls k hn hM) (relay_sends k hM) b).2 all),
    fun A n d q hA hM hS hc => (C r _ S a room hS).trans
      ((quantum_of k (2 * M) n d _ _ ok sizes hc (mixed_under .. ▸ relay_gains k (Mix.claim _ _ _ _ _ A n d q hA) hM)
        (relay_sends k hM) b).2 all)⟩

abbrev long : Setup := { wide with maxReshares := 2 ^ 64, maxAttempts := 2 ^ 64 }
theorem met_long : Met := by
  have z : long.members 0 = ({0, 1, 2, 3, 4} : Finset (Fin 8)) := Witness.on_zero
  have o : long.members 1 = ({5, 6, 7} : Finset (Fin 8)) := Witness.on_one
  have l : Laid long := ⟨⟨Witness.laid.ok.1, fun ρ => ⟨(Witness.laid.ok.2 ρ).1, by
    match ρ with
    | 0 => rw [z]; decide
    | 1 => rw [o]; decide
    | ρ + 2 => rw [show long.members (ρ + 2) = ∅ from Witness.on_more ρ]; simp, (Witness.laid.ok.2 ρ).2.2⟩⟩, Witness.laid.dense⟩
  have made (y m) : (ByteMove.Wit.plainKem.enc y m).1.length = 1568 := by
    show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    rw [List.length_append, List.length_ofFn, List.length_replicate]
  exact ⟨long, ⟨ByteMove.Wit.plainKem, id, 2 ^ 39⟩, ⟨l.ok, fun j => (l.point_le (mem_filter.2 ⟨mem_univ j, rfl⟩)).2, fun _ => rfl, made⟩, l,
    ⟨fun d => show (List.ofFn d ++ List.replicate 1504 0).length = 1568 by rw [List.length_append, List.length_ofFn, List.length_replicate],
      fun a b _ => made a b, fun _ => Iff.rfl⟩, by simp [Room], by simp [Sizes], rfl, rfl, by rw [z]; decide, by rw [o]; decide,
    ByteMove.Wit.plain_fail, ByteMove.Wit.plain_clash⟩
end Refine.Moulin.Attempts
