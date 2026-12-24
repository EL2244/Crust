import Rime.BoundSessions.Proof.Identity.Plan
open Common.Hop Rime.Keygen
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (HonestParty via_via)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell
variable {G : Setting} {T : Signer G} {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
variable (r : (z : Z) → Prog Z' V' (V z)) (att : Reading T V) (τ : ℕ → Reading T V)
theorem opening_via : (opening (T := T) (V := V)).via r = opening := rfl
theorem read_via (c : Call T) (t : St T) :
    (read att τ c t).via r = read (fun z => (att z).via r) (fun m z => (τ m z).via r) c t := by
  unfold read; rw [_root_.Rime.Keygen.via_via]; split_ifs <;> rfl
theorem host_via (c : Call T) (t : St T) :
    (host att τ c t).via r = host (fun z => (att z).via r) (fun m z => (τ m z).via r) c t := by
  unfold host; rw [Hop.via_serve]; simp only [read_via]
theorem closing_via (i : HonestParty G) (f : Forgery G) (t : St T) :
    (closing att i f t).via r = closing (fun z => (att z).via r) i f t := by
  unfold closing; rw [Hop.via_map, _root_.Rime.Keygen.via_via]
theorem played_via (i : HonestParty G) (A : Attacker T) :
    (played att τ i A).via r = played (fun z => (att z).via r) (fun m z => (τ m z).via r) i A := by
  unfold played; rw [via_play]; simp only [host_via, closing_via, opening_via]
theorem chance_game (τ : ℕ → Route T) (i : HonestParty G) (A : Attacker T) :
    (game τ i).chance A = (lazy (BoundSessions.Keygen.Shell.law T) (played call τ i A) (fun _ => none) true).toReal := chance_on ..
theorem host_ack (j : Party G) (gid : Dig) (x : Key) (t : St T) : host att τ (.away j (.ack gid x)) t =
    sample (unif Key) >>= fun y => read att τ (.away j (.ack gid y)) t :=
  congrArg (Prog.draw _) (funext fun _ => bind_pure (m := Prog Z V) _)
theorem host_flight (j : Party G) (U : Trail G) (k n : ℕ) (e : Dig) (x : Key) (t : St T) : host att τ (.away j (.round U k n e x)) t =
    sample (unif Key) >>= fun y => read att τ (.away j (.round U k n e y)) t :=
  congrArg (Prog.draw _) (funext fun _ => bind_pure (m := Prog Z V) _)
theorem host_close (j : Party G) (z : Root G) (U pub : Dig) (n : ℕ) (secret tail : Bytes) (x : Key) (t : St T) :
    host att τ (.away j (.certify z U pub n secret tail x)) t =
      sample (unif Key) >>= fun y => read att τ (.away j (.certify z U pub n secret tail y)) t :=
  congrArg (Prog.draw _) (funext fun _ => bind_pure (m := Prog Z V) _)
theorem host_run (j : Party G) (z : Root G) (r : Key) (t : St T) : host att τ (.away j (.run z r)) t = pure (none, t) := rfl
theorem host_reopen (j : Party G) (z : Root G) (U pub : Dig) (n : ℕ) (b : Box) (x : G.W.identity.Sig) (t : St T) :
    host att τ (.away j (.reopen z U pub n b x)) t = read att τ (.away j (.reopen z U pub n b x)) t := bind_pure (m := Prog Z V) _
theorem host_read (c : Call T) (h : ∀ j x, c ≠ .away j x) (t : St T) : host att τ c t = read att τ c t := by
  cases c <;> first | exact bind_pure (m := Prog Z V) _ | exact (h _ _ rfl).elim
end Rime.BoundSessions.Identity
