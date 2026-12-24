import Graupel.LockHides.Proof.Serve
import Graupel.Proof.Figures.SampBase
import Graupel.Proof.SignLockParts
import Graupel.Proof.SignLockServe
import Graupel.Proof.SignPlan
open Common.Hop Graupel.Lock
noncomputable section
namespace Graupel.Proof.Sign.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Common (Game Gains onBelow)
open Graupel (Key)
open Graupel.Lock (Stage)
variable {σ : Type} (C : Caps) (E : Engine)

abbrev Answer (σ : Type) := Lock.Label (setup C E) → Picked → (q : Request) → σ → GameCode (setup C E) (Fin q.n → Lock.Symbol)
variable {C E}
def low (answer : Answer C E σ) : Rules (setup C E) (GameCode (setup C E)) σ Unit :=
  { read _ := call, opens _ s := (·, s) <$> sample (Lock.values (setup C E))
    select x w := ((setup C E).select x w).via fun z => call (Sum.inl z), picked _ _ s := pure ((), s), answer k a _ := answer k a }
def closing (answer : Answer C E σ) (s : σ) (x : Close) (h : Held) : Prog Inner Inner.Ans x.Value :=
  .draw (unif Key) fun sd => answer (x.τ, h.1) h.2.1 (x.ask sd) s >>= fun y => (y, ·) <$> covered call x h.2.2 sd
def Ties (n : ℕ) (g : Stages) (u : Attempts (setup C E) Unit × σ) : Prop := u.1.count ≤ n ∧
  ∀ a, (g a = .new → u.1.stage a = .new) ∧ ∀ e x z, g a = .ready e x z → u.1.stage a = .ready e x ()
theorem ties_put {n m g} {t : Attempts (setup C E) Unit} {s : σ} (j : Ties n g (t, s)) {k a y y'} (l : k ≤ m)
    (new : y ≠ .new) (h : ∀ e x z, y = .ready e x z → y' = .ready e x ()) {i i' : DecidableEq Name} :
    Ties m (@update _ _ i' g a y) ((⟨k, @update _ _ i t.stage a y'⟩ : Attempts (setup C E) Unit), s) := by
  refine ⟨l, fun b => ?_⟩
  by_cases e : b = a
  · subst e; simp only [update_self]; exact ⟨fun k => (new k).elim, h⟩
  · simp only [@update_of_ne _ _ i _ _ e, @update_of_ne _ _ i' _ _ e]; exact j.2 b
abbrev upLock (z : Inner) : Prog _ (LockReply C E) z.Ans := call (Sum.inl (Call.oracle (S := setup C E) z))
theorem low_arm (answer : Answer C E σ) (set b j s γ w) :
    (low answer).select (set, b, j, s, γ) w = arm E (read call set) b j s γ w :=
  (arm_via ..).trans (congrArg (arm E · b j s γ w) (funext fun y => by unfold read; dsimp only; cases set y <;> rfl))
theorem locking_follows (answer : Answer C E σ) (k : Holder) (s₀ : σ) :
    Follows C (locking C E k) (late C E k (closing answer s₀)) (down (low answer).serve)
      fun n g u => Ties n g u ∧ u.2 = s₀ := by
  have kept (u) {β : Type} (p : Prog Inner Inner.Ans β) :
      (p.via upLock).serve (down (low answer).serve) u = (·, u) <$> p :=
    (serve_kept (r' := call) (fun _ => rfl) p).trans (congrArg _ (via_self p))
  refine ⟨fun s z u => ?_, fun s y u => ?_, fun x n s u => ?_, fun x b u => rfl, fun n g u a j _ => ⟨⟨j.1.1.trans
    (Nat.le_succ _), fun b => ?_⟩, j.2⟩, ?_, ?_⟩
  · exact (congrArg (Prog.serve _ · u) (reading_via upLock s z)).trans (kept ..)
  · exact (congrArg (Prog.serve _ · u) (read_via upLock s y)).trans (kept ..)
  · exact (congrArg (Prog.serve _ · u) (fresh_via upLock s x n)).trans (kept ..)
  · by_cases e : b = a
    · subst e; simp only [update_self]; exact ⟨nofun, nofun⟩
    · simp only [update_of_ne e]; exact j.1.2 b
  · rintro n g ⟨t, s⟩ x mu b set ⟨j, rfl⟩ new room
    have o : t.Opens x.τ := ⟨(j.2 _).1 new, j.1.trans_lt room⟩
    have e : ((locking C E k).opens x mu b set).serve (down (low answer).serve) (t, s) = .draw values fun w =>
        arm E (read call set) b x.k k.s k.γ w >>= fun a => (·, t.mark x.τ (a.elim .over fun a =>
          .ready (short (w a.pick)) a ()), s) <$> written E call k x mu b set w a := by
      show (low answer).serve (.challenge x.τ (set, b, x.k, k.s, k.γ)) (t, s) >>= _ = _
      rw [Lock.serve_opens _ o]
      refine congrArg (Prog.draw values) (funext fun w => ?_)
      show ((low answer).select (set, b, x.k, k.s, k.γ) w >>= (low answer).after t x.τ (w, s)) >>= _ = _
      rw [LawfulMonad.bind_assoc, low_arm]
      refine congrArg _ (funext fun a => ?_)
      cases a <;> exact (congrArg (Prog.serve _ · _) (written_via upLock ..)).trans (kept ..)
    rw [e]
    refine ⟨congrArg (Prog.draw values) (funext fun w => ?_),
      fun w => leaves_bind (leaves_true _) fun a _ => leaves_fmap ?_⟩
    · show Prod.fst <$> (arm E (read call set) b x.k k.s k.γ w >>= _) = arm E (read call set) b x.k k.s k.γ w >>= _
      simp only [_root_.map_bind, Functor.map_map, id_map']
    refine leaves_mono (written_keeps call set k x mu b w a) fun r ⟨z, h⟩ => ⟨?_, rfl⟩
    rw [h]
    refine ties_put j (Nat.succ_le_succ j.1) ?_ ?_ <;> cases a <;> simp [after]
  · rintro n g ⟨t, s⟩ x c a z ⟨j, rfl⟩ ready
    have e : ((locking C E k).closes x (c, a, z)).serve (down (low answer).serve) (t, s) =
        (·, t.close x.τ, s) <$> closing answer s x (c, a, z) := by
      refine congrArg (Prog.draw (unif Key)) (funext fun sd => ?_)
      show (low answer).serve (.lock x.τ (x.ask sd)) (t, s) >>= _ = _ <$> (_ >>= _)
      rw [Lock.serve_ready _ ((j.2 _).2 _ _ _ ready), bind_map_left, _root_.map_bind]
      refine congrArg _ (funext fun y => ?_)
      show Prog.serve _ ((y, ·) <$> covered upLock x z sd) _ = _
      rw [covered_via, ← Hop.via_map, kept]
    rw [e]
    exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => ⟨ties_put (y := .over) j j.1 nofun nofun, rfl⟩⟩
def withD (k : Holder) (D : Fin 5 → LockSecret) : Holder := { k with D := D }
theorem fits (h : 11 ≤ C.bits) : (setup C E).Fits :=
  ⟨fun z => by cases z <;> infer_instance, Figures.unif_restrict (Fin.castLE_injective _), h⟩
end Graupel.Proof.Sign.Boxed
