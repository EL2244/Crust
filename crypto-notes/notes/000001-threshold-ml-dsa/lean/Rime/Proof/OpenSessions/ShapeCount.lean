import Rime.Proof.OpenSessions.Base
import Rime.Proof.OpenSessions.Plan
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q α β ι : Type} {R : Q → Type} {c : Q → Bool} {a s n n' : ℕ}
theorem steer_calls {f : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (f y) a) (A t hd mu w) :
    Law.Calls c (steer f A t hd mu w) (16 * a) :=
  calls_le (calls_each fun _ => Law.calls_map.2 (h _)) (fun _ => calls_add (m := 0) (calls_each fun _ => Law.calls_map.2 (h _))
    fun _ => trivial) (by omega)
theorem pointOf_calls {f : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (f y) a) (k msg y) : Law.Calls c (pointOf f k msg y) (7 * a) := by
  have r (s : Common.Sig) : Law.Calls c (recompute f k msg s) (3 * a) := calls_le (n := 2 * a) (m := a)
    (calls_le (h _) (fun _ => calls_add (m := 0) (h _) fun _ => trivial) (by omega))
    (fun _ => calls_add (m := 0) (h _) fun _ => trivial) (by omega)
  unfold pointOf
  cases Strong.sigDecode y with
  | none => trivial
  | some s =>
    exact calls_le (n := 4 * a) (m := 3 * a) (calls_le (r s) (fun _ => calls_add (m := 0) (h _) fun _ => trivial) (by omega))
      (fun _ => calls_add (m := 0) (r s) fun _ => trivial) (by omega)
def Costs (c : Q → Bool) (p : M ℓ W R α) (n : ℕ) : Prop := ∀ K, Law.Calls c (p K) n
theorem Costs.pure (x : α) : Costs c (Pure.pure x : M ℓ W R α) n := fun _ => trivial
theorem Costs.mono {p : M ℓ W R α} (h : Costs c p n) (l : n ≤ n') : Costs c p n' := fun K => Law.calls_mono (h K) l
theorem Costs.bind {p : M ℓ W R α} {f : α → M ℓ W R β} (h : Costs c p n) (h' : ∀ x, Costs c (f x) n') : Costs c (p >>= f) (n + n') :=
  fun K => calls_add (h K) fun r => h' r.1 r.2
theorem Costs.last {p : M ℓ W R α} {f : α → β} (h : Costs c p n) : Costs c (p >>= fun x => Pure.pure (f x)) n :=
  h.bind (n' := 0) fun _ => .pure _
theorem Costs.map {p : M ℓ W R α} (f : α → β) (h : Costs c p n) : Costs c (f <$> p) n := fun K => Law.calls_map.2 (h K)
theorem Costs.ite {b : Prop} [Decidable b] {p p' : M ℓ W R α} (h : Costs c p n) (h' : Costs c p' n) :
    Costs c (if b then p else p') n := by split <;> assumption
theorem Costs.up {p : Prog Q R α} (h : Law.Calls c p n) : Costs c (Sess.up p : M ℓ W R α) n := fun _ => Law.calls_map.2 h
theorem Costs.each {k : ℕ} {f : Fin k → M ℓ W R α} (h : ∀ i, Costs c (f i) n) : Costs c (Common.each (M := M ℓ W R) k f) (k * n) := by
  induction k with
  | zero => exact .pure _
  | succ k ih => rw [each_succ]; exact ((h 0).bind fun _ => (ih fun i => h i.succ).last).mono (by ring_nf; omega)
theorem Costs.mapM {l : List ι} {f : ι → M ℓ W R α} (h : ∀ i, Costs c (f i) 0) : Costs c (l.mapM f) 0 := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.last
structure Sim.Costs (m : Sim ℓ W R) (c : Q → Bool) (a s : ℕ) : Prop where
  h : ∀ x K, Law.Calls c (m.h x K) a
  f : ∀ y, Law.Calls c (m.f y) a
  close : ∀ st x n, Sess.Costs c (m.close st x n) a
  sign : ∀ i k msg rnd, Law.Calls c (m.sign i k msg rnd) s
  seeds : ∀ g i, Sess.Costs c (m.seeds g i) 0
  coins : ∀ i tau, Law.Calls c (m.coins i tau) 0
  «show» : ∀ st n v, Sess.Costs c (m.show st n v) 0
  tries : Law.Calls c m.tries 0
  deal : ∀ A x t, Law.Calls c (m.deal A x t) 0
  check : ∀ j x e, Law.Calls c (m.check j x e) 0
  renew : ∀ g i k t, Sess.Costs c (m.renew g i k t) 0
  results : ∀ g i k t pad U, Law.Calls c (m.results g i k t pad U) (ℓ.K * (16 * a))
theorem eager_calls {f : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (f y) a) (g i) (k : Tok ℓ W) (t pad U) :
    Law.Calls c (eager f g i k t pad U) (ℓ.K * (16 * a)) := Law.calls_map.2 (calls_each fun _ => steer_calls h ..)
theorem muOf_costs {f : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (f y) a) (k msg) : Costs c (muOf f k msg : M ℓ W R Dig) (a + a) :=
  fun _ => calls_add (h _) fun _ => calls_add (m := 0) (h _) fun _ => trivial
variable {m : Sim ℓ W R} (hm : m.Costs c a s) (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (i : Share (setting ℓ W))
include hm
theorem look_costs (x) : Costs c (look m x) a := fun K => Law.calls_map.2 (hm.h x K)
theorem ask_costs (x) : Costs c (ask m x) a := fun K => Law.calls_map.2 (hm.h x K)
omit hm in
theorem number_costs (k : ℕ) : Costs c (number k : M ℓ W R ℕ) 0 := fun _ => trivial
theorem offer_costs : Costs c (offer m g i) ((2 * (ℓ.K + 4) + 1) * a) := by
  refine Costs.mono (n := 0 + (0 + ((ℓ.K + 4) * (a + a) + a))) ?_ (by ring_nf; omega)
  exact (hm.seeds _ _).bind fun _ => (number_costs _).bind fun _ =>
    (Costs.each fun _ => (hm.close _ _ _).bind fun _ => (hm.close _ _ _).last).bind fun _ => (look_costs hm _).last
theorem commit_costs (o salt S) : Costs c (commit m C' g i o salt S) ((ℓ.K + 6) * a) := by
  refine Costs.mono (n := a + ((ℓ.K + 4) * a + (0 + (0 + a)))) ?_ (by ring_nf; omega)
  refine (look_costs hm _).bind fun _ => Costs.bind ?_ fun _ => Costs.bind ?_ fun y => ?_
  · exact Costs.each fun _ => ask_costs hm _
  · exact Costs.up (hm.coins _ _)
  refine Costs.ite (Costs.bind (number_costs _) fun _ => Costs.ite ?_ ?_) (.pure _)
  exacts [(hm.close _ _ _).last, (look_costs hm _).last]
theorem shows_costs (k pick) : Costs c (shows m C' g i k pick) 0 :=
  Costs.ite ((hm.show _ _ _).bind fun _ => (Costs.mapM fun _ => hm.show _ _ _).last)
    (Costs.bind (n := 0) (n' := 0) (.pure _) fun _ => (Costs.mapM fun _ => hm.show _ _ _).last)
theorem outcomes_costs (k t fl r) : Costs c (outcomes m g i k t fl r) 0 := by
  refine (Costs.each (n := 0) fun j => ?_).mono (by simp)
  dsimp only; split
  exacts [.pure _, .pure _, (hm.show _ _ _).map _, .pure _]
theorem step_costs (room x l) : Costs c (step m C' g i room x l) (work ℓ * a + s) := by
  obtain ⟨so, st⟩ := l
  cases x with
  | offer => exact .ite ((offer_costs hm g i).last.mono (by unfold work; nlinarith)) (.pure _)
  | commit u salt S =>
    rcases so with _ | o
    · exact .pure _
    refine .ite (Costs.mono (n := (ℓ.K + 6) * a + (2 * (ℓ.K + 4) + 1) * a) ?_ (by unfold work; nlinarith)) (.pure _)
    refine (commit_costs hm C' g i _ _ _).bind fun r => ?_
    rcases r with _ | k
    exacts [.pure _, (offer_costs hm g i).last]
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | t⟩ <;> [exact .pure _; skip; exact .pure _]
    refine .ite (.ite (Costs.mono (n := a + a + (a + (s + 0))) ?_ (by unfold work; nlinarith)) (.pure _)) (.pure _)
    refine (muOf_costs hm.f _ _).bind fun mu => (look_costs hm _).bind fun ct => .ite
      ((Costs.up (hm.sign _ _ _ _)).bind fun sig => ?_) (.pure _)
    rcases sig with _ | sig
    · exact .pure _
    refine .ite ((hm.renew _ _ _ _).bind (n' := 0) fun r => ?_) (Costs.bind (n := 0) (n' := 0) (.pure _) fun r => ?_) <;>
      rcases r with _ | k' <;> first | exact .pure _ | exact (shows_costs hm C' g i _ _).last
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | t⟩ <;> [exact .pure _; exact .pure _; skip]
    refine .ite (Costs.mono (n := ℓ.n * a + (0 + (ℓ.K * a + (ℓ.K * (16 * a) + 0)))) ?_ (by unfold work; nlinarith)) (.pure _)
    refine Costs.bind ?_ fun o => Costs.ite (Costs.bind ?_ fun _ => Costs.bind ?_ fun _ => Costs.bind ?_ fun _ =>
      Costs.ite ?_ (.pure _)) (.pure _)
    · exact Costs.each fun _ => Costs.ite (look_costs hm _) (.pure _)
    · exact fun _ => trivial
    · exact Costs.each fun _ => ask_costs hm _
    · exact Costs.up (calls_ite (hm.results _ _ _ _ _ _) (eager_calls hm.f _ _ _ _ _ _))
    · exact (outcomes_costs hm g i _ _ _ _).last
theorem answer_calls (x : Dealt.Call (Sig ℓ W)) (hx : ¬ isOra x) (t : State ℓ W) : Law.Calls c (answer m C' x t) (work ℓ * a + s) := by
  cases x with
  | s x => exact (hx rfl).elim
  | f y => exact (hx rfl).elim
  | tries => exact calls_ite (Law.calls_map.2 (Law.calls_mono hm.tries (Nat.zero_le _))) trivial
  | deal img =>
    simp only [answer]; split
    exacts [Law.calls_map.2 (Law.calls_mono (hm.deal ..) (Nat.zero_le _)), trivial]
  | load j E k =>
    have l (L : List (Set ℓ W)) (F : Set ℓ W → Prog Q R (Set ℓ W × Bool)) (h : ∀ S, Law.Calls c (F S) 0) : Law.Calls c (L.mapM F) 0 := by
      induction L with
      | nil => trivial
      | cons S L ih => rw [List.mapM_cons]; exact calls_add (h S) fun _ => calls_add (m := 0) ih fun _ => calls_pure _
    simp only [answer]; split <;> [skip; trivial]
    exact calls_ite (calls_ite (calls_le (m := 0) (l _ _ fun _ => Law.calls_map.2 (hm.check ..)) (fun _ => trivial) (Nat.zero_le _))
      trivial) trivial
  | name gid vs => trivial
  | request j l free x =>
    simp only [answer]; split
    exacts [Law.calls_map.2 (step_costs hm C' _ _ _ _ _ _), trivial]
end Rime.Sess
