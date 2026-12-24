import Refine.MoulinMajorityFull.Proof.JoinMsgRun
import Refine.MoulinMajorityFull.Proof.JoinStep
import Refine.MoulinMajorityFull.Proof.LocalRulesRun
import MoulinMajority.Proof.CallWireBare
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick)

def Here.shownBytes (H : Here G) : Bytes := H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs
def Here.ShowsAt (H : Here G) (lock : Bool) : Prop := H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ lock ∧ H.bare = false

theorem ended_next (lock : Bool) (H : Here G) (L : Line) (hL : L.stopped = false) :
    next X (Run.prog (Here.ended lock : Run G γ) H) L =
      if H.ShowsAt lock then .done (.error .disclosed) { L with left := some (some H.shownBytes) } else .done (.error .fail) L := by
  obtain ⟨past, host, made, out, left, stopped⟩ := L
  simp only at hL; subst hL
  unfold Here.ended
  rw [next_run_bind, run_get]
  rw [show next X (pure (Except.ok (H, H)) : Prog Query Query.Ans (Except Halt (Here G × Here G)))
    ⟨past, host, made, out, left, false⟩ = .done (.ok (H, H)) ⟨past, host, made, out, left, false⟩ from rfl]
  simp only []
  by_cases hc : H.ShowsAt lock
  · rw [if_pos hc]; simp only [Here.ShowsAt] at hc; rw [if_pos hc]; rfl
  · rw [if_neg hc]; simp only [Here.ShowsAt] at hc; rw [if_neg hc]; rfl
theorem stop_next {p : Paused G β} {kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {lock : Bool}
    {rest : Last (PrepResult G) → Run G β} (hP : p.Early k.K kf lock rest) (L : Line) (hL : L.stopped = false) :
    next X (p.prog none) L = if p.H.ShowsAt lock then .done (.error .disclosed) { L with left := some (some p.H.shownBytes) }
      else .done (.error .fail) L := by
  have h1 : p.prog none = Run.prog ((Here.ended lock >>= Here.onward (fun r l => early k.K (kf r l))) >>= rest) p.H := by
    unfold Paused.prog; rw [hP]; rfl
  rw [h1, next_run_bind, next_run_bind, ended_next X lock p.H L hL]
  split_ifs <;> rfl

theorem stop_runW_down (x : Vault G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (MoulinMajority.down x) w b f =
      ((some (vaultAt k X ch x b f).1, w), (vaultAt k X ch x b f).2.1, (vaultAt k X ch x b f).2.2) := rfl

theorem wire_stop_vault {w : Wires G} {b : GameState G × Safe G × KemState G} {f : Feed} {c : ℕ} {l : Link G}
    (hl : w.links[c]? = some l) (ho : l.isOpen = true) :
    (wireAt k X ch (.abort c) w b f).1 = (vaultAt k X ch (.abort l) b f).1 := by
  show (Msg.runW k X ch (act k (.abort c)) w b f).1.1 = _
  unfold act
  rw [Msg.runW_bind]
  rw [show Msg.runW k X ch (get : W G (Wires G)) w b f = ((some w, w), b, f) from rfl]
  simp only [hl]
  rw [Msg.runW_bind]
  rw [show Msg.runW k X ch (need' (l.isOpen = true)) w b f = ((some (), w), b, f) by simp [need', ho]; rfl]
  simp only []
  rw [Msg.runW_bind, show ∀ (g : Wires G → Wires G), Msg.runW k X ch (modify g : W G PUnit) w b f = ((some ⟨⟩, g w), b, f) from
    fun _ => rfl]
  simp only []
  rw [Msg.runW_bind]
  rw [stop_runW_down]
  rcases hv : vaultAt k X ch (Vault.abort l) b f with ⟨_ | y, b', f'⟩ <;> rfl
def lowAt : (q : StepCall G ⊕ SecretCall G) → (GameState G × Safe G × KemState G) → Feed → Beneath G q × (GameState G × Safe G × KemState G) × Feed :=
  fun q b f => match q with
    | .inl y => let w := coreAt X ch y b.1 f; ((w.1 : Beneath G (.inl y)), (w.2.1, b.2), w.2.2)
    | .inr y => let w := safeAt k X ch y b.2 f; ((w.1 : Beneath G (.inr y)), (b.1, w.2.1), w.2.2)
theorem vaultAt_low (x : Vault G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    vaultAt k X ch x b f = runC ch (lowAt k X ch) (x.answer false) b f := rfl

theorem runC_show (n : ℕ) (set : List Disclosure) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runC ch (lowAt k X ch) (safely (.disclose n set)) b f = (b.2.1.names.getD n [], b, f) := rfl

theorem runC_shows {γ : Type} (xs : List γ) (g : γ → ℕ) (set : γ → List Disclosure) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runC ch (lowAt k X ch) (List.flatten <$> xs.mapM fun c => safely (.disclose (g c) (set c))) b f =
      ((xs.map fun c => b.2.1.names.getD (g c) []).flatten, b, f) := by
  suffices h : runC ch (lowAt k X ch) (xs.mapM fun c => safely (.disclose (g c) (set c))) b f =
      (xs.map fun c => b.2.1.names.getD (g c) [], b, f) by
    rw [map_eq_pure_bind, Msg.runC_bind, h]; rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, Msg.runC_bind, runC_show]
    simp only []
    rw [Msg.runC_bind, ih]
    rfl

theorem range_map_getD {γ : Type} (xs : List ℕ) (F : ℕ → γ) :
    (List.range xs.length).map (fun c => F (xs.getD c 0)) = xs.map F := by
  apply List.ext_getElem <;> simp
  intro i h
  rw [List.getElem?_eq_getElem h]
  rfl

theorem coreAt_stop (e : ℕ) (z : GameState G) (f : Feed) : coreAt X ch (.move (.abort e)) z f =
    (let V : Response G × GameState G := z.1.runs[e]?.elim (.quiet, z) fun a =>
      (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
        .disclosed (z.1.own a).streams a.own.2 else .quiet, { z.1 with runs := z.1.runs.set e { a with wait := none } }, z.2)
    (V.1, V.2, f)) := by
  unfold coreAt; rw [ByteBlame.Road.stop_eq]; rfl

theorem vault_stop {b : GameState G × Safe G × KemState G} {f : Feed} {l : Link G} {e : ℕ} {a : PrepRun G}
    (hat : l.runBelow = .inl e) (ha : b.1.1.runs[e]? = some a) :
    (vaultAt k X ch (.abort l) b f).1 =
      if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
        some ((l.seeds.map (b.2.1.names.getD · [])).flatten ++ (l.task.partners l.party).flatMap fun j => b.2.1.names.getD (l.runs j) [])
      else none := by
  rw [vaultAt_low]
  simp only [Vault.answer, hat]
  rw [Msg.runC_bind]
  rw [show runC ch (lowAt k X ch) (bare (.move (.abort e))) b f =
    (let w := coreAt X ch (.move (.abort e)) b.1 f; (w.1, (w.2.1, b.2), w.2.2)) from rfl, coreAt_stop]
  simp only [ha, Option.elim]
  split_ifs with hc
  · simp only [Link.discloseSeeds, Link.discloseKeys]
    rw [seq_eq_bind_map, Msg.runC_bind, map_eq_pure_bind, Msg.runC_bind, runC_shows]
    simp only []
    rw [map_eq_pure_bind, Msg.runC_bind, runC_shows]
    show some ((List.map (fun c => b.2.1.names.getD (l.seeds.getD c 0) []) (List.range l.seeds.length)).flatten ++
      (List.map (fun c => b.2.1.names.getD (l.runs c) []) (l.task.partners l.party)).flatten) = _
    rw [range_map_getD (F := fun x => b.2.1.names.getD x [])]
    rfl
  · rfl

theorem stop_early' (_hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) (h : Host) (a : Option (Option Bytes)) (f : Feed) :
    match next X (p.prog none) ⟨[], some h, [], none, a, false⟩ with
    | .done (.error .disclosed) l' => ∃ m, l'.left = some (some m) ∧ (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).1 = some m
    | .done (.error .fail) _ => (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).1 = none
    | _ => False := by
  obtain ⟨l, e, a', kf, lock, hl, hS, hSec, hat, ha, hE, hw, hP, hlock, -, -, -, hopen, -, hbare⟩ := hM
  have hcond : p.H.ShowsAt lock ↔ (a'.wait.isSome ∧ a'.transcript.task.attempts ≠ 0 ∧ a'.transcript.past ≠ [] ∧
      ∀ y ∈ a'.log.head?, ¬ y.1.step matches .commit) := by
    have hside : p.H.l.runBelow.isLeft = true := by rw [← hS.side, hat]; rfl
    have hlen : a'.transcript.past ≠ [] ↔ p.H.l.n ≠ 0 := by rw [← hE.count]; exact List.length_pos_iff.symm.trans Nat.pos_iff_ne_zero
    have hlk : ¬ lock = true ↔ ∀ y ∈ a'.log.head?, ¬ y.1.step matches .commit := by
      subst hlock
      rcases a'.log.head? with _ | y
      · simp
      · simp; rfl
    simp only [Here.ShowsAt, hw, Option.isSome_some, hE.task, hside, hbare, hlen, hlk, true_and, and_true]
  rw [stop_next k X hP ⟨[], some h, [], none, a, false⟩ rfl]
  have hwire := wire_stop_vault k X ch (w := s.1.1) (b := (s.1.2.2, s.2)) (f := f) hl hopen
  have hv := vault_stop k X ch (b := (s.1.2.2, s.2)) (f := f) hat ha
  by_cases hc : p.H.ShowsAt lock
  · rw [if_pos hc]
    refine ⟨p.H.shownBytes, rfl, ?_⟩
    rw [hwire, hv, if_pos (hcond.1 hc)]
    have hn : 1 ≤ l.n := by rw [hS.n]; exact Nat.pos_of_ne_zero hc.2.1
    simp only [Here.shownBytes, hSec.seeds, ← hS.t, ← hS.party]
    congr 2
    exact List.flatMap_congr fun j hj => hSec.runs hn j hj
  · rw [if_neg hc]
    rw [hwire, hv, if_neg (fun h' => hc (hcond.2 h'))]
end Refine.MoulinMajorityFull
