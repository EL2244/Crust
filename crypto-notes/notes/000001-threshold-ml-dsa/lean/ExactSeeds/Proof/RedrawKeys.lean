import ExactSeeds.Proof.RedrawRule
import ExactSeeds.Proof.RoundsViewsKeys
import ExactSeeds.Proof.RoundsViewsCalls
/-! # Many keys under the rule whose coins are the program -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open Keys (KeyAsk KeyAnswer KeyRec own)
open scoped ENNReal

variable {W : World} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ}
/-- A key with its wires read under the second rule. -/
def secondRec (y : KeyRec Γ Δ.rule) : KeyRec Γ Δ.written := ⟨y.a, y.s, y.fate, lifted secondHeld y.st⟩
variable (W Δ) in
/-- An ask under the first rule, put to the game under the second. -/
def retag : (x : W.Q ⊕ KeyAsk Γ Δ.rule) → Prog (W.Q ⊕ KeyAsk Γ Δ.written) (Two W.R fun _ => KeyAnswer Δ.written)
    (Two W.R (fun _ => KeyAnswer Δ.rule) x)
  | .inl y => call (R := Two W.R fun _ : KeyAsk Γ Δ.written => KeyAnswer Δ.written) (.inl y)
  | .inr x => (fun | .refused => .refused | .done => .done | .key pk => .key pk | .secret s => .secret s
                   | .inner a => .inner (Δ.answer a)) <$>
    call (R := Two W.R fun _ : KeyAsk Γ Δ.written => KeyAnswer Δ.written) (.inr (match x with
      | .generate => .generate | .spoil k => .spoil k | .store k => .store k | .under k x => .under k (Δ.ask x)))
variable (W C cap) in
/-- The simulator for many keys and the keys below it under the second rule, as one host. -/
def keysServed₂ (x : W.Q ⊕ KeyMove Γ Δ) (u : List (Seat Γ Δ) × List (KeyRec Γ Δ.written)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (keySimulator W Γ Δ x u.1).serve
    (fun y ks => (retag W Δ y).serve (own W Γ Δ.written C cap) ks) u.2
theorem keysServed₂_under (slots : G.slots = Γ.σ) {l : List (Seat Γ Δ)} {ks : List (KeyRec Γ Δ.written)} {k : ℕ} {a s d os st}
    (hl : l[k]? = some ⟨a.2, true, d, os⟩) (hk : ks[k]? = some ⟨a, s, some true, st⟩) (x : ExactSeeds.Batch.Move Δ) :
    keysServed₂ W C cap (.inr (.under k x)) (l, ks) =
      (fun r => (.inr r.1, l.set k ⟨a.2, true, r.2.1, r.2.2.1⟩, ks.set k ⟨a, s, some true, r.2.2.2⟩)) <$>
        steps a.2 (served₂ W Γ Δ C cap (a, image a.2 s) s) (.inr x) (d, os, st) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hk
  have same : ks = ks.set k ⟨a, s, some true, st⟩ := by rw [← e, List.set_getElem_self]
  simp only [keysServed₂, keySimulator, hl, serve_map, serve_via, Functor.map_map]
  rw [same, ← serve_abs (fun st => ks.set k ⟨a, s, some true, st⟩) (h := parties₂ W Γ Δ C cap (a, image a.2 s) s), steps_serve]
  · simp only [Functor.map_map, List.set_set]; rfl
  · rintro (y | y) st
    · simp [own, host, retag, Functor.map_map]
    · simp only [askKeys, retag, serve_map, serve_call, own, List.getElem?_set_self lt, ← slots, List.set_set, map_bind, map_pure,
        parties₂, host_ask, Functor.map_map]
      rfl
/-- From each state that the simulation reaches, a step is the same under both rules. -/
theorem keys_second (hG : Suits Γ G) {ts : List (KeyLate Δ)} (h : ∀ y ∈ ts, Inv y.a.2 y.t) (x : W.Q ⊕ KeyMove Γ Δ) :
    (keysServed₂ W C cap x (ts.map KeyLate.seat, (ts.map KeyLate.record).map secondRec)).Same
      ((fun r => (r.1, r.2.1, r.2.2.map secondRec)) <$> keysServed W C cap x (ts.map KeyLate.seat, ts.map KeyLate.record)) := by
  rcases x with y | (_ | k | k | ⟨k, x⟩)
  · exact .of_eq (by simp [keysServed, keysServed₂, keySimulator, retag, own, Functor.map_map])
  · exact .of_eq (by simp [keysServed, keysServed₂, keySimulator, askKeys, retag, own, secondRec]; rfl)
  iterate 2
    refine .of_eq ?_
    simp only [keysServed, keysServed₂, keySimulator, askKeys, retag, own, serve_map, serve_call, List.getElem?_map]
    rcases ts[k]? with _ | ⟨a, s, _ | b, t⟩ <;> simp [KeyLate.record, secondRec, List.map_set]
  rcases hk : ts[k]? with _ | ⟨a, s, _ | _ | _, t⟩
  case some.some.true =>
    rw [keysServed_under hG.2.2.1 (by rw [List.getElem?_map, hk]; rfl) (by rw [List.getElem?_map, hk]; rfl),
      keysServed₂_under hG.2.2.1 (by rw [List.getElem?_map, hk]; rfl) (by rw [List.getElem?_map, List.getElem?_map, hk]; rfl)]
    refine ((steps_second (pk := (a, image a.2 s)) hG.2.1 (h _ (List.mem_of_getElem? hk)) (.inr x)).map _).trans (.of_eq ?_)
    simp only [Functor.map_map, List.map_set]
    rfl
  all_goals exact .of_eq (by simp [keysServed, keysServed₂, keySimulator, hk, KeyLate.seat])
/-- The result and the keys of a run with batches in rounds, and of the forger under the second rule. -/
theorem keys_written (h : Suits Γ G) (B : KeyForger W Γ Δ) :
    ((fun r => (r.1, r.2.2.map secondRec)) <$> keysInRounds W Γ Δ C cap B).Same
      ((keysToWritten W Γ Δ B).serve (own W Γ Δ.written C cap) []) := fun E g e => ext_mean fun φ => by
  have key := mean_kernel (under g (holders W Γ Δ C cap)) (under g (keysServed₂ W C cap))
    (fun u : List (KeyLate Δ) × E => (reals u.1).map (·, u.2))
    (fun u => ((u.1.map KeyLate.seat, (u.1.map KeyLate.record).map secondRec), u.2))
    (fun u => ∀ y ∈ u.1, Inv y.a.2 y.t) (fun x F F' hF u hu => by
      simp only [under, mean_map] at hF ⊢
      rw [keys_second h hu x, mean_lawWith_map]
      exact keys_step h hu x _ _ (fun a ts e i => hF a (ts, e) i) u.2)
    (fun r => φ ((r.1, (r.2.1.map fun y => ⟨y.a, y.s, y.fate, wires Γ Δ y.now.2⟩).map secondRec), r.2.2))
    (fun r => φ ((r.1, r.2.1.2), r.2.2))
    (fun a u _ => by
      rw [mean_map]
      exact (mean_congr _ fun ks hs => by rw [(reals_support hs).2.2]).trans (mean_const ..))
    B ([], e) nofun
  rw [show keysToWritten W Γ Δ B = (keysToIdeal W Γ Δ B).via (retag W Δ) from rfl, serve_via, keysToIdeal, serve_map,
    serve_serve_pair, keysInRounds, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve,
    mean_lawWith_serve]
  simp only [reals, mean_map, mean_pure] at key
  exact key
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch
theorem writtenKeys : WrittenKeys := fun W Γ G Δ C cap B h => by
  refine ⟨fun strong => (Prog.Same.trans (.of_eq ?_) ((keys_written h B).left _)).pr W.env,
    fun k => (Prog.Same.trans (.of_eq ?_) ((keys_written h B).left _)).pr W.env, fun n c => ?_⟩
  iterate 2
    refine (congrArg _ (funext fun ⟨⟨j, m, σ⟩, _, ks⟩ => ?_)).trans (bind_map_left ..).symm
    simp only [List.getElem?_map]
    generalize ks[j]? = o
    rcases o with _ | ⟨a, s, _ | _ | _, st⟩ <;> rfl
  refine (Prog.Calls.via (k := 1) (fun x => ?_) (generates_keysToIdeal c)).mono (Nat.one_mul _).le
  rcases x with y | (_ | _ | _ | _)
  exacts [.call_zero rfl _, (Prog.Calls.call _).map, (Prog.Calls.call_zero rfl _).map, (Prog.Calls.call_zero rfl _).map,
    (Prog.Calls.call_zero rfl _).map]
end ExactSeeds.Proof
