import Graupel.Proof.Delivery.TieRunKeysBase
open Common.Hop
/-! # Graupel: a program below the run at each fixed answers is below the plain probe with random functions -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Proof.Hops.Tool
open Common (avg avg_pure)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_then then_map then_assoc pure_then lazy_of_fixed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α β : Type}

/-- The tests of FIPS 204 read the signers' keys only through the coins that withCoins gives. -/
theorem fits_rekey (κ : Keys) (S : Finset Party) (p : Party → Secrets) (keys : Party → Party → Key) (kept : Party → Kept E)
    (α : Streams) (rid view view' : Digest) (a : Attempt) (w : Rounded) (k : Fin 8192) (c : Challenge) (v' : Fin P4)
    (B : Fin 5 → LockMatrix) (got : Party → Got) :
    Scene.Fits (withCoins F got) (⟨κ, S, fun j => (⟨(p j).id, (p j).T, (p j).N, (p j).table, (p j).handle, (p j).share, keys j⟩ : Secrets),
      kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) ↔
      Scene.Fits (withCoins F got) (⟨κ, S, p, kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) := by
  simp only [Scene.Fits, Scene.narrow, Scene.coins, Scene.block, phaseShare, withCoins]

/-- The plain probe reads the parties' keys only through the coins that it asks for. -/
theorem probe_keys (κ : Keys) (t : Task) (r : Record) (a : Attempt) (gs gt : Conf F T N)
    (h : ∀ i, ∃ (p : Secrets) (k : Party → Key) (run : _) (batch : _), gt.state i = (⟨p, run, batch⟩ : State E) ∧
      gs.state i = (⟨{ p with keys := k }, run, batch⟩ : State E)) :
    plainProbe F T N κ t r gs a = plainProbe F T N κ t r gt a := by
  choose p k run batch et es using h
  have e1 : ∀ i, (gs.state i : State E).run = (gt.state i : State E).run := fun i => by rw [et, es]
  have e2 : (fun j => (gs.state j : State E).secrets) = fun j => (⟨((gt.state j : State E).secrets).id, ((gt.state j : State E).secrets).T,
      ((gt.state j : State E).secrets).N, ((gt.state j : State E).secrets).table, ((gt.state j : State E).secrets).handle,
      ((gt.state j : State E).secrets).share, k j⟩ : Secrets) :=
    funext fun j => by rw [et, es]
  have hf : ∀ (S : Finset Party) kept α rid view view' w k c v' B (got : Party → Got),
      Scene.Fits (withCoins F got) (⟨κ, S, fun j => (gs.state j : State E).secrets, kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) ↔
      Scene.Fits (withCoins F got) (⟨κ, S, fun j => (gt.state j : State E).secrets, kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) := by
    intro S kept α rid view view' w k' c v' B got
    rw [e2]
    exact fits_rekey ..
  have hA : ∀ (S : Finset Party) kept α rid view view' w k c v' B,
      Scene.Accepted (⟨κ, S, fun j => (gs.state j : State E).secrets, kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) ↔
      Scene.Accepted (⟨κ, S, fun j => (gt.state j : State E).secrets, kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  have hB : ∀ (S : Finset Party) kept α rid view view' w k c v' B,
      Scene.block (⟨κ, S, fun j => (gs.state j : State E).secrets, kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) =
      Scene.block (⟨κ, S, fun j => (gt.state j : State E).secrets, kept, α, rid, view, view', a, w, k, c, v', B⟩ : Scene E) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  unfold plainProbe
  simp only [e1, hf, hA, hB]

theorem fixed_bind_le {Z : Type} {V : Z → Type} {g : (z : Z) → V z} (p : Prog Z V β) {f f' : β → Prog Z V Bool}
    (h : ∀ b, fixed g (f b) true ≤ fixed g (f' b) true) :
    fixed g (p >>= f) true ≤ fixed g (p >>= f') true := by
  rw [fixed_bind, fixed_bind, bind_true, bind_true]; exact avg_le_avg fun b _ => h b

variable (F T N C) in
theorem first_settle (hP : (c : PrfCall) → c.Ans) : (firstP F T N C).via (settleCalls hP) = (do
    let κ ← keyGen; let co ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    let state := seated F T N κ co K
    pure ((κ.table, fun i => if i ∈ C then some (state i) else none),
      ((⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩ : Conf F T N), ()), κ)) := by
  have e : keyGen.via (fun z => (oraC z).via (settleCalls hP)) = keyGen := (congrArg keyGen.via (funext fun z => via_call _ _)).trans (via_self _)
  simp only [firstP, Hop.via_bind, via_twice, e]
  rfl
variable (F T N C) in
theorem host_settle (hP : (c : PrfCall) → c.Ans) (x : Move (scheme F T N)) (s) :
    (hostP F T N C x s).via (settleCalls hP) = (fun y => (y.1, y.2, s.2)) <$>
      hosting F T N call (fun p x (u : Unit) => (·, u) <$> Out.route F C call (fun c => pure (hP c)) p x) x s.1 := by
  rw [hostP, Hop.via_map, Out.hosting_via]
  congr 2
  funext p x u
  rcases x with z' | z' | ⟨j, z'⟩
  · simp only [Hop.via_map, Out.route, oraC, via_call]; rfl
  · rfl
  · simp only [Hop.via_map, Out.route, Out.keyed_via, via_call]
    rfl

theorem eRun_le (t : Task) (I : Finset Attempt) (msg : Bytes) (a : Attempt) (g : (c : Calls) → c.Ans) :
    fixed (fun z => g (.inr z)) (eRun F T N C t I msg a fun c => g (.inl c)) true ≤
      fixed (fun z => g (.inr z)) ((plainRun F T N C t I msg a).via (settleCalls fun c => g (.inl c))) true := by
  set hP : (c : PrfCall) → c.Ans := fun c => g (.inl c)
  set gO : (z : Oracle) → z.Ans := fun z => g (.inr z)
  rw [plainRun, via_play, first_settle, eRun, play]
  simp only [host_settle, then_assoc, pure_then]
  refine fixed_bind_le keyGen fun κ => fixed_bind_le _ fun co => fixed_bind_le _ fun K => ?_
  erw [fixed_run gO (hostOf F (fixedPrims F C K hP) T N) (fun r s => (plainProbe F T N κ t r s.1 a).via (settleCalls hP)),
    fixed_run gO (fun x (s : (Conf F T N × Unit) × Keys) => (fun y => (y.1, y.2, s.2)) <$>
      hosting F T N call (fun p x (u : Unit) => (·, u) <$> Out.route F C call (fun c => pure (hP c)) p x) x s.1)
      (fun r s => (plainProbe F T N s.2 t r s.1.1 a).via (settleCalls hP))]
  refine val_le_rel (KeyedH C (fixedPrims F C K hP) hP κ) (fun r s u rel => ?_) (fun x s u G G' rel le => ?_) _ _ _ ?_
  · obtain ⟨kk, -, -, states⟩ := rel
    rw [kk, probe_keys κ t r a s.1 u.1.1 fun i => (states i).imp fun _ => Exists.imp fun _ => Exists.imp fun _ =>
      Exists.imp fun _ => fun u => ⟨u.1, u.2.1⟩]
  · exact keyedH_step C (fixedPrims F C K hP) hP κ gO x s u G G' rel le
  · refine ⟨rfl, rfl, fun i m => List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩, fun i =>
      ⟨dealt F T N κ co K i, fun j => pairKey (min i j, max i j), fun _ => .idle, fun _ => none, rfl, rfl, fun out y => ?_⟩⟩
    rcases y with z | z | ⟨j, z⟩
    · rfl
    · rfl
    · have pair : min i j ∈ C ∨ max i j ∈ C ↔ j ∈ C := by
        rcases le_total i j with l | l <;> simp [l, out, or_comm]
      simp only [primitives, Out.route, keyed, fixedPrims, keyPair_pairKey, pair, dealt]
      split_ifs
      · rfl
      · rw [keyPair_pairKey]

theorem plainGe : PlainGe := fun E F T N C t I msg few many good any has a P most mem hP => by
  rw [rfPlain_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed laws fun g => (hP g).trans ?_)
  rw [fixed_settle g (plainRun F T N C t I msg a)]
  exact eRun_le t I msg a g
end Graupel.Luck.Tie
