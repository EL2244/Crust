import Selection.Proof.Mqom.Guess
import Selection.Proof.Mqom.Grinding
import Selection.Proof.MqomOne.Whole
import Selection.Proof.MqomOne.Correct
import Selection.Spec.MqomOne.Meaning
/-! A distinguisher that guesses a seed, the search for a counter, refusals and calls. -/
namespace Selection.MqomOne
open Faest Faest.Enum Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params} (f : Fns P)

theorem budget_seedGuesser (e : Fin P.tau) (gs) : Budget (seedGuesser e gs) 1 (2 * gs.length) := by
  intro pk l _
  match l with
  | [] => trivial
  | (R, pub, _) :: _ =>
    refine (calls_search _ _).skip fun r => ?_
    match r with
    | none => trivial
    | some (_, i) =>
      exact calls_block.skip fun _ => Calls.last ((atMost_mapList (n := 2) fun _ _ =>
        (calls_dm ..).seq fun _ => (calls_dm ..).last).mono (by omega))

attribute [local irreducible] sampleChallenge

def com (salt : K) (e : Nat) (u : K) : K × K := (ev f (leaf salt e u)).com

theorem ex_seedGuesser (e : Fin P.tau) (gs pk) (R : Vector (BitVec 256) 1) (t : (scheme P).Triple) :
    ex f (seedGuesser e gs pk [(R, t)]) (fun b => if b then 1 else 0) =
      (ev f (sampleChallenge R[0])).elim 0 fun ch =>
        avg fun r => ind (∃ g ∈ gs, com f t.1.salt e (r + g) = t.1.coms[e].get ch.2[e].toNat) := by
  rw [seedGuesser, ex_bind, ex_det (det_sample _)]
  cases ev f (sampleChallenge R[0]) with
  | none => rfl
  | some ch =>
    simp only [ex_bind, ex_block, Option.elim]
    refine avg_congr fun r => ?_
    rw [ex_det (det_mapList ?_ _), ex_pure, ind_bool, ev_mapList]
    rotate_left
    · exact fun _ => det_bind (det_dm _ _) fun _ => det_bind (det_dm _ _) fun _ => trivial
    exact ind_congr (by simp [com, leaf, eq_comm])

theorem avg_hit {gs : List K} (hn : gs.Nodup) (u : K) : avg (fun r => ind (∃ g ∈ gs, r + g = u)) = gs.length / 2 ^ 128 := by
  rw [← avg_mem hn]
  refine Eq.trans ?_ (avg_vec_entry (0 : Fin 2) fun a : K => ind (a ∈ gs)).symm
  rw [← Reg.gf_add_left u fun a => ind (a ∈ gs)]
  exact avg_congr fun r => ind_congr ⟨fun ⟨g, hg, h⟩ => show u + r ∈ gs by rwa [show u + r = g by grind], fun h => ⟨_, h, by grind⟩⟩

theorem seedGuessing : SeedGuessing := by
  intro P (f : Fns P) e gs hn
  refine ⟨?_, budget_seedGuesser e gs⟩
  let ok (R : Vector (BitVec 256) 1) := ind ((ev f (sampleChallenge R[0])).isSome = true)
  have hs : selProb f = avg ok := by
    show ex f _ _ = _
    simp only [ex_bind, ex_vec (ex_bits _), ex_det ((scheme P).sel_det _), ex_pure, ind_bool]; rfl
  have game (T : PK P → Vector K 2 → Option (scheme P).Ch → Prog (O P) (scheme P).Triple) :
      (scheme P).probOthers f ((scheme P).zkGame T 1 (seedGuesser e gs)) = avg fun w => avg fun seed =>
        avg fun R : Vector (BitVec 256) 1 =>
        ex f (T (ev f (publicKey w seed)) w (ev f (sampleChallenge R[0]))) fun t =>
          (ev f (sampleChallenge R[0])).elim 0 fun ch =>
            avg fun r => ind (∃ g ∈ gs, com f t.1.salt e (r + g) = t.1.coms[e].get ch.2[e].toNat) := by
    show ex f _ _ = _
    have one {α : Type} (p : Prog (O P) α) (g) : ex f (vec p 1) g = ex f p fun a => g #v[a] := ex_bind p _ g
    rw [Scheme.zkGame, ex_bind, ex_gen]
    refine avg_congr fun w => avg_congr fun seed => ?_
    rw [ex_bind, one, ex_bind, ex_vec (ex_bits _)]
    refine avg_congr fun R => ?_
    rw [ex_bind, ex_det ((scheme P).sel_det _), ex_bind]
    exact congrArg _ (funext fun t => ex_seedGuesser f e gs _ R t)
  have real : avg ok * (gs.length / 2 ^ 128) ≤
      (scheme P).probOthers f ((scheme P).zkGame (scheme P).realTriple 1 (seedGuesser e gs)) := by
    rw [game]
    refine le_avg fun w => le_avg fun seed => ?_
    rw [← avg_mul_right]
    refine avg_mono fun R => ?_
    generalize ev f (publicKey w seed) = pk
    simp only [Scheme.realTriple, pre, ex_bind, ex_block, ex_det (det_preFrom ..), ex_pure, ok]
    refine le_avg fun salt => le_avg fun root => ?_
    cases ev f (sampleChallenge R[0]) with
    | none => rw [ind_false (by simp), Rat.zero_mul]; exact Rat.le_refl
    | some ch =>
      obtain ⟨n, i⟩ := ch
      rw [ind_true (by rfl), Rat.one_mul, ← avg_hit hn ((grown f salt (shape P) root).toList.getD (P.tau * i[e].toNat + e) 0),
        preFrom_eq f pk w salt i root, ev_preWith]
      refine avg_mono fun r => ind_mono fun ⟨g, hg, h⟩ => ⟨g, hg, ?_⟩
      rw [h]
      simp [assemble, linesWith, line, Tree.get_map, repWith, get_rep (BitVec.isLt _), com]
  have ideal : (scheme P).probOthers f ((scheme P).zkGame (fun pk _ => sim pk) 1 (seedGuesser e gs)) ≤
      avg ok * (gs.length / 2 ^ 256) := by
    rw [game]
    refine avg_le fun w => avg_le fun seed => ?_
    rw [← avg_mul_right]
    refine avg_mono fun R => ?_
    simp only [ok]
    cases ev f (sampleChallenge R[0]) with
    | none => simp only [Option.elim, ex_const]; rw [ind_false (by simp), Rat.zero_mul]; exact Rat.le_refl
    | some ch =>
      obtain ⟨n, i⟩ := ch
      generalize ev f (publicKey w seed) = pk
      have h (salt z c aux α₁) : let t := simOut f pk (some (n, i)) i salt z c aux α₁
          t.1.salt = salt ∧ t.1.coms[e].get i[e].toNat = c[e] := by
        obtain ⟨-, h2, -, -, h5⟩ := copies_recompute f pk salt i z.toList c (aux.map fun a => (a.1, cut P a.2)) α₁
        exact ⟨h2, by simpa [simOut] using congrArg (·[e]) h5⟩
      simp only [ex_sim, indices, ex_pure, Option.elim, (h ..).1, (h ..).2, avg_const]
      rw [ind_true (by rfl), Rat.one_mul]
      refine avg_le fun salt => ?_
      rw [avg_vec_entry e fun c => avg fun r => ind (∃ g ∈ gs, com f salt e (r + g) = c), avg_comm]
      exact avg_le fun r => avg_image gs _
  rw [hs, Scheme.advZk]
  grind

theorem refusals : Refusals := by
  intro P F pk μ
  refine ⟨rfl, fun σ i hi hc => ?_⟩
  have hi : ev (othersOf F) (Mqom.deriveChallenge σ.id σ.nonce) = i := (yields_iff (f := othersOf F) (Mqom.det_deriveChallenge ..)).1 hi
  show ex F _ _ = _
  rw [ex_det (det_check ..), Scheme.check, ev_lift]
  generalize hG : (fun q => ev F _) = G
  have h1 : ev G ((deriveChallenge σ.id σ.nonce).lift fun q => ask (S := VerSig (O P) 2 256 1 256) (.other q)) = none := by
    rw [ev_lift, ← hG]
    show ev (othersOf F) _ = _
    rw [deriveChallenge, ev_bind, hi, ev_pure]
    cases i with
    | none => rfl
    | some i => simpa [Option.filter] using hc
  have : ev G (verify pk (some σ)) = false := by rw [verify, ev_bind, h1]; rfl
  exact ite_eq_right (by rw [show ev G ((scheme P).verify pk μ (some σ)) = false from this]; nofun)

theorem forgerCalls : ForgerCalls := by
  intro P A q qc qp pk S hA hc
  refine ⟨(Single.hashCalls S compactSim A q qp hA pk).1, ?_⟩
  have := (Single.otherCalls S compactSim A pk Call.counts qc qp hc (hA pk).2).1 0 (genCalls P + nodeCalls P + (leafCount P - 1))
    (fun R => show Calls (sampleChallenge R[0]) 0 by unfold sampleChallenge; exact calls_search ..) fun ch => ?_
  · rwa [Nat.zero_add] at this
  refine Calls.seq (p := sim pk ch) ?_ fun _ => Calls.last (by
    cases ch; trivial; exact size_shape (P := P) ▸ (calls_expandOpen ..).last)
  have hb : Calls (blockPair : Prog (O P) _) 0 := calls_block.skip fun _ => calls_block.last
  refine Calls.skip (by cases ch; exact calls_vec (atMost_bits _ _) _; trivial) fun i => calls_block.skip fun _ =>
    (calls_vec calls_block _).skip fun _ => (calls_vec hb _).skip fun _ => (calls_vec hb _).skip fun _ =>
    (calls_vec calls_block _).skip fun _ => Calls.last ?_
  refine ((calls_expandOpen ..).seq fun _ => (calls_equations _).seq fun _ => (calls_leavesWith ..).seq (m := 0) fun _ =>
    Calls.last (calls_tabulate (m := 0) fun _ => (calls_hash _ _).skip fun _ => Calls.last (calls_hash _ _).last)).mono ?_
  rw [size_shape, nodeCalls]; cases P <;> decide

theorem stringIgnored : StringIgnored := fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Selection.MqomOne
