import Sylvanite.Proof.Math.Final.PlayedExact
import Sylvanite.Proof.Math.Final.World
/-! POPRIV1 from the simulation of clients. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {X : S.ClientSim}
  {M : Model Q R} {α : Type} {H : ∀ q, R q} {ok : (∀ q, R q) → Prop}

/-- The challenger of POPRIV1 together with the servers. -/
noncomputable def transServers (S : Scheme Q R Leak) (b : Bool) :
    ∀ q : Pop1, Unit × S.Servers → Comp Q R (q.Ans Leak × Unit × S.Servers)
  | .srv q, s => (fun o => (o.1, (), o.2)) <$> S.servers q s.2
  | .trans i t x₀ x₁, s => if ¬ SameLengths x₀ x₁ then .pure (none, s) else do
    let (r, s) ← S.servers (.session i t (if b then x₁ else x₀) true) s.2
    let (r', s) ← S.servers (.session i t (if b then x₀ else x₁) true) s
    pure (some ((r.1, r.2.1, r.2.2.1), (r'.1, r'.2.1, r'.2.2.1), inOrder b r.2.2.2 r'.2.2.2), (), s)

theorem real_trans (b : Bool) (A : M.Adv Pop1 (Pop1.Ans Leak) α) :
    S.real (Prod.fst <$> wrap (trans b) A ()) =
      M.run (Prod.fst <$> serve (S.transServers b) A ((), {})) := by
  unfold real
  rw [serve_map, serve_wrap_of _ _ (S.transServers b)]
  · simp only [run_map', PMF.map_comp]; rfl
  · rintro (q | ⟨i, t, x₀, x₁⟩) ⟨⟨⟩, s⟩
    · simp [trans, transServers, map_def]
    · by_cases e : SameLengths x₀ x₁ <;> simp [trans, transServers, map_def, e]

theorem allGenerated_trans (hd : S.Derives H) (b q) (s : Unit × S.Servers)
    (hs : S.AllGenerated H s.2) :
    ∀ o ∈ ((S.transServers b q s).eval H).support, S.AllGenerated H o.2.2 := by
  intro o ho
  rcases q with q | ⟨i, t, x₀, x₁⟩ <;> simp only [transServers] at ho
  · simp only [eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    exact allGenerated_step hd _ _ hs o ho
  · split at ho
    · simp at ho; subst ho; exact hs
    · simp only [eval_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨a, ha, c, hc, ho⟩ := ho
      simp at ho; subst ho
      exact allGenerated_step hd _ _ (allGenerated_step hd _ _ hs a ha) c hc

theorem trans_swap {val} (h : S.OutLaw X false val H) (q) (s : Unit × (S.simd X false).Servers)
    (hs : S.AllGenerated H s.2) : (((S.simd X false).transServers false q s).eval H) =
      (((S.simd X false).transServers true q s).eval H) := by
  rcases q with q | ⟨i, t, x₀, x₁⟩
  · rfl
  by_cases e : SameLengths x₀ x₁ <;> simp only [transServers, e, not_true, not_false_iff, if_true,
    if_false, servers, onKey, Bool.false_eq_true, map_def, bind_assoc']
  rcases hk : s.2.keys[i]? with _ | _ | k
  · simp [hk, inOrder]
  · simp [hk, inOrder]
  have hm := hs k (List.mem_of_getElem? hk)
  have e0 : ((S.simd X false).session k.1 k.2 t x₀).eval H = _ := eval_session h hm t x₀
  have e1 : ((S.simd X false).session k.1 k.2 t x₁).eval H = _ := eval_session h hm t x₁
  rw [← show _ = _ from e] at e1
  simp only [bind_assoc', pure_def, pure_bind', hk, eval_bind, e0, e1, PMF.bind_map, eval_pure,
    Function.comp_def]
  congr 1; funext r; congr 1; funext r'
  cases r.2.2.2 <;> cases r'.2.2.2 <;> rfl

/-- With simulated clients the order of the two sessions does not show. -/
theorem popriv1_simulated (hM : M.Pointwise ok) (hd : ∀ H, ok H → S.Derives H)
    (h : ∀ H, ok H → ∃ val, S.OutLaw X false val H) (A : M.Adv Pop1 (Pop1.Ans Leak) α) :
    (S.simulated X false).real (Prod.fst <$> wrap (trans false) A ()) =
      (S.simulated X false).real (Prod.fst <$> wrap (trans true) A ()) := by
  rw [real_trans, real_trans]
  exact serve_congr (h := (S.simd X false).transServers false)
    (h' := (S.simd X false).transServers true) hM (fun H s => S.AllGenerated H s.2)
    (fun H hH => allGenerated_trans (S := S.simd X false) (hd H hH) false)
    (fun H hH q s hs => (h H hH).elim fun _ a => trans_swap a q s hs) A fun _ _ h => by cases h

/-- A weight on the servers' calls, with `n` for a pair of sessions. -/
def Pop1.weight (w : Srv → ℕ) (n : ℕ) : Pop1 → ℕ
  | .srv q => w q
  | .trans .. => n

/-- As `SrvBound`; a pair counts as two sessions. -/
structure Pop1Bound (A : M.Adv Pop1 (Pop1.Ans Leak) α) (qH qK qU qE qF qV qS qN : ℕ) : Prop where
  hash : Hashes A qH
  key : Calls A (Pop1.weight Srv.wKey 0) qK
  upkeep : Calls A (Pop1.weight Srv.wUpkeep 0) qU
  eval : Calls A (Pop1.weight Srv.wEval 0) qE
  value : Calls A (Pop1.weight Srv.wValue 0) qF
  check : Calls A (Pop1.weight Srv.wCheck 0) qV
  session : Calls A (Pop1.weight Srv.wSession 2) qS
  finish : Calls A (Pop1.weight Srv.wFinish 0) qN

variable {cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ}

theorem calls_trans {w : Srv → ℕ} {a : ℕ} (hw : ∀ i t xs s, w (.session i t xs s) = a) (b q u) :
    Calls (trans (M := M) (Leak := Leak) b q u) w (Pop1.weight w (a + a) q) := by
  rcases q with q | ⟨i, t, x₀, x₁⟩ <;> simp only [trans]
  · exact (Calls.call _ _).map _
  · split
    · exact .pure ..
    · exact ((Calls.call _ _).bind fun _ => (Calls.call _ _).bind (m := 0) fun _ => .pure ..).mono
        (by simp [hw, Pop1.weight])

theorem Pop1Bound.srv {A : M.Adv Pop1 (Pop1.Ans Leak) α} (h : Pop1Bound A qH qK qU qE qF qV qS qN)
    (b : Bool) : SrvBound (Prod.fst <$> wrap (trans b) A ()) qH qK qU qE qF qV qS qN where
  hash := (Hashes.wrap (w := fun _ => 0) (fun q u => by
    rcases q with q | ⟨i, t, x₀, x₁⟩ <;> simp only [trans]
    · exact (Hashes.call _).map _
    · split
      · exact .pure ..
      · exact (Hashes.call _).bind (m := 0) fun _ => (Hashes.call _).bind (m := 0) fun _ => .pure ..)
    h.hash (Calls.zero A) _).map _
  key := (Calls.wrap (calls_trans (a := 0) (fun _ _ _ _ => rfl) b) h.key _).map _
  upkeep := (Calls.wrap (calls_trans (a := 0) (fun _ _ _ _ => rfl) b) h.upkeep _).map _
  eval := (Calls.wrap (calls_trans (a := 0) (fun _ _ _ _ => rfl) b) h.eval _).map _
  value := (Calls.wrap (calls_trans (a := 0) (fun _ _ _ _ => rfl) b) h.value _).map _
  check := (Calls.wrap (calls_trans (a := 0) (fun _ _ _ _ => rfl) b) h.check _).map _
  session := (Calls.wrap (calls_trans (a := 1) (fun _ _ _ _ => rfl) b) h.session _).map _
  finish := (Calls.wrap (calls_trans (a := 0) (fun _ _ _ _ => rfl) b) h.finish _).map _

/-- **POPRIV1** costs two simulations. -/
theorem popriv1_le {ε} (hM : M.Pointwise ok) (hd : ∀ H, ok H → S.Derives H)
    (h : ∀ H, ok H → ∃ val, S.OutLaw X false val H) (hs : S.SimCore X M ε)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) {A : M.Adv Pop1 (Pop1.Ans Leak) Bool}
    (hA : Pop1Bound A qH qK qU qE qF qV qS qN) :
    S.popriv1Adv A ≤ 2 * ε
      (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS (qS + qN) := by
  have a := real_sim hs hC (hA.srv false)
  rw [popriv1_simulated hM hd h] at a
  exact (adv_le_of_close (a.trans (real_sim hs hC (hA.srv true)).symm)).trans_eq (two_mul _).symm

theorem popriv1_le_honest {ε reply again} (hM : M.Pointwise ok) (hd : ∀ H, ok H → S.Derives H)
    (h : ∀ H, ok H → S.HonestLaws X reply again H) (hs : S.SimCore X M ε)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) {A : M.Adv Pop1 (Pop1.Ans Leak) Bool}
    (hA : Pop1Bound A qH qK qU qE qF qV qS qN) :
    S.popriv1Adv A ≤ 2 * ε
      (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS (qS + qN) :=
  popriv1_le hM hd (fun H hH => (h H hH).outLaw.imp fun _ a => a.1) hs hC hA

end Sylvanite.Final.Scheme
