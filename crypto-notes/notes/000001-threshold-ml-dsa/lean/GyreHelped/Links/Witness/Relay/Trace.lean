import GyreHelped.Engine.Witness.Relay.Key
import GyreHelped.Engine.Witness.Relay.Batch
/-! # The stages of an honest batch or key generation

When all helpers follow the protocol and each message is delivered as it was sent, a batch or a key generation goes through fixed stages
(`Trace`): at each stage all helpers stand at the same node of their plan, and what they send fixes the next record. Such stages exist
for key generation (`key_trace`) and for a signing batch (`sign_trace`), and the relay of the ideal game follows them (`Trace.ideal`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Polynomial GyreHelped.Engine GyreHelped.Engine.Witness
open Finset hiding image
variable {p : Setup} {L : Layer.LockField} {k : ℕ} {α β γ 𝕋 : Type} {Cw : Crew p L k}

section Defs
variable (F : Seats Cw α) (w : Own p L) (ω : Table p L) (O : Fix p L) (g : Fin p.M → β → α)
/-- Where helper `j`'s plan stands at the record. -/
abbrev nodeAt (D : Desk p k) (j : Fin p.M) : Plan k Fq α := F.node (w.tab ω (.inl j)) (Cw.proc w D j)
/-- What helper `j` sends at a dealing. -/
abbrev dealtBy (D : Desk p k) (c : Deal.Count) (j : Fin p.M) : List (List Fq) :=
  F.dealOut (w.tab ω (.inl j)) (Cw.proc w D j) j (w.stream Cw.run Cw.dealing D.cs.length (.inl j)) c
variable (Cw) in
/-- What helper `j` sends at a round of shows. -/
abbrev shownBy (D : Desk p k) (v : List (Show Fq)) (j : Fin p.M) : List (List Fq) := [v.mapIdx fun i y =>
  y.value - ((Cw.proc w D j).held (w.tab ω (.inl j)) Cw.dealing D.V (takesIn D.V - 1)).2 (coversUsed D.V + i)]
/-- The stages from the record `D` at the node `c` of the plan on polynomials to the pass with `b` at the record `D'`. -/
inductive Trace : Plan k Fq[X] β → Desk p k → β → Desk p k → Prop
  | pass {b D} : (∀ j, nodeAt F w ω D j = .pass (g j b)) → Trace (.pass b) D b D
  | deal {r n c D b D'} : (∀ j, ∃ c', nodeAt F w ω D j = .deal r n c') →
      Trace c (Cw.dealt D ⟨r, n⟩ (dealtBy F w ω D ⟨r, n⟩)) b D' → Trace (.deal r n c) D b D'
  | take {c D b D'} : D.gs.length < D.cs.length → (∀ j, ∃ c', nodeAt F w ω D j = .take c') → Trace c D.taken b D' → Trace (.take c) D b D'
  | echo {c D b D'} : (∀ j, ∃ c', nodeAt F w ω D j = .echo c' ∧ (∀ a, c = .pass a → c' = .pass (g j a)) ∧
        ((∀ a, c ≠ .pass a) → ∀ a, c' ≠ .pass a)) →
      Trace c { D.next .echoed with last := fun j => F.echoOut (w.tab ω (.inl j)) (Cw.proc w D j) } b D' → Trace (.echo c) D b D'
  | coin {t c D b D'} : (∀ j, ∃ c', nodeAt F w ω D j = .coin t c') → Trace (c (O (.coin (Cw.coinIn (Input.hashed D.V) t))))
      (D.next (.coin (O (.coin (Cw.coinIn (Input.hashed D.V) t))))) b D' → Trace (.coin t c) D b D'
  | list {v c D b D'} : (∀ y ∈ v, y.1.natDegree ≤ y.2 ∧ y.1.natDegree < p.M) →
      (∀ j, ∃ c', nodeAt F w ω D j = .list (v.map (Prod.map (evalAt (helperPt j)) id)) c') →
      Trace (c (v.map (·.1))) (D.next (.listed (v.map (·.1)))) b D' → Trace (.list v c) D b D'
  | sealed {v c D b D'} : (∀ y ∈ v, y.1.natDegree ≤ y.2 ∧ y.1.natDegree < p.M) →
      (∀ j, ∃ c', nodeAt F w ω D j = .sealed (v.map (Prod.map (evalAt (helperPt j)) id)) c') →
      Trace (c (v.map (·.1))) (D.next (.sealed (v.map (·.1)))) b D' → Trace (.sealed v c) D b D'
  | «show» {v c o D b D'} : (∀ j, ∃ c', nodeAt F w ω D j = .show (v.map (Show.map (evalAt (helperPt j)))) c') → o.length = v.length →
      lanesFrom k v.length (fun j => shownBy Cw w ω D (v.map (Show.map (evalAt (helperPt j)))) j) = o →
      Trace (c o) (D.next (.shown o)) b D' → Trace (.show v c) D b D'
end Defs

variable {F : Seats Cw α} {w : Own p L} {ω : Table p L} {O : Fix p L} {g : Fin p.M → β → α} {H : Bytes → Out} {E : Rho → Mat}
  {sl : Key.Slots L}

section Exists
variable (hp : p.Ok) (hO : ∀ z, Off (O (.coin z)))
  (Pl : Fin p.M → 𝕋 → Plan k Fq α) (ag : Fin p.M → 𝕋 → ℕ → ℕ → Prop) (tp : Fin p.M → Desk p k → 𝕋) (z : ℕ)
  (spec : ℕ → Deal.Count → Role p → Fin p.M → List Fq)
  (hat : ∀ D j, nodeAt F w ω D j = (Pl j (tp j D)).run D.V)
  (hag : ∀ D j, D.Good spec → ∀ k < D.gs.length, ag j (tp j D) k (D.cs.getD k ⟨0, 0⟩).random)
  (hdeal : ∀ (D : Desk p k) c, D.cs.length = D.gs.length →
    Sum.elim (fun i b => (dealtBy F w ω D c i).getD b.val []) Cw.hold = spec D.cs.length c)
  (hcov : ∀ D : Desk p k, D.Good spec → ∀ i < D.gs.length, z ≤ i → ∀ x < (D.cs.getD i ⟨0, 0⟩).cover,
    throughLanes k univ (fun j => ((Cw.proc w D j).held (w.tab ω (.inl j)) Cw.dealing D.V i).2 x) = 0)
include hp hO hat hag hdeal hcov in
theorem trace_exists {Φ : β → Prop} (c : Plan k Fq[X] β) : Flow p.M Φ c → ∀ (D : Desk p k) pend m, D.Books spec z pend m →
    (∀ j τ, (∀ k < D.gs.length, ag j τ k (D.cs.getD k ⟨0, 0⟩).random) →
      Twin (ag j τ) z (c.map (evalAt (helperPt j)) (g j)) ((Pl j τ).run D.V) D.gs.length pend m) →
    ∃ b D', Φ b ∧ Trace F w ω O g c D b D' := by
  induction c with
  | stop => exact fun h => h.elim
  | pass b => exact fun hc D pend m hb ht => ⟨b, D, hc, .pass fun j => (hat D j).trans (ht j _ (hag D j hb.1))⟩
  | deal r n c ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    have hpend : pend = none := (hn ⟨0, by have := hp.1.2.2.1; omega⟩).1
    have hlen := hb.2.1 hpend
    have keep (i : ℕ) (hi : i < D.gs.length) : (D.cs ++ [(⟨r, n⟩ : Deal.Count)]).getD i ⟨0, 0⟩ = D.cs.getD i ⟨0, 0⟩ :=
      List.getD_append _ _ _ _ (by omega)
    refine (ih hc (Cw.dealt D ⟨r, n⟩ (dealtBy F w ω D ⟨r, n⟩)) (some ⟨r, n⟩) m
      ⟨⟨?_, ?_, fun i hi => ?_⟩, by simp, fun c hc => ?_, fun hm => ?_⟩ fun j τ hτ => ?_).imp fun b => .imp fun D' h =>
        ⟨h.1, .deal (fun j => (hn j).2.imp fun _ e => e.1) h.2⟩
    · simpa [Crew.dealt, Engine.Witness.takesIn_snoc] using hb.1.1
    · simp [Crew.dealt, hlen]
    · exact (hb.1.2.2 i hi).trans (congrArg _ (keep i hi).symm)
    · obtain rfl := Option.some.inj hc
      exact ⟨by simp [Crew.dealt, hlen], by simp [Crew.dealt, ← hlen], (hdeal D _ hlen).trans (by rw [hlen]; rfl),
        by simp [Crew.dealt, hlen]⟩
    · obtain ⟨a1, a2⟩ := hb.2.2.2 hm
      refine ⟨a1, ?_⟩
      show coversUsed (D.V ++ [.dealt]) + m ≤ ((D.cs ++ [(⟨r, n⟩ : Deal.Count)]).getD (D.gs.length - 1) ⟨0, 0⟩).cover
      rw [keep _ (by omega), Hide.coversUsed_append_other _ _ (by simp) (by simp)]
      exact a2
    · obtain ⟨-, c', hc', h⟩ := ht j τ fun i hi => by rw [← keep i hi]; exact hτ i hi
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.dealt])) _ _ _
      rw [Plan.run_append, hc']
      exact h
  | take c ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    obtain ⟨-, cnt, -, hpend, -⟩ := hn ⟨0, by have := hp.1.2.2.1; omega⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb.2.2.1 cnt hpend
    refine (ih hc D.taken none (if D.gs.length < z then 0 else cnt.cover)
      ⟨⟨?_, ?_, fun i hi => ?_⟩, fun _ => by simp [Desk.taken, b4], by simp, fun hm => ?_⟩ fun j τ hτ => ?_).imp fun b => .imp fun D' h =>
        ⟨h.1, .take b1 (fun j => (hn j).imp fun _ ⟨_, e, _⟩ => e) h.2⟩
    · simpa [Desk.taken, Engine.Witness.takesIn_snoc] using hb.1.1
    · simp [Desk.taken, b4]
    · show (D.gs ++ [D.mail]).getD i _ = spec i (D.cs.getD i _)
      by_cases e : i < D.gs.length
      · rw [List.getD_append _ _ _ _ e]; exact hb.1.2.2 i e
      · obtain rfl : i = D.gs.length := by simp [Desk.taken] at hi; omega
        rw [b2, ← b3]; simp
    · split_ifs at hm ⊢ with h
      · cases hm
      · refine ⟨by simp [Desk.taken]; omega, ?_⟩
        simp [Desk.taken, coversUsed, ← b2]
    · obtain ⟨c', cnt', hc', e, h⟩ := ht j τ fun i hi => hτ i (by simp [Desk.taken]; omega)
      obtain rfl : cnt = cnt' := Option.some.inj (hpend.symm.trans e)
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.taken])) (D.gs ++ [D.mail]).length _ _
      rw [Plan.run_append, hc', List.length_append]
      exact h (b2 ▸ hτ D.gs.length (by simp [Desk.taken]))
  | echo c ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine (ih hc { D.next .echoed with last := fun j => F.echoOut (w.tab ω (.inl j)) (Cw.proc w D j) } pend m
      (hb.next (by simp) (by simp) _) fun j τ hτ => ?_).imp fun b => .imp fun D' h =>
        ⟨h.1, .echo (fun j => (hn j).imp fun c' e => ⟨e.1, ?_, fun no a q => ?_⟩) h.2⟩
    · obtain ⟨c', hc', h⟩ := ht j τ hτ
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.echoed])) _ _ _
      rw [Plan.run_append, hc']
      exact h
    · rintro a rfl; exact e.2
    · have := e.2
      subst q
      cases c <;> simp [Plan.map, Twin] at this no
  | coin t c ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine (ih _ (hc _ (hO (Cw.coinIn (Input.hashed D.V) t))) (D.next (.coin _)) pend m (hb.next (by simp) (by simp) _)
      fun j τ hτ => ?_).imp fun b => .imp fun D' h => ⟨h.1, .coin (fun j => (hn j).imp fun _ e => e.1) h.2⟩
    obtain ⟨c', hc', h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.coin _])) _ _ _
    rw [Plan.run_append, hc']
    exact h _
  | list v c ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine (ih _ hc.2 (D.next (.listed (v.map (·.1)))) pend m (hb.next (by simp) (by simp) _) fun j τ hτ => ?_).imp fun b =>
      .imp fun D' h => ⟨h.1, .list hc.1 (fun j => (hn j).imp fun _ e => e.1) h.2⟩
    obtain ⟨c', hc', h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.listed (v.map (·.1))])) D.gs.length _ _
    rw [Plan.run_append, hc']
    simpa using h _
  | sealed v c ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine (ih _ hc.2 (D.next (.sealed (v.map (·.1)))) pend m (hb.next (by simp) (by simp) _) fun j τ hτ => ?_).imp fun b =>
      .imp fun D' h => ⟨h.1, .sealed hc.1 (fun j => (hn j).imp fun _ e => e.1) h.2⟩
    obtain ⟨c', hc', h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.sealed (v.map (·.1))])) D.gs.length _ _
    rw [Plan.run_append, hc']
    simpa using h _
  | «show» v c ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat, List.length_map] at hn
    obtain ⟨-, -, hm, -⟩ := hn ⟨0, by have := hp.1.2.2.1; omega⟩
    obtain ⟨hv, hc⟩ := hc
    have e := lanesFrom_eq hp hv (cv := fun j i => ((Cw.proc w D j).held (w.tab ω (.inl j)) Cw.dealing D.V (takesIn D.V - 1)).2
      (coversUsed D.V + i)) fun i hi => by
        obtain ⟨a1, a2⟩ := hb.2.2.2 (by omega)
        rw [← hb.1.1]
        exact hcov D hb.1 _ (by omega) (by omega) _ (by omega)
    generalize ho : (v.map fun y => toLanes k y.value) = o at hc e
    have hlen : o.length = v.length := by rw [← ho, List.length_map]
    refine (ih _ hc (D.next (.shown o)) pend (m - v.length)
      ⟨⟨by simpa [Desk.next, Engine.Witness.takesIn_snoc] using hb.1.1, hb.1.2⟩, hb.2.1, hb.2.2.1, fun h => ?_⟩ fun j τ hτ => ?_).imp fun b =>
      .imp fun D' h => ⟨h.1, .show (fun j => (hn j).imp fun _ e => e.1) hlen e h.2⟩
    · obtain ⟨a1, a2⟩ := hb.2.2.2 (by omega)
      refine ⟨a1, ?_⟩
      show coversUsed (D.V ++ [.shown o]) + _ ≤ (D.cs.getD (D.gs.length - 1) _).cover
      rw [Hide.coversUsed_append_shown]; omega
    obtain ⟨c', hc', -, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.shown o])) D.gs.length _ _
    rw [Plan.run_append, hc']
    simpa [hlen] using h o (by simpa using hlen)
end Exists

/-- **The relay of the ideal game follows the stages.** -/
theorem Trace.ideal (hF : F.Steps E sl w) (hp : p.Ok) (gs : β → γ) {c D b D'} (h : Trace F w ω O g c D b D') {s : Engine.State p L}
    (hs : F.Holds w s D) : Must O H E sl ω (Cw.drive E sl w (c.map (fun _ => ()) gs) D) s fun _ s' => F.Holds w s' D' := by
  have tab {D : Desk p k} {j : Fin p.M} (hj : j ∉ p.Ch) {c : Plan k Fq α} (h : nodeAt F w ω D j = c) : F.node ω (Cw.proc w D j) = c := by
    rwa [nodeAt, Own.tab_honest hj] at h
  induction h generalizing s with
  | pass => exact hs
  | @deal r n c D b D' hn _ ih =>
    refine (hF.askAll (D' := Cw.dealt D ⟨r, n⟩ fun _ => []) hs _ (dealtBy F w ω D ⟨r, n⟩) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, _, h2, _⟩ => e ▸ ih h2
    obtain ⟨c', hc⟩ := hn j
    rw [proc_dealt]
    exact (hF.deal O _ s₁ n' D j _ _ _ _ hx hc).mono fun y h => ⟨h.1, h.2, trivial⟩
  | @take c D b D' _ hn _ ih =>
    refine (hF.tellAll (D' := D.taken) hs _ fun j hj s₁ _ hx => ?_).bind fun ys s₁ ⟨_, h2⟩ => ih h2
    obtain ⟨c', hc⟩ := hn j
    rw [proc_taken]
    exact hF.take O _ s₁ _ D j _ _ _ hx (tab hj hc)
  | @echo c D b D' hn _ ih =>
    refine (hF.askAll (D' := D) hs _ (fun j => F.echoOut (w.tab ω (.inl j)) (Cw.proc w D j)) (fun j s => (j, F.echo D.V) ∈ s.said)
      (fun j _ _ h h' => h.2.1 _ h') fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, h3⟩ => ?_
    · obtain ⟨c', hc, -⟩ := hn j
      exact (hF.say O _ s₁ n' D j _ hx hc).mono fun y h => ⟨h.1, h.2.1, h.2.2.1⟩
    refine (hF.tellAll (D' := D.next .echoed) h2 _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => e ▸ ih h5
    obtain ⟨c', hc, -⟩ := hn j
    exact hF.pass O _ s₂ _ D j _ hx (tab hj hc) fun a ha => ho.2.1 _ (h3 a ha)
  | @coin t c D b D' hn _ ih =>
    refine must_bind.2 ?_
    show Must O H E sl ω (Cw.tellAll (fun _ => .toss) >>= fun _ => Cw.drive E sl w ((c (O (.coin (Cw.coinIn (Input.hashed D.V) t)))).map _ gs)
      (D.next (.coin (O (.coin (Cw.coinIn (Input.hashed D.V) t)))))) s _
    refine (hF.tellAll hs _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ih h5
    obtain ⟨c', hc⟩ := hn j
    exact hF.toss O _ s₂ _ D j _ _ hx (tab hj hc)
  | @list v c D b D' hv hn _ ih =>
    refine (hF.askAll (D' := D) hs _ (fun j => [ptsOf v j]) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, _⟩ => ?_
    · obtain ⟨c', hc⟩ := hn j
      exact (hF.sendList O _ s₁ n' D j _ _ hx hc).mono fun y h => ⟨by rw [h.1, List.map_map]; rfl, h.2, trivial⟩
    subst e
    simp only [List.headD_cons, List.length_map, polysOf_ptsOf hp hv]
    refine (hF.tellAll (D' := D.next (.listed (v.map (·.1)))) h2 _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ih h5
    obtain ⟨c', hc⟩ := hn j
    have := hF.lists O _ s₂ _ D j _ _ _ hx (tab hj hc) (opens_ptsOf hv j)
    rwa [List.length_map, polysOf_ptsOf hp hv] at this
  | @sealed v c D b D' hv hn _ ih =>
    refine (hF.askAll (D' := D) hs _ (fun j => [ptsOf v j]) (fun j s => (j, F.sealOf D.V (ptsOf v j)) ∈ s.said)
      (fun j _ _ h h' => h.2.1 _ h') fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, h3⟩ => ?_
    · obtain ⟨c', hc⟩ := hn j
      have := hF.sendSealed O _ s₁ n' D j _ _ hx hc
      rw [List.map_map] at this
      exact this.mono fun y h => ⟨h.1, h.2.1, h.2.2.1⟩
    subst e
    simp only [List.headD_cons, List.length_map, polysOf_ptsOf hp hv]
    refine (hF.tellAll (D' := D.next (.sealed (v.map (·.1)))) h2 _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ih h5
    obtain ⟨c', hc⟩ := hn j
    have := hF.sealed O _ s₂ _ D j _ _ _ hx (tab hj hc) (opens_ptsOf hv j) fun a ha => ho.2.1 _ (h3 a ha)
    rwa [List.length_map, polysOf_ptsOf hp hv] at this
  | @«show» v c o D b D' hn hlen e _ ih =>
    refine (hF.askAll (D' := D) hs _ (fun j => shownBy Cw w ω D (v.map (Show.map (evalAt (helperPt j)))) j) (fun _ _ => True)
      (fun _ _ _ _ _ => trivial) fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e', h1, h2, _⟩ => ?_
    · obtain ⟨c', hc⟩ := hn j
      exact (hF.sendShow O _ s₁ n' D j _ _ hx hc).mono fun y h => ⟨h.1, h.2, trivial⟩
    subst e'
    simp only [List.length_map]
    rw [e]
    refine (hF.tellAll (D' := D.next (.shown o)) h2 _ fun j hj s₂ _ hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ih h5
    obtain ⟨c', hc⟩ := hn j
    exact hF.shown O _ s₂ _ D j _ _ _ hx (tab hj hc) (by simpa using hlen)

attribute [local irreducible] Key.plan in
/-- **The stages of key generation**, on a table on which batch 1 draws `k`. -/
theorem key_trace (hp : p.Ok) (hd : sl.d ≤ 32) (hO : ∀ z, Off (O (.coin z))) {r : Run p} {k : Gyre.Circuit.KeyDraw}
    (hk : DrawsKey (w.lanes ω 1 r (.inr ()) 1) k) (ns : Fin p.M → ℕ) {hold : Fin p.N → Fin p.M → List Fq}
    (hh : ∀ i, hold i = formSpec sl w ω r (.inr i)) : ∃ c o D, c.map (fun _ => ()) (Key.Held.map fun _ => ()) = keySkeleton p E sl ∧
      KeptFor sl E p.h k (w.key ω r) (formsP sl w ω r) o ∧
      Trace (keySeats E sl r ns hold) w ω O (fun j => Key.Held.map (evalAt (helperPt j))) c Desk.empty o D := by
  have hg {D : Desk p 1} (hD : D.Good (keySpec sl w ω r)) {k : ℕ} (hk : k < D.gs.length) (h0 : k ≠ 0) (i j : Fin p.M) :
      D.gs.getD k (fun _ _ => []) (.inl i) j = Deal.sent ⟨p.M, p.h, 1⟩ (D.cs.getD k ⟨0, 0⟩) (w.among ω r (.inr ()) k) i j := by
    rw [hD.2.2 k hk]; exact if_neg h0
  refine ⟨_, (trace_exists (F := keySeats E sl r ns hold) hp hO (𝕋 := Key.Forms Fq p.N p.M L.ℓ sl.d × (ℕ → ℕ → Fq))
    (fun j τ => .deal 0 0 (Key.plan sl p.N p.M p.h p.levels E (pubAt j) τ.1 (τ.2 1) (τ.2 2) (τ.2 3) (τ.2 4)))
    (fun j τ k m => if k = 0 then (formsP sl w ω r).map (evalAt (helperPt j)) = τ.1
      else ∀ u < m, (w.tape ω 1 r (.inr ()) k u).eval (helperPt j) = τ.2 k u)
    (fun j D => (((keyCrew r ns hold).proc w D j).forms sl (w.tab ω (.inl j)) D.V,
      fun k => (((keyCrew r ns hold).proc w D j).held (w.tab ω (.inl j)) (.inr ()) D.V k).1)) 1 (keySpec sl w ω r)
    (fun _ _ => rfl) (fun D j hD k hk => ?_) (fun D c hc => ?_)
    (fun D hD k hk h1 x hx => proc_covers keyCrew_base hk (hk.trans_le hD.2.1) (hg hD hk (by omega)) (hD.1 ▸ hk) (geo_ok hp) hx) _
    (flow_key hp hd (formsP_for hp) (w.tape ω 1 r (.inr ())) (fun k x => tapePoly_natDegree (geo_ok hp) _ x) hk) Desk.empty none 0
    ⟨⟨rfl, le_rfl, fun _ h => (by cases h)⟩, fun _ => rfl, fun _ h => (by cases h), fun h => (by cases h)⟩ fun j τ _ => ?_).imp
    fun o => .imp fun D h => ⟨skeleton_key (formsP sl w ω r) (w.tape ω 1 r (.inr ())), h⟩⟩
  · split_ifs with h0
    · subst h0; exact (proc_forms hp hD hk j).symm
    · exact fun u hu => (proc_tape keyCrew_base hk (hk.trans_le hD.2.1) (hg hD hk h0) (hD.1 ▸ hk) (geo_ok hp) j hu).symm
  · funext a b
    rcases a with i | i
    swap; · exact congrFun (hh i) b
    have hl : ((keyCrew (L := L) r ns hold).proc w D i).dealNamed.length = D.cs.length := by simp [Crew.proc]
    show (keyDealOut sl _ _ i _ c).getD b.val [] = if D.cs.length = 0 then _ else _
    unfold keyDealOut
    rw [hl]
    split_ifs with h0
    · rw [Key.getD_map_finRange, formSpec, if_neg (by simp), formsSent]
      congr 1
      exact funext fun b => h0 ▸ proc_dealing (w := w) (ω := ω) keyCrew_base D i (.inl b)
    · exact proc_sent keyCrew_base D c i b
  · rw [show (Plan.deal 0 0 _).map (evalAt (helperPt j)) (Key.Held.map (evalAt (helperPt j))) = _ from
      congrArg (Plan.deal 0 0) (Key.plan_natural Check.natural (evalAt (helperPt j)) sl p.N p.M p.h p.levels E (lanePoly 1) _ _ _ _ _)]
    exact twin_key sl p.N p.M p.h p.levels E (pubAt j) _ τ.1 (fun k => evalAt (helperPt j) ∘ w.tape ω 1 r (.inr ()) k) τ.2 _
      (fun m h => (if_pos rfl).mp h) fun k m hk h => (if_neg (by omega)).mp h

attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
/-- **The stages of a signing batch** of one group. -/
theorem sign_trace (hp : p.Ok) (hO : ∀ z, Off (O (.coin z))) {rid : Rid p} (ht : rid.task.val = 1) (pk : Rho × Vec 6 Fq) :
    ∃ c o D, c.map (fun _ => ()) (fun o b => (o b).map fun _ => ()) = signOn (0 : _ →ₗ[Fq] Unit) rid.task (E pk.1) 0 0 ∧
      OutsFor p.D₀ (Circuit.groups LinearMap.id rid.task.val (E pk.1) (w.lanes ω p.κ rid.run (ridDealing rid) 0)).run.2 o ∧
      Trace (signSeats E rid pk) w ω O (fun j o b => (o b).map (evalAt (helperPt j))) c Desk.empty o D := by
  have hb (j : Fin p.M) : ((signCrew (L := L) rid pk).base j).party = .inl j ∧ ((signCrew (L := L) rid pk).base j).run =
    (signCrew (L := L) rid pk).run := ⟨rfl, rfl⟩
  let τP (k : ℕ) : ℕ → Fq[X] := w.tape ω p.κ rid.run (ridDealing rid) k
  refine ⟨_, (trace_exists (F := signSeats E rid pk) hp hO
    (fun j (τ : ℕ → ℕ → Fq) => signOn (pubAt j) rid.task (E pk.1) (τ 0) (τ 1))
    (fun j τ k m => ∀ u < m, (evalAt (helperPt j) ∘ τP k) u = τ k u)
    (fun j D k => (((signCrew rid pk).proc w D j).held (w.tab ω (.inl j)) (ridDealing rid) D.V k).1) 0
    (fun k c => Sum.elim (fun i b => Deal.sent ⟨p.M, p.h, p.κ⟩ c (w.among ω rid.run (ridDealing rid) k) i b) fun _ _ => [])
    (fun D j => (signSeats_node rid pk D j).trans (signAt_proc rid pk D j _)) (fun D j hD k hk u hu => ?_)
    (fun D c hD => ?_) (fun D hD k hk _ x hx => ?_) _
    (flow_sign hp rid.task ht (E pk.1) (τP 0) (τP 1) (tapePoly_natDegree (g := ⟨p.M, p.h, p.κ⟩) hp.1 _)
      (tapePoly_natDegree (g := ⟨p.M, p.h, p.κ⟩) hp.1 _)) Desk.empty none 0
    ⟨⟨rfl, le_rfl, by simp [Desk.empty]⟩, fun _ => rfl, by simp, by simp⟩
    fun j τ _ => twin_start rid.task (E pk.1) τP j τ).imp fun o => .imp fun D h => ⟨skeleton_sign rid.task (E pk.1) (τP 0) (τP 1), h⟩⟩
  · exact (proc_tape hb hk (hk.trans_le hD.2.1) (fun i j => congrFun (congrFun (hD.2.2 k hk) (.inl i)) j) (hD.1 ▸ hk) hp.1 j hu).symm
  · funext a b
    rcases a with i | i
    · have e : ((signCrew (L := L) rid pk).proc w D i).dealNamed.length = D.cs.length := by simp [Crew.proc]
      have := proc_sent (w := w) (ω := ω) hb D c i b
      simp only [dealtBy, signSeats, Sum.elim_inl, e]
      exact this
    · rfl
  · exact proc_covers hb hk (hk.trans_le hD.2.1) (fun i j => congrFun (congrFun (hD.2.2 k hk) (.inl i)) j) (hD.1 ▸ hk) hp.1 hx
end GyreHelped.Links.Witness
