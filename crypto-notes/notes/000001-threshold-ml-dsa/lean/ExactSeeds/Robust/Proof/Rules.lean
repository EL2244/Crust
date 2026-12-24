import ExactSeeds.Robust.Proof.RulesCore
/-! # The facts on the bookkeeping, approval, one request and one reader -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (topsIn_of)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

theorem grows : Grows := fun _ _ _ _ _ _ _ _ h _ _ _ k => k.mono h.keeps
theorem first_shape {r : Request Γ} {v a g} (e : stepAt E r v = .reveal .first a g) : Shape r v a g := shape_of e rfl
theorem LowRows.sent {r v a} (h : LowRows C T st r v a) : 2 * Γ.f + 1 ≤ #r.O ∧ Sent C st r (v.take 4) :=
  let ⟨_, _, _, _, _, _, _, _, c, _, s, _⟩ := h; ⟨c, s⟩
section Facts
variable (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach C cap E T st)
include V hC h
/-- A batch may carry a kept part only if Shift never ran on the nonce of an attempt on it. -/
theorem Reach.unread {b B a y} (m : MayGo C cap st b B) (hy : y ∈ partsOf B.req .kept) (pa : PartOf st .kept a y) :
    st.errors a true = none := h.errors.unread V hC h.items h.runs m hy pa
theorem Reach.facts : Facts C cap E T st where
  passed b p := ⟨h.batches.passed p, fun s => (h.batches.spoiled s).2 p⟩
  go b B m := by
    have hr := reqOf_eq m.1
    obtain ⟨i, hi, jn, f⟩ := (MayGo.joined m).fits V hC h.items hr
    refine ⟨f.nodup, fun k x hx => ?_, fun x hx a o => ?_, fun x hx b' g n => ?_⟩
    · split_ifs with e
      exacts [f.new k x hx e, (f.old k x hx e).2.2]
    · obtain ⟨c, p⟩ := (h.owners V hC).freed hi o (.inr ⟨b, jn, MayGo.not_going m, _, hr, hx⟩)
      exact ⟨c, p, h.unread V hC m hx ((h.owners V hC).part o).2⟩
    · obtain rfl := (h.core V hC).fresh V hC (MayGo.joined m) (h.batches.going g) ⟨_, hr, hx⟩ n
      exact MayGo.not_going m g
  settle i r hi m a ha := by
    have part (ia : IsAttempt st a) : ∃ y, PartOf st .kept a y :=
      let ⟨q, hq, l⟩ := ia; ⟨_, q, hq, List.getElem?_eq_getElem (by simpa [partsOf] using l)⟩
    obtain ⟨⟨p, ia, -⟩, bd, -⟩ := (h.runs i).ready (MayStart.ready m a ha)
    exact ⟨p, ia, (part ia).imp fun y pa => (h.owners V hC).bound hi (bd y pa)⟩
  chain r r' v v' a := one_chain V hC h.runs
  settled r v := h.settles.sent V hC h.runs
  low r v a g k e := by
    obtain ⟨_, _, _, _, _, _, -, l, -⟩ := low_shape e
    obtain ⟨j, S⟩ := k.static h.runs
    exact ⟨(low_back (h.passes V hC) h.runs k e).1, _, List.getElem?_eq_getElem l, (S.gate _ (List.getElem_mem l)).2⟩
  band r v a g D k e := by
    obtain ⟨u, y, w1, rfl, e1, -, e2, hd, bn, rfl⟩ := step_band e
    have p : u <+: u ++ [.low y, .tick, .pass] := by simp
    have e1 := stepAt_of p e1 (by simp)
    obtain ⟨a1, a2, a3⟩ := second_back (h.passes V hC) h.runs k e1 (stepAt_of (by simp) e2 (by simp))
    rw [topsIn_of p hd]
    exact ⟨a1.append p, a2.append p, u, y, rfl, e1, a3, rfl, bn⟩
  release r v a k e := by
    obtain ⟨u, y, w1, g, e1, -, e2, hd, ns, c⟩ := step_release e
    have p2 : u ++ [.low y, .tick, .pass] <+: v := by rcases c with ⟨rfl, -⟩ | ⟨m, rfl, -⟩ <;> simp
    have p1 : u ++ [.low y] <+: v := List.IsPrefix.trans (by simp) p2
    have p : u <+: v := (List.prefix_append _ _).trans p1
    have e1 := stepAt_of p e1 (by simp)
    obtain ⟨a1, a2, a3⟩ := second_back (h.passes V hC) h.runs (k.take p2) e1
      (stepAt_of (List.IsPrefix.trans (by simp) p2) e2 (by simp))
    rw [topsIn_of p hd]
    refine ⟨a1.append p, a2.append p, g, u, y, p1, e1, a3, ns, c.imp And.right ?_⟩
    rintro ⟨m, rfl, -, e3, -, e4, bp⟩
    exact ⟨_, m, _, p2, stepAt_of p2 e3 (by simp), third_back (h.passes V hC) (g := g) (by simpa using k)
      (by simpa using stepAt_of (by simp) e4 (by simp)), bp⟩
  oneGate r r' v v' a a' g g' := (h.core V hC).oneGate V hC
  oneReader r r' v v' a a' g g' k k' e e' eq := by
    obtain ⟨rfl, rfl, -⟩ := (h.core V hC).oneReader V hC k k' e e' eq
    rfl
  audit j l hl y hy := let ⟨a, b, _⟩ := (h.audits j).audits l hl y hy; ⟨a, b⟩
end Facts
theorem rules : Rules := fun _ _ _ _ _ _ _ V hC h => h.facts V hC
theorem approved : Approved := always_of_core fun _ _ _ _ _ _ _ _ K _ hm => K.settles.signed hm
theorem oneRequest : OneRequest := always_of_core fun _ _ _ _ _ _ V hC K =>
  ⟨fun _ _ _ => quorum_one V hC K.runs, fun _ _ => ⟨fun e => let ⟨_, r, _, _, m, a, q⟩ := K.settles.source e; ⟨r, q, a, m⟩,
    fun ⟨_, q, a, m⟩ => m ▸ K.settles.quorum V hC K.runs q _ a⟩⟩
/-- A gate that is read, in the words of the bookkeeping. -/
theorem ReadsGate.holds {H pk x y} (h : ReadsGate H C pk st x y) : ∃ r v a g, Holds C st r v ∧
    stepAt (hintOf H pk) r v = .low a g ∧ r.attempts[a]? = some x ∧ r.gates[g]? = some y := by
  obtain ⟨j, hj, z, hz, v, c, a, g, p, e, s, k⟩ := h
  rw [challenges_eq pk (hash := LowerBounds.Exact.fixedHash H) (H := H) fun _ => rfl] at e
  cases e
  exact ⟨z.req, v, a, g, ⟨j, hj, z, hz, rfl, p⟩, s, k⟩
theorem oneReader : OneReader := always_of_core fun _ _ _ _ _ _ V hC K => by
  refine ⟨fun x y x' y' h h' => ?_, K.owned, fun b b' B hB B' hB' g g' x n n' => ?_, fun j => (K.audits j).once⟩
  · obtain ⟨r, v, a, g, k, e, hx, hy⟩ := ReadsGate.holds h
    obtain ⟨r', v', a', g', k', e', hx', hy'⟩ := ReadsGate.holds h'
    refine ⟨fun c => ?_, fun c => ?_⟩
    · obtain ⟨rfl, -, rfl⟩ := K.oneGate V hC k k' e e' (by rw [hx, hx', c])
      exact Option.some.inj (hy.symm.trans hy')
    · obtain ⟨rfl, rfl, -⟩ := K.oneReader V hC k k' e e' (by rw [hy, hy', c])
      exact Option.some.inj (hx.symm.trans hx')
  · exact K.fresh V hC (K.batches.going ⟨B, hB, g⟩) (K.batches.going ⟨B', hB', g'⟩) ⟨_, reqOf_eq hB, n⟩ ⟨_, reqOf_eq hB', n'⟩
end ExactSeeds.Robust.Proof
