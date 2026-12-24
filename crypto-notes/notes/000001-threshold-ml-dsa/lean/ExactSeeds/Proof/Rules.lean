import ExactSeeds.Proof.RulesPass
import ExactSeeds.Proof.RulesGates
/-! # The facts on the bookkeeping, and approval of signed messages -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ.N τ} {j : Fin Γ.N}

theorem grows : Grows := fun _ _ _ _ _ _ _ _ h _ _ _ ⟨_, hx, e⟩ =>
  let ⟨x', h', k⟩ := h.keeps.mem_runs hx; ⟨x', h', k.1.trans e.1, k.2.1 e.2.1, e.2.2.trans k.2.2.1⟩
theorem low_shape {r : RunReq Γ.N} {v a g} (e : stepAt Γ E r v = .low a g) : Shape Γ r v a g := shape_of e rfl
theorem first_shape {r : RunReq Γ.N} {v a g} (e : stepAt Γ E r v = .verdict .first a g) : Shape Γ r v a g := shape_of e rfl
theorem LowRows.sent {r v a} (h : LowRows Γ C T st r v a) : #r.O = Γ.T ∧ Sent Γ C st r (v.take 4) :=
  let ⟨_, _, _, _, _, _, _, _, c, _, s, _⟩ := h; ⟨c, s⟩
/-- Two runs of a party that have spent one gate are one run. -/
theorem Gates.same (G : Gates E st j) {r r' u u' g g' y} (h : HasSent Γ st j r u) (h' : HasSent Γ st j r' u')
    (s : Spends Γ r (stepAt Γ E r u) g) (s' : Spends Γ r' (stepAt Γ E r' u') g') (hy : r.gates[g]? = some y)
    (hy' : r'.gates[g']? = some y) : r = r' ∧ ∃ w, u <+: w ∧ u' <+: w := by
  obtain ⟨x, hx, rfl, -, p⟩ := h
  obtain ⟨x', hx', rfl, -, p'⟩ := h'
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  obtain ⟨n', hx'⟩ := List.getElem?_of_mem hx'
  obtain rfl := G.once hx hx' ⟨u, g, p, s, hy⟩ ⟨u', g', p', s', hy'⟩
  obtain rfl : x = x' := by simpa [hx] using hx'
  exact ⟨rfl, _, p, p'⟩
section Facts
variable (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach Γ C cap E T st)
include V hC h
/-- A batch may carry a kept part only if Shift never ran on the nonce of an attempt on it. -/
theorem Reach.unread {b B a y} (m : MayGo Γ C cap st b B) (hy : y ∈ partsOf B.req .kept) (pa : PartOf st .kept a y) :
    st.errors a true = none := by
  by_contra e
  obtain ⟨r, i, w, s, φ, c, sn, hi, z⟩ := h.errors a e
  obtain ⟨j, hj, hc⟩ := honest_online V hC c
  obtain ⟨x, hx, rfl, -, p⟩ := sn j hj hc
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  obtain ⟨ps, -, d⟩ := ((h.runs j).static hx).attempt a (List.mem_of_getElem? hi)
  have nb : Names st b .kept y := ⟨_, reqOf_eq m.1, hy⟩
  exact (h.runs j).ahead hx ⟨i, w, s, φ, hi, p, z⟩ pa
    ((MayGo.joined m).join V hC h.items nb hc (by simp [((h.items j).part d ps pa).1])) (MayGo.not_going m) nb
/-- Without the late mark, all honest online parties have spent a gate before Low opens under it. -/
theorem Reach.spends (l : Γ.late = false) {r v a g} (k : Holds Γ C st r v) (e : stepAt Γ E r v = .low a g) :
    ∃ u, Sent Γ C st r u ∧ Spends Γ r (stepAt Γ E r u) g ∧ (Γ.short r = false → Shape Γ r u a g) := by
  have b := low_back (h.passes V hC) h.runs k e
  cases c : Γ.short r
  · obtain ⟨-, u, -, e', s⟩ := b.2 c
    exact ⟨u, s, .inr (.inl ⟨a, e', l⟩), fun _ => first_shape e'⟩
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, z⟩ := low_shape e
    exact ⟨_, b.1.sent.2, .inl ⟨stepAt_of (List.take_prefix ..) (low_shape e).mark (by simp), c, l, (z c).2⟩, by simp⟩
theorem Reach.facts : Facts Γ C cap E T st where
  passed b p := ⟨h.batches.passed p, fun s => (h.batches.spoiled s).2 p⟩
  go b B m := by
    have hr := reqOf_eq m.1
    obtain ⟨i, hi, jn, f⟩ := (MayGo.joined m).fits V hC h.items hr
    refine ⟨f.nodup, fun k x hx => ?_, fun x hx a o => ?_, fun x hx b' g n => ?_⟩
    · split_ifs with e
      exacts [f.new k x hx e, (f.old k x hx e).2.2]
    · obtain ⟨c, p⟩ := (h.owners V hC).freed hi o (.inr ⟨b, jn, MayGo.not_going m, _, hr, hx⟩)
      exact ⟨c, p, h.unread V hC m hx ((h.owners V hC).part o).2⟩
    · have o : (st.party i).joined x.1 ≠ none := by
        by_cases e : x.1 = b
        · exact e ▸ jn
        · simp [(f.old _ x hx e).2.1]
      obtain rfl := (h.parts i).fresh jn (Joined.join V hC h.items (h.batches.going g) n hi o) ⟨_, hr, hx⟩ n
      exact MayGo.not_going m g
  settle i r hi k a ha := by
    have part (ia : IsAttempt st a) : ∃ y, PartOf st .kept a y :=
      let ⟨q, hq, l⟩ := ia; ⟨_, q, hq, List.getElem?_eq_getElem (by simpa [partsOf] using l)⟩
    rcases k with m | ⟨n, v, hx⟩
    · obtain ⟨⟨p, ia, -⟩, bd, -⟩ := (h.runs i).ready (m.2.2.2.2.2.2.2.2.1 a ha)
      exact ⟨p, ia, (part ia).imp fun y pa => (h.owners V hC).bound hi (bd y pa)⟩
    · obtain ⟨p, ia, -⟩ := ((h.runs i).static hx).attempt a ha
      obtain rfl : v = [] := ((h.runs i).sent hx rfl).1
      exact ⟨p, ia, (part ia).imp fun y pa => (h.owners V hC).bound hi ((h.runs i).live hx rfl (by simp) ha pa)⟩
  chain r r' v v' a := one_chain V hC h.batches h.runs
  settled r v := (h.settles V).sent V hC h.batches h.runs
  low r v a g k e := by
    obtain ⟨_, _, _, _, _, _, -, -, l, -⟩ := low_shape e
    obtain ⟨j, S⟩ := k.static h.runs
    exact ⟨(low_back (h.passes V hC) h.runs k e).1, _, List.getElem?_eq_getElem l, (S.gate _ (List.getElem_mem l)).2⟩
  band r v a g D k e := by
    obtain ⟨u, y, w1, rfl, e1, e2, hd, bn, rfl⟩ := step_band e
    have p : u <+: u ++ [.low y] ++ [.pass] := by simp
    have e1 := stepAt_of p e1 (by simp)
    obtain ⟨a1, a2, a3⟩ := second_back (h.passes V hC) h.runs k e1 (stepAt_of (List.prefix_append _ _) e2 (by simp))
    rw [topsIn_of p hd]
    exact ⟨a1.append p, a2.append p, u, y, by simp, e1, a3, rfl, bn⟩
  release r v a k e := by
    obtain ⟨u, y, w1, g, e1, e2, hd, ns, c⟩ := step_release e
    have p2 : u ++ [.low y] ++ [.pass] <+: v := by rcases c with ⟨rfl, -⟩ | ⟨m, rfl, -⟩ <;> simp
    have p1 : u ++ [.low y] <+: v := (List.prefix_append _ _).trans p2
    have p : u <+: v := (List.prefix_append _ _).trans p1
    have e1 := stepAt_of p e1 (by simp)
    obtain ⟨a1, a2, a3⟩ := second_back (h.passes V hC) h.runs (k.take p2) e1 (stepAt_of p1 e2 (by simp))
    rw [topsIn_of p hd]
    refine ⟨a1.append p, a2.append p, g, u, y, p1, e1, a3, ns, c.imp And.right ?_⟩
    rintro ⟨m, rfl, -, e3, e4, bp⟩
    exact ⟨_, m, _, p2, stepAt_of p2 e3 (by simp),
      third_back (h.passes V hC) k (stepAt_of (List.prefix_append _ _) e4 (by simp)), bp⟩
  oneGate r r' v v' a a' g g' k k' e e' eq := by
    have b := low_back (h.passes V hC) h.runs k e
    have b' := low_back (h.passes V hC) h.runs k' e'
    obtain ⟨_, _, _, _, _, _, -, -, -, l, -, -, z⟩ := low_shape e
    obtain ⟨_, _, _, _, _, _, -, -, -, l', -, -, z'⟩ := low_shape e'
    have ha := List.mem_of_getElem? (getD_of_lt l)
    obtain ⟨rfl, -, nd⟩ := one_chain V hC h.batches h.runs b.1.sent.1 b'.1.sent.1 b.1.sent.2 b'.1.sent.2 ha
      (List.mem_of_getElem? (eq ▸ getD_of_lt l))
    obtain rfl : a = a' := (List.getElem?_inj l nd).1 eq
    refine ⟨rfl, rfl, ?_⟩
    cases c : Γ.short r
    · obtain ⟨-, u, -, f, s⟩ := b.2 c
      obtain ⟨-, u', -, f', s'⟩ := b'.2 c
      rcases (one_chain V hC h.batches h.runs b.1.sent.1 b.1.sent.1 s s' ha ha).2.1 with p | p
      · exact ((first_shape f).match (first_shape f') p List.prefix_rfl).1 rfl
      · exact ((first_shape f).match (first_shape f') List.prefix_rfl p).1 rfl
    · exact (z c).2.trans (z' c).2.symm
  onePlace r r' v v' a a' g g' k s s' e e' eq := by
    obtain ⟨_, _, _, _, _, _, -, -, l, -, -, -, z⟩ := low_shape e
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, z'⟩ := low_shape e'
    obtain ⟨i, S⟩ := s.1.static h.runs
    obtain ⟨i', S'⟩ := s'.1.static h.runs
    have hy := List.getElem?_eq_getElem l
    have mt := S.meet V hC h.batches S' (List.mem_append_right _ (List.mem_of_getElem? hy))
      (List.mem_append_right _ (List.mem_of_getElem? (eq ▸ hy)))
    cases lt : Γ.late
    · obtain ⟨u, sn, sp, sh⟩ := h.spends V hC lt s.1 e
      obtain ⟨u', sn', sp', sh'⟩ := h.spends V hC lt s'.1 e'
      obtain ⟨j, x, y, hj⟩ := mt.2
      obtain ⟨rfl, w, p, p'⟩ := (h.gates j).same (sn j x hj) (sn' j y hj) sp sp' hy (eq ▸ hy)
      cases c : Γ.short r
      · rw [((sh c).match (sh' c) p p').2 ((List.getElem?_inj l S.gates).1 eq)]
      · rw [(z c).1, (z' c).1]
    · obtain ⟨P, sub, op, all⟩ := s.2 lt
      obtain ⟨P', sub', op', all'⟩ := s'.2 lt
      rw [← mt.1 (V.late lt).1] at sub' op'
      obtain ⟨j, hj, hc⟩ := exists_honest hC ((V.opens r.O k).2 P sub P' sub' S.card op op')
      obtain ⟨rfl, w, p, p'⟩ := (h.gates j).same (all j (mem_inter.1 hj).1 hc) (all' j (mem_inter.1 hj).2 hc)
        (.inr (.inr ⟨a, e, lt⟩)) (.inr (.inr ⟨a', e', lt⟩)) hy (eq ▸ hy)
      rw [((low_shape e).match (low_shape e') p p').2 ((List.getElem?_inj l S.gates).1 eq)]
end Facts
theorem rules : Rules := fun _ _ _ _ _ _ _ V hC h => h.facts V hC
theorem approved : Approved := by
  intro H Γ ρ C cap a s α B V hC
  let I (st : State Γ.N (Held ρ)) : Prop := Batches C st ∧ (∀ j, Items st j) ∧ (∀ j, Runs st j) ∧ Settles C st
  have r : Reach Γ C cap (fun _ _ => 0) (fun _ _ => 0) (State.start (Held.empty ρ)) := .start _
  refine leaves_mono (leaves_serve (I := I) (fun x st i => leaves_mono
    (host_next Γ C cap _ (H := H) _ _ (fun _ => rfl) x st) ?_) B ⟨r.batches, r.items, r.runs, r.settles V⟩) fun y i m hm => ?_
  · rintro y (e | n)
    · rwa [e]
    · have R j := (i.2.2.1 j).step i.1 (i.2.1 j) n
      exact ⟨i.1.step n, fun j => (i.2.1 j).step n, R, i.2.2.2.step V i.2.2.1 R n⟩
  · obtain ⟨S, c, k⟩ := i.2.2.2.signed hm
    exact ⟨S, c, k, exists_honest hC (by have := V.approvers; omega)⟩
end ExactSeeds.Proof
