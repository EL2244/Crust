import ExactSeeds.Proof.ReduceSimRange
/-! # Release, under the simulator -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open LowerBounds.Exact (law fixedHash plainWorld)
variable {X : Ctx} {L : Ledger X} {y : Nonces} {m : Name → Option Gate} {x : Sim X.ρ} {o : Online.State Online.Truth}
  {a g : Name} {msg : Bytes} {w : Tops}

/-- The test on the band reads the masks on the places in doubt only. -/
theorem bandPasses_congr {B : ℤ} {w : Tops} {e V m m' : Vec 6 ℤ} (h : ∀ k ∈ doubt B w e V, m k = m' k)
    (p : BandPasses B w e V m) : BandPasses B w e V m' := by
  refine ⟨fun k hk => h k hk ▸ p.1 k hk, ?_⟩
  have : {k ∈ doubt B w e V | Hints (w k) (e k) (V k - m' k)} = {k ∈ doubt B w e V | Hints (w k) (e k) (V k - m k)} :=
    filter_congr fun k hk => by rw [h k hk]
  rw [this]
  exact p.2
/-- A count that lets the response open means that at most 55 places hint. -/
theorem SimRel.few_hints (R : SimRel L y m x o) (ok : X.Ok) (wf : L.Wf) (hs : L.settled a = some (msg, w))
    (c0 : L.Clean a false) (c1 : L.Clean a true) {V mm : Vec 6 Fq} (hw : L.whole a = some (V, mm))
    (hr : Releases X.B w (X.hint (X.chal msg w).2) (lift V) (lift mm)) :
    #{k | Hints (w k) (X.hint (X.chal msg w).2 k) (X.u (y a) (X.chal msg w).2 k)} ≤ 55 := by
  obtain ⟨g, hl⟩ := Option.ne_none_iff_exists'.1 (wf.whole_low (a := a) (by simp [hw]))
  have hg := (wf.low a g hl).2.2.1
  obtain ⟨m0, -, ho⟩ := R.opened a g msg w hl hs
  have eV : V = modq (L.openedV y a g (X.chal msg w).2 m0) := funext fun k => by
    obtain ⟨p, e1, e2⟩ := R.shown a k _ (wf.whole a V mm hw k)
    rw [ho] at e1
    rw [← e2, ← Option.some.inj e1]
    rfl
  have lV : lift V = L.openedV y a g (X.chal msg w).2 m0 := by rw [eV, R.lift_opened ok wf hs c0 hg]
  have sum : L.openedV y a g (X.chal msg w).2 m0 =
      X.u (y a) (X.chal msg w).2 + fun k => ((m0 k).val : ℤ) + L.named g k := funext fun k => add_assoc ..
  refine (countRule X.B w _ _ (fun k => ((m0 k).val : ℤ) + L.named g k) (R.u_range ok hs c0) (gate_range wf hg m0)
    (chal_hint msg w)).1 ?_
  rw [← sum, ← lV]
  refine ⟨hr.1, ?_⟩
  by_cases d : Decided X.B w (X.hint (X.chal msg w).2) (lift V)
  · exact .inl d
  refine .inr (bandPasses_congr (fun k hk => ?_) (hr.2.resolve_left d))
  have b : Banded X.B w (X.hint (X.chal msg w).2) (lift V) := ⟨hr.1, d⟩
  have hb := congrFun (R.whole a g msg w V mm hl hs hw) k
  rw [Ledger.doubtOf, if_pos ⟨c1, b⟩, simBand, if_pos hk, ho, R.named] at hb
  rw [lV] at b hk
  simp only [Ledger.window, if_pos (And.intro c1 b), Option.bind_some, if_pos hk, Option.elim] at hb
  have r := gate_range wf hg m0 k
  have f := ok.f
  rw [ctx_B] at r
  rw [lift, ← hb]
  exact lift_cast r.1 (by omega)

theorem online_release' {i : ℕ} {y : Vec 5 ℤ} {ct : Bytes} {c : Chal}
    (e : o.attempts[i]? = some ⟨⟨y, ct, c⟩, .opened true, msg⟩) (tw : w = tops (X.w y))
    (hc : #{k | Hints (w k) (X.hint c k) (X.u y c k)} ≤ 55) : X.online (.inr (.release i)) o =
      .pure (some (some (assemble X.a.2 X.pk.2 w ct c (X.z y c))), o.put i ⟨⟨y, ct, c⟩, .closed, msg⟩
        [(msg, some (assemble X.a.2 X.pk.2 w ct c (X.z y c)))]) := by
  subst tw
  have h := online_release (X := X) e
  dsimp only at h
  exact h hc
theorem simStep_release (ok : X.Ok) (e : Rho → Mat) (a : Name) (c : Chal) : SimStep X e (.release a c) := by
  rintro L ⟨y, m⟩ ⟨x, o⟩ wf al R
  replace R : SimRel L y m x o := R
  have le := al.le
  obtain ⟨c0, c1, hn, msg, w, V, mm, hs, hc, hw, hr⟩ := al
  have sn : L.settled a ≠ none := by simp [hs]
  have ha := (wf.settled a sn).1
  have hl : L.low a ≠ none := wf.whole_low (by simp [hw])
  have ho : L.Owns a := wf.owns_of_shift (wf.mark_shift c1.mark)
  obtain ⟨ct, c', msg', q, hq⟩ := R.entry a ha
  obtain ⟨rfl, hct, hc'⟩ := hq msg w hs
  obtain rfl : c = c' := hc.trans hc'.symm
  have st : L.stage a = .opened true := by simp [Ledger.stage, (wf.settled_live sn).1, ho, hn, hl, c1]
  rw [st] at q
  have tw : w = tops (X.w (y a)) := (R.top a _ w hs).2
  have few : #{k | Hints (w k) (X.hint c k) (X.u (y a) c k)} ≤ 55 := by
    rw [hc] at hr ⊢
    exact R.few_hints ok wf hs c0 c1 hw hr
  have xn : x.response a = none := (R.response a).trans hn
  have e1 : eager X (.release a c) L (y, m) = .pure (X.z (y a) c, y, m) := PMF.pure_map _ _
  have e2 : opOf (X.sim e) X.online (.release a c) L (x, o) = .pure (X.z (y a) c,
      { x with response := update x.response a (some (X.z (y a) c)) }, o.put (x.index a) ⟨⟨y a, ct, c⟩, .closed, msg'⟩
        [(msg', some (assemble X.a.2 X.pk.2 w ct c (X.z (y a) c)))]) := by
    simp only [opOf, rawOp, simValues, xn]
    rw [lawWith_ask_pure e (online_release' q tw few), lawWith_pure, PMF.pure_map]
    rfl
  rw [e1, e2]
  generalize X.z (y a) c = z
  refine Coupled.pure ⟨rfl, ?_⟩
  have self : (L.record (.release a c) z).response a = some z := update_self ..
  refine ⟨R.next.trans (put_length ..).symm, R.inj, R.entry_put (L' := L.record (.release a c) z) ha rfl
    (fun a' h => ⟨stage_congr rfl rfl (update_of_ne h ..) rfl rfl rfl rfl, rfl⟩) ?_ hq _, R.owner, R.z, R.named, R.top,
    R.shifted, R.marked, R.marks, R.shut, R.opened, R.shown, R.whole, fun a' => ?_, ?_⟩
  · simp [Ledger.stage, self]
  · by_cases q : a' = a
    · subst q; exact (update_self ..).trans self.symm
    · exact (update_of_ne q ..).trans ((R.response a').trans (update_of_ne q ..).symm)
  · have cv := covers_le (le z) R.log
    refine ⟨fun m' hm => ?_, fun m' σ hm => ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨a, w, hs⟩
      · exact cv.1 m' hm
    · rcases List.mem_cons.1 hm with h | hm
      · obtain ⟨rfl, h'⟩ := Prod.mk.inj h
        exact ⟨a, w, z, hs, self, by rw [Option.some.inj h', ← hct, ← hc]⟩
      · exact cv.2 m' σ hm
end ExactSeeds.Proof.Reduce
