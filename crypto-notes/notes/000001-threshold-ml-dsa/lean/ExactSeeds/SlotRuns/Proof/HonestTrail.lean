import ExactSeeds.SlotRuns.Proof.HonestDefs
/-! The path of true replies over the ideal engine, and where it ends. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open ExactSeeds.Proof.Runs (result before tail_stop tail_early tail_levels tail_first tail_low tail_shut tail_second tail_decided
  tail_band tail_fails tail_third lowAt_prefix sigAt_prefix)
variable {E : Scene} {r : RunReq E.Γ.N} {h : Held E.ρ} {v w zs zs' : List Reply}

theorem Trail.append (p : Trail E r h v zs) (q : Trail E r h (v ++ zs) zs') : Trail E r h v (zs ++ zs') := by
  induction p with
  | nil v => simpa using q
  | cons l _ ih => exact .cons l (ih (by simpa using q))
/-- The views up to the first Mark. -/
theorem Trail.early (p : Trail E r h [] v) (l : v.length ≤ 2) :
    (v = [] ∧ E.stepAt r v = .top) ∨ E.stepAt r v = .shift false ∨ E.stepAt r v = .mark false := by
  cases p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons _ p =>
    cases p with
    | nil => exact .inr (.inl rfl)
    | cons _ p =>
      cases p with
      | nil => exact .inr (.inr rfl)
      | cons => simp at l

variable (E r h) in
/-- True replies lead from the view `v` to the last view `w`. -/
def Lands (v w : List Reply) : Prop := ∃ zs, Trail E r h v zs ∧ w = v ++ zs ∧ liveOf (E.stepAt r w) = false
theorem Lands.next (p : Lands E r h v w) {t x} (e : E.stepAt r v = t) (l : liveOf t = true) (ex : trueReply E r h v = x) :
    Lands E r h (v ++ [x]) w := by
  obtain ⟨zs, p, rfl, d⟩ := p
  cases p with
  | nil => rw [List.append_nil, e, l] at d; cases d
  | cons _ p => exact ⟨_, ex ▸ p, by rw [← ex]; simp, d⟩
theorem Lands.stop (p : Lands E r h v w) {t} (e : E.stepAt r v = t) (l : liveOf t = false) : w = v := by
  obtain ⟨zs, p, rfl, -⟩ := p
  cases p with
  | nil => exact List.append_nil _
  | cons d => rw [e, l] at d; cases d
theorem Lands.le (p : Lands E r h v w) : v.length ≤ w.length := by
  obtain ⟨zs, -, rfl, -⟩ := p
  simp
theorem Lands.none (p : Lands E r h v w) (e : E.stepAt r v = .stop) : outAt E r h w = none := by
  rw [p.stop e rfl, outAt, e]
theorem Lands.some {a} (p : Lands E r h v w) (e : E.stepAt r v = .release a) : outAt E r h w = some (E.sigAt r h v a) := by
  rw [p.stop e rfl, outAt, e]

/-- After the last Mark, true replies give the result of the attempts in turn. -/
theorem lands_tail {b : List Reply} (ne : b ≠ []) : ∀ (as : List ℕ) (g : ℕ) (v : List Reply), b <+: v →
    (∀ u, E.stepAt r (v ++ u) = tail E.Γ r.gates.length (E.Γ.short r) (Protocol.topsIn b) (E.eps r b) as g u) →
    Lands E r h v w → outAt E r h w = result r h b as g
  | [], g, v, _, hT, p => p.none (by rw [← List.append_nil v]; exact hT [])
  | a :: more, g, v, hv, hT, p => by
    by_cases hg : r.gates.length ≤ g
    · rw [result, if_pos hg]
      exact p.none (by simpa [tail_stop hg] using hT [])
    set V := E.lowAt r h b a g with hV
    set D := doubt E.Γ.setting.B (Protocol.topsIn b a) (E.eps r b a) (lift V)
    set m := E.bandAt r h g D
    set v' := v ++ before (E.Γ.short r) with hv'
    have pre (u) : b <+: v' ++ u := hv.trans (by rw [hv', List.append_assoc]; exact List.prefix_append _ _)
    have hT' (u) : E.stepAt r (v' ++ u) = tail E.Γ r.gates.length (E.Γ.short r) (Protocol.topsIn b) (E.eps r b) (a :: more) g
        (before (E.Γ.short r) ++ u) := by rw [hv', List.append_assoc, hT]
    have res : result r h b (a :: more) g = if Releases E.Γ.setting.B (Protocol.topsIn b a) (E.eps r b a) (lift V) (lift m)
        then some (E.sigAt r h b a) else result r h b more (g + 1) := by rw [result, if_neg hg]
    have p' : Lands E r h v' w := by
      cases short : E.Γ.short r
      · rw [short] at hT
        have e : E.stepAt r v = .levels a g := by simpa [tail_levels hg] using hT []
        have e' := (hT _).trans (tail_first hg)
        have := (p.next e rfl (x := .tick) (by rw [trueReply, e])).next e' rfl (x := .pass) (by rw [trueReply, e'])
        rwa [show v ++ [.tick] ++ [.pass] = v' by simp [hv', before, short]] at this
      · rw [short] at hT
        have e : E.stepAt r v = .verdict .early a g := by simpa [tail_early hg] using hT []
        have := p.next e rfl (x := .pass) (by rw [trueReply, e])
        rwa [show v ++ [.pass] = v' by simp [hv', before, short]] at this
    have e : E.stepAt r v' = .low a g := by simpa [tail_low hg] using hT' []
    have eV : E.lowAt r h v' a g = V := by rw [lowAt_prefix ne (by simpa using pre [])]
    replace p := p'.next e rfl (x := .low V) (by rw [trueReply, e]; exact congrArg Reply.low eV)
    rw [res]
    by_cases c : Shut E.Γ.setting.B (Protocol.topsIn b a) (E.eps r b a) (lift V)
    · rw [if_neg fun x => x.1 c]
      exact lands_tail ne more (g + 1) _ (pre _) (fun u => by rw [List.append_assoc, hT']; exact tail_shut hg c u) p
    have e := (hT' _).trans (tail_second hg c)
    replace p := p.next e rfl (x := .pass) (by rw [trueReply, e])
    rw [List.append_assoc] at p
    by_cases d : Decided E.Γ.setting.B (Protocol.topsIn b a) (E.eps r b a) (lift V)
    · rw [if_pos ⟨c, .inl d⟩, p.some ((hT' _).trans (tail_decided hg c d)), sigAt_prefix ne (pre _)]
    have e := (hT' _).trans (tail_band hg c d)
    replace p := p.next e rfl (x := .band m) (by rw [trueReply]; erw [e])
    by_cases f : BandPasses E.Γ.setting.B (Protocol.topsIn b a) (E.eps r b a) (lift V) (lift m)
    swap
    · rw [if_neg fun x => x.2.elim d f]
      refine lands_tail ne more (g + 1) _ (by rw [List.append_assoc]; exact pre _) (fun u => ?_) p
      rw [List.append_assoc, List.append_assoc, hT']; exact tail_fails hg c d f u
    rw [List.append_assoc] at p
    have e := (hT' _).trans (tail_third hg c d f).1
    replace p := p.next e rfl (x := .pass) (by rw [trueReply]; erw [e])
    rw [List.append_assoc] at p
    rw [if_pos ⟨c, .inr f⟩, p.some ((hT' _).trans (tail_third hg c d f).2), sigAt_prefix ne (pre _)]
/-- The last view gives the output of the run, and has three replies exactly if all attempts have a mark on the low part. -/
theorem Trail.last (p : Trail E r h [] v) (e : liveOf (E.stepAt r v) = false) :
    outAt E r h v = ExactSeeds.Proof.Runs.output r h ∧ (v.length = 3 ↔ unmarked r [E.φ0 r h] = []) := by
  have p : Lands E r h [] v := ⟨v, p, rfl, e⟩
  have p : Lands E r h (E.three r h) v :=
    ((p.next (t := .top) rfl rfl rfl).next (t := .shift false) rfl rfl rfl).next (t := .mark false) rfl rfl rfl
  by_cases c : unmarked r [E.φ0 r h] = []
  · have e3 : E.stepAt r (E.three r h) = .stop := if_pos c
    have c' : unmarked r [E.φ0 r h, E.φ1 r h] = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha =>
      List.eq_nil_iff_forall_not_mem.1 c a (ExactSeeds.Proof.Runs.mem_unmarked.2 ⟨(ExactSeeds.Proof.Runs.mem_unmarked.1 ha).1,
        by simpa using (ExactSeeds.Proof.Runs.mem_unmarked.1 ha).2 _ (by simp)⟩)
    exact ⟨by rw [p.none e3, ExactSeeds.Proof.Runs.output, c']; rfl, fun _ => c, fun _ => by rw [p.stop e3 rfl]; rfl⟩
  have e3 : E.stepAt r (E.three r h) = .shift true := if_neg c
  have e4 : E.stepAt r (E.three r h ++ [.shifts (E.s1 r h)]) = .mark true := if_neg c
  have p : Lands E r h (E.five r h) v :=
    (p.next e3 rfl (x := .shifts (E.s1 r h)) (by rw [trueReply, e3])).next e4 rfl (x := .marks (E.φ1 r h)) (by rw [trueReply, e4])
  have l : 5 ≤ v.length := p.le
  exact ⟨lands_tail (b := E.five r h) (by simp [Scene.five]) _ 0 _ List.prefix_rfl (fun u => rfl) p,
    fun x => by omega, fun x => absurd x c⟩
end ExactSeeds.SlotRuns.Proof
