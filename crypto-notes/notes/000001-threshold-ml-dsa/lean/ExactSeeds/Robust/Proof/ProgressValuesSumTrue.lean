import ExactSeeds.Robust.Proof.ProgressValuesSum
/-! Progress: a test on true messages is true, and its true entries sum to zero. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Values
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg Place)
variable {Y : Scene} {J : Turn Y} {m : Y.X.Mem} {w : Desk Y} {u : Y.G.Sight} {x : Y.G.Test} {c : Rg} {k : Check}

/-- The path from the first view of the run or of the audit. -/
theorem start_of (cu : J.Course m u) (n : Y.X.Named m J.r) : ∃ u₀, Y.X.First u₀ ∧ J.Course m u₀ ∧ ReflTransGen (J.Hop m) u₀ u ∧
    ∀ c s, (u₀.seen 0).got (.opened u.au c s) = 0 := by
  obtain ⟨d, nm, p⟩ | ⟨u₁, e, y, s, g, r, gv, sh, nm, p⟩ := cu
  · exact ⟨_, .inl (opening n), .inl ⟨d, nm, .refl⟩, p, fun _ _ => rfl⟩
  · have f : Y.X.First (auditing Y.X.t s [] g) :=
      Due.first (m := m) (T := Y.T) ⟨⟨by simp, by simp, by simp⟩, by simpa using ⟨u₁, r.inRun n, e, y, gv.1, gv.2.1, sh⟩⟩ g
    refine ⟨_, f, .inr ⟨u₁, e, y, s, g, r, gv, sh, nm, .refl⟩, p, fun c t => ?_⟩
    rw [(after_key (hops_after p)).2.2.2.2.1, auditing_au]
    exact (f.got auditing_au 0).2 c t

variable (cu : J.Course m u) (n : Y.X.Named m J.r) (q : u.check Y.X.t = some (u.test k 0))
  (t : ∀ j ∈ J.r.O, ∀ z ∈ m.trail j, ∀ c e, Under Y.X.pk (u.test k 0) (j ∈ J.panel) z.u c (some e) → TrueAt w j z c (some e))
include cu n q t
theorem row_true {i p} (cov : (u.test k 0).covers i c p) : (u.seen 0).got (.plain c p) = w.vals.truth u 0 (.plain c p) := by
  have b (u') (c' : J.Course m u') := (below_plain n cu cov c').2
  have gu := (cu.leads n).grown
  obtain r | ⟨u₁, e, y, s, g, r, gv, sh, nm, path⟩ := id cu
  · obtain ⟨_, -, -, run, -⟩ := test_seen gu (by rw [(cu.facts n).2.2.1]; exact Nat.one_pos) cov
    obtain rfl := (run (Sched.run_au r.key)).2
    obtain ⟨d, nm, path⟩ := r
    obtain h | ⟨i, ei, nd, no⟩ := covered (opening n) (hops_after path) q cov
    · exact path_true n t (.inl (opening n)) (.inl ⟨d, nm, .refl⟩) path .refl h fun u' c' _ => b u' c'
    · rw [got_same (hops_after path) fun u' a₁ a₂ => no u' a₁ a₂.to_reflTransGen]
      exact (band_zero m _ _ ei nd).symm
  · have A := hops_after path
    have key : u.key = .inr [s.1] := (after_key A).1
    have f := ((Turn.Course.leads (.inr ⟨u₁, e, y, s, g, r, gv, sh, nm, .refl⟩) n).grown)
    have o : s.1.Left c p := by
      rw [Sched.test_covers, Sched.cov_audit key] at cov
      obtain ⟨z, hz, l⟩ := cov
      rwa [List.mem_singleton.1 (List.mem_of_getElem? hz)] at l
    have e₁ := left_true n t r gv sh o b
    have es : s.2.2 = (Y.X.next u₁ e y).seen 0 := by rw [r.shut sh]
    have got c p : (u.seen 0).got (.plain c p) = s.2.2.got (.plain c p) :=
      got_same A fun u' a₁ _ h => (((Sched.grown_after f a₁).holds_lt h).2.2.2 ((after_key a₁).2.2.2.2.1.trans auditing_au)).2.2 c p rfl
    have rest := after_audit (a := 0) A rfl
    have first := arm_audit (a := 0) (y := g) (l := [s].map (·.1))
      (u := ⟨.audit ([s].map (·.1)), [], 0, 0, g.1, g.1, Classical.arbitrary _, fun a => [s].getD a s |>.2.2⟩) rfl
    have pl := plain_congr w.vals
      (plainPart_eq (s' := s.2.2) (after_names A 0) ⟨rest.1.trans first.1, rest.2.1.trans first.2.1, rest.2.2.trans first.2.2⟩ got) u.full c p
    have full : u.full = (Y.X.next u₁ e y).full := by
      unfold Sight.full
      rw [(cu.facts n).1, ((Turn.Course.next (.inl r) gv).facts n).1]
    rw [got, es, e₁]
    exact (congrArg (fun b => w.vals.plain _ b c p) full.symm).trans (by rw [← es]; exact pl.symm)
theorem test_true : w.vals.True (u.test k 0) c := by
  have gu := (cu.leads n).grown
  obtain ⟨-, -, one, -, tg, -⟩ := cu.facts n
  refine ⟨(rows_iff gu (by omega)).2 fun i p cov => ?_, fun f => ?_⟩
  · rw [(below_plain n cu cov cu).1]
    exact (row_true cu n q t cov).symm
  obtain ⟨u₀, f₀, c₀, path, blank⟩ := start_of cu n
  obtain ⟨lv, op⟩ := folded_held f₀ (hops_after path) q f fun _ => rfl
  have b (u') (c' : J.Course m u') (au : u'.au = u.au) :
      (u.test k 0).Folds c ∧ u'.au = (u.test k 0).au ∧ ((u.test k 0).seen 0).tag = (u'.seen 0).tag :=
    ⟨f, by rw [test_au, au], by rw [Steps.test_zero, tg, (c'.facts n).2.2.2.2.1]⟩
  refine ⟨fun l i h₁ h₂ => ?_, fun s => ?_⟩
  · rw [Steps.test_zero, test_au, path_true n t f₀ c₀ path .refl ((lv l i).1 ⟨h₁, h₂⟩) b, test_first f]
    rfl
  · rw [Steps.test_zero, test_au]
    by_cases h : (u.test k 0).Busy c s
    · rw [path_true n t f₀ c₀ path .refl ((op s).1 h) b, test_first f]
      rfl
    · rw [truth_idle h, got_same (hops_after path) fun u' a₁ a₂ a₃ => h ((op s).2 ⟨u', a₁, a₂, a₃⟩), blank]
omit cu n q t
theorem sum_zero (cu : J.Course m u) (n : Y.X.Named m J.r) (q : u.check Y.X.t = some x)
    (t : ∀ j ∈ J.r.O, ∀ z ∈ m.trail j, ∀ c e, Under Y.X.pk x (j ∈ J.panel) z.u c (some e) → TrueAt w j z c (some e)) (c : Rg) :
    ∑ j ∈ u.O, u.entry Y.X.A x j (w.held j) c = 0 := by
  have gu := (cu.leads n).grown
  obtain ⟨-, f, one, -⟩ := cu.facts n
  obtain ⟨k, rfl⟩ := Steps.check_zero gu one q
  exact Total.sum_entry_zero (V := w.vals) w.m.named rfl f q (true_tested gu q (test_true cu n q t))
end ExactSeeds.Robust.Proof.Progress.Values
