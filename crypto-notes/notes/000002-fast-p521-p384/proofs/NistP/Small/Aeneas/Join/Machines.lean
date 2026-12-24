import NistP.Small.Aeneas.Join.Fitting
import NistP.Small.Aeneas.Join.Witness
import NistP.Small.Aeneas.Fields
/-! # The calls of the two machines -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep
set_option maxRecDepth 20000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {C : Curve} {X : Format C.p} {D : Dump}

theorem a64_nodup : A64.state.Nodup := List.nodup_append.2 ⟨List.nodup_range', List.nodup_range', fun a ha b hb => by
  have := List.mem_range'_1.1 ha; have := List.mem_range'_1.1 hb; simp only [slot, t0, fieldAt] at *; omega⟩
theorem x86_nodup (D : Dump) : (X86.state D).Nodup := a64_nodup.sublist (List.filter_sublist.append_left _)

theorem stepped_mono {Q Q' R st move i} (h : Stepped Q C R X D st move i) (q : ∀ l f, Q l f → Q' l f) : Stepped Q' C R X D st move i :=
  let ⟨steps, a, b⟩ := h
  ⟨steps, a.imp fun _ _ ⟨w, f, v, s⟩ => ⟨w, f, q _ _ v, s⟩, b⟩

theorem spare_cpu (cpu c) (h : c % 10 ≠ 9) : (forCpu D cpu).constants[c]? = D.constants[c]? := by simp only [forCpu, set_spare (show 109 % 10 = 9 from rfl) h, set_spare (show 119 % 10 = 9 from rfl) h, set_spare (show 129 % 10 = 9 from rfl) h]

theorem computes_with [Routines] {R k i x y} (h : ∀ c, c % 10 ≠ 9 → k[c]? = D.constants[c]?) (c : Computes C D R X i x y) : Computes C { D with constants := k } R X i x y := by
  have n : Dump.constant { D with constants := k } 4 = D.constant 4 := congrArg (·.n) (consts_with h)
  simpa only [Computes, Dump.givenOf, Dump.wantOf, Dump.refusing, Spoilt, Bad8, Bad, consts_with h, run_with, n] using c

theorem x86_obeys {R : ℕ} {call g free more deep cpu run} {groups : List (List ℕ)} (fit : fit C R D (D.form.unit == 12)) (c : call = callOf g free more deep)
    (fr : ∀ r : Run, (∃ v, r.consts = (paced D v).constants.zipIdx.map (·.swap)) → Shaped g free more deep [109, 119, 129] r)
    (serves : ∀ v, ∀ i ∈ D.numbers, i < D.count ∨ 100 ≤ i → v / 16 ∈ D.highs i → ∃ _ : Routines, Wholes C D.consts ∧ Serves env p sysV call C (paced D v) R X i) (ends : ∀ v, v / 16 ∈ D.highs 99 → Ends env p sysV (call (wipeRun (paced D v))))
    (writes : ∀ x ∈ groups.flatMap fun g => [0, 1, 3].map (g, ·), x.1.headD 0 < 16 → Stepped (fun l f => ∀ v ∈ x.1, Performs env p sysV (call (X86.writerRun (paced D v) l)) 0 f) C R X D (X86.state D) (X86.inState D) x.2)
    (cold : ∀ v < 16, ∃ g ∈ groups, g.headD 0 < 16 ∧ v ∈ g ∧ v ||| 4 ∈ g) (ext : Extern env p [sysV] g.entry g.stack run) : Obeys C (forCpu D cpu) X run [109, 119, 129] := by
  subst c
  have pl := state86 D ▸ fit_placed fit fun a _ => place86 D a
  simp only [Join.fit, ← state86, Bool.and_eq_true, decide_eq_true_eq] at fit
  refine (Assembly.obeys fr (by simp) ⟨List.forall_mem_singleton.2 serves, List.forall_mem_singleton.2 ends, fun v hv _ i hi => ?_, x86_nodup _⟩ fit.1.1 fit.1.2 ext).like
    (k := (forCpu D cpu).constants) (by simp [forCpu]) (fun c hc => ?_) (consts_with (spare_cpu cpu))
  · obtain ⟨g, hg, lo, a, b⟩ := cold v hv
    exact ⟨_, pl i hi, stepped_mono (writes (g, i) (List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem hi⟩) lo) fun l f h => List.forall_mem_singleton.2 fun w hw => h w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> assumption)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, ne_comm (a := c)] at hc
    simp [forCpu, List.getElem?_set_ne, hc]

/-- A run at an entry of its own -/
theorem x86_runs {R : ℕ} {g free more deep cpu run i} (hi : i < 19) (fit : fit C R D (D.form.unit == 12))
    (fr : ∀ r : Run, (∃ v, r.consts = (paced D v).constants.zipIdx.map (·.swap)) → Shaped g free more deep [109, 119, 129] r)
    (serves : ∀ v, v / 16 ∈ D.highs i → ∃ _ : Routines, Wholes C D.consts ∧ Serves env p sysV (callOf g free more deep) C (paced D v) R X i) (ext : Extern env p [sysV] g.entry g.stack run) :
    Runs C (forCpu D cpu) X run [109, 119, 129] i := by
  simp only [Join.fit, Bool.and_eq_true, decide_eq_true_eq] at fit
  refine (runs_of fr hi (List.forall_mem_singleton.2 serves) fit.1.1 fit.1.2 ext).like (k := (forCpu D cpu).constants) (by simp [forCpu]) (fun c hc => ?_) (consts_with (spare_cpu cpu))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, ne_comm (a := c)] at hc
  simp [forCpu, List.getElem?_set_ne, hc]

theorem filter_set {free : List ℕ} (h : 119 ∈ free) (v) : ∀ (l : List ℕ) (n s), s + n = 119 →
    (((l.set n v).zipIdx s).map (·.swap)).filter (!free.contains ·.1) = ((l.zipIdx s).map (·.swap)).filter (!free.contains ·.1)
  | [], _, _, _ => by simp
  | a :: l, 0, s, q => by simp [show s = 119 from q, h]
  | a :: l, n + 1, s, q => by simp only [List.set_cons_succ, List.zipIdx_cons, List.map_cons, List.filter_cons, filter_set h v l n (s + 1) (by omega)]

/-- A machine that reads neither CPU nor PACE: E has the word MODE of cpu. -/
theorem a64_obeys {R : ℕ} {As call g free deep cpu run} {E : Dump} {k : List ℕ} (fit : fit C R D false) (c : call = callOf g free free deep)
    (fr : ∀ r, 109 ∈ free r ∧ 119 ∈ free r) (fc : ∀ (r : Run) l, free { r with consts := l } = free r)
    (dp : ∀ (r : Run) v, deep { r with consts := (k.set 119 v).zipIdx.map (·.swap) } = deep { r with consts := k.zipIdx.map (·.swap) })
    (sh : ∀ r : Run, r.consts = k.zipIdx.map (·.swap) → 0 < deep r ∧ (brief r.prog → deep r ≤ g.stack ∧ (g.stack - deep r) % 16 = 0) ∧ deep r % 8 = 0)
    (e : E = { D with constants := k }) (len : k.length = D.constants.length) (hk : ∀ c ∉ [109, 119], (forCpu D cpu).constants[c]? = k[c]?)
    (serves : ∀ A ∈ As, ∀ i ∈ E.numbers, ∃ _ : Routines, Wholes C E.consts ∧ Serves env p A call C E R X i) (ends : ∀ A ∈ As, Ends env p A (call (wipeRun E)))
    (writes : ∀ i ∈ [0, 1, 3], Stepped (fun l f => ∀ A ∈ As, Performs env p A (call (A64.writerRun E l)) 0 f) C R X E A64.state A64.inState i)
    (ext : Extern env p As g.entry g.stack run) : Obeys C (forCpu D cpu) X run [109, 119] := by
  subst c e
  have pl := state64 ▸ fit_placed fit place64
  simp only [Join.fit, ← state64, Bool.and_eq_true, decide_eq_true_eq] at fit
  have spare (c) (h : c % 10 ≠ 9) : k[c]? = D.constants[c]? := (hk c (by simp; omega)).symm.trans (spare_cpu cpu c h)
  generalize hE : ({ D with constants := k } : Dump) = E at *
  have ek : E.constants = k := hE ▸ rfl
  have same (r : Run) (v) : callOf g free free deep { r with consts := (paced E v).constants.zipIdx.map (·.swap) } = callOf g free free deep { r with consts := E.constants.zipIdx.map (·.swap) } := by
    simp only [callOf, fc, filter_set (fr r).2 v E.constants 119 0 rfl]; rw [ek, dp]
  have ok : E.Fine C R := by subst hE; simpa only [Dump.Fine, consts_with spare, run_with] using fit.1.1
  have := (Assembly.obeys (all := [109, 119]) (fun r ⟨v, e⟩ => ⟨by simp [fr r], fun _ h => .inr h, by
      have := sh { r with consts := k.zipIdx.map (·.swap) } rfl
      rwa [← dp r v, ← ek, ← e] at this⟩) (by simp) ⟨fun A hA v i hi _ _ => ?_, fun A hA v _ => same (wipeRun E) v ▸ ends A hA, fun v _ _ i hi => ⟨_, hE ▸ pl i hi, stepped_mono (writes i hi) fun l f h A hA w _ => same (piece E _ l) w ▸ h A hA⟩,
    a64_nodup⟩ ok (hE ▸ (fitting_with len).trans fit.1.2) ext)
  · subst hE
    exact this.like (k := (forCpu D cpu).constants) (by simp [forCpu, len]) hk ((consts_with (E := D) (spare_cpu cpu)).trans (consts_with (E := D) spare).symm)
  · obtain ⟨rt, wh, f, a, b⟩ := serves A hA i hi
    have r : (paced E v).runOf i = { E.runOf i with consts := (paced E v).constants.zipIdx.map (·.swap) } := by unfold Dump.runOf; split <;> [exact run_with ..; rfl]
    have r' : { E.runOf i with consts := E.constants.zipIdx.map (·.swap) } = E.runOf i := by unfold Dump.runOf; split <;> [rw [← (run_consts i).1]; rfl]
    exact ⟨rt, wh, f, by rwa [r, same, r'], fun x => computes_with (fun _ => set_spare rfl) (b x)⟩

end NistP.Small.Aeneas.Join
