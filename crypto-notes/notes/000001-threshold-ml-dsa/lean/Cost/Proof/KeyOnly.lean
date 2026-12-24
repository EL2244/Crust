import Cost.Proof.Mldsa.Verify
/-! # The two reductions from key-only forgery, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Cost.Mldsa Finset
open Data (code)
variable {E : Library} {O : Oracles} {v : Val} {c c' : Code} {m m' : ℕ}

theorem _root_.Cost.Ex.mapBy {Q α β : Type} {R : Q → Type} {δ} {J : Port Q R} {p : Prog Q R α} {f : α → β} {r : Rep α} {r' : Rep β}
    (h : Ex E δ J v p r c m) (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c' m') :
    Ex E δ J v (f <$> p) r' (.comp c' (.pair .id c)) (m + m' + 3) := Ex.map (s := fun _ => r') (h := h) (h' := h')
theorem one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
theorem size_mat (A : Mat) : (code A).size ≤ 192073 := (Small.out A).trans (by decide +kernel)
theorem size_six (t : Vec 6 Fq) : (code t).size ≤ 38401 := (Small.out t).trans (by decide +kernel)
theorem size_instance (i : Instance) : (code i).size ≤ 2 ^ 18 := by
  have := size_mat i.1.2; have := size_six i.2; have : (code i.1.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
  change (code i.1.1).size + (code i.1.2).size + 1 + (code i.2).size + 1 ≤ _; omega
/-- From codes to tables. -/
theorem loadMat : Made 400 fun c => ∀ E (A : Mat), Ev E (code A) A mat c 800000 :=
  ⟨_, fun E A => Ev.le ((ev_id (listed_code (listed_code (listed_code one)) A)).load fun _ =>
    Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem loadSix : Made 150 fun c => ∀ E (t : Vec 6 Fq), Ev E (code t) t (vec 6) c 160000 :=
  ⟨_, fun E t => Ev.le ((ev_id (listed_code one t)).load fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem loadFive : Made 150 fun c => ∀ E (t : Vec 5 Fq), Ev E (code t) t (vec 5) c 160000 :=
  ⟨_, fun E t => Ev.le ((ev_id (listed_code one t)).load fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem loadHint : Made 150 fun c => ∀ E (h : Vec 6 Bool), Ev E (code h) h (table (sized 2)) c 160000 :=
  ⟨_, fun E h => Ev.le ((ev_id (listed_code (r := sized 2) (fun y => ⟨rfl, Small.out y⟩) h)).load fun _ => inferInstance)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The public key of an instance. -/
theorem key_made : Made 1500 fun c => ∀ E (i : Instance), Ev E (code i) (PK.of i.1 i.2) pkey c 9600000 :=
  ⟨_, fun E i => by
    have h1 : Ev E (code i) i.1.1 bytes32 (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Small.out (α := Fin 32 → Fin 256) _⟩, le_rfl⟩
    have h2 := evAfter (v := code i) (c' := .comp .snd .fst) (loadMat.spec E i.1.2) rfl
    have h3 := evAfter (v := code i) (c' := .snd) (loadSix.spec E i.2) rfl
    have h4 : Ev E (code i) (high i.2) t1vec _ _ := inferInstance
    have h5 : Ev E (code i) (PK.of i.1 i.2) pkey _ _ := (h1.two (h2.two h4)).as fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => by
      subst e e'; exact ⟨p, p', p''⟩
    exact h5.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- A forgery, from its code. -/
theorem forgery_made : Made 400 fun c => ∀ E (a : Bytes × Sig),
    Ev E (code a) a (both (sized (code a).size) (sigOf (code a).size)) c 330000 :=
  ⟨_, fun E a => by
    have e : (code a).size = (code a.1).size + ((code a.2.ct).size + (code (a.2.z, a.2.h)).size + 1) + 1 := rfl
    have h1 : Ev E (code a) a.1 (sized (code a).size) .fst 1 := ⟨_, _, rfl, ⟨rfl, by change (code a.1).size ≤ _; omega⟩, le_rfl⟩
    have h2 : Ev E (code a) a.2.ct (sized (code a).size) (.comp .fst .snd) 3 :=
      ⟨_, _, rfl, ⟨rfl, by change (code a.2.ct).size ≤ _; omega⟩, le_rfl⟩
    have h3 := evAfter (v := code a) (c' := .comp .fst (.comp .snd .snd)) (loadFive.spec E a.2.z) rfl
    have h4 := evAfter (v := code a) (c' := .comp .snd (.comp .snd .snd)) (loadHint.spec E a.2.h) rfl
    exact ((h1.two (h2.two (h3.two h4))).as fun _ ⟨_, _, e, p, _, _, e', p', _, _, e'', p'', p'''⟩ => by
      subst e e' e''; exact ⟨p, p', p'', p'''⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- What the forger is shown, with the key beside it. -/
theorem first_made (full : Bool) : Made 3000 fun c => ∀ E (i : Instance),
    Ev E (code i) ((i.1, shown full i.2), PK.of i.1 i.2) (both (sized (2 ^ 18)) pkey) c 23000000 := by
  cases full
  · exact ⟨_, fun E i => by
      have h1 : Ev E (code i) i.1 (fun x w => w = code x) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
      have h3 := evAfter (v := code i) (c' := .snd) (loadSix.spec E i.2) rfl
      have h4 : Ev E (code i) (fun j => ((high i.2 j).val * 2 ^ 13 : Fq)) (vec 6) _ _ := inferInstance
      exact (((h1.two h4.store).two (key_made.spec E i)).as fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ => by
        subst e e' p p'; exact ⟨⟨rfl, size_instance (i.1, shown false i.2)⟩, p''⟩).le (by decide +kernel),
      Sized.out.trans (by decide +kernel)⟩
  · exact ⟨_, fun E i => (((ev_id (r := sized (2 ^ 18)) ⟨rfl, size_instance i⟩).two (key_made.spec E i)).as
      fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The arguments of the verifier, from a forgery's code and the key. -/
theorem args {a : Bytes × Sig} {k : PK} {t : Val} (h : pkey k t) : Ev E (pair (code a) t) (k, a.1, a.2)
    (both pkey (both (sized (code a).size) (sigOf (code a).size))) (.pair .snd (.comp forgery_made.code .fst)) 330004 :=
  (((ev_snd h).two (evAfter (c' := .fst) (forgery_made.spec E a) rfl)).as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩).le
    (by decide)
theorem solution_made : Made 400 fun c => ∀ E (r : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ)) (z : Vec 5 Fq) u w, vec 5 z u →
    both (sized 514) (both w1vec ball) r w → Ev E (pair u w) (r.1, r.2.1, z) (sized 50000) c 400000 :=
  ⟨_, fun E r z u w p p' => by
    have h1 : Ev E (pair u w) r.1 (sized 514) (.comp .fst .snd) 3 := ⟨_, _, rfl, p'.1, le_rfl⟩
    have h2 : Ev E (pair u w) r.2.1 w1vec (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, p'.2.1, le_rfl⟩
    have h3 : Ev E (pair u w) z (vec 5) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
    have h4 : Ev E (pair u w) (r.1, r.2.1, z) (sized 50000) _ _ := (h1.two (h2.store.two h3.store)).as
      fun _ ⟨_, _, e, q, _, _, e', q', q''⟩ => by
        subst e e' q' q''
        have := q.2; have a : (code r.2.1).size ≤ 10753 := (Small.out _).trans (by decide +kernel)
        have b : (code z).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
        exact ⟨by rw [q.1]; rfl, by simp only [Val.size]; omega⟩
    exact h4.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem target_made : Made 18000 fun c => ∀ (O : Oracles) (B : ℕ) (k : PK) (msg : Bytes) (g : Sig) w,
    both pkey (both (sized B) (sigOf B)) (k, msg, g) w → Ex O.library 0 O.port w
      (recompute O.hash k msg g >>= fun r => pure (r.1, r.2.1, g.z)) (sized 50000) c
      (447000000 + 4 * O.fix + 23000 * O.slope + 20 * B + 2 * (O.slope * B)) :=
  ⟨_, fun O B k msg g w p => (Ex.mapBy (f := fun r : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) => (r.1, r.2.1, g.z)) (recompute_made.spec O B k msg g w p) fun z =>
    evAfter (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) .snd)
      (solution_made.spec _ z.a g.z _ z.w p.2.2.2.1 z.ok) rfl).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem total (O : Oracles) {k w : ℕ} (h : k ≤ w) : 23000001 + 2 ^ 18 +
    (330004 + (447000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) + 1 + k + 50000) ≤
    2 ^ 29 + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14) := by
  have h1 := O.slope_le (23000 + 2 * k)
  have h2 : O.g * ((23000 + 2 * k) / 1088 + 1) ≤ O.g * (4 * ((w + 2 ^ 14) / 1088)) := Nat.mul_le_mul_left _ (by omega)
  have e : 4 * O.toll (w + 2 ^ 14) = O.g * (4 * ((w + 2 ^ 14) / 1088)) + 4 * O.fix := by unfold Oracles.toll Oracles.fix; ring
  have e' : O.slope * (23000 + 2 * k) = 23000 * O.slope + 2 * (O.slope * k) := by ring
  omega
abbrev argsCode : Code := .pair .snd (.comp forgery_made.code .fst)
theorem toMlwe_runs (full : Bool) (ω : ℕ) (hω : ω ≤ 1536) : ∃ M : Reduction, M.size ≤ 2 ^ 15 ∧ ∀ (O : Oracles) env matrix
    (B : KeyOnly (O.world env matrix)) w, O.Brief B w → O.Runs Instance Prop M B (2 ^ 29 + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14)) ∧
      ∀ a t, Ladder.Same (O.run Prop M B (a, t)) (toMlwe (O.world env matrix) full ω B a t) := by
  refine ⟨passOn (first_made full).code (.comp (accepts_made ω hω).code argsCode), ?_, fun O env matrix B w hB => ?_⟩
  · rw [size_passOn]; exact (Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)
  have one := passes (O := O) (α' := Prop) (first := fun i : Instance => pure ((i.1, shown full i.2), PK.of i.1 i.2))
    (last := fun (a : Bytes × Sig) k => accepts O.hash ω k a.1 a.2) (b := 50000) (n := 23000001)
    (n' := fun k => 330004 + (447000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) + 1) size_instance
    (fun i => (Ex.pure (h := (first_made full).spec _ i)).mono (fun _ _ => id) (Nat.le_succ _))
    (fun a k t u => (Ex.from (args u) ((accepts_made ω hω).spec O _ k a.1 a.2)).mono (fun _ _ => sized_le (by decide)) le_rfl)
    (fun k => total O) hB
  exact ⟨one.1, fun a t => one.2 (a, t)⟩
theorem toStmsis_runs (full : Bool) : ∃ M : Reduction, M.size ≤ 2 ^ 15 ∧ ∀ (O : Oracles) env matrix
    (B : KeyOnly (O.world env matrix)) w, O.Brief B w →
      O.Runs Instance World.Target M B (2 ^ 29 + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14)) ∧
      ∀ a t, Ladder.Same (O.run World.Target M B (a, t)) (toStmsis (O.world env matrix) full B a t) := by
  refine ⟨passOn (first_made full).code (.comp target_made.code argsCode), ?_, fun O env matrix B w hB => ?_⟩
  · rw [size_passOn]; exact (Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)
  have two := passes (O := O) (α' := World.Target) (first := fun i : Instance => pure ((i.1, shown full i.2), PK.of i.1 i.2))
    (last := fun (a : Bytes × Sig) k => recompute O.hash k a.1 a.2 >>= fun r => pure (r.1, r.2.1, a.2.z)) (n := 23000001)
    (n' := fun k => 330004 + (447000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) + 1) size_instance
    (fun i => (Ex.pure (h := (first_made full).spec _ i)).mono (fun _ _ => id) (Nat.le_succ _))
    (fun a k t u => Ex.from (args u) (target_made.spec O _ k a.1 a.2)) (fun k => total O) hB
  exact ⟨two.1, fun a t => two.2 (a, t)⟩
theorem keyOnly_of (h : Common.Ladder.KeyOnlyForgery) : KeyOnlyForgery := fun full ω hω => by
  obtain ⟨M₁, s₁, h₁⟩ := toMlwe_runs full ω hω; obtain ⟨M₂, s₂, h₂⟩ := toStmsis_runs full
  refine ⟨M₁, M₂, s₁, s₂, fun O env matrix B w hB => ⟨(h₁ O env matrix B w hB).1, (h₂ O env matrix B w hB).1, fun hW χ => ?_⟩⟩
  rw [mlwe_same (W := O.world env matrix) (h₁ O env matrix B w hB).2]
  exact ((h (O.world env matrix) full χ ω B).1 hW).trans
    (add_le_add_right (stmsis_same (W := O.world env matrix) (h₂ O env matrix B w hB).2).ge _)
end Cost.Ladder
