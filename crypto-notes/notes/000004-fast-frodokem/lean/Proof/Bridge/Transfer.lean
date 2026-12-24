import Proof.Bridge.Walk
import Proof.Common.Logged
import Proof.Common.Returns

/-! # A run of the working model up to the return is a run of the shared model -/

namespace FrodoAsm.Bridge

open Isa Isa.Core trace_event

variable {S : Type} {step : S → S → Prop} {ret P Q : S → Prop}

theorem returns_with_and {s : S} (h : returns_with step ret P s) (g : returns_with step ret Q s) :
    returns_with step ret (fun s => P s ∧ Q s) s := by
  unfold returns_with at *
  induction h with
  | now h =>
    cases g with
    | now g => exact .now ⟨h.1, h.2.1, fun s' hs => ⟨h.2.2 s' hs, g.2.2 s' hs⟩⟩
    | later g _ => exact absurd h.1 g.choose_spec.1
  | later h _ ih =>
    cases g with
    | now g => exact absurd g.1 h.choose_spec.1
    | later _ g => exact .later h fun s' hs => ih s' hs (g s' hs)

/-- The working model, with its events `ev` and the relation `R` to states of the shared model. -/
structure Tied (A : Arch) (src : W → W) (step : S → S → Prop) (ret : S → Prop)
    (ev : S → List trace_event) (R : S → State → Prop) : Prop where
  grows : ∀ s s', step s s' → ev s <:+ ev s' ∨ step s s
  ret : ∀ {s t} {l : List Byte}, R s t → t.mem.bytes t.rip l.length = l → A.ret.length ≤ l.length →
    (ret s ↔ A.ret <+: l)
  long : ∀ {l n i}, A.read l = some (n, i) → A.ret.length ≤ l.length
  sim : ∀ {l n i μ s t} (u : Loc → W), A.read l = some (n, i) → Instr.effect i = some μ → R s t →
    t.mem.bytes t.rip l.length = l → t.rip.toNat % A.c.align = 0 → (∀ s', step s s') ∨
    ∃ t' e, μ.step (fun _ => 0) (t.rip + BitVec.ofNat 64 n) u t = some (t', e) ∧
      ∃ s', step s s' ∧ R s' t' ∧ ev s' = told μ (src (t.rip + BitVec.ofNat 64 n)) e t'.rip ++ ev s

variable {A : Arch} {src : W → W} {ev : S → List trace_event} {R : S → State → Prop}

theorem Tied.suffix (T : Tied A src step ret ev R) {evs} (hP : ∀ s, P s → ev s = evs)
    {s : S} (h : returns_with step ret P s) : ev s <:+ evs := by
  unfold returns_with at h
  induction h with
  | @now s h =>
    obtain ⟨s', hs⟩ := h.2.1
    rcases T.grows s s' hs with g | g
    · exact hP s' (h.2.2 s' hs) ▸ g
    · exact hP s (h.2.2 s g) ▸ List.suffix_refl _
  | @later s ex all ih =>
    obtain ⟨s', hs⟩ := ex
    rcases T.grows s s' hs.2 with g | g
    · exact g.trans (ih s' hs)
    · exact ih s ⟨hs.1, g⟩

theorem inbounds_of_told {μ a e dst x rd ws} (h : Shape μ a e)
    (g : trace_within (told μ x e dst) rd ws) : inbounds [e] rd ws := by
  refine List.forall_mem_singleton.2 fun sz => ?_
  cases st : e.isStore with
  | true => exact g.2 e.addr e.size (by simp [told, st])
  | false =>
    refine g.1 e.addr e.size ?_
    have u := h.used
    have := h.size
    have := h.isStore
    cases hx : μ.acc <;> simp_all [told, size, isStore]

theorem apart_of_inbounds {e : Event} {rd ws : List (W × Nat)} (h : inbounds [e] rd ws) {c : W × Nat}
    (ha : ∀ r ∈ ws, no_overlap c r) (st : e.isStore = true) : no_overlap c (e.addr, e.size) := by
  intro i hi j hj q
  obtain ⟨r, hr, g⟩ := h e List.mem_cons_self (by dsimp only at hj; omega)
  obtain ⟨k, hk, q'⟩ := g j hj
  exact ha r (by simpa [st] using hr) i hi k hk (q.trans q')

theorem runM_cons {f o n u s t e s' es} (a : stepM f o (u 0) s = some (t, e))
    (b : runM f o n (fun i => u (i + 1)) t = some (s', es)) :
    runM f o (n + 1) u s = some (s', e :: es) := by
  simp only [runM, a, b]

theorem transfer (F : Fetches A) (T : Tied A src step ret ev R) {mc : List Byte} {k At} {pc : W}
    (C : Closed A mc k [] At) (hp : pc.toNat % A.c.align = 0) {evs rd ws}
    (hP : ∀ s, P s → ev s = evs ∧ trace_within evs rd ws) (no : ∃ s, ¬ P s)
    (ha : ∀ r ∈ ws, no_overlap (pc, mc.length) r) {s : S} (h : returns_with step ret P s) :
    ∀ {t o p} (u : Nat → Loc → W), R s t → At o p → t.rip = pc + BitVec.ofNat 64 o →
      t.mem.bytes pc mc.length = mc →
      ∃ n t' es s' l, runM A.c.fetch watched n u t = some (t', es) ∧ R s' t' ∧ P s' ∧
        evs = l ++ ev s ∧ Walk A src mc pc o l es ∧ inbounds es rd ws ∧
        (∀ e ∈ es, (e.rip - pc).toNat < mc.length) ∧
        (∀ x, A.own x = false → t'.reg x = t.reg x) ∧
        ∀ a, (∀ r ∈ ws, no_overlap (a, 1) r) → t'.mem a = t.mem a := by
  have hb : ∀ {s}, returns_with step ret P s → trace_within evs rd ws := fun h =>
    let ⟨w, hw⟩ := surely_exists (surely_of_returns_with h); (hP w hw).2
  -- One step at a row, for a state that does not step to every state.
  have one {s t o p} (u : Loc → W) (r : R s t) (a : At o p) (hi : t.rip = pc + BitVec.ofNat 64 o)
      (hc : t.mem.bytes pc mc.length = mc) (tame : ¬ ∀ s', step s s') :
      ∃ m i μ t' e s', A.read (mc.drop o) = some (m, i) ∧ Instr.effect i = some μ ∧
        stepM A.c.fetch watched u t = some (t', e) ∧ step s s' ∧ R s' t' ∧
        Shape μ (pc + BitVec.ofNat 64 o) e ∧
        ev s' = told μ (src (pc + BitVec.ofNat 64 (o + m))) e t'.rip ++ ev s ∧
        e.leaks = (hop μ pc (o + m) t'.rip).1 ∧ Goes A k At pc p t t' e (hop μ pc (o + m) t'.rip).2 ∧
        (ret s ↔ ∀ dst, (hop μ pc (o + m) dst).2 = none) ∧
        (∀ x, A.own x = false → t'.reg x = t.reg x) ∧
        (inbounds [e] rd ws → t'.mem.bytes pc mc.length = mc ∧
          ∀ a, (∀ r ∈ ws, no_overlap (a, 1) r) → t'.mem a = t.mem a) := by
    obtain ⟨m, i, μ, hr, hμ, ht, al, r1, -, g⟩ := at_row (pc := pc) F C a
    obtain ⟨e1, g⟩ := g t hc hp hi u
    have here := hi ▸ bytes_drop hc o
    have al : t.rip.toNat % A.c.align = 0 := by
      rw [hi, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ F.dvd, Nat.add_mod,
        Nat.mod_mod_of_dvd _ F.dvd, hp, al]
      simp
    obtain ⟨t', e, st, s', hs, r', he⟩ := (T.sim u hr hμ r here al).resolve_left tame
    rw [hi, BitVec.add_assoc, ← BitVec.ofNat_add] at st he
    have st' := step_shown (shown i μ) st
    have D := does st'
    simp only [Bridge.tame, Bool.and_eq_true, List.all_eq_true] at ht
    refine ⟨m, i, μ, t', _, s', hr, hμ, e1.trans st', hs, r', ⟨D.rip.trans hi, D.size, D.isStore, D.addr, ht.2⟩,
      he, (g _ _ D).1, (g _ _ D).2, (T.ret r here (T.long hr)).trans r1,
      fun x hx => D.reg x fun c => by simp [ht.1.1 x c] at hx,
      fun b => ⟨D.code (apart_of_inbounds b ha) hc, fun a ha => ?_⟩⟩
    simpa using D.keeps (apart_of_inbounds b ha) Nat.zero_lt_one
  have inside {μ o p e} (a : At o p) (sh : Shape μ (pc + BitVec.ofNat 64 o) e) :
      (e.rip - pc).toNat < mc.length := by
    rw [sh.rip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (C o p a).1
  unfold returns_with at h
  induction h with
  | @now s h =>
    intro t o p u r a hi hc
    obtain ⟨m, i, μ, t', e, s', hr, hμ, st, hs, r', sh, he, lk, -, rt, own, mem⟩ :=
      one (u 0) r a hi hc fun all => no.elim fun d hd => hd (h.2.2 d (all d))
    have ps := h.2.2 s' hs
    have e1 := (hP s' ps).1.symm.trans he
    have b := inbounds_of_told sh ((trace_within_append ..).1 (e1 ▸ (hP s' ps).2)).1
    exact ⟨1, t', [e], s', _, runM_cons st rfl, r', ps, e1,
      .last hr hμ sh (Prod.ext lk.symm (rt.1 h.1 _)), b,
      List.forall_mem_singleton.2 (inside a sh), own, (mem b).2⟩
  | @later s ex all ih =>
    intro t o p u r a hi hc
    have nr := ex.choose_spec.1
    obtain ⟨m, i, μ, t', e, s', hr, hμ, st, hs, r', sh, he, lk, go, rt, own, mem⟩ :=
      one (u 0) r a hi hc fun w => nr (now_of_loop (.later ex all) ⟨nr, w s⟩).1
    have rest := all s' ⟨nr, hs⟩
    obtain ⟨l, hl⟩ := T.suffix (fun s h => (hP s h).1) rest
    have b := hb rest
    rw [← hl, he, trace_within_append, trace_within_append] at b
    have b := inbounds_of_told sh b.2.1
    cases hh : (hop μ pc (o + m) t'.rip).2 with
    | none =>
      refine absurd (rt.2 fun dst => ?_) nr
      revert hh
      unfold hop
      repeat' split
      all_goals simp
    | some o' =>
      rw [hh] at go
      obtain ⟨hi', q, a', -⟩ := go
      obtain ⟨n, t'', es, s'', l', run, r'', ps, e', w, ib, ic, own', mem'⟩ :=
        ih s' ⟨nr, hs⟩ (fun i => u (i + 1)) r' a' hi' (mem b).1
      exact ⟨n + 1, t'', e :: es, s'', _, runM_cons st run, r'', ps,
        by rw [e', he, List.append_assoc], .more hr hμ sh (Prod.ext lk.symm hh) w,
        List.forall_mem_cons.2 ⟨b e List.mem_cons_self, ib⟩, List.forall_mem_cons.2 ⟨inside a sh, ic⟩,
        fun x hx => (own' x hx).trans (own x hx), fun x hx => (mem' x hx).trans ((mem b).2 x hx)⟩

end FrodoAsm.Bridge
