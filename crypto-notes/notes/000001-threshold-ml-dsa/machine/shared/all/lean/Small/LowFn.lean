import Small.LowEnter
import Lang.Heap
/-! Callees. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

theorem andThen_read {x : Out} {k : Ir.St → Out} {s : Ir.St} (hx : ∀ r, x = some r → r.2.2.read = s.read)
    (hk : ∀ s' r, k s' = some r → r.2.2.read = s'.read) (r) (h : x.andThen k = some r) : r.2.2.read = s.read := by
  match x, hx, h with
  | none, _, h => cases h
  | some (t, true, s1), hx, h => exact hx r h
  | some (t, false, s1), hx, h =>
    obtain ⟨r', e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (hk s1 r' e).trans (hx _ rfl)
theorem rounds_read {f : Ir.St → Out} {test : Ir.St → Bool} (hf : ∀ s r, f s = some r → r.2.2.read = s.read) :
    ∀ n s r, rounds f test n s = some r → r.2.2.read = s.read
  | 0, _, _, h => nomatch h
  | n + 1, s, r, h => andThen_read (hf s) (fun s' r h => by
      split at h
      · exact rounds_read hf n s' r h
      · split at h <;> cases h; rfl) r h
theorem ins_read {base fp : Nat} {s : Ir.St} {i : Ins} {r} (h : i.run base fp s = some r) : r.1.read = s.read := by
  unfold Ins.run at h
  split at h <;> (try dsimp only at h) <;> (try split at h) <;> cases h <;> rfl
/-- The ranges that are only read stay. -/
theorem exec_read {E : Env} {enter fp frame} (c : Code) : ∀ s r, exec E enter fp frame c s = some r → r.2.2.read = s.read := by
  induction c with
  | skip | exit | zero => intro s r h; rw [Ir.exec] at h; cases h; rfl
  | seq a b iha ihb => intro s r h; rw [Ir.exec] at h; exact andThen_read (iha s) ihb r h
  | ins i =>
    intro s r h
    rw [Ir.exec] at h
    obtain ⟨r', e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ins_read e
  | ite c a b x y ihx ihy =>
    intro s r h
    rw [Ir.exec] at h
    split at h
    · obtain ⟨r', e, rfl⟩ := Option.map_eq_some_iff.1 h
      split at e
      · exact ihx s r' e
      · exact ihy s r' e
    · cases h
  | loop i hi st body ih =>
    intro s r h
    rw [Ir.exec] at h
    split at h
    · obtain ⟨r', e, rfl⟩ := Option.map_eq_some_iff.1 h
      exact rounds_read (fun s r h => andThen_read (ih s) (fun s' r h => by split at h <;> cases h; rfl) r h) _ s r' e
    · cases h
  | call f args dst =>
    intro s r h
    rw [Ir.exec] at h
    split at h
    · split at h
      · split at h <;> cases h
        cases dst <;> rfl
      · cases h
    · split at h
      · simp only [hook, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨_, -, _, -, rfl⟩ := h; rfl
      · cases h
    · split at h
      · simp only [out, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨_, -, _, -, h⟩ := h
        split at h
        · cases h; rfl
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨_, -, h⟩ := h
          split at h
          · cases h; rfl
          · split at h <;> cases h <;> rfl
      · cases h
    · cases h

theorem Mem.used (hG : G.Ok) {bl m lim a} {s : Ir.St} (h : Mem G bl m s lim) (hi : inside (s.read ++ s.write) a 1 = true) :
    ¬(lim ≤ a ∧ a < G.top) := by
  obtain ⟨r, hr, x, y⟩ := inside_iff.1 hi
  have sp := h.span
  rcases List.mem_append.1 hr with k | k
  · have := (hG.read r (h.read ▸ k)).2; simp only [Processor.apart] at this; omega
  · have := (h.safe r k).2.1; simp only [Processor.apart] at this; omega
/-- Memory changes in the free part of the workspace only. -/
theorem Mem.spare (hG : G.Ok) {bl m lim} {s s' : Ir.St} (h : Mem G bl m s lim) (h1 : s'.read = s.read) (h2 : s'.write = s.write)
    (h3 : s'.mem.size = s.mem.size) (h4 : ∀ a, ¬(lim ≤ a ∧ a < G.top) → rd s'.mem a = rd s.mem a) : Mem G bl m s' lim := by
  refine ⟨h3.trans h.size, h1.trans h.read, h.span, h2 ▸ h.safe, fun a p => ?_, h.len, fun j b e => ?_, h.apart⟩
  · rw [h4 a (h.used hG (inside_left (h.read ▸ p))), h.fixed a p]
  · obtain ⟨x, y, z⟩ := h.blk j b e
    refine ⟨x, ⟨by rw [h1, h2]; exact y.1, fun i hi => Eq.trans (load_same fun u p q => ?_) (y.2 i hi)⟩, h2 ▸ z⟩
    rw [h4 u (h.used hG (inside_sub (y.entry hi).2.1 p (by omega)))]

theorem fnOk_of_claim (hG : G.Ok) {p : Proc} (hp : p ∈ G.L) (hc : Claim G p.body) {q : Fn} (hq : fnOf G.C p = some q) :
    FnOk G p q (fnFlow G.C p) := by
  intro dep d bl vs rs m s t r hf ht hd hm ha hv hb
  obtain ⟨kb, kt⟩ := hG.procs p hp
  cases hvec : G.C.vec p with
  | some z =>
    obtain ⟨q', g⟩ := z
    obtain rfl : q' = q := by simpa [fnOf, hvec] using hq
    rcases hG.vec p q' g hvec with ⟨l0, ps, gf, ok⟩ | ok
    case inr => simpa only [fnFlow, hvec] using ok G hG.size hG.read dep d bl vs rs m s t r hf ht hd hm ha hv hb
    rw [ps] at hv ⊢
    obtain ⟨len, nv, vw⟩ := enter_view (gap := q'.gap) (frame := q'.frame) hG l0 hm ha hv
    have sz := hG.size
    have sp := hm.span
    have ms := hm.size
    obtain ⟨m', rfl, ar, fin⟩ := ok G.E (run G.E dep) d _ _ s _ t r hd.1 vw nv (fun T hT => by
      rw [hd.1]
      refine hm.tab hG ?_
      obtain ⟨e, he, hT⟩ := List.mem_flatMap.1 hT
      exact (List.mem_cons.1 he).elim (fun x => kt T (x ▸ hT)) fun x => kb.tabs e x T hT) (by omega) (by omega) (fun r hr => by
      rcases List.mem_append.1 hr with k | k
      · have := (hG.read r (hm.read ▸ k)).2; simp only [Processor.apart] at this ⊢; omega
      · have := (hm.safe r k).2.1; simp only [Processor.apart] at this ⊢; omega) hb
    refine ⟨len, m', _, rfl, fun v ev => ?_⟩
    obtain ⟨x, u, s', e, y1, y2, y3, y4, y5, y6⟩ := fin v ev
    have y4 : ∀ a, ¬(d.fp ≤ a ∧ a < G.top) → rd s'.mem a = rd s.mem a := fun a p => y4 a (by omega)
    refine ⟨x, u, s', e, y1, y2, Mem.vars (hm.spare hG (exec_read _ s _ e) rfl y3 y4) ?_, fun a _ p => y4 a p, y5, fun κ => ?_⟩
    · simp [left, ar, entered, Head.frame, l0]
    · simp only [fnFlow, hvec]; exact y6 _
  | none =>
    simp only [fnOf, hvec, Option.map_none, Option.none_or, lowFn, Option.bind_eq_bind, Option.map_eq_some_iff, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.exists] at hq
    obtain ⟨q', f, ⟨y, n, ps, h0, b, f', h1, c, o, n1, g, h2, h3⟩, rfl⟩ := hq
    cases h3
    obtain ⟨yh, yt, len, s1, bl', e1, d1, r1, sc, back⟩ := enter_sound (enter := run G.E dep) hG h0 ht hd hm ha hv nofun
    refine ⟨len, ?_⟩
    obtain ⟨u2, z, s2, e2, nl, k⟩ := hc y n b f h1 kb dep (d.enter d.fp y d.ad) bl' _ _ s1 t r hf.right.left r1 sc (d1 ▸ hb)
    rcases r with _ | ⟨m', k'⟩
    · have := k.2.1; rw [yt] at this; cases this
    · obtain ⟨rfl, k1, k2, k3, k4⟩ := k
      refine ⟨m', k', rfl, fun v ev => ?_⟩
      obtain ⟨-, -, x3, u3, s3, e3, q3, v3, w3⟩ := lowE_sound (enter := run G.E dep) (frame := y.frame) k2.dyn.1 p.res h2 (Nat.le_refl _)
        (k2.view hG) (only_true _) (fun T hT => k2.dyn.1 ▸ k2.mem.tab hG (kt T hT)) ev
      obtain ⟨a1, a2⟩ := back m' s3 (k2.mem.same q3) (q3.write.trans k3.write) (k3.mem.trans (.of_mem q3.mem))
      refine ⟨yh ▸ x3, [] ++ (u2 ++ u3.map Ev.leak), s3, exec_seq e1 (exec_seq e2 e3), by simpa using v3, q3.done.trans k1, a1, a2,
        by rw [List.nil_append, noLeak_append, nl, noLeak_leaks, List.append_nil], fun κ => ?_⟩
      simp only [fnFlow, hvec, h0, h1, h2]
      exact (d1 ▸ k4 _ :).trans (Words.run_turns w3 _)
end Small
