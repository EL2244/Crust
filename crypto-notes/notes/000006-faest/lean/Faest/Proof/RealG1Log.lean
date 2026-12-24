import Faest.Proof.RealG1Defs
import Faest.Proof.Encode
/-! Runs against the logged oracle, related to runs against the real cache. -/
namespace Faest
open Prog hiding pure bind

theorem SimLe.bits {α β : Type} {R : α → β → Prop} {bad : β → Prop} {m n : Nat}
    {φ : BitVec m → BitVec n} (hφ : Reg φ) {p : BitVec m → Prog Sig.empty α}
    {q : BitVec n → Prog Sig.empty β} (h : ∀ a, SimLe R bad (p a) (q (φ a))) :
    SimLe R bad ((Prog.bits m).bind p) ((Prog.bits n).bind q) := by
  intro f₁ f₂ h1 h2 h3 h4
  rw [expect_bind, expect_bind, expect_bits, expect_bits, ← hφ (fun b => (q b).expect f₂)]
  exact avg_mono fun a => h a f₁ f₂ h1 h2 h3 h4

namespace Ctx
variable {C : Ctx}

theorem Frame.refl (st : St C) : C.Frame st st := ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩
theorem Frame.trans {a b c : St C} (h : C.Frame a b) (h' : C.Frame b c) : C.Frame a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    fun q hq => h'.2.2.2.2 q (h.2.2.2.2 q hq)⟩
theorem Frame.cons (st : St C) (q : Query) : C.Frame st { st with log := q :: st.log } :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => List.mem_cons_of_mem _ h⟩

/-- A program run against the logged oracle over the lazily sampled one. -/
abbrev runL {α} (p : Prog C.O α) (st : St C) (g : Cache C.P.M) :
    Prog Sig.empty ((α × St C) × Cache C.P.M) := Faest.run (C.run (ask (S := C.O)) p st) g

theorem runL_pure {α} (a : α) (st : St C) (g) : runL (.pure a) st g = .pure ((a, st), g) := rfl
theorem runL_bind {α β} (p : Prog C.O α) (f : α → Prog C.O β) (st : St C) (g) :
    runL (p.bind f) st g = (runL p st g).bind fun r => runL (f r.1.1) r.1.2 r.2 := by
  simp only [runL, Faest.run, Ctx.run, simulate_bind]
theorem runL_bits (n : Nat) (st : St C) (g) :
    runL (bits n) st g = (bits n).bind fun a => .pure ((a, st), g) := rfl
theorem runL_query {α} (q : Query) (k : C.Ans → Prog C.O α) (st : St C) (g) :
    runL (.query (S := C.O) q k) st g =
      (runL (ask (S := C.O) q) st g).bind fun r => runL (k r.1.1) r.1.2 r.2 :=
  runL_bind (ask (S := C.O) q) k st g
theorem runL_ask (q : Query) (st : St C) (g) :
    runL (ask (S := C.O) q) st g = Faest.run (C.logged (ask (S := C.O)) q st) g :=
  congrArg (fun p => Faest.run p g) (simulate_ask (S := C.O) (C.logged (ask (S := C.O))) q st)
theorem runL_ask_prog {q : Query} {st : St C} {a} (h : st.prog.lookup q = some a) (g) :
    runL (ask (S := C.O) q) st g = .pure ((a, st), g) := by
  rw [runL_ask]; simp only [logged, h]; rfl
theorem runL_ask_gen {q : Query} {st : St C} (h : st.prog.lookup q = none) (g) :
    runL (ask (S := C.O) q) st g =
      (lazyRO q g).bind fun r => .pure ((r.1, { st with log := q :: st.log }), r.2) := by
  rw [runL_ask]; simp only [logged, h]; rfl
theorem lazyRO_hit {m} {q : Query} {c : Cache m} {a} (h : c.lookup q = some a) :
    lazyRO q c = .pure (a, c) := by simp only [lazyRO, h]
theorem lazyRO_miss {m} {q : Query} {c : Cache m} (h : c.lookup q = none) :
    lazyRO q c = (bits m).bind fun a => .pure (a, (q, a) :: c) := by simp only [lazyRO, h]

theorem frame_ask (q : Query) (st : St C) (g : Cache C.P.M) :
    All (fun y => C.Frame st y.1.2) (runL (ask (S := C.O) q) st g) := by
  cases h : st.prog.lookup q with
  | some a => rw [runL_ask_prog h]; exact Frame.refl st
  | none => rw [runL_ask_gen h]; exact all_bind.2 (all_of_forall (fun _ => Frame.cons st q) _)

theorem frame_run {α} (p : Prog C.O α) (st : St C) (g : Cache C.P.M) :
    All (fun y => C.Frame st y.1.2) (Faest.run (C.run (ask (S := C.O)) p st) g) := by
  induction p generalizing st g with
  | pure a => exact Frame.refl st
  | unif n k ih => exact fun i => ih i st g
  | query q k ih =>
    show All _ (runL (.query (S := C.O) q k) st g)
    rw [runL_query]
    exact (frame_ask q st g).bind fun r hr => (ih _ _ _).mono fun y hy => hr.trans hy

theorem bad_runL {α} {Hd : Query → Prop} (p : Prog C.O α) {st : St C} (g : Cache C.P.M)
    (h : ∃ q ∈ st.log, Hd q) : All (fun y => ∃ q ∈ y.1.2.log, Hd q) (runL p st g) :=
  (frame_run p st g).mono fun _ hy => let ⟨q, hq, hd⟩ := h; ⟨q, hy.2.2.2.2 q hq, hd⟩

theorem RelC.prog_none {Hd cR st g} (h : C.RelC Hd cR st g) {q : Query}
    (ht : q.tag = .H3 ∨ q.tag = .H5 ∨ q.tag = .H0 ∨ q.tag = .H4) : st.prog.lookup q = none := by
  cases hp : st.prog.lookup q with
  | none => rfl
  | some a => have := h.progTag q a hp; grind

theorem RelC.add_hid {Hd cR st g} (h : C.RelC Hd cR st g) {q : Query} (hq : Hd q) (a) :
    C.RelC Hd ((q, a) :: cR) st g :=
  ⟨fun q' hq' => by
    rw [lookup_cons_ne (by rintro rfl; exact hq' hq)]; exact h.view q' hq', h.hdTag, h.progTag, h.logged⟩

theorem RelC.log {Hd cR st g} (h : C.RelC Hd cR st g) (q : Query) :
    C.RelC Hd cR { st with log := q :: st.log } g :=
  ⟨h.view, h.hdTag, h.progTag, fun q' a hq => by
    rcases h.logged q' a hq with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (List.mem_cons_of_mem _ h1))⟩

theorem RelC.add_both {Hd cR st g} (h : C.RelC Hd cR st g) {q : Query} (hp : st.prog.lookup q = none)
    (hl : q.tag = .H0 ∨ q.tag = .H4 ∨ q ∈ st.log) (a) : C.RelC Hd ((q, a) :: cR) st ((q, a) :: g) :=
  ⟨fun q' hq' => by
    by_cases e : q' = q
    · subst e; rw [lookup_cons_self, lookup_cons_self, hp]; rfl
    · rw [lookup_cons_ne e, lookup_cons_ne e]; exact h.view q' hq',
   h.hdTag, h.progTag, fun q' b hq => by
    by_cases e : q' = q
    · subst e; exact hl
    · rw [lookup_cons_ne e] at hq; exact h.logged q' b hq⟩

theorem bad_ask {Hd cR st g} (h : C.RelC Hd cR st g) {q : Query} (hq : Hd q) :
    All (fun y => ∃ q ∈ y.1.2.log, Hd q) (runL (ask (S := C.O) q) st g) := by
  rw [runL_ask_gen (h.prog_none (by have := h.hdTag q hq; grind))]
  exact all_bind.2 (all_of_forall (fun _ => ⟨q, List.mem_cons_self, hq⟩) _)

theorem simLe_ask {Hd cR st g} (h : C.RelC Hd cR st g) (q : Query) :
    SimLe (fun x y => x.1 = y.1.1 ∧ C.RelC Hd x.2 y.1.2 y.2 ∧ C.Frame st y.1.2 ∧
        ∀ q', q' ≠ q → x.2.lookup q' = cR.lookup q')
      (fun y => ∃ q ∈ y.1.2.log, Hd q) (lazyRO q cR) (runL (ask (S := C.O) q) st g) := by
  by_cases hq : Hd q
  · exact SimLe.of_bad _ (bad_ask h hq)
  have hv := h.view q hq
  cases hp : st.prog.lookup q with
  | some a =>
    rw [hp] at hv
    rw [runL_ask_prog hp, lazyRO_hit hv]
    exact SimLe.pure ⟨rfl, h, Frame.refl st, fun _ _ => rfl⟩
  | none =>
    rw [hp] at hv
    rw [runL_ask_gen hp]
    cases hg : g.lookup q with
    | some a =>
      rw [hg] at hv
      rw [lazyRO_hit hv, lazyRO_hit hg]
      exact SimLe.pure ⟨rfl, h.log q, Frame.cons st q, fun _ _ => rfl⟩
    | none =>
      rw [hg] at hv
      rw [lazyRO_miss hv, lazyRO_miss hg, Prog.bind_assoc']
      exact SimLe.bits Reg.id fun a => SimLe.pure
        ⟨rfl, (h.log q).add_both hp (.inr (.inr List.mem_cons_self)) a, Frame.cons st q,
          fun q' e => lookup_cons_ne e a cR⟩

theorem simLe_logged {α} {Hd cR st g} (h : C.RelC Hd cR st g) (p : Prog C.O α) :
    SimLe (fun x y => x.1 = y.1.1 ∧ C.RelC Hd x.2 y.1.2 y.2 ∧ C.Frame st y.1.2)
      (fun y => ∃ q ∈ y.1.2.log, Hd q)
      (Faest.run p cR) (Faest.run (C.run (ask (S := C.O)) p st) g) := by
  induction p generalizing cR st g with
  | pure a => exact SimLe.pure ⟨rfl, h, Frame.refl st⟩
  | unif n k ih =>
    intro f₁ f₂ h1 h2 h3 h4
    show (Prog.unif n fun i => Faest.run (k i) cR).expect f₁ ≤ (Prog.unif n fun i => runL (k i) st g).expect f₂
    rw [expect_unif, expect_unif]
    exact avg_mono fun i => ih i h f₁ f₂ h1 h2 h3 h4
  | query q k ih =>
    show SimLe _ _ ((lazyRO q cR).bind fun r => Faest.run (k r.1) r.2) (runL (.query (S := C.O) q k) st g)
    rw [runL_query]
    refine (simLe_ask h q).bind (fun x y ⟨e, hr, hf, _⟩ => ?_) fun y hy => bad_runL _ _ hy
    rw [e]
    exact (ih _ hr).mono (fun a b ⟨e', hr', hf'⟩ => .inl ⟨e', hr', hf.trans hf'⟩) fun _ hb => hb

theorem simLe_unlogged {α} {Hd cR st g} (h : C.RelC Hd cR st g) (p : Prog C.O α)
    (hp : p.AtMost (fun q : Query => !(q.tag = .H0 || q.tag = .H4)) 0) :
    SimLe (fun x y => x.1 = y.1 ∧ C.RelC Hd x.2 st y.2) (fun _ => False)
      (Faest.run p cR) (Faest.run p g) := by
  induction p generalizing cR g with
  | pure a => exact SimLe.pure ⟨rfl, h⟩
  | unif n k ih =>
    intro f₁ f₂ h1 h2 h3 h4
    show (Prog.unif n fun i => Faest.run (k i) cR).expect f₁ ≤ (Prog.unif n fun i => Faest.run (k i) g).expect f₂
    rw [expect_unif, expect_unif]
    exact avg_mono fun i => ih i h (hp i) f₁ f₂ h1 h2 h3 h4
  | query q k ih =>
    have ht : q.tag = .H0 ∨ q.tag = .H4 := by
      refine Classical.byContradiction fun hn => ?_
      have : (!(decide (q.tag = .H0) || decide (q.tag = .H4))) = true := by simpa using hn
      simp only [AtMost, this, ite_true] at hp; omega
    have hk : ∀ r, (k r).AtMost (fun q : Query => !(q.tag = .H0 || q.tag = .H4)) 0 := by
      have : ¬ (!(decide (q.tag = .H0) || decide (q.tag = .H4))) = true := by
        rcases ht with e | e <;> simp [e]
      unfold AtMost at hp; rwa [ite_eq_right this] at hp
    have hq : ¬ Hd q := fun hq => by have := h.hdTag q hq; grind
    have hpn := h.prog_none (q := q) (by grind)
    have hv := h.view q hq
    rw [hpn] at hv
    show SimLe _ _ ((lazyRO q cR).bind fun r => Faest.run (k r.1) r.2)
      ((lazyRO q g).bind fun r => Faest.run (k r.1) r.2)
    cases hg : g.lookup q with
    | some a =>
      rw [hg] at hv
      rw [lazyRO_hit hv, lazyRO_hit hg]
      exact ih a h (hk a)
    | none =>
      rw [hg] at hv
      rw [lazyRO_miss hv, lazyRO_miss hg, Prog.bind_assoc', Prog.bind_assoc']
      exact SimLe.bits Reg.id fun a => ih a (h.add_both hpn (by grind) a) (hk a)

theorem run_h5_bind {β} (iv e l) (k : BitVec 10 → Prog C.O β) (c : Cache C.P.M) :
    Faest.run ((C.h5 iv e l).bind k) c =
      (lazyRO ⟨.H5, C.h5Input iv e l⟩ c).bind fun r => Faest.run (k (r.1.setWidth 10)) r.2 := rfl
theorem runL_h5_bind {β} (iv e l) (k : BitVec 10 → Prog C.O β) (st : St C) (g) :
    runL ((C.h5 iv e l).bind k) st g =
      (runL (ask (S := C.O) ⟨.H5, C.h5Input iv e l⟩) st g).bind fun r =>
        runL (k (r.1.1.setWidth 10)) r.1.2 r.2 :=
  runL_query (C := C) ⟨.H5, C.h5Input iv e l⟩ (fun a => k (a.setWidth 10)) st g

theorem simLe_gate {Hd cR st g} (h : C.RelC Hd cR st g) (iv : BitVec 128) (off l : C.Key) (e : Nat)
    (γ : Bool) (hd : Hd ⟨.H5, C.h5Input iv e (if γ then l else l ^^^ off)⟩)
    (hn : cR.lookup ⟨.H5, C.h5Input iv e (if γ then l else l ^^^ off)⟩ = none) :
    SimLe (fun x y => x.1 = y.1.1 ∧ C.RelC Hd x.2 y.1.2 y.2 ∧ C.Frame st y.1.2 ∧
        ∀ q', (∀ X, q' ≠ ⟨.H5, C.h5Input iv e X⟩) → x.2.lookup q' = cR.lookup q')
      (fun y => ∃ q ∈ y.1.2.log, Hd q)
      (Faest.run ((C.h5 iv e l).bind fun h0 => (C.h5 iv e (l ^^^ off)).bind fun h1 => .pure (h0, h1)) cR)
      (runL ((C.h5 iv e (if γ then l ^^^ off else l)).bind fun h =>
        (bits 10).bind fun ζ => .pure (if γ then (ζ, h) else (h, ζ))) st g) := by
  have hM : 10 ≤ C.P.M := by unfold Params.M; omega
  rw [run_h5_bind, runL_h5_bind]
  cases γ with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hd hn ⊢
    by_cases hq : (⟨.H5, C.h5Input iv e (l ^^^ off)⟩ : Query) = ⟨.H5, C.h5Input iv e l⟩
    · exact SimLe.of_bad _ ((bad_ask h (hq ▸ hd)).bind fun y hy => bad_runL _ _ hy)
    refine (simLe_ask h _).bind (fun x y ⟨e1, hr, hf, hl⟩ => ?_) fun y hy => bad_runL _ _ hy
    rw [run_h5_bind, lazyRO_miss ((hl _ hq).trans hn), Prog.bind_assoc', runL_bind, runL_bits,
      Prog.bind_assoc']
    refine SimLe.bits (Reg.setWidth hM) fun a => SimLe.pure ⟨by simp [e1], hr.add_hid hd a, hf, fun q' hq' => ?_⟩
    exact (lookup_cons_ne (hq' _) a _).trans (hl _ (hq' _))
  | true =>
    simp only [ite_true] at hd hn ⊢
    rw [lazyRO_miss hn, Prog.bind_assoc']
    intro f₁ f₂ h1 h2 h3 h4
    have hR : ((runL (ask (S := C.O) ⟨.H5, C.h5Input iv e (l ^^^ off)⟩) st g).bind fun r =>
        runL ((bits 10).bind fun ζ => .pure (ζ, r.1.1.setWidth 10)) r.1.2 r.2).expect f₂ =
        ((bits 10).bind fun ζ => (runL (ask (S := C.O) ⟨.H5, C.h5Input iv e (l ^^^ off)⟩) st g).bind
          fun r => .pure (((ζ, r.1.1.setWidth 10), r.1.2), r.2)).expect f₂ := by
      simp only [expect_bind, runL_bind, runL_bits, runL_pure, expect_pure]
      exact expect_comm _ _ _
    refine le_of_le_of_eq ?_ hR.symm
    refine SimLe.bits (Reg.setWidth hM) (fun a => ?_) f₁ f₂ h1 h2 h3 h4
    show SimLe _ _ ((lazyRO _ _).bind fun r => .pure ((a.setWidth 10, r.1.setWidth 10), r.2)) _
    refine (simLe_ask (h.add_hid hd a) _).bind (fun x y ⟨e1, hr, hf, hl⟩ => SimLe.pure
      ⟨by simp [e1], hr, hf, fun q' hq' => ?_⟩) fun y hy => hy
    exact (hl _ (hq' _)).trans (lookup_cons_ne (hq' _) a _)

theorem simLe_gates {Hd cR st g} (h : C.RelC Hd cR st g) (iv : BitVec 128) (off : C.Key) (γ : Nat → Bool)
    (L : List (C.Key × Nat)) (hn : (L.map (·.2)).Nodup) (hl : ∀ le ∈ L, le.2 < 2 ^ 32)
    (hh : ∀ le ∈ L, let q : Query := ⟨.H5, C.h5Input iv le.2 (if γ le.2 then le.1 else le.1 ^^^ off)⟩
      Hd q ∧ cR.lookup q = none) :
    SimLe (fun x y => x.1 = y.1.1 ∧ C.RelC Hd x.2 y.1.2 y.2 ∧ C.Frame st y.1.2)
      (fun y => ∃ q ∈ y.1.2.log, Hd q)
      (Faest.run (C.gatesReal iv off L) cR)
      (Faest.run (C.run (ask (S := C.O))
        (C.gatesTree iv γ (L.map fun le => (if γ le.2 then le.1 ^^^ off else le.1, le.2))) st) g) := by
  induction L generalizing cR st g with
  | nil => exact SimLe.pure ⟨rfl, h, Frame.refl st⟩
  | cons le L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have h0 := hh le List.mem_cons_self
    have hA : Faest.run (C.gatesReal iv off (le :: L)) cR =
        (Faest.run ((C.h5 iv le.2 le.1).bind fun h0 => (C.h5 iv le.2 (le.1 ^^^ off)).bind fun h1 =>
          .pure (h0, h1)) cR).bind fun x => (Faest.run (C.gatesReal iv off L) x.2).bind fun x' =>
            .pure (x.1 :: x'.1, x'.2) := by
      simp only [gatesReal, mapList, Faest.run, simulate_bind, simulate_pure]
    have hB : runL (C.gatesTree iv γ ((le :: L).map fun le =>
          (if γ le.2 then le.1 ^^^ off else le.1, le.2))) st g =
        (runL ((C.h5 iv le.2 (if γ le.2 then le.1 ^^^ off else le.1)).bind fun h =>
          (bits 10).bind fun ζ => .pure (if γ le.2 then (ζ, h) else (h, ζ))) st g).bind fun y =>
          (runL (C.gatesTree iv γ (L.map fun le =>
            (if γ le.2 then le.1 ^^^ off else le.1, le.2))) y.1.2 y.2).bind fun y' =>
            .pure ((y.1.1 :: y'.1.1, y'.1.2), y'.2) := by
      rw [List.map_cons, gatesTree, mapList, runL_bind]
      congr 1; funext y; rw [runL_bind]; rfl
    show SimLe _ _ _ (runL _ st g)
    rw [hA, hB]
    refine (simLe_gate h iv off le.1 le.2 (γ le.2) h0.1 h0.2).bind
      (fun x y ⟨e1, hr, hf, hk⟩ => ?_) fun y hy => (bad_runL _ _ hy).bind fun _ hy' => hy'
    refine (ih hr hn.2 (fun a ha => hl a (List.mem_cons_of_mem _ ha)) fun a ha => ?_).bind
      (fun x' y' ⟨e2, hr', hf'⟩ => SimLe.pure ⟨by simp [e1, e2], hr', hf.trans hf'⟩) fun _ hy => hy
    have ha' := hh a (List.mem_cons_of_mem _ ha)
    refine ⟨ha'.1, (hk _ fun X hX => hn.1 ?_).trans ha'.2⟩
    have := (h5Input_inj (hl a (List.mem_cons_of_mem _ ha)) (hl le List.mem_cons_self)
      (congrArg Query.inp hX)).2.1
    exact this ▸ List.mem_map_of_mem ha

end Ctx
end Faest
