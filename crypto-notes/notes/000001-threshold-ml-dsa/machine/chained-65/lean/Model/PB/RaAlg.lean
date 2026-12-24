import Model.PB.RaEng
import Model.PB.Alg
namespace E2E.PB.Ra
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

theorem Sec.ext' {a b : Sec} (hp : ∀ n, a.p n = b.p n) (hq : ∀ n, a.q n = b.q n) : a = b := by
  obtain ⟨p, q⟩ := a; obtain ⟨p', q'⟩ := b
  rw [show p = p' from funext hp, show q = q' from funext hq]
theorem plus_congr (a c : Vec) {C C' : List Id} {i i' : Id} (hp : ell ptP C (ptP i) = ell ptP C' (ptP i'))
    (hq : ell ptQ C (ptQ i) = ell ptQ C' (ptQ i')) : a.plus c C i = a.plus c C' i' := by unfold Vec.plus; rw [hp, hq]

theorem new_ids : (List.finRange 256).filter (fun j : Id => decide (128 ≤ j.val)) =
    ((List.finRange 256).filter fun j : Id => decide (j.val < 128)).map (· + 128) := by decide +kernel
theorem pt_up {p : Nat} [FermatPrime p] (i : Id) : (placePt (i + 128) : Zp p) = placePt i := by
  unfold placePt; congr 2
  rw [Fin.val_add]; show (i.val + 128) % 256 % 128 = _; omega
theorem pt_down {p : Nat} [FermatPrime p] (j : Id) : (placePt (j - 128) : Zp p) = placePt j := by
  unfold placePt; congr 2
  rw [Fin.val_sub]; show (256 - 128 + j.val) % 256 % 128 = _; omega
theorem ell_down {p : Nat} [FermatPrime p] {R R' : Par} (h : Follows R R') (j : Id) :
    ell (placePt : Id → Zp p) R'.cStore (placePt j) = ell placePt R.cOld (placePt (down R' j)) := by
  have hc := h.2.2.2
  unfold Par.cStore down
  by_cases k : R'.kind = .reshare
  · simp only [k, if_true] at hc ⊢
    have : R'.cNew = R.cOld.map (· + 128) := by
      unfold Par.cNew Par.cOld Par.cor
      rw [new_ids, List.filter_map]
      congr 1
      exact List.filter_congr fun i hi => (hc i (by simpa using (List.mem_filter.1 hi).2)).symm
    rw [this, pt_down]; unfold ell; rw [lprod_map]
    exact lprod_congr fun c _ => by rw [pt_up]
  · simp only [k, if_false] at hc ⊢
    have : R'.cOld = R.cOld := by
      unfold Par.cOld Par.cor
      exact List.filter_congr fun i hi => (hc i (by simpa using (List.mem_filter.1 hi).2)).symm
    rw [this]

theorem hon_len {R : Par} (hR : R.Ok) : R.f + 1 ≤ (R.hon R.S).length := by
  have hn : R.S.Nodup := hR.S_sorted.imp fun h => Fin.ne_of_lt h
  have := MM.Share.honest_ge hn hR.S_cor hR.S_len
  rw [List.filter_congr (q := fun i => !R.C i) fun i hi => by
    have := hR.S_old i hi
    cases c : R.C i <;> simp [Par.cOld, Par.cor, c, this]] at this
  exact this
theorem interp_ell {p : Nat} [FermatPrime p] (hp : 256 < p) {R : Par} (hR : R.Ok) :
    interp (placePt : Id → Zp p) (R.hon R.S) (fun j => ell placePt R.cOld (placePt j)) 0 = 1 := by
  have hn : R.S.Nodup := hR.S_sorted.imp fun h => Fin.ne_of_lt h
  rw [interp_poly (S := R.hon R.S) (placePt_distinct hp (hn.filter _) (Or.inl fun i hi => hR.S_old i (List.mem_filter.1 hi).1))
    (ell_isPoly _ _) (by have := hon_len hR; have := hR.S_cor; omega)]
  exact ell_zero fun c _ => placePt_ne hp c

theorem tab_getD {α : Type} (n : Nat) (g : Nat → α) (z : α) (m : Nat) : (tab n g).getD m z = if m < n then g m else z := by
  unfold tab
  by_cases h : m < n
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]
attribute [local irreducible] tab
theorem vec_sec (a : Sec) : a.vec.sec = ⟨fun n => if n < 2944 then a.p n else 0, fun n => if n < 1280 then a.q n else 0⟩ := by
  unfold Sec.vec Vec.sec; simp only [tab_getD]
theorem hk_out (k : FKey) : (∀ n, ¬ n < 2944 → (hk k).p n = 0) ∧ ∀ n, ¬ n < 1280 → (hk k).q n = 0 :=
  ⟨fun n h => by simp only [hk]; rw [if_neg (by omega), if_neg h], fun n h => by simp only [hk]; rw [if_neg h]⟩

def KeysBy (R : Par) (t t' : RunSt) (b : Sec) : Prop :=
  (∀ n, ¬ n < 2944 → b.p n = 0) ∧ (∀ n, ¬ n < 1280 → b.q n = 0) ∧
    ∀ i ∈ R.hon R.S, Par.keyAt t i = (Par.keyAt t' i).add (b.at R.cOld i)
theorem kappa_by {R : Par} (hR : R.Ok) {t t' : RunSt} {b : Sec} (h : KeysBy R t t' b) : R.kappa t = (R.kappa t').add b := by
  unfold Par.kappa
  rw [vec_sec, vec_sec]
  refine Sec.ext' (fun n => ?_) fun n => ?_
  · simp only [Sec.add, secOf]
    split
    · rw [interp_congr (w := fun i => (Par.keyAt t' i).p n + b.p n * ell ptP R.cOld (ptP i)) fun i hi => by rw [h.2.2 i hi]; rfl,
        interp_add, interp_smul, interp_ell (by decide) hR]; grind
    · rename_i c; rw [h.1 n c]; grind
  · simp only [Sec.add, secOf]
    split
    · rw [interp_congr (w := fun i => (Par.keyAt t' i).q n + b.q n * ell ptQ R.cOld (ptQ i)) fun i hi => by rw [h.2.2 i hi]; rfl,
        interp_add, interp_smul, interp_ell (by decide) hR]; grind
    · rename_i c; rw [h.2.1 n c]; grind
def zk (R : Par) (t : RunSt) (j : Id) : Vec := ((Par.keyAt t j).sub ((R.kappa t).at R.cOld j)).vec
theorem zk_by {R : Par} (hR : R.Ok) {t t' : RunSt} {b : Sec} (h : KeysBy R t t' b) : ∀ i ∈ R.hon R.S, zk R t i = zk R t' i := by
  intro i hi
  unfold zk
  rw [kappa_by hR h, h.2.2 i hi]
  refine congrArg Sec.vec ?_
  exact Sec.ext' (fun n => by simp only [Sec.sub, Sec.add, Sec.at]; grind) fun n => by simp only [Sec.sub, Sec.add, Sec.at]; grind

def Cpl {A B : Type} (P : A → B → Prop) (d : Dist A) (d' : Dist B) : Prop :=
  ∀ (f : A → Rat) (f' : B → Rat), (∀ a b, P a b → f a ≤ f' b) → (∀ b, 0 ≤ f' b) → d.E f ≤ d'.E f'
section
variable {A B A' B' : Type} {P : A → B → Prop} {Q : A' → B' → Prop}
theorem Cpl.zero (d' : Dist B) : Cpl P .zero d' := fun _ _ _ h => by
  rw [Dist.E_zero_dist]; exact Dist.E_nonneg _ h
theorem Cpl.pure {a b} (h : P a b) : Cpl P (.pure a) (.pure b) := fun _ _ hf _ => by
  rw [Dist.E_pure, Dist.E_pure]; exact hf _ _ h
theorem Cpl.map {d d'} (h : Cpl P d d') {u : A → A'} {v : B → B'} (e : ∀ a b, P a b → Q (u a) (v b)) :
    Cpl Q (d.map u) (d'.map v) := fun f f' hf h0 => by
  rw [Dist.E_map, Dist.E_map]; exact h _ _ (fun a b c => hf _ _ (e a b c)) fun _ => h0 _
end

def OutRel (b : Sec) (C : List Id) (i : Id) (p : Sec) : RunOut → RunOut → Prop
  | .pass o cs f, .pass o' cs' f' => o = (o'.add (b.at C i)).add p ∧ cs = cs' ∧ f = f'
  | .pass .., _ => False
  | a, a' => a = a'
def isPass : RunOut → Bool | .pass .. => true | _ => false
def KeyKept (t t1 : RunSt) (x : RunIn) : Prop :=
  ∀ i J, t1.join i = some J → (∃ J0, t.join i = some J0 ∧ J0.key = J.key) ∨ ∃ J0, x = .join i J0 ∧ J0.key = J.key
theorem step_kept (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : KeyKept t (R.step ω t x).2 x := fun i J h => by
  rcases step_join R ω t x i with c | ⟨_, J0, c, d⟩
  · exact Or.inl ⟨J, c ▸ h, rfl⟩
  · exact Or.inr ⟨J0, c, by rw [d] at h; cases h; rfl⟩

def back (t r : RunSt) : RunSt := Par.rekey r fun j => (((t.join j).orElse fun _ => r.join j).map Join.key).getD Vec.nil
noncomputable def stepR' (R : Par) (ω : Om) (t : RunSt) (i : Id) (r : RunOut × RunSt) : Dist (RunOut × RunSt) :=
  match r.1 with
  | .pass o cs first =>
    if FitS R.f (R.hon R.S) (fun j => (zk R t j).sec) .zero →
        FitS R.f' (R.hon R.N) (fun j => (stored .reshare (R.outAt ω r.2 cs j) (cs.getD 2 .nil).sum).sec) .zero then
      .pure (.pass (o.add ((R.kappa t).at R.cNew i)) cs first, back t r.2)
    else .zero
  | o => .pure (o, back t r.2)
theorem stepR_eq (R : Par) (ω : Om) (t : RunSt) (x : RunIn) :
    R.stepR ω t x = stepR' R ω t (Par.actor x) (R.step ω (Par.rekey t (zk R t)) x) := rfl
theorem actor_strip {x x' : RunIn} (hx : stripX x = stripX x') : Par.actor x = Par.actor x' := by
  cases x <;> cases x' <;> simp_all [stripX, Par.actor]

theorem stepR_cpl {R : Par} (hR : R.Ok) (ω : Om) {t t' : RunSt} (e : EngOk R t')
    (hs : strip t = strip t') {x x' : RunIn} (hx : stripX x = stripX x') {b : Sec}
    (hb : (∀ j ∈ R.hon R.places, (t'.join j).isSome) → KeysBy R t t' b) :
    Cpl (fun y y' => OutRel b R.cNew (Par.actor x) .zero y.1 y'.1 ∧ strip y.2 = strip y'.2 ∧ KeyKept t y.2 x ∧
        (isPass y'.1 = true → ∃ i z, x = .reply i z)) (R.stepR ω t x) (R.stepR ω t' x') := by
  have s0 : strip (Par.rekey t (zk R t)) = strip (Par.rekey t' (zk R t')) := by rw [strip_rekey, strip_rekey, hs]
  have e0 : EngOk R (Par.rekey t (zk R t)) := EngOk.of_strip (by rw [strip_rekey, hs]) e
  have so : ∀ j, ((Par.rekey t (zk R t)).join j).isSome = (t'.join j).isSome := strip_some (by rw [strip_rekey, hs])
  obtain ⟨r1, r2⟩ := step_keys R ω e0 s0 hx fun _ ha i hi J J' a a' => by
    have hc := (e0.joined i (by rw [a]; rfl)).2
    have := zk_by hR (hb fun j hj => so j ▸ ha j hj) i (List.mem_filter.2 ⟨hi, by simp [hc]⟩)
    simp only [Par.rekey, Option.map_eq_some_iff] at a a'
    obtain ⟨_, _, rfl⟩ := a; obtain ⟨_, _, rfl⟩ := a'
    exact this
  have sj := step_join R ω (Par.rekey t (zk R t)) x
  have sp := fun o cs first => step_pass R ω (t := Par.rekey t (zk R t)) (x := x) (o := o) (cs := cs) (first := first)
  rw [stepR_eq, stepR_eq, ← actor_strip hx]
  generalize R.step ω (Par.rekey t (zk R t)) x = r at *
  generalize R.step ω (Par.rekey t' (zk R t')) x' = r' at *
  have kept : KeyKept t (back t r.2) x := by
    intro i J a
    simp only [back, Par.rekey, Option.map_eq_some_iff] at a
    obtain ⟨J1, a, rfl⟩ := a
    cases c : t.join i with
    | some J0 => exact Or.inl ⟨J0, rfl, by simp⟩
    | none =>
      rcases sj i with d | ⟨_, J0, d, d'⟩
      · simp only [Par.rekey] at d; rw [a, c] at d; cases d
      · exact Or.inr ⟨J0, d, by simp [d']⟩
  have st : strip (back t r.2) = strip (back t' r'.2) := (strip_rekey _ _).trans (r2.trans (strip_rekey _ _).symm)
  unfold stepR'
  rw [← r1, ← outAt_strip R ω r2]
  cases ho : r.1 with
  | pass o cs first =>
    obtain ⟨i, y, rfl, kp, hl⟩ := sp _ _ _ ho
    have hb' := hb fun j hj => so j ▸ (e0.all i kp.2 (by omega) j hj).1
    have z := zk_by hR hb'
    have g : FitS R.f (R.hon R.S) (fun j => (zk R t j).sec) .zero ↔ FitS R.f (R.hon R.S) (fun j => (zk R t' j).sec) .zero :=
      ⟨fun c => ⟨fun n => (c.1 n).congr fun j hj => by simp only [z j hj], fun n => (c.2 n).congr fun j hj => by simp only [z j hj]⟩,
       fun c => ⟨fun n => (c.1 n).congr fun j hj => by simp only [z j hj], fun n => (c.2 n).congr fun j hj => by simp only [z j hj]⟩⟩
    simp only [← g]
    split
    · refine Cpl.pure ⟨⟨?_, rfl, rfl⟩, st, kept, fun _ => ⟨i, y, rfl⟩⟩
      rw [kappa_by hR hb']
      exact Sec.ext' (fun n => by simp only [Sec.add, Sec.at, Sec.zero]; grind) fun n => by simp only [Sec.add, Sec.at, Sec.zero]; grind
    · exact Cpl.zero _
  | quiet => exact Cpl.pure ⟨rfl, st, kept, fun h => nomatch h⟩
  | msg m => exact Cpl.pure ⟨rfl, st, kept, fun h => nomatch h⟩
  | complaint j => exact Cpl.pure ⟨rfl, st, kept, fun h => nomatch h⟩
  | disclose v => exact Cpl.pure ⟨rfl, st, kept, fun h => nomatch h⟩

/-- l is the table of the left side, if it differs; then the right side reads the table 0. -/
def FixBy (b : Sec) (l : Option (Ix → FP)) (fx fx' : Option Fix) : Prop :=
  fx = fx'.map (fun x => { x with mv := x.mv.add b, lt := l.getD x.lt }) ∧ (l.isSome → ∀ x, fx' = some x → x.lt = fun _ => 0)
def dOf (R : Par) (ω : Om) (t : RunSt) (l : Option (Ix → FP)) (i : Id) : Sec :=
  match l with | some lt => dpr R ω t lt i | none => .zero
theorem dOf_join (R : Par) (ω : Om) {t u : RunSt} (l : Option (Ix → FP)) {i : Id} (h : u.join i = t.join i) :
    dOf R ω u l i = dOf R ω t l i := by
  cases l with
  | none => rfl
  | some lt => simp only [dOf, dpr, Par.viewAt, h]
theorem dOf_strip (R : Par) (ω : Om) {t u : RunSt} (l : Option (Ix → FP)) (h : strip t = strip u) (i : Id) :
    dOf R ω t l i = dOf R ω u l i := by
  cases l with
  | none => rfl
  | some lt => simp only [dOf, dpr, viewAt_strip R _ h]
theorem dpr_zero {R : Par} (h : R.kind ≠ .batch) (ω t lt i) : dpr R ω t lt i = .zero :=
  Sec.ext' (fun n => by simp only [dpr, Sec.sub, Par.priv, h, false_and, if_false, Sec.zero]; grind)
    fun n => by simp only [dpr, Sec.sub, Par.priv, Sec.zero]; grind
theorem dOf_low (R : Par) (ω t l i) : (∀ n, n < pv → (dOf R ω t l i).p n = 0) ∧ ∀ n, (dOf R ω t l i).q n = 0 := by
  cases l with
  | none => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | some lt =>
    refine ⟨fun n hn => ?_, fun n => ?_⟩
    · simp only [dOf, dpr, Sec.sub, (priv_low R _ i).1 n hn]; grind
    · simp only [dOf, dpr, Sec.sub, (priv_low R _ i).2 n]; grind
noncomputable def a0 (R : Par) (ω : Om) (u : RunSt) (cs : List Common) : Sec :=
  secOf (R.hon R.S) (R.outAt ω u (cs.take (R.k + 6)))
theorem stepKB_cpl {R : Par} (hk : R.kind ≠ .reshare) (ω : Om) {t t' : RunSt} (e : EngOk R t')
    (hs : strip t = strip t') {x x' : RunIn} (hx : stripX x = stripX x') {b : Sec} {l : Option (Ix → FP)} {fx fx' : Option Fix}
    (hf : FixBy b l fx fx') {law law' : List Common → Sec → Dist New}
    (hl : ∀ o cs first, (R.step ω t' x').1 = .pass o cs first → fx' = none →
      Cpl (fun d d' => d.1 = d'.1.add b ∧ d.2.1 = d'.2.1 ∧ d.2.2 = l.getD d'.2.2 ∧ (l.isSome → d'.2.2 = fun _ => 0))
        (law (cs.take (R.k + 6)) (a0 R ω (R.step ω t' x').2 cs)) (law' (cs.take (R.k + 6)) (a0 R ω (R.step ω t' x').2 cs))) :
    Cpl (fun y y' => OutRel b R.cOld (Par.actor x) (dOf R ω y.2.1 l (Par.actor x)) y.1 y'.1 ∧ strip y.2.1 = strip y'.2.1 ∧
        KeyKept t y.2.1 x ∧ FixBy b l y.2.2 y'.2.2 ∧ (isPass y'.1 = true → ∃ i z, x = .reply i z) ∧
        (fx'.isSome ∨ isPass (R.step ω t' x').1 = false → y'.2.2 = fx') ∧
        (∀ o cs first, (R.step ω t' x').1 = .pass o cs first → fx' = none → ∃ z, y'.2.2 = some z ∧ z.cs = cs.take (R.k + 6)) ∧
        ∀ i, (t.join i).isSome → y.2.1.join i = t.join i)
      (R.stepKB ω t law fx x) (R.stepKB ω t' law' fx' x') := by
  obtain ⟨r1, r2⟩ := step_keys R ω (EngOk.of_strip hs e) hs hx fun c => absurd c hk
  have kept := step_kept R ω t x
  have sp := fun o cs first => step_pass R ω (t := t) (x := x) (o := o) (cs := cs) (first := first)
  have sj : ∀ i, (t.join i).isSome → (R.step ω t x).2.join i = t.join i := fun i c =>
    (step_join R ω t x i).elim id fun d => by rw [d.1] at c; cases c
  have mv : ∀ (y : Fix) (u u' : RunSt) cs first, strip u = strip u' → (l.isSome → y.lt = fun _ => 0) →
      OutRel b R.cOld (Par.actor x) (dOf R ω u l (Par.actor x))
      (R.moved ω u { y with mv := y.mv.add b, lt := l.getD y.lt } (Par.actor x) cs first) (R.moved ω u' y (Par.actor x) cs first) := by
    intro y u u' cs first h h0
    refine ⟨?_, rfl, rfl⟩
    rw [← outAt_strip R ω h, ← viewAt_strip R _ h]
    cases l with
    | none =>
      exact Sec.ext' (fun n => by simp only [Sec.add, Sec.at, dOf, Sec.zero, Option.getD]; grind)
        fun n => by simp only [Sec.add, Sec.at, dOf, Sec.zero, Option.getD]; grind
    | some lt =>
      rw [h0 rfl]
      exact Sec.ext' (fun n => by simp only [Sec.add, Sec.at, dOf, dpr, Sec.sub, Option.getD]; grind)
        fun n => by simp only [Sec.add, Sec.at, dOf, dpr, Sec.sub, Option.getD]; grind
  unfold Par.stepKB
  unfold a0 at hl
  simp only []
  rw [← actor_strip hx]
  generalize R.step ω t x = r at *
  generalize R.step ω t' x' = r' at *
  rw [← r1, ← outAt_strip R ω r2] at hl
  rw [← r1, ← outAt_strip R ω r2]
  obtain ⟨hf, hz0⟩ := hf
  subst hf
  cases ho : r.1 with
  | pass o cs first =>
    obtain ⟨i0, z0, hz, _⟩ := sp _ _ _ ho
    cases fx' with
    | none =>
      simp only [Option.map]
      split
      · refine (hl _ _ _ ho rfl).map fun d d' c => ?_
        have ef : (⟨cs.take (R.k + 6), d.1.sub (secOf (R.hon R.S) (R.outAt ω r.2 (cs.take (R.k + 6)))), d.2.1, d.2.2⟩ : Fix) =
            ⟨cs.take (R.k + 6), (d'.1.sub (secOf (R.hon R.S) (R.outAt ω r.2 (cs.take (R.k + 6))))).add b, d'.2.1, l.getD d'.2.2⟩ := by
          rw [c.1, c.2.1, c.2.2.1]
          refine congrArg (fun z => Fix.mk _ z _ _) ?_
          exact Sec.ext' (fun n => by simp only [Sec.add, Sec.sub]; grind) fun n => by simp only [Sec.add, Sec.sub]; grind
        refine ⟨?_, r2, kept, ⟨?_, fun a y hy => ?_⟩, fun _ => ⟨i0, z0, hz⟩, fun h => ?_, fun _ _ _ h _ => ?_, sj⟩
        · have := mv ⟨cs.take (R.k + 6), d'.1.sub (secOf (R.hon R.S) (R.outAt ω r.2 (cs.take (R.k + 6)))), d'.2.1, d'.2.2⟩ _ _ cs first
            r2 c.2.2.2
          show OutRel _ _ _ _ (R.moved ω r.2 _ _ _ _) _
          rw [ef]; exact this
        · exact congrArg some ef
        · cases hy; exact c.2.2.2 a
        · rcases h with h | h <;> cases h
        · cases h; exact ⟨_, rfl, rfl⟩
      · exact Cpl.zero _
    | some y =>
      simp only [Option.map]
      split
      · exact Cpl.pure ⟨mv y _ _ cs first r2 fun a => hz0 a y rfl, r2, kept, ⟨rfl, hz0⟩, fun _ => ⟨i0, z0, hz⟩, fun _ => rfl,
          fun _ _ _ _ h => (nomatch h), sj⟩
      · exact Cpl.zero _
  | quiet => exact Cpl.pure ⟨rfl, r2, kept, ⟨rfl, hz0⟩, fun h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), sj⟩
  | msg m => exact Cpl.pure ⟨rfl, r2, kept, ⟨rfl, hz0⟩, fun h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), sj⟩
  | complaint j => exact Cpl.pure ⟨rfl, r2, kept, ⟨rfl, hz0⟩, fun h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), sj⟩
  | disclose v => exact Cpl.pure ⟨rfl, r2, kept, ⟨rfl, hz0⟩, fun h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), sj⟩

theorem stepKB_law {R : Par} {ω : Om} {t : RunSt} {x : RunIn} {o cs first} (h : (R.step ω t x).1 = .pass o cs first)
    {law : List Common → Sec → Dist New} {W : Type} (D : Dist W) (φ : W → New)
    (hl : ∀ G, (law (cs.take (R.k + 6)) (a0 R ω (R.step ω t x).2 cs)).E G = D.E fun w => G (φ w)) (f) :
    (R.stepKB ω t law none x).E f = D.E fun w => (R.stepKB ω t (fun _ _ => .pure (φ w)) none x).E f := by
  unfold Par.stepKB
  unfold a0 at hl
  simp only []
  generalize R.step ω t x = r at *
  rw [h]
  simp only []
  split
  · simp only [Dist.E_map, Dist.E_pure]; exact hl _
  · simp only [Dist.E_zero_dist, Dist.E_zero]

end E2E.PB.Ra
