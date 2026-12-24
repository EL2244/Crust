import Cost.Proof.Gyre.Signer
import Cost.Proof.Stock.Top
import Cost.Proof.StepOption
/-! # The distinguisher for one attempt, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Gyre
open Classical Common Val Cost.Mldsa Cost.Ladder Gyre.Online
open Finset (univ)
open Data (code)
variable {E : Library} {H : Bytes → Out} {g ζ : ℕ} {X : Ctx} {v : Val} {c c' : Code} {m m' : ℕ}

/-- The instance, the secret and the widened sample. -/
abbrev Setting := Instance × Pair × Vec 6 Fq
abbrev fixedRep : Rep Setting := both held (both (pairs 12) (vec 6))
def keyOf (strong : Bool) (e : Bytes × Option Sig) : Bytes × Option Sig := (e.1, if strong then e.2 else none)
/-- The log is held as a counter that stops above τ, and a table of the entries that the last test reads. -/
def logged (strong : Bool) (τ : ℕ) : Rep Log := fun l w => w.fst = num (min l.length (τ + 1)) ∧
  table (sized 2) (fun e : Bytes × Option Sig => e ∈ l.map (keyOf strong)) w.snd
def signing (X : Ctx) (L : ℕ) (k : Setting) (mu : Bytes) := firstSome (stockTry X k.1.1.2 k.2.1 k.1.2 mu) L
def respond (κ : PMF Prop) (X : Ctx) (L τ : ℕ) (k : Setting) (j : ℕ) (d : Vec 6 Fq) (mu : Bytes) : Prog X.Q X.R (Shown × Option Sig) :=
  if j < τ then simulatedWith κ X L k.1.1.2 k.1.2 (signing X L k mu) mu
  else if j = τ then planted X k.1.1.2 k.2.1 k.1.2 k.2.2 d mu else real X k.1.1.2 k.2.1 k.1.2 d mu
theorem signing_made (L : ℕ) (hL : L < 2 ^ 16) : Made 36700 fun c => ∀ (X : Ctx) k mu w, both fixedRep (sized 514) (k, mu) w →
    Ex X.E 0 X.J w (signing X L k mu) (maybe (sigOf 65536)) c (L * (686000100 + 10 * X.g) + 100) := by
  have s : L.size ≤ 16 := Nat.size_le.2 hL
  have : Sized (.num L) 17 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun X k mu w p => ?_, ?_⟩
  · have := Nat.mul_le_mul_left L (show 686000000 + 10 * X.g + 21 + 1 + 12 + L.size + 23 ≤ 686000100 + 10 * X.g by omega)
    exact (Ex.first (ev_upto _ _ L) ((stockTry_made.spec X k.1.1.2 k.2.1 k.1.2 mu
      (pair w.fst.fst.fst.snd (pair w.fst.snd.fst (pair w.fst.fst.snd w.snd))) ⟨p.1.1.1.2, p.1.2.1, p.1.1.2, p.2⟩).after
      (c' := .pair (.comp .snd (.comp .fst (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .fst)) .snd)))
      (k := 21) rfl)).mono (fun _ _ => maybe_mono (fun _ _ u => ⟨sized_le (by decide) u.1, u.2⟩) _ _) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem respond_made (L θ τ : ℕ) (hL : L < 2 ^ 16) (hθ : θ ≤ 2 ^ 512) (hτ : τ < 2 ^ 128) : Made 212500 fun c =>
    ∀ (X : Ctx) k j d mu u₁ u₃ u₄, fixedRep k u₁ → vec 6 d u₃ → sized 514 mu u₄ →
    Ex X.E 0 X.J (pair u₁ (pair (num (min j (τ + 1))) (pair u₃ u₄))) (respond (cutCoin θ) X L τ k j d mu) replied c
      (asking X.g L + L * (686000100 + 10 * X.g) + 18300007000 + 1342 * X.g) := by
  have s : τ.size ≤ 128 := Nat.size_le.2 hτ
  have : Sized (.num τ) 129 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun X k j d mu u₁ u₃ u₄ p₁ p₃ p₄ => ?_, ?_⟩
  · let w := pair u₁ (pair (num (min j (τ + 1))) (pair u₃ u₄))
    have hj : Ev X.E w (min j (τ + 1)) (sized 130) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ
      (Nat.size_le.2 (by omega))⟩, le_rfl⟩
    have hτ' : Ev X.E w τ (sized 130) (.num τ) 130 := ev_num τ 130 (by omega)
    have lt := (inferInstance : Ev X.E w (min j (τ + 1) < τ) (sized 2) _ _).test (p' := j < τ) (by omega)
    have eq := (inferInstance : Ev X.E w (min j (τ + 1) = τ) (sized 2) _ _).test (p' := j = τ) (by omega)
    have a := (simulated_ex (hL := hL) (hθ := hθ) (u := pair u₁.fst.fst.snd (pair u₁.fst.snd u₄)) ⟨p₁.1.1.2, p₁.1.2, p₄⟩
      ((signing_made L hL).spec X k mu (pair u₁ u₄) ⟨p₁, p₄⟩)).after (v := w) (c' := .pair (.pair (.comp .snd (.comp .fst (.comp .fst .fst)))
        (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd (.comp .snd .snd)))) (.pair .fst (.comp .snd (.comp .snd .snd)))) (k := 27) rfl
    have b := (planted_made.spec X k.1.1.2 k.2.1 k.1.2 k.2.2 d mu (pair (pair u₁.fst.fst.snd (pair u₁.snd.fst (pair u₁.snd.snd (pair u₃ u₄))))
      u₁.fst.snd) ⟨⟨p₁.1.1.2, p₁.2.1, p₁.2.2, p₃, p₄⟩, p₁.1.2⟩).after (v := w) (c' := .pair (.pair (.comp .snd (.comp .fst (.comp .fst .fst)))
        (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) (.comp .snd .snd)))) (.comp .snd (.comp .fst .fst))) (k := 29) rfl
    have d' := ((real_made.spec X k.1.1.2 k.2.1 k.1.2 d mu (pair u₁.fst.fst.snd (pair u₁.snd.fst (pair u₁.fst.snd (pair u₃ u₄))))
      ⟨p₁.1.1.2, p₁.2.1, p₁.1.2, p₃, p₄⟩).after (v := w) (c' := .pair (.comp .snd (.comp .fst (.comp .fst .fst)))
        (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .snd)))) (k := 23) rfl).mono (r₁ := replied)
      (fun _ _ u => ⟨u.1, maybe_mono (fun _ _ u => ⟨sized_le (by decide) u.1, u.2⟩) _ _ u.2⟩) le_rfl
    exact (Ex.ite (h := lt) (h' := a) (h'' := Ex.ite (h := eq) (h' := b) (h'' := d') (j := joinSame)) (j := joinSame)).mono
      (fun _ _ => id) (by norm_num; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem sigCode_made : Made 450 fun c => ∀ E (o : Option Sig) w, maybe (sigOf 65536) o w → Ev E w o (sized 102200) c 400000 :=
  ⟨_, fun E o w p => (Ev.caseOption (r' := sized 102200) id (ev_id p) (c' := .num 0) (m' := 1) ⟨num 0, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ fun z => by
    have h1 : Ev E (pair w z.w) z.a.ct (sized 65536) (.comp .fst .snd) 3 := ⟨_, _, rfl, z.ok.1, le_rfl⟩
    have h2 : Ev E (pair w z.w) z.a.z (vec 5) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, z.ok.2.1, le_rfl⟩
    have h3 : Ev E (pair w z.w) z.a.h (table (sized 2)) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, z.ok.2.2, le_rfl⟩
    exact ((ev_num 1 2).two (h1.two (h2.store.two h3.store))).as fun _ ⟨_, _, e, o, _, _, e', q, _, _, e'', q', q''⟩ => by
      subst e e' e'' q' q''
      have := q.2; have a : (code z.a.z).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
      have b : (code z.a.h).size ≤ 4609 := (Small.out _).trans (by decide +kernel)
      have := o.2
      exact ⟨by rw [q.1, o.1]; rfl, by simp only [Val.size]; omega⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem key_ev (strong : Bool) : Made 470 fun c => ∀ E (msg : Bytes) (o : Option Sig) w, maybe (sigOf 65536) o w →
    Ev E (pair (code msg) w) (keyOf strong (msg, o)) (sized ((code msg).size + 102201)) c 400010 := by
  cases strong
  · exact ⟨.pair .fst (.num 0), fun E msg o w p => ⟨_, _, rfl, ⟨rfl, by simp only [Val.size, Val.fst, Nat.size_zero]; omega⟩, by decide +kernel⟩,
      by decide +kernel⟩
  · exact ⟨.pair .fst (.comp sigCode_made.code .snd), fun E msg o w p =>
      (((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (code msg) w) msg (fun x u => u = code x) .fst 1).two
        (evAfter (c' := .snd) (sigCode_made.spec E o w p) rfl)).as fun _ ⟨_, _, e, a, b⟩ => by
          subst e a; exact ⟨by rw [b.1]; rfl, by have := b.2; simp only [Val.size]; omega⟩).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem log_made (strong : Bool) (τ : ℕ) (hτ : τ < 2 ^ 128) : Made 800 fun c => ∀ E (msg : Bytes) (o : Option Sig) l w u,
    maybe (sigOf 65536) o w → logged strong τ l u →
    Ev E (pair (pair (code msg) w) u) ((msg, o) :: l) (logged strong τ) c (606000 + 2 * (code msg).size) := by
  have s : τ.size ≤ 128 := Nat.size_le.2 hτ
  have : Sized (.num τ) 129 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun E msg o l w u p p' => ?_, ?_⟩
  · let x := pair (pair (code msg) w) u
    have hj : Ev E x (min l.length (τ + 1)) (sized 130) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨p'.1, by
      change u.fst.size ≤ _; rw [p'.1]; exact Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩, le_rfl⟩
    have hτ' : Ev E x τ (sized 130) (.num τ) 130 := ev_num τ 130 (by omega)
    have nx := (inferInstance : Ev E x (if min l.length (τ + 1) ≤ τ then min l.length (τ + 1) + 1 else min l.length (τ + 1)) (sized _) _ _)
    have ky := (evAfter (v := x) (c' := .fst) ((key_ev strong).spec E msg o w p) rfl).two (ev_num 1 2)
    have tb : Ev E x () (fun _ y => y = u.snd) (.comp .snd .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have pt := tb.op (z := ()) (r'' := fun _ y => y = u.snd.put (code (keyOf strong (msg, o))).path (num 1))
      (k := 2 * ((code msg).size + 102201)) .put ky fun _ _ e ⟨_, _, e', a, b⟩ => by
        subst e e'; rw [a.1, b.1]; exact ⟨rfl, Nat.mul_le_mul_left 2 (a.1 ▸ a.2)⟩
    refine ((nx.two pt).as fun _ ⟨_, _, e, a, b⟩ => ?_).le (by norm_num; omega)
    subst e b
    refine ⟨a.1.trans (congrArg num (by simp only [List.length_cons]; split_ifs <;> omega)), fun y => ?_⟩
    change sized 2 _ ((u.snd.put _ _).get _)
    rw [get_put]
    by_cases e : y = keyOf strong (msg, o)
    · rw [if_pos (congrArg _ e)]; exact ⟨by simp [code, e], by decide⟩
    · rw [if_neg fun h => e (Inj.out h)]
      have := p'.2 y; simpa [e] using this
  · exact Sized.out.trans (by decide +kernel)
abbrev stateRep (strong : Bool) (τ : ℕ) : Rep (Setting × Log) := both fixedRep (logged strong τ)
def hybridHost (κ : PMF Prop) (X : Ctx) (L τ : ℕ) (x : Ask) (s : Setting × Log) : Prog X.Q X.R (Shown × Setting × Log) :=
  digest X.hash (.of s.1.1.1 s.1.1.2) x.2 >>= fun mu =>
    (fun r => (r.1, s.1, (x.2, r.2) :: s.2)) <$> respond κ X L τ s.1 s.2.length x.1 mu
theorem hybridHost_made (strong : Bool) (L θ τ : ℕ) (hL : L < 2 ^ 16) (hθ : θ ≤ 2 ^ 512) (hτ : τ < 2 ^ 128) : Made 222500 fun c =>
    ∀ (X : Ctx) x s t, stateRep strong τ s t → Ex X.E 0 X.J (pair (code (.inr x : Empty ⊕ Ask)) t) (hybridHost (cutCoin θ) X L τ x s)
      (both (sized (2 ^ 18)) (stateRep strong τ)) c (asking X.g L + L * (686000100 + 10 * X.g) + 18320000000 + 1358 * X.g +
        10 * (code x.2).size + price X.g ((code x.2).size + 2 ^ 14)) := by
  apply Exists.intro
  refine ⟨fun X x s t p => ?_, ?_⟩
  · let v := pair (code (.inr x : Empty ⊕ Ask)) t
    have d := (digest_made'.spec X (code x.2).size s.1.1 x.2 (pair t.fst.fst (code x.2)) ⟨p.1.1, rfl, le_rfl⟩).after (v := v)
      (c' := .pair (.comp .fst (.comp .fst .snd)) (.comp .snd (.comp .snd .fst))) (k := 11) rfl
    have r (z : Held (sized 514 : Rep Bytes)) := Ex.from (r := fun (_ : Unit) y => ∃ u, vec 6 x.1 u ∧
        y = pair t.fst (pair (num (min s.2.length (τ + 1))) (pair u z.w))) (x := ())
      (p := respond (cutCoin θ) X L τ s.1 s.2.length x.1 z.a)
      (((⟨t.fst, _, rfl, rfl, le_rfl⟩ : Ev X.E (pair v z.w) () (fun _ y => y = t.fst) (.comp .fst (.comp .snd .fst)) 5).two
        ((⟨t.snd.fst, _, rfl, p.2.1, le_rfl⟩ : Ev X.E (pair v z.w) () (fun _ y => y = num (min s.2.length (τ + 1)))
          (.comp .fst (.comp .snd (.comp .snd .fst))) 7).two
        ((evAfter (c' := .comp .fst (.comp .snd (.comp .fst .fst))) (k := 7) (loadSix.spec X.E x.1) rfl).two (ev_snd (r := fun _ y => y = z.w) (x := ()) rfl)))).as
        fun _ ⟨_, _, e, a, _, _, e', b, u, _, e'', d, d'⟩ => by subst e e' e'' a b d'; exact ⟨u, d, rfl⟩)
      fun _ ⟨u, hu, e⟩ => e ▸ (respond_made L θ τ hL hθ hτ).spec X s.1 s.2.length x.1 z.a t.fst u z.w p.1 hu z.ok
    exact (Ex.bind (f := fun _ => both (sized (2 ^ 18)) (stateRep strong τ)) (h := d) (k := fun mu =>
        (fun r : Shown × Option Sig => (r.1, s.1, (x.2, r.2) :: s.2)) <$> respond (cutCoin θ) X L τ s.1 s.2.length x.1 mu)
      (h' := fun z => Ex.mapBy (f := fun r : Shown × Option Sig => (r.1, s.1, (x.2, r.2) :: s.2)) (r z) fun y =>
        ((evAfter (c' := .comp .fst .snd) (k := 3) (shown_made.spec _ y.a.1 y.w.fst y.ok.1) rfl).two
          ((⟨t.fst, _, rfl, p.1, le_rfl⟩ : Ev X.E (pair (pair v z.w) y.w) s.1 fixedRep (.comp .fst (.comp .snd (.comp .fst .fst))) 7).two
            (evAfter (c' := .pair (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .snd .snd))
              (.comp .snd (.comp .snd (.comp .fst .fst)))) (k := 21) ((log_made strong τ hτ).spec _ x.2 y.a.2 s.2 y.w.snd t.snd y.ok.2 p.2) rfl))).as
          fun _ ⟨_, _, e, a, _, _, e', b, b'⟩ => by subst e e'; exact ⟨a, b, b'⟩)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The first and the last step -/
def widened (u : Vec 5 ℤ) (u' : Vec 6 ℤ) : Pair := (fun i => 9 * u i - 284, fun k => 9 * u' k - 4)
theorem widening_made : Made 2200 fun c => ∀ (X : Ctx) w, Ex X.E 0 X.J w (sample widening) (pairs 24) c 5000000 :=
  ⟨_, fun X w => Ex.mono (r := both (table (sized _)) (table (sized _))) (by unfold widening boxInt; infer_instance)
    (fun _ _ u => ⟨fun i => sized_le (by decide +kernel) (u.1 i), fun i => sized_le (by decide +kernel) (u.2 i)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem key_made' : Made 900 fun c => ∀ (X : Ctx) w, Ex X.E 0 X.J w (sample Stock.key) (pairs 12) c 2000000 :=
  ⟨_, fun X w => Ex.mono (r := both (table (sized _)) (table (sized _))) (by unfold Stock.key boxInt; infer_instance)
    (fun _ _ u => ⟨fun i => sized_le (by decide +kernel) (u.1 i), fun i => sized_le (by decide +kernel) (u.2 i)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def setUp (i : Instance) (s e : Pair) : Setting := ((i.1, image i.1.2 s), s, i.2 + image i.1.2 e)
theorem setUp_made : Made 11000 fun c => ∀ E i s e w, both held (both (pairs 12) (pairs 24)) (i, s, e) w →
    Ev E w (setUp i s e) (fixedRep) c 625000000 :=
  ⟨_, fun E i s e w p => Ev.le (Ev.once (x := (i, s, e)) (f := fun y => setUp y.1 y.2.1 y.2.2) (r' := fixedRep) (ev_id p)
    fun y => by unfold setUp image; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {i s e s_} [g : Ev E v (i, s, e) s_ c m] [e_ : Sub s_ (both held (both (pairs 12) (pairs 24)))] :
    Ev E v (setUp i s e) (fixedRep) (.comp setUp_made.code c) (m + 625000000 + 1) := g.use e_ (setUp_made.spec E i s e)
def opening (X : Ctx) (i : Instance) : Prog X.Q X.R (Instance × Setting × Log) :=
  sample Stock.key >>= fun s => (fun e => ((setUp i s e).1, setUp i s e, [])) <$> sample widening
theorem begin_made : Made 300 fun c => ∀ E strong τ (k : Setting) u, fixedRep k u →
    Ev E (pair (code k.1.1) u) (k.1, k, ([] : Log)) (both (sized (2 ^ 18)) (stateRep strong τ)) c 300000 :=
  ⟨_, fun E strong τ k u hu => by
    have h1 : Ev E (pair (code k.1.1) u) k.1.1 (fun x w => w = code x) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have h2 : Ev E (pair (code k.1.1) u) k.1.2 (vec 6) (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, hu.1.2, le_rfl⟩
    have h3 : Ev E (pair (code k.1.1) u) (k.1, k, ([] : Log)) (both (sized (2 ^ 18)) (stateRep strong τ)) _ _ :=
      ((h1.two h2.store).two ((ev_snd hu).two ((ev_num 0 1).two (ev_num 0 1)))).as
        fun _ ⟨_, _, e, ⟨_, _, e₁, a, a'⟩, _, _, e₂, b, _, _, e₃, d, d'⟩ => by
          obtain rfl := d.1; obtain rfl := d'.1; subst e e₁ e₂ e₃ a a'
          exact ⟨⟨rfl, size_instance k.1⟩, b, by simp [Val.fst, Val.snd, code], fun _ => by
            change sized 2 _ ((num 0).get _); rw [get_zero]; exact ⟨by simp [code], by decide⟩⟩
    exact h3.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem opening_made : Made 15500 fun c => ∀ (X : Ctx) strong τ i, Ex X.E 0 X.J (code i) (opening X i)
    (both (sized (2 ^ 18)) (stateRep strong τ)) c 634000000 := by
  apply Exists.intro
  refine ⟨fun X strong τ i => ?_, ?_⟩
  · have last (z : Held (pairs 12)) (y : Held (pairs 24)) : Ev X.E (pair (pair (code i) z.w) y.w)
        ((setUp i z.a y.a).1, setUp i z.a y.a, ([] : Log)) (both (sized (2 ^ 18)) (stateRep strong τ)) _ _ :=
      ((⟨code i.1, _, rfl, rfl, le_rfl⟩ : Ev X.E (pair (pair (code i) z.w) y.w) i.1 (fun x w => w = code x) (.comp .fst (.comp .fst .fst)) 5).two
        (((evAfter (c' := .comp .fst .fst) (k := 3) (held_made.spec _ i) rfl).two
          ((⟨z.w, _, rfl, z.ok, le_rfl⟩ : Ev X.E (pair (pair (code i) z.w) y.w) z.a (pairs 12) (.comp .snd .fst) 3).two (ev_snd y.ok))).comp
            (r' := fixedRep) (e' := setUp i z.a y.a) fun _ ⟨_, _, e, a, _, _, e', b, b'⟩ => by
              subst e e'; exact setUp_made.spec _ i z.a y.a _ ⟨a, b, b'⟩)).comp
        fun _ ⟨_, u, e, a, b⟩ => by subst e a; exact begin_made.spec _ strong τ (setUp i z.a y.a) u b
    exact (Ex.bind (f := fun _ => both (sized (2 ^ 18)) (stateRep strong τ)) (h := key_made'.spec X (code i))
      (k := fun s => (fun e => ((setUp i s e).1, setUp i s e, ([] : Log))) <$> sample widening)
      (h' := fun z => Ex.mapBy (f := fun e => ((setUp i z.a e).1, setUp i z.a e, ([] : Log))) (widening_made.spec X _) (last z))).mono
      (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem pk_made : Made 850 fun c => ∀ E (i : Instance) w, held i w → Ev E w (PK.of i.1 i.2) pkey c 8700000 :=
  ⟨_, fun E i w p => Ev.le ((ev_id p).once (f := fun k => PK.of k.1 k.2) (r' := pkey) fun _ => by unfold PK.of; infer_instance)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def closing (X : Ctx) (strong : Bool) (a : Bytes × Sig) (s : Setting × Log) : Prog X.Q X.R Prop :=
  (· ∧ keyOf strong (a.1, some a.2) ∉ s.2.map (keyOf strong)) <$> accepts X.hash 55 (.of s.1.1.1 s.1.1.2) a.1 a.2
theorem closing_made (strong : Bool) : Made 23400 fun c => ∀ (X : Ctx) τ a s t, stateRep strong τ s t →
    Ex X.E 0 X.J (pair (code a) t) (closing X strong a s) (sized 2) c
      (460000000 + 24 * X.g + 18 * (code a).size + 2 * price X.g ((code a).size + 2 ^ 14)) := by
  refine ⟨.comp (.ite .snd (.ite (ap .get (.comp .snd (.comp .snd (.comp .snd .fst))) (.comp (.pair .fst (if strong then .pair (.num 1) .snd else .num 0))
    (.comp .fst .fst))) (.num 0) (.num 1)) (.num 0)) (.pair .id (.comp accepts_made'.code (.pair (.comp (pk_made).code (.comp .fst (.comp .fst .snd)))
      (.comp forgery_made.code .fst)))), fun X τ a s t p => ?_, ?_⟩
  · have args : Ev X.E (pair (code a) t) (PK.of s.1.1.1 s.1.1.2, a.1, a.2) (both pkey (both (sized (code a).size) (sigOf (code a).size))) _ _ :=
      ((evAfter (c' := .comp .fst (.comp .fst .snd)) (k := 5) (pk_made.spec _ s.1.1 _ p.1.1) rfl).two
        (evAfter (c' := .fst) (forgery_made.spec _ a) rfl)).as fun _ ⟨_, _, e, b, b'⟩ => by subst e; exact ⟨b, b'⟩
    have ky : ∀ y, Ev X.E (pair (pair (code a) t) y) (keyOf strong (a.1, some a.2)) (sized ((code a).size + 3))
        (.comp (.pair .fst (if strong then .pair (.num 1) .snd else .num 0)) (.comp .fst .fst)) 12 := fun y => by
      have e : (code a).size = (code a.1).size + (code a.2).size + 1 := rfl
      cases strong
      · exact ⟨_, _, rfl, ⟨rfl, by change (code a.1).size + (Nat.size 0 + 1) + 1 ≤ _; simp only [Nat.size_zero]; omega⟩, by decide +kernel⟩
      · exact ⟨_, _, rfl, ⟨rfl, by
          change (code a.1).size + (Nat.size 1 + 1 + (code a.2).size + 1) + 1 ≤ _; simp only [Nat.size_one]; omega⟩, by decide +kernel⟩
    refine (Ex.mapBy (f := (· ∧ keyOf strong (a.1, some a.2) ∉ s.2.map (keyOf strong))) (r' := sized 2)
      (Ex.from args (accepts_made'.spec X (code a).size _ a.1 a.2)) (m' := 2 * (code a).size + 40) fun y => ?_).mono (fun _ _ => id) (by omega)
    have tb : Ev X.E (pair (pair (code a) t) y.w) () (fun _ w => w = t.snd.snd) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 :=
      ⟨_, _, rfl, rfl, le_rfl⟩
    have mem := tb.op (z := keyOf strong (a.1, some a.2) ∈ s.2.map (keyOf strong)) (r'' := sized 2) (k := 2 * ((code a).size + 3)) .get (ky y.w)
      fun _ _ e b => by subst e; rw [b.1]; exact ⟨p.2.2 _, Nat.mul_le_mul_left 2 (b.1 ▸ b.2)⟩
    have : Ev X.E (pair (pair (code a) t) y.w) y.a (sized 2) .snd 1 := ev_snd y.ok
    exact Ev.le (inferInstance : Ev X.E _ (y.a ∧ ¬ keyOf strong (a.1, some a.2) ∈ s.2.map (keyOf strong)) (sized 2) _ _) (by norm_num; omega)
  · have : Sized (if strong then .pair (.num 1) .snd else .num 0) 4 := ⟨by cases strong <;> decide +kernel⟩
    exact Sized.out.trans (by decide +kernel)
end Cost.Gyre
