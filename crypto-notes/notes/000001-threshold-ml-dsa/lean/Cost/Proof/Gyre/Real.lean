import Cost.Proof.Gyre.Parts
/-! # The pure parts of real attempts, as code -/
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
variable {E : Library} {v : Val} {c c' : Code} {m m' : ℕ}

def halved (xi : Vec 5 Fq) : Vec 5 Fq := fun i => (((xi i).val / 8 : ℕ) : Fq) - 523776
theorem halved_made : Made 600 fun c => ∀ E xi w, vec 5 xi w → Ev E w (halved xi) (vec 5) c 5000000 :=
  ⟨_, fun E xi w p => have : Has _ xi w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold halved; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩)
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {xi s} [g : Ev E v xi s c m] [e : Sub s (vec 5)] : Ev E v (halved xi) (vec 5) (.comp halved_made.code c) (m + 5000000 + 1) :=
  g.use e (halved_made.spec E xi)
def grown (ay b : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k => 16 * (ay k - b k + 261880) + ((u k).val : Fq)
theorem grown_made : Made 1200 fun c => ∀ E ay b u w, both (vec 6) (both (vec 6) w1vec) (ay, b, u) w →
    Ev E w (grown ay b u) (vec 6) c 12000000 :=
  ⟨_, fun E ay b u w p => Ev.le (Ev.once (x := (ay, b, u)) (f := fun y => grown y.1 y.2.1 y.2.2) (r' := vec 6) (ev_id p)
    fun y => Ev.mono (r := table (sized _)) (by unfold grown; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) le_rfl) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {ay b u s_} [g : Ev E v (ay, b, u) s_ c m] [e_ : Sub s_ (both (vec 6) (both (vec 6) w1vec))] :
    Ev E v (grown ay b u) (vec 6) (.comp grown_made.code c) (m + 12000000 + 1) := g.use e_ (grown_made.spec E ay b u)
theorem offset_made : Made 400 fun c => ∀ E (d : Fq) w, sized (wd q) d w → Ev E w (offset d) (sized 44) c 3000 :=
  ⟨_, fun E d w p => have : Has _ d w := ⟨p⟩
    Ev.mono (r := sized _) (e := (d.val : ℤ) + 256 * ((q - d.val) / 256 : ℕ) - (q : ℕ)) inferInstance
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {d : Fq} {a} [g : Ev E v d (sized a) c m] : Ev E v (offset d) (sized 44) (.comp offset_made.code c) (m + 3000 + 1) :=
  g.comp fun w p => offset_made.spec E d w ⟨p.1, p.1 ▸ Small.out d⟩
def lowered (u : ZMod 16) (o : ℤ) (x : Fq) : ZMod 16 := u - (o + (x - o).val : ℤ)
theorem lowered_made : Made 1200 fun c => ∀ E u o x w, both (sized (wd 16)) (both (sized 44) (sized (wd q))) (u, o, x) w →
    Ev E w (lowered u o x) (sized (wd 16)) c 16000 :=
  ⟨_, fun E u o x w p => Ev.le (Ev.once (x := (u, o, x)) (f := fun y => lowered y.1 y.2.1 y.2.2) (r' := sized (wd 16)) (ev_id p)
    fun y => Ev.mono (r := sized _) (by unfold lowered; infer_instance) (fun _ z => ⟨z.1, z.1 ▸ Small.out _⟩) le_rfl) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {u o x s_} [g : Ev E v (u, o, x) s_ c m] [e_ : Sub s_ (both (sized (wd 16)) (both (sized 44) (sized (wd q))))] :
    Ev E v (lowered u o x) (sized (wd 16)) (.comp lowered_made.code c) (m + 16000 + 1) := g.use e_ (lowered_made.spec E u o x)
theorem rounded_made : Made 2000 fun c => ∀ E d x u w, both (vec 6) (both (vec 6) w1vec) (d, x, u) w →
    Ev E w (rounded d x u) (w1vec) c 30000000 :=
  ⟨_, fun E d x u w p => Ev.le (Ev.once (x := (d, x, u)) (f := fun y => rounded y.1 y.2.1 y.2.2) (r' := w1vec) (ev_id p)
    fun y => (inferInstance : Ev E y.w (fun k => lowered (y.a.2.2 k) (offset (y.a.1 k)) (y.a.2.1 k)) w1vec _ _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {d x u s_} [g : Ev E v (d, x, u) s_ c m] [e_ : Sub s_ (both (vec 6) (both (vec 6) w1vec))] :
    Ev E v (rounded d x u) (w1vec) (.comp rounded_made.code c) (m + 30000000 + 1) := g.use e_ (rounded_made.spec E d x u)
theorem scaled_made : Made 6500 fun c => ∀ E A xi b u w, both mat (both (vec 5) (both (vec 6) w1vec)) (A, xi, b, u) w →
    Ev E w (scaled A xi b u) (vec 6) c 322000000 :=
  ⟨_, fun E A xi b u w p => Ev.le (Ev.once (x := (A, xi, b, u)) (f := fun y => scaled y.1 y.2.1 y.2.2.1 y.2.2.2) (r' := vec 6) (ev_id p)
    fun y => (inferInstance : Ev E y.w (grown (y.a.1.app (halved y.a.2.1)) y.a.2.2.1 y.a.2.2.2) (vec 6) _ _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {A xi b u s_} [g : Ev E v (A, xi, b, u) s_ c m] [e_ : Sub s_ (both mat (both (vec 5) (both (vec 6) w1vec)))] :
    Ev E v (scaled A xi b u) (vec 6) (.comp scaled_made.code c) (m + 322000000 + 1) := g.use e_ (scaled_made.spec E A xi b u)
def plus8 (x y : Vec 5 Fq) : Vec 5 Fq := fun i => x i + 8 * y i
def minus16 (x y : Vec 6 Fq) : Vec 6 Fq := fun i => x i - 16 * y i
theorem plus8_eq (x y : Vec 5 Fq) : x + 8 • y = plus8 x y := funext fun i => by simp [plus8]
theorem minus16_eq (x y : Vec 6 Fq) : x - 16 • y = minus16 x y := funext fun i => by simp [minus16]
theorem plus8_made : Made 600 fun c => ∀ E x z w, both (vec 5) (vec 5) (x, z) w →
    Ev E w (plus8 x z) (vec 5) c 5000000 :=
  ⟨_, fun E x z w p => Ev.le (Ev.once (x := (x, z)) (f := fun y => plus8 y.1 y.2) (r' := vec 5) (ev_id p)
    fun y => Ev.mono (r := table (sized _)) (by unfold plus8; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) le_rfl) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x z s_} [g : Ev E v (x, z) s_ c m] [e_ : Sub s_ (both (vec 5) (vec 5))] :
    Ev E v (plus8 x z) (vec 5) (.comp plus8_made.code c) (m + 5000000 + 1) := g.use e_ (plus8_made.spec E x z)
theorem minus16_made : Made 600 fun c => ∀ E x z w, both (vec 6) (vec 6) (x, z) w →
    Ev E w (minus16 x z) (vec 6) c 7000000 :=
  ⟨_, fun E x z w p => Ev.le (Ev.once (x := (x, z)) (f := fun y => minus16 y.1 y.2) (r' := vec 6) (ev_id p)
    fun y => Ev.mono (r := table (sized _)) (by unfold minus16; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) le_rfl) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x z s_} [g : Ev E v (x, z) s_ c m] [e_ : Sub s_ (both (vec 6) (vec 6))] :
    Ev E v (minus16 x z) (vec 6) (.comp minus16_made.code c) (m + 7000000 + 1) := g.use e_ (minus16_made.spec E x z)
def openings (s : Pair) (xi : Vec 5 Fq) (x : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) (k : Fin 256 → ℤ) : Seen :=
  (w1, plus8 xi (scale k (modq s.1)), minus16 x (scale k (modq s.2)))
theorem openings_made : Made 10500 fun c => ∀ E s xi x w1 k w, both (pairs 12) (both (vec 5) (both (vec 6) (both w1vec ball))) (s, xi, x, w1, k) w →
    Ev E w (openings s xi x w1 k) (seen) c 210000000 :=
  ⟨_, fun E s xi x w1 k w p => Ev.le (Ev.once (x := (s, xi, x, w1, k)) (f := fun y => openings y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (r' := seen) (ev_id p)
    fun y => by unfold openings; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {s xi x w1 k s_} [g : Ev E v (s, xi, x, w1, k) s_ c m] [e_ : Sub s_ (both (pairs 12) (both (vec 5) (both (vec 6) (both w1vec ball))))] :
    Ev E v (openings s xi x w1 k) (seen) (.comp openings_made.code c) (m + 210000000 + 1) := g.use e_ (openings_made.spec E s xi x w1 k)
def response (psi : Vec 5 Fq) (ma : Vec 5 ℤ) : Vec 5 Fq := fun i => (((psi i).val / 8 : ℕ) : Fq) - 523776 - ma i
theorem response_made : Made 1200 fun c => ∀ E psi ma w, both (vec 5) (ints 5 16) (psi, ma) w →
    Ev E w (response psi ma) (vec 5) c 9000000 :=
  ⟨_, fun E psi ma w p => Ev.le (Ev.once (x := (psi, ma)) (f := fun y => response y.1 y.2) (r' := vec 5) (ev_id p)
    fun y => Ev.mono (r := table (sized _)) (by unfold response; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) le_rfl) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {psi ma s_} [g : Ev E v (psi, ma) s_ c m] [e_ : Sub s_ (both (vec 5) (ints 5 16))] :
    Ev E v (response psi ma) (vec 5) (.comp response_made.code c) (m + 9000000 + 1) := g.use e_ (response_made.spec E psi ma)
def differs (a b : Vec 6 (ZMod 16)) : Vec 6 Bool := fun k => a k ≠ b k
theorem differs_made : Made 300 fun c => ∀ E a b w, both w1vec w1vec (a, b) w →
    Ev E w (differs a b) (table (sized 2)) c 400000 :=
  ⟨_, fun E a b w p => Ev.le (Ev.once (x := (a, b)) (f := fun y => differs y.1 y.2) (r' := table (sized 2)) (ev_id p)
    fun y => by unfold differs; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {a b s_} [g : Ev E v (a, b) s_ c m] [e_ : Sub s_ (both w1vec w1vec)] :
    Ev E v (differs a b) (table (sized 2)) (.comp differs_made.code c) (m + 400000 + 1) := g.use e_ (differs_made.spec E a b)
instance (priority := 1100) {x r} [h : Ev E v x r c m] [s : Sub r t1vec] :
    Ev E v (raised x) (vec 6) (.comp raised_made.code c) (m + 3960000 + 1) := h.use s (raised_made.spec E x)
def hintFor (A : Mat) (t : Vec 6 Fq) (k : Fin 256 → ℤ) (z : Vec 5 Fq) (w1 : Vec 6 (ZMod 16)) : Vec 6 Bool :=
  differs (highBits (A.app z - scale k (raised (high t)))) w1
theorem hintFor_made : Made 12500 fun c => ∀ E A t k z w1 w, both mat (both (vec 6) (both ball (both (vec 5) w1vec))) (A, t, k, z, w1) w →
    Ev E w (hintFor A t k z w1) (table (sized 2)) c 437000000 :=
  ⟨_, fun E A t k z w1 w p => Ev.le (Ev.once (x := (A, t, k, z, w1)) (f := fun y => hintFor y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (r' := table (sized 2)) (ev_id p)
    fun y => by unfold hintFor; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {A t k z w1 s_} [g : Ev E v (A, t, k, z, w1) s_ c m] [e_ : Sub s_ (both mat (both (vec 6) (both ball (both (vec 5) w1vec))))] :
    Ev E v (hintFor A t k z w1) (table (sized 2)) (.comp hintFor_made.code c) (m + 437000000 + 1) := g.use e_ (hintFor_made.spec E A t k z w1)
theorem signature_made : Made 14000 fun c => ∀ E A t ct k x ma w, both mat (both (vec 6) (both (sized 386) (both ball (both seen (ints 5 16))))) (A, t, ct, k, x, ma) w →
    Ev E w (signature A t ct k x ma) (sigOf 386) c 447000000 :=
  ⟨_, fun E A t ct k x ma w p => Ev.le (Ev.once (x := (A, t, ct, k, x, ma)) (f := fun y => signature y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (r' := sigOf 386) (ev_id p)
    fun y => Ev.once (x := (y.a, response y.a.2.2.2.2.1.2.1 y.a.2.2.2.2.2)) (f := fun s => (⟨s.1.2.2.1, s.2, hintFor s.1.1 s.1.2.1 s.1.2.2.2.1 s.2 s.1.2.2.2.2.1.1⟩ : Sig))
      (r' := sigOf 386) inferInstance fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {A t ct k x ma s_} [g : Ev E v (A, t, ct, k, x, ma) s_ c m] [e_ : Sub s_ (both mat (both (vec 6) (both (sized 386) (both ball (both seen (ints 5 16))))))] :
    Ev E v (signature A t ct k x ma) (sigOf 386) (.comp signature_made.code c) (m + 447000000 + 1) := g.use e_ (signature_made.spec E A t ct k x ma)
def result (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (k : Fin 256 → ℤ) (x : Seen) (ma : Vec 5 ℤ) : Shown × Option Sig :=
  if Passes t k x then ((x, some ma), some (signature A t ct k x ma)) else ((x, none), none)
abbrev answered : Rep (Shown × Option Sig) := both shownRep (maybe (sigOf 386))
theorem result_made : Made 24000 fun c => ∀ E A t ct k x ma w, both mat (both (vec 6) (both (sized 386) (both ball (both seen (ints 5 16))))) (A, t, ct, k, x, ma) w →
    Ev E w (result A t ct k x ma) (answered) c 580000000 :=
  ⟨_, fun E A t ct k x ma w p => Ev.le (Ev.once (x := (A, t, ct, k, x, ma)) (f := fun y => result y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (r' := answered) (ev_id p)
    fun y => Ev.branch (p := Passes y.a.2.1 y.a.2.2.2.1 y.a.2.2.2.2.1) inferInstance (fun _ => test_zero)
      (fun h => (inferInstance : Ev E y.w ((y.a.2.2.2.2.1, some y.a.2.2.2.2.2), some (signature y.a.1 y.a.2.1 y.a.2.2.1 y.a.2.2.2.1
        y.a.2.2.2.2.1 y.a.2.2.2.2.2)) answered _ _).as fun _ u => by rw [result, if_pos h]; exact u)
      fun h => (inferInstance : Ev E y.w ((y.a.2.2.2.2.1, (none : Option (Vec 5 ℤ))), (none : Option Sig))
        (both (both seen (maybe never)) (maybe never)) _ _).as fun _ u => by rw [result, if_neg h]; exact u) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {A t ct k x ma s_} [g : Ev E v (A, t, ct, k, x, ma) s_ c m] [e_ : Sub s_ (both mat (both (vec 6) (both (sized 386) (both ball (both seen (ints 5 16))))))] :
    Ev E v (result A t ct k x ma) (answered) (.comp result_made.code c) (m + 580000000 + 1) := g.use e_ (result_made.spec E A t ct k x ma)
def maskImage (A : Mat) (ms : Pair) : Vec 6 Fq := image A (ms.1, -ms.2)
theorem maskImage_made : Made 5500 fun c => ∀ E A ms w, both mat (pairs 16) (A, ms) w →
    Ev E w (maskImage A ms) (vec 6) c 312000000 :=
  ⟨_, fun E A ms w p => Ev.le (Ev.once (x := (A, ms)) (f := fun y => maskImage y.1 y.2) (r' := vec 6) (ev_id p)
    fun y => by unfold maskImage image; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {A ms s_} [g : Ev E v (A, ms) s_ c m] [e_ : Sub s_ (both mat (pairs 16))] :
    Ev E v (maskImage A ms) (vec 6) (.comp maskImage_made.code c) (m + 312000000 + 1) := g.use e_ (maskImage_made.spec E A ms)
/-- The tests of the stock signer. -/
def signed (ct : Bytes) (z : Vec 5 Fq) (r ct0 : Vec 6 Fq) (h : Vec 6 Bool) : Option Sig :=
  if Common.size (centred z) < 524288 - 196 ∧ Common.size (lowBits r) < 261888 - 196 ∧ Common.size (centred ct0) < 261888 ∧ weight h ≤ 55
  then some ⟨ct, z, h⟩ else none
theorem signed_made : Made 4000 fun c => ∀ E ct z r ct0 h w, both (sized 386) (both (vec 5) (both (vec 6) (both (vec 6) (table (sized 2))))) (ct, z, r, ct0, h) w →
    Ev E w (signed ct z r ct0 h) (maybe (sigOf 386)) c 15000000 :=
  ⟨_, fun E ct z r ct0 h w p => Ev.le (Ev.once (x := (ct, z, r, ct0, h)) (f := fun y => signed y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (r' := maybe (sigOf 386)) (ev_id p)
    fun y => by unfold signed weight; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {ct z r ct0 h s_} [g : Ev E v (ct, z, r, ct0, h) s_ c m] [e_ : Sub s_ (both (sized 386) (both (vec 5) (both (vec 6) (both (vec 6) (table (sized 2))))))] :
    Ev E v (signed ct z r ct0 h) (maybe (sigOf 386)) (.comp signed_made.code c) (m + 15000000 + 1) := g.use e_ (signed_made.spec E ct z r ct0 h)
def hintedBy (ct : Bytes) (z : Vec 5 Fq) (r ct0 : Vec 6 Fq) : Option Sig := signed ct z r ct0 (makeHint (-ct0) (r + ct0))
theorem hintedBy_made : Made 9000 fun c => ∀ E ct z r ct0 w, both (sized 386) (both (vec 5) (both (vec 6) (vec 6))) (ct, z, r, ct0) w →
    Ev E w (hintedBy ct z r ct0) (maybe (sigOf 386)) c 45000000 :=
  ⟨_, fun E ct z r ct0 w p => Ev.le (Ev.once (x := (ct, z, r, ct0)) (f := fun y => hintedBy y.1 y.2.1 y.2.2.1 y.2.2.2) (r' := maybe (sigOf 386)) (ev_id p)
    fun y => by unfold hintedBy; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {ct z r ct0 s_} [g : Ev E v (ct, z, r, ct0) s_ c m] [e_ : Sub s_ (both (sized 386) (both (vec 5) (both (vec 6) (vec 6))))] :
    Ev E v (hintedBy ct z r ct0) (maybe (sigOf 386)) (.comp hintedBy_made.code c) (m + 45000000 + 1) := g.use e_ (hintedBy_made.spec E ct z r ct0)
def stockEnd (s : Pair) (t : Vec 6 Fq) (y : Vec 5 Fq) (w : Vec 6 Fq) (ct : Bytes) (k : Fin 256 → ℤ) : Option Sig :=
  hintedBy ct (y + scale k (modq s.1)) (w - scale k (modq s.2)) (scale k (modq (Common.low t)))
theorem stockEnd_made : Made 24000 fun c => ∀ E s t n u ct k w, both (pairs 12) (both (vec 6) (both (vec 5) (both (vec 6) (both (sized 386) ball)))) (s, t, n, u, ct, k) w →
    Ev E w (stockEnd s t n u ct k) (maybe (sigOf 386)) c 360000000 :=
  ⟨_, fun E s t n u ct k w p => Ev.le (Ev.once (x := (s, t, n, u, ct, k)) (f := fun y => stockEnd y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (r' := maybe (sigOf 386)) (ev_id p)
    fun y => by unfold stockEnd; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {s t n u ct k s_} [g : Ev E v (s, t, n, u, ct, k) s_ c m] [e_ : Sub s_ (both (pairs 12) (both (vec 6) (both (vec 5) (both (vec 6) (both (sized 386) ball)))))] :
    Ev E v (stockEnd s t n u ct k) (maybe (sigOf 386)) (.comp stockEnd_made.code c) (m + 360000000 + 1) := g.use e_ (stockEnd_made.spec E s t n u ct k)
/-- What the forger is shown, as a code. -/
theorem shown_made : Made 2500 fun c => ∀ E (x : Shown) w, shownRep x w → Ev E w x (sized (2 ^ 18)) c 2500000 :=
  ⟨_, fun E x w p => Ev.mono (ev_id p).encoded (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Gyre
