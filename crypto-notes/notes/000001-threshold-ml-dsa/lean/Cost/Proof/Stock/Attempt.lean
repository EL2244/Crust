import Cost.Proof.KeyOnly
import Cost.Proof.EachMore
import Common.Ladder.Statement.Stock
/-! # One simulated attempt of the signer, as code -/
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

/-! ## Pure parts -/
theorem lowPart_made : Made 900 fun c => ∀ E (t : Vec 6 Fq) w, vec 6 t w → Ev E w (modq (Common.low t)) (vec 6) c 8000000 :=
  ⟨_, fun E t w p => by
    have : Has _ t w := ⟨p⟩
    have h := (inferInstance : Ev E w (fun i => modpm (t i).val 8192) (table (sized _)) _ _)
    rewrite [low_fun]; beta_reduce
    exact Ev.le (h.comp (modq6.spec _ E _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {t r} [h : Ev E v t r c m] [s : Sub r (vec 6)] :
    Ev E v (modq (Common.low t)) (vec 6) (.comp lowPart_made.code c) (m + 8000000 + 1) := h.use s (lowPart_made.spec E t)
instance {x r} [h : Ev E v x r c m] [s : Sub r (vec 6)] :
    Ev E v (highBits x) w1vec (.comp hinting_made.code (.pair (.num 0) c)) (1 + m + 1 + 12700000 + 1) :=
  Ev.via (s := fun _ => false) (r := table (sized 2)) ⟨_, _, rfl, fun _ => by rw [get_zero]; exact ⟨rfl, by decide⟩, le_rfl⟩ h
    fun u w p p' => hinting_made.spec E _ x u w p (s.out _ _ p')
theorem lowBits_made : Made 1400 fun c => ∀ E (x : Vec 6 Fq) w, vec 6 x w → Ev E w (lowBits x) (table (sized 32)) c 11600000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (by (rewrite [lowBits_fun]; beta_reduce); infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x r} [h : Ev E v x r c m] [s : Sub r (vec 6)] :
    Ev E v (lowBits x) (table (sized 32)) (.comp lowBits_made.code c) (m + 11600000 + 1) := h.use s (lowBits_made.spec E x)
theorem neg_made : Made 200 fun c => ∀ E (x : Vec 6 Fq) w, vec 6 x w → Ev E w (-x) (vec 6) c 1300000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {x : Vec 6 Fq} {r} [h : Ev E v x r c m] [s : Sub r (vec 6)] :
    Ev E v (-x) (vec 6) (.comp neg_made.code c) (m + 1300000 + 1) := h.use s (neg_made.spec E x)
theorem makeHint_made : Made 4000 fun c => ∀ E (x y : Vec 6 Fq) u w, vec 6 x u → vec 6 y w →
    Ev E (pair u w) (makeHint x y) (table (sized 2)) c 27200000 :=
  ⟨_, fun E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    rewrite [makeHint_fun]; beta_reduce
    exact Ev.le (Ev.once (x := (highBits y, highBits (y + x))) (f := fun z i => decide (z.1 i ≠ z.2 i)) (r' := table (sized 2))
      inferInstance fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x y r r'} [h : Ev E v x r c m] [s : Sub r (vec 6)] [h' : Ev E v y r' c' m'] [s' : Sub r' (vec 6)] :
    Ev E v (makeHint x y) (table (sized 2)) (.comp makeHint_made.code (.pair c c')) (m + m' + 1 + 27200000 + 1) :=
  h.via h' fun u w p p' => makeHint_made.spec E x y u w (s.out _ _ p) (s'.out _ _ p')
/-- A point, its value and its signature. -/
abbrev Entry := Bytes × Out × Sig
abbrev entry : Rep Entry := both (sized 6660) (both out256 (sigOf 386))
/-- The entry that an attempt writes, if it passes the tests. -/
def verdict (mu : Bytes) (o : Out) (z : Vec 5 Fq) (r ct0 : Vec 6 Fq) (h : Vec 6 Bool) : Option Entry :=
  if Common.size (centred z) < 524288 - 196 ∧ Common.size (lowBits r) < 261888 - 196 ∧ Common.size (centred ct0) < 261888 ∧ weight h ≤ 55
  then some (mu ++ w1Encode (highBits r), o, ⟨take 48 o, z, h⟩) else none
theorem verdict_made : Made 12000 fun c => ∀ E mu o z r ct0 h w,
    both (sized 514) (both out256 (both (vec 5) (both (vec 6) (both (vec 6) (table (sized 2)))))) (mu, o, z, r, ct0, h) w →
    Ev E w (verdict mu o z r ct0 h) (maybe entry) c 30000000 :=
  ⟨_, fun E mu o z r ct0 h w p => Ev.le (Ev.once (x := (mu, o, z, r, ct0, h))
    (f := fun y => verdict y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (r' := maybe entry) (ev_id p) fun _ => by
      unfold verdict weight take; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {mu o z r ct0 h s} [g : Ev E v (mu, o, z, r, ct0, h) s c m]
    [u : Sub s (both (sized 514) (both out256 (both (vec 5) (both (vec 6) (both (vec 6) (table (sized 2)))))))] :
    Ev E v (verdict mu o z r ct0 h) (maybe entry) (.comp verdict_made.code c) (m + 30000000 + 1) :=
  g.use u (verdict_made.spec E mu o z r ct0 h)
def hinted (mu : Bytes) (o : Out) (z : Vec 5 Fq) (r ct0 : Vec 6 Fq) : Option Entry := verdict mu o z r ct0 (makeHint (-ct0) (r + ct0))
theorem hinted_made : Made 17000 fun c => ∀ E mu o z r ct0 w,
    both (sized 514) (both out256 (both (vec 5) (both (vec 6) (vec 6)))) (mu, o, z, r, ct0) w →
    Ev E w (hinted mu o z r ct0) (maybe entry) c 60000000 :=
  ⟨_, fun E mu o z r ct0 w p => Ev.le (Ev.once (x := (mu, o, z, r, ct0))
    (f := fun y => hinted y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (r' := maybe entry) (ev_id p) fun _ => by
      unfold hinted; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {mu o z r ct0 s} [g : Ev E v (mu, o, z, r, ct0) s c m]
    [u : Sub s (both (sized 514) (both out256 (both (vec 5) (both (vec 6) (vec 6)))))] :
    Ev E v (hinted mu o z r ct0) (maybe entry) (.comp hinted_made.code c) (m + 60000000 + 1) :=
  g.use u (hinted_made.spec E mu o z r ct0)
def judged (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (o : Out) (z : Vec 5 Fq) (k : Fin 256 → ℤ) : Option Entry :=
  hinted mu o z (A.app z - scale k t) (scale k (modq (Common.low t)))
theorem judged_made : Made 30500 fun c => ∀ E A t mu o z k w,
    both mat (both (vec 6) (both (sized 514) (both out256 (both (vec 5) ball)))) (A, t, mu, o, z, k) w →
    Ev E w (judged A t mu o z k) (maybe entry) c 584000000 :=
  ⟨_, fun E A t mu o z k w p => Ev.le (Ev.once (x := (A, t, mu, o, z, k))
    (f := fun y => judged y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (r' := maybe entry) (ev_id p) fun _ => by
      unfold judged; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {A t mu o z k s} [g : Ev E v (A, t, mu, o, z, k) s c m]
    [u : Sub s (both mat (both (vec 6) (both (sized 514) (both out256 (both (vec 5) ball)))))] :
    Ev E v (judged A t mu o z k) (maybe entry) (.comp judged_made.code c) (m + 584000000 + 1) :=
  g.use u (judged_made.spec E A t mu o z k)

/-! ## Draws and calls -/
theorem nonce_made : Made 700 fun c => ∀ (O : Oracles) w, Ex O.library 0 O.port w (sample nonce) (vec 5) c 3400000 :=
  ⟨_, fun O w => Ex.mono (by unfold nonce boxInt; infer_instance) (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) : Ex O.library 0 O.port v (sample nonce) (vec 5) nonce_made.code 3400000 := nonce_made.spec O v
/-- The written values, as a table on the codes of their points. -/
def values : Rep Written := fun T => table (maybe out256) fun x : Bytes => (T.lookup x).map (·.1)
variable {ν : (z : O.Z) → PMF (O.V z)}
/-- The overlay, at the type of programs on the oracles. -/
def layered (O : Oracles) (T : Written) (x : Bytes) : Prog O.Q O.R Out := ((T.lookup x).map (·.1)).elim (O.hash x) pure
theorem overlay_layered (T : Written) : overlay ν T = layered O T := funext fun x => by
  unfold overlay layered; cases T.lookup x <;> rfl
theorem over_made : Made 60 fun c => ∀ (O : Oracles) (T : Written) (x : Bytes) b u w, values T u → sized b x w →
    Ex O.library 0 O.port (pair u w) (layered O T x) out256 c (3 * b + O.fix + O.slope * b + 2 * O.slope + 30) :=
  ⟨_, fun O T x b u w p p' => by
    have : Has _ x w := ⟨p'⟩
    have h : Ev O.library (pair u w) ((T.lookup x).map (·.1)) (maybe out256) (.op .get) (2 * b) :=
      ⟨_, _, rfl, p'.1 ▸ p x, Nat.mul_le_mul_left 2 p'.2⟩
    exact (Ex.caseOption (fun o => o.elim (O.hash x) pure) h (hash_ex (h := ev_snd p'))
      fun z => Ex.pure (h := ev_snd z.ok)).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
instance {T : Written} {x : Bytes} {b : ℕ} [h : Ev O.library v T values c m] [h' : Ev O.library v x (sized b) c' m'] :
    Ex O.library 0 O.port v (layered O T x) out256 (.comp over_made.code (.pair c c'))
      (m + m' + 1 + (3 * b + O.fix + O.slope * b + 2 * O.slope + 30) + 1) :=
  Ex.from (h.two h') fun _ ⟨u, w, e, p, p'⟩ => e ▸ over_made.spec O T x b u w p p'
/-- One attempt. -/
def attempt (O : Oracles) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (T : Written) : Prog O.Q O.R (Option Entry) := do
  let o ← sample (unif Out); let o' ← layered O T (take 48 o); let z ← sample nonce
  pure (judged A t mu o z (sampleInBall o'))
theorem attempt_made : Made 34500 fun c => ∀ (O : Oracles) A t mu T w, both mat (both (vec 6) (both (sized 514) values)) (A, t, mu, T) w →
    Ex O.library 0 O.port w (attempt O A t mu T) (maybe entry) c (594000000 + O.fix + 388 * O.slope) := by
  apply Exists.intro
  refine ⟨fun O A t mu T w p => ?_, ?_⟩
  · exact (Ex.once (x := (A, t, mu, T)) (fun y => attempt O y.1 y.2.1 y.2.2.1 y.2.2.2) (ev_id p) fun _ => by
      unfold attempt take; infer_instance).mono (fun _ _ => id) (by norm_num [wd_eq, size_log, Nat.mul_add]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Ladder
