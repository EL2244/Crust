import Ogive.Proof.Three.HalvesCode
/-! # The three ways to send on a label, as programs on cells -/
noncomputable section
namespace Ogive.Three.Proof.HalvesStep
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting}
variable (A : Mat) (w : Written Γ) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d : Hash) (r : Γ.Party → Pair) (l : Listed (Ask .three Γ)) (P : Pool Γ)
  (x : Attempt) (pk : Pick) (told : Counts Γ) (pb : Hash) (c : Told Γ × ℕ × Hash)

abbrev Sent (Γ : Setting) := ((Resp × (Fin 3 → Key)) × Books Γ) × Written Γ
/-- The result for the half z and the keys, before the last Release and at it. -/
def early (keys : Fin 3 → Key) (z : Resp) : Sent Γ := (((z, keys), noteGave β i d ⟨c.2.1, told, pb, z, keys⟩), w)
def final' (keys sealed : Fin 3 → Key) (w' : Written Γ) (z : Resp) : Sent Γ := (((z, keys), unsealed (noteGave β i d ⟨c.2.1, told, pb, z, keys⟩) P d sealed), w')
def readMask (s : Key) : L Γ Resp := (H (.mask pb i s) : Three.Code Γ Resp).via (pub w)
/-- The end of the last Release: the own mask is read from the public oracle. -/
def ending (keys : Fin 3 → Key) (m : Fin 3 → Resp) (sealed : Fin 3 → Key) (w' : Written Γ) : L Γ (Sent Γ) :=
  (fun v : Resp => final' β i d P told pb c keys sealed w' (m P.p + v)) <$> readMask w' i pb (sealed P.p)
def allSeals : Three.Code Γ (Fin 3 → Key) := each 3 fun q => sealOf P.S q c.2.2
/-- pb and place of the other honest parties. -/
def waiting : List (Hash × Fin 3) := ((honest P.S).filter (· ≠ P.p)).filterMap fun q => (β.gave (P.S q, d)).map (·.pb, q)
def shut (sealed : Fin 3 → Key) : L Γ (Entries Γ) :=
  (waiting β d P).mapM fun y => do pure ⟨.mask y.1 (P.S y.2) (sealed y.2), ← cell (.msk y.1 P.S y.2 c.2.2)⟩
theorem sends_even : under .late A w (sends even A x₀ β e i d r l P x pk told pb c) = low .late A w (covered l.pid P.S P.p c.2.2) >>= fun keys =>
    lowHalves A w P.S l.pid r x₀ x pk.c c.2.2 >>= fun m => if LastOn e d P c.2.2 then
      low .late A w (allSeals P c) >>= fun sealed => shut β d P c sealed >>= fun es => ending β i d P told pb c keys m sealed (put w es)
    else (fun v : Resp => early w β i d told pb c keys (m P.p + v)) <$> cell (.msk pb P.S P.p c.2.2) := by
  simp only [sends, onLabel, even, late, plain, Bool.false_eq_true, if_false, under_run_bind]
  refine congrArg _ (funext fun keys => ?_)
  split_ifs
  · simp only [under_realHalves]
    refine congrArg _ (funext fun m => ?_)
    simp only [under_bind, under_sec, serveSec, writes, under_open, under_pure, LawfulMonad.bind_assoc, bind_map_left, reduceCtorEq, if_false]
    rfl
  · simp only [LawfulMonad.pure_bind, under_realHalves]
    refine congrArg _ (funext fun m => ?_)
    simp only [under_bind, under_sec, serveSec, under_pure, bind_map_left, reduceCtorEq, if_false]
    rfl
theorem sends_halved : under .late A w (sends halved A x₀ β e i d r l P x pk told pb c) = low .late A w (covered l.pid P.S P.p c.2.2) >>= fun keys =>
    if LastOn e d P c.2.2 then lowHalves A w P.S l.pid r x₀ x pk.c c.2.2 >>= fun m =>
      low .late A w (allSeals P c) >>= fun sealed => ending β i d P told pb c keys m sealed (put w (unmasked β P d sealed m))
    else early w β i d told pb c keys <$> sample (unif Resp) := by
  simp only [sends, onLabel, halved, even, late, plain, Bool.false_eq_true, if_false, if_true, under_run_bind]
  refine congrArg _ (funext fun keys => ?_)
  split_ifs
  · simp only [under_realHalves, LawfulMonad.pure_bind, under_run_bind]
    refine congrArg _ (funext fun m => congrArg _ (funext fun sealed => ?_))
    simp only [under_bind, under_sec, serveSec, under_open, under_pure, LawfulMonad.pure_bind, bind_map_left]
    rfl
  · simp only [under_bind, under_sample, under_pure, bind_map_left]
    rfl
/-- The sum of the hidden nonces, and the halves that the core's sum gives. -/
def hiddenNonces : L Γ (Fin 3 → Pair) :=
  each 3 fun g => if Hidden P.S g then (·.getD 0) <$> low .late A w (nonce A x.pid P.S x.toss x.j g) else pure 0
def summed : L Γ (Fin 3 → Resp) := hiddenNonces A w P x >>= fun n =>
  trueHalves A P l.pid r (low .late A w) x pk.c c.2.2 ((∑ g, n g).1 + scale pk.c (x₀.getD 0).1)
theorem under_trueHalves (z) : under .late A w (trueHalves A P l.pid r run x pk.c c.2.2 z) = (·, w) <$> trueHalves A P l.pid r (low .late A w) x pk.c c.2.2 z := by
  simp only [trueHalves, under_bind]
  rw [under_each (q := fun g => if Hidden P.S g then pure (if g = last P.S then response z pk.c (spare r P.S) else 0) else low .late A w
    ((fun y => response (y.getD 0).1 pk.c (triple (update r Γ.u 0) P.S g)) <$> nonce A x.pid P.S x.toss x.j g)) (h := fun g => by
      split_ifs <;> first | rfl | exact under_run ..), bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun z => ?_)
  split_ifs
  · simp only [under_run_bind, _root_.map_bind]; rfl
  · rfl
theorem sends_keyed : under .late A w (sends keyed A x₀ β e i d r l P x pk told pb c) = sample (unif (Resp × (Fin 3 → Key))) >>= fun y =>
    if LastOn e d P c.2.2 then low .late A w (lastKeys β P d c.2.2 (update y.2 P.p 0)) >>= fun keys =>
      low .late A w (seals (noteGave β i d ⟨c.2.1, told, pb, y.1, keys⟩) P l.pid d c.2.2) >>= fun sealed => summed A w x₀ r l P x pk c >>= fun m =>
        (fun v : Resp => final' β i d P told pb c keys sealed (put w (unmasked β P d sealed m)) (m P.p + v)) <$> readMask w i pb (sealed P.p)
    else pure (early w β i d told pb c (update y.2 P.p 0) y.1) := by
  simp only [sends, onLabel, keyed, halved, even, late, plain, if_true, under_bind, under_sample, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  split_ifs
  · simp only [lastRelease, under_run_bind, summed, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun sealed => ?_))
    rw [under_bind, under_each (q := fun g => if Hidden P.S g then (·.getD 0) <$> low .late A w (nonce A x.pid P.S x.toss x.j g) else pure 0) (h := fun g => by
      split_ifs
      · simp only [nonceOf, Bool.false_eq_true, false_and, if_false, under_map, under_run, Functor.map_map]
      · rfl), bind_map_left]
    refine congrArg _ (funext fun n => ?_)
    rw [under_bind, under_trueHalves, bind_map_left]
    refine congrArg _ (funext fun m => ?_)
    rw [under_run_bind (α := Resp)]
    simp only [under_bind, under_sec, serveSec, under_pure, LawfulMonad.pure_bind]
    rfl
  · rfl
end Ogive.Three.Proof.HalvesStep
