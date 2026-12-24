import Cost.Proof.Nilas.Played
import Cost.Proof.Nilas.Sampler
/-! # The solver of MSIS and the forger -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Gyre (Gap)
variable {P : Params} {L g U n : ℕ} {Q' β : Type} {R' : Q' → Type} {ζ : ℕ → ℕ}

theorem steps_of {cap : ℕ} {x : Caps} {n₀ f C u u' : ℕ} (h₀ : n₀ + 2 ^ 18 ≤ 2 ^ 42 + cap * 2 ^ 36 + 2 ^ 14 * toll g (2 ^ 11) + x.n * 2 ^ 31)
    (h₁ : f ≤ 2 ^ 37 + L * (2 ^ 31 + 2 ^ 5 * toll g (2 ^ 13)) + 2 ^ 14 * toll g (2 ^ 11) + 2 ^ 9 * toll g (x.w + 2 ^ 19) + 2 ^ 16 * x.w)
    (h₂ : C ≤ x.U * ((cap + 1) * 2 ^ 30)) (h₃ : u ≤ 2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19)) (h₄ : u' ≤ 2 ^ 7 * (x.o + 2 ^ 13) ^ 2) :
    n₀ + 2 ^ 18 + (x.qS * f + x.c * C + ((x.m + 1) ^ 2 * u + u')) ≤ steps g cap L x := by
  have := Nat.mul_le_mul_left x.qS h₁; have := Nat.mul_le_mul_left x.c h₂; have := Nat.mul_le_mul_left ((x.m + 1) ^ 2) h₃
  simp only [steps, toll] at *; omega
theorem host_le (σ w : ℕ) (h : σ ≤ L * (2 ^ 31 + 2 ^ 5 * toll g (2 ^ 13)) + 2 ^ 30 + 2 ^ 4 * toll g (2 ^ 11)) : hostFee (above g) (fun _ => σ) w + 2 * w + 2 ^ 10 ≤
    2 ^ 37 + L * (2 ^ 31 + 2 ^ 5 * toll g (2 ^ 13)) + 2 ^ 14 * toll g (2 ^ 11) + 2 ^ 9 * toll g (w + 2 ^ 19) + 2 ^ 16 * w := by
  have := toll_above g (2 ^ 11); have := toll_above g (w + 2 ^ 19); simp only [hostFee]; omega
theorem sign_le : signFee g L ≤ signFee (above g) L ∧ signFee (above g) L + 2 ^ 10 ≤ L * (2 ^ 31 + 2 ^ 5 * toll g (2 ^ 13)) + 2 ^ 30 + 2 ^ 4 * toll g (2 ^ 11) := by
  have a := toll_above g (2 ^ 13); have b := toll_above g (2 ^ 14); have c := toll_le_above g (2 ^ 13); have d := toll_le_above g (2 ^ 14)
  have e : toll g (2 ^ 14) ≤ 2 * toll g (2 ^ 11) := by rw [toll_is, toll_is]; omega
  have := Nat.mul_le_mul_left L (show 2 ^ 30 + 2 * toll g (2 ^ 13) ≤ 2 ^ 30 + 2 * toll (above g) (2 ^ 13) by omega)
  have := Nat.mul_le_mul_left L (show 2 ^ 30 + 2 * toll (above g) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 5 * toll g (2 ^ 13) by omega)
  unfold signFee; omega
theorem mono_host (g k : ℕ) {σ : ℕ → ℕ} (hσ : Monotone σ) : Monotone fun j => hostFee g σ j + (j + k) := fun a b h => by
  have := toll_up g (Nat.add_le_add_right h (2 ^ 19)); have := hσ (Nat.add_le_add_right h (2 ^ 16)); simp only [hostFee]; omega
/-- The adversary's input and the first state, from the world, the table of keys and one more value. -/
def begin (a : Rho × Mat) (f : Fin n → (stock L).PK × (stock L).SK) (e : β) : ((Rho × Mat) × List (stock L).PK) × Fix L β × State P (stock L) :=
  ((a, (List.ofFn f).map (·.1)), (a, List.ofFn f, e), ⟨List.ofFn f, [], fun _ => none, 0, []⟩)
theorem begin_made (n : ℕ) (hn : n < 2 ^ 32) : Made 500 fun c => ∀ E P L U (β : Type) [Data β] a (f : Fin n → (stock L).PK × (stock L).SK) (e : β) u w, world a u → table keyPair f w →
    Ev E (pair (pair u (code e)) w) (begin (P := P) a f e) (both (sized ((n + 2) * 2 ^ 19)) (kept U)) c (n * 1000 + 300) :=
  ⟨_, fun E P L U β _ a f e u w h h' => ((evAfter (c' := .snd) ((ring_made n hn).spec E L f w h') rfl).keep fun z p =>
    (⟨pair (pair u.fst z.fst) (pair u (pair z.snd (pair (code e) (pair z.snd (pair (num 0) (pair (num 0) (num 0))))))), _, rfl,
      ⟨⟨by rw [h.1, p.1.1]; rfl, by have := size_seed a; have := p.1.2; rw [h.1]; change (code a).size + z.fst.size + 1 ≤ _; omega⟩, h, p.2, rfl, state_start p.2⟩, le_rfl⟩ :
      Ev E (pair (pair (pair u (code e)) w) z) _ _ (.pair (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.comp .fst .snd)) (.pair (.comp .fst (.comp .fst .fst))
        (.pair (.comp .snd .snd) (.pair (.comp .snd (.comp .fst .fst)) (.pair (.comp .snd .snd) (.pair (.num 0) (.pair (.num 0) (.num 0)))))))) 37)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem aside_mid {X Z α γ δ : Type} {Y : X → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog X Y α) (B : α → Prog (X ⊕ Z) (Two Y V) γ) (q : α → γ → Prog X Y δ) :
    aside ν (p.via (left V) >>= fun y => B y >>= fun r => (q y r).via (left V)) = p >>= fun y => aside ν (B y) >>= q y := by
  simp only [aside, Common.serve_seq, keeps_left]
  simp only [Law.map_eq, bind_eq, bind_bind]
  refine congrArg _ (funext fun y => ?_)
  change (Prog.serve (keeps ν) (B y) fun _ => none).bind _ = Prog.bind _ _
  exact congrArg (Prog.bind _) (funext fun r => Sim.bind_ret _)
theorem serve_played {κ : Type} {A : Player L P} {x : Caps} (hA : Capped A x) (k : κ) (i) (keys : Keys L)
    {H : κ → (y : Move P (stock L)) → State P (stock L) → Full P (stock L) (y.Reply × State P (stock L))} {h}
    {G' : κ → (y : (Bytes ⊕ Point (stock L).PK P.b) ⊕ ℕ × Bytes) → Prog Q' R' (Asks P.b L y)} {G} (eG : ∀ y, (onFull y).via (G' k) = G y)
    (e : ∀ y g, g.next + y.isOffer.toNat ≤ x.U → H k y g = h y g)
    (l : ∀ y g, Plan.Numbered g → Leaves (fun r => Plan.Numbered r.2 ∧ r.2.next ≤ g.next + y.isOffer.toNat) (h y g)) :
    (A i).serve (fun y s => (fun r => (seen y r.1, s.1, r.2)) <$> ((H s.1 y s.2).via onFull).via (G' s.1)) (k, ⟨keys, [], fun _ => none, 0, []⟩) =
      (fun r => (r.1, k, r.2)) <$> ((rival A i).serve h ⟨keys, [], fun _ => none, 0, []⟩).via G := by
  refine (serve_rival (fun k y s => ((H k y s).via onFull).via (G' k)) k (A i) _).trans (congrArg _ ?_)
  rw [← serve_capped e l _ _ x.U ((moves_rival hA _).2.1) (fun _ h => by cases h) (Nat.zero_add _).le, Common.via_serve]
  exact congrArg (Prog.serve · _ _) (funext fun y => funext fun s => (Common.via_via ..).trans (congrArg (Prog.via · _) (funext eG)))
variable [Data Q'] [∀ x, Data (R' x)]
theorem query_ex (z : Q') {c : Code} {v : Val} {k j : ℕ} (e : run lib c v = pure (code z, k)) (hk : k ≤ 100) (hz : (code z).size ≤ j + 10)
    (hf : extra ζ (code z) = 0) : Ex lib 0 (wired R' g ζ) v (call (R := R') z) (sized (2 ^ 16)) (.comp .ask c) (queryFee g j) :=
  ((ask_free z hf).after e).mono (fun _ _ => id) (by have := toll_up g (show (code z).size ≤ j + 2 ^ 10 by omega); unfold queryFee; omega)
theorem route_zero (y t : Val) : run lib route (pair (pair (num 0) (pair (num 0) y)) t) = pure (pair (num 0) y, 5 + 3 + 1) := run_else rfl rfl
theorem route_pos (j : ℕ) (y t : Val) : run lib route (pair (pair (num 0) (pair (num (j + 1)) y)) t) = pure (pair (num 1) (pair (num (j + 1)) y), 5 + 6 + 1) :=
  run_then (x := num (j + 1)) rfl (by simp) rfl
theorem run_tagged {c : Code} {v w : Val} {k : ℕ} (h : run lib c v = pure (w, k)) : run lib (.pair (.num 0) c) v = pure (pair (num 0) w, 1 + k + 1) := by
  rw [run]; change Prog.bind (run lib c v) _ = _; rw [h]; rfl
theorem plain_ex (y : Point (stock L).PK P.b) (t : Val) : Ex lib 0 (wire (Plain L P.b) g) (pair (code (.point y : Move P (stock L))) t) (onO y) (sized (2 ^ 16)) plainAns
    (queryFee g (code (.point y : Move P (stock L))).size) := by
  have e : (code y).size ≤ 1 + (code y).size + 1 + 10 ∧ 2 + (code y).size + 1 ≤ 1 + (code y).size + 1 + 10 := by omega
  cases y
  case h x => exact query_ex (R' := Plain L P.b) (.inl x) (route_zero ..) (by decide) e.1 (extra_zero _)
  all_goals exact query_ex (R' := Plain L P.b) (.inr _) (route_pos ..) (by decide) e.2 (extra_zero _)
theorem euf_ex (y : Point (stock L).PK P.b) (t : Val) : Ex lib 0 (wired (Signs L P.b) g ζ) (pair (code (.point y : Move P (stock L))) t) ((onO y).via lifted) (sized (2 ^ 16)) eufAns
    (queryFee g (code (.point y : Move P (stock L))).size) := by
  have e : 1 + (code y).size + 1 ≤ 1 + (code y).size + 1 + 10 ∧ 1 + (2 + (code y).size + 1) + 1 ≤ 1 + (code y).size + 1 + 10 := by omega
  cases y
  case h x => exact query_ex (R' := Signs L P.b) (.inl (.inl x)) (run_tagged (route_zero ..)) (by decide) e.1 (extra_left _)
  all_goals exact query_ex (R' := Signs L P.b) (.inl (.inr _)) (run_tagged (route_pos ..)) (by decide) e.2 (extra_left _)

variable [Ok P]
/-! ## MSIS -/
theorem msis_program (hH : HostCode P) (hL : L < 2 ^ 16) (hn : n < 2 ^ 32) (hU : U < 2 ^ 64) : ∃ M : Reduction, M.size ≤ 2 ^ 19 ∧
    ∀ g qS c m w o (A : Player L P), let x : Caps := ⟨n, qS, U, c, m, w, o⟩; Capped A x →
    (Runs (Plain L P.b) g M (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A x (fun _ => true) 1 fun s => Quickly L P (Plain L P.b) g M s ∧
      Passes g M (.known (num 0)) (List.range 7) below s) ∧
    World.rom.msis65 (toMsis P (stock L) n (rival A)) =
      (World.romWith (Point.law (IK := (stock L).PK) (b := P.b))).msis65 ((around (Plain L P.b) g M (Rho × Mat) _).run A) := by
  let M : Reduction := ⟨.comp (.comp (begin_made n hn).code (.pair (.pair (.comp world_made.code .fst) (.num 0)) .snd)) (.pair .id (drawn_made n hn).code), plainAns,
    wrapCode (hH U hU).code (plainCode (signCode L hL).code), .comp lastMsis_made.code (.pair .fst (.comp .fst .snd))⟩
  refine ⟨M, ?_, fun g qS c m w o A => ?_⟩
  · unfold M plainCode
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  intro x hA
  let O := onPoints P L g
  have C := certify (g := g) (R' := Plain L P.b) (x := x) (M := M) (S := kept U) (b := 71000) (C := U * ((P.cap + 1) * 2 ^ 12)) (n₀ := n * 2 ^ 30 + 2 ^ 20)
    (first := fun a => (fun f => begin a f ()) <$> each n fun _ => (stock L).keygen.via O.hash)
    (host := fun y s => (fun r => (seen y r.1, s.1, r.2)) <$> ((capped U s.1.1 y s.2).via onFull).via (onPlain s.1.2.1)) (last := fun y s => lastMsis O s.1.1 y)
    (fee := fun j => hostFee (above g) (fun _ => signFee g L + 2 ^ 10) j + (j + 70)) (out := perPair O) (out' := fun _ => 10)
    (ok := fun s => Quickly L P (Plain L P.b) g M s ∧ Passes g M (.known (num 0)) (List.range 7) below s)
    (fun a => (Ex.mapBy ((drawn_made n hn).spec L _ _ _ O.hash (code a)) fun f => ((Short.ev_up (world_made.spec lib a)).two (ev_num 0 1)).via (ev_snd f.ok)
      fun _ z ⟨u, _, e, p, p'⟩ p'' => by obtain rfl := p'.1; subst e; exact (begin_made n hn).spec lib P L U Unit a f.a () u z p p'').mono (fun _ _ => id) (by omega))
    (fun y s t _ => ⟨onO y, by cases y <;> rfl, plain_ex y t⟩)
    (fun y s t hy hs => (wrap_ex hs (plain_vias hL hs.2.1) ((hH U hU).spec L _ _ s.1.1 s.2 _ _ y monotone_const hy hs.1 hs.2.2.2)).mono (fun _ _ => id) (by omega))
    (fun y s t hs => (ex_wire (O := O) rfl ((ex_lib O).1 ((lastMsis_made.spec O L s.1.1 y t.fst hs.1).after (v := pair (code y) t) (k := 5) rfl))).mono
      (fun _ _ u => ⟨u.1, u.2.trans (by omega)⟩) (by omega))
    (fun s t _ q => ⟨q, passes_plain rfl t⟩) (mono_host _ _ monotone_const) (fun a b h => by have := Nat.mul_le_mul_left O.slope h; simp only [perPair]; omega) (fun _ _ _ => le_rfl)
    (by
      rw [Nat.add_assoc ((x.m + 1) ^ 2 * _), Nat.add_assoc ((x.m + 1) ^ 2 * _)]
      refine steps_of (by change n * _ + _ + _ ≤ _ + n * _; omega) ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))) ?_ (by nlinarith)
      · have := host_le (g := g) (L := L) (signFee g L + 2 ^ 10) x.w (by have := sign_le (g := g) (L := L); omega); omega
      · have a := toll_ge O rfl (16300 + 4 * x.o); have b : O.fix ≤ toll g (x.o + 2 ^ 19) := by rw [toll_is]; exact Nat.mul_le_mul_left g (show 2 ^ 16 / 1088 + 1 ≤ _ by omega)
        have d : toll g (16300 + 4 * x.o + 1088) ≤ 4 * toll g (x.o + 2 ^ 19) := by rw [toll_is, toll_is, Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_left_comm O.slope] at a
        change O.fix + _ ≤ toll g _ + _ at a; simp only [perPair]; omega) hA
  refine ⟨⟨C.1, pointwise_marked _ plain_plain (show plainAns.simple by decide) fun _ _ => rfl⟩, ?_⟩
  refine .trans ?_ (msis_same (W := .romWith Point.law) fun a => same_of_close (O := O) (C.2 a (size_seed a)))
  refine .trans (congrArg World.rom.msis65 (funext fun a => ?_)) ((Common.Ladder.sideOracles _ _ Point.law).2.2.1 _ _ _).symm
  refine .trans ?_ (congrArg (aside _) (show ((each n fun _ => (stock L).keygen).via (left _) >>= fun f => ((rival A (a, (List.ofFn f).map (·.1))).serve (host P (stock L) a)
      ⟨List.ofFn f, [], fun _ => none, 0, []⟩).via (plainly P (stock L) (List.ofFn f)) >>= fun r => (solution a.2 <$> r.1.sigs.mapM fun s =>
        (fun x => (x.2.1, s)) <$> recompute call (r.1.c.pk a) (formatted r.1.ctx r.1.M) s).via (left _)) = _ from ?_))
  · refine .trans ?_ (aside_mid ..).symm
    simp only [toMsis, played, map_eq_pure_bind]; rfl
  refine .trans ?_ (bind_map_left ..).symm
  refine (congrArg (Prog.bind · _) (Common.via_each ..)).trans (congrArg (Prog.bind _) (funext fun f => .trans ?_ (congrArg (Prog.bind · _)
    (serve_played hA (a, List.ofFn f, ()) _ _ (H := fun k => capped U k.1) (G' := fun k => onPlain k.2.1) (onFull_plain _) (capped_eq a) (Plan.host_leaves a)).symm)))
  refine .trans (congrArg (Prog.bind _) (funext fun r => ?_)) (bind_bind ..).symm
  change _ = lastMsis O a r.1
  simp only [lastMsis, Common.via_map, ShortLived.Sets.via_mapM, Common.via_recompute', Common.via_call]; rfl

/-! ## The forger -/
/-- The host h, but that a corruption of party p is refused. -/
def shielded (p : ℕ) (h : (y : Move P (stock L)) → State P (stock L) → Full P (stock L) (y.Reply × State P (stock L))) :
    (y : Move P (stock L)) → State P (stock L) → Full P (stock L) (y.Reply × State P (stock L))
  | .corrupt q, g => if q = p then pure (none, g) else h (.corrupt q) g
  | y, g => h y g
omit [Ok P] in
theorem shielded_of {p : ℕ} {h} {y : Move P (stock L)} (e : y ≠ .corrupt p) (g) : shielded p h y g = h y g := by
  cases y <;> first | rfl | exact if_neg fun u => e (congrArg Move.corrupt u)
def shieldCode (p : ℕ) (c : Code) : Code := .ite (ap .eq .fst (.pair (.num 8) (.num p))) (.pair (.num 0) (.comp .snd .snd)) c
def swapIn (p : ℕ) (pk : Instance) (f : Fin n → (stock L).PK × (stock L).SK) : Fin n → (stock L).PK × (stock L).SK := fun i => if i.val = p then (pk, (f i).2) else f i
def eufFirst (n p : ℕ) (pk : Instance) : Prog _ (Signs L P.b) (((Rho × Mat) × List (stock L).PK) × Fix L Instance × State P (stock L)) :=
  sample (unif (Rho × Mat)) >>= fun a => (fun f => begin a (swapIn p pk f) pk) <$> each n fun _ => (stock L).keygen.via fun y => lifted (.inl y)
def eufHost (p U : ℕ) (y : Move P (stock L)) (s : Fix L Instance × State P (stock L)) : Prog _ (Signs L P.b) (Seen y × Fix L Instance × State P (stock L)) :=
  (fun r => (seen y r.1, s.1, r.2)) <$> ((shielded p (capped U s.1.1) y s.2).via onFull).via (onSigns p s.1.2.1)
def eufLast (y : Output (stock L)) (s : Fix L Instance × State P (stock L)) : Prog _ (Signs L P.b) (Bytes × Sig) := forged s.1.1 s.1.2.2 y <$> lifted (.inr (.list y.L))
/-- The forger of the proof, with its private points as further oracles. -/
theorem euf_shuffled {A : Player L P} {x : Caps} (hA : Capped A x) (p : ℕ) (pk : Instance) : ∃ B, toEuf P (stock L) x.n p (rival A) pk = aside Point.law B ∧
    B.via shuffle = eufFirst x.n p pk >>= fun y => (A y.1).serve (eufHost p x.U) y.2 >>= fun r => eufLast r.1 r.2 := by
  refine ⟨_, rfl, congrArg (Prog.draw _) (funext fun a => ?_)⟩
  refine .trans (Common.via_bind shuffle (each x.n fun _ => (stock L).keygen.via _) _) (.trans ?_ (bind_bind (each x.n fun _ => (stock L).keygen.via fun y => lifted (.inl y)) (fun f => .ret (begin a (swapIn p pk f) pk)) _).symm)
  refine congrArg₂ Prog.bind ((Common.via_each ..).trans (congrArg _ (funext fun _ => Common.via_via ..))) (funext fun f => ?_)
  change _ = Prog.bind ((A (begin a (swapIn p pk f) pk).1).serve (eufHost p x.U) (begin a (swapIn p pk f) pk).2) fun r => eufLast r.1 r.2
  refine (Common.via_bind ..).trans (.trans ?_ (congrArg (Prog.bind · _) (serve_played hA (a, List.ofFn (swapIn p pk f), pk) _ _ (H := fun k => shielded p (capped x.U k.1))
    (G' := fun k => onSigns p k.2.1) (h := shielded p (host P (stock L) a)) (onFull_signs p _) (fun y g u => ?_) fun y g u => ?_).symm))
  · refine .trans ?_ (bind_bind ..).symm
    refine congrArg₂ Prog.bind ((Common.via_via ..).trans (congrArg (Prog.via _) (congrArg (Prog.serve · _ _) (funext fun y => funext fun g => ?_)))) (funext fun r => ?_)
    · cases y <;> rfl
    · refine congrArg (Prog.ask _) (funext fun h => congrArg Prog.ret (Prod.ext rfl ?_))
      simp only [forged]; congr!
  · by_cases e : y = .corrupt p
    · subst e; exact (if_pos rfl).trans (if_pos rfl).symm
    · rw [shielded_of e, shielded_of e, capped_eq a y g u]
  · by_cases e : y = .corrupt p
    · subst e; rw [show shielded p _ (.corrupt p) g = pure (none, g) from if_pos rfl]; exact ⟨u, Nat.le_add_right _ _⟩
    · rw [shielded_of e]; exact Plan.host_leaves a y g u
abbrev Identity (P : Params) (L : ℕ) := (World.romWith (Point.law (IK := (stock L).PK) (b := P.b))).mldsa false Stock.key L 55
omit [Ok P] in
theorem oracle_beside (sk) : beside Point.Ans ((stock L).oracle sk) = fun y s => (shuffle y).serve ((Identity P L).oracle sk) s := by
  funext y s
  rcases y with (y | m) | y
  · rfl
  · exact ((Common.via_map ..).trans (congrArg _ (Common.via_sign' ..))).trans (Common.serve_call (R := Signs L P.b) ((Identity P L).oracle sk) (.inr m) s).symm
  · rfl
omit [Ok P] in
theorem euf_aside (B : Instance → Prog ((Bytes ⊕ Bytes) ⊕ Point (stock L).PK P.b) (Two (Two (fun _ => Out) fun _ => Option (stock L).Sig) Point.Ans) (Bytes × Sig)) :
    (stock L).euf (Env.random fun _ => unif Out) (fun pk => aside Point.law (B pk)) =
      (World.romWith (Point.law (IK := (stock L).PK) (b := P.b))).euf65 false L fun pk => (B pk).via shuffle := by
  refine .trans ?_ (Common.Ladder.pr_aside Point.law _).symm
  refine congrArg World.rom.Pr (.trans (aside_beside Point.law (stock L).keygen (fun k => B k.1) (fun k => (stock L).oracle k.2) (fun _ => []) fun k r =>
    (stock L).verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)).symm (congrArg (aside _) (congrArg₂ Prog.bind rfl (funext fun k => ?_))))
  exact congrArg₂ Prog.bind ((congrArg (Prog.serve · _ _) (oracle_beside _)).trans (Common.serve_via ..).symm)
    (funext fun r => (Common.via_bind ..).trans (congrArg (Prog.bind · _) (Common.via_accepts' ..)))
omit [Ok P] in
theorem euf_close {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) (E : Env Q R) [d : Data (Q ⊕ Bytes)] [d' : ∀ y, Data (Two R (fun _ : Bytes => Option Γ.Sig) y)] {ρ : ℕ}
    (h : ∀ y r, (code (α := Two R (fun _ : Bytes => Option Γ.Sig) (.inl y)) r).size ≤ ρ)
    (h' : ∀ sk m, Leaves (fun o => (code (α := Two R (fun _ : Bytes => Option Γ.Sig) (.inr m)) o).size ≤ ρ) (Γ.sign sk m)) {Y Y' : Γ.Forger (Bytes × Γ.Sig)} (C : ∀ pk, Close ρ 0 (Y pk) (Y' pk)) :
    Γ.euf E Y ≤ Γ.euf E Y' := by
  have short (sk) : ∀ y s, Leaves (fun r => (code r.1).size ≤ ρ) (Γ.oracle sk y s)
    | .inl y, _ => fun r => h y r
    | .inr m, _ => Hop.leaves_bind (h' sk m) fun _ u => u
  have gap (k : Γ.PK × Γ.SK) : Gap 0 ((Y k.1).serve (Γ.oracle k.2) []) ((Y' k.1).serve (Γ.oracle k.2) []) := Gyre.Gap.served (C k.1) (short k.2) []
  have all := Gap.right Γ.keygen fun k => Gap.left (gap k) fun r => Γ.verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)
  rw [← ENNReal.ofReal_zero] at all
  have u := Gap.pr le_rfl all E
  rw [add_zero] at u
  exact u
theorem euf_law {F : (stock L).Forger (Bytes × Sig)} {Y Y' : Instance → Prog _ (Signs L P.b) (Bytes × Sig)} (h : ∀ pk, ∃ B, F pk = aside Point.law B ∧ B.via shuffle = Y pk)
    (C : ∀ pk, Close (2 ^ 16) 0 (Y pk) (Y' pk)) : (stock L).euf (Env.random fun _ => unif Out) F ≤
      (World.romWith (Point.law (IK := (stock L).PK) (b := P.b))).euf65 false L Y' := by
  choose B e e' using h
  obtain rfl : F = fun pk => aside Point.law (B pk) := funext e
  obtain rfl : (fun pk => (B pk).via shuffle) = Y := funext e'
  exact (euf_aside B).trans_le (euf_close (Identity P L) _ (d := inferInstanceAs (Data ((Bytes ⊕ Point (stock L).PK P.b) ⊕ Bytes)))
    (d' := (inferInstance : ∀ y, Data (Signs L P.b y))) (onPoints P L 0).reply_fits (fun sk m => Gyre.sign_short _ L sk.1 sk.2 m) C)
theorem euf_program (hH : HostCode P) (hL : L < 2 ^ 16) (hn : n < 2 ^ 32) (hU : U < 2 ^ 64) {p : ℕ} (hp : p < n) : ∃ M : Reduction, M.size ≤ 2 ^ 19 ∧
    ∀ g qS c m w o (A : Player L P), let x : Caps := ⟨n, qS, U, c, m, w, o⟩; Capped A x →
    (Requests g A x M ∧ Runs (Signs L P.b) g M Instance (Bytes × Sig) A x Sum.isLeft 1 fun s => Quickly L P (Signs L P.b) g M s ∧
      Passes g M (.known (num 0)) (List.range 7) (fun j t => .node (.known (num 0)) (below j t)) s) ∧
    (stock L).euf (Env.random fun _ => unif Out) (toEuf P (stock L) n p (rival A)) ≤
      (World.romWith (Point.law (IK := (stock L).PK) (b := P.b))).euf65 false L ((around (Signs L P.b) g M Instance (Bytes × Sig)).run A) := by
  have s : p.size ≤ 32 := Nat.size_le.2 (by omega)
  have : Sized (.num p) 33 := ⟨Nat.succ_le_succ s⟩
  have seed : Made 1000 fun c => ∀ g ζ v, Ex lib 0 (wired (Signs L P.b) g ζ) v (sample (unif (Rho × Mat))) world c 4000000 :=
    ⟨_, fun g ζ v => (Sim.bind_ret (sample (unif (Rho × Mat))) ▸ Ex.mapBy (f := id) (inferInstance : Ex lib 0 (wired (Signs L P.b) g ζ) v (sample (unif (Rho × Mat))) (both (sized _) mat) _ _)
      fun a => (((⟨_, _, rfl, a.ok.1, le_rfl⟩ : Ev lib (pair v a.w) a.a.1 (sized _) (.comp .fst .snd) 3).two
        (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3).encoded).two
        (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3)).as (r' := world) fun _ ⟨_, _, e, ⟨_, _, e', x, y⟩, z⟩ => by
          subst e e'; exact ⟨by rw [x.1, y.1]; rfl, z⟩ :).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
  let M : Reduction := ⟨.comp (.comp (.comp (begin_made n hn).code (.pair (.pair (.comp .snd .fst) (.comp .fst .fst))
      (ap .put .snd (.pair (.num p) (.pair (.comp .fst .fst) (.comp .snd (ap .get .snd (.num p)))))))) (.pair .id (drawn_made n hn).code)) (.pair .id seed.code), eufAns,
    wrapCode (shieldCode p (hH U hU).code) (signsCode p (signCode L hL).code),
    .comp (.comp forged_made.code (.pair (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))))) .snd))
      (.pair .id (.comp .ask (.pair (.num 0) (.pair (.num 1) (.pair (.num 1) (.comp .fst .fst))))))⟩
  refine ⟨M, ?_, fun g qS c m w o A => ?_⟩
  · unfold M signsCode shieldCode
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  intro x hA
  let σ (ζ : ℕ → ℕ) (j : ℕ) := signFee (above g) L + 2 ^ 10 + ζ (j + 1)
  have mσ {ζ : ℕ → ℕ} (h : Monotone ζ) : Monotone (σ ζ) := fun a b e => Nat.add_le_add_left (h (Nat.succ_le_succ e)) _
  have h₁ (ζ) (pk : Instance) : Ex lib 0 (wired (Signs L P.b) g ζ) (code pk) (eufFirst n p pk) (both (sized ((x.n + 2) * 2 ^ 19)) (kept U)) M.first (n * 2 ^ 30 + 2 ^ 23) :=
    (ex_bind' (seed.spec g ζ (code pk)) fun a => Ex.mapBy ((drawn_made n hn).spec L _ _ _ _ _) fun f =>
      evAfter (k := 7 + (1 + (p.size + 1 + (3 + (1 + (p.size + 1) + 1 + 2 * (p.size + 1) + 1 + 1 + 1) + 1) + 1) + 1 + 2 * (p.size + 1) + 1) + 1)
        ((begin_made n hn).spec lib P L U Instance a.a (swapIn p pk f.a) pk a.w (f.w.put (num p).path (pair (code pk) (f.w.get (num p).path).snd)) a.ok fun i => by
          change keyPair _ (Val.get _ (num i).path)
          rw [get_put, swapIn]
          by_cases e : i.val = p
          · have := f.ok i
            rw [if_pos e, if_pos (congrArg num e), ← e, show f.w.get (num i).path = _ from this.1]; exact ⟨rfl, this.2⟩
          · rw [if_neg e, if_neg fun u => e (num.inj u)]; exact f.ok i) rfl).mono (fun _ _ => id) (by omega)
  have h₂ (ζ) (y) (s : Fix L Instance × State P (stock L)) (t : Val) (_ : kept U s t) : ∃ f, eufHost p U (.point y) s = (·, s) <$> f ∧ Ex lib 0 (wired (Signs L P.b) g ζ)
      (pair (code (.point y : Move P (stock L))) t) f (sized (2 ^ 16)) M.ans (queryFee g (code (.point y : Move P (stock L))).size) :=
    ⟨(onO y).via lifted, by cases y <;> rfl, euf_ex y t⟩
  have h₃ (ζ) (hζ : Monotone ζ) (y : Move P (stock L)) (s) (t : Val) (hy : ¬ y.isOracle) (hs : kept U s t) : Ex lib 0 (wired (Signs L P.b) g ζ) (pair (code y) t) (eufHost p U y s)
      (both (sized (replyBits x.U y)) (kept U)) M.host (hostFee (above g) (σ ζ) (code y).size + ((code y).size + 200) + if isCorrupt y then U * ((P.cap + 1) * 2 ^ 12) else 0) :=
    (wrap_ex hs (signs_vias hL hζ (by omega) hs.2.1) (n := hostFee (above g) (σ ζ) (code y).size + ((code y).size + 100) +
      if isCorrupt y then U * ((P.cap + 1) * 2 ^ 12) else 0) (by
        have test : run lib (ap .eq .fst (.pair (.num 8) (.num p))) (pair (code y) (pair t.fst t.snd.snd.snd)) = pure (num (if code y = code (.corrupt p : Move P (stock L)) then 1 else 0),
          1 + (Nat.size 8 + 1 + (p.size + 1) + 1) + 1 + ((code y).size + (Nat.size 8 + 1 + (p.size + 1) + 1)) + 1) := rfl
        rw [show Nat.size 8 = 4 by decide] at test
        by_cases e : y = .corrupt p
        · subst e
          rw [if_pos rfl] at test
          rw [show shielded p (capped U s.1.1) (.corrupt p) s.2 = pure (none, s.2) from if_pos rfl]
          exact (ex_pos test (by simp) (Ex.pure (h := ⟨_, _, rfl, ⟨⟨rfl, by unfold replyBits; change 1 ≤ _; omega⟩, hs.2.2.2⟩, le_rfl⟩))).mono (fun _ _ => id)
            (by unfold hostFee; simp only [Nat.size_zero]; omega)
        · rw [if_neg fun u => e (code_inj u)] at test
          rw [shielded_of e]
          exact (ex_zero test ((hH U hU).spec L _ _ s.1.1 s.2 _ _ y (mσ hζ) hy hs.1 hs.2.2.2)).mono (fun _ _ => id) (by omega))).mono (fun _ _ => id) (by omega)
  have h₄ (ζ) (y : Output (stock L)) (s) (t : Val) (hs : kept U s t) : Ex lib 0 (wired (Signs L P.b) g ζ) (pair (code y) t) (eufLast y s) (sized (90000 + 19 * (code y).size)) M.last
      ((y.sigs.length + 1) ^ 2 * (toll g ((code y).size + 20) + (code y).size + 100) + (100 * ((code y).size + 1) ^ 2 + 540000 * (code y).size + 12000000)) :=
    (Ex.mapBy ((ask_free (R' := Signs L P.b) (.inl (.inr (.list y.L))) (extra_left _)).after (v := pair (code y) t) (k := 11) rfl) fun h =>
      evAfter (k := 21) (forged_made.spec lib L s.1.1 s.1.2.2 y h.a t.fst hs.1) (by rw [← hs.2.2.1, ← show h.w = _ from h.ok.1]; rfl)).mono (fun _ _ => id) (by
        have := parts y
        have e : (code (.inl (.inr (.list y.L)) : (Bytes ⊕ Point (stock L).PK P.b) ⊕ Bytes)).size = 1 + (2 + (2 + (code y.L).size + 1) + 1) + 1 := by
          change 1 + (Nat.size 1 + 1 + (Nat.size 1 + 1 + (code y.L).size + 1) + 1) + 1 = _; rw [Nat.size_one]
        have := toll_up g (show 1 + (2 + (2 + (code y.L).size + 1) + 1) + 1 ≤ (code y).size + 20 by omega)
        have := Nat.mul_le_mul_right (toll g ((code y).size + 20) + (code y).size + 100) (Nat.one_le_pow 2 _ y.sigs.length.succ_pos)
        rw [e]; simp only [Nat.succ_eq_add_one] at *; omega)
  have m₁ : Monotone fun j => toll g (j + 20) + j + 100 := fun a b h => by have := toll_up g (Nat.add_le_add_right h 20); beta_reduce; omega
  have m₂ : Monotone fun j => 100 * (j + 1) ^ 2 + 540000 * j + 12000000 := fun a b h => by have := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2; beta_reduce; omega
  have top : n * 2 ^ 30 + 2 ^ 23 + 2 ^ 18 + (x.qS * (hostFee (above g) (σ fun _ => 0) x.w + (x.w + 200) + x.w) + x.c * (U * ((P.cap + 1) * 2 ^ 12)) +
      ((x.m + 1) ^ 2 * (toll g (x.o + 20) + x.o + 100) + (100 * (x.o + 1) ^ 2 + 540000 * x.o + 12000000) + 90000 + 20 * x.o)) ≤ steps g P.cap L x := by
    rw [Nat.add_assoc ((x.m + 1) ^ 2 * _), Nat.add_assoc ((x.m + 1) ^ 2 * _)]
    refine steps_of (by change n * _ + _ + _ ≤ _ + n * _; omega) ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))) ?_ (by nlinarith)
    · have := host_le (g := g) (L := L) _ x.w (sign_le (g := g) (L := L)).2; simp only [hostFee, σ] at *; omega
    · have := toll_up g (show x.o + 20 ≤ x.o + 2 ^ 19 by omega); omega
  have C := certify (ok := fun s => Quickly L P (Signs L P.b) g M s ∧ Passes g M (.known (num 0)) (List.range 7) (fun j t => .node (.known (num 0)) (below j t)) s)
    (fee := fun j => hostFee (above g) (σ fun _ => 0) j + (j + 200)) (h₁ _) (h₂ _) (h₃ _ monotone_const) (h₄ _) (fun s t _ q => ⟨q, passes_euf rfl t⟩)
    (mono_host (above g) 200 (mσ (ζ := fun _ => 0) fun _ _ _ => le_rfl)) m₁ m₂ top hA
  refine ⟨⟨fun ζ hζ => (certify_charged (fee := fun j => hostFee (above g) (σ ζ) j + (j + 200)) (h₁ ζ) (h₂ ζ) (h₃ ζ hζ) (h₄ ζ) (fun _ _ _ => trivial)
    (mono_host (above g) 200 (mσ hζ)) m₁ m₂ ?_ hA).1, C.1, pointwise_marked _ plain_euf (show eufAns.simple by decide) fun y h => ?_⟩, ?_⟩
  · have key : ∀ a b c d e f : ℕ, b ≤ c + d → a + (c + e) ≤ f → a + (b + e) ≤ f + d := by omega
    have := Nat.mul_le_mul_left x.qS (show hostFee (above g) (σ ζ) x.w + (x.w + 200) + x.w ≤ hostFee (above g) (σ fun _ => 0) x.w + (x.w + 200) + x.w + ζ (x.w + 2 ^ 17) by
      have := hζ (show x.w + 2 ^ 16 + 1 ≤ x.w + 2 ^ 17 by omega); simp only [hostFee, σ]; omega)
    rw [Nat.mul_add x.qS _ (ζ _)] at this
    rw [Nat.add_assoc (x.qS * _)] at top ⊢
    exact key _ _ _ _ _ _ this top
  · cases y; exacts [rfl, absurd (of_decide_eq_true h) (by simp [code, Val.fst])]
  exact euf_law (euf_shuffled hA p) fun pk => C.2 pk (size_instance pk)
end Cost.Nilas
