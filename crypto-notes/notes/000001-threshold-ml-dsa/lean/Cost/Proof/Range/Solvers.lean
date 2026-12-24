import Cost.Proof.Range.Plain
/-! # The solver of MSIS and the forger as programs -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (left beside drawn_made world_made ex_bind' aside_beside aside_mid ex_lib)
open Common.Ladder (pr_mono win_bind)
variable {F : Form} {g : ℕ}

theorem sign_on {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) (g L : ℕ) (k : (stock L).SK) (m : Bytes) :
    onH h (Stock.sign (bare g).hash 55 L k.1 k.2 m) = ((stock L).sign k m).via h :=
  (Common.via_sign' ..).trans (Common.via_sign' h World.rom.hash 55 L k.1 k.2 m).symm

theorem serve_fixed {Q Q' α σ κ : Type} {R : Q → Type} {R' : Q' → Type} (H : κ → (x : Q) → σ → Prog Q' R' (R x × σ)) (k : κ) (p : Prog Q R α) : ∀ s : σ,
    p.serve (fun x s => (fun y => (y.1, s.1, y.2)) <$> H s.1 x s.2) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve (H k) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x f ih => exact fun s => (bind_bind ..).trans ((congrArg _ (funext fun y : R x × σ => ih _ y.2)).trans (bind_bind ..).symm)
theorem fee_over (g L W : ℕ) : signFee g L W ≤ signFee (twice g) L W := by
  have t (n : ℕ) : toll g n ≤ toll (twice g) n := Nat.mul_le_mul_right _ (by simp only [twice]; omega)
  have := t (W + 2 ^ 15); have := Nat.mul_le_mul_left L (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (t (2 ^ 13))) (2 ^ 30)); unfold signFee; omega
theorem run_held {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {sh : (z : Q ⊕ Side F.G) → Prog Q' R' (Two R Side.Ans z)} {h : Bytes → Prog Q R Out}
    {lo : (z : Bytes ⊕ Side F.G) → Prog Q' R' (Plain F.G z)} {sg : Ring F → Party F.G × Bytes → Prog Q' R' (Option Sig)} (A : Adversary F.G) (a : Rho × Mat) (k' : Ring F → Ring F)
    {G : Ring F → (x : Asked F) → Prog (Q ⊕ Point F.G) (Two R Point.Ans) (RangeKeys.Below F.G x)} (e : ∀ x, (h x).via (fun y => sh (.inl y)) = lo (.inl x))
    (e' : ∀ z, sh (.inr z) = lo (.inr z)) (eG : ∀ k y, G k (.inl y) = (real a.2 y).via (apart h))
    (eS : ∀ k y K, ((G k (.inr y)).serve heldP K).via sh = (·, K) <$> sg (k' k) y) (o : Forgery F.G → β) :
    (Prod.fst <$> ((each F.N fun _ => (stock F.L).keygen.via RangeKeys.hash).via (apart h) >>= fun k =>
      ((A (a, fun i => (k' k i).1)).serve (host a) .empty).via (G k) >>= fun r => pure (o r.1)).serve heldP fun _ => none).via sh =
    ((fun k => begin a (k' k)) <$> each F.N fun _ => (stock F.L).keygen.via fun x => lo (.inl x)) >>= fun y =>
      (A y.1).serve (fun x s => (fun r => (r.1, s.1, r.2)) <$> playing lo (sg s.1.2) s.1.1 x s.2) y.2 >>= fun r => pure (o r.1) := by
  rw [← Common.via_each, ← Common.via_each, Common.serve_seq, Common.via_map, Common.via_bind, hash_held e, bind_map_left, bind_map_left, _root_.map_bind]
  refine congrArg (Prog.bind _) (funext fun k => ?_)
  change _ = (A (a, fun i => (k' k i).1)).serve _ ((a, k' k), State.empty, fun _ => none) >>= _
  rw [serve_fixed (fun k : (Rho × Mat) × Ring F => playing lo (sg k.2) k.1), serve_playing, ← played_held a.2 e e' (eG k) (eS k), Common.serve_seq, Common.via_bind]
  simp only [bind_map_left, _root_.map_bind]; rfl
variable [hF : Fine F]

/-! ## MSIS -/
def signPlain (g : ℕ) (k : Ring F) (y : Party F.G × Bytes) : Prog _ (Plain F.G) (Option Sig) := onH (toH F) (Stock.sign (bare g).hash 55 F.L (k y.1).2.1 (k y.1).2.2 y.2)
omit hF in
theorem signPlain_eq (k : Ring F) (y) : signPlain g k y = ((stock F.L).sign (k y.1).2 y.2).via (toH F) :=
  sign_on ..
/-- The game on the matrix a, up to the output. -/
def body {G : Setting} (A : Adversary G) (a : Rho × Mat) : Prog (Bytes ⊕ Point G) (Two (fun _ => Out) Point.Ans) ((Party G → G.Γ.PK × G.Γ.SK) × Forgery G × State G) :=
  ((each G.N fun _ => G.Γ.keygen.via RangeKeys.hash) >>= fun k =>
    (k, ·) <$> ((A (a, fun i => (k i).1)).serve (host a) .empty).via (RangeKeys.below a.2 fun i => (k i).2)).via (apart call)
omit hF in
theorem msis_le {G : Setting} (A : Adversary G) : World.rom.msis65 (toMsis A) ≤ World.rom.msis65 fun a => (fun y => solution a.2 (candidates y.2.1)) <$> aside Point.law (body A a) := by
  refine pr_mono _ fun s => ?_
  have e (a : Rho × Mat) : aside Point.law ((play a A).via (apart call)) = aside Point.law (body A a) >>= fun y =>
      (fun ok => (⟨a, fun i => (y.1 i).1, y.2.1, ok, y.2.2⟩ : Ending G)) <$> passes a (fun i => (y.1 i).1) y.2.1 := by
    refine .trans (congrArg (aside _) ?_) (aside_mid Point.law (pure ()) (fun _ => body A a) fun _ y =>
      (fun ok => (⟨a, fun i => (y.1 i).1, y.2.1, ok, y.2.2⟩ : Ending G)) <$> passes a (fun i => (y.1 i).1) y.2.1)
    simp only [play, body, Common.via_bind, Common.via_map, Common.via_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left, Common.via_via, map_eq_pure_bind]
    rfl
  simp only [World.msis, toMsis, LawfulMonad.bind_assoc, bind_map_left, win_bind (p := World.rom.matrix)]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _
  refine (congrArg (Common.Ladder.win World.rom.env.answer · a.2) ((congrArg (Prog.bind · _) (e a.1)).trans (bind_bind ..))).trans_le
    ((win_bind ..).trans_le (le_trans ?_ (win_bind ..).ge))
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right (win_le ?_ _) _
  refine Hop.leaves_bind (P := fun r : Ending G => r.f = y.1.2.1) (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl) fun r hr => ?_
  rw [hr]
  have z : Leaves (fun w : List (Vec 5 Fq × Vec 6 (ZMod 16)) => ∀ p ∈ w, p.1 ∈ candidates y.1.2.1) (y.1.2.1.sigs.mapM fun σ =>
      (do pure (σ.z, (← recompute call y.1.2.1.pk y.1.2.1.msg σ).2.1) : P _)) := by
    have (l : List Sig) : Leaves (fun w : List (Vec 5 Fq × Vec 6 (ZMod 16)) => ∀ p ∈ w, p.1 ∈ l.map (·.z)) (l.mapM fun σ =>
        (do pure (σ.z, (← recompute call y.1.2.1.pk y.1.2.1.msg σ).2.1) : P _)) := by
      induction l with
      | nil => exact nofun
      | cons σ l ih =>
        rw [List.mapM_cons]
        exact Hop.leaves_bind (P := fun p => p.1 = σ.z) (Hop.leaves_bind (Hop.leaves_true _) fun r _ => by exact Eq.refl σ.z) fun p e => Hop.leaves_bind ih fun w u p' h => by
          rcases List.mem_cons.1 h with rfl | h
          exacts [e ▸ List.mem_cons_self, List.mem_cons_of_mem _ (u _ h)]
    exact _root_.Nilas.Plan.lmono (this _) fun w u p h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (u p h))
  refine Hop.leaves_bind z fun w u h => ?_
  by_cases c : ∃ x, ∃ y ∈ w, ∃ y' ∈ w, y.1 ≠ y'.1 ∧ y.2 = y'.2 ∧ x = y.1 - y'.1
  · obtain ⟨p, hp, p', hp', -, -, e⟩ := epsilon_spec c
    exact solution_wins (u p hp) (u p' hp') (e ▸ h)
  · have e : (epsilon fun x => ∃ y ∈ w, ∃ y' ∈ w, y.1 ≠ y'.1 ∧ y.2 = y'.2 ∧ x = y.1 - y'.1) = fallback - 0 :=
      (congrArg epsilon (funext fun x => eq_false fun v => c ⟨x, v⟩)).trans (sub_zero _).symm
    exact solution_wins List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (e ▸ h)
omit hF in
theorem pairs_le (m o : ℕ) : 2 * ((m + 3) ^ 2 * (313200000 + 4 * o) + 312000100) ≤ 2 ^ 41 + (m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * o) := by
  have a : (m + 3) ^ 2 ≤ 3 * (m + 1) ^ 2 + 6 := by nlinarith [Nat.zero_le (m * m)]
  have b : (m + 3) ^ 2 ≤ 9 * (m + 1) ^ 2 := by nlinarith [Nat.zero_le (m * m)]
  have c := Nat.mul_le_mul_right o b
  have d : (m + 3) ^ 2 * (313200000 + 4 * o) = 313200000 * (m + 3) ^ 2 + 4 * ((m + 3) ^ 2 * o) := by ring
  have e : (m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * o) = 2 ^ 31 * (m + 1) ^ 2 + 2 ^ 9 * ((m + 1) ^ 2 * o) := by ring
  rw [Nat.mul_assoc] at c; omega
omit hF in
theorem plain_ex [Roomy F] {V : View F} [Data V.Γ.Sig] (y : Move V.G) (hy : y.isHash) (t : Val) : Ex lib 0 (wire (Plain V.G) g (long g)) (pair (code y) t) (queried call y) (sized (2 ^ 17)) plainAns (queryFee g (code y)) := by
  obtain x | ⟨e, op⟩ | _ | _ := y <;> try cases hy
  · have := toll_mono g (Nat.le_add_right (pair (num 0) (code x)).size 16)
    exact ((ask_wire (ρ := 2 ^ 17) (R' := Plain V.G) (.inl x)).after (k := 3 + 1 + 1) (run_else rfl rfl)).mono (fun _ _ => id) (by
      change (pair (num 0) (code x)).size + toll g (pair (num 0) (code x)).size + long g (pair (num 0) _) + _ + _ ≤ queryFee g (pair (num 0) (code x))
      rw [long_h, queryFee]; omega)
  · have := size_g e op; have := long_le (g := g) (pair (num 1) (code (1, e, op)))
    exact ((ask_wire (ρ := 2 ^ 17) (R' := Plain V.G) (.inr (.g e op))).after (k := 3 + 4 + 1) (run_then (x := num 1) rfl (by simp) rfl)).mono (fun _ _ => id) (by
      change 2 + (code (1, e, op)).size + 1 + toll g (2 + (code (1, e, op)).size + 1) + long g (pair (num 1) (code (1, e, op))) + _ + _ ≤ queryFee g (code (1, e, op))
      rw [toll_short (by omega), queryFee, if_pos (by rfl)]; omega)
omit hF in
theorem body_held (g : ℕ) (A : Adversary F.G) (a : Rho × Mat) : (fun y => solution a.2 (candidates y.2.1)) <$> aside Point.law (body A a) = aside Side.law
    ((begin a <$> each F.N fun _ => (stock F.L).keygen.via (toH F)) >>= fun y => (A y.1).serve (fun x s => (fun r => (r.1, s.1, r.2)) <$>
      playing call (signPlain g s.1.2) s.1.1 x s.2) y.2 >>= fun r => pure (solution r.2.1.1.2 (candidates r.1))) := by
  have e : ((begin a <$> each F.N fun _ => (stock F.L).keygen.via (toH F)) >>= fun y => (A y.1).serve (fun x s => (fun r => (r.1, s.1, r.2)) <$>
      playing call (signPlain g s.1.2) s.1.1 x s.2) y.2 >>= fun r => pure (solution r.2.1.1.2 (candidates r.1))) =
      ((begin a <$> each F.N fun _ => (stock F.L).keygen.via (toH F)) >>= fun y => (A y.1).serve (fun x s => (fun r => (r.1, s.1, r.2)) <$>
      playing call (signPlain g s.1.2) s.1.1 x s.2) y.2 >>= fun r => pure (solution a.2 (candidates r.1))) := by
    rw [bind_map_left, bind_map_left]
    refine congrArg (Prog.bind _) (funext fun k => ?_)
    change (A (begin a k).1).serve _ ((a, k), State.empty, fun _ => none) >>= _ = (A (begin a k).1).serve _ ((a, k), State.empty, fun _ => none) >>= _
    rw [serve_fixed (fun k : (Rho × Mat) × Ring F => playing call (signPlain g k.2) k.1), bind_map_left, bind_map_left]
  rw [e]
  refine .trans ?_ (congrArg (aside _) ((Common.via_self _).symm.trans (run_held (h := call) (sh := call) (lo := call) (sg := signPlain g) A a id
    (G := fun k y => (RangeKeys.below a.2 (fun i => (k i).2) y).via (apart call)) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun k y K => (hash_held (h := call) (sh := call) (lo := call) (fun _ => rfl) _ K).trans (congrArg _ (signPlain_eq k y).symm)) fun f => solution a.2 (candidates f))))
  rw [← aside_kept, aside, aside, Functor.map_map]
  simp only [body, Common.via_bind, Common.via_map, Common.via_via, Common.serve_seq, Common.serve_map, _root_.map_bind, Functor.map_map, map_eq_pure_bind, id]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
variable (F) in
/-- The steps of the solver of MSIS. -/
def msisPlays (g W : ℕ) : Base F.G (Rho × Mat) _ (Plain F.G) (Vec 5 Fq × Vec 6 Fq) where
  σ := Desk F
  first a := begin a <$> each F.N fun _ => (stock F.L).keygen.via (toH F)
  host y s := (fun r => (r.1, s.1, r.2)) <$> playing call (signPlain g s.1.2) s.1.1 y s.2
  last f s := pure (solution s.1.1.2 (candidates f))
  S := desk W
theorem msisCert (hH : HostCode F) : MsisCert F := by
  obtain ⟨-, -, hN, -, -, -, -, -, hL, -⟩ := hF.out
  have hN' : F.N < 2 ^ 32 := by omega
  have : Sized hH.code (2 ^ 18) := ⟨(Exists.choose_spec hH).2⟩
  let M : Reduction := ⟨.comp (.comp (begin_made F).code (.pair (.comp world_made.code .fst) .snd)) (.pair .id (drawn_made F.N hN').code), plainAns,
    playCode (F := F) hH.code (bottomCode (coin_made (F := F)).code .ask (byKey (signCode F.L hL).code)), .comp lastMsis_made.code (.pair .fst (.comp .fst .snd))⟩
  refine ⟨M, (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel), rfl, fun g W =>
    ⟨msisPlays F g W, F.N * 2 ^ 30 + 2 ^ 20, _, fun f => (f.sigs.length + 3) ^ 2 * (313200000 + 4 * (code f).size) + 312000100, ⟨
    fun a => (Ex.mapBy ((drawn_made F.N hN').spec F.L _ _ _ (toH F) (code a)) fun k => (Short.ev_up (world_made.spec lib a)).via (ev_snd k.ok)
      ((begin_made F).spec lib W a k.a)).mono (fun _ _ => id) (by dsimp only; omega),
    fun y s t hy _ => ⟨queried call y, by simp only [msisPlays]; rw [playing_query _ _ _ y hy, Functor.map_map]; rfl, plain_ex (V := F.view) y hy t⟩,
    fun y s t hy hf hs => (play_ex hH hs (bottom_hosts (γ := twice g) (α := 63 * g + 2000) (σ := signFee (twice g) F.L W + 0 + 2 * g + W + 300)
      (fun z => ⟨_, (ask_wire (ρ := 2 ^ 17) (R' := Plain F.G) (.inl z)).mono (fun _ _ u => show _ = _ from u.1) le_rfl, by
        have := toll_twice g (code (0, z)).size; have := toll_mono g (Nat.le_add_right (code (0, z)).size 2)
        change (code (0, z)).size + toll g (code (0, z)).size + long g (pair (num 0) _) + 20 ≤ _; rw [long_h]; simp only [twice]; omega⟩)
      (fun e op => (ask_wire (ρ := 2 ^ 17) (R' := Plain F.G) (.inr (.g e op))).mono (fun _ _ u => show _ = _ from u.1) (by
        have := size_g e op; have := long_le (g := g) (pair (num 1) (code (1, e, op)))
        change 2 + (code (1, e, op)).size + 1 + toll g (2 + (code (1, e, op)).size + 1) + long g (pair (num 1) (code (1, e, op))) ≤ _
        rw [toll_short (by omega)]; omega)) (by omega)
      (fun z hz => (byKey_ex hs.2.2.1 z (ex_onH ((ex_lib _).2 ((signCode F.L hL).spec g W _ z.2 (hs.2.2.1 z.1).2 hz)))).mono (fun _ _ => sized_le wide_min)
        (by have := fee_over g F.L W; omega)) (by omega) le_rfl) y hy hf.1 hf.2).mono (fun _ _ u => ⟨u.1, u.2, trivial⟩) le_rfl,
    fun f s t hs => (Nilas.ex_pure (evAfter (c' := .pair .fst (.comp .fst .snd)) (k := 5) (lastMsis_made.spec lib F.G s.1.1 f t.fst hs.1) rfl)).mono
      (fun _ _ u => ⟨u.1, by have := u.2; have := Nat.mul_le_mul_right (313200000 + 4 * (code f).size) (Nat.one_le_pow 2 (f.sigs.length + 3) (by omega)); omega⟩) (by omega),
    fun _ _ _ => trivial⟩, ⟨2 ^ 41, by omega, move_fits' g W 0, fun f m o u u' => ?_⟩, fun A => (msis_le A).trans (le_of_eq ?_)⟩⟩
  · have := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right u 3) 2) (show 313200000 + 4 * (code f).size ≤ 313200000 + 4 * o by omega)
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right this _)).trans ((pairs_le m o).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _))
  · exact .trans (congrArg World.rom.msis65 (funext fun a => body_held g A a)) ((Common.Ladder.sideOracles _ _ Side.law).2.2.1 _ _ _).symm
theorem msisProgram (h : MsisCert F) : MsisProgram F := by
  obtain ⟨M, sM, e, h⟩ := h
  have e : M.ans = plainAns := e
  refine ⟨M, sM, fun g x A hA => ?_⟩
  intro E
  obtain ⟨P, n₀, f, out, C, B, law⟩ := h g x.w
  have D := runs_of (ok := fun s => Quickly F (Plain F.G) g E M s ∧ Passes g E M id s) (D := 0) C B (fun _ _ _ => le_rfl) (fun s t _ q _ => ⟨q, passes_plain e t⟩) hA
  exact ⟨⟨costs_mono D.1 (by omega), pointwise_marked _ _ (m := anyCall) (e ▸ Plain.mono (show Cost.Plain anyCall plainAns _ by unfold plainAns route; infer_instance) (by decide))
    (e ▸ show plainAns.simple by decide) fun _ _ => rfl⟩, (law A).trans (le_of_eq (msis_same (W := .romWith Side.law) fun a => same_of_close' (D.2 a (size_seed a))))⟩

/-! ## The forger -/
def raised (y : Bytes ⊕ Side F.G) : Prog _ (Signs F.G) (Plain F.G y) := call (R := Signs F.G) (.inl y)
def shuffle : (x : (Bytes ⊕ Bytes) ⊕ Side F.G) → Prog _ (Signs F.G) (Two (Two (fun _ => Out) fun _ => Option Sig) Side.Ans x)
  | .inl (.inl y) => raised (.inl y) | .inl (.inr m) => call (R := Signs F.G) (.inr m) | .inr x => raised (.inr x)
def signOr (g : ℕ) (i : Party F.G) (k : Ring F) (y : Party F.G × Bytes) : Prog _ (Signs F.G) (Option Sig) := if y.1 = i then call (R := Signs F.G) (.inr y.2)
  else onH (fun x => raised (.inl x)) (Stock.sign (bare g).hash 55 F.L (k y.1).2.1 (k y.1).2.2 y.2)
abbrev askH (x : Bytes) : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Sig) Out := call (R := Two (fun _ => Out) fun _ => Option Sig) (.inl x)
def swapIn (i : Party F.G) (pk : Instance) (k : Ring F) : Ring F := update k i (pk, (k i).2)
abbrev Identity (F : Form) := (World.romWith (Side.law (G := F.G))).mldsa false Stock.key F.L 55
omit hF in
theorem euf_aside (B : Instance → Prog ((Bytes ⊕ Bytes) ⊕ Side F.G) (Two (Two (fun _ => Out) fun _ => Option Sig) Side.Ans) (Bytes × Sig)) :
    (stock F.L).euf World.rom.env (fun pk => aside Side.law (B pk)) = (World.romWith (Side.law (G := F.G))).euf65 false F.L fun pk => (B pk).via shuffle := by
  have o (sk) : beside Side.Ans ((stock F.L).oracle sk) = fun y s => (shuffle y).serve ((Identity F).oracle sk) s := by
    funext y s
    rcases y with (y | m) | y
    · rfl
    · exact ((Common.via_map ..).trans (congrArg _ (Common.via_sign' ..))).trans (Common.serve_call (R := Signs F.G) ((Identity F).oracle sk) (.inr m) s).symm
    · rfl
  refine .trans ?_ (Common.Ladder.pr_aside Side.law _).symm
  refine congrArg World.rom.Pr (.trans (aside_beside Side.law (stock F.L).keygen (fun k => B k.1) (fun k => (stock F.L).oracle k.2) (fun _ => []) fun k r =>
    (stock F.L).verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)).symm (congrArg (aside _) (congrArg₂ Prog.bind rfl (funext fun k => ?_))))
  exact congrArg₂ Prog.bind ((congrArg (Prog.serve · _ _) (o _)).trans (Common.serve_via ..).symm)
    (funext fun r => (Common.via_bind ..).trans (congrArg (Prog.bind · _) (Common.via_accepts' ..)))
omit hF in
theorem euf_held (g : ℕ) (A : Adversary F.G) (i : Party F.G) (pk : Instance) : ∃ B, toEuf A i pk = aside Side.law B ∧ B.via shuffle =
    (sample (unif (Rho × Mat)) >>= fun a => (fun k => begin a (swapIn i pk k)) <$> each F.N fun _ => (stock F.L).keygen.via fun x => raised (.inl x)) >>= fun y =>
      (A y.1).serve (fun x s => (fun r => (r.1, s.1, r.2)) <$> playing raised (signOr g i s.1.2) s.1.1 x s.2) y.2 >>= fun r => pure (vouched i r.1) := by
  refine ⟨_, aside_kept _, congrArg (Prog.draw _) (funext fun a => .trans ?_ (run_held (h := askH) (sh := shuffle) (lo := raised) (sg := signOr g i) A a (swapIn i pk)
    (G := fun k => fun | .inr (j, m) => if j = i then call (Sum.inl (Sum.inr m)) else (RangeKeys.below a.2 (fun j => (k j).2) (.inr (j, m))).via (apart askH)
                       | .inl y => (real a.2 y).via (apart askH))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun k y K => ?_) (vouched i)))⟩
  · have e (k : Ring F) : (update (fun j => (k j).1) i pk : Keys F.G) = fun j => (swapIn i pk k j).1 := funext fun j => by
      by_cases u : j = i
      · subst u; exact (update_self ..).trans (congrArg Prod.fst (update_self j (pk, (k j).2) k)).symm
      · exact (update_of_ne u ..).trans (congrArg Prod.fst (update_of_ne u _ k)).symm
    refine congrArg (fun p => (Prod.fst <$> Prog.serve heldP p fun _ => none).via shuffle) (congrArg (Prog.bind
      ((each F.N fun _ => (stock F.L).keygen.via RangeKeys.hash).via (apart askH))) (funext fun k => ?_) :)
    rw [← e]
    exact congrArg (Prog.bind · _) (congrArg (Prog.via · _) (funext fun x => by rcases x with y | ⟨j, m⟩ <;> rfl))
  · obtain ⟨j, m⟩ := y
    by_cases u : j = i
    · rw [signOr, if_pos u]; exact congrArg (fun p => (Prog.serve heldP p K).via shuffle) (if_pos u)
    · rw [signOr, if_neg u, swapIn, update_of_ne u, sign_on]
      exact (congrArg (fun p => (Prog.serve heldP p K).via shuffle) (if_neg u)).trans (hash_held (h := askH) (sh := shuffle) (lo := raised) (fun _ => rfl) _ K)
abbrev tagged : Code := .comp .ask (.pair (.num 0) .id)
omit hF in
theorem raised_ex {ρ : ℕ} (ζ) (z : Bytes ⊕ Side F.G) : Ex lib 0 (wireAt ρ (Signs F.G) g (signed g ζ)) (code z) (raised z) (sized ρ) tagged
    ((code z).size + toll g ((code z).size + 2) + long g (code z) + 10) :=
  ((ask_wire (R' := Signs F.G) (.inl z)).after (k := 3) rfl).mono (fun _ _ => id) (by
    change 1 + (code z).size + 1 + toll g (1 + (code z).size + 1) + signed g ζ (pair (num 0) _) + 3 + 1 ≤ _
    rw [signed_left, show 1 + (code z).size + 1 = (code z).size + 2 by omega]; omega)
theorem euf_ex {ρ : ℕ} (ζ) (y : Move F.G) (hy : y.isHash) (t : Val) :
    Ex lib 0 (wireAt ρ (Signs F.G) g (signed g ζ)) (pair (code y) t) (queried raised y) (sized (2 ^ 17)) eufAns (queryFee g (code y)) := by
  obtain x | ⟨e, op⟩ | _ | _ := y <;> try cases hy
  · have := toll_mono g (show 1 + (pair (num 0) (code x)).size + 1 ≤ (pair (num 0) (code x)).size + 16 by omega)
    exact ((ask_wire (R' := Signs F.G) (.inl (.inl x))).after (Nilas.run_tagged (show run lib route (pair (pair (num 0) (code x)) t) = pure (pair (num 0) (code x), 3 + 1 + 1) from run_else rfl rfl))).mono (fun r _ u => ⟨u.1, u.1 ▸ (out_size r).le.trans (by decide)⟩) (by
      change 1 + (pair (num 0) (code x)).size + 1 + toll g (1 + (pair (num 0) (code x)).size + 1) + signed g ζ (pair (num 0) (pair (num 0) _)) + _ + _ ≤ queryFee g (pair (num 0) (code x))
      rw [signed_left, long_h, queryFee]; omega)
  · have := size_g e op; have := long_le (g := g) (pair (num 1) (code (1, e, op)))
    exact ((ask_wire (R' := Signs F.G) (.inl (.inr (.g e op)))).after (Nilas.run_tagged (show run lib route (pair (code (1, e, op)) t) = pure (pair (num 1) (code (1, e, op)), 3 + 4 + 1) from run_then (x := num 1) rfl (by simp) rfl))).mono (fun r _ u => ⟨u.1, u.1 ▸ by
      have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega⟩) (by
      change 1 + (2 + (code (1, e, op)).size + 1) + 1 + toll g (1 + (2 + (code (1, e, op)).size + 1) + 1) + signed g ζ (pair (num 0) (pair (num 1) (code (1, e, op)))) + _ + _ ≤
        queryFee g (code (1, e, op))
      rw [signed_left, toll_short (by omega), queryFee, if_pos (by rfl)]; omega)
def signsCode (i : ℕ) (c : Code) : Code := .ite (ap .eq (.comp .fst .fst) (.num i)) (.comp .ask (.pair (.num 1) (.comp .snd .fst)))
  (byKey (viaCode c (.num 0) (.comp tagged .snd)))
theorem signOr_ex (hL : F.L < 2 ^ 16) {ρ : ℕ} (hρ : ρ ≤ wide F) {ζ : ℕ → ℕ} (hζ : Monotone ζ) (i : Party F.G) {k : Ring F} {u : Val} (h : table keyPair k u) (y : Party F.G × Bytes) {W : ℕ} (hy : (code y.2).size ≤ W) :
    Ex lib 0 (wireAt ρ (Signs F.G) g (signed g ζ)) (pair (code y) u) (signOr g i k y) (sized (wide F)) (signsCode i (signCode F.L hL).code)
      (signFee (twice g) F.L W + ζ (W + 3) + 2 * g + W + 230) := by
  have := size_party i; have := size_party y.1
  have test : run lib (ap .eq (.comp .fst .fst) (.num i)) (pair (code y) u) =
    pure (num (if code y.1 = code i then 1 else 0), 3 + (code i).size + 1 + ((code y.1).size + (code i).size) + 1) := rfl
  by_cases b : y.1 = i
  · rw [if_pos (congrArg code b)] at test
    rw [signOr, if_pos b]
    refine (ex_pos test (by simp) ((ask_wire (R' := Signs F.G) (.inr y.2)).after (k := 6) rfl)).mono (fun _ _ => sized_le hρ) ?_
    have : signed g ζ (pair (num 1) (code y.2)) ≤ ζ (W + 3) := (if_pos rfl).trans_le (hζ (show 2 + (code y.2).size + 1 ≤ _ by omega))
    have := toll_mono g (show 2 + (code y.2).size + 1 ≤ W + 2 ^ 15 by omega)
    have : toll g (W + 2 ^ 15) ≤ toll (twice g) (W + 2 ^ 15) := Nat.mul_le_mul_right _ (by simp only [twice]; omega)
    change _ + (2 + (code y.2).size + 1 + toll g (2 + (code y.2).size + 1) + signed g ζ (pair (num 1) (code y.2)) + 6 + 1) + 1 ≤ _; unfold signFee; omega
  · rw [if_neg fun x => b (code_inj x)] at test
    rw [signOr, if_neg b]
    have v : Vias lib 0 (bare (twice g)).port (wireAt ρ (Signs F.G) g (signed g ζ)) (num 0) (fun | .inl x => raised (.inl x) | .inr e => e.elim) (.comp tagged .snd) :=
      Vias.of (fun _ _ => nofun) fun x w e => by
        obtain rfl : w = code x := Sum.inl.inj e
        obtain x | x := x
        · refine ⟨_, ((raised_ex (F := F) ζ (.inl x)).after (k := 1) rfl).mono (fun _ _ u => u.1) le_rfl, ?_⟩
          have := toll_twice g (pair (num 0) (code x)).size
          change (pair (num 0) (code x)).size + toll g ((pair (num 0) (code x)).size + 2) + long g (pair (num 0) _) + 10 + 1 + 1 + 7 ≤ (bare (twice g)).toll (pair (num 0) (code x)).size
          rw [long_h, bare_toll]; simp only [twice]; omega
        · exact x.elim
    exact (ex_zero test (byKey_ex h y (Ex.via (H := ⟨num 0, 1, rfl, le_rfl, v⟩) (h := (signCode F.L hL).spec (twice g) W _ y.2 (h y.1).2 hy)))).mono (fun _ _ => sized_le wide_min) (by omega)
variable (F) in
/-- The steps of the forger for party i. -/
def eufPlays (g W : ℕ) (i : Party F.G) : Base F.G Instance _ (Signs F.G) (Bytes × Sig) where
  σ := Desk F
  first pk := sample (unif (Rho × Mat)) >>= fun a => (fun k => begin a (swapIn i pk k)) <$> each F.N fun _ => (stock F.L).keygen.via fun x => raised (.inl x)
  host y s := (fun r => (r.1, s.1, r.2)) <$> playing raised (signOr g i s.1.2) s.1.1 y s.2
  last f _ := pure (vouched i f)
  S := desk W
theorem eufCert (hH : HostCode F) : EufCert F := fun i => by
  obtain ⟨-, -, hN, -, -, -, -, -, hL, -⟩ := hF.out
  have hN' : F.N < 2 ^ 32 := by omega
  have : Sized hH.code (2 ^ 18) := ⟨(Exists.choose_spec hH).2⟩
  have si := size_party i
  have : Sized (.num i.val) 8 := ⟨si⟩
  have seed : Made 1000 fun c => ∀ ρ g ζ v, Ex lib 0 (wireAt ρ (Signs F.G) g (signed g ζ)) v (sample (unif (Rho × Mat))) world c 4000000 :=
    ⟨_, fun ρ g ζ v => (Sim.bind_ret (sample (unif (Rho × Mat))) ▸ Ex.mapBy (f := id) (inferInstance : Ex lib 0 (wireAt ρ (Signs F.G) g (signed g ζ)) v (sample (unif (Rho × Mat))) (both (sized _) mat) _ _)
      fun a => (((⟨_, _, rfl, a.ok.1, le_rfl⟩ : Ev lib (pair v a.w) a.a.1 (sized _) (.comp .fst .snd) 3).two
        (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3).encoded).two
        (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3)).as (r' := world) fun _ ⟨_, _, e, ⟨_, _, e', x, y⟩, z⟩ => by
          subst e e'; exact ⟨by rw [x.1, y.1]; rfl, z⟩ :).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
  let M : Reduction := ⟨.comp (.comp (.comp (begin_made F).code (.pair (.comp .snd .fst)
      (ap .put .snd (.pair (.num i) (.pair (.comp .fst .fst) (.comp .snd (ap .get .snd (.num i)))))))) (.pair .id (drawn_made F.N hN').code)) (.pair .id seed.code), eufAns,
    playCode (F := F) hH.code (bottomCode (coin_made (F := F)).code tagged (signsCode i (signCode F.L hL).code)), .comp (vouched_made i).code .fst⟩
  refine ⟨M, ?_, rfl, fun g W => ⟨eufPlays F g W i, fun ζ hζ ρ hρ hρ' => ⟨F.N * 2 ^ 30 + 2 ^ 23, _, fun f => 6600000 + 4 * (code f).size, ⟨
    fun pk => (ex_bind' (seed.spec ρ g ζ (code pk)) fun a => Ex.mapBy ((drawn_made F.N hN').spec F.L _ _ _ _ _) fun k =>
      evAfter (k := 3 + (1 + ((code i).size + (3 + (1 + (code i).size + 1 + 2 * (code i).size + 1 + 1 + 1) + 1) + 1) + 1 + 2 * (code i).size + 1) + 1)
        ((begin_made F).spec lib W a.a (swapIn i pk k.a) a.w (k.w.put (code i).path (pair (code pk) (k.w.get (code i).path).snd)) a.ok fun j => by
          change keyPair _ (Val.get _ (code j).path)
          rw [get_put, swapIn]
          by_cases e : j = i
          · subst e
            have := k.ok j
            rw [if_pos rfl, update_self, show k.w.get (code j).path = _ from this.1]; exact ⟨rfl, this.2⟩
          · rw [if_neg fun u => e (code_inj u), update_of_ne e]; exact k.ok j) rfl).mono (fun _ _ => id) (by dsimp only; omega),
    fun y s t hy _ => ⟨queried raised y, by simp only [eufPlays]; rw [playing_query _ _ _ y hy, Functor.map_map]; rfl, euf_ex ζ y hy t⟩,
    fun y s t hy hf hs => (play_ex hH hs (bottom_hosts (γ := twice g) (α := 63 * g + 2000) (σ := signFee (twice g) F.L W + ζ (W + 3) + 2 * g + W + 300)
      (fun z => ⟨_, (raised_ex (F := F) ζ (.inl z)).mono (fun _ _ u => show _ = _ from u.1) le_rfl, by
        have := toll_twice g (code (0, z)).size
        change (code (0, z)).size + toll g ((code (0, z)).size + 2) + long g (pair (num 0) _) + 10 + 20 ≤ _; rw [long_h]; simp only [twice]; omega⟩)
      (fun e op => (raised_ex (F := F) ζ (.inr (.g e op))).mono (fun _ _ u => show _ = _ from u.1) (by
        have := size_g e op; have := long_le (g := g) (pair (num 1) (code (1, e, op)))
        change 2 + (code (1, e, op)).size + 1 + toll g (2 + (code (1, e, op)).size + 1 + 2) + long g (pair (num 1) (code (1, e, op))) + 10 ≤ _
        rw [toll_short (by omega)]; omega)) (by omega)
      (fun z hz => (signOr_ex hL hρ' hζ i hs.2.2.1 z hz).mono (fun _ _ => id) (by omega)) (by omega) le_rfl) y hy hf.1 hf.2).mono (fun _ _ u => ⟨u.1, u.2, trivial⟩) le_rfl,
    fun f s t hs => (Nilas.ex_pure (evAfter (c' := .fst) (k := 1) ((vouched_made i).spec lib f) rfl)).mono (fun _ _ u => ⟨u.1, by have := u.2; omega⟩) (by omega),
    fun _ _ _ => trivial⟩, 2 ^ 41, by omega, move_fits' g W _, fun f m o u u' => ?_⟩, fun A => ?_⟩⟩
  · unfold M signsCode
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · have := Nat.mul_le_mul_right (2 ^ 31 + 2 ^ 9 * o + 2 ^ 4 * toll g (o + 2 ^ 19)) (Nat.one_le_pow 2 (m + 1) m.succ_pos); beta_reduce; omega
  · choose B e e' using euf_held g A i
    exact (congrArg _ (funext e)).trans ((euf_aside B).trans (congrArg _ (funext e')))
theorem eufProgram (h : EufCert F) : EufProgram F := fun i => by
  obtain ⟨M, sM, e, h⟩ := h i
  have e : M.ans = eufAns := e
  refine ⟨M, sM, fun g x A hA => ?_⟩
  obtain ⟨P, h, law⟩ := h g x.w
  have C (ζ : ℕ → ℕ) (hζ : Monotone ζ) := let ⟨_, _, _, C, B⟩ := h ζ hζ (2 ^ 17) le_rfl wide_min
    runs_of (ok := fun s => Quickly F (Signs F.G) g (library g (signed g ζ)) M s ∧ Passes g (library g (signed g ζ)) M (.node (.known (num 0))) s) (D := 0) C B
      (fun _ _ _ => le_rfl) (fun s t _ q _ => ⟨q, passes_euf e t⟩) hA
  refine ⟨fun ζ hζ => ⟨(C ζ hζ).1, pointwise_marked _ _ (m := leftCall) (e ▸ Plain.mono (show Cost.Plain leftCall eufAns _ by unfold eufAns route; infer_instance) (by decide))
    (e ▸ show eufAns.simple by decide) fun y h => ?_⟩, (law A).trans_le ?_⟩
  · cases y; exacts [rfl, absurd (of_decide_eq_true h) (by simp [code, Val.fst])]
  exact Nilas.euf_close (Identity F) _ (d := inferInstanceAs (Data ((Bytes ⊕ Side F.G) ⊕ Bytes))) (d' := (inferInstance : ∀ y, Data (Signs F.G y))) (ρ := 2 ^ 17)
    (fun y r => by
      rcases y with y | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
      exacts [(out_size r).le.trans (by decide), (Nilas.dig_size r).trans (by decide), (cover_size r).trans (by decide),
        by have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega])
    (fun sk m => _root_.Nilas.Plan.lmono (Gyre.sign_short _ F.L sk.1 sk.2 m) fun _ u => le_trans u (by decide))
    fun pk => (C 0 fun _ _ _ => le_rfl).2 pk (size_instance pk)
end Cost.Range
