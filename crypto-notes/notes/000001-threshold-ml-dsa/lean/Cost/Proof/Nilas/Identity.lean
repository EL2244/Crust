import Cost.Proof.Nilas.Plan
import Cost.Proof.Gyre.Signer
import Cost.Proof.Stock.Top
/-! # The identity keys: key generation and signing -/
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
open Cost.Gyre (stockEnd stockEnd_made pairs ints sign_short)
variable {O : Oracles} {E : Library} {v : Val} {c c' : Code} {m : ℕ}

theorem ex_first {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R (Option α)} {r : Rep α} {n N k j : ℕ} (hn : Ev E v n (upto N) c' j)
    (h : Ex E 0 J v p (maybe r) c k) : Ex E 0 J v (firstSome p n) (maybe r)
      (roundsCode c' (.num 0) (.comp (.ite .id (.pair (.num 1) .id) (.pair (.num 0) (.num 0))) (.comp c .fst)) (.num 0))
      (N * (k + 12 + N.size + 23) + j + 16) := by
  have e : ∀ n, firstSome p n = rounds (fun _ : Unit => (fun e : Option α => e.elim (.inl ()) fun e => .inr (some e)) <$> p)
      (fun _ => none) n () := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [firstSome, rounds, ih, Law.map_bind]
      exact congrArg (Prog.bind p) (funext fun o => by cases o <;> rfl)
  rw [e]
  refine Ex.mono (Ex.rounds (S := any) (r' := maybe r) (a := 1) (b := 1) (last := fun _ => none) (n := k + 12) hn
    ⟨num 0, 1, rfl, trivial, le_rfl⟩ (fun z => ⟨?_⟩) fun z => ⟨num 0, 1, rfl, rfl, le_rfl⟩) (fun _ _ => id) (by omega)
  refine (h.after (c' := .fst) (v := pair v z.w) rfl).out.bind fun e y g ⟨h1, h2⟩ => ?_
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1 = num 0 then _ else _) _) _)
  cases e with
  | none => rw [if_pos (show y.1 = num 0 from h1)]; exact .ret ⟨⟨rfl, trivial⟩, by simp only [Nat.size_zero]; omega⟩
  | some e =>
    rw [if_neg (fun e => by have := h1.1; rw [e] at this; simp [Val.fst] at this)]
    exact .ret ⟨⟨rfl, h1⟩, by simp only [Nat.size_one]; omega⟩
theorem wide_made : Made 500 fun c => ∀ (O : Oracles) w, Ex O.library 0 O.port w (sample (boxInt 5 (-524287) 1048575)) (ints 5 26) c 1500000 :=
  ⟨_, fun O w => Ex.mono (r := table (sized _)) (by unfold boxInt; infer_instance) (fun _ _ z i => sized_le (by decide +kernel) (z i))
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) : Ex O.library 0 O.port v (sample (boxInt 5 (-524287) 1048575)) (ints 5 26) wide_made.code 1500000 := wide_made.spec O v
theorem challenge_made : Made 5100 fun c => ∀ (O : Oracles) mu w1 w, both (sized 514) w1vec (mu, w1) w →
    Ex O.library 0 O.port w (challengeOf O.hash mu w1) (both (sized 386) ball) c (5600000 + 2 * O.fix + 7100 * O.slope) := by
  apply Exists.intro
  refine ⟨fun O mu w1 w p => ?_, ?_⟩
  · exact (Ex.once (x := (mu, w1)) (fun y => challengeOf O.hash y.1 y.2) (ev_id p) fun y => by unfold challengeOf take; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {mu w1 s_} [g : Ev O.library v (mu, w1) s_ c m] [e_ : Sub s_ (both (sized 514) w1vec)] :
    Ex O.library 0 O.port v (challengeOf O.hash mu w1) (both (sized 386) ball) (.comp challenge_made.code c) (m + (5600000 + 2 * O.fix + 7100 * O.slope) + 1) :=
  Ex.from g fun w u => challenge_made.spec O mu w1 w (e_.out _ _ u)
def pass (O : Oracles) (A : Mat) (s : Pair) (t : Vec 6 Fq) (mu : Bytes) : Prog O.Q O.R (Option Sig) := do
  let y ← modq <$> sample (boxInt 5 (-524287) 1048575); let w ← pure (A.app y); let k ← challengeOf O.hash mu (highBits w)
  pure (stockEnd s t y w k.1 k.2)
theorem pass_eq (A s mu) : Stock.attempt O.hash 55 A s mu = pass O A s (Common.image A s) mu := by
  unfold Stock.attempt pass stockEnd Gyre.hintedBy Gyre.signed
  simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
theorem pass_made : Made 36500 fun c => ∀ (O : Oracles) A s t mu w, both mat (both (pairs 12) (both (vec 6) (sized 514))) (A, s, t, mu) w →
    Ex O.library 0 O.port w (pass O A s t mu) (maybe (sigOf 386)) c (686000000 + 2 * O.fix + 7100 * O.slope) := by
  apply Exists.intro
  refine ⟨fun O A s t mu w p => ?_, ?_⟩
  · exact (Ex.once (x := (A, s, t, mu)) (fun y => pass O y.1 y.2.1 y.2.2.1 y.2.2.2) (ev_id p) fun y => by unfold pass; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, q]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem plainDigest_made : Made 6000 fun c => ∀ (O : Oracles) (B : ℕ) (k : Instance) (msg : Bytes) w,
    both held (sized B) (k, msg) w → Ex O.library 0 O.port w (digest O.hash (.of k.1 k.2) msg) (sized 514) c
      (14000000 + 2 * O.fix + 16200 * O.slope + 8 * B + O.slope * B) := by
  apply Exists.intro
  refine ⟨fun O B k msg w p => ?_, ?_⟩
  · exact (Ex.once (x := (k, msg)) (fun z => digest O.hash (.of z.1.1 z.1.2) z.2) (ev_id p) fun z => by
      unfold digest take PK.of; infer_instance).mono (fun _ _ => id) (by norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem loadSecret (k : ℕ) : Made 300 fun c => ∀ E (s : Pair), Little k s → Ev E (code s) s (pairOf k) c 400000 :=
  ⟨_, fun E s h => by
    have a : Ev E (code s) s.1 (listed (sized k)) .fst 1 := ⟨_, _, rfl, ⟨_, code_listed _, fun i => ⟨rfl, h.1 i⟩⟩, le_rfl⟩
    have b : Ev E (code s) s.2 (listed (sized k)) .snd 1 := ⟨_, _, rfl, ⟨_, code_listed _, fun i => ⟨rfl, h.2 i⟩⟩, le_rfl⟩
    exact (Short.ev_both (a.load (r' := sized k) fun _ => inferInstance) (b.load (r' := sized k) fun _ => inferInstance)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The secret key with its image, from its code. -/
theorem secret_made : Made 7000 fun c => ∀ E (k : (Rho × Mat) × Pair), Little 12 k.2 →
    Ev E (code k) ((k.1, Common.image k.1.2 k.2), k.2) (both held (pairOf 12)) c 440000000 :=
  ⟨_, fun E k h => by
    have a : Ev E (code k) k.1.1 bytes32 (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Small.out (α := Fin 32 → Fin 256) _⟩, le_rfl⟩
    have b := evAfter (v := code k) (c' := .comp .snd .fst) (loadMat.spec E k.1.2) rfl
    have d := evAfter (v := code k) (c' := .snd) ((loadSecret 12).spec E k.2 h) rfl
    exact ((Short.ev_both b d).keep fun u p => Short.ev_both (Short.ev_both (Short.ev_both (Short.ev_up a)
      (⟨_, _, rfl, p.1, le_rfl⟩ : Ev E (pair (code k) u) k.1.2 mat (.comp .fst .snd) 3))
      (evAfter (v := pair (code k) u) (c' := .pair (.comp .fst .snd) (.comp .snd .snd)) ((Short.image_wide 12).spec E _ _ u.fst u.snd p.1 p.2) rfl))
      (⟨_, _, rfl, p.2, le_rfl⟩ : Ev E (pair (code k) u) k.2 (pairOf 12) (.comp .snd .snd) 3)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sigOut_made : Made 600 fun c => ∀ E (o : Option Sig) w, maybe (sigOf 386) o w → Ev E w o asCode c 400000 :=
  ⟨_, fun E o w p => Ev.le (Ev.caseOption (r' := asCode) id (ev_id p) (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E w (none : Option Sig) asCode (.num 0) 1) fun z => by
    have a : Ev E (pair w z.w) z.a.ct (sized 386) (.comp .fst .snd) 3 := ⟨_, _, rfl, z.ok.1, le_rfl⟩
    have b := (⟨_, _, rfl, z.ok.2.1, le_rfl⟩ : Ev E (pair w z.w) z.a.z (vec 5) (.comp .fst (.comp .snd .snd)) 5).store (N := 5 * 256)
    have d := (⟨_, _, rfl, z.ok.2.2, le_rfl⟩ : Ev E (pair w z.w) z.a.h (table (sized 2)) (.comp .snd (.comp .snd .snd)) 5).store (N := 6 * 256)
    exact ((ev_num 1 2).two (a.two (b.two d))).as fun _ ⟨_, _, e, p, _, _, e', a, _, _, e'', b, b'⟩ => by
      subst e e' e'' b b'; rw [p.1, a.1]; rfl) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem toll_ge (O : Oracles) (h : O.ρ = 2 ^ 16) (n : ℕ) : O.fix + O.slope * n ≤ toll O.g (n + 1088) + n := by
  have := O.slope_le n
  simp only [toll, Oracles.toll, prices, Oracles.fix, h] at *
  rw [show (n + 1088) / 1088 = n / 1088 + 1 by omega]; simp only [Nat.mul_add] at *; omega
theorem signCode : SignCode := fun L hL => by
  have s : L.size ≤ 16 := Nat.size_le.2 hL
  have : Sized (.num L) 17 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun O h k msg hk => ?_, ?_⟩
  · let v := pair (code k) (code msg)
    have a := evAfter (v := v) (c' := .fst) (secret_made.spec O.library k hk) rfl
    have one : Ex O.library 0 O.port v (Stock.sign O.hash 55 L k.1 k.2 msg) asCode _ _ :=
      Ex.from (Short.ev_both a (ev_snd (r := sized (code msg).size) ⟨rfl, le_rfl⟩)) fun z zk =>
        Short.ex_bind ((plainDigest_made.spec O _ (k.1, Common.image k.1.2 k.2) msg (pair z.fst.fst z.snd) ⟨zk.1.1, zk.2⟩).after
          (c' := .pair (.comp .fst .fst) .snd) (k := 5) rfl) fun mu => by
          rw [pass_eq]
          have p := ex_first (Gyre.ev_upto _ _ L) ((pass_made.spec O k.1.2 k.2 _ mu.a (pair z.fst.fst.fst.snd (pair z.fst.snd (pair z.fst.fst.snd mu.w)))
            ⟨zk.1.1.1.2, zk.1.2, zk.1.1.2, mu.ok⟩).after (v := pair z mu.w) (c' := .pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))
              (.pair (.comp .snd (.comp .fst .fst)) (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) .snd))) (k := 25) rfl)
          have p' := Ex.mapBy (f := id) p fun y => evAfter (c' := .snd) (sigOut_made.spec _ y.a y.w y.ok) rfl
          rwa [id_map] at p'
    have t1 := toll_ge O h 7100; have t2 := toll_ge O h (code msg).size; have t3 := toll_ge O h 15200
    have m1 : toll O.g (7100 + 1088) ≤ toll O.g (2 ^ 13) := Nat.mul_le_mul_left _ (by omega)
    have m2 : toll O.g (15200 + 1088) ≤ toll O.g (2 ^ 14) := Nat.mul_le_mul_left _ (by omega)
    have m3 : toll O.g ((code msg).size + 1088) ≤ toll O.g ((code msg).size + 2 ^ 10) + O.g := by
      simp only [toll, Oracles.toll, prices, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have f : O.fix ≤ toll O.g (2 ^ 13) := by simp only [toll, Oracles.toll, prices, Oracles.fix, h]; exact Nat.mul_le_mul_left _ (by omega)
    have f' : 2 * O.g + 1000 * O.slope ≤ toll O.g (2 ^ 14) + 1000 := by
      have := O.slope_le 1000; simp only [toll, Oracles.toll, prices] at *; omega
    have := Nat.mul_le_mul_left L (show 686000000 + 2 * O.fix + 7100 * O.slope + 25 + 1 + 12 + L.size + 23 ≤ 2 ^ 30 + 2 * toll O.g (2 ^ 13) by omega)
    exact (ex_lib O).1 ⟨(one.out.leaves (sign_short O.hash L k.1 k.2 msg)).mono fun a y g u => ⟨⟨u.1.1, u.1.1 ▸ u.2⟩, le_trans u.1.2 (by unfold signFee; omega)⟩⟩
  · exact Sized.out.trans (by decide +kernel)
/-- A pair of identity keys, as its code. -/
theorem keygen_made : Made 9000 fun c => ∀ L (Q : Type) (R : Q → Type) (J : Port Q R) (g : Bytes → Prog Q R Out) v,
    Ex lib 0 J v ((stock L).keygen.via g) keyPair c (2 ^ 29) := by
  apply Exists.intro
  refine ⟨fun L Q R J g v => ?_, ?_⟩
  · have e : (stock L).keygen.via g = sample (unif (Rho × Mat)) >>= fun a => (fun s => ((a, shown false (Common.image a.2 s)), a, s)) <$> sample Stock.key := rfl
    rw [e]
    have k (w) : Ex lib 0 J w (sample Stock.key) (pairOf 12) _ 2000000 := Ex.mono (r := both (table (sized _)) (table (sized _)))
      (by unfold Stock.key boxInt; infer_instance)
      (fun _ _ u => ⟨fun i => sized_le (by decide +kernel) (u.1 i), fun i => sized_le (by decide +kernel) (u.2 i)⟩) (by decide +kernel)
    exact (Ex.bind (f := fun _ => keyPair) (h := (inferInstance : Ex lib 0 J v (sample (unif (Rho × Mat))) (both (sized _) mat) _ _))
      (h' := fun a => Ex.mapBy (k _) fun s => by
      have m : Ev lib (pair (pair v a.w) s.w) a.a.2 mat (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, a.ok.2, le_rfl⟩
      have ρ : Ev lib (pair (pair v a.w) s.w) a.a.1 (sized 258) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, ⟨a.ok.1.1, a.ok.1.1 ▸ Small.out _⟩, le_rfl⟩
      have t := m.via (ev_snd s.ok) ((Short.image_wide 12).spec _ _ _)
      have t' := Ev.store (N := 6 * 256)
        ((t.comp (high_made.spec _ _)).comp (raised_made.spec _ _))
      have A : Ev lib _ a.a.2 (sized _) _ _ := m.encoded
      have s₁ := (⟨_, _, rfl, s.ok.1, le_rfl⟩ : Ev lib (pair (pair v a.w) s.w) s.a.1 (table (sized 12)) (.comp .fst .snd) 3).store (N := 5 * 256)
      have s₂ := (⟨_, _, rfl, s.ok.2, le_rfl⟩ : Ev lib (pair (pair v a.w) s.w) s.a.2 (table (sized 12)) (.comp .snd .snd) 3).store (N := 6 * 256)
      exact ((ρ.two A).keep fun u ⟨_, _, e, p, p'⟩ => (((ev_snd (r := fun _ w => w = u) (x := ()) rfl).two (Short.ev_up t')).two
        ((ev_snd (r := fun _ w => w = u) (x := ()) rfl).two ((Short.ev_up s₁).two (Short.ev_up s₂)))).as
        fun _ ⟨_, _, e₁, ⟨_, _, e₂, x₁, x₂⟩, _, _, e₃, x₃, _, _, e₄, x₄, x₅⟩ => by
          subst e₁ e₂ e₃ e₄ x₁ x₂ x₃ x₄ x₅ e
          exact ⟨by rw [p.1, p'.1]; rfl, fun i => (s.ok.1 i).1 ▸ (s.ok.1 i).2, fun i => (s.ok.2 i).1 ▸ (s.ok.2 i).2⟩))).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
