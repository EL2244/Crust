import Common.LowBits.Statement
import Cost.Proof.Join
import MoulinMajority.Counted.Proof.Programs.BoxHash
/-! # Code that asks the stock signer for signatures and solves for the low part of the key -/
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Probe
open Classical Common Common.LowBits Cost Cost.Val
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Box (signature loadSig_made loadVec)
open scoped ENNReal

local instance : Data Row := ⟨fun r => code (r.c, r.u)⟩
abbrev Key := (Rho × Mat) × Vec 6 Fq
abbrev Signed := Two (fun _ : Bytes => Out) fun _ : Bytes => Option Sig
/-- The vector that a signature shows, from v = A z - c t and the hints. -/
def shows (x : Vec 6 Fq × Vec 6 Bool) : Vec 6 Fq := fun i => x.1 i - ((523776 * (useHint (x.2 i) (x.1 i)).val : ℕ) : Fq)
theorem code_row (A t s c) : code (Row.of A t s c) = code (c, centred (shows (A.app s.z - scale c t, s.h))) := by
  rw [show Row.of A t s c = ⟨c, centred (shows (A.app s.z - scale c t, s.h))⟩ from
    congrArg (Row.mk c) (congrArg centred (funext fun i => by simp only [shows, Nat.cast_mul, Nat.cast_ofNat]))]
  generalize centred _ = u; rfl
theorem row_made : Made (2 ^ 13) fun c => ∀ E b (x : (Mat × Vec 6 Fq) × Sig × (Fin 256 → ℤ)) w,
    Cost.both (Cost.both mat (vec 6)) (Cost.both (signature b) ball') x w → Ev E w (Row.of x.1.1 x.1.2 x.2.1 x.2.2) (sized (2 ^ 16 - 1)) c (2 ^ 34) :=
  ⟨_, fun E b x w p => by
    have : Has _ x w := ⟨p⟩
    have h := Ev.once (E := E) (v := w) (x := (x.1.1.app x.2.1.z - scale x.2.2 x.1.2, x.2.1.h)) (f := fun y => centred (shows y))
      (r' := table (sized 26)) inferInstance fun _ => by unfold shows; infer_instance
    have g : Ev E w x.2.2 ball' _ _ := inferInstance
    exact ((codePair (h := g.written) (h' := h.written)).as fun _ t => ⟨t.1.trans (code_row ..).symm, t.2.trans (by decide +kernel)⟩).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-- The port takes codes of at most B bits, at the fee f for a call of H and ζ for a request for a signature. -/
structure Serves (J : Port (Bytes ⊕ Bytes) Signed) (B f ζ : ℕ) : Prop where
  call : ∀ x, (code x).size ≤ B → J.call x (.inl (code x))
  hash : ∀ y, J.fee (.inl y) ≤ f ∧ ∀ o w, J.reply (.inl y) o w → sized (α := Out) (2 ^ 14) o w
  sign : ∀ m, J.fee (.inr m) ≤ ζ ∧ ∀ o w, J.reply (.inr m) o w → sized (α := Option Sig) (2 ^ 16) o w
section
variable {J : Port (Bytes ⊕ Bytes) Signed} {B f ζ b n : ℕ} {E : Library} {δ : ℝ≥0∞} {v : Val} {c : Code} (H : Serves J B f ζ) {y : Bytes}
include H
theorem Serves.ask {x} (h : Ev E v x (sized b) c n) (e : b ≤ B) : Ex E δ J v (Common.call x) (J.reply x) (.comp .ask c) (n + b + J.fee x + 1) :=
  Ex.call (r := sized b) (a := ⟨fun w g => ⟨g.1 ▸ H.call x (g.1 ▸ g.2.trans e), g.2, le_rfl⟩⟩)
theorem Serves.hashes (h : Ev E v y (sized b) c n) (e : b + 3 ≤ B) :
    Ex E δ J v (Common.call (.inl y)) (sized (α := Out) (2 ^ 14)) (.comp .ask (.pair (.num 0) c)) (n + b + f + 7) :=
  (H.ask (codeInl (h := h)) e).mono (H.hash y).2 (by have := (H.hash y).1; omega)
theorem Serves.signs (h : Ev E v y (sized b) c n) (e : b + 3 ≤ B) :
    Ex E δ J v (Common.call (.inr y)) (maybe (sized (α := Sig) (2 ^ 16))) (.comp .ask (.pair (.num 1) c)) (n + b + ζ + 7) :=
  (H.ask (codeInr (h := h)) e).mono (fun o w g => Sub.out _ _ ((H.sign y).2 o w g)) (by have := (H.sign y).1; omega)
end
theorem read_made : Made (2 ^ 14) fun c => ∀ (E : Library) δ J B f ζ, Serves J B f ζ → 2 ^ 17 ≤ B → ∀ (k : Key) (s : Sig) w u,
    Cost.both mat (vec 6) (k.1.2, k.2) w → sized (2 ^ 16) s u → Ex E δ J (pair w u) (call (R := Signed) (.inl s.ct) >>= fun o : Out =>
      pure (some (Row.of k.1.2 k.2 s (sampleInBall o)))) (maybe (sized (2 ^ 16 - 1))) c (2 ^ 34 + 2 ^ 22 + f) := by
  apply Exists.intro
  refine ⟨fun E δ J B f ζ H e k s w u p g => ?_, ?_⟩
  · have r (o : Out) := row_made.spec E (2 ^ 16) ((k.1.2, k.2), s, sampleInBall o)
    dsimp only at r
    have R (o : Out) (z : Val) (g' : sized (2 ^ 14) o z) : Ev E (pair (pair w u) z) (Row.of k.1.2 k.2 s (sampleInBall o)) (sized (2 ^ 16 - 1)) _ _ :=
      ((ev_fst' (v := pair w u) p).inRound.two ((evAfter (c' := .comp .snd .fst) (loadSig_made.spec E _ s u g) rfl).two ((ev_snd g').comp
        fun z g => ball_tight'.spec E o z ⟨g.1, g.1 ▸ Small.out (α := Out) o⟩))).comp fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ =>
          r o _ (e ▸ e' ▸ ⟨g, g', g''⟩)
    have g₀ : sized (2 ^ 16) (s.ct, s.z, s.h) u := g
    have C : Ev E (pair w u) s.ct (sized (2 ^ 16)) (.comp .fst .snd) 3 := ⟨_, _, rfl, (Sub.out (r' := Cost.both _ (sized (2 ^ 16))) _ _ g₀).1, le_rfl⟩
    exact (Chain.Ex.next (H.hashes C (by omega)) fun o z g' => have := R o z g'; inferInstance).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem probe_made (pre : Bytes) (hp : pre.length ≤ 257) : Made (2 ^ 15) fun c => ∀ (E : Library) [Flips E] δ J B f ζ, Serves J B f ζ → 2 ^ 17 ≤ B →
    ∀ (k : Key) w, Cost.both mat (vec 6) (k.1.2, k.2) w → Ex E δ J w (probe .rom pre k) (maybe (sized (2 ^ 16 - 1))) c (2 ^ 35 + f + ζ) := by
  apply Exists.intro
  refine ⟨fun E _ δ J B f ζ H e k w p => ?_, ?_⟩
  · have (v : Val) : Ev E v pre _ _ _ := ev_word pre hp
    have m : Ex E δ J w (sample (message pre)) _ _ _ := (inferInstance : Ex E δ J w (sample ((fun m => pre ++ List.ofFn m) <$> unif Dig)) _ _ _)
    have h := Chain.Ex.next (k := fun m => call (R := Signed) (.inr m) >>= fun a : Option Sig => a.elim (pure none) fun s =>
        call (R := Signed) (.inl s.ct) >>= fun o : Out => pure (some (Row.of k.1.2 k.2 s (sampleInBall o)))) m fun a u g =>
      Chain.Ex.next (H.signs (ev_snd g) (by omega)) fun o t g' => Ex.elim (e := ⟨rfl⟩) (j := ⟨fun _ _ => id, fun _ _ => id⟩) (h := ev_snd g')
        (h' := Chain.Ex.done evNone) (h'' := fun s => (read_made.spec E δ J B f ζ H e k s.a w s.w p s.ok).after
          (c' := .pair (.comp .fst (.comp .fst .fst)) .snd) rfl)
    refine h.mono (fun _ _ => id) ?_
    clear h; simp only [wd_eq, size_log']; norm_num; omega
  · exact Sized.out.trans (by simp only [size_log']; norm_num; omega)
/-- The library lends the solver, at κ steps for each bit of its input. -/
def Solves (S : Solver) (E : Library) (κ : ℕ) : Prop := ∀ l : List Row,
  Ev E (code l) (modq (S.solve l)) (fun y w => w = code y) (.box 9) (κ * (code l).size + 1)
theorem solve_made (N : ℕ) (hN : N = 2 ^ 38) : Made (2 ^ 11) fun c => ∀ E S κ, Solves S E κ → ∀ (t : Vec 6 Fq) (rows : Fin N → Option Row) u w,
    vec 6 t u → table (maybe (sized (2 ^ 16 - 1))) rows w →
    Ev E (pair u w) (t + modq (S.solve (List.ofFn rows).reduceOption)) (fun y w => w = code y) c (2 ^ 49 + 2 ^ 55 * κ) := by
  have : Fixed N := ⟨⟩
  apply Exists.intro
  refine ⟨fun E S κ H t rows u w p g => ?_, ?_⟩
  · have L : Ev E (pair u w) (List.ofFn rows) (many _ N) _ _ := (ev_snd g).unload.as fun _ g => many_spine g le_rfl
    have F : Ev E (pair u w) ((List.ofFn rows).filterMap fun x => x) (many (sized _) N) _ _ := inferInstance
    have X : Ev E (pair u w) (modq (S.solve (List.ofFn rows).reduceOption)) (sized (2 ^ 16)) _ _ :=
      F.coded.comp (c' := .box 9) (m' := κ * (N * 2 ^ 16 + 1) + 1) fun _ ⟨e, g⟩ => by
        subst e
        exact (H _).mono (fun _ e => ⟨e, e ▸ (Small.out _).trans (by decide +kernel)⟩) (Nat.succ_le_succ (Nat.mul_le_mul_left κ g))
    have Y : Ev E (pair u w) _ (vec 6) _ _ := loadVec X
    have T := ev_fst' (E := E) (v := pair u w) p
    have Z : Ev E (pair u w) (t + modq (S.solve (List.ofFn rows).reduceOption)) (vec 6) _ _ := inferInstance
    refine Z.store.le ?_
    clear L F X Y Z; subst hN; simp only [wd_eq, Nat.size_pow]; simp only [size_log']; norm_num; omega
  · exact Sized.out.trans (by subst hN; decide +kernel)
theorem first_made (pre : Bytes) (hp : pre.length ≤ 257) (N : ℕ) (hN : N = 2 ^ 38) : Made (2 ^ 16) fun c => ∀ (E : Library) [Flips E] δ J B f ζ S κ,
    Serves J B f ζ → 2 ^ 17 ≤ B → Solves S E κ → ∀ i : Key, Ex E δ J (code i)
      ((fun rows => ((i.1, i.2 + modq (S.solve (List.ofFn rows).reduceOption)), ())) <$> each N fun _ => probe .rom pre i)
      (fun y w => w.fst = code y.1) c (2 ^ 38 * (2 ^ 36 + f + ζ) + 2 ^ 55 * κ) := by
  have : Fixed N := ⟨⟩
  apply Exists.intro
  refine ⟨fun E _ δ J B f ζ S κ H e hS i => ?_, ?_⟩
  · have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have A : Ev E (code i) i.1.2 _ (.comp .snd .fst) 3 := ⟨_, _, rfl, listed_code (listed_code (listed_code one)) i.1.2, le_rfl⟩
    have A' := A.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance
    have T := (show Ev E (code i) i.2 _ .snd 1 from ⟨_, _, rfl, listed_code one i.2, le_rfl⟩).load fun _ => inferInstance
    have I : Ev E (code i) i.1 (fun y w => w = code y) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have h := Ex.from (J := J) (δ := δ) (I.two (A'.two T)) fun _ ⟨_, _, e₀, g₀, u, w, e₁, g₁, g₂⟩ => e₀ ▸ e₁ ▸ g₀ ▸
      Ex.map (f := fun rows => ((i.1, i.2 + modq (S.solve (List.ofFn rows).reduceOption)), ())) (s := fun _ y w => w.fst = code y.1) (e := ⟨rfl⟩)
        (h := Ex.each (v := pair (code i.1) (pair u w)) (f := fun _ => probe .rom pre i) (N := N) (hk := ⟨evFixedUpto⟩) (e := ⟨rfl⟩) (h := fun j =>
          ((probe_made pre hp).spec E δ J B f ζ H e i (pair u w) ⟨g₁, g₂⟩).after (c' := .comp .snd .fst) rfl))
        (h' := fun z => ((((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E _ () (fun _ t => t = code i.1) (.comp .fst .fst) 3).two (evAfter
          (c' := .pair (.comp .snd (.comp .snd .fst)) .snd) ((solve_made N hN).spec E S κ hS i.2 z.a w z.w g₂ z.ok) rfl)).two (ev_num 0 1)).as
            fun _ ⟨_, _, e, ⟨_, _, e', g, g'⟩, _⟩ => by subst e e' g g'; rfl))
    refine h.mono (fun _ _ => id) ?_
    clear h A' T; subst hN; simp only [wd_eq, Nat.size_pow]; simp only [size_log']; norm_num; omega
  · exact Sized.out.trans (by subst hN; decide +kernel)
variable {Q Z α γ : Type} {R : Q → Type} {V : Z → Type}
/-- The part of a port that serves the calls that go below. -/
def lowPart (J : Port (Q ⊕ Z) (Two R V)) : Port Q R := ⟨fun x => J.call (.inl x), fun x => J.reply (.inl x), fun x => J.fee (.inl x)⟩
theorem sim_down {δ} {J : Port (Q ⊕ Z) (Two R V)} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m} (h : Sim δ (lowPart J) P p m) :
    Sim δ J P (p.via fun y => call (Sum.inl y)) m := by
  induction h with
  | ret h => exact .ret h
  | ask hc _ ih => exact .ask (x := Sum.inl _) hc ih
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
end MoulinMajority.Counted.Probe
