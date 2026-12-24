import Cost.Proof.EachMore
import Rime.Counted.Proof.Lattice.Draw
import Rime.Counted.Proof.Lattice.Vals
import Rime.Counted.Proof.Library.Programs.KeyUse
open Common Cost Rime.Counted.Library.Programs.Key Rime.Counted.Steering
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len hashAt light len_sized)
open Rime.Core (values chals points pickAt)
open Rime.Constants (wide centre)
variable {E : Library} {δ : ENNReal} {v a : Val} {c c' : Code} {b m m' n B f g : ℕ} {x : Caps} {φ : Fees} {how : Write}

abbrev Scene (x : Caps) := Mat × Vec 6 Fq × Vec 6 Fq × Dig × Wrap 1 × Vec 6 Fq × Fin 5 × Pair
abbrev mats : _root_.Cost.Rep Mat := twoWays exact hatted
abbrev scene : _root_.Cost.Rep (Scene x) :=
  both mats (both exact (both exact (both exact (both exact (both exact (both exact (pairOf 24)))))))
def tryOf (y : Scene x) : Try (.cells x.ρ.t) :=
  ⟨y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.2.1 + 1, x.ρ.V, x.ρ.L, Core.rowM x.ρ, y.2.2.2.2.2.2.2, 0, y.2.2.2.2.2.1⟩
abbrev Raw := (Vec 6 Fq × Option Pick × Option Pair) × Puts × Option (Fin 8)
abbrev raw (r : _root_.Cost.Rep Cover) : _root_.Cost.Rep Raw := both (both exact (both (maybe (coded Fine)) (maybe (pairs 40)))) (both (puts r) (maybe (sized 5)))
def closed (how : Write) (r : Raw) : Core.Kept := ⟨r.1.1, r.2.1.2.2, r.1.2.1, r.1.2.2, store how r.2.1 r.2.2⟩
abbrev Found := Cells × (Fin 8 → Bytes) × ((Fin 8 → Out) × Cover) × (Fin 8 → Challenge)
abbrev found (r : _root_.Cost.Rep Cover) : _root_.Cost.Rep Found := both In.cellsAt (both (table (len 832)) (both (both (table out256) r) (table light)))
def steered (how : Write) (y : Scene x) (w : Vec 6 Fq) (J : Option (Fin 8 × Out)) (s : Cover) : P Found :=
  pure (spot x y.1 y.2.2.2.2.1 w) >>= fun C => pure (points y.2.2.2.1 C) >>= fun ys =>
  values none how ys J s >>= fun r => chals none r.1 >>= fun cs => pure (C, ys, r, cs)
def verdict (y : Scene x) (z : Fin 8 × Pair × Vec 6 Fq × Found) : Cover ⊕ Option Raw :=
  if choose x.ρ.hidden y.2.2.1 z.2.2.2.1 z.2.2.2.2.2.2 = some z.1 then .inr (some ((z.2.2.1,
    some (pickAt y.2.2.2.1 z.2.2.2.1 z.2.2.2.2.2.1.1 z.2.2.2.2.2.2 z.1), some z.2.1), (z.2.2.2.2.2.1.2, z.2.2.2.2.1, z.2.2.2.2.2.1.1), some z.1))
  else .inl z.2.2.2.2.2.1.2
def turn (how : Write) (y : Scene x) (s : Cover) : P (Cover ⊕ Option Raw) :=
  sample (unif (Fin 8 × Out)) >>= fun J => (sampleInBall <$> Core.base none (take 48 J.2)) >>= fun k =>
  sample (Constants.wide (y.2.2.2.2.2.2.1 + 1) x.ρ.V (centre x.ρ.L k y.2.2.2.2.2.2.2)) >>= fun Z => pure (aim y.1 y.2.1 y.2.2.2.2.2.1 k Z) >>= fun w =>
  steered how y w (some J) s >>= fun z => pure (verdict y (J.1, Z, w, z))
theorem assoc {α β γ : Type} (p : P α) (k : α → P β) (k' : β → P γ) : p >>= k >>= k' = p >>= fun a => k a >>= k' := bind_bind ..
theorem map_eq {α β : Type} (e : α → β) (p : P α) : e <$> p = p >>= fun a => pure (e a) := rfl
theorem pure_then {α β : Type} (a : α) (k : α → P β) : pure a >>= k = k a := rfl
theorem map_rounds {σ β γ : Type} (e : β → γ) (step : σ → P (σ ⊕ β)) (last n s) : e <$> _root_.Cost.rounds step last (n + 1) s =
    step s >>= Sum.elim (fun s => e <$> _root_.Cost.rounds step last n s) fun b => pure (e b) :=
  (bind_bind ..).trans (congrArg _ (funext fun | .inl _ => rfl | .inr _ => rfl))
theorem again_eq (y : Scene x) : ∀ n s, Core.again (frame x) y.1 none y.2.1 y.2.2.1 (tryOf y) how n s =
    Option.map (closed how) <$> _root_.Cost.rounds (turn how y) (fun _ => none) n s
  | 0, _ => rfl
  | n + 1, s => by
    have e (k Z) : Common.image y.1 Z - (tryOf y).target (frame x) y.2.1 k = aim y.1 y.2.1 y.2.2.2.2.2.1 k Z := by
      simp only [Try.target, tryOf, add_zero, aim]
    simp only [Core.again, e]
    rw [map_rounds]
    simp only [turn, steered, map_eq, assoc, pure_then]
    refine bind_congr fun J => bind_congr fun o => bind_congr fun Z => bind_congr fun r => bind_congr fun cs => ?_
    unfold verdict
    change (if choose x.ρ.hidden y.2.2.1 (spot x y.1 y.2.2.2.2.1 _) cs = some J.1 then _ else _) = _
    split_ifs
    · change pure (some (Core.Kept.mk _ _ _ _ _)) = pure (some (Core.Kept.mk _ _ _ _ (Cover.put _ _ _ _)))
      simp only [Option.some.injEq, eq_comm (a := J.1)]; rfl
    · exact again_eq y n _
def opened (y : Scene x) (z : Found) : Option Pick := (choose x.ρ.hidden y.2.2.1 z.1 z.2.2.2).map (pickAt y.2.2.2.1 z.1 z.2.2.1.1 z.2.2.2)
def opening (how : Write) (y : Scene x) (s : Cover) : P Raw := sample (unif (Vec 6 Fq)) >>= fun w => steered how y w none s >>= fun z =>
  pure ((w, opened y z, none), (z.2.2.1.2, z.2.1, z.2.2.1.1), none)
def attempt (how : Write) (y : Scene x) (ok : Bool) (s : Cover) : P (Option Raw) := opening how y s >>= fun r =>
  if r.1.2.1.isSome ∧ ok then _root_.Cost.rounds (turn how y) (fun _ => none) x.tries r.2.1.1 else pure (some r)
theorem attempt_eq (y : Scene x) (ok s) : Core.attempt (frame x) y.1 none y.2.1 y.2.2.1 (tryOf y) (.loop how) ok s =
    Option.map (closed how) <$> attempt how y ok s := by
  unfold Core.attempt attempt opening steered
  simp only [map_eq, assoc, pure_then]
  refine bind_congr fun w => bind_congr fun r => bind_congr fun cs => ?_
  change (match opened y (spot x y.1 y.2.2.2.2.1 w, points y.2.2.2.1 (spot x y.1 y.2.2.2.2.1 w), r, cs), ok, Core.Mode.loop how with
    | some p, true, .plain => _ | some _, true, .loop how => _ | _, _, _ => pure (some (Core.Kept.mk _ _ (opened y (spot x y.1 y.2.2.2.2.1 w, points y.2.2.2.1 (spot x y.1 y.2.2.2.2.1 w), r, cs)) _ _))) = _
  have e : ∀ j : Fin 8, (how = .kept ∨ none = some j) = (how = .kept) := by simp
  generalize opened y (spot x y.1 y.2.2.2.2.1 w, points y.2.2.2.1 (spot x y.1 y.2.2.2.2.1 w), r, cs) = p
  cases p <;> cases ok <;> simp only [Option.isSome, Bool.false_eq_true, and_false, false_and, and_self, if_false, if_true, pure_then,
    Option.map_some, closed, store, e]
  exacts [rfl, rfl, rfl, again_eq y _ _]

variable (x) in
theorem verdict_made : Made 3400 fun c => ∀ E φ [Lends E x φ] (r : _root_.Cost.Rep Cover) y z u w, scene y u →
    both (sized 5) (both (pairs 40) (both exact (found r))) z w → Ev E (pair u w) (verdict (x := x) y z) (either r (maybe (raw r))) c pickSteps :=
  ⟨_, fun E φ L r y z u w h h' => by
    have : Has _ y u := ⟨h⟩; have : Has _ z w := ⟨h'⟩; have := hidden_lt L
    exact Ev.le (Ev.into (by unfold verdict; infer_instance)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem wds : wd 8 = 5 ∧ wd 256 = 10 ∧ wd (6 * 256) = 12 ∧ Nat.size (6 * 256) = 11 ∧ wd Common.q = 24 ∧ wd 6 = 4 := by decide +kernel
theorem nxt {Q α β : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {k : α → Prog Q R β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (h : _root_.Cost.Ex E δ J v p r c m)
    (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (k z.a) r' c' m') : _root_.Cost.Ex E δ J v (p >>= k) r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  Ex.bind (f := fun _ => r') (h := h) (h' := h') (e := ⟨rfl⟩)
theorem upTo' {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} (h : _root_.Cost.Ex E δ J v p r c m) (l : m ≤ m') :
    _root_.Cost.Ex E δ J v p r c m' := h.mono (fun _ _ => id) l
theorem from2 {Q α β γ : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R γ} {y : α} {z : β} {r r' s d} (h : Ev E v y r c m)
    (h' : Ev E v z r' c' m') (H : ∀ u w, r y u → r' z w → _root_.Cost.Ex E δ J (pair u w) p s d n) :
    _root_.Cost.Ex E δ J v p s (.comp d (.pair c c')) (m + m' + 1 + n + 1) := Ex.from (h.two h') fun _ ⟨u, w, e, q, q'⟩ => e ▸ H u w q q'
instance : _root_.Cost.Sub (sized (wd 8) : _root_.Cost.Rep (Fin 8)) (sized 5) := ⟨fun _ _ => sized_le (by decide +kernel)⟩
def steerSteps : ℕ := spotSteps + pointSteps + 8 * chalSteps + 412000
variable (x) in
theorem steered_made (how) : Made 13300 fun c => Used how → ∀ E φ [Lends E x φ] δ B f g a n
    (z : Scene x × Vec 6 Fq × Option (Fin 8 × Out) × Cover) w, n + 8 < 2 ^ 300 → both scene (both exact (both fixed (cov x how a n))) z w →
    _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) w (steered how z.1 z.2.1 z.2.2.1 z.2.2.2) (found (cov x how a n)) c
                  (steerSteps + 8 * f + 3088 * g + asked how f g) :=
  ⟨_, fun _ E φ L δ B f g a n z w l h => by
    have : Has _ z w := ⟨h⟩; have := Fact.mk l
    unfold steered
    refine upTo' (nxt (Ex.pure (h := evSpot (h := Ev.want))) fun C => nxt (Ex.pure (r := table (len 832)) (h := Ev.want)) fun ys =>
      nxt (exValues (x := x) (a := a) (n := n) (r := table (len 832)) (r' := fixed) (h := Ev.want)) fun r => nxt (exChals (h := Ev.want)) fun cs =>
      Ex.pure (h := Ev.want)) ?_
    unfold steerSteps pointSteps; omega, Sized.out.trans (by decide +kernel)⟩
def turnSteps : ℕ := wideSteps + chalSteps + aimSteps + steerSteps + pickSteps + 9000
variable (x) in
theorem turn_made (how) : Made 40700 fun c => Used how → ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] B f g a n y s u w, n + 8 < 2 ^ 300 →
    scene y u → cov x how a n s w → _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) (pair u w) (turn (x := x) how y s)
      (either (cov x how a n) (maybe (raw (cov x how a n)))) c (turnSteps + 2816 * φ.γ + 9 * f + 3474 * g + asked how f g) :=
  ⟨_, fun U E φ L δ _ B f g a n y s u w l h h' => by
    have : Has _ y u := ⟨h⟩; have : Has _ s w := ⟨h'⟩
    unfold turn
    refine upTo' (nxt (r := both (sized 5) out256) (Ex.into inferInstance) fun J => nxt (exChal (h := Ev.want)) fun k =>
      nxt (exWide (r := both exact (both light (pairOf 24))) (H := Ev.want)) fun Z => nxt (Ex.pure (h := evAim (h := Ev.want))) fun w =>
      nxt (Ex.from (x := (y, w.a, some J.a, s)) Ev.want fun t => (steered_made x how).spec U E φ δ B f g a n _ t l) fun z =>
      Ex.pure (h := Ev.via (t := (J.a.1, Z.a, w.a, z.a)) Ev.want Ev.want ((verdict_made x).spec E φ _ y _))) ?_
    unfold turnSteps; simp only [wds]; omega, Sized.out.trans (by decide +kernel)⟩
variable (x) in
theorem opening_made (how) : Made 16800 fun c => Used how → ∀ E φ [Lends E x φ] δ B f g a n y s u w, n + 8 < 2 ^ 300 →
    scene y u → cov x how a n s w → _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) (pair u w) (opening (x := x) how y s)
      (raw (cov x how a n)) c (steerSteps + pickSteps + 440000 + 8 * f + 3088 * g + asked how f g) :=
  ⟨_, fun U E φ L δ B f g a n y s u w l h h' => by
    have : Has _ y u := ⟨h⟩; have : Has _ s w := ⟨h'⟩; have := hidden_lt L
    unfold opening
    refine upTo' (nxt (r := exact) ((inferInstance : _root_.Cost.Ex E δ _ _ (sample (unif (Vec 6 Fq))) (table (sized _)) _ _).recode fun z =>
        (Ev.out' (ev_id z.ok) fun i => fq_size _).as fun _ p => p.1) fun w =>
      nxt (Ex.from (x := (y, w.a, none, s)) (Ev.into (r := both scene (both exact (both (maybe never) (cov x how a n)))) Ev.want) fun t =>
        (steered_made x how).spec U E φ δ B f g a n _ t l) fun z =>
      Ex.pure (h := Ev.into (by unfold opened; infer_instance))) ?_
    unfold pickSteps; simp only [wds]; omega, Sized.out.trans (by decide +kernel)⟩
def trySteps : ℕ := turnSteps + 350
variable (x) in
theorem attempt_made (how) : Made 58000 fun c => Used how → ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] B f g a n y (ok : Bool) s u u' w,
    n + 8 < 2 ^ 300 → scene y u → sized 2 ok u' → cov x how a n s w →
    _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) (pair (pair u u') w) (attempt (x := x) how y ok s) (maybe (raw (cov x how a n))) c
                  (x.tries * (trySteps + 2816 * φ.γ + 9 * f + 3474 * g + asked how f g) +
                    (steerSteps + pickSteps + 440400 + 8 * f + 3088 * g + asked how f g)) :=
  ⟨_, fun U E φ L δ _ B f g a n y ok s u u' w l h h₁ h' => by
    have : Has _ y u := ⟨h⟩; have : Has _ s w := ⟨h'⟩; have : Has _ ok u' := ⟨h₁⟩
    have t : x.tries < 2 ^ 256 := by have := L.caps; omega
    have := Nat.size_le.2 t
    unfold attempt
    refine upTo' (nxt (from2 Ev.want Ev.want fun p p' => (opening_made x how).spec U E φ δ B f g a n y s p p' l) fun r =>
      Ex.when (inferInstance : Ev E _ (r.a.1.2.1.isSome ∧ ok) _ _ _) (fun _ => Ex.rounds (S := cov x how a n) (ev_cst le_rfl t) Ev.want
        (fun z => from2 Ev.want Ev.want fun p p' => (turn_made x how).spec U E φ δ B f g a n y z.a p p' l) fun _ => evNone)
        (Ex.pure (h := Ev.want))) ?_
    have := Nat.mul_le_mul_left x.tries (show 1 + 2 + 2 + 2 + 2 + 1 + 1 + (turnSteps + 2816 * φ.γ + 9 * f + 3474 * g + asked how f g) + 1 +
      x.tries.size + 23 ≤ trySteps + 2816 * φ.γ + 9 * f + 3474 * g + asked how f g by unfold trySteps; omega)
    omega, Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Lattice
