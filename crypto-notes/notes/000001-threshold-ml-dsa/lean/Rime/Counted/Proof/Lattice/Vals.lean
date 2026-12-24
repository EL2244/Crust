import Cost.Proof.EachHost
import Rime.Counted.Proof.Lattice.Put
open Common Cost Rime.Counted.Steering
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
variable {E : Library} {δ : ENNReal} {v a : Val} {c c' : Code} {b m m' n B f g : ℕ} {x : Caps} {φ : Fees} {how : Write}

class Used (how : Write) : Prop where out : how ≠ .all
instance : Used .kept := ⟨nofun⟩
instance : Used .called := ⟨nofun⟩
def saved : Write → ℕ | .called => 1 | _ => 0
def writes : Write → ℕ | .called => 2 | _ => 8
def asked (how : Write) (f g : ℕ) : ℕ := match how with | .called => 8 * f + 53264 * g | _ => 0
abbrev cov (x : Caps) (how : Write) := cover x (saved how)
abbrev fixed : _root_.Cost.Rep (Option (Fin 8 × Out)) := maybe (both (sized 5) out256)
def fix (J : Option (Fin 8 × Out)) (o : Fin 8 → Out) : Fin 8 → Out := J.elim o fun J => update o J.1 J.2
theorem fix_made : Made 60 fun c => ∀ E (z : Option (Fin 8 × Out) × (Fin 8 → Out)) w, both fixed (table out256) z w →
    Ev E w (fix z.1 z.2) (table out256) c 60 :=
  ⟨_, fun E z w h => by
    have : Has _ z w := ⟨h⟩
    exact (Ev.caseOption (fun J => fix J z.2) inferInstance (ev_snd' h.2) fun y =>
      (inferInstance : Ev E _ (update z.2 y.a.1 y.a.2) (table out256) _ _)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evFix {J o r} [h : Ev E v (J, o) r c m] [s : _root_.Cost.Sub r (both fixed (table out256))] :
    Ev E v (fix J o) (table out256) (.comp fix_made.code c) (m + 60 + 1) := h.useAs s (fix_made.spec E (J, o))
theorem _root_.Cost.Ev.inRound' {α : Type} {e : α} {r : _root_.Cost.Rep α} {u : Val} (h : Ev E u e r c m) : Ev E (pair v u) e r (.comp c .snd) (1 + m + 1) :=
  (ev_snd (r := fun _ w => w = u) (x := ()) rfl).comp fun _ e => e ▸ h
theorem place_made : Made 30 fun c => ∀ E (J : Option (Fin 8 × Out)) w, fixed J w → Ev E w (J.map (·.1)) (sized 8) c 30 :=
  ⟨_, fun E J w h => (Ev.caseOption (fun J : Option (Fin 8 × Out) => J.map (·.1)) (ev_id h) (r' := sized 8)
    (c' := .num 0) (m' := 1) ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ fun y =>
      ((ev_fst (v := y.w) y.ok.1).tag 1 (r' := sized 8) (y := some y.a.1) fun u p => ⟨congrArg _ p.1, size_tag le_rfl p.2⟩).inRound' ).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evClear {s ys J r} [l : Fact (n + 8 < 2 ^ 300)] [h : Ev E v (s, ys, J) (both (cover x 1 a n) r) c m]
    [t : _root_.Cost.Sub r (both (table (len 832)) (sized 8))] : Ev E v (Cover.put s ys (fun _ => none) (Off J)) (cover x 1 a n) (.comp clear_made.code c)
    (m + 340000 + 1) := h.comp fun w p => clear_made.spec E x a n (s, ys, J) w (by have := l.out; omega) ⟨p.1, t.out _ _ p.2⟩
instance evOff {J j} [h : Ev E v (¬ J = some j) (sized b) c m] : Ev E v (Off J j) (sized b) c m := h
def zero : Out := 0
instance : Ev E v zero out256 (word (List.replicate 256 0)) 2050 := (inferInstance : Ev E v (0 : Out) _ _ _)
theorem values_kept (ys J s) : values none .kept ys J s = (fun o => (fix J o, s)) <$> sample (unif _) := rfl
theorem values_called (ys J s) : values none .called ys J s = pure (J.map (·.1)) >>= fun K =>
    (fun o => (fix J o, s.put ys (fun _ => none) (Off K))) <$> each 8 fun j => if Off K j then call (ys j) else pure zero := by
  unfold values; exact congrArg (_ <$> each 8 ·) (funext fun j => if_congr .rfl rfl rfl)
theorem values_made (how) : Made 5000 fun c => Used how → ∀ E [Flips E] δ B f g x a n
    (z : (Fin 8 → Bytes) × Option (Fin 8 × Out) × Cover) w, n + 8 < 2 ^ 300 → both (table (len 832)) (both fixed (cov x how a n)) z w →
    _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) w (values none how z.1 z.2.1 z.2.2) (both (table out256) (cov x how a n)) c (411000 + asked how f g) := by
  cases how with
  | all => exact ⟨.id, fun h => absurd rfl h.out, by decide⟩
  | kept =>
    apply Exists.intro; refine ⟨fun _ E _ δ B f g x a n z w l h => ?_, ?_⟩
    · have : Has _ z w := ⟨h⟩
      rw [values_kept]
      exact Ex.mono inferInstance (fun _ _ => id) (by simp only [asked]; decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  | called =>
    apply Exists.intro; refine ⟨fun _ E _ δ B f g x a n z w l h => ?_, ?_⟩
    · have : Has (both (table (len 832)) (both fixed (cover x 1 a n))) z w := ⟨h⟩; have := Fact.mk l
      have : Ev E w (z.2.1.map (·.1)) _ _ _ := (inferInstance : Ev E w z.2.1 _ _ _).comp (place_made.spec E _)
      rw [values_called]
      exact Ex.mono inferInstance (fun _ _ => id) (by norm_num [asked, wd_eq, size_log, Nat.mul_add]; omega)
    · exact Sized.out.trans (by decide +kernel)
instance exValues [u : Used how] [Flips E] {ys J s r r'} [l : Fact (n + 8 < 2 ^ 300)] [h : Ev E v (ys, J, s) (both r (both r' (cov x how a n))) c m]
    [t : _root_.Cost.Sub r (table (len 832))] [t' : _root_.Cost.Sub r' fixed] : _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) v (values none how ys J s)
      (both (table out256) (cov x how a n)) (.comp (values_made how).code c) (m + (411000 + asked how f g) + 1) :=
  Ex.from h fun w p => (values_made how).spec u E δ B f g x a n (ys, J, s) w l.out ⟨t.out _ _ p.1, t'.out _ _ p.2.1, p.2.2⟩
theorem chal_made : Made 1200 fun c => ∀ E δ B f g (o : Out) w, out256 o w →
    _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) w (sampleInBall <$> Core.base none (take 48 o)) light c (chalSteps + f + 386 * g) :=
  ⟨_, fun E δ B f g o w h => by
    have : Has _ o w := ⟨h⟩
    exact (Ex.map (s := fun _ => light) (e := ⟨rfl⟩) (h := inferInstance) (h' := fun z => Ev.want)).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, chalSteps]; omega), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) exChal {o} [h : Ev E v o out256 c m] : _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) v
    (sampleInBall <$> Core.base none (take 48 o)) light (.comp chal_made.code c) (m + (chalSteps + f + 386 * g) + 1) :=
  Ex.from h (chal_made.spec E δ B f g o)
theorem chals_made : Made 1300 fun c => ∀ E δ B f g (o : Fin 8 → Out) w, table out256 o w →
    _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) w (chals none o) (table light) c (8 * chalSteps + 600 + 8 * f + 3088 * g) :=
  ⟨_, fun E δ B f g o w h => by
    have : Has _ o w := ⟨h⟩
    have (i : _root_.Cost.Held (sized (wd 8) : _root_.Cost.Rep (Fin 8))) : Ev E (pair w i.w) (o i.a) out256 _ _ := ev_get inferInstance Ev.wantCode
    exact Ex.mono (by unfold chals; infer_instance) (fun _ _ => id) (by norm_num [wd_eq, size_log, Nat.mul_add]; omega),
    Sized.out.trans (by decide +kernel)⟩
instance exChals {o} [h : Ev E v o (table out256) c m] : _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) v (chals none o) (table light)
    (.comp chals_made.code c) (m + (8 * chalSteps + 600 + 8 * f + 3088 * g) + 1) := Ex.from h (chals_made.spec E δ B f g o)
theorem part {α : Type} [Data α] {x : α} [h : Want E v x exact c m] : Ev E v x exact c m := h.out
def spot (x : Caps) (A : Mat) (off : Wrap 1) (w : Vec 6 Fq) : Cells := Rime.cells A x.ρ.hidden (openSum x.ρ.t (off + (cellOf w).wrap))
variable (x) in
theorem spot_made : Made 6700 fun c => ∀ E φ [Lends E x φ] (z : Mat × Wrap 1 × Vec 6 Fq) w, both exact (both exact exact) z w →
    Ev E w (spot x z.1 z.2.1 z.2.2) In.cellsAt c spotSteps :=
  ⟨_, fun E φ L z w h => by
    have : Has _ z w := ⟨h⟩; have := hidden_lt L
    exact Ev.le (Ev.onTwo (part (x := z.1)) (evDec (h := evAddWrap (ρ := x.ρ) (h := part) (h' := evWrap (ρ := x.ρ) (h := evHigh (h := part)))))
      ((cells_made _).spec this.out E _ _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evSpot [Lends E x φ] {A off w} [h : Ev E v (A, off, w) (both exact (both exact exact)) c m] :
    Ev E v (spot x A off w) In.cellsAt (.comp (spot_made x).code c) (m + spotSteps + 1) := h.comp ((spot_made x).spec E φ (A, off, w))
def aim (A : Mat) (star w : Vec 6 Fq) (k : Challenge) (Z : Pair) : Vec 6 Fq := Common.image A Z - (w + scale k star)
theorem aim_made : Made 17900 fun c => ∀ E (z : Mat × Vec 6 Fq × Vec 6 Fq × Challenge × Pair) w,
    both hatted (both exact (both exact (both light (pairs 40)))) z w → Ev E w (aim z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) exact c aimSteps :=
  ⟨_, fun E z w h => by
    have : Has _ z w := ⟨h⟩
    have : Ev E w z.1 hatted .fst 1 := ev_fst h.1
    have h₁ : Ev E w (Common.image z.1 z.2.2.2.2) six _ _ := Ev.want
    have h₂ := Ev.onTwo (Ev.want : Ev E w z.2.2.2.1 light _ _) (part (x := z.2.1)) (Steering.scale6_made.spec E 49 _ _ ⟨rfl, h.2.2.2.1.2⟩)
    exact ((evSubVec (h := h₁) (h' := evAddVec (h := part) (h' := h₂))).as fun _ p => p.1).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evAim {A s w k Z} [h : Ev E v (A, s, w, k, Z) (both hatted (both exact (both exact (both light (pairs 40))))) c m] :
    Ev E v (aim A s w k Z) exact (.comp aim_made.code c) (m + aimSteps + 1) := h.comp (aim_made.spec E (A, s, w, k, Z))
def store (how : Write) (z : Puts) (J : Option (Fin 8)) : Cover := z.1.put z.2.1 (some <| z.2.2 ·) fun j => how = .kept ∨ J = some j
def storeSteps : Write → ℕ | .called => typedSteps + 31300 | _ => 8 * typedSteps + 1151010
variable (x) in
theorem store_made (how) : Made (typedText + 2010) fun c => Used how → ∀ E φ [Lends E x φ] a n (z : Puts × Option (Fin 8)) w, n + 8 < 2 ^ 300 →
    both (puts (cov x how a n)) (maybe (sized 5)) z w → Ev E w (store how z.1 z.2) (cov x how a (n + writes how)) c (storeSteps how) := by
  cases how with
  | all => exact ⟨.id, fun h => absurd rfl h.out, by simp [Code.size]⟩
  | kept =>
    refine ⟨_, fun _ E φ _ a n z w l h => (((ev_fst h.1).comp fun u => (all_made x).spec E φ a n z.1 u l).as fun _ p => ?_).le
      (by change _ ≤ 8 * typedSteps + 1151010; omega), Sized.out.trans (by omega)⟩
    change cover x 0 a (n + 8) _ _; simpa only [store, true_or] using p
  | called =>
    apply Exists.intro; refine ⟨fun _ E φ _ a n z w l h => ?_, ?_⟩
    · have : Has _ z.1.2 w.fst.snd := ⟨h.1.2⟩
      refine (Ev.caseOption (store .called z.1) (ev_snd' h.2) (c' := .comp .fst .fst) (m' := 3) ⟨_, _, rfl, ?_, le_rfl⟩ fun j =>
        (Ev.comp (e := (z.1.1, z.1.2.1 j.a, z.1.2.2 j.a)) (m := 50) (c := .pair (.comp .fst (.comp .fst .fst)) (.pair
          (ap .get (.comp .fst (.comp .snd (.comp .fst .fst))) .snd) (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) .snd)))
          ⟨_, _, rfl, ⟨h.1.1, j.ok.1 ▸ h.1.2.1 j.a, j.ok.1 ▸ h.1.2.2 j.a⟩, ?_⟩
          fun u => (set_made x).spec E φ 1 a n _ u (by omega)).as fun _ p => ?_).le (by change _ ≤ typedSteps + 31300; omega)
      · rw [show store .called z.1 none = z.1.1 from funext fun y => put_off (by simp)]
        exact cover_le h.1.1 (Nat.le_add_right ..)
      · have := j.ok.2; simp only [Val.fst, Val.snd]; omega
      · rwa [show store .called z.1 (some j.a) = _ from (congrArg _ (funext fun i => by simp [eq_comm])).trans (put_one j.a)]
    · exact Sized.out.trans (by omega)
end Rime.Counted.Lattice
