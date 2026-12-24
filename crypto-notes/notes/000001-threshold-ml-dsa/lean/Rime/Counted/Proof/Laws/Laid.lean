import Rime.Counted.Proof.Forgery.LawInj
import Rime.Counted.Proof.Laws.Base
open Common.HintMlwe Cost Rime.Counted.Library.Programs Rime.Encoding
noncomputable section
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Cost.Val Rime.Keygen
open Rime.Counted.Library.Programs (split Returns worth worth_bind worth_map worth_each lazy_each lazy_call mean_side split_host split_first split_last step_same limit_same)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call each)
open Rime.Shake (spot)
open Cost.Data (code)
variable (x : Caps) (ρ₀ : Option Key) (spare : Bool) {α Z Z' : Type} {V : Z → Type} {V' : Z' → Type}

theorem worth_via {g : (z : Z) → Prog Z' V' (V z)} {F F'} (e : ∀ z, worth F (g z) = some (F' z)) (p : Prog Z V α) : worth F (p.via g) = worth F' p := by
  induction p with
  | ret => rfl
  | draw => rfl
  | ask z k ih => exact (worth_bind _ _).trans (by rw [e]; exact ih _)
def Point (μ : PMF α) (g : Own x α) (U : Fine x → Prop) : Prop := ∃ r : Deep x α, Only U r ∧ lazy (fineLaw x) r (fun _ => none) = μ ∧
  ∀ F, ∃ v, worth F r = some v ∧ worth (backOf x ρ₀ F) g = some v
def Private : Piece → Prop | .long _ | .bits .. => True | _ => False
theorem point_private {p : Piece} (h : Private p) {μ : PMF α} {m : Encoding.Stream → α} (l : (p.law x.L).map (fun o => m (streamOf x p o)) = μ) :
    Point x ρ₀ μ (m <$> readStr x p) (· = .inl p) := by
  refine ⟨(fun o => m (streamOf x p o)) <$> call (R := FineV x) (.inl p), Only.map _ (Only.call rfl), ?_, fun F => ⟨_, rfl, ?_⟩⟩
  · rw [lazy_map, lazy_call]; exact l
  · have : backOf x ρ₀ F p = F (.inl p) := Option.some.inj ((worth_back ..).symm.trans (by cases p <;> first | rfl | cases h))
    rw [readStr_eq, ← this]; rfl
abbrev isH (z : Ora x.T) : Bool := z matches .h _
def oraCell (z : Ora x.T) : Fine x := if spare ∧ ¬ isH x z then .inl (.long (code (1, z)))
  else if x.C.sort (x.C.code z) = z then typed z else .inl (.long (code (0, z)))
def oraUses (z : Ora x.T) (w : Fine x) : Prop := (∃ p : Wide.Spot, z = .a p.1 ∧ w = entry x p) ∨ (∀ rho, z ≠ .a rho) ∧ w = oraCell x spare z
theorem point_ora (row : x.ρ ∈ Rime.rows) (z : Ora x.T) : Point x ρ₀ z.law (oraWay x spare z) (oraUses x spare z) := by
  rcases Classical.em (∃ rho, z = .a rho) with ⟨rho, rfl⟩ | n
  · refine ⟨each 6 fun r => each 5 fun s => call (R := FineV x) (entry x (rho, r, s)),
      Only.each fun r => Only.each fun s => Only.call (.inl ⟨_, rfl, rfl⟩), ?_, fun F => ⟨_, worth_each fun _ => worth_each fun _ => rfl,
        worth_each fun r => worth_each fun s => congrArg some (entry_back x ρ₀ F (rho, r, s))⟩⟩
    have one (r) : lazy (fineLaw x) (each 5 fun s => (call (R := FineV x) (entry x (rho, r, s)) : Deep x Wide.Poly)) (fun _ => none) =
        unif (Fin 5 → Wide.Poly) :=
      (lazy_each (fun s w => w = entry x (rho, r, s)) (fun s => Only.call (V := FineV x) (z := entry x (rho, r, s)) rfl) (by rintro _ _ _ rfl e; cases e; rfl) _).trans
        ((congrArg _ (funext fun s => lazy_call (ν := fineLaw x) (entry x (rho, r, s)))).trans (each_unif.trans unif_any))
    exact (lazy_each (fun r w => ∃ s, w = entry x (rho, r, s)) (fun r => Only.each fun s => Only.call (V := FineV x) (z := entry x (rho, r, s)) ⟨s, rfl⟩)
      (by rintro _ _ _ ⟨_, rfl⟩ ⟨_, e⟩; cases e; rfl) _).trans ((congrArg _ (funext one)).trans (each_unif.trans (unif_any (n' := inferInstance))))
  have n' (rho) (e : z = .a rho) := n ⟨rho, e⟩
  have e : oraWay x spare z = (x.C.reading · z) <$> readStr x (if spare ∧ ¬ isH x z then .long (code (1, z))
      else if x.C.sort (x.C.code z) = z then .str (x.C.code z) else .long (code (0, z))) := by
    cases z <;> first | rfl | exact absurd rfl (n' _)
  have u {k} (c : oraCell x spare z = .inl (.long k)) : Point x ρ₀ z.law ((x.C.reading · z) <$> readStr x (.long k)) (oraUses x spare z) :=
    let ⟨r, a, b⟩ := point_private x ρ₀ (p := .long k) trivial (reading_law x row z n')
    ⟨r, a.mono fun _ e => .inr ⟨n', e.trans c.symm⟩, b⟩
  rw [e]
  split_ifs with a b
  · exact u (if_pos a)
  · refine ⟨call (R := FineV x) (typed z), Only.call (.inr ⟨n', ((if_neg a).trans (if_pos b)).symm⟩), lazy_call _, fun F => ⟨_, rfl, ?_⟩⟩
    have v : backOf x ρ₀ F (.str (x.C.code z)) = _ := Option.some.inj ((worth_back ..).symm.trans rfl)
    have (z') (c : z' = z) (u) : x.C.reading (Whole.stream (x.C.fill z' (F (typed z')) u)) z = F (typed z) := by
      subst c; exact (sound x row).fill _ _ _ n'
    exact congrArg some ((congrArg (fun o => x.C.reading (Whole.stream o) z) v).trans (this _ b _))
  · exact u ((if_neg a).trans (if_neg b))
theorem ora_apart {z z' w} (a : oraUses x spare z w) (b : oraUses x spare z' w) : z = z' := by
  rcases a with ⟨p, rfl, rfl⟩ | ⟨-, rfl⟩ <;> rcases b with ⟨q, rfl, b⟩ | ⟨-, b⟩
  · cases b; rfl
  · unfold oraCell at b; split_ifs at b <;> cases b
  · unfold oraCell at b; split_ifs at b <;> cases b
  · unfold oraCell at b
    split_ifs at b <;> first | (cases b; rfl) | (cases b; done) | exact tail (Piece.long.inj (Sum.inl.inj b))

def kindOwner (n : ℕ) : ℕ := if spare then (if n = 2 then 2 else if n = 3 then 3 else 1) else 1
def owner : Fine x → ℕ
  | .inl (.str _) | .inl (.xof _) | .inr (.inr (.inr _)) => 0 | .inr (.inr (.inl _)) => 1 | .inr (.inl z) => kindOwner spare (code z).fst.nat
  | .inl (.long k) => if k.fst.nat = 0 then kindOwner spare k.snd.fst.nat else if k.fst.nat = 9 then 2 else 1
  | .inl (.bits k _) => match k.fst.nat with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 5
def Laid (S : ℕ → Prop) (P : Z → Prop) (ν : (z : Z) → PMF (V z)) (g : (z : Z) → Own x (V z)) : Prop := ∃ U : Z → Fine x → Prop,
  (∀ z, P z → Point x ρ₀ (ν z) (g z) (U z)) ∧ (∀ z z' w, P z → P z' → U z w → U z' w → z = z') ∧ ∀ z w, P z → U z w → S (owner x spare w)
variable {x ρ₀ spare}
theorem Laid.join {S S' P P' ν ν'} {g : (z : Z) → Own x (V z)} {g' : (z : Z') → Own x (V' z)} (h : Laid x ρ₀ spare S P ν g)
    (h' : Laid x ρ₀ spare S' P' ν' g') (d : ∀ n, S n → S' n → False) :
    Laid x ρ₀ spare (fun n => S n ∨ S' n) (Sum.elim P P') (laws ν ν') (Laws.join g g') := by
  obtain ⟨U, a, b, c⟩ := h; obtain ⟨U', a', b', c'⟩ := h'
  refine ⟨Sum.elim U U', fun | .inl z => a z | .inr z => a' z, ?_, fun | .inl z, w, p, u => .inl (c z w p u) | .inr z, w, p, u => .inr (c' z w p u)⟩
  rintro (z | z) (z' | z') w p p' u u'
  exacts [congrArg _ (b _ _ w p p' u u'), (d _ (c _ w p u) (c' _ w p' u')).elim, (d _ (c _ w p' u') (c' _ w p u)).elim, congrArg _ (b' _ _ w p p' u u')]
theorem Laid.mono {S S' : ℕ → Prop} {P P' : Z → Prop} {ν} {g : (z : Z) → Own x (V z)} (h : Laid x ρ₀ spare S P ν g) (e : ∀ n, S n → S' n)
    (e' : ∀ z, P' z → P z) : Laid x ρ₀ spare S' P' ν g :=
  let ⟨U, a, b, c⟩ := h; ⟨U, fun z p => a z (e' z p), fun _ _ w p p' => b _ _ w (e' _ p) (e' _ p'), fun z w p u => e _ (c z w (e' z p) u)⟩
theorem laid_void {ν} : Laid x ρ₀ spare (fun _ => False) All ν void := ⟨nofun, nofun, nofun, nofun⟩
theorem owner_ora (z : Ora x.T) (w) (h : oraUses x spare z w) : owner x spare w = 1 := by
  rcases h with ⟨p, rfl, rfl⟩ | ⟨n, rfl⟩
  · rfl
  unfold oraCell; cases spare <;> cases z <;> simp only [Bool.false_eq_true, false_and, if_false, true_and, not_true, not_false_eq_true, if_true] <;>
    (try split_ifs) <;> rfl
theorem owner_other (z : Ora x.T) (w) (h : oraUses x false z w) (n : ∀ rho, z ≠ .a rho) : owner x true w = kindOwner true (code z).fst.nat := by
  rcases h with ⟨p, rfl, rfl⟩ | ⟨n, rfl⟩
  · exact absurd rfl (n _)
  unfold oraCell; simp only [Bool.false_eq_true, false_and, if_false]; split_ifs <;> rfl
theorem laid_box (row : x.ρ ∈ Rime.rows) : Laid x ρ₀ spare (· = 1) All (laws Ora.law Cell.law) (boxWay x spare) := by
  have cross {z c w} (a : oraUses x spare z w) (b : w = .inl (cellAt x c)) : False := by
    rcases a with ⟨p, rfl, rfl⟩ | ⟨-, rfl⟩
    · cases b
    unfold oraCell at b
    rcases cellAt_eq x c with ⟨-, e, l⟩ | ⟨-, n, e⟩ <;> rw [e] at b <;> split_ifs at b <;> first | (cases b; done) | skip
    all_goals have := num.inj (pair.inj (Piece.long.inj (Sum.inl.inj b))).1; omega
  refine ⟨Sum.elim (oraUses x spare) fun c w => w = .inl (cellAt x c), ?_, ?_, ?_⟩
  · rintro (z | c) -
    · exact point_ora x ρ₀ spare row z
    · exact point_private x ρ₀ (by rcases cellAt_eq x c with ⟨-, e, -⟩ | ⟨-, n, e⟩ <;> rw [e] <;> trivial) (cell_law x c)
  · rintro (z | c) (z' | c') w - - a b
    exacts [congrArg _ (ora_apart x spare a b), (cross a b).elim, (cross b a).elim,
      congrArg _ (cellAt_inj x row (Sum.inl.inj (a.symm.trans b)))]
  · rintro (z | c) w - a
    · exact owner_ora z w a
    · cases a; cases c <;> first | rfl | (rename_i u; cases u <;> rfl)
theorem laid_side (row : x.ρ ∈ Rime.rows) : Laid x ρ₀ true (· = 2) (Called x) (Share.Low.law true) (sideWay x) := by
  refine ⟨fun | .s z => oraUses x false (.s z) | .tok n => (· = .inl (.bits (code (1, n)) 64)) | .pad g i d => (· = .inl (.long (shownKey 9 g i d.bytes)))
              | _ => fun _ => False, ?_, ?_, ?_⟩
  · rintro (z | y | n | ⟨g, i, d⟩ | _) c
    exacts [point_ora x ρ₀ false row (.s z), c.elim, point_private x ρ₀ (p := .bits _ 64) trivial (one_law 64 64 le_rfl),
      point_private x ρ₀ (p := .long _) trivial (pad_law x row), c.elim]
  · have cross {z p} (a : oraUses x false z (.inl p)) : p = .long (code (0, z)) := by
      rcases a with ⟨p, rfl, a⟩ | ⟨-, a⟩
      · cases a
      · unfold oraCell at a; simp only [Bool.false_eq_true, false_and, if_false] at a; split_ifs at a <;> cases a; rfl
    rintro (z | y | n | ⟨g, i, d⟩ | _) (z' | y' | n' | ⟨g', i', d'⟩ | _) w c c' a b <;> try first | exact c.elim | exact c'.elim
    · cases ora_apart x false a b; rfl
    · cases b; cases cross a
    · cases b; cases (pair.inj (Piece.long.inj (cross a))).1
    · cases a; cases cross b
    · cases a; rw [tail (Piece.bits.inj (Sum.inl.inj b)).1]
    · cases a; cases b
    · cases a; cases (pair.inj (Piece.long.inj (cross b))).1
    · cases a; cases b
    · cases a
      have := code_inj (Piece.long.inj (Sum.inl.inj b))
      simp only [Prod.mk.injEq, true_and, bytes_inj] at this
      rw [this.1, Fin.ext this.2.1, this.2.2]
  · rintro (z | y | n | ⟨g, i, d⟩ | _) w c a
    exacts [owner_other _ w a nofun, c.elim, a ▸ rfl, a ▸ rfl, c.elim]
theorem laid_f (row : x.ρ ∈ Rime.rows) : Laid x ρ₀ true (· = 3) All (V := fun _ : Bytes => Out) (fun _ => unif Out) (fWay x) :=
  ⟨fun y => oraUses x false (.f y), fun y _ => point_ora x ρ₀ false row (.f y), fun _ _ _ _ _ a b => by cases ora_apart x false a b; rfl,
    fun _ w _ a => owner_other _ w a nofun⟩
instance : Faithful (HiddenKey x.G) := ⟨by
  rintro (a | a | a) (b | b | b) e <;> first | (cases (pair.inj e).1; done) | rfl | skip
  · rw [Subtype.ext (tail e)]
  · have := tail e
    rw [Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj this).1) (Subtype.ext (Prod.mk.inj this).2))]⟩
theorem laid_key : Laid x ρ₀ spare (· = 4) All (V := fun c : HiddenKey x.G × Use => c.2.Ans) (·.2.law) (keyWay x) :=
  ⟨fun z w => w = .inl (.bits (code (2, z)) (useLen z.2)), fun z _ => point_private x ρ₀ (p := .bits _ _) trivial (use_law z.2),
    fun _ _ _ _ _ a b => tail (Piece.bits.inj (Sum.inl.inj (a.symm.trans b))).1, fun _ _ _ a => a ▸ rfl⟩
theorem laid_pair : Laid x ρ₀ spare (· = 5) All (V := fun _ : Fin x.W.qRun => Dig) (fun _ => unif _) (pairWay x) :=
  ⟨fun z w => w = .inl (.bits (code (3, z)) 64), fun _ _ => point_private x ρ₀ (p := .bits _ 64) trivial (one_law 64 64 le_rfl),
    fun _ _ _ _ _ a b => tail (Piece.bits.inj (Sum.inl.inj (a.symm.trans b))).1, fun _ _ _ a => a ▸ rfl⟩
end Rime.Counted.Laws
