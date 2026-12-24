import Rime.Mldsa87.Masked.Proof.Box.Base
import Rime.Mldsa87.Masked.Proof.Box.OneJoinBase
import Rime.Mldsa87.Masked.Proof.Box.StartSpec
open Common
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Join
open Classical Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
open Rime.Mldsa87.Constants (onCoset)
open Rime.Constants (coin)
open scoped ENNReal
theorem map_pure' {α β : Type} (f : α → β) (a : α) : PMF.map f (pure a) = pure (f a) := PMF.pure_map f a
theorem map_le {α : Type} (p : PMF α) {f f' : α → Bool} (h : ∀ a, f a = true → f' a = true) : p.map f true ≤ p.map f' true := by
  simp only [PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with c c'
  · exact le_rfl
  · exact (c' (h a c.symm).symm).elim
  all_goals exact zero_le
theorem map_none {α : Type} (p : PMF α) {f : α → Bool} (h : ∀ a, f a = false) : p.map f true = 0 := by
  simp [PMF.map_apply, h]
theorem calls_each_zero {Q α : Type} {R : Q → Type} {c : Q → Bool} {k : ℕ} {f : Fin k → Prog Q R α}
    (h : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (each k f) 0 := Hop.calls_each h
theorem lawWith_map {Q α β τ : Type} {R : Q → Type} (h : (y : Q) → τ → PMF (R y × τ)) (f : α → β) (p : Prog Q R α) (t : τ) :
    lawWith h (f <$> p) t = (lawWith h p t).map fun r => (f r.1, r.2) := Common.lawWith_map f p t
structure Drawn where (coins : List Bool) (w : Vec 8 Fq) (o : Fin 8 → Out) (pick : Option Pick) (Z : Option Pair)
variable (F : Frame) (A : Mat) (g : Table) (star key : Vec 8 Fq)
def sumOf (a : Try F.t) (w : Vec 8 Fq) : Option Pick → Bool → PMF (Option Pair)
  | some p, true => (onCoset A (a.law F p.c) (w + a.target F star p.c)).map some
  | _, _ => pure none
def drawLaw (a : Try F.t) : PMF Drawn :=
  (each a.h fun _ => coin (1 / a.M)).bind fun c => (unif (Vec 8 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o =>
    let p := pickOn g F.hidden key a.mu (a.cells F A w) o
    (sumOf F A star a w p ((List.ofFn c).all id)).map fun Z => ⟨List.ofFn c, w, o, p, Z⟩
def Drawn.att (r : Drawn) (mu : Dig) : Att := ⟨mu, r.pick, r.coins, r.Z, ∅⟩
variable {F A g star key} (G : Bytes → Out)
theorem attempt_plain (a : Try F.t) (ok : Bool) (s : Cover) :
    fixed (V := fun _ => Out) G (attempt F A (some g) star key a .plain ok s) =
    (unif (Vec 8 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o =>
      let p := pickOn g F.hidden key a.mu (a.cells F A w) o
      (sumOf F A star a w p ok).map fun Z => some ⟨w, o, p, Z, s.put (points a.mu (a.cells F A w)) (some <| o ·) fun _ => True⟩ := by
  unfold attempt
  rw [fixed_bind, fixed_sample]
  refine congrArg _ (funext fun w => ?_)
  simp only [values]
  rw [fixed_bind, fixed_map, fixed_sample, PMF.bind_map]
  refine congrArg _ (funext fun o => ?_)
  simp only [Function.comp_apply, Option.elim_none, chals_some, pure_bind, pickOn]
  generalize Option.map _ _ = p
  rcases p with _ | p <;> cases ok <;> simp only [sumOf]
  · rw [map_pure', fixed_pure]
  · rw [map_pure', fixed_pure]
  · rw [map_pure', fixed_pure]
  · rw [fixed_map, fixed_sample, PMF.map_comp]; rfl
abbrev box (F : Frame) (G : Bytes → Out) (x : Call F.t) (t : State) : PMF (x.Reply × State) :=
  fixed (V := fun _ => Out) G (answer F .plain x t)
def Try.Fits (F : Frame) (a : Try F.t) : Prop := a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M
theorem draw_plain {t : State} (hg : t.g = some g) (hd : t.dealt = some (star, key)) (hl : t.lost = false)
    (hn : t.atts.length < F.na) {a : Try F.t} (ha : Try.Fits F a) : box F G (.draw a) t =
    (drawLaw F t.A g star key a).map fun r => (some (cellOf r.w, r.pick), { t with
      atts := t.atts ++ [r.att a.mu], set := t.set.put (points a.mu (a.cells F t.A r.w)) (some <| r.o ·) fun _ => True }) := by
  have c : ¬ t.lost ∧ t.atts.length < F.na ∧ a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M := ⟨by simp [hl], hn, ha⟩
  simp only [box, answer, hd, if_pos c, fixed_bind, fixed_sample, fixed_map, hg, attempt_plain, drawLaw, PMF.map_bind,
    PMF.map_comp, Function.comp_def, Drawn.att]
theorem puts_succ {K : ℕ} (s : Cover) (y : Fin (K + 1) → Fin 8 → Bytes) (o : Fin (K + 1) → Fin 8 → Out) :
    s.puts y o = (s.put (y 0) (some <| o 0 ·) fun _ => True).puts (fun k => y k.succ) fun k => o k.succ := by
  simp only [Cover.puts, List.finRange_succ, List.foldl_cons, List.foldl_map]
theorem draws_plain {K : ℕ} (a : Fin K → Try F.t) (ha : ∀ m, Try.Fits F (a m)) {t : State} (hg : t.g = some g)
    (hd : t.dealt = some (star, key)) (hl : t.lost = false) (hn : t.atts.length + K ≤ F.na) :
    lawWith (ext (box F G)) (each K fun m => call (Sum.inl (Call.draw (a m)))) t =
    (each K fun m => drawLaw F t.A g star key (a m)).map fun r => (fun m => some (cellOf (r m).w, (r m).pick), { t with
      atts := t.atts ++ List.ofFn fun m => (r m).att (a m).mu
      set := t.set.puts (fun m => points (a m).mu ((a m).cells F t.A (r m).w)) fun m => (r m).o }) := by
  induction K generalizing t with
  | zero =>
    refine ((PMF.pure_map _ _).trans ?_).symm
    simp only [List.ofFn_zero, List.append_nil, Cover.puts, List.finRange_zero, List.foldl_nil]
    exact congrArg (fun u => PMF.pure (u, t)) (Subsingleton.elim _ _)
  | succ K ih =>
    simp only [each]
    rw [lawWith_bind, lawWith_call, draw_plain G hg hd hl (by omega) (ha 0), PMF.bind_map]
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    refine congrArg _ (funext fun r => ?_)
    simp only [Function.comp_apply]
    rw [lawWith_bind, ih (fun m => a m.succ) (fun m => ha m.succ) (by exact hg) (by exact hd) (by exact hl) (by simp; omega),
      PMF.bind_map]
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    refine congrArg _ (funext fun v => ?_)
    refine Eq.trans ?_ (PMF.pure_map ..).symm
    simp only [Function.comp_apply, lawWith_pure, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, puts_succ, List.append_assoc,
      List.cons_append, List.nil_append]
    refine congrArg (fun u => PMF.pure (u, _)) (funext fun m => ?_)
    refine Fin.cases ?_ (fun j => ?_) m <;> rfl
def see (i : ℕ) (b : Att) : Att := if b.pick.isSome ∧ i < b.coins.length then { b with seen := insert i b.seen } else b
def peeked (i : ℕ) (b : Att) : Option (Bool × Option Pair) :=
  if b.pick.isSome ∧ i < b.coins.length then some (b.coins.getD i false, if (see i b).shown then b.Z else none) else none
theorem peek_plain (n i : ℕ) (t : State) :
    box F G (.peek n i) t = pure (t.atts[n]?.bind (peeked i), { t with atts := t.atts.modify n (see i) }) := by
  simp only [box, answer, fixed_pure]
  rcases e : t.atts[n]? with _ | b
  · rw [List.modify_eq_self (by simpa using e)]; rfl
  · rw [List.modify_eq_set_getElem?, e]
    simp only [Option.bind_some, peeked, see, Option.map_eq_map, Option.map_some, Option.getD_some]
    split_ifs with c c' <;> first | rfl | skip
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simp
theorem peeks_plain {K : ℕ} (n : Fin K → ℕ) (hn : Injective n) (i : ℕ) (t : State) : ∃ l : List Att,
    lawWith (ext (box F G)) (each K fun m => call (Sum.inl (Call.peek (n m) i))) t =
      pure (fun m => t.atts[n m]?.bind (peeked i), { t with atts := l }) ∧ l.length = t.atts.length ∧
    ∀ j, l[j]? = if ∃ m, n m = j then t.atts[j]?.map (see i) else t.atts[j]? := by
  induction K generalizing t with
  | zero => exact ⟨t.atts, congrArg (fun u => PMF.pure (u, t)) (Subsingleton.elim _ _), rfl, fun j => by simp⟩
  | succ K ih =>
    obtain ⟨l, e, e', e''⟩ := ih (fun m => n m.succ) (hn.comp (Fin.succ_injective _)) { t with atts := t.atts.modify (n 0) (see i) }
    have ne (m : Fin K) : n 0 ≠ n m.succ := fun h => (Fin.succ_ne_zero m) (hn h).symm
    refine ⟨l, ?_, by simpa using e', fun j => ?_⟩
    · simp only [each]
      rw [lawWith_bind, lawWith_call, peek_plain]
      refine (PMF.pure_bind ..).trans ?_
      rw [lawWith_bind, e]
      refine (PMF.pure_bind ..).trans (congrArg (fun u => PMF.pure (u, _)) (funext fun m => ?_))
      refine Fin.cases rfl (fun j => ?_) m
      simp [List.getElem?_modify, ne j]
    · rw [e'' j]; simp only [Fin.exists_fin_succ]
      by_cases h : n 0 = j
      · subst h; simp [fun m => (ne m).symm]
      · simp [h]
end Rime.Mldsa87.MaskedForm.Core.Join
