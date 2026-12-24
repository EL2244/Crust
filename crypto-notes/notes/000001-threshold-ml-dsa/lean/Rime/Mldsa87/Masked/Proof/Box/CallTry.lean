import Rime.Mldsa87.Masked.Proof.Box.CallSets
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Anew
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
variable {β : Type} {m : ℕ} {ε : ℝ} {G : Bytes → Out} {new : Bool}
attribute [local irreducible] cells choose
abbrev Side := Vec 8 Fq × Pair
def how (new : Bool) : Write := if new then .all else .called
theorem how_ne (new : Bool) : (how new = .kept) = False := by cases new <;> simp [how]
def off (J : Option (Fin 8 × Out)) (j : Fin 8) : Prop := J.map (·.1) ≠ some j
def fix (J : Option (Fin 8 × Out)) (o : Fin 8 → Out) : Fin 8 → Out := J.elim o fun J => update o J.1 J.2
theorem fix_mask (J) (o : Fin 8 → Out) : fix J (mask (off J) o) = fix J o := by
  funext j; rcases J with _ | ⟨J, v⟩
  · exact if_pos nofun
  · by_cases e : j = J
    · subst e; simp [fix]
    · simp only [fix, Option.elim, update_of_ne e]; exact if_pos fun h => e (Option.some.inj h).symm
theorem merge_left (U T : Cover) (y : Fin 8 → Bytes) (o : Fin 8 → Out) (keep : Fin 8 → Prop) :
    merge (U.put y (some <| o ·) keep) T = (merge U T).put y (some <| o ·) keep := by
  funext x; by_cases h : ∃ j, keep j ∧ y j = x
  · simp only [merge, Cover.put, h, dif_pos, Option.or]
  · simp only [merge, Cover.put, h, dif_neg, not_false_eq_true]
theorem one_try {q : PMF Side} {pts : Side → Fin 8 → Bytes} (J) (fit : Fits ε q pts (off J)) (len : ∀ z j, (pts z j).length = 1088)
    (g : Table) (U : Cover) {c T} (l : c < m) (hT : new = false → T = blank) (K : Side → (Fin 8 → Out) × Cover → PMF β)
    (K' : Option (Side × (Fin 8 → Out)) × ℕ × Cover → PMF β)
    (h : ∀ z o T', (new = false → T' = blank) → K' (some (z, o), c + 1, T') =
      K z (fix J o, merge (U.put (pts z) (fun _ => none) (off J)) T')) :
    (q.bind fun z => (fixed G (values (some g) (how new) (pts z) J (merge U T))).bind (K z)) =
      (run m ε G new (call (Ask.set q pts (off J))) (c, T)).bind K' := by
  cases new
  · obtain rfl := hT rfl
    rw [run_old G (fit.room l), PMF.bind_map]
    refine congrArg _ (funext fun z => ?_)
    have e : fixed G (values (some g) (how false) (pts z) J (merge U blank)) =
        .pure (fix J (mask (off J) fun j => G (pts z j)), (merge U blank).put (pts z) (fun _ => none) (off J)) := by
      refine (fixed_map ..).trans ((congrArg _ (fixed_each G (v := mask (off J) fun j => G (pts z j)) fun j => ?_)).trans (PMF.pure_map ..))
      by_cases h : off J j
      · exact (congrArg _ ((if_pos h).trans (base_long _ (by rw [len]; decide)))).trans (congrArg PMF.pure (if_pos h).symm)
      · exact (congrArg _ (if_neg h)).trans (congrArg PMF.pure (if_neg h).symm)
    rw [e, PMF.pure_bind]
    refine Eq.trans (congrArg (fun s => K z (_, s)) ?_) (h z _ blank fun _ => rfl).symm
    refine (merge_put U blank (len z) _ _).symm.trans (congrArg _ (funext fun x => ?_))
    unfold Cover.put; split_ifs <;> rfl
  · rw [run_new G (fit.room l), PMF.bind_bind]
    refine congrArg _ (funext fun z => ?_)
    have e : fixed G (values (some g) (how true) (pts z) J (merge U T)) =
      (unif _).map fun o => (fix J o, (merge U T).put (pts z) (some <| o ·) (off J)) := (fixed_map ..).trans (congrArg _ (fixed_sample ..))
    rw [e, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun o => Eq.trans ?_ (h z _ _ nofun).symm)
    rw [fix_mask, merge_put _ _ (len z)]; rfl
variable (F : Frame) (A : Mat) (g : Table) (star key : Vec 8 Fq) (a : Try F.t)
def spots (z : Side) : Fin 8 → Bytes := points a.mu (a.cells F A z.1)
def cs (o : Fin 8 → Out) (j : Fin 8) : Challenge := sampleInBall (g (B.take 64 (o j)))
def tryLaw' (c : Challenge) : PMF Side := (a.law F c).map fun Z => (image A Z - a.target F star c, Z)
def firstLaw : PMF Side := (unif (Vec 8 Fq)).map (·, 0)
def againC : ℕ → Cover → C Side (Option Kept)
  | 0, _ => pure none
  | n + 1, U => sample (unif (Fin 8 × Out)) >>= fun J =>
    call (Ask.set (tryLaw' F A star a (sampleInBall (g (B.take 64 J.2)))) (spots F A a) (off (some J))) >>= fun r =>
      let z := r.getD 0; let o := fix (some J) z.2; let U := U.put (spots F A a z.1) (fun _ => none) (off (some J))
      if choose F.hidden key (a.cells F A z.1.1) (cs g o) = some J.1 then
        pure (some ⟨z.1.1, o, some (pickAt a.mu (a.cells F A z.1.1) o (cs g o) J.1), some z.1.2,
          U.put (spots F A a z.1) (some <| o ·) (· = J.1)⟩)
      else againC n U
def attemptC (ok : Bool) (U : Cover) : C Side (Option Kept) :=
  call (Ask.set firstLaw (spots F A a) (off none)) >>= fun r =>
    let z := r.getD 0; let U := U.put (spots F A a z.1) (fun _ => none) (off none)
    let p := (choose F.hidden key (a.cells F A z.1.1) (cs g z.2)).map (pickAt a.mu (a.cells F A z.1.1) z.2 (cs g z.2))
    if p.isSome ∧ ok then againC F A g star key a F.tries U else pure (some ⟨z.1.1, z.2, p, none, U⟩)
theorem cost_set {S : Type} {p : PMF S} {y k} : Cost (call (Ask.set p y k)) 8 := cost_call (.set p y k)
theorem cost_draw {S α : Type} {p : PMF α} {f : α → C S β} {n} (h : ∀ b, Cost (f b) n) : Cost (sample p >>= f) n := fun b _ => h b
theorem sets_draw {S α : Type} {p : PMF α} {f : α → C S β} {n} (h : ∀ b, Law.Calls isSet (f b) n) :
    Law.Calls isSet (sample p >>= f) n := fun b _ => h b
theorem counts_again (n : ℕ) (U : Cover) :
    Cost (againC F A g star key a n U) (n * 8) ∧ Law.Calls isSet (againC F A g star key a n U) n := by
  induction n generalizing U with
  | zero => exact ⟨trivial, trivial⟩
  | succ n ih =>
    unfold againC
    refine ⟨cost_draw fun J => cost_mono (cost_bind (n' := n * 8) cost_set fun r => ?_) (by omega),
      sets_draw fun J => calls_le (m := n) (calls_one _) (fun r => ?_) (by omega)⟩ <;> dsimp only <;> split_ifs
    exacts [trivial, (ih _).1, trivial, (ih _).2]
theorem counts_attempt (ok : Bool) (U : Cover) : Cost (attemptC F A g star key a ok U) ((F.tries + 1) * 8) ∧
    Law.Calls isSet (attemptC F A g star key a ok U) (F.tries + 1) := by
  refine ⟨cost_mono (cost_bind (n' := F.tries * 8) cost_set fun r => ?_) (by omega),
    calls_le (m := F.tries) (calls_one _) (fun r => ?_) (by omega)⟩ <;> dsimp only <;> split_ifs
  exacts [(counts_again ..).1, trivial, (counts_again ..).2, trivial]
def atop (r : Option Kept × ℕ × Cover) : Option Kept := r.1.map fun k => { k with set := merge k.set r.2.2 }
variable {F A star a}
theorem again_eq (fit : ∀ c keep, Fits ε (tryLaw' F A star a c) (spots F A a) keep) (n : ℕ) (U : Cover) {c T} (l : c + n ≤ m)
    (hT : new = false → T = blank) : fixed G (again F A (some g) star key a (how new) n (merge U T)) =
      (run m ε G new (againC F A g star key a n U) (c, T)).map atop := by
  induction n generalizing U c T with
  | zero => exact Eq.trans (by rfl) (run_done _ _ _)
  | succ n ih =>
    simp only [again, againC, fixed_bind, fixed_sample, run_bind, run_sample, PMF.bind_map, PMF.map_bind, base_take, chals_some,
      fixed_pure, PMF.pure_bind, comp_def]
    refine congrArg _ (funext fun J => Eq.trans ?_ (one_try (some J) (fit _ _) (fun _ _ => length_points ..) g U (by omega) hT
      (fun z r => fixed G (if choose F.hidden key (a.cells F A z.1) (cs g r.1) = some J.1 then
        pure (some ⟨z.1, r.1, some (pickAt a.mu (a.cells F A z.1) r.1 (cs g r.1) J.1), some z.2,
          r.2.put (spots F A a z) (some <| r.1 ·) fun j => how new = .kept ∨ j = J.1⟩)
        else again F A (some g) star key a (how new) n r.2)) _ fun z o T' hT' => ?_))
    · rw [tryLaw', PMF.bind_map]; rfl
    · simp only [Option.getD_some, how_ne, false_or]; split_ifs
      · exact (run_done ..).symm.trans (by simp only [atop, Option.map_some, merge_left]; rfl)
      · exact (ih _ (by omega) hT').symm
theorem attempt_eq (fit₀ : Fits ε firstLaw (spots F A a) (off none))
    (fit : ∀ c keep, Fits ε (tryLaw' F A star a c) (spots F A a) keep) (ok : Bool) (U : Cover) {c T} (l : c + (F.tries + 1) ≤ m)
    (hT : new = false → T = blank) : fixed G (attempt F A (some g) star key a (.loop (how new)) ok (merge U T)) =
      (run m ε G new (attemptC F A g star key a ok U) (c, T)).map atop := by
  unfold attempt attemptC
  rw [run_bind, PMF.map_bind, fixed_bind, fixed_sample]
  refine Eq.trans ?_ (one_try none fit₀ (fun _ _ => length_points ..) g U (by omega) hT
    (fun z r => let p := (choose F.hidden key (a.cells F A z.1) (cs g r.1)).map (pickAt a.mu (a.cells F A z.1) r.1 (cs g r.1))
      fixed G (if p.isSome ∧ ok then again F A (some g) star key a (how new) F.tries r.2 else pure (some ⟨z.1, r.1, p, none, r.2⟩)))
    _ fun z o T' hT' => ?_)
  · rw [firstLaw, PMF.bind_map]
    refine congrArg _ (funext fun w => (fixed_bind ..).trans (congrArg _ (funext fun r => ?_)))
    simp only [chals_some, fixed_bind, fixed_pure, PMF.pure_bind, how_ne, put_none _ _ _ fun _ => not_false]
    unfold cs
    generalize Option.map _ (choose F.hidden key _ _) = p
    cases p <;> cases ok <;> simp
  · simp only [Option.getD_some, fix, Option.elim]; split_ifs with u
    · exact (again_eq g key fit F.tries _ (c := c + 1) (by omega) hT').symm.trans (congrArg _ (if_pos u).symm)
    · exact (run_done ..).symm.trans (Eq.trans (by rfl) (congrArg (fixed G) (if_neg u)).symm)
end Rime.Mldsa87.MaskedForm.Core.Anew
