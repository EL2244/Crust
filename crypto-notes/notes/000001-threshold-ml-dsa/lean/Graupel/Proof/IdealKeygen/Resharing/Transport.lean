import Graupel.Proof.IdealKeygen.Resharing.Relog
open Common Common.Hop Graupel.Proof
/-! # Graupel across resharing after the ideal key generation: the run after the change under either hash -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold
open Common (via_self)
open Graupel.Proof.Text (serve_along map_twice map_then then_map)
open Graupel.Release (padInputs)
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Phase (phases)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} (F' : Prims E L kem.CT)
attribute [local irreducible] rings Short

/-! ## The answers under the hash that reads g -/
variable (F) (g : Hashed E L)
theorem step_naming : (scheme (F.naming g)).step = (scheme F).step := by
  funext i r x u m
  refine congrArg (fun p => onOracles (_ <$> p)) ((mute_step m.1 r x).serve (fun y s h => ?_) m.2.1)
  rcases y with z | (y | y) | y
  · rfl
  · cases y <;> first | rfl | cases h
  · rfl
  · cases y <;> rfl
theorem answer_moved (x : Move (scheme F)) (c : Config (scheme F)) :
    recast F (model (F.naming g)).answer x (reconf _ c) = (fun r => (r.1, reconf _ r.2)) <$> (model F).answer x c := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · have link (bad) : (scheme (F.naming g)).link bad i = (scheme F).link bad i := by
      funext x z; cases x <;> rfl
    simp only [recast, Model.answer, reconf, corrupt_relog, started_relog, allows_relog, step_naming, link]
    split_ifs with a b b
    · simp only [then_map]
      rfl
    exacts [(b a).elim, (a b).elim, rfl]
  · simp only [recast, Model.answer, show ∀ F (w : Log (scheme F)), (model F).corruptible w i = False from fun _ _ => rfl, false_and, if_false]
    rfl
  · exact x.elim
theorem entries_naming (test κ core i r x y) :
    entries (F.naming g) test κ core (.step i r x) y = entries F test κ core (.step i r x) y := by
  have pads (p v a k l) : padInputs (F.naming g).base p v a k l = padInputs F.base p v a k l := by
    have one (a b) : (F.naming g).base.hash (.lock a b) = F.base.hash (.lock a b) := rfl
    have two (a) : (F.naming g).base.hash (.ciphertext a) = F.base.hash (.ciphertext a) := rfl
    have three (a) : (F.naming g).base.hash (.half a) = F.base.hash (.half a) := rfl
    simp only [padInputs, one, two, three]
  have values (v v') : (F.naming g).base.hash (.values v v') = F.base.hash (.values v v') := rfl
  unfold entries
  rcases x with _ | (_ | _ | _ | _ | _ | _ | _) | _
  iterate 7 rfl
  swap; · rfl
  rcases y with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  iterate 9 rfl
  swap; · rfl
  simp only [pads, values]
theorem handles_naming (core i r x y) : handles (F.naming g) core (.step i r x) y = handles F core (.step i r x) y := by
  rcases x with _ | _ | (_ | _ | _ | _ | _)
  iterate 6 rfl
  rcases y with _ | ⟨_ | (_ | _ | _ | _ | _ | _ | _ | _), _⟩ <;> rfl
theorem machines_naming (ek t x) : machines F ek t (F.hash g) x = cores (F.naming g) ek t x := by
  funext s
  unfold machines cores
  split_ifs <;> rfl

/-! ## The run from the change on -/
variable (C : Finset (Seat L)) (test : Test E)
abbrev Records (F : Prims E L kem.CT) := Config (scheme F) × List (Release.Entry L) × List Digest
/-- The answers of the game after the change, with both records. -/
def booked (κ : Keys) (x : Move (scheme F)) (w : Records F) : Prog Oracles Oracles.Ans (x.Reply × Records F) :=
  let core (i : Seat L) := (w.1.state i).1
  (fun r => (r.1, r.2, entries F test κ core x r.1 ++ w.2.1, handles F core x r.1 ++ w.2.2)) <$> (model F).answer x w.1
theorem booked_moved (κ x) (w : Records F) : recast F (booked (F.naming g) test κ) x (reconf _ w.1, w.2) =
    (fun r => (r.1, reconf _ r.2.1, r.2.2)) <$> booked F test κ x w := by
  have := answer_moved F g x w.1
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · refine (congrArg (_ <$> ·) this).trans ((map_twice ..).trans (Eq.trans (congrArg (· <$> _) (funext fun y => ?_)) (map_twice ..).symm))
    exact congrArg₂ (fun a b => (y.1, reconf _ y.2, a ++ w.2.1, b ++ w.2.2)) (entries_naming ..) (handles_naming ..)
  · exact (congrArg (_ <$> ·) this).trans ((map_twice ..).trans (Eq.symm (map_twice ..)))
  · exact x.elim
/-- The rest of the game, on a run from the state w. -/
def onward (κ : Keys) (h : Option Digest) (q : Player F) (w : Records F) : Prog Oracles Oracles.Ans Bool :=
  q.serve (booked F test κ) w >>= fun r => (fun b => decide b) <$> goal F r.1 (.running κ h r.2.1 r.2.2.1 r.2.2.2)
section
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem then_le (q : Prog Z V α) {f f' : α → Prog Z V β} {b : β} (h : ∀ r T, lazy ν (f r) T b ≤ lazy ν (f' r) T b) (T) :
    lazy ν (q >>= f) T b ≤ lazy ν (q >>= f') T b := by
  rw [lazy_bind, lazy_bind, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (h ..) _
theorem phased_le {ora κ} {Φ Ψ : Keys → Change → Player F → Prog Z V Bool}
    (h : ∀ κ d q T, lazy ν (Φ κ d q) T true ≤ lazy ν (Ψ κ d q) T true) (p T) :
    lazy ν (phased F ora κ Φ p) T true ≤ lazy ν (phased F ora κ Ψ p) T true := by
  have second (κ q T) : lazy ν (phases (waits F ora) (Φ κ) false q) T true ≤ lazy ν (phases (waits F ora) (Ψ κ) false q) T true := by
    induction q generalizing T with
    | ret a => exact le_rfl
    | draw μ f ih => exact then_le (sample μ) ih T
    | ask y f ih => rcases y with x | d; exacts [then_le _ ih T, h ..]
  unfold phased
  induction p generalizing T with
  | ret a => exact le_rfl
  | draw μ f ih => exact then_le (sample μ) ih T
  | ask y f ih => rcases y with x | c; exacts [then_le _ ih T, then_le _ (fun κ' => second κ' _) T]
end
/-- The set-up and the two phases before the change, where Φ takes over. -/
def upfront (Φ : Rings L kem → (Party → RQ) → Keys → Change → Player F → Prog Oracles Oracles.Ans Bool) (A : Adversary F) :=
  closed (rings L kem) >>= fun k => ((dealing L).via fun z => call (Sum.inl z)) >>= fun y =>
    phased F call y.1 (Φ k y.2) (A (view F (issued C k) y.1.table y.2))
theorem upfront_le {Φ Ψ} (h : ∀ k x κ d q T, lazy Oracles.dist (Φ k x κ d q) T true ≤ lazy Oracles.dist (Ψ k x κ d q) T true) (A T) :
    lazy Oracles.dist (upfront F C Φ A) T true ≤ lazy Oracles.dist (upfront F C Ψ A) T true :=
  then_le _ (fun k => then_le _ fun y : Keys × (Party → RQ) => phased_le F (h k y.2) _) T
theorem forge_upfront (A : Adversary F) : forge F C test A = (lazy Oracles.dist (upfront F C
    (fun k x κ d q => onward F test (d.moved κ) d.handle q (changed F C d κ x k, [], [])) A) (fun _ => none) true).toReal := by
  have decided (p : PMF Prop) : p.map (fun a => decide a) true = p True :=
    (PMF.map_apply ..).trans ((tsum_eq_single True fun b ne => if_neg fun e => ne (eq_true (of_decide_eq_true e.symm))).trans
      (if_pos (by simp)))
  unfold forge Env.Pr
  rw [Graupel.Out.law_random, ← decided, ← lazy_map, then_map]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (bind_congr fun k => (then_map ..).trans (bind_congr fun y => (then_map ..).trans ?_))
  refine serve_phased F call (l := fun a s => (fun b => decide b) <$> goal F a s) y.1 (.dealt y.1) .drawn _ (fun x => ?_)
    (fun _ => congrArg Prog.ret (@decide_eq_false _ (_) id)) (fun _ => rfl) (fun κ x => congrArg (_ <$> ·) (via_self _).symm) (fun _ _ => rfl)
    (fun _ _ => congrArg Prog.ret (@decide_eq_false _ (_) id)) (fun κ d p => ?_) _
  · cases x; exacts [congrArg (_ <$> ·) (via_self _).symm, rfl]
  · refine (congrArg (· >>= _) (serve_running F (h₂ := booked F test (d.moved κ))
      (fun w => Phase.running (d.moved κ) d.handle w.1 w.2.1 w.2.2) (fun x w => Eq.symm (map_twice ..)) (fun _ _ => rfl) (fun _ _ => rfl)
      p (changed F C d κ y.2 k, [], []))).trans (map_then ..)
theorem played_moved (s : Scene L kem) (q : Player F) (c : Config (scheme F)) (start : reconf (s.prims F) c =
      ⟨⟨(s.κ.table, s.k.1), C.toList.map .corrupt⟩, fun i => (cores (s.prims F) s.k.1 s.κ.table s.x i, s.k.2 i, s.k.1), ()⟩) :
    played F C test s (moved _ q) = q.serve (booked F test s.κ) (c, [], []) >>= fun r =>
      (fun b => decide ((∀ y ∈ s.handle, y ∉ r.2.2.2) ∧ b)) <$> (model F).forged 4 (Release.Unsigned F r.2.2.1) r.1 r.2.1 := by
  have run := serve_along (fun w : Records F => (reconf (s.prims F) w.1, w.2)) (booked_moved F _ test s.κ) q (c, [], [])
  rw [serve_moved, start] at run
  show (moved _ q).serve (booked (s.prims F) test s.κ) (_, ([], [])) >>= _ = _
  rw [run, map_then]
  exact bind_congr fun r => congrArg (_ <$> ·) (forged_reconf (s.prims F) r.2.2.1 r.1 r.2.1)
/-- Under the hash that reads the name of the first sharing, the run from the change on is the tail played. -/
theorem onward_played (k x κ d q T) : lazy Oracles.dist (onward F test (d.moved κ) d.handle q (changed F C d κ x k, [], [])) T true =
    lazy Oracles.dist (tested F (played F C test) (scene C k x κ d) q) T true := by
  by_cases ok : Short (d.moved κ)
  · rw [tested, if_pos (show Short (scene C k x κ d).κ from ok), played_moved F C test _ q (changed F C d κ x k)]
    · refine congrArg (lazy _ · T true) (bind_congr fun r => (map_twice ..).trans (congrArg (· <$> _) (funext fun b => ?_)))
      exact (@decide_eq_decide _ _ (_) (_)).2 (and_iff_right ok)
    · rw [← machines_naming]
      exact congrArg (fun l => (⟨⟨_, l⟩, _, _⟩ : Config (scheme _))) (List.map_map (f := Event.corrupt) (g := reevent _))
  · have lost : onward F test (d.moved κ) d.handle q (changed F C d κ x k, [], []) = (fun _ => false) <$>
        (q.serve (booked F test (d.moved κ)) (changed F C d κ x k, [], []) >>= fun r =>
          (model F).forged 4 (Release.Unsigned F r.2.2.1) r.1 r.2.1) := by
      rw [onward, then_map]
      refine bind_congr fun r => (map_twice ..).trans (congrArg (· <$> _) (funext fun b => ?_))
      exact @decide_eq_false _ (_) fun h => ok h.1
    rw [lost, lazy_map, tested, if_neg (show ¬ Short (scene C k x κ d).κ from ok)]
    exact congrArg (· true) (PMF.map_const ..)
theorem moved_eq : Moved := fun _ _ _ F C test A => by
  have same : whole F C call (played F C test) A = upfront F C (fun k x κ d => tested F (played F C test) (scene C k x κ d)) A := rfl
  rw [forge_upfront, same]
  exact congrArg ENNReal.toReal (le_antisymm (upfront_le F C (fun k x κ d q T => (onward_played F C test k x κ d q T).le) A _)
    (upfront_le F C (fun k x κ d q T => (onward_played F C test k x κ d q T).ge) A _))

/-! ## A longer record excuses more messages -/
theorem entries_sub (κ core x r) : entries F test κ core x r ⊆ entries F (fun _ _ _ _ _ => True) κ core x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v') | _⟩ | i | ⟨_, x⟩
  any_goals exact List.Subset.refl _
  rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  any_goals exact List.Subset.refl _
  unfold entries
  dsimp only
  rcases (core i).held with _ | s
  · exact List.Subset.refl _
  dsimp only [Option.elim]
  cases s.run run with
  | told t rid view live =>
    intro e h
    obtain ⟨a, m, u⟩ := List.mem_filterMap.1 h
    obtain ⟨k, hk, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨l, hl, u⟩ := Option.bind_eq_some_iff.1 u
    refine List.mem_filterMap.2 ⟨a, m, Option.bind_eq_some_iff.2 ⟨k, hk, Option.bind_eq_some_iff.2 ⟨l, hl, ?_⟩⟩⟩
    split_ifs at u
    exact (if_pos trivial).trans u
  | _ => exact fun _ h => h
theorem onward_le (κ h q c l l' f T) (sub : l ⊆ l') : lazy Oracles.dist (onward F (fun _ _ _ _ _ => True) κ h q (c, l', f)) T true ≤
    lazy Oracles.dist (onward F test κ h q (c, l, f)) T true := by
  induction q generalizing c l l' f T with
  | ret a =>
    have up {w y z c r} (h : Release.Released (F := F) l w y z c r) : Release.Released l' w y z c r :=
      h.imp_right (.imp fun _ => .imp_right fun m => sub m)
    have one {x y : Prop} (h : x → y) : PMF.pure (decide x) true ≤ PMF.pure (decide y) true := by
      by_cases u : x <;> simp [u, h]
    have cut (test l) : onward F test κ h (.ret a) (c, l, f) = (model F).valid c.log 4 a >>= fun v =>
        pure (@decide (Short κ ∧ (∀ y ∈ h, y ∉ f) ∧ v ∧ Release.Unsigned F l c.log a) (propDecidable _)) := by
      show (fun b => decide b) <$> (fun forged => Short κ ∧ (∀ y ∈ h, y ∉ f) ∧ forged) <$>
        ((model F).valid c.log 4 a >>= fun v => pure (v ∧ Release.Unsigned F l c.log a)) = _
      rw [then_map, then_map]; rfl
    rw [cut, cut]
    refine then_le _ (fun v W => one (And.imp_right (And.imp_right (And.imp_right ?_)))) T
    exact fun h y z k m ⟨r, own, enough, all, exact⟩ => h y z k m ⟨r, own, enough.trans (Finset.card_le_card fun c n =>
      Finset.mem_filter.2 ((Finset.mem_filter.1 n).imp_right (.imp_left up))), fun c n v => up (all c n v), exact⟩
  | draw μ k ih => exact then_le (sample μ) (fun b W => ih b c l l' f W sub) T
  | ask x k ih =>
    have cut (test l) : onward F test κ h (.ask x k) (c, l, f) = (model F).answer x c >>= fun r => onward F test κ h (k r.1)
        (r.2, entries F test κ (fun i => (c.state i).1) x r.1 ++ l, handles F (fun i => (c.state i).1) x r.1 ++ f) :=
      (Law.bind_assoc ..).trans (map_then ..)
    rw [cut, cut]
    exact then_le _ (fun r W => ih _ _ _ _ _ W (List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (entries_sub F test _ _ _ _ m),
      fun _ m => List.mem_append_right _ (sub m)⟩)) T
theorem answered : Answered := fun _ _ _ F C A test => by
  rw [forge_upfront, forge_upfront]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (upfront_le F C (fun _ _ _ _ _ _ => onward_le F test _ _ _ _ _ _ _ _ fun _ m => m) ..)
end Graupel.Reshare.AfterKeygen
