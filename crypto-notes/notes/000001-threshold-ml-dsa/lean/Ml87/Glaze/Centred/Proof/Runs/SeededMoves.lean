import Ml87.Glaze.Centred.Proof.Seeds.Top
import Ml87.Glaze.Centred.Proof.Runs.SeededOps
-- A copy of `Glaze.Centred.Proof.Runs.SeededMoves` at the constants of ML-DSA-87.
/-! # A path of the game with fresh draws is a path of the game from seeds -/
noncomputable section
namespace Glaze.Game.Generated.Secret.Path
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open Gyre.Links (closed Nil dist)
open scoped ENNReal
variable {Γ : Setting} {π : Coined} {α : Type} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {W n : ℕ} {a : Party Γ.ρ → B32} {b : Party Γ.ρ → Dig}
  {U : Set (Slot Γ)} {sk : Party Γ.ρ → π.sig.SK × π.kem.DK} (R₀ Qa Qs Qr : ℕ)

/-- The inputs outside sessions. -/
def outside : Command (types₅ Γ) ⊕ In₅ π.toPrimitives Γ → Bool | .inl (.sign _) | .inr (.session ..) => false | _ => true
section Step
variable (v : View π D test) (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π.toPrimitives Γ)
  {K : Option (Said₅ π.toPrimitives Γ × List (Note (types₅ Γ))) × Config (scheme₀ π D test) → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop}
  {K' : Option (Said₅ π.toPrimitives Γ × List (Note (types₅ Γ))) × Config (scheme₅ π.toPrimitives D test) → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop}
  (next : ∀ r (v' : View π D test) U', v'.Tidy ∅ U' → Close π W a b U' n (fun ω => K (r, v'.real ω)) (K' (r, v'.fresh sk)))
include next in
theorem rest_reach {p} (z) (rest : ∀ l n, (l, n) ≠ (i, run) → ∀ κ : Kind Γ.ρ, κ.fee.run ((v.st l).1 n).1 ≤ bit U ((l, n), κ))
    (hp : ∀ κ : Kind Γ.ρ, Owes κ.mark p (bit U ((i, run), κ)) fun y m => κ.fee.run y.2.1 ≤ m) {k : ℕ} (hk : k = 1 ∨ p.Calls Kind.key.mark k) :
    Close π W a b U (n + k) (realRest v i run x K p z) (freshRest a b sk v i run x K' p z) := by
  refine code_reach test _ i run hp (hk.elim (fun e => (hp .key).calls.mono (by unfold bit; split <;> omega)) id) _
    fun r U' c d => next _ (v.after i run x r) U' ⟨nofun, fun l n κ => ?_⟩
  by_cases e : (l, n) = (i, run)
  · cases e; obtain ⟨m, p, q⟩ := c κ; simpa [View.after] using q.trans p
  · have : ((v.after i run x r).st l).1 n = (v.st l).1 n := by
      by_cases q : l = i
      · subst q; simp [View.after, update_of_ne (show n ≠ run from fun g => e (by rw [g]))]
      · simp [View.after, q]
    refine this ▸ (rest l n e κ).trans ?_
    unfold bit; split
    next m => rw [if_pos (d _ m e)]
    next => exact Nat.zero_le _
include next in
theorem step_reach (tidy : v.Tidy ∅ U) (c) : Close π W a b U (n + 3 * (outside x).toNat) (fun ω => ((scheme₀ π D test).step i run x c ((v.real ω).state i)).serve
      ((scheme₀ π D test).link v.w.Corrupt i) v.z >>= fun r => K (some r.1.1, ⟨v.w.add (.step i run x r.1.1.1 r.1.1.2), setAt (v.real ω).state i r.1.2, r.2⟩))
    (freshRest a b sk v i run x K' (control₅ i True True x ((v.st i).1 run).1 (v.st i).2.1) v.z) := by
  by_cases s : ¬ Starts x
  · refine ((rest_reach v i run x next v.z (fun l n _ => tidy.2 l n) (fun κ => (control_slots i s _ _ κ).mono (tidy.2 ..)) (k := (outside x).toNat) ?_).mono
      (fun _ j => j) (by omega)).congr (fun w _ => congrArg (val _ · _) ?_) rfl
    · rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _) <;>
        first | exact .inl rfl | exact .inr (bind₀ (.call_zero rfl _) fun _ => .ite (Prog.Calls.call_zero rfl _).map (.pure _ _))
    rcases x with (_ | _ | _ | _ | _) | _
    · exact (s trivial).elim
    all_goals exact (real_go v i run _ w.1 (w.1.2 (i, run)) _ v.z).trans (by rw [update_eq_self]; rfl)
  obtain ⟨cm, aux, rfl⟩ : ∃ cm aux, x = .inl (.keygen cm aux) := by
    rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact ⟨_, _, rfl⟩ | exact (s id).elim
  let x : Command (types₅ Γ) ⊕ In₅ π.toPrimitives Γ := .inl (.keygen cm aux)
  let f := (v.st i).2.1; let keys := v.z.keys; let z : Register Γ π.toPrimitives := { v.z with fixed := v.z.fixed ∨ ∃ l ∈ some i, ¬ v.w.Corrupt l }
  let G := Injective (keys · |>.1) ∧ Injective (keys · |>.2)
  let F (r : Said₅ π.toPrimitives Γ × Option (Run π.toPrimitives Γ.ρ)) := (r.1, r.2, ({ f with count := f.count + 1 } : Folder))
  let e := (Fintype.equivFin (PieceSet Γ.ρ)).symm
  let go (y : Dig) (ω : Hid Γ) := each _ (fun j => if Deals i (e j) then call (R := Hashes₀ π Γ) (.inr (.seed y (e j))) else pure 0) >>= fun s =>
    realRest v i run x K (F <$> firstOn i keys f.count (s ∘ e.symm)) z ω
  let pt (ω : Hid Γ) (y : Dig) : Hash₀ π Γ := .inr (.run (ω.1 i) i (f.count + 1) y)
  let set (ω : Hid Γ) (y : Dig) : Hid Γ := (ω.1, update ω.2 (i, run) y)
  let U₀ : Set (Slot Γ) := {t ∈ U | t.1 ≠ (i, run)}; let U₁ : Set (Slot Γ) := {t | t ∈ U ∨ t.1 = (i, run)}
  have rest (U') (h : ∀ t ∈ U₀, (∀ V, t.2 ≠ .seed V) → t ∈ U') (l n) (q : (l, n) ≠ (i, run)) (κ : Kind Γ.ρ) : κ.fee.run ((v.st l).1 n).1 ≤ bit U' ((l, n), κ) := by
    by_cases g : ∀ V, κ ≠ .seed V
    · refine (tidy.2 l n κ).trans ?_
      unfold bit; split
      next m => rw [if_pos (h _ ⟨m, q⟩ g)]
      next => exact Nat.zero_le _
    · obtain ⟨V, rfl⟩ : ∃ V, κ = .seed V := by simpa using g
      exact (run_le _).trans (by simp [Kind.fee, Fee.start])
  have real (ω : Hid Γ) : (((scheme₀ π D test).step i run x c ((v.real ω).state i)).serve ((scheme₀ π D test).link v.w.Corrupt i) v.z >>= fun r =>
      K (some r.1.1, ⟨v.w.add (.step i run x r.1.1.1 r.1.1.2), setAt (v.real ω).state i r.1.2, r.2⟩)) = sample (Common.unif Dig) >>= fun y =>
      if G ∧ ω.1 i ≠ 0 ∧ y ≠ 0 ∧ ω.1 i ≠ y then call (R := Hashes₀ π Γ) (pt ω y) >>= fun y => go y (set ω y)
      else realRest v i run x K (pure (.quiet, none, f)) z (set ω 0) := by
    simp only [x, View.real, if_true, serve_seq, serve_call, serve_sample, Scheme.link, register, pure_bind, bind_map_left, bind_assoc]
    refine congrArg _ (funext fun y => ?_)
    by_cases q : G ∧ ω.1 i ≠ 0 ∧ y ≠ 0 ∧ ω.1 i ≠ y
    · erw [if_pos q, if_pos q]
      simp only [drawn, serve_seq, serve_call, Scheme.link, bind_map_left, bind_assoc]
      refine congrArg _ (funext fun y => ?_)
      rw [across, serve_map, serve_each (g := fun j => if Deals i (e j) then call (R := Hashes₀ π Γ) (.inr (.seed y (e j))) else pure 0) fun j => by
        split <;> first | rfl | exact serve_call .., Functor.map_map, bind_map_left]
      exact congrArg _ (funext fun s => real_go v i run x ω y _ z)
    · erw [if_neg q, if_neg q]; exact real_go v i run x ω 0 _ z
  have fresh : freshRest a b sk v i run x K' (control₅ i True True x ((v.st i).1 run).1 f) v.z =
      freshRest a b sk v i run x K' (if G then F <$> first i keys f.count else pure (.quiet, none, f)) z := by
    simp only [freshRest, control₅, op₅, serve_seq, serve_call, freshOp, operate₅, ask₅, serve_map, Serves.host, register, map_pure, pure_bind]; rfl
  have moved (w : World (Hid Γ) (Hashes₀ π Γ)) (j : Inv a b U₀ w) (y) : Inv a b U₀ (set w.1 y, w.2) :=
    have same (t) (m : t ∈ U₀) : (set w.1 y).2 t.1 = w.1.2 t.1 := update_of_ne m.2 ..
    ⟨j.keys, fun t m => (same t m).symm ▸ j.new t m, fun t m t' m' u => j.apart t m t' m' ((same t m).symm.trans (u.trans (same t' m')))⟩
  refine .of_eq real fresh (.mono (J := Inv a b U₀) ?_ (fun _ j => j.mono fun _ m => m.1) le_rfl)
  by_cases g : ¬ G
  · refine ((Reach.move (set · 0) (moved · · 0) (rest_reach v i run x next (p := pure (.quiet, none, f)) z (rest U₀ fun _ m _ => m) (fun κ =>
      .ret (m := 0) le_rfl (Nat.zero_le _)) (.inl rfl))).mono (fun _ j => j) (by simp [outside])).congr (fun w _ => ?_) (by rw [if_neg g])
    simp only [val_sample, g, false_and, if_false, mean_const]
  rw [not_not] at g
  change Reach _ _ _ _ (n + 1 + 1 + 1) _ _
  refine Reach.born (I' := fun w => Inv a b U₀ (w.1.1, w.2) ∧ w.1.2 ∈ w.2.1 ∧ w.2.2 (pt w.1.1 w.1.2) = none)
    (k := fun ω => call (R := Hashes₀ π Γ) (pt ω.1 ω.2) >>= fun y => go y (set ω.1 y)) (fun ω y => (ω, y)) (fun w _ => w.2.2)
    (fun w j => ⟨_, val_sample .., fun y q new => by
      rw [if_pos ⟨g, (j.keys i).1, q, fun u => by cases (new (.inr (.identity (w.1.1 i))) (u ▸ rfl)).symm.trans (j.keys i).2.1⟩]⟩)
    (fun _ _ _ _ q => (q rfl).elim) (fun w y j _ new => ⟨j.change subset_rfl (subset_insert ..) (fun _ _ q => q) fun _ _ => rfl, mem_insert_self .., new _ rfl⟩) ?_
  refine Reach.born (I' := Inv a b U₁) (k := fun ω => go (ω.2 (i, run)) ω) (fun ω y => set ω.1 y) (fun w y => put w.2.2 (pt w.1.1 w.1.2) y)
    (fun w j => ⟨_, (val_new j.2.2 _).trans (by rfl), fun y _ _ =>
      congrArg (fun u => val _ (go u _) _) (update_self (i, run) y w.1.1.2).symm⟩) (fun w y u j q => ⟨_, only_put _ q ▸ rfl, j.2.1⟩)
    (fun w y j out new => ?_) ?_
  · have far (y') (κ : Kind Γ.ρ) : κ.at y' ≠ pt w.1.1 w.1.2 := by cases κ <;> nofun
    have j' := moved _ (j.1.write subset_rfl (subset_insert y _) j.2.2 (only_put (v := y)) fun t _ => far _ _) y
    have old (t) (m : t ∈ U₁) (q : t.1 ≠ (i, run)) : t ∈ U₀ := ⟨m.resolve_right q, q⟩
    have ne (t) (m : t ∈ U₁) (q : t.1 ≠ (i, run)) : (set w.1.1 y).2 t.1 ≠ y := fun u =>
      out (((update_of_ne q ..).symm.trans u : w.1.1.2 t.1 = y) ▸ (j.1.new t (old t m q)).1)
    refine ⟨j'.keys, fun t m => ?_, fun t m t' m' u => ?_⟩
    · by_cases q : t.1 = (i, run)
      · have u : (set w.1.1 y).2 t.1 = y := q ▸ update_self ..
        exact ⟨mem_insert.2 (.inl u), (put_ne (far _ _)).trans (new _ ((name_at ..).trans (congrArg _ u)))⟩
      · exact j'.new t (old t m q)
    · by_cases q : t.1 = (i, run) <;> by_cases q' : t'.1 = (i, run)
      · exact q.trans q'.symm
      · exact (ne t' m' q' (by simpa [q, set] using u.symm)).elim
      · exact (ne t m q (by simpa [q', set] using u)).elim
      · exact j'.apart t (old t m q) t' (old t' m' q') u
  · refine .right (val_same ?_) (seeds_reach i (i, run) e.injective (fun _ => .inr rfl)
      (k' := fun s => freshRest a b sk v i run x K' (F <$> firstOn i keys f.count (s ∘ e.symm)) z) fun s U' h =>
      rest_reach v i run x next z (rest U' fun t m => h t (.inl m.1)) (fun κ => ?_) (.inl rfl))
    · rw [if_pos g, freshRest]
      refine (((((first_same i keys f.count).map F).serve _ _).left _).trans (.of_eq ?_))
      simp only [across, map_bind, bind_map_left, serve_seq, bind_assoc, freshRest]
      rw [serve_each (g := fun j => if Deals i (e j) then sample (Common.unif B32) else pure 0) fun j => by split <;> rfl, bind_map_left]; rfl
    · by_cases q : ∀ V, κ ≠ .seed V
      · exact ((firstOn_slots i keys _ _ κ q).mono (by rw [bit, if_pos (h _ (.inr rfl) q)])).map fun _ _ u => u
      · obtain ⟨V, rfl⟩ : ∃ V, κ = .seed V := by simpa using q
        exact .mapped (m := 0) ((Prog.Calls.none _ 0).of_le (by rintro (_ | _) u <;> exact u)) (Nat.zero_le _) fun _ => (run_le _).trans (by simp [Kind.fee, Fee.start])
end Step

/-- The moves that may need new names. -/
def costly : Move (scheme₀ π D test) → Bool | .step _ _ x => outside x | _ => false
variable (hsk : ∀ i, sk i = ((π.idKey (a i)).2, (π.kemKey (b i)).2))
include hsk in
theorem move_reach (x : Move (scheme₀ π D test)) (free : ¬ x matches .oracle (.inr _)) (v : View π D test) (tidy : v.Tidy ∅ U) {K K'}
    (next : ∀ r (v' : View π D test) U', v'.Tidy ∅ U' → Close π W a b U' n (fun ω => K (r, v'.real ω)) (K' (r, v'.fresh sk))) :
    Close π W a b U (n + 3 * (costly x).toNat)
      (fun ω => (model₀ π D test R₀ Qa Qs Qr).answer x (v.real ω) >>= K) (answer₅ R₀ Qa Qs Qr x (v.fresh sk) >>= K') := by
  have still {k r} : Close π W a b U (n + k) (fun ω => K (r, v.real ω)) (K' (r, v.fresh sk)) := (next r v U tidy).mono (fun _ j => j) le_self_add
  cases x with
  | oracle z => simp only [Model.answer, answer₅, bind_map_left]; exact read z (by cases z; exacts [rfl, (free rfl).elim]) fun r => next r v U tidy
  | corrupt l => exact .of_eq (fun ω => by simp only [Model.answer, model₀, Model.static, false_and, if_false, pure_bind]) rfl still
  | ideal c y =>
    by_cases ok : ∀ i ∈ c, v.w.Corrupt i
    · refine .of_eq (d := fun ω => register v.w.Corrupt c y v.z >>= fun r => K (some r.1, (View.mk v.w v.st r.2).real ω))
        (d' := register v.w.Corrupt c y v.z >>= fun r => K' (some r.1, (View.mk v.w v.st r.2).fresh sk)) (fun ω => ?_) ?_
        (.mono (both ?_ fun r => next (some r.1) ⟨v.w, v.st, r.2⟩ U tidy) (fun _ j => j) le_self_add)
      · rw [Model.answer, if_pos (by exact ok), bind_map_left]; rfl
      · rw [answer₅, Model.answer, if_pos (by rwa [View.fresh, corrupt_log₅]), onOracles, via_map, bind_map_left]
        simp only [View.fresh, corrupt_log₅, via_register]
      · cases y <;> first | trivial | exact (Prog.Calls.sample _ _).map
    · exact .of_eq (fun ω => by rw [Model.answer, if_neg (by exact ok)]; rfl) (by rw [answer₅, Model.answer, if_neg (by rwa [View.fresh, corrupt_log₅])]; rfl) still
  | step i run y =>
    by_cases ok : ¬ v.w.Corrupt i ∧ (model₀ π D test R₀ Qa Qs Qr).allows v.w i run y ∧ (y.isLeft → ∀ t, ¬ v.w.Started i run t)
    · refine .of_eq (fun ω => ?_) ?_ (draw (pure ()) fun c _ => step_reach v i run y next tidy c)
      · rw [Model.answer, if_pos (by exact ok)]; simp only [bind_assoc, pure_bind]; rfl
      · rw [answer₅, Model.answer, if_pos (by rwa [View.fresh, corrupt_log₅, started_log₅])]
        simp only [onOracles, via_bind, via_sample, via_pure, bind_assoc, pure_bind]
        exact congrArg _ (funext fun c => fresh_step v i run y (hsk i) c)
    · exact .of_eq (fun ω => by rw [Model.answer, if_neg (by exact ok)]; rfl)
        (by rw [answer₅, Model.answer, if_neg (by rwa [View.fresh, corrupt_log₅, started_log₅])]; rfl) still
include hsk in
theorem play_reach {p : Prog (Move (scheme₀ π D test)) Move.Reply α} {m : ℕ} (hq : p.Calls (· matches .oracle (.inr _)) 0) (hm : p.Calls costly m) (v : View π D test) (tidy : v.Tidy ∅ U) {K K'}
    (next : ∀ r (v' : View π D test) U', Close π W a b U' 0 (fun ω => K (r, v'.real ω)) (K' (r, v'.fresh sk))) :
    Close π W a b U (3 * m) (fun ω => p.serve (model₀ π D test R₀ Qa Qs Qr).answer (v.real ω) >>= K) (p.serve (answer₅ R₀ Qa Qs Qr) (v.fresh sk) >>= K') := by
  induction p using Prog.induction_do generalizing m v U with
  | hp r => exact (next r v U).mono (fun _ j => j) (Nat.zero_le _)
  | hs γ l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc]
    exact draw l fun c _ => ih c (hq c) (hm c) v tidy
  | hc x f ih =>
    simp only [serve_seq, serve_call, bind_assoc]
    have h₂ := hm.1
    refine .mono (move_reach R₀ Qa Qs Qr hsk x (by simpa using hq.1) v tidy fun r v' U' t => ih r ((hq.2 r).mono (Nat.sub_le ..)) (hm.2 r) v' t) (fun _ j => j) ?_
    omega

end Glaze.Game.Generated.Secret.Path
