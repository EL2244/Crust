import Ml87.Glaze.Centred.Proof.Seeds.Start
-- A copy of `Glaze.Centred.Proof.Seeds.Moves` at the constants of ML-DSA-87.
/-! # The moves of the adversary, on both sides -/
noncomputable section
namespace Glaze.Game.Generated.Secret
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open Gyre.Links (closed Nil dist)
open scoped ENNReal
variable {Γ : Setting} {π : Coined} {α : Type} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {W n : ℕ} {a : Party Γ.ρ → B32} {b : Party Γ.ρ → Dig}
  {U : Set (Slot Γ)} {C : Finset (Party Γ.ρ)} {sk : Party Γ.ρ → π.sig.SK × π.kem.DK}

theorem corrupt_log₅ (w : Log (scheme₀ π D test)) : (log₅ w).Corrupt = w.Corrupt := by
  funext i; refine propext ?_
  simp only [Log.Corrupt, log₅, List.mem_map]
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨e, h, he⟩; cases e <;> cases he; exact h
theorem started_log₅ (w : Log (scheme₀ π D test)) : (log₅ w).Started = w.Started := by
  funext i run t; refine propext ?_
  simp only [Log.Started, log₅, List.mem_map]
  refine ⟨?_, fun ⟨o, n, h⟩ => ⟨o, n, _, h, rfl⟩⟩
  rintro ⟨o, n, e, h, he⟩; cases e <;> cases he; exact ⟨_, _, h⟩
variable (π D test) in
/-- What both games hold. -/
structure View where (w : Log (scheme₀ π D test)) (st : Party Γ.ρ → Serves.Kept π.toPrimitives D) (z : Register Γ π.toPrimitives)
namespace View
variable (v : View π D test)
def real (ω : Hid Γ) : Config (scheme₀ π D test) := ⟨v.w, fun i => (ω.1 i, fun run => (ω.2 (i, run), (v.st i).1 run), (v.st i).2), v.z⟩
def fresh (sk : Party Γ.ρ → π.sig.SK × π.kem.DK) : Config (scheme₅ π.toPrimitives D test) := ⟨log₅ v.w, fun i => (sk i, v.st i), v.z⟩
/-- The parties of `C` are corrupt, and the slots that runs may still read are new. -/
def Tidy (C : Finset (Party Γ.ρ)) (U : Set (Slot Γ)) : Prop := (∀ i ∈ C, v.w.Corrupt i) ∧ ∀ i run (κ : Kind Γ.ρ), κ.fee.run ((v.st i).1 run).1 ≤ bit U ((i, run), κ)
end View
abbrev Ended (π : Coined) (D : Draws Γ.Δ Γ.R) := (Said₅ π.toPrimitives Γ × Option (Run π.toPrimitives Γ.ρ) × Folder) × Low π D
def notes (y : Said₅ π.toPrimitives Γ) : List (Note (types₅ Γ)) := match y with | .loaded k => [.key k] | _ => []
def View.after (v : View π D test) (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π.toPrimitives Γ) (r : Ended π D) : View π D test :=
  ⟨v.w.add (.step i run x r.1.1 (notes r.1.1)), update v.st i (update (v.st i).1 run (r.1.2.1, r.2.1.1), r.1.2.2, r.2.1.2), r.2.2⟩
/-- The update of the game, which decides equality classically. -/
def setAt {β : Type} (f : Party Γ.ρ → β) (i : Party Γ.ρ) (x : β) := @update _ (fun _ => β) (fun _ _ => propDecidable _) f i x
theorem setAt_eq {β : Type} (f : Party Γ.ρ → β) (i x) : setAt f i x = update f i x := by unfold setAt; congr; exact Subsingleton.elim ..
variable (R₀ Qa Qs Qr : ℕ)
/-- How `scheme₅` answers the moves, beside the further oracles. -/
def answer₅ : (x : Move (scheme₀ π D test)) → Config (scheme₅ π.toPrimitives D test) →
    Prog (Hash₀ π Γ) (Hashes₀ π Γ) (x.Reply × Config (scheme₅ π.toPrimitives D test))
  | .oracle z, g => (·, g) <$> call z
  | .step i run x, g => onOracles ((modelOn D test True True _ _ _ R₀ Qa Qs Qr).answer (.step i run x) g)
  | .ideal c x, g => onOracles ((modelOn D test True True _ _ _ R₀ Qa Qs Qr).answer (.ideal c x) g)
  | .corrupt _, g => pure (none, g)

section Step
variable (v : View π D test) (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π.toPrimitives Γ)
  {K : Option (Said₅ π.toPrimitives Γ × List (Note (types₅ Γ))) × Config (scheme₀ π D test) → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop}
  {K' : Option (Said₅ π.toPrimitives Γ × List (Note (types₅ Γ))) × Config (scheme₅ π.toPrimitives D test) → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop}
  (next : ∀ r (v' : View π D test) U', v'.Tidy C U' → Close π W a b U' n (fun ω => K (r, v'.real ω)) (K' (r, v'.fresh sk)))
/-- The rest of the game after the code `p` of a step, from the register `z`. -/
def realRest (K : _ × Config (scheme₀ π D test) → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop) (p : Code₅ π.toPrimitives Γ _) (z) (ω : Hid Γ) :=
  p.serve (realOp test v.w.Corrupt i run ω) ((((v.st i).1 run).2, (v.st i).2.2), z) >>= fun r : Ended π D =>
    K (some (r.1.1, notes r.1.1), (v.after i run x r).real ω)
variable (a b sk) in
def freshRest (K' : _ × Config (scheme₅ π.toPrimitives D test) → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop) (p : Code₅ π.toPrimitives Γ _) (z) :=
  p.serve (freshOp test v.w.Corrupt i run a b) ((((v.st i).1 run).2, (v.st i).2.2), z) >>= fun r : Ended π D =>
    K' (some (r.1.1, notes r.1.1), (v.after i run x r).fresh sk)
include next in
theorem rest_near {p} (z) (bad : ∀ l ∈ C, v.w.Corrupt l) (rest : ∀ l n, (l, n) ≠ (i, run) → ∀ κ : Kind Γ.ρ, κ.fee.run ((v.st l).1 n).1 ≤ bit U ((l, n), κ))
    (hp : ∀ κ : Kind Γ.ρ, Owes κ.mark p (bit U ((i, run), κ)) fun y m => κ.fee.run y.2.1 ≤ m) :
    Close π W a b U (n + 1) (realRest v i run x K p z) (freshRest a b sk v i run x K' p z) := by
  refine (code_near test _ i run hp _ fun r U' c d => next _ (v.after i run x r) U' ⟨fun l m => List.mem_cons_of_mem _ (bad l m), fun l n κ => ?_⟩).mono (fun _ j => j)
    (Nat.add_le_add_left (by unfold bit; split <;> omega) _)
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
theorem real_go (ω : Hid Γ) (y : Dig) (p : Code₅ π.toPrimitives Γ (Said₅ π.toPrimitives Γ × Option (Run π.toPrimitives Γ.ρ) × Folder)) (z) :
    (((fun r => ((r.1.1, notes r.1.1), ω.1 i, update (fun n => (ω.2 (i, n), (v.st i).1 n)) run (y, r.1.2.1, r.2.1), r.1.2.2, r.2.2)) <$>
      p.serve (operate₀ test i (ω.1 i) y run) (((v.st i).1 run).2, (v.st i).2.2)).serve ((scheme₀ π D test).link v.w.Corrupt i) z >>= fun r =>
      K (some r.1.1, ⟨v.w.add (.step i run x r.1.1.1 r.1.1.2), setAt (v.real ω).state i r.1.2, r.2⟩)) =
    realRest v i run x K p z (ω.1, update ω.2 (i, run) y) := by
  simp only [setAt_eq]
  rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left, realRest]
  refine congrArg₂ _ (congrArg (p.serve · _) (by funext x u; simp only [realOp, update_self])) (funext fun r => congrArg (fun s => K (_, ⟨_, s, _⟩)) ?_)
  funext l
  by_cases q : l = i
  · subst q
    simp only [update_self, View.after, Prod.mk.injEq, and_true, true_and]
    funext m; by_cases g : m = run <;> simp [g]
  · simp [View.after, View.real, q]
theorem fresh_step (hi : sk i = ((π.idKey (a i)).2, (π.kemKey (b i)).2)) (c) :
    onOracles (((scheme₅ π.toPrimitives D test).step i run x c ((v.fresh sk).state i)).serve
      ((scheme₅ π.toPrimitives D test).link (log₅ v.w).Corrupt i) v.z) >>= (fun r => K' (some r.1.1,
        ⟨(log₅ v.w).add (.step i run x r.1.1.1 r.1.1.2), setAt (v.fresh sk).state i r.1.2, r.2⟩)) =
    freshRest a b sk v i run x K' (control₅ i True True x ((v.st i).1 run).1 (v.st i).2.1) v.z := by
  have e (c : Crypt Γ π.toPrimitives) : (byKeys i (sk i) c).via (up (π := π) (Γ := Γ)) = byKeys i (sk i) c := by cases c <;> first | rfl | exact Gyre.Links.via_closed ..
  rw [corrupt_log₅, step_host, onOracles, via_map, via_serve, wired, serve_map]
  simp only [via_host, via_call, View.fresh, e, setAt_eq]
  rw [serve_serve_pair, Functor.map_map, Functor.map_map, bind_map_left, freshRest, hi]
  refine congrArg₂ _ rfl (funext fun r => congrArg K' ?_)
  have st : (fun l => (sk l, (v.after i run x r).st l)) = update (fun l => (sk l, v.st l)) i
      (((π.idKey (a i)).2, (π.kemKey (b i)).2), update (v.st i).1 run (r.1.2.1, r.2.1.1), r.1.2.2, r.2.1.2) := funext fun l => by
    by_cases q : l = i
    · subst q; simp [View.after, hi]
    · simp [View.after, q]
  rw [View.fresh, st]
  obtain ⟨⟨y, _⟩, _⟩ := r
  cases y <;> rfl
include next in
theorem step_near (tidy : v.Tidy C U) (c) : Close π W a b U (n + 3) (fun ω => ((scheme₀ π D test).step i run x c ((v.real ω).state i)).serve
      ((scheme₀ π D test).link v.w.Corrupt i) v.z >>= fun r => K (some r.1.1, ⟨v.w.add (.step i run x r.1.1.1 r.1.1.2), setAt (v.real ω).state i r.1.2, r.2⟩))
    (freshRest a b sk v i run x K' (control₅ i True True x ((v.st i).1 run).1 (v.st i).2.1) v.z) := by
  by_cases s : ¬ Starts x
  · refine ((rest_near v i run x next v.z tidy.1 (fun l n _ => tidy.2 l n) fun κ => (control_slots i s _ _ κ).mono (tidy.2 ..)).mono (fun _ j => j)
      (by omega)).congr (fun w _ => congrArg (val _ · _) ?_) rfl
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
  · refine ((Near.move (set · 0) (moved · · 0) (rest_near v i run x next (p := pure (.quiet, none, f)) z tidy.1 (rest U₀ fun _ m _ => m) fun κ =>
      .ret (m := 0) le_rfl (Nat.zero_le _))).mono (fun _ j => j) (by omega)).congr (fun w _ => ?_) (by rw [if_neg g])
    simp only [val_sample, g, false_and, if_false, mean_const]
  rw [not_not] at g
  refine Near.born (I' := fun w => Inv a b U₀ (w.1.1, w.2) ∧ w.1.2 ∈ w.2.1 ∧ w.2.2 (pt w.1.1 w.1.2) = none)
    (k := fun ω => call (R := Hashes₀ π Γ) (pt ω.1 ω.2) >>= fun y => go y (set ω.1 y)) (fun ω y => (ω, y)) (fun w _ => w.2.2)
    (fun w j => ⟨_, val_sample .., fun _ => val_le_one .., fun y q new => by
      rw [if_pos ⟨g, (j.keys i).1, q, fun u => by cases (new (.inr (.identity (w.1.1 i))) (u ▸ rfl)).symm.trans (j.keys i).2.1⟩]⟩)
    (fun _ _ _ _ q => (q rfl).elim) (fun w y j _ new => ⟨j.change subset_rfl (subset_insert ..) (fun _ _ q => q) fun _ _ => rfl, mem_insert_self .., new _ rfl⟩) ?_
  refine Near.born (I' := Inv a b U₁) (k := fun ω => go (ω.2 (i, run)) ω) (fun ω y => set ω.1 y) (fun w y => put w.2.2 (pt w.1.1 w.1.2) y)
    (fun w j => ⟨_, (val_new j.2.2 _).trans (by rfl), fun _ => val_le_one .., fun y _ _ =>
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
  · refine .right (val_same ?_) (seeds_near i (i, run) e.injective (fun _ => .inr rfl)
      (k' := fun s => freshRest a b sk v i run x K' (F <$> firstOn i keys f.count (s ∘ e.symm)) z) fun s U' h =>
      rest_near v i run x next z tidy.1 (rest U' fun t m => h t (.inl m.1)) fun κ => ?_)
    · rw [if_pos g, freshRest]
      refine (((((first_same i keys f.count).map F).serve _ _).left _).trans (.of_eq ?_))
      simp only [across, map_bind, bind_map_left, serve_seq, bind_assoc, freshRest]
      rw [serve_each (g := fun j => if Deals i (e j) then sample (Common.unif B32) else pure 0) fun j => by split <;> rfl, bind_map_left]; rfl
    · by_cases q : ∀ V, κ ≠ .seed V
      · exact ((firstOn_slots i keys _ _ κ q).mono (by rw [bit, if_pos (h _ (.inr rfl) q)])).map fun _ _ u => u
      · obtain ⟨V, rfl⟩ : ∃ V, κ = .seed V := by simpa using q
        exact .mapped (m := 0) ((Prog.Calls.none _ 0).of_le (by rintro (_ | _) u <;> exact u)) (Nat.zero_le _) fun _ => (run_le _).trans (by simp [Kind.fee, Fee.start])
end Step

variable (hsk : ∀ i ∉ C, sk i = ((π.idKey (a i)).2, (π.kemKey (b i)).2))
include hsk in
theorem move_near (x : Move (scheme₀ π D test)) (v : View π D test) (tidy : v.Tidy C U) {K K'}
    (next : ∀ r (v' : View π D test) U', v'.Tidy C U' → Close π W a b U' n (fun ω => K (r, v'.real ω)) (K' (r, v'.fresh sk))) :
    Close π W a b U (n + (x.isOracle.toNat + 3 * (x matches .step .. | .ideal _ (.coins ..)).toNat))
      (fun ω => (model₀ π D test R₀ Qa Qs Qr).answer x (v.real ω) >>= K) (answer₅ R₀ Qa Qs Qr x (v.fresh sk) >>= K') := by
  have still {k r} : Close π W a b U (n + k) (fun ω => K (r, v.real ω)) (K' (r, v.fresh sk)) := (next r v U tidy).mono (fun _ j => j) le_self_add
  cases x with
  | oracle z => simp only [Model.answer, answer₅, bind_map_left]; exact read z 1 (fun _ => rfl) fun r => next r v U tidy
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
    · refine .of_eq (fun ω => ?_) ?_ (draw (pure ()) fun c _ => step_near v i run y next tidy c)
      · rw [Model.answer, if_pos (by exact ok)]; simp only [bind_assoc, pure_bind]; rfl
      · rw [answer₅, Model.answer, if_pos (by rwa [View.fresh, corrupt_log₅, started_log₅])]
        simp only [onOracles, via_bind, via_sample, via_pure, bind_assoc, pure_bind]
        exact congrArg _ (funext fun c => fresh_step v i run y (hsk i fun m => ok.1 (tidy.1 i m)) c)
    · exact .of_eq (fun ω => by rw [Model.answer, if_neg (by exact ok)]; rfl)
        (by rw [answer₅, Model.answer, if_neg (by rwa [View.fresh, corrupt_log₅, started_log₅])]; rfl) still
include hsk in
theorem play_near {p : Prog (Move (scheme₀ π D test)) Move.Reply α} {q m : ℕ} (hq : Law.Calls Move.isOracle p q)
    (hm : Law.Calls (· matches .step .. | .ideal _ (.coins ..)) p m) (v : View π D test) (tidy : v.Tidy C U) {K K'}
    (next : ∀ r (v' : View π D test) U', Close π W a b U' 0 (fun ω => K (r, v'.real ω)) (K' (r, v'.fresh sk))) :
    Close π W a b U (q + 3 * m) (fun ω => p.serve (model₀ π D test R₀ Qa Qs Qr).answer (v.real ω) >>= K) (p.serve (answer₅ R₀ Qa Qs Qr) (v.fresh sk) >>= K') := by
  induction p using Prog.induction_do generalizing q m v U with
  | hp r => exact (next r v U).mono (fun _ j => j) (Nat.zero_le _)
  | hs γ l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc]
    exact draw l fun c hc => ih c (hq c hc) (hm c hc) v tidy
  | hc x f ih =>
    simp only [serve_seq, serve_call, bind_assoc]
    have h₁ := hq.1; have h₂ := hm.1
    refine .mono (move_near R₀ Qa Qs Qr hsk x v tidy fun r v' U' t => ih r (hq.2 r) (hm.2 r) v' t) (fun _ j => j) ?_
    beta_reduce at h₂ ⊢; omega

end Glaze.Game.Generated.Secret
