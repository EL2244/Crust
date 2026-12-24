import Rime.Estimates.Repair.Proof.KeyGeneration.PrfReal
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
variable (g : Whole T) (K : HiddenKey G → Key)
attribute [local irreducible] gaussianSample
def after (G : Setting) (r : Fin 64) (next : OptionT (Prog Z V) (Option (Fin 64 × Pair))) : Option Pair → OptionT (Prog Z V) (Option (Fin 64 × Pair))
  | none => pure none
  | some E => if G.t < G.n ∨ G.redraw (scaled E) then pure (some (r, E)) else next
omit g K in
theorem triesBy_cons (lab : Fin 64 → Prog Z V Dig) (str : Dig → Prog Z V Strings) (r l used) : triesBy (G := G) lab str (r :: l) used =
    OptionT.lift (lab r) >>= fun x => if x ∈ used then failure else OptionT.lift (str x) >>= fun y =>
      after G r (triesBy (G := G) lab str l (x :: used)) (G.dist.draw y) := rfl
omit g K in
theorem triesOf_cons (key : Key) (sid : Dig) (r l used) : triesOf (T := T) C' key sid (r :: l) used =
    up (base (.h (.piece sid C' r))) >>= fun x => must (x ∉ used) >>= fun _ =>
      after G r (triesOf C' key sid l (x :: used)) (G.dist.draw (G.W.prf.use key (.piece x))) := rfl
omit g K in
theorem triesBy_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (lab : Fin 64 → Prog Z V Dig) (str : Dig → Prog Z V Strings) (l used) :
    (triesBy (G := G) lab str l used).run.via r = (triesBy (G := G) (fun i => (lab i).via r) (fun x => (str x).via r) l used).run := by
  induction l generalizing used with
  | nil => rfl
  | cons i l ih =>
    simp only [triesBy_cons, OptionT.run_bind, OptionT.run_lift, Option.elimM, Hop.via_bind, LawfulMonad.bind_assoc, pure_bind, Option.elim]
    refine congrArg _ (funext fun x => ?_)
    split_ifs
    · rfl
    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, Hop.via_bind, LawfulMonad.bind_assoc, pure_bind, Option.elim]
    refine congrArg _ (funext fun y => ?_)
    cases G.dist.draw y
    · rfl
    · simp only [after]; split_ifs
      · rfl
      · exact ih _
omit g K in
theorem triesOf_eq (key : Key) (sid : Dig) (l used) : triesOf (T := T) C' key sid l used =
    triesBy (G := G) (fun r => base (.h (.piece sid C' r))) (fun x => pure (G.W.prf.use key (.piece x))) l used := by
  induction l generalizing used with
  | nil => rfl
  | cons i l ih =>
    simp only [triesOf_cons, triesBy_cons, must, ← ih]
    refine congrArg _ (funext fun x => ?_)
    by_cases c : x ∈ used
    · rw [if_pos c, if_neg (not_not.2 c)]; rfl
    · rw [if_neg c, if_pos c, pure_bind]; rfl
theorem tries_keys (sid : Dig) (l used) : fixed (withKeys g K) (triesOf C' (K (.inr (.inr ()))) sid l used).run =
    fixed g ((triesBy (G := G) (fun r => kemSide (base (.h (.piece sid C' r))))
      (fun x => call (Sum.inl (Sum.inr (Sum.inr ()), Use.piece x))) l used).run.via (keyed K)) := by
  rw [triesOf_eq, ← fixed_table, ← fixed_table g, triesBy_via, triesBy_via, triesBy_via]
  rfl
theorem tries_spare (s : Box' T) (key : Key) (sid : Dig) (l used) :
    (triesOf (T := T) C' key sid l used).run.via (spare C' ld s) = (triesOf C' key sid l used).run := by
  rw [triesOf_eq, triesBy_via, ← triesOf_eq]
  have e1 : (fun r : Fin 64 => ((base (.h (.piece sid C' r)) : Low T Dig).via (spare C' ld s))) = fun r => base (.h (.piece sid C' r)) :=
    funext fun r => via_call1 _ _
  rw [e1, triesOf_eq]; rfl
theorem tries_real {s : Box' T} (cov : Cov C' ld) :
    fixed (withKeys g K) ((answer C' ld 9 .tries s).via (spare C' ld s)) = fixed g ((prfAnswer C' ld .tries s).via (keyed K)) := by
  have run_up {β γ : Type} (q : Low T β) (f : β → Act T γ) : (up q >>= f).run = q >>= fun a => (f a).run := by
    simp only [up, OptionT.run_bind, OptionT.run_lift, Option.elimM, LawfulMonad.bind_assoc, pure_bind, Option.elim]
  rw [tries_eq]
  simp only [prfAnswer, triesWith, show ¬ 10 ≤ 9 by decide, ↓reduceIte]
  by_cases c : s.lost ∨ s.won
  · simp only [c, ↓reduceIte]; rfl
  simp only [c, ↓reduceIte]
  split
  · rename_i m y hp hm hy
    obtain ⟨-, hmade, ms, hms, hmm⟩ := starAt_some hm
    have he : hidAt C' 9 s (.piece y.2.2.1 C') (fun _ => m) 0 = up (cell (.hid (.piece y.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr m : Key ⊕ ℕ) else .inl 0))) := by
      simp [hidAt, Stem.places, cov.hc, must, hmade]
    have pc : C' = C' ∧ PieceCanon ld s y.2.2.1 ([C'].map fun C => if C ∈ cover C' then (Sum.inr m : Key ⊕ ℕ) else .inl 0) := ⟨rfl, cov.hl, ⟨y, hy, rfl⟩, ms, hms, by rw [hmm]; simp [cov.hc]⟩
    rw [he]
    simp only [Hop.via_map, fixed_map]
    congr 1
    rw [run_up, Hop.via_bind, via_cell1]
    rw [show spare C' ld s (.inr (.hid (.piece y.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr m : Key ⊕ ℕ) else .inl 0))) = (do
      let k ← cell (sparePiece (G := G)); let w ← cell (.hid (.piece y.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr m : Key ⊕ ℕ) else .inl 0)); pure (k, w.2)) from if_pos pc]
    change fixed (withKeys g K) ((triesOf C' (withKeys g K (.inr sparePiece)) y.2.2.1 (List.finRange 64) []).run.via (spare C' ld s)) = _
    rw [withKeys_piece, tries_spare, tries_keys]
  · rfl
theorem real_step {s : Box' T} (v : Valid s) (cov : Cov C' ld) (x : Op T) :
    fixed (withKeys g K) ((answer C' ld 9 x s).via (spare C' ld s)) = fixed g ((prfAnswer C' ld x s).via (keyed K)) := by
  have tab (p : Low T (x.Reply × Box' T)) : fixed (withKeys g K) (p.via (spare C' ld s)) = fixed (fun _ => ()) (p.via (spareBy C' ld g K s)) := by
    rw [← fixed_table, Kem.via_via]; rfl
  by_cases n : x = .tries
  · subst n; exact tries_real C' ld g K cov
  have e : prfAnswer C' ld x s = (answer C' ld 10 x s).via toRandom := by cases x <;> first | rfl | exact (n rfl).elim
  have kem (m) : spareBy C' ld g K s (.inr (.kem m)) = byTable (underF g K) (.inr (.kem m)) := by
    show (cell (.kem m)).via (byTable (withKeys g K)) = _
    rw [via_cell1]
    show pure (withKeys g K (.inr (.kem m))) = pure (underF g K (.inr (.kem m)))
    rw [withKeys_off g K (c := .kem m) (fun i q => by rcases i with _ | _ | _ <;> cases q)]; rfl
  have enc (a j) : spareBy C' ld g K s (.inr (.enc a j)) = byTable (underF g K) (.inr (.enc a j)) := by
    show (cell (.enc a j)).via (byTable (withKeys g K)) = _
    rw [via_cell1]
    show pure (withKeys g K (.inr (.enc a j))) = pure (underF g K (.inr (.enc a j)))
    rw [withKeys_off g K (c := .enc a j) (fun i q => by rcases i with _ | _ | _ <;> cases q)]; rfl
  rw [tab, e, fixed_random, ← fixed_table (underF g K),
    high_like C' ld (near_keys C' ld g K s v) (by decide) kem enc (helps_keys C' ld g K v cov) x n]
theorem side_keyed (p : Low T α) : (kemSide p).via (keyed K) = p := (side_via p).trans (Kem.via_call p)
theorem spare_le [Fintype (HiddenKey G)] (n : ∀ x, Countable (T.A x)) (cov : Cov C' ld) (c : Win) (B : Caller T) :
    (spareGame C' ld c).chance B ≤ (prfs (HiddenKey G) G.W.prf true).chance ((toPrf T c C' ld).run B) := by
  have := count_below n
  rw [prfs_true, comp_closed, spareGame, on_mix _ _ keys_mix]
  have fx {α : Type} (g : Whole T) (K) (p : Low T α) : fixed g (p.via fun z => keyMix K z <$> call z) = fixed (withKeys g K) p := by
    refine fixed_via g _ (fun z => ?_) p
    rcases z with z | z
    · change PMF.pure (keyMix K (.inl z) (g (.inl z))) = PMF.pure (g (.inl z))
      simp only [keyMix, keyAt_none (T := T) (z := .inl z) (fun i e => by cases e)]; rfl
    · rfl
  refine on_le _ (fun _ s t => s = t ∧ Valid s.1) (fun g F F' u => ?_) (fun g x s t F F' r u => ?_) (fun g a s t r => ?_) B
  · refine Cpl.same (keyLaw (HiddenKey G)) (fun K => Cpl.same (unif (Key × Dig × Mat)) fun x =>
      .pure (Rel := fun a b : Unit × Box' T × (HiddenKey G → Key) => a = b ∧ Valid a.2.1) ⟨by rfl, Valid.of_none rfl rfl rfl⟩) F F' ?_
    rintro a _ ⟨rfl, e⟩; exact u _ _ _ ⟨rfl, e⟩
  · obtain ⟨rfl, v⟩ := r
    simp only [Law.nest, toPrf, serve_keyed, fixed_map, fx, avg_map]
    erw [fixed_map, fixed_map]
    rw [← real_step C' ld g s.2 v cov, avg_map, avg_map]
    refine avg_le_avg fun a e => u _ _ _ ⟨rfl, ?_⟩
    exact Lifted.leaves_fixed _ (P := fun r => Valid r.2) (leaves_via _ (valid_steps C' ld 9 v x)) a e
  · obtain ⟨rfl, -⟩ := r
    simp only [toPrf, serve_keyed, side_keyed, fx]
    erw [bind_map_left]
    change _ ≤ fixed g (boxLast c a s.1 >>= pure) true
    rw [bind_pure, ← fixed_table, ← fixed_table g, last_via (ρ := byTable (withKeys g s.2)) (ρ' := byTable g) fun _ => rfl]
end Rime.Estimates.Repair.Still.Keygen.Prf
