import RimeCapped.Keygen.Proof.KemClosed
import RimeCapped.Keygen.Proof.PrfNine
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Prf
open Classical Function Shared.Games Shared.GamesRime Common RimeCapped.Keygen.Hops.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
def keyLaw (ι : Type) [Fintype ι] : PMF (ι → Key) := unif (ι → Key)
def keyHost {ι : Type} (F : Prf) (c : ι × Use) (K : ι → Key) : Closed (c.2.Ans × (ι → Key)) := pure (F.use (K c.1) c.2, K)
theorem prfs_true (ι : Type) [Fintype ι] (F : Prf) : prfs ι F true = .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    (((), ·) <$> sample (keyLaw ι)) (keyHost F) fun b _ => pure b := rfl
theorem mix_keys {ι : Type} (ν : (z : Z) → PMF (V z)) [Fintype ι] (idx : Z → Option ι)
    (N : Key → (z : Z) → V z → V z) (inj : ∀ z z' i, idx z = some i → idx z' = some i → z = z')
    (law : ∀ z i, idx z = some i → ((unif Key).bind fun y => (ν z).map (N y z)) = ν z) (p : Prog Z V α) :
    ((keyLaw ι).bind fun x => lazy ν (p.via fun z => (fun v => (idx z).elim v fun i => N (x i) z v) <$> call z) fun _ => none) =
      lazy ν p fun _ => none := mix ν idx N inj law p
def keyAt : Ora T ⊕ Cell G → Option (HiddenKey G)
  | .inr (.rootKey a) => if h : Honest a then some (.inl ⟨a, h⟩) else none
  | .inr (.pairKey a j) => if h : Honest a ∧ Honest j ∧ G.pairs ∧ a < j then some (.inr (.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩)) else none
  | .inr (.root a) => if a = ld then some (.inr (.inr ())) else none
  | _ => none
def keyPut (y : Key) : (z : Ora T ⊕ Cell G) → Below T z → Below T z
  | .inr (.rootKey _), v => (y, v.2) | .inr (.pairKey ..), _ => y | .inr (.root _), _ => y | _, v => v
def keyMix (K : HiddenKey G → Key) (z : Ora T ⊕ Cell G) (v : Below T z) : Below T z := (keyAt ld z).elim v fun i => keyPut (K i) z v
def cellOf : HiddenKey G → Ora T ⊕ Cell G
  | .inl a => .inr (.rootKey a) | .inr (.inl x) => .inr (.pairKey x.1.1 x.1.2) | .inr (.inr _) => .inr (.root ld)
theorem keys_mix [Fintype (HiddenKey G)] (p : Low T Bool) :
    ((keyLaw (HiddenKey G)).bind fun K => lazy (lawBelow T) (p.via fun z => keyMix ld K z <$> call z) fun _ => none) =
      lazy (lawBelow T) p fun _ => none := by
  have f {z : Ora T ⊕ Cell G} {i} (h : keyAt ld z = some i) : z = cellOf ld i := by
    unfold keyAt at h; split at h
    · split_ifs at h; cases h; rfl
    · split_ifs at h; cases h; rfl
    · split_ifs at h with c; cases h; rw [c]; rfl
    · cases h
  refine mix_keys _ (keyAt ld) keyPut (fun z z' i h h' => (f h).trans (f h').symm) (fun z i h => ?_) p
  have c : ((unif Key).bind fun y => (unif Key).map fun _ => y) = unif Key :=
    (congrArg _ (funext fun y => PMF.map_const _ y)).trans (PMF.bind_pure _)
  obtain rfl := f h
  rcases i with a | x | _
  · change ((unif Key).bind fun y => (unif (Key × Key)).map fun v => (y, v.2)) = unif (Key × Key)
    rw [unif_pair]
    simp only [PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
  · exact c
  · exact c
def keyed (K : HiddenKey G → Key) : (y : HiddenKey G × Use ⊕ Ora T ⊕ Cell G) → Low T (Two (fun c : HiddenKey G × Use => c.2.Ans) (Below T) y)
  | .inl c => pure (G.W.prf.use (K c.1) c.2) | .inr z => call z
theorem serve_keyed (K : HiddenKey G → Key) (p : PrfLow T α) :
    p.serve (beneath (Below T) (keyHost G.W.prf)) K = (·, K) <$> p.via (keyed K) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    rcases y with c | z
    · exact ih _
    · exact congrArg (Prog.ask z) (funext ih)
def withKeys (g : Whole T) (K : HiddenKey G → Key) : Whole T := fun z => keyMix ld K z (g z)
def underF (g : Whole T) (K : HiddenKey G → Key) : Whole T
  | .inr (.own a u) => if h : Honest a then G.W.prf.use (K (.inl ⟨a, h⟩)) u else g (.inr (.own a u))
  | .inr (.both a j u) => if h : Honest a ∧ Honest j ∧ G.pairs ∧ a < j then
      G.W.prf.use (K (.inr (.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩))) u else g (.inr (.both a j u))
  | z => g z
theorem fixed_random (g : Whole T) (K : HiddenKey G → Key) (p : Low T α) :
    fixed g ((p.via toRandom).via (keyed K)) = fixed (underF g K) p := by
  rw [Kem.via_via]
  refine fixed_via g _ (fun z => ?_) p
  rcases z with z | z
  · rfl
  · cases z
    case own => simp only [toRandom, underF]; split_ifs <;> rfl
    case both => simp only [toRandom, underF]; split_ifs <;> rfl
    all_goals rfl
def Valid (s : Box' T) : Prop := ∀ a j, (s.sent a j).isSome → Honest a ∧ Honest j ∧ a < j
theorem leaves_and {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem leaves_mono {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p := by
  have := leaves_bind (P' := P') h (f := Pure.pure) u; rwa [bind_pure] at this
theorem valid_steps (lv : ℕ) {s : Box' T} (v : Valid s) (x : Op T) : Leaves (fun r => Valid r.2) (answer C' ld lv x s) := by
  by_cases n : ∀ a j W y, x ≠ .send a j W y
  · exact leaves_mono (answer_steps C' ld lv s x) fun r u a j => by rw [stepped_sent ld s u n]; exact v a j
  simp only [ne_eq, not_forall, not_not] at n
  obtain ⟨a, j, W, y, rfl⟩ := n
  change Leaves _ (refuse ..)
  unfold refuse; split_ifs
  · exact v
  refine leaves_bind (leaves_and (moves_send C' ld lv s a j W y) (send_pair C' ld lv s a j W y)) fun
    | none, _ => v
    | some r, u => fun a' j' w => ?_
  obtain ⟨-, -, z, e⟩ := u.1 r rfl
  change (r.2.sent a' j').isSome at w
  rw [e] at w
  by_cases c : a' = a
  · subst c
    by_cases c' : j' = j
    · subst c'; exact u.2 r rfl
    · exact v _ _ (by simpa [update_of_ne c'] using w)
  · exact v _ _ (by simpa [update_of_ne c] using w)
theorem tries_valid {s : Box' T} (v : Valid s) (f : ℕ → Dig → OptionT (Prog Z V) (Option (Tried G × Pair))) :
    Leaves (fun r => Valid r.2) (triesWith ld f s) := by
  unfold triesWith; split_ifs
  · exact v
  split
  · exact leaves_map _ fun | none => v | some _ => v
  · exact v
variable (g : Whole T) (K : HiddenKey G → Key)
theorem near_keys (s : Box' T) : Near' (byTable (withKeys ld g K)) (byTable (underF g K)) 9 10 s :=
  ⟨fun _ => rfl, fun c h => by cases c <;> first | rfl | exact (h trivial).elim, by decide, fun _ _ _ => by omega⟩
theorem like_star {ρ ρ' : Route T V} {f : α → β} {s : Box' T} {a : Party G} {p : Act T α} {p' : Act T β} (h : Honest a → Like ρ ρ' f p p') :
    Like ρ ρ' f (discard (starOf s a) >>= fun _ => p) (discard (starOf s a) >>= fun _ => p') := by
  rw [starOf_eq]
  cases e : starAt s a with
  | none => rfl
  | some m => exact h (star_at e).1
theorem helps_keys {s : Box' T} (v : Valid s) : Helps (byTable (withKeys ld g K)) (byTable (underF g K)) 9 10 s s.sent := by
  have e (a) (h : Honest a) : withKeys ld g K (.inr (.rootKey a)) = (K (.inl ⟨a, h⟩), (g (.inr (.rootKey a))).2) := by
    simp [withKeys, keyMix, keyAt, h, keyPut]
  refine ⟨fun _ _ => .rfl, fun a => ⟨fun k => ((g (.inr (.rootKey a))).1, k.2), fun _ => rfl, like_star fun h => ?_⟩, fun a u => ?_, fun a j u => ?_⟩
  · change (pure (some (_, (withKeys ld g K (.inr (.rootKey a))).2)) : Closed _) = pure (some _)
    rw [e a h]; rfl
  · change Like _ _ _ (_ <$> (_ >>= _)) _
    rw [_root_.map_bind]
    refine like_star fun h => ?_
    change (pure (some (G.W.prf.use (withKeys ld g K (.inr (.rootKey a))).1 u)) : Closed _) = pure (some (underF g K (.inr (.own a u))))
    rw [e a h]; simp only [underF, h, ↓reduceDIte]
  · unfold bothF must
    by_cases p : G.pairs
    swap
    · simp only [p]; rfl
    simp only [p, ↓reduceIte, show ¬ 10 ≤ 9 by decide, le_refl, pairKeyOf, show 7 ≤ 9 by decide, put]
    cases q : s.sent a j with
    | none => rfl
    | some x =>
      have w := v a j (by rw [q]; rfl)
      change (pure (some (G.W.prf.use (withKeys ld g K (.inr (.pairKey a j))) u)) : Closed _) = pure (some (underF g K (.inr (.both a j u))))
      simp [withKeys, keyMix, keyAt, keyPut, underF, w, p]
def after (k : Pair → OptionT (Prog Z V) (Option (Tried G × Pair))) : Option Pair → OptionT (Prog Z V) (Option (Tried G × Pair))
  | none => pure none
  | some E => k E
def passed (r : Fin 64) (seen : List G.Samples) (E : Pair) (next : List G.Samples → OptionT (Prog Z V) (Option (Tried G × Pair))) (x : G.Samples) :
    OptionT (Prog Z V) (Option (Tried G × Pair)) := if G.check E x then pure (some ((r, seen ++ [x]), E)) else next (seen ++ [x])
omit g K in
theorem triesBy_cons (lab lab' : Fin 64 → Prog Z V Dig) (str : Dig → Prog Z V Strings) (tape : Dig → Prog Z V Tape) (r l used seen) :
    triesBy (G := G) lab lab' str tape (r :: l) used seen =
    OptionT.lift (lab r) >>= fun x => if x ∈ used then failure else OptionT.lift (str x) >>= fun y =>
      after (fun E => OptionT.lift (lab' r) >>= fun x' => if x' ∈ x :: used then failure else OptionT.lift (tape x') >>= fun y' =>
        passed r seen E (triesBy (G := G) lab lab' str tape l (x' :: x :: used)) (G.samples y')) (G.draw y) := rfl
omit g K in
theorem triesOf_cons (key : Key) (sid : Dig) (r l used seen) : triesOf (T := T) C' key sid (r :: l) used seen =
    up (base (.h (.piece sid C' r))) >>= fun x => must (x ∉ used) >>= fun _ =>
      after (fun E => up (base (.h (.check sid C' r))) >>= fun x' => must (x' ∉ x :: used) >>= fun _ =>
        passed r seen E (triesOf C' key sid l (x' :: x :: used)) (G.samples (G.W.prf.use key (.check x'))))
        (G.draw (G.W.prf.use key (.piece x))) := rfl
omit g K in
theorem triesBy_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (lab lab' : Fin 64 → Prog Z V Dig) (str : Dig → Prog Z V Strings)
    (tape : Dig → Prog Z V Tape) (l used seen) : (triesBy (G := G) lab lab' str tape l used seen).run.via r =
      (triesBy (G := G) (fun i => (lab i).via r) (fun i => (lab' i).via r) (fun x => (str x).via r) (fun x => (tape x).via r) l used seen).run := by
  induction l generalizing used seen with
  | nil => rfl
  | cons i l ih =>
    simp only [triesBy_cons, OptionT.run_bind, OptionT.run_lift, Option.elimM, Hop.via_bind, LawfulMonad.bind_assoc, pure_bind, Option.elim]
    refine congrArg _ (funext fun x => ?_)
    split_ifs
    · rfl
    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, Hop.via_bind, LawfulMonad.bind_assoc, pure_bind, Option.elim]
    refine congrArg _ (funext fun y => ?_)
    cases G.draw y
    · rfl
    simp only [after, OptionT.run_bind, OptionT.run_lift, Option.elimM, Hop.via_bind, LawfulMonad.bind_assoc, pure_bind, Option.elim]
    refine congrArg _ (funext fun x' => ?_)
    split_ifs
    · rfl
    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, Hop.via_bind, LawfulMonad.bind_assoc, pure_bind, Option.elim]
    refine congrArg _ (funext fun y' => ?_)
    simp only [passed]; split_ifs
    · rfl
    · exact ih ..
omit g K in
theorem triesOf_eq (key : Key) (sid : Dig) (l used seen) : triesOf (T := T) C' key sid l used seen =
    triesBy (G := G) (fun r => base (.h (.piece sid C' r))) (fun r => base (.h (.check sid C' r))) (fun x => pure (G.W.prf.use key (.piece x)))
      (fun x => pure (G.W.prf.use key (.check x))) l used seen := by
  induction l generalizing used seen with
  | nil => rfl
  | cons i l ih =>
    rw [triesOf_cons, triesBy_cons]
    refine congrArg _ (funext fun x => ?_)
    by_cases c : x ∈ used
    · rw [must, if_pos c, if_neg (not_not.2 c)]; rfl
    rw [must, if_neg c, if_pos c, pure_bind]
    refine congrArg (after · (G.draw (G.W.prf.use key (.piece x)))) (funext fun E => congrArg _ (funext fun x' => ?_))
    by_cases c' : x' ∈ x :: used
    · rw [must, if_pos c', if_neg (not_not.2 c')]; rfl
    · rw [must, if_neg c', if_pos c', pure_bind, funext (ih (x' :: x :: used))]; rfl
theorem tries_keys (sid : Dig) (l used seen) : fixed (withKeys ld g K) (triesOf C' (K (.inr (.inr ()))) sid l used seen).run =
    fixed g ((triesBy (G := G) (fun r => kemSide (base (.h (.piece sid C' r)))) (fun r => kemSide (base (.h (.check sid C' r))))
      (fun x => call (Sum.inl (Sum.inr (Sum.inr ()), Use.piece x))) (fun x => call (Sum.inl (Sum.inr (Sum.inr ()), Use.check x)))
      l used seen).run.via (keyed K)) := by
  rw [triesOf_eq, ← fixed_table, ← fixed_table g, triesBy_via, triesBy_via, triesBy_via]; rfl
theorem real_step {s : Box' T} (v : Valid s) (x : Op T) :
    fixed (withKeys ld g K) (withTries ld (answer C' ld 9) (pieceBy C' fun _ _ => cell (.root ld)) x s) =
      fixed g ((prfAnswer C' ld x s).via (keyed K)) := by
  by_cases n : x = .tries
  · subst n
    simp only [withTries, prfAnswer, triesWith]
    split_ifs
    · rfl
    split
    · rw [Hop.via_map, fixed_map, fixed_map, ← tries_keys C' ld]
      congr 1
      have e : withKeys ld g K (.inr (.root ld)) = K (.inr (.inr ())) := by simp [withKeys, keyMix, keyAt, keyPut]
      simp only [pieceBy, up, OptionT.run_bind, OptionT.run_lift, Option.elimM, LawfulMonad.bind_assoc, pure_bind, Option.elim, fixed_bind]
      exact (PMF.pure_bind ..).trans (by rw [e])
    · rfl
  · have e : prfAnswer C' ld x s = (answer C' ld 10 x s).via toRandom := by cases x <;> first | rfl | exact (n rfl).elim
    rw [withTries_ne _ _ _ n, e, fixed_random, ← fixed_table, ← fixed_table (underF g K),
      high_like C' ld (near_keys ld g K s) (by decide) (fun _ => rfl) (fun _ _ => rfl) (helps_keys ld g K v) x n]
theorem side_keyed (p : Low T α) : (kemSide p).via (keyed K) = p := (side_via p).trans (Kem.via_call p)
theorem spare_le [Fintype (HiddenKey G)] (n : ∀ x, Countable (T.A x)) (c : Win T) (B : Caller T) :
    (spare C' ld c).chance B ≤ (prfs (HiddenKey G) G.W.prf true).chance ((toPrf T c C' ld).run B) := by
  have := count_below n
  rw [prfs_true, comp_closed, spare, on_mix _ _ (keys_mix ld)]
  have fx {α : Type} (g : Whole T) (K) (p : Low T α) : fixed g (p.via fun z => keyMix ld K z <$> call z) = fixed (withKeys ld g K) p :=
    fixed_via g _ (fun _ => rfl) p
  refine on_le _ (fun _ s t => s = t ∧ Valid s.1) (fun g F F' u => ?_) (fun g x s t F F' r u => ?_) (fun g a s t r => ?_) B
  · refine Cpl.same (keyLaw (HiddenKey G)) (fun K => Cpl.same (unif (Key × Dig × Mat)) fun x =>
      .pure (Rel := fun a b : Unit × Box' T × (HiddenKey G → Key) => a = b ∧ Valid a.2.1) ⟨by rfl, fun _ _ e => by cases e⟩) F F' ?_
    rintro a _ ⟨rfl, e⟩; exact u _ _ _ ⟨rfl, e⟩
  · obtain ⟨rfl, v⟩ := r
    simp only [Law.nest, toPrf, serve_keyed, fixed_map, fx, avg_map]
    erw [fixed_map, fixed_map]
    rw [← real_step C' ld g s.2 v, avg_map, avg_map]
    refine avg_le_avg fun a e => u _ _ _ ⟨rfl, ?_⟩
    refine Lifted.leaves_fixed _ (P := fun r => Valid r.2) ?_ a e
    by_cases n : x = .tries
    · subst n; exact tries_valid ld v _
    · rw [withTries_ne _ _ _ n]; exact valid_steps C' ld 9 v x
  · obtain ⟨rfl, -⟩ := r
    simp only [toPrf, serve_keyed, side_keyed, fx]
    erw [bind_map_left]
    change _ ≤ fixed g (boxLast c a s.1 >>= pure) true
    rw [bind_pure, ← fixed_table, ← fixed_table g, last_via (ρ := byTable (withKeys ld g s.2)) (ρ' := byTable g) fun _ => rfl]
end RimeCapped.Keygen.Hops.Prf
