import RangeKeys.Proof.FullLate
/-! # Each move is answered alike, and so is the run -/
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Dealing G} {Ev : Ending G → Prop} {α β : Type} (E : Fin G.f ↪ Party G) (T : (z : Side G X ⊕ SeedCell G) → Near3 G X z)
  (a : Rho × Mat) (sk : Party G → G.Γ.SK) (B : Bits X)

/-- Code on the box and code on a table of its own give one result and one table. -/
def Twin (p : OnSeeds G X α) (p' : StateT (Shown G X) (Lower G X) α) : Prop :=
  ∀ u s, (lawWith (nameHost T) p u).map (·, s) = lawWith (evR T a sk B) (p' u) s
theorem law_side (z : Side G X) (u) : lawWith (nameHost T) (side z) u = .pure (T (.inl z), u) := lawWith_call ..
theorem law_ownR (z : Own G X) (s) : lawWith (evR T a sk B) (own z) s = .pure (gO T B z, s) := lawWith_call ..
/-- The vector and opening of a lot. -/
def pairIn (e : Label G) : Pair × Op := (X.shape e.2.2 (lotIn T e).1, (lotIn T e).2)
/-- The bits for a lot's vector are those of its cell. -/
def Agrees : Prop := ∀ e, (B e (pairIn T e).1).1 = (lotIn T e).1
variable {T a sk B}
theorem twin_pure (x : α) : Twin T a sk B (pure x) (pure x) := fun u s => PMF.pure_map (·, s) (x, u)
theorem twin_bind {p : OnSeeds G X α} {p'} {f : α → OnSeeds G X β} {f'} (h : Twin T a sk B p p') (h' : ∀ x, Twin T a sk B (f x) (f' x)) :
    Twin T a sk B (p >>= f) (p' >>= f') := fun u s => by
  show _ = lawWith _ (p' u >>= fun y => f' y.1 y.2) s
  rw [lawWith_seq, lawWith_seq, ← h u s, PMF.map_bind, PMF.bind_map]
  exact congrArg _ (funext fun y => h' y.1 y.2 s)
theorem twin_each {n : ℕ} {f : Fin n → OnSeeds G X α} {f'} (h : ∀ i, Twin T a sk B (f i) (f' i)) :
    Twin T a sk B (each n f) (each n f') := by
  induction n with
  | zero => exact twin_pure _
  | succ n ih => exact twin_bind (h 0) fun _ => twin_bind (ih fun i => h i.succ) fun _ => twin_pure _
theorem twin_share (hB : Agrees T B) (e : Label G) (l : Party G) :
    Twin T a sk B (seeded E (.seedShare e l)) (seedShare E e l (pairIn T e)) := fun u s => by
  show ((nameHost T (.inl (.show e)) u).bind _).map _ = _
  simp only [nameHost, seedShare, PMF.bind_map, PMF.map_bind]
  have one (σ : Op) : (lawWith (nameHost T) (side (.seed e) >>= fun v => pure (through E σ v l))
      (update u e (some (σ, lotIn T e)))).map (·, s) =
      lawWith (evR T a sk B) (own (.bits e (pairIn T e).1) >>= fun b => own (.seed e) >>= fun v =>
        pure (through E σ v l, update u e (some (σ, b.1, (pairIn T e).2)))) s := by
    rw [lawWith_seq, lawWith_seq, law_side T (.seed e), law_ownR T a sk B (.bits e _), PMF.pure_bind, PMF.pure_bind, lawWith_seq,
      law_ownR T a sk B (.seed e), PMF.pure_bind]
    simp only [gO, hB e]
    exact PMF.pure_map ..
  cases u e with
  | none => exact congrArg _ (funext one)
  | some z => exact (PMF.pure_bind ..).trans (one z.1)
variable (T a sk B)
theorem law_coins (e : Label G) (u) : lawWith (nameHost T) (seededPt (.coins e)) u = .pure (coinsAt T e, u) :=
  (PMF.pure_bind ..).trans (PMF.pure_bind ..)
def spareOf (κ : Fin G.U) (l : Party G) (d : Deal G) : Party G → Lot G → Dealt × Pair × Op := fun i b =>
  if i ∉ G.C ∧ d.Spare i b then ((coinsAt T (κ, i, b)).share l, pairIn T (κ, i, b)) else 0
theorem law_spares (κ l) (s : RangeKeys.State G) : lawWith (evR T a sk B) (move (.ask κ l .spares)) s =
    .pure (((s.proc κ l).deal.bind fun d => if l ∉ G.C ∧ s.HoldsDeal κ l d then some (spareOf T κ l d) else none), s) := by
  refine (lawWith_call ..).trans ?_
  rw [evR, baseHost_ask]
  split
  · rename_i c; cases (s.proc κ l).deal <;> simp [c, Hop.fixed_pure]
  · rename_i c
    simp only [act]
    cases (s.proc κ l).deal with
    | none => rfl
    | some d =>
      simp only [Option.bind_some, c, not_false_eq_true, true_and, via_ite]
      split
      · simp only [Common.via_bind, via_each]
        refine fixed_each_pure _ (v := spareOf T κ l d) (fun i => ?_) _
        refine (congrArg _ (bind_pure _).symm).trans (fixed_each_pure _ (v := spareOf T κ l d i) (fun b => ?_) _)
        simp only [spareOf, via_ite]; split <;> rfl
      · rfl
theorem move_alike (hB : Agrees T B) (x : Move G X) (s : State G) (u : Shown G X) :
    (lawWith (nameHost T) ((coreHost a sk x s).via (seeded E)) u).map (fun y => ((y.1.1, notesOf T y.1.2 y.2), y.1.2.1)) =
      lawWith (evR T a sk B) (plays E x (notesOf T s u)) s.1 := by
  cases x with
  | base x =>
    simp only [coreHost, plays, Common.via_map, via_via, want, via_call, lawWith_map, move, lawWith_call, evR]
    rw [show (fun z => seeded E (.pt z)) = seededPt from rfl, law_pt, PMF.map_comp, PMF.map_comp]
    exact bind_congr_support _ fun y hy => congrArg PMF.pure (by
      show ((y.1, notesOf T (y.2, s.2) u), y.2) = ((y.1, (notesOf T s u).see x y.1), y.2)
      rw [see_ok T a sk x s u y hy])
  | draw e σ =>
    simp only [coreHost, plays, Common.via_map, want, via_call, lawWith_map, seeded, box, lawWith_call, nameHost, PMF.pure_map]
    show _ = (lawWith _ (((u e).filter (·.1 = σ)).elim _ _) _).map _
    cases (u e).filter (·.1 = σ) with
    | none => rw [Option.elim_none, Option.elim_none, law_ownR, PMF.pure_map]; rfl
    | some z => rw [Option.elim_some, Option.elim_some, lawWith_pure, PMF.pure_map]
  | points κ i =>
    simp only [coreHost, plays, via_ite]
    by_cases c : s.1.dealt κ i
    · rw [if_pos c, if_pos (by simp [notesOf, c])]
      simp only [Common.via_bind, via_each, want, via_call, Common.via_pure, seeded, lawWith_seq]
      rw [law_each_pure (v := fun b => atC (through E 0 (T (.inl (.seed (κ, i, b)))))) fun b => by
          rw [lawWith_map, law_side, PMF.pure_map],
        law_each_pure (v := fun b => T (.inl (.seed (κ, i, b)))) fun b => law_ownR ..]
      simp only [PMF.pure_bind, lawWith_map]
      rw [law_side T (.mask κ i), law_ownR T a sk B (.mask κ i)]
      simp only [PMF.pure_bind, PMF.pure_map, lawWith_pure]
      congr 4; funext j; simp only [atC]; split <;> rfl
    · rw [if_neg c, if_neg (by simp [notesOf, c])]; exact PMF.pure_map ..
  | seeds κ l =>
    simp only [coreHost, plays]
    rw [lawWith_seq, law_spares, PMF.pure_bind]
    rw [show (notesOf T s u).deal κ l = (s.1.proc κ l).deal from rfl]
    cases (s.1.proc κ l).deal with
    | none => exact PMF.pure_map ..
    | some d =>
      simp only [Option.bind_some, via_ite]
      split
      · have tw : Twin T a sk B (each G.N fun i => each G.Λ fun b =>
            if i ∉ G.C ∧ d.Spare i b then seeded E (.seedShare (κ, i, b) l) else pure 0)
            (each G.N fun i => each G.Λ fun b =>
              if i ∉ G.C ∧ d.Spare i b then seedShare E (κ, i, b) l (spareOf T κ l d i b).2 else pure 0) :=
          twin_each fun i => twin_each fun b => by
            split
            · rename_i c; rw [spareOf, if_pos c]; exact twin_share E hB _ l
            · exact twin_pure _
        simp only [Common.via_map, via_each, via_ite, want, via_call, Common.via_pure, lawWith_map]
        refine Eq.trans ?_ (congrArg _ (tw u s.1))
        simp only [PMF.map_comp]; rfl
      · exact PMF.pure_map ..
  | scores κ i φ =>
    simp only [coreHost, plays, via_ite]
    by_cases c : s.1.dealt κ i
    · have e : (notesOf T s u).points κ i = some fun b j => if j ∈ G.C then (coinsAt T (κ, i, b)).share j else 0 := if_pos c
      rw [e]
      simp only [c, true_and]
      show _ = lawWith _ (if (κ, i) ∉ s.2 then _ else _) _
      split
      · simp only [Common.via_map, want, via_call, seeded, lawWith_map, lawWith_seq]
        rw [law_each_pure (v := fun b => T (.inl (.seed (κ, i, b)))) fun b => law_side .., PMF.pure_bind,
          law_each_pure (v := fun b => coinsAt T (κ, i, b)) fun b => law_coins ..,
          law_each_pure (v := fun b => T (.inl (.seed (κ, i, b)))) fun b => law_ownR ..]
        simp only [PMF.pure_bind]
        rw [law_side T (.mask κ i), law_ownR T a sk B (.mask κ i)]
        simp only [PMF.pure_bind, lawWith_sample, PMF.map_comp, PMF.bind_map, lawWith_pure]
        refine congrArg (unif _).bind (funext fun t => congrArg PMF.pure ?_)
        simp only [comp_apply, scoreOf]
        congr 4; funext k; split
        · rfl
        · rfl
      · exact PMF.pure_map ..
    · have e : (notesOf T s u).points κ i = none := if_neg c
      rw [e, if_neg fun h => c h.1]; exact PMF.pure_map ..
theorem run_alike (hB : Agrees T B) (p : Prog (Move G X) Move.Reply α) (s : State G) (u : Shown G X) :
    (lawWith (nameHost T) ((p.serve (coreHost a sk) s).via (seeded E)) u).map (fun y => (y.1.1, y.1.2.1)) =
      lawWith (evR T a sk B) (Prod.fst <$> p.serve (plays E) (notesOf T s u)) s.1 := by
  induction p using Prog.induction_do generalizing s u with
  | hp x => exact PMF.pure_map ..
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, Common.via_bind, via_sample, lawWith_sample_seq, _root_.map_bind, PMF.map_bind, ih]
  | hc x k ih =>
    simp only [serve_seq, serve_call, Common.via_bind, lawWith_seq, _root_.map_bind, PMF.map_bind, ← move_alike E T a sk B hB, PMF.bind_map, ih]
    rfl
variable {E} {w : ℕ}
theorem late_le (hX : X.Fit) (𝒜 : Adversary G X) :
    (Keyed.late Eq (drawLaw X)).chance ((seeding E X Ev).run 𝒜) ≤ RangeKeys.chance (toBase E 𝒜) Ev := by
  rw [late_eq, box_aside _ _ _ _ (seeding_run E 𝒜), chance_right, ← lazy_spreadR hX, ← lazy_spreadL]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_of_fixed _ fun g => le_of_eq (congrFun (congrArg _ ?_) _))
  let T : (z : Side G X ⊕ SeedCell G) → Near3 G X z := fun z => eval g (spreadL z)
  let B : Bits X := fun e x => g (.bits e e x)
  have sh (e : Label G) : X.shape e.2.2 (lotIn T e).1 = X.shape e.2.2 (g (.first e e)).1 :=
    (g (.bits e e _)).2.resolve_right fun h => h _ rfl
  have hB : Agrees T B := fun e => congrArg (fun x => (g (.bits e e x)).1) (sh e)
  rw [fixed_via' g spreadL T (by rintro (_ | _ | _ | _) <;> rfl)]
  let gJ : (z : RangeKeys.Point G ⊕ Own G X) → Two RangeKeys.Point.Ans Own.Ans z := fun | .inl z => gP T z | .inr z => gO T B z
  have left {γ : Type} (p : O G γ) : fixed gJ (onLeft p) = fixed (gP T) p := fixed_via' gJ _ _ (fun _ => rfl) p
  have hashes {γ : Type} (p : P γ) (u) : lawWith (nameHost T) ((p.via wantH).via (seeded E)) u =
      (fixed (gP T) (p.via hash)).map (·, u) := by
    rw [← law_pt, via_via, via_via]; simp only [wantH, want, hash, via_call]; rfl
  have host (a sk) : (fun y s => fixed gJ (lifted (baseHost a sk) y s)) = evR T a sk B := by
    funext y s; rcases y with x | z
    exacts [left _, rfl]
  rw [Hop.fixed_map, fixed_serve', lawWith_abs_inv _ (fun y s hs => (late_step T y s hs).1) (fun y s hs => (late_step T y s hs).2) _
    (s := []) List.nodup_nil, fixed_via' g spreadR gJ (by
      rintro ((_ | _ | e) | _ | _ | _ | _) <;> first | rfl | exact congrArg (fun x => PMF.pure (⟨x, _, _⟩ : Coins G)) (sh e).symm)]
  have e0 : shOf T [] = fun _ => none := funext fun _ => by rw [shOf, shownOf_none (by simp)]; rfl
  have e1 : notesOf T ((.empty, ∅) : State G) (fun _ => none) = start X := by simp [notesOf, start, State.empty]
  simp only [e0, core, rightCode, ← via_each, Common.via_bind, via_sample, lawWith_sample_seq, lawWith_seq, hashes, Hop.fixed_bind,
    left, fixed_serve', host, PMF.map_bind, PMF.bind_map, PMF.map_comp, ← e1]
  rw [lawWith_sample, PMF.bind_map, show fixed gJ (sample (unif (Rho × Mat))) = unif _ from PMF.bind_pure _]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  rw [← run_alike E T a _ B hB _ (.empty, ∅), PMF.bind_map]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun y => ?_))
  exact (PMF.map_comp ..).trans (PMF.map_id _)
end RangeKeys.Full
