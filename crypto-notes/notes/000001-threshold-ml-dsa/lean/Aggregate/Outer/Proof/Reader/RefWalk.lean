import Aggregate.Outer.Proof.PinnedReading.Top
import Aggregate.Outer.Proof.Reader.RefPure
import Aggregate.Outer.Statement.KeyLists
open Aggregate.Iop.Keccak Aggregate.Iop.KeyLists Aggregate.Iop.WordReading

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fields (K E2 E4)

theorem Calls.bind_ret {O : Type} : ∀ p : Calls O, p.bind .ret = p
  | .ret _ => rfl
  | .call c n => congrArg (Calls.call c) (funext fun v => Calls.bind_ret (n v))

theorem Calls.bind_assoc {O O' O'' : Type} (k : O → Calls O') (k' : O' → Calls O'') :
    ∀ p : Calls O, (p.bind k).bind k' = p.bind fun o => (k o).bind k'
  | .ret _ => rfl
  | .call c n => congrArg (Calls.call c) (funext fun v => Calls.bind_assoc k k' (n v))

theorem Act.bind_apply {A B : Type} (a : Act A) (k : A → Act B) (t : Tx) :
    (a >>= k) t = (a t).bind fun r => r.elim (.ret none) fun x => k x.1 x.2 := rfl

instance : LawfulMonad Act := LawfulMonad.mk' Act
  (id_map := fun a => funext fun t => by
    show (a t).bind _ = a t
    conv_rhs => rw [← Calls.bind_ret (a t)]
    congr 1
    funext r
    cases r <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun a k k' => funext fun t => by
    show ((a t).bind _).bind _ = (a t).bind _
    rw [Calls.bind_assoc]
    congr 1
    funext r
    cases r <;> rfl)

@[simp] theorem refuse_bind {A B : Type} (k : A → Act B) : (refuse : Act A) >>= k = refuse := rfl

section Nodes
variable {A B : Type}

theorem walk_ret (a : A) (ss : List Step) (gs : List ℕ) : walk (ret a) ss gs = pure a := by
  rw [ret, walk]; rfl

theorem walk_none (ss : List Step) (gs : List ℕ) : walk (.done none : Prot A) ss gs = refuse := by
  rw [walk]; rfl

theorem walk_send {M : Type} (k : M → Prot A) (d : Decode M) (ss : List Step) (gs : List ℕ) :
    walk (.send M k) (.msg d :: ss) gs = recv d >>= fun m => walk (k m) ss gs := by
  rw [walk, dif_pos rfl]; rfl

theorem walk_chal {C : Type} (μ : PMF C) (k : C → Prot A) (d : Decode C) (ss : List Step) (gv : ℕ) (gs : List ℕ) :
    walk (.chal C μ k) (.draw d :: ss) (gv :: gs) = draws gv d >>= fun c => walk (k c) ss gs := by
  rw [walk, dif_pos rfl]; rfl

theorem walk_check {b : Prop} [Decidable b] (p : Prot A) (ss : List Step) (gs : List ℕ) :
    walk (check b p) ss gs = need b >>= fun _ => walk p ss gs := by
  unfold check need
  by_cases h : b
  · rw [if_pos h, if_pos h, pure_bind]
  · rw [if_neg h, if_neg h, walk_none, refuse_bind]

theorem walk_ground {C : Type} [Fintype C] [Nonempty C] (gv : ℕ) (k : C → Prot A) (d : Decode C) (ss : List Step)
    (gs : List ℕ) : walk (ground gv C k) (.draw (Decode.word.pair d) :: ss) (gv :: gs) =
      Ref.ground gv d >>= fun c => walk (k c) ss gs := by
  unfold ground Iop.draw
  rw [walk_chal, Ref.ground]
  simp only [bind_assoc, pure_bind, walk_check]

theorem walk_round {M : Type} (deg : ℕ) (k : M → E2 → Prot A) (d : Decode M) (ss : List Step) (gs : List ℕ) :
    walk (.send M fun m => ground (powG deg) E2 (k m)) (WordReading.round e2 d ++ ss) (powG deg :: gs) =
      Ref.round d deg >>= fun x => walk (k x.1 x.2) ss gs := by
  simp only [WordReading.round, Decode.finalRound, List.cons_append, List.nil_append, walk_send, walk_ground, Ref.round, bind_assoc,
    pure_bind]

theorem walk_round_ret {M : Type} (deg : ℕ) (f : M → E2 → A) (d : Decode M) :
    walk (.send M fun m => ground (powG deg) E2 fun r => ret (f m r)) (WordReading.round e2 d) [powG deg] =
      Ref.round d deg >>= fun x => pure (f x.1 x.2) := by
  simpa only [List.append_nil, walk_ret] using walk_round deg (fun m r => ret (f m r)) d [] []

theorem walk_bind (q : A → Prot B) (ss' : List Step) (gs' : List ℕ) :
    ∀ {p : Prot A} {ss : List Step} {gs : List ℕ}, Follows p ss → gs.length = WordReading.rounds ss →
      walk (p.bind q) (ss ++ ss') (gs ++ gs') = walk p ss gs >>= fun a => walk (q a) ss' gs'
  | .done none, _, _, _, _ => by rw [Prot.bind, walk_none, walk_none, refuse_bind]
  | .done (some a), _, gs, h, hg => by
      obtain rfl : _ = [] := h
      obtain rfl : gs = [] := List.length_eq_zero_iff.1 hg
      rw [Prot.bind, ← ret, walk_ret, pure_bind]
      rfl
  | .send M k, _, gs, h, hg => by
      obtain ⟨d, ss, rfl, -, hk⟩ := follows_send_inv h
      rw [Prot.bind, List.cons_append, walk_send, walk_send, bind_assoc]
      exact congrArg _ (funext fun m => walk_bind q ss' gs' (hk m) hg)
  | .chal C μ k, _, gs, h, hg => by
      obtain ⟨d, ss, rfl, -, hk⟩ := follows_chal_inv h
      obtain _ | ⟨gv, gs⟩ := gs
      · exact absurd hg (by simp [WordReading.rounds])
      rw [Prot.bind, List.cons_append, List.cons_append, walk_chal, walk_chal, bind_assoc]
      exact congrArg _ (funext fun c => walk_bind q ss' gs' (hk c) (Nat.succ_injective hg))

theorem walk_bind_ret (f : A → B) {p : Prot A} {ss : List Step} {gs : List ℕ} (h : Follows p ss)
    (hg : gs.length = WordReading.rounds ss) : walk (p.bind fun a => ret (f a)) ss gs = walk p ss gs >>= fun a => pure (f a) := by
  simpa only [List.append_nil, walk_ret] using walk_bind (fun a => ret (f a)) [] [] h hg

end Nodes

theorem walk_folds : ∀ (c : ℕ) (st : St E2 5),
    walk (folds c st) (foldSteps e2 5 c) (foldGrinds c) = Ref.folds c st
  | 0, st => by
      simp only [folds, foldSteps, foldGrinds, Ref.folds, Decode.lastFold, walk_send, walk_ground, walk_check, walk_ret]
  | c + 1, st => by
      simp only [folds, foldSteps, foldGrinds, Ref.folds, Decode.fold, Decode.merge, List.cons_append, List.nil_append,
        walk_send, walk_ground, walk_check, walk_folds c]

theorem walk_final (om0 : (ℕ → E2) → E2) (n : ℕ) (G : ℕ → E2) : ∀ (i : ℕ) (st : St E2 5),
    walk (final om0 n G i st) ((List.range i).flatMap fun _ => WordReading.round e2 (two e2)) (List.replicate i (powG 2)) =
      Ref.final om0 n G i st
  | 0, st => by
      simp only [final, Ref.final, walk_check, walk_ret, bind_pure_unit]
  | i + 1, st => by
      rw [flatMap_const_succ, List.replicate_succ, final, walk_round, Ref.final]
      simp only [walk_final om0 n G i]

noncomputable def steps3 (ly : Layout) : List Step :=
  (topSteps e2 ly ++ (List.range 5).flatMap fun _ => lowerSteps e2 ly) ++
    (((List.range (6 + ly.lf)).flatMap fun _ => WordReading.round e2 (two e2)) ++ [.msg (list e2 64)])
def topGrinds (ly : Layout) : List ℕ :=
  powG (13 + ly.fv) :: ((List.range (9 + ly.fv)).map fun k => powG
    (if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2)) ++ [powG 5]
def lowerGrinds (ly : Layout) : List ℕ :=
  ((List.range (9 + ly.fv)).map fun k => powG (if k < 9 then 3 else 2)) ++ [powG 5]
def grinds3 (ly : Layout) : List ℕ :=
  (topGrinds ly ++ (List.range 5).flatMap fun _ => lowerGrinds ly) ++ List.replicate (6 + ly.lf) (powG 2)

noncomputable def steps456 (ly : Layout) : List Step :=
  .draw (Decode.word.pair (reads e2 (ly.m + 7))) :: (rowSteps e2 ly.m ++
    [.msg ((WordReading.map quad e4).pair ((WordReading.map quad e4).pair (WordReading.map quad e4))), .draw (Decode.word.pair (reads e2 (ly.sl + 5)))])
def grinds456 (ly : Layout) (gm : ℕ) : List ℕ :=
  powG (ly.m + 7) :: (((List.range ly.m).reverse.map fun k => powG (if 5 ≤ k then 3 else 4)) ++ [gm])

theorem frontSteps_eq (ly : Layout) : frontSteps e2 e4 ly = steps3 ly ++ steps456 ly := by
  simp only [frontSteps, steps3, steps456, List.append_assoc, List.cons_append, List.nil_append]

theorem frontGrinds_eq (ly : Layout) (gm : ℕ) : frontGrinds ly gm = grinds3 ly ++ grinds456 ly gm := by
  simp only [frontGrinds, grinds3, topGrinds, lowerGrinds, grinds456, List.append_assoc, List.cons_append,
    List.nil_append]

theorem walk_cubic (claim : E2) : walk (cubic claim) (WordReading.round e2 (three e2)) [powG 3] = Ref.cubic claim :=
  walk_round_ret 3 _ _

theorem walk_eqRound (n : ℕ) (o claim : E2) :
    walk (eqRound n o claim) (WordReading.round e2 (reads e2 n)) [powG n] = Ref.eqRound n o claim :=
  walk_round_ret n _ _

theorem walk_close (w : Fin 5 → E2) (claim : E2) :
    walk (close w claim) (WordReading.round e2 (reads e2 5)) [powG 5] = Ref.close w claim :=
  walk_round_ret 5 _ _

theorem walk_column (claim : E2) : walk (column claim) (WordReading.round e2 (two e2)) [powG 2] = Ref.column claim :=
  walk_round_ret 2 _ _

theorem length_rounds {st : ℕ → List Step} (h1 : ∀ k, WordReading.rounds (st k) = 1) (gr : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map gr).length = WordReading.rounds ((List.range n).flatMap st) := by
  simp [rounds_flatMap h1]

theorem walk_rounds {rnd : ℕ → E2 → Prot (E2 × E2)} {st : ℕ → List Step} {gr : ℕ → ℕ}
    {rnd' : ℕ → E2 → Act (E2 × E2)} (hf : ∀ k c, Follows (rnd k c) (st k)) (h1 : ∀ k, WordReading.rounds (st k) = 1)
    (h : ∀ k c, walk (rnd k c) (st k) [gr k] = rnd' k c) (claim : E2) : ∀ n,
    walk (Keccak.rounds rnd claim n) ((List.range n).flatMap st) ((List.range n).map gr) = Ref.rounds rnd' claim n
  | 0 => walk_ret _ _ _
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, List.map_append, Keccak.rounds,
        walk_bind _ _ _ (follows_keccak_rounds hf claim n) (by simp [rounds_flatMap h1]), walk_rounds hf h1 h claim n,
        Ref.rounds]
      refine congrArg _ (funext fun o => ?_)
      rw [List.flatMap_singleton, List.map_singleton, walk_bind_ret _ (hf _ _) (gs := [gr n]) (h1 n).symm, h]

theorem walk_eqRounds {B : Type} (deg : ℕ → ℕ) (o : ℕ → E2) (claim : E2) (n : ℕ) (q : E2 × (ℕ → E2) → Prot B)
    (ss : List Step) (gs : List ℕ) :
    walk ((Keccak.rounds (fun k => eqRound (deg k) (o k)) claim n).bind q)
      (((List.range n).flatMap fun k => WordReading.round e2 (reads e2 (deg k))) ++ ss)
      (((List.range n).map fun k => powG (deg k)) ++ gs) =
        Ref.rounds (fun k => Ref.eqRound (deg k) (o k)) claim n >>= fun x => walk (q x) ss gs := by
  have hf : ∀ k c, Follows (eqRound (deg k) (o k) c) (WordReading.round e2 (reads e2 (deg k))) :=
    fun k c => follows_eqRound e2 _ _ c
  rw [walk_bind _ _ _ (follows_keccak_rounds hf _ _) (length_rounds (fun _ => rfl) _ _),
    walk_rounds hf (fun _ => rfl) fun k c => walk_eqRound (deg k) (o k) c]

theorem walk_top (ly : Layout) : walk (top ly) (topSteps e2 ly) (topGrinds ly) = Ref.top ly := by
  rw [top, topSteps, topGrinds, List.cons_append, List.cons_append, walk_ground, Ref.top]
  refine congrArg _ (funext fun d => ?_)
  refine (walk_eqRounds _ (pt0 d.2) _ _ _ _ _).trans (congrArg _ (funext fun o => ?_))
  rw [walk_bind_ret _ (follows_close e2 _ _) (gs := [powG 5]) rfl, walk_close]

theorem walk_lower (ly : Layout) (i : ℕ) (f : Keccak.Form E2) :
    walk (lower ly i f) (lowerSteps e2 ly) (lowerGrinds ly) = Ref.lower ly i f := by
  have hf : ∀ k c, Follows ((if k < 9 then cubic else eqRound 2 (f.r k)) c)
      (if k < 9 then WordReading.round e2 (three e2) else WordReading.round e2 (reads e2 2)) := fun k c => by
    split
    · exact follows_cubic e2 c
    · exact follows_eqRound e2 2 _ c
  have h1 : ∀ k, WordReading.rounds (if k < 9 then WordReading.round e2 (three e2) else WordReading.round e2 (reads e2 2)) = 1 := fun k => by
    split <;> rfl
  have h : ∀ k c, walk ((if k < 9 then cubic else eqRound 2 (f.r k)) c)
      (if k < 9 then WordReading.round e2 (three e2) else WordReading.round e2 (reads e2 2)) [powG (if k < 9 then 3 else 2)] =
        (if k < 9 then Ref.cubic else Ref.eqRound 2 (f.r k)) c := fun k c => by
    split
    · exact walk_cubic c
    · exact walk_eqRound 2 _ c
  rw [lower, lowerSteps, lowerGrinds,
    walk_bind _ _ _ (follows_keccak_rounds hf _ _) (by simp [rounds_flatMap h1]), walk_rounds hf h1 h, Ref.lower]
  refine congrArg _ (funext fun o => ?_)
  rw [walk_bind_ret _ (follows_close e2 _ _) rfl, walk_close]

theorem length_topGrinds (ly : Layout) : (topGrinds ly).length = WordReading.rounds (topSteps e2 ly) := by
  simp only [rounds_top, topGrinds, List.length_append, List.length_cons, List.length_map, List.length_range,
    List.length_nil]
  omega

theorem length_lowerGrinds (ly : Layout) : (lowerGrinds ly).length = WordReading.rounds (lowerSteps e2 ly) := by
  simp only [rounds_lower, lowerGrinds, List.length_append, List.length_cons, List.length_map, List.length_range,
    List.length_nil]
  omega

theorem walk_lowers (ly : Layout) : ∀ (is : List ℕ) {p : Prot (Keccak.Form E2)} {ss : List Step} {gs : List ℕ},
    Follows p ss → gs.length = WordReading.rounds ss →
    walk (is.foldl (fun p i => p.bind (lower ly i)) p) (ss ++ is.flatMap fun _ => lowerSteps e2 ly)
      (gs ++ is.flatMap fun _ => lowerGrinds ly) =
        walk p ss gs >>= fun f => is.foldlM (fun f i => Ref.lower ly i f) f
  | [], _, _, _, _, _ => by simp
  | i :: is, p, ss, gs, h, hg => by
      rw [List.foldl_cons, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc, ← List.append_assoc,
        walk_lowers ly is (follows_bind (follows_lower e2 ly i) h)
          (by rw [List.length_append, rounds_append, hg, length_lowerGrinds]), walk_bind _ _ _ h hg, bind_assoc]
      simp only [walk_lower, List.foldlM_cons]

theorem walk_lincheck (ly : Layout) (f : Keccak.Form E2) : walk (lincheck ly f)
    (((List.range (6 + ly.lf)).flatMap fun _ => WordReading.round e2 (two e2)) ++ [.msg (list e2 64)])
    (List.replicate (6 + ly.lf) (powG 2)) = Ref.lincheck ly f := by
  have hr : List.replicate (6 + ly.lf) (powG 2) = ((List.range (6 + ly.lf)).map fun _ => powG 2) ++ [] := by simp
  rw [hr, lincheck, walk_bind _ _ _ (follows_keccak_rounds (fun _ c => follows_column e2 c) _ _)
      (by simp [rounds_flatMap (c := 1) fun k => rounds_round e2 (two e2)]),
    walk_rounds (rnd' := fun _ => Ref.column) (fun _ c => follows_column e2 c) (fun _ => rfl)
      fun _ c => walk_column c, Ref.lincheck]
  simp only [walk_send, walk_check, walk_ret]

theorem flatMap_five {α : Type _} (a : List α) :
    ((List.range 5).flatMap fun _ => a) = ([4, 3, 2, 1, 0] : List ℕ).flatMap fun _ => a := by
  simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.append_nil, List.nil_append]

theorem length_grinds3 (ly : Layout) : (grinds3 ly).length = WordReading.rounds (steps3 ly) := by
  simp only [grinds3, steps3, flatMap_five, List.flatMap_cons, List.flatMap_nil, List.length_append, rounds_append,
    length_topGrinds, length_lowerGrinds, List.length_replicate, List.length_nil, WordReading.rounds,
    rounds_flatMap (c := 1) fun _ => rounds_round e2 (two e2)]
  omega

theorem walk_step3 (ly : Layout) : walk (step3 ly) (steps3 ly) (grinds3 ly) = Ref.step3 ly := by
  rw [step3, steps3, grinds3, flatMap_five, flatMap_five,
    walk_bind _ _ _ (follows_lowers e2 ly _ _ _ (follows_top e2 ly)) (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, rounds_append, length_topGrinds,
        length_lowerGrinds, List.length_nil, WordReading.rounds]),
    walk_lowers ly _ (follows_top e2 ly) (length_topGrinds ly), walk_top, Ref.step3]
  simp only [walk_lincheck, bind_assoc]

theorem walk_rowRounds (τ : ℕ → E2) : ∀ (k : ℕ) (st : E2 × (ℕ → E2)), walk (rowRounds τ k st) (rowSteps e2 k)
    ((List.range k).reverse.map fun k => powG (if 5 ≤ k then 3 else 4)) = Ref.rowRounds τ k st
  | 0, st => walk_ret _ _ _
  | k + 1, st => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        rowRounds, rowSteps, Ref.rowRounds]
      split <;> simp only [walk_round, walk_rowRounds τ k]

theorem walk_steps456 (S : Sys K E2 E4) (rp : ℕ → E2) (s : Fin 64 → E2) :
    walk (S.steps456 rp s) (steps456 S.ly) (grinds456 S.ly S.gm) = Ref.steps456 S rp s := by
  rw [Sys.steps456, steps456, grinds456, walk_ground, Ref.steps456]
  refine congrArg _ (funext fun d => ?_)
  dsimp only
  rw [walk_bind _ _ _ (follows_rows e2 _ _ _) (by simp [rounds_rows]), walk_rowRounds]
  simp only [walk_send, walk_check, walk_ground, walk_ret]

noncomputable def Ref.front (S : Sys K E2 E4) : Act (E2 × (ℕ → E2)) := do
  let o ← Ref.step3 S.ly
  let c ← Ref.steps456 S o.1 o.2
  pure (c.1, fun y => c.2 (bitsOf y))

theorem walk_front (S : Sys K E2 E4) :
    walk (S.front (step3 S.ly)) (frontSteps e2 e4 S.ly) (frontGrinds S.ly S.gm) = Ref.front S := by
  rw [Sys.front, frontSteps_eq, frontGrinds_eq,
    walk_bind _ _ _ (show Follows _ (steps3 S.ly) from follows_step3 e2 S.ly) (length_grinds3 _), walk_step3,
    Ref.front]
  refine congrArg _ (funext fun o => ?_)
  rw [Prot.map, walk_bind_ret _ (show Follows _ (steps456 S.ly) from follows_batch e2 e4 S o.1 o.2)
    (by simp [grinds456, steps456, WordReading.rounds, rounds_append, rounds_rows]), walk_steps456]

namespace Ref

noncomputable def lastDraws (t depth : ℕ) : Decode ((Fin t → Fin (2 ^ depth)) × (Fin 5 → E2)) :=
  (Decode.rows t depth).pair (Decode.pi 5 (Decode.elem e2))
noncomputable def nextDraws (t depth : ℕ) : Decode ((Fin t → Fin (2 ^ depth)) × (Fin 5 → E2) × (Fin t → E2)) :=
  (Decode.rows t depth).pair ((Decode.pi 5 (Decode.elem e2)).pair (Decode.pi t (Decode.elem e2)))

noncomputable def lastRow (cols n k : ℕ) (G o : ℕ → E2) (cf : List (E2 × E2)) (x : ℕ) : Act (ℕ × List Word) := do
  let w ← hint (2 * 2 ^ k - 2)
  let z := e2.symm ((enc n G (cm x) + above n k o (cm x) + ∑ j ∈ Ico 1 (2 ^ k),
    cj k cf (cm x) j * rowAt cols 1 (0 :: 0 :: w) j) / cj k cf (cm x) 0)
  pure (x, z.1 :: z.2 :: w)

def nextRow (cols i k x : ℕ) : Act (ℕ × List Word) := do
  pure (x, ← hint (if i = 0 then cols else 2 * 2 ^ k))

noncomputable def lastLevel (cols : ℕ) (om0 : (ℕ → E2) → E2) (i before : ℕ) (lv : Lv) (root : Dig)
    (st : St E2 5) : Act Unit := do
  let n := before - lv.k
  let st ← folds (lv.k - 1) st
  let Go ← recv ((WordReading.map (list e2 (2 ^ n)) pt0).pair (WordReading.map (reads e2 lv.k) pt0))
  let d ← ground lv.gq (lastDraws lv.t (n + lv.rate))
  let rows ← (distinct d.1).mapM (lastRow cols n lv.k Go.1 Go.2 st.cf)
  climb (treeOf i) (n + lv.rate) rows root
  final om0 n Go.1 n ((st.merge d.2).close n lv.k Go.2)

noncomputable def nextLevel (cols i before : ℕ) (lv : Lv) (root : Dig) (st : St E2 5) : Act (Dig × St E2 5) := do
  let n := before - lv.k
  let st ← folds (lv.k - 1) st
  let ro ← recv (quad.pair (reads e2 lv.k))
  let pt ← points
  let hv ← recv (Decode.points e2 5)
  let d ← ground lv.gq (nextDraws lv.t (n + lv.rate))
  let rows ← (distinct d.1).mapM (nextRow cols i lv.k)
  climb (treeOf i) (n + lv.rate) rows root
  let s := (st.merge d.2.1).close n lv.k (pt0 ro.2)
  pure (ro.1, { s with
    claim := s.claim + ∑ h, d.2.2 h * (above n lv.k (pt0 ro.2) (cm (d.1 h)) + ∑ j ∈ range (2 ^ lv.k),
      cj lv.k st.cf (cm (d.1 h)) j * rowAt cols i ((rows.lookup (d.1 h).val).getD []) j)
    out := s.out ++ List.ofFn fun h => (n, d.2.2 h, cm (d.1 h))
    pt := pt
    hv := hv })

noncomputable def levels (cols : ℕ) (om0 : (ℕ → E2) → E2) : ℕ → ℕ → List Lv → Dig → St E2 5 → Act Unit
  | _, _, [], _, _ => refuse
  | i, before, [lv], root, st => lastLevel cols om0 i before lv root st
  | i, before, lv :: lv' :: more, root, st => do
    let x ← nextLevel cols i before lv root st
    levels cols om0 (i + 1) (before - lv.k) (lv' :: more) x.1 x.2

noncomputable def finish (bits : ℕ) : Act Unit := fun t => need (t.taken = bits ∧ t.rest = []) t

noncomputable def afterStatement (S : Sys K E2 E4) (kd : Kind) (cols : ℕ) : Act Unit := do
  let _ ← recv Decode.word
  let root ← recv quad
  let pt ← points
  let hv ← recv (Decode.points e2 5)
  let o ← step3 S.ly
  let c ← steps456 S o.1 o.2
  levels cols c.2 0 kd.mu kd.levels root ⟨c.1, [], [], [], [], pt, hv, pt, 0⟩
  finish (nonceBits S.ly kd)

end Ref

theorem levels_eq (cols : ℕ) (om0 : (ℕ → E2) → E2) : ∀ (ls : List Lv) (i before : ℕ) (root : Dig) (st : St E2 5),
    levels cols om0 i before ls root st = Ref.levels cols om0 i before ls root st
  | [], _, _, _, _ => by rw [levels, Ref.levels]
  | [lv], i, before, root, st => by
      rw [levels, Ref.levels, Ref.lastLevel]
      simp only [walk_folds, walk_final, Ref.ground, bind_assoc, pure_bind]
      rfl
  | lv :: lv' :: more, i, before, root, st => by
      rw [levels, Ref.levels, Ref.nextLevel]
      simp only [walk_folds, Ref.ground, Ref.points, bind_assoc, pure_bind, levels_eq cols om0 (lv' :: more)]
      rfl

theorem steps456_extends {B : Type} (S : Sys K E2 E4) (hS : S.Ok) (rp : ℕ → E2) (s : Fin 64 → E2)
    (k : E2 → ((ℕ → E2) → E2) → Act B) :
    (Ref.steps456 S rp s >>= fun c => k c.1 fun p => ∑ y ∈ range (2 ^ S.ly.mu), eqv S.ly.mu p y * c.2 (bitsOf y)) =
      Ref.steps456 S rp s >>= fun c => k c.1 c.2 := by
  simp only [Ref.steps456, bind_assoc, pure_bind, ← front_extends K E2 E4 S _ _ _ _ _ _ _ _ _ hS]

theorem afterStatement_eq (S : Sys K E2 E4) (kd : Kind) (cols : ℕ) (hS : S.Ok) (hmu : S.ly.mu = kd.mu)
    (hgm : S.gm = kd.gm) : afterStatement S kd cols = Ref.afterStatement S kd cols := by
  rw [afterStatement, Ref.afterStatement, ← hgm, walk_front]
  simp only [Ref.front, Ref.points, bind_assoc, pure_bind, levels_eq, ← hmu]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun root => congrArg _ (funext fun pt =>
    congrArg _ (funext fun _ => congrArg _ (funext fun hv => congrArg _ (funext fun o => ?_))))))
  exact steps456_extends S hS o.1 o.2 fun c om => Ref.levels cols om 0 S.ly.mu kd.levels root
    ⟨c, [], [], [], [], pt, hv, pt, 0⟩ >>= fun _ => Ref.finish (nonceBits S.ly kd)

theorem sysOf_ok {N : ℕ} (F : Fixed N) {b : Cls} {kd : Kind} (hk : CompileOuter.kindOf b = some kd) (st : List Word)
    (hst : st.length ≤ 2 ^ kd.sl) : (sysOf F b st).Ok ∧ (sysOf F b st).ly.mu = kd.mu ∧
      (sysOf F b st).gm = kd.gm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ : PinOk Levels.target (pinOf b) kd := pins_ok _ (pin_mem hk)
  have hgm : (sysOf F b st).gm = kd.gm := by
    show (CompileOuter.kindOf b).elim 0 Kind.gm = _
    rw [hk]
    rfl
  refine ⟨⟨Fields.partsL_eq_zero, h3, h4, h5, h6, h7, h8, ?_, Nat.two_pow_pos _, by rw [hgm]; exact h9, h10⟩, h1, hgm⟩
  show (st.map _).length ≤ 2 ^ (pinOf b).ly.sl
  rw [List.length_map, h2]
  exact hst

end Aggregate.Reader
