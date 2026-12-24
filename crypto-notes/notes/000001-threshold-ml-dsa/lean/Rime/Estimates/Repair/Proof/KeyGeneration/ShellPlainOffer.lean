import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourOps
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainRecover
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainSpare
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.On
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld q : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T} {p : Description G} {x : RecoveryData G}
def meetsOf (o : (z : Ora T) → z.Ans) (s : Up T) (P : Public G) (y : Offer G) : Option Bool := match y.2 with
  | .inl v => some (decide (P.id y.1 = some (o (.h (.pieceKey v P.sid y.1))).2))
  | .inr (n, d) => match s.signers[n]?.bind Sum.getRight? with
    | some a => if a.2 ∈ y.1.1 then some (decide (P.id y.1 = some (o (.h (.pieceKey d P.sid y.1))).2)) else some (decide (d = 0))
    | none => none
theorem run_meets (s : Up T) (P : Public G) (y : Offer G) (b : Box' T) :
    run g C' ld (meets q s P y).run b = (some (meetsOf (plainly g) s P y), b) := by
  have pl (v : Key) : run g C' ld (text q 0 (do pure (some (decide (P.id y.1 = some (← seedId v P.sid y.1)))) : Y T (Option Bool))).run b =
      (some (some (decide (P.id y.1 = some (plainly g (.h (.pieceKey v P.sid y.1))).2))), b) := by
    rw [run_text (pub_obind (pub_seedId ..) fun _ => pub_pure _) q]
    simp only [seedId, eval_optionBind, eval_optionMap, eval_H, Option.map_some, Option.bind_some, eval_optionPure]; rfl
  rcases y with ⟨C, v | ⟨n, d⟩⟩
  · exact pl v
  · simp only [meets, meetsOf]
    cases s.signers[n]?.bind Sum.getRight? with
    | none => exact run_wpure ..
    | some a =>
      by_cases h : a.2 ∈ C.1
      · simp only [if_pos h]; exact pl d
      · simp only [if_neg h]; exact run_wpure ..
theorem pub_install (P : Public G) (l : List (PieceSet G × Key)) : Pub (install (T := T) q P l) := by
  refine pub_bind (pub_mapM fun _ => pub_obind (pub_seedId ..) fun _ => pub_pure _) fun _ => ?_
  dsimp only; split
  · exact pub_bind (pub_load ..) fun _ => trivial
  · trivial
theorem run_via {α} {p : X T α} (h : Pub p) (a : Party G) (b : Box' T) : run g C' ld (p.via (route q 0)) b = (Hop.eval (reads g a) p, b) := by
  induction p with
  | ret x => rfl
  | draw => exact h.elim
  | ask z k ih =>
    refine (run_bind g C' ld (route q 0 z) _ b).trans ?_
    rw [route_pub h.1, run_pub, eval_ask, reads_pub h.1]; exact ih _ (h.2 _)
theorem run_install (P : Public G) (l : List (PieceSet G × Key)) (b : Box' T) :
    run g C' ld (OptionT.lift ((install (T := T) q P l).via (route q 0))).run b = (some (Hop.eval (reads g G.W.h) (install (T := T) q P l)), b) := by
  show run g C' ld ((install (T := T) q P l).via (route q 0) >>= fun a => pure (some a)) b = _
  rw [run_bind, run_via (pub_install P l) G.W.h]; rfl
theorem value_off (f : Fit T C' ld w) (hC : Corr g C' ld r S t) {gid} (k : ¬ ∃ R ∈ t.1.run, ∃ j V P b, R.sealed j = some (gid, V, P, b))
    (y : Offer G) : S.1.1.value gid y = valueOff t.1 gid y := by
  rcases y with ⟨C, v | ⟨n, d⟩⟩
  · rfl
  simp only [State.value, valueOff]
  rcases sig_at hC n with ⟨h1, h2⟩ | ⟨z, y, h1, h2, s⟩
  · simp [h1, h2]
  rcases y with y | ⟨gid', i⟩
  · obtain rfl : z = y := s.1; simp [h1, h2]
  · obtain ⟨R, hR, e⟩ := run_gid hC s
    have ne : z.1.gid ≠ gid := fun c => by
      obtain ⟨V, P, b, e⟩ := e _ f.honest; exact k ⟨R, hR, _, V, P, b, c ▸ e⟩
    simp [h1, h2, ne]
def testOf (o : (z : Ora T) → z.Ans) (P : Public G) (v : PieceSet G × Key) : Bool := decide (P.id v.1 = some (o (.h (.pieceKey v.2 P.sid v.1))).2)
theorem eval_tested (i : Party G) (P : Public G) (l : List (PieceSet G × Key)) :
    Hop.eval (reads g i) (tested (T := T) P l).run = some (l.map (testOf (plainly g) P)) := by
  have e (v : PieceSet G × Key) : Hop.eval (reads g i) (do pure (decide (P.id v.1 = some (← seedId (T := T) v.2 P.sid v.1))) : Y T Bool).run =
      some (testOf (plainly g) P v) := by
    simp only [seedId, eval_optionBind, eval_optionMap, eval_H, Option.map_some, Option.bind_some, eval_optionPure]; rfl
  unfold tested; rw [eval_optionMapM]; simp only [e]; exact mapM_some _ _
theorem passed_map (l : List (PieceSet G × Key)) (t : PieceSet G × Key → Bool) : passed l (l.map t) = l.filter t := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [passed, List.map_cons, List.zip_cons_cons, List.filter_cons] at ih ⊢
    split_ifs <;> simp [ih]
theorem mapM_found (l : List (PieceSet G × Key)) (sd : PieceSet G → Key) : ∀ (L : List (PieceSet G)), (∀ v ∈ l, v.1 ∈ L → v.2 = sd v.1) →
    (L.mapM fun C => (l.reverse.find? (·.1 = C)).map (·.2)) = if ∀ C ∈ L, ∃ v ∈ l, v.1 = C then some (L.map sd) else none
  | [], _ => by simp
  | C :: L, h => by
    have ih := mapM_found l sd L fun v a b => h v a (List.mem_cons_of_mem _ b)
    rw [List.mapM_cons, ih]
    cases e : l.reverse.find? (·.1 = C) with
    | none =>
      have n : ¬ ∃ v ∈ l, v.1 = C := fun ⟨v, a, b⟩ => by
        have := List.find?_eq_none.1 e v (List.mem_reverse.2 a); simp [b] at this
      rw [if_neg (show ¬ ∀ C' ∈ C :: L, ∃ v ∈ l, v.1 = C' from fun d => n (d C (List.mem_cons_self ..)))]; rfl
    | some v =>
      have k := List.find?_some e; simp only [decide_eq_true_eq] at k
      have m := List.mem_reverse.1 (List.mem_of_find?_eq_some e)
      have s := h v m (k ▸ List.mem_cons_self ..)
      by_cases c : ∀ C ∈ L, ∃ v ∈ l, v.1 = C
      · rw [if_pos c, if_pos (List.forall_mem_cons.2 ⟨⟨v, m, k⟩, c⟩), List.map_cons, ← k, ← s]; rfl
      · rw [if_neg c, if_neg fun d => c (List.forall_mem_cons.1 d).2]; rfl
theorem found_eq (q : Party G) (l : List (PieceSet G × Key)) (sd : PieceSet G → Key) (h : ∀ v ∈ l, v.1 ∈ held q → v.2 = sd v.1) :
    Repair.found q l = if ∀ C ∈ held q, ∃ v ∈ l, v.1 = C then some ((held q).map sd) else none := by
  unfold Repair.found; exact mapM_found l sd (held q) h
theorem load_congr {P : Public G} {i : Party G} {s s' : List Key}
    (h : ∀ C ∈ held i, s.getD ((held i).idxOf C) 0 = s'.getD ((held i).idxOf C) 0) : load (T := T) P i s = load P i s' := by
  have e : (fun C : PieceSet G => if i ∈ C.1 then (0 : Key) else s.getD ((held i).idxOf C) 0) =
      fun C => if i ∈ C.1 then 0 else s'.getD ((held i).idxOf C) 0 := by
    funext C; split_ifs with c
    · rfl
    · exact h C (List.mem_filter.2 ⟨Four.mem_parts C, by simpa using c⟩)
  have e' (C : PieceSet G) : (if i ∈ C.1 then (0 : Key) else s.getD ((held i).idxOf C) 0) =
      if i ∈ C.1 then 0 else s'.getD ((held i).idxOf C) 0 := congrFun e C
  unfold load; simp only [e']; rw [e]
theorem run_mapM {ι β : Type} {l : List ι} {f : ι → W T β} {v : ι → β} {b : Box' T}
    (h : ∀ y ∈ l, run g C' ld (f y).run b = (some (v y), b)) : run g C' ld (l.mapM f).run b = (some (l.map v), b) := by
  induction l with
  | nil => exact run_wpure ..
  | cons y l ih =>
    rw [List.mapM_cons, run_then g C' ld (h y (List.mem_cons_self ..)), run_then g C' ld (ih fun z a => h z (List.mem_cons_of_mem _ a))]
    exact run_wpure ..
theorem xor_zero' (s : Key) : xor s 0 = s := by funext i; apply Fin.ext; simp [xor]
theorem zero_xor' (d : Key) : xor 0 d = d := by funext i; apply Fin.ext; simp [xor]
theorem xor_eq_self {s d : Key} (h : xor s d = s) : d = 0 := by
  funext i; apply Fin.ext
  have k := congrArg (fun x : Key => (x i).val) h; simp only [xor] at k
  have : (d i).val = (s i).val ^^^ ((s i).val ^^^ (d i).val) := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [this, k, Nat.xor_self]; rfl
theorem zip_map_self {α β : Type} (l : List α) (f : α → β) : l.zip (l.map f) = l.map fun y => (y, f y) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem logOf_mono {l l' : List (Ora T ⊕ Cell G)} (h : l ⊆ l') : logOf g l ⊆ logOf g l' := fun a ha => by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact List.mem_map.2 ⟨z, List.mem_filter.2 ⟨h (List.mem_filter.1 hz).1, (List.mem_filter.1 hz).2⟩, rfl⟩
theorem run_seed (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p) {R} (hR : R ∈ t.1.run) {a gid V P b}
    (ha : Honest a) (s : R.sealed a = some (gid, V, P, b)) {C : PieceSet G} (hCa : C ∈ held a) :
    Has g S.2 (.pieceKey (seedOf g C' S R t.2 a C) P.sid C) ∧ P.id C = some (at' g (.pieceKey (seedOf g C' S R t.2 a C) P.sid C)).2 := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  obtain ⟨y0, e0, z0, n0⟩ := y.sealed a gid V P b s
  obtain ⟨-, -, -, -, -, h, zz, u1, u2, u3⟩ := y.four a _ _ _ _ _ _ ha n0
  obtain ⟨-, hs⟩ := sealed_of y s
  obtain ⟨q, k, -, _, _, _, _, _, _, _, _, _, u⟩ := hI.sealed hp hs
  obtain ⟨q', k', e'⟩ := Option.map_eq_some_iff.1 (y.seat a ha)
  obtain rfl : q' = q := Option.some.inj (k'.symm.trans k)
  obtain ⟨yb, eb, ids⟩ := u.ids
  obtain rfl : q'.i = a := (Prod.mk.inj e').1
  rw [u1] at eb; cases eb
  have e : seedOf g C' S R t.2 q'.i C = if q'.i ∈ C.1 then 0 else (keys zz).getD ((held q'.i).idxOf C) 0 := by
    rw [← u3.2.2.2.1 C, (Four.loads u2).seed C]
  rw [e]; exact ids C hCa
theorem meets_eq (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p) {R} (hR : R ∈ t.1.run)
    {gid} (hsa : ∀ j, Honest j → ∃ b, R.sealed j = some (gid, x.view, x.publicValues, b)) (dS : ¬ Dead g r S) (y : Offer G)
    (st : ∀ v, S.1.1.value gid y = some v → testOf (plainly g) x.publicValues v = true → ∀ a, Honest a → v.1 ∈ held a →
      v.2 = seedOf g C' S R t.2 a v.1) :
    (S.1.1.value gid y).map (testOf (plainly g) x.publicValues) = meetsOf (plainly g) t.1 x.publicValues y := by
  rcases y with ⟨C, v | ⟨n, d⟩⟩
  · rfl
  simp only [State.value, meetsOf] at st ⊢
  rcases sig_at hC n with ⟨h1, h2⟩ | ⟨z, w', h1, h2, s⟩
  · simp [h1, h2]
  rcases w' with w' | ⟨gid', i'⟩
  · obtain rfl : z = w' := s.1
    have ne : z.1.gid ≠ gid := fun e => dS (dead_of_gid hI hC hR (fun j hj => by obtain ⟨b, e'⟩ := hsa j hj; exact ⟨_, _, _, e'⟩)
      (e ▸ s.2.2))
    simp [h1, h2, ne]
  · obtain ⟨-, -, a3, a4, ⟨R', hR', -, a5', -⟩, -⟩ := id s
    have a5 : Shared g C' S R t.2 z.1.sid i' z.2 := by rw [← Option.mem_unique hR' hR]; exact a5'
    have g1 : z.1.gid = gid := by
      obtain ⟨R'', hR'', e⟩ := run_gid hC s
      obtain rfl := Option.mem_unique hR'' hR
      obtain ⟨V, P, b, e1⟩ := e _ f.honest; obtain ⟨b', e2⟩ := hsa _ f.honest
      rw [e1] at e2; exact (Prod.mk.inj (Option.some.inj e2)).1
    have sv : (S.1.1.signers[n]?.filter (·.1.gid = gid)) = some z := by rw [h1, Option.filter_some_pos (by simpa using g1)]
    simp only [sv, h2, Option.map_some, Option.bind_some, Sum.getRight?] at st ⊢
    have sd : z.2.seed C = seedOf g C' S R t.2 i' C := a5.2.2.2.1 C
    by_cases hi : i' ∈ C.1
    · have z0 : z.2.seed C = 0 := by rw [sd]; simp [seedOf, hi]
      rw [if_pos hi, z0, zero_xor']; rfl
    · rw [if_neg hi]
      have hCa : C ∈ held i' := List.mem_filter.2 ⟨Four.mem_parts C, by simpa using hi⟩
      obtain ⟨b, hb⟩ := hsa i' a3
      have pid := (run_seed hI hC hp hR a3 hb hCa).2
      by_cases hd : d = 0
      · subst hd; rw [xor_zero', sd]; simp [testOf, pid, plainly, at']
      · congr 1
        rw [decide_eq_false hd]
        by_contra c
        have c : testOf (plainly g) x.publicValues (C, xor (z.2.seed C) d) = true := by simpa using c
        have := st _ rfl c i' a3 hCa
        simp only at this
        exact hd (xor_eq_self (s := z.2.seed C) (by rw [this, sd]))
theorem lists_eq {ι : Type} (val : ι → Option (PieceSet G × Key)) (t' : PieceSet G × Key → Bool) (mf : ι → Option Bool) (l : List ι)
    (hm : ∀ y ∈ l, (val y).map t' = mf y) : (l.filterMap val).map t' = (l.map mf).filterMap id := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have ih := ih fun z a => hm z (List.mem_cons_of_mem _ a)
    have e := hm y (List.mem_cons_self ..)
    cases k : val y with
    | none => rw [k] at e; simp [List.filterMap_cons, k, ← e, ih]
    | some v => rw [k] at e; simp [List.filterMap_cons, k, ← e, ih]
theorem found_iff {ι : Type} (val : ι → Option (PieceSet G × Key)) (key : ι → PieceSet G) (hv : ∀ y v, val y = some v → v.1 = key y)
    (t' : PieceSet G × Key → Bool) (mf : ι → Option Bool) (l : List ι) (hm : ∀ y ∈ l, (val y).map t' = mf y) (C : PieceSet G) :
    (∃ z ∈ l.zip (l.map mf), key z.1 = C ∧ z.2 = some true) ↔ ∃ v ∈ (l.filterMap val).filter t', v.1 = C := by
  rw [zip_map_self]
  constructor
  · rintro ⟨_, a, b, c⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 a
    rw [← hm y hy] at c
    obtain ⟨v, e, tv⟩ := Option.map_eq_some_iff.1 c
    exact ⟨v, List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨y, hy, e⟩, tv⟩, (hv y v e).trans b⟩
  · rintro ⟨v, a, b⟩
    obtain ⟨m, tv⟩ := List.mem_filter.1 a
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 m
    exact ⟨(y, mf y), List.mem_map.2 ⟨y, hy, rfl⟩, (hv y v e).symm.trans b, by rw [← hm y hy, e]; simp [tv]⟩
theorem install_run (hI : Inv g S) (hC : Corr g C' ld r S t) {R} (hR : R ∈ t.1.run) {gid b} (hq : Honest q)
    (sq : R.sealed q = some (gid, x.view, x.publicValues, b)) {l : List (PieceSet G × Key)}
    (st : ∀ v ∈ l, testOf (plainly g) x.publicValues v = true → v.1 ∈ held q → v.2 = seedOf g C' S R t.2 q v.1) :
    ∃ h, Hop.eval (reads g G.W.h) (install (T := T) q x.publicValues l) = (if ∀ C ∈ held q, ∃ v ∈ l.filter (testOf (plainly g) x.publicValues), v.1 = C
      then some h else none, l.map (testOf (plainly g) x.publicValues), []) ∧ Shared g C' S R t.2 x.publicValues.sid q h := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  obtain ⟨y0, e0, z0, n0⟩ := y.sealed q gid x.view x.publicValues b sq
  obtain ⟨-, -, -, -, -, h, zz, u1, u2, u3⟩ := y.four q _ _ _ _ _ _ hq n0
  refine ⟨h, ?_, u3⟩
  have fe := found_eq q (l.filter (testOf (plainly g) x.publicValues)) (seedOf g C' S R t.2 q)
    fun v a b => st v (List.mem_filter.1 a).1 (List.mem_filter.1 a).2 b
  have le : load (T := T) x.publicValues q ((held q).map (seedOf g C' S R t.2 q)) = load x.publicValues q (keys zz) := load_congr fun C hC => by
    have hq' : q ∉ C.1 := by simpa [held] using (List.mem_filter.1 hC).2
    have k := (Four.loads u2).seed C
    rw [if_neg hq', u3.2.2.2.1 C] at k
    rw [← k]; exact fill_map _ _ hC
  have el : Hop.eval (reads g G.W.h) (load (T := T) x.publicValues q (keys zz)).run = some h := (eval_pub (pub_load ..) G.W.h q).trans u2
  unfold install
  simp only [eval_bind, eval_tested, Option.getD_some, passed_map, fe]
  split_ifs with c
  · simp only [eval_map, le, el, Option.isSome_some, if_true, Option.map_some]
  · rfl
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
