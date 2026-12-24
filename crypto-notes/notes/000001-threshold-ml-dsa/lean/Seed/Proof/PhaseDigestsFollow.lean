import Seed.Proof.PhaseDigestsOutLow
/-! # The game on digests follows the translation's game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {ω ω' : Om Sd Cn Hs w} {xs ys : List (DCall w.toCore Hs)} {u : DCall w.toCore Hs}

/-- The draws of the game on digests. -/
abbrev proj (ω : Om Sd Cn Hs w) : Secrets F Bs Sd Cn EK f × Dealt w.toCore × Hashes w.toCore Hs := (ω.1.1, ω.1.2.1, ω.2)
variable (kem) in
def rafter (y : Secrets F Bs Sd Cn EK f × Dealt w.toCore × Hashes w.toCore Hs) (xs : List (DCall w.toCore Hs)) : Scene F (τ w.toCore Hs) :=
  xs.foldr (fun u σ => (serveD kem y.1 y.2.1 y.2.2 u σ).2) { mem := fun _ => { out := w.first } }
variable (kem) in
def rrep : Tree.Rep (Secrets F Bs Sd Cn EK f × Dealt w.toCore × Hashes w.toCore Hs) (DCall w.toCore Hs) (DCall.Reply Sd Cn) :=
  fun y xs u => (serveD kem y.1 y.2.1 y.2.2 u (rafter kem y xs)).1
variable (kem c) in
/-- The draws on which the game on digests runs as the translation's game does on ω. -/
def twin (xs : List (DCall w.toCore Hs)) (ω : Om Sd Cn Hs w) : Om Sd Cn Hs w := swap c (below kem c ω xs 4) ω

variable (kem c) in
/-- The draws ω with the oracles of the game on digests in the place of the translation's own. -/
abbrev turned (xs : List (DCall w.toCore Hs)) (ω : Om Sd Cn Hs w) : Om Sd Cn Hs w := (ω.1, tw c (below kem c ω xs 4) ω)
theorem tw_fst {L} : (tw c L ω).1 = ω.2.1 := rfl
theorem unseen_four {a : St Hs w} {n : ℕ} (hn : ¬ n < 4) : unseen kem c ω a n u = ∅ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
  rcases u with (_ | _ | _ | _) | _ | _ | _ | _ <;> rfl
theorem turn_eq {e : Hashes w.toCore Hs} (he : e.1 = ω.2.1) (a : St Hs w) : grown kem c (ω.1, e) a u = grown kem c ω a u ∧
    (∀ n, unseen kem c (ω.1, e) a n u = unseen kem c ω a n u) ∧ hstep kem c (ω.1, e) a u = hstep kem c ω a u := by
  obtain ⟨p, h, b⟩ := ω
  obtain ⟨h', b'⟩ := e
  cases he
  exact ⟨rfl, fun _ => rfl, rfl⟩
theorem turned_eq (ω : Om Sd Cn Hs w) (a : St Hs w) : grown kem c (turned kem c xs ω) a u = grown kem c ω a u ∧
    (∀ n, unseen kem c (turned kem c xs ω) a n u = unseen kem c ω a n u) ∧ (turned kem c xs ω).2.1 = ω.2.1 :=
  ⟨(turn_eq tw_fst a).1, (turn_eq tw_fst a).2.1, tw_fst⟩
theorem listed_init {τ : Types} (g : Host F τ) (X y) : g.listed { out := X } y = fun _ => none := by
  simp only [Host.listed, reduceCtorEq, if_false, frameOf, Option.getD_none]
/-- A party outside the committee never moves. -/
theorem mem_out {j : F} (hj : j ∉ w.base.committee) : (hafter kem c ω xs).1.mem j = { out := w.first } := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    rw [← ih, hafter_cons]
    rcases u with (i | i | ⟨i, y⟩ | r) | _ | _ | _ | _ <;> try rfl
    all_goals simp only [hstep, upAct, Host.step]
    · split_ifs <;> rfl
    · split
      · rfl
      · exact Function.update_of_ne (fun e : j = i => hj (e ▸ (out_round ‹_›).1)) _ _
    · split_ifs <;> rfl

variable (h0 : (0 : F) ∉ w.base.committee) (hf : Fine kem c ω xs)
include h0 hf
theorem at_of (hy : u :: ys <:+ xs) :
    At kem c (below kem c ω xs 4) (hafter kem c ω xs).2.2 (turned kem c xs ω) u (hafter kem c ω ys) :=
  ⟨h0, tame_after (ω := ω) h0 (hf.fair.mono ((List.suffix_cons u ys).trans hy)), hf,
    (dict_mono (ω := ω) hy).1.trans subset_union_left, (dict_mono (ω := ω) hy).2.1, fun n =>
      if hn : n < 4 then unseen_below (ω := ω) hy hn else (unseen_four hn).le.trans (empty_subset _), agrees_tw hf.1⟩
theorem at_end : At kem c (below kem c ω xs 4) (hafter kem c ω xs).2.2 (turned kem c xs ω) (.peek .secret)
    (hafter kem c ω xs) :=
  ⟨h0, tame_after (ω := ω) h0 hf.fair, hf, subset_union_left, union_subset Subset.rfl
    ((filter_subset _ _).trans (empty_subset _)), fun _ => empty_subset _, agrees_tw hf.1⟩
theorem match_at (hy : ys <:+ xs) :
    Match c ω.2.1 (rafter kem (proj (twin kem c xs ω)) ys) (hafter kem c ω ys).1 := by
  induction ys with
  | nil => exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | cons u ys ih =>
    have t := tame_after (ω := ω) h0 (hf.fair.mono hy)
    exact (at_of h0 hf hy).step (ih ((List.suffix_cons u ys).trans hy)) (t.toLite.mono hf
      ((dict_mono hy).1.trans subset_union_left) (dict_mono hy).2.1 t.closed).mem
theorem match_tw (hy : ys <:+ xs) :
    Match c (turned kem c xs ω).2.1 (rafter kem (proj (twin kem c xs ω)) ys) (hafter kem c ω ys).1 := by
  rw [show (turned kem c xs ω).2.1 = ω.2.1 from rfl]
  exact match_at h0 hf hy
omit h0 hf in
theorem host_tw : gR kem (turned kem c xs ω) =
    dHost kem (twin kem c xs ω).1.1 (twin kem c xs ω).1.2.1 (twin kem c xs ω).2 := rfl
theorem rep_agrees (hy : u :: ys <:+ xs) : rrep kem (proj (twin kem c xs ω)) ys u = hrep kem c ω ys u := by
  have t := at_of h0 hf hy
  have mt := match_at h0 hf ((List.suffix_cons u ys).trans hy)
  have st : ∀ {β : Type} (p : β → In w.toCore Hs) δ, δ ∈ named u →
      pick ω.2.1 (hafter kem c ω ys).2.1 p δ = pick ω.2.1 (below kem c ω xs 4) p δ :=
    fun p δ a => pick_stable hf t.le t.subJ (known_named a)
  rcases u with (i | i | ⟨j, y⟩ | r) | b | a | ⟨δ, b, i, j, v⟩ | ⟨δ, b, i, d⟩ <;> try rfl
  · refine (congrArg (Option.map (·.2)) (t.out mt)).trans ?_
    rw [dgOut, Option.map_map]
    rfl
  · exact congrArg₂ (b.answer ω.1.1 ω.1.2.1) (funext₂ fun n i => propext (t.read mt)) (congrArg _ mt.secret)
  · show (((pick ω.2.1 (below kem c ω xs 4) .run δ).map ω.1.2.2.1).getD (ω.2.2.1 δ)) b i j v = _
    rw [hrep, hreply, st _ δ (mem_singleton_self _)]
    cases pick ω.2.1 (below kem c ω xs 4) .run δ <;> rfl
  · have : upWeigh ω.2.1 c (hafter kem c ω ys).2.1 δ d = upWeigh ω.2.1 c (below kem c ω xs 4) δ d := by
      unfold upWeigh
      split_ifs with a
      · rw [st _ δ (mem_insert_self _ _), upList_congr (h' := ω.2.1) (L' := below kem c ω xs 4)
          (y' := fun j => (d j).getD δ) fun j hj => ⟨rfl, st _ _ (mem_insert_of_mem (mem_biUnion.2 ⟨j, hj, ?_⟩))⟩]
        obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 ((a j).2 hj)
        simp [e]
      · rfl
    rw [hrep, hreply, this]
    rfl
theorem disorder_of (a : (gD kem ω.1.1 ω.1.2 (twin kem c xs ω).2).Disorder (rafter kem (proj (twin kem c xs ω)) xs)) :
    (gOf kem ω).Disorder (hafter kem c ω xs).1 := by
  have := (at_end h0 hf).disorder (match_tw h0 hf List.suffix_rfl)
  exact this a
theorem false_of (a : (gD kem ω.1.1 ω.1.2 (twin kem c xs ω).2).FalseSquares (rafter kem (proj (twin kem c xs ω)) xs) ∨
    (gD kem ω.1.1 ω.1.2 (twin kem c xs ω).2).FalseRoot (rafter kem (proj (twin kem c xs ω)) xs)) :
    (gOf kem ω).FalseSquares (hafter kem c ω xs).1 ∨ (gOf kem ω).FalseRoot (hafter kem c ω xs).1 := by
  have := (at_end h0 hf).false (match_tw h0 hf List.suffix_rfl)
  exact this a

variable (hf' : Fine kem c ω' xs) (e : twin kem c xs ω = twin kem c xs ω')
include hf' e
theorem low_shown (hy : ys <:+ xs) (t) (ht : Low t) : t ∈ (hafter kem c ω ys).2.1 ↔ t ∈ (hafter kem c ω' ys).2.1 := by
  induction ys with
  | nil => rfl
  | cons u ys ih =>
    have hy' := (List.suffix_cons u ys).trans hy
    rcases u with (i | i | ⟨j, y⟩ | r) | b | a | _ | _ <;> try exact ih hy'
    · have k := (at_of h0 hf hy).shows (match_tw h0 hf hy') ht
      have k' := (at_of h0 hf' hy).shows (match_tw h0 hf' hy') ht
      rw [host_tw, (turned_eq _ _).1] at k k'
      rw [e, ih hy', ← k'] at k
      exact k
    · exact mem_insert.trans ((or_congr_right (ih hy')).trans mem_insert.symm)
theorem low_hid (hy : ys <:+ xs) (t) (ht : Low t) (a : t ∈ hid kem c ω 0 ys) : t ∈ below kem c ω' xs 4 := by
  induction ys with
  | nil => cases a
  | cons u ys ih =>
    have hy' := (List.suffix_cons u ys).trans hy
    refine (mem_union.1 a).elim (ih hy') fun a => ?_
    have eh : ω.2.1 = ω'.2.1 := congrArg (·.2.1) e
    rcases u with (i | i | ⟨j, y⟩ | r) | b | a | _ | _ <;> try cases a
    have up : t ∈ attached (upX ω.2.1 c (hafter kem c ω ys).2.1 j y) .part .slice →
        t ∈ attached (upX ω'.2.1 c (hafter kem c ω' ys).2.1 j y) .part .slice :=
      fun b => eh ▸ attached_low ht (low_shown h0 hf hf' e hy') b
    by_cases hj : j ∈ w.base.committee
    · have k := (at_of h0 hf hy).hides (match_tw h0 hf hy') ht hj
      have k' := (at_of h0 hf' hy).hides (match_tw h0 hf' hy') ht hj
      rw [host_tw, (turned_eq _ _).2.1] at k k'
      rw [(turned_eq (u := .peek .secret) ω (hafter kem c ω ys)).2.2] at k
      rw [(turned_eq (u := .peek .secret) ω' (hafter kem c ω ys)).2.2] at k'
      rw [e] at k
      have k1 := k'.2 ((k.1 a).imp_right (.imp_right up))
      exact unseen_below (ω := ω') (n := 0) hy four_pos k1
    have go : t ∈ unseen kem c ω' (hafter kem c ω' ys) 0 (.act (.round j y)) → t ∈ below kem c ω' xs 4 :=
      fun b => unseen_below hy four_pos b
    rw [unseen, if_pos rfl, mem_union, mem_union, mem_hidden ht, mem_out hj, listed_init] at a go
    rcases a with (a | a | a | ⟨i, -, l, -, s, -, a⟩) | a
    · exact go (.inl (.inl a))
    · exact go (.inl (.inr (.inl a)))
    · exact go (.inr (.inr (up (attached_sub a))))
    · rw [parts_none rfl] at a
      exact mem_union_left _ (a ▸ (tame_after h0 hf'.fair).base.1)
    · exact go (.inr (a.imp_right up))
theorem low_below (t) (ht : Low t) (a : t ∈ below kem c ω xs 4) : t ∈ below kem c ω' xs 4 := by
  refine (mem_union.1 a).elim (fun a => mem_union_left _ ((low_shown h0 hf hf' e List.suffix_rfl t ht).1 a)) fun a => ?_
  obtain ⟨n, -, a⟩ := mem_biUnion.1 a
  rcases n with _ | n
  · exact low_hid h0 hf hf' e List.suffix_rfl t ht a
  · have : ∀ xs, t ∉ hid kem c ω (n + 1) xs := fun xs => by
      induction xs with
      | nil => exact notMem_empty _
      | cons u xs ih => exact fun b => (mem_union.1 b).elim ih (not_low ht)
    exact absurd a (this _)
omit hf hf' e in
theorem twin_injOn : Set.InjOn (twin kem c xs) {ω | Fine kem c ω xs} := fun _ hf _ hf' e =>
  (swap_swap (c := c) hf.1).symm.trans ((congrArg (swap c _) e).trans ((swap_congr fun t ht =>
    ⟨low_below h0 hf hf' e t ht, low_below h0 hf' hf e.symm t ht⟩).trans (swap_swap hf'.1)))
end Seed.Phase.Real
