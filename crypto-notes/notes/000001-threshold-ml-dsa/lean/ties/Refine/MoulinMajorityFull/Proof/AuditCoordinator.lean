import Refine.MoulinMajorityFull.Proof.AuditTest
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.LocalRulesRun
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Classical Finset Shared.Games Moulin.Proof Refine.MoulinMajorityFull.Coordinator
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {X : Tables}

def Gives (X : Tables) (p : Prg α) (a : α) : Prop := ∀ l, exec X p.run l = (.ok (.ok a), l)
theorem Gives.pure (a : α) : Gives X (Pure.pure a) a := fun _ => rfl
theorem Gives.run {p : Prg α} {a} (h : Gives X p a) (f : α → Prg β) (l : Line) : exec X (p >>= f).run l = exec X (f a).run l := by
  rw [exec_prg_bind, h l]
theorem Gives.bind {p : Prg α} {a} {f : α → Prg β} {b} (h : Gives X p a) (k : Gives X (f a) b) : Gives X (p >>= f) b :=
  fun l => (h.run f l).trans (k l)
theorem Gives.map {p : Prg α} {a} (h : Gives X p a) (f : α → β) : Gives X (f <$> p) (f a) := by
  rw [map_eq_pure_bind]; exact h.bind (.pure _)
theorem gives_g (w : String) (y : List Bytes) : Gives X (gAt w y) (X.gOf w y) := fun _ => rfl
theorem gives_each : ∀ {n : ℕ} {p : Fin n → Prg α} {a : Fin n → α}, (∀ j, Gives X (p j) (a j)) → Gives X (each n p) a
  | 0, _, _, _ => by rw [each]; convert Gives.pure _
  | n + 1, p, a, h => by
    rw [each]
    refine (h _).bind ((gives_each fun j => h _).bind ?_)
    convert Gives.pure _
    exact (Fin.cons_self_tail a).symm
theorem gives_mapM {f : α → Prg β} {g : α → β} : ∀ (l : List α), (∀ x ∈ l, Gives X (f x) (g x)) → Gives X (l.mapM f) (l.map g)
  | [], _ => .pure _
  | x :: l, h => by
    rw [List.mapM_cons]
    exact (h x (by simp)).bind ((gives_mapM l fun y hy => h y (by simp [hy])).bind (.pure _))
theorem gives_anyM {f : α → Prg Bool} {g : α → Bool} (h : ∀ x, Gives X (f x) (g x)) : ∀ l : List α, Gives X (l.anyM f) (l.any g)
  | [] => .pure _
  | x :: l => by
    rw [List.anyM, List.any_cons]
    refine (h x).bind ?_
    cases g x
    · exact gives_anyM h l
    · exact .pure _
theorem gives_filterM {f : α → Prg Bool} {g : α → Bool} (h : ∀ x, Gives X (f x) (g x)) (l : List α) :
    Gives X (l.filterM f) (l.filter g) := by
  have aux : ∀ (l acc : List α), Gives X (List.filterAuxM f l acc) ((l.filter g).reverse ++ acc) := by
    intro l
    induction l with
    | nil => exact fun _ => .pure _
    | cons x l ih =>
      intro acc
      rw [List.filterAuxM]
      refine (h x).bind ?_
      cases e : g x <;> simpa [e] using ih _
  rw [List.filterM]
  refine (aux l []).bind ?_
  simpa using Gives.pure _

theorem ditherOf_nth (r : Row) (s : ℕ → MoulinMajority.Stream) : ditherOf r (nth fun j : Fin 8 => s j) = ditherOf r s := by
  have e (j) (hj : j < 8) : nth (fun j : Fin 8 => s j) j = s j := by simp [nth, hj]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [ditherOf, drawGa, after] <;> rw [e _ (by omega)]
variable (X) (D : RunState G)
def failsAt (i : Party G) : Bool := let t := D.l.task; let first := D.past.getD 0 {}
  (D.seeds i).any fun y => decide ((X.gOf "seed" [y.2, (first.common.drop (64 * t.partyList.idxOf i)).take 64, le 2 (t.number i), le 2 y.1]).read 0 192 ≠
    ((first.entry t 1 i).drop (192 * y.1)).take 192)
def dithersAt (i : Party G) (c : ℕ) (x : Bytes) : Pair := dithersOf X D.l.task.roundingRow D.l.sid D.l.ditherSalt x (D.l.task.number i) c
def toldAt (i : Party G) : Vals := MoulinMajority.unpack [(false, 40), (true, 40)] ((D.past.getD 3 {}).entry D.l.task 2 i)
def PassesAt : Prop := D.Passes (toldAt D) fun i c => ((((D.l.task.rounders.sort (· ≤ ·)).map fun i =>
  (i, (D.seeds i).map fun y => (y.1, dithersAt X D i y.1 y.2))).lookup i).getD []).lookup c
theorem audit_exec (l : Line) : exec X D.audit.run l = let names := (D.l.task.rounders.sort (· ≤ ·)).filter (failsAt X D)
    if names ≠ [] then (.ok (.error .fail), l.leave (some (stow ({ blamed := names.map G.point } : Told))))
    else if PassesAt X D then (.ok (.ok ()), l) else (.ok (.error .fail), l) := by
  have f (i) : Gives X (D.fails i) (failsAt X D i) := gives_anyM (fun y => (gives_g _ _).bind (.pure _)) _
  have d (i c x) : Gives X (D.dithers i c x) (dithersAt X D i c x) := by
    rw [dithersAt, dithersOf, ← ditherOf_nth]
    exact (gives_each fun j => gives_g _ _).map _
  unfold RunState.audit
  dsimp only
  rw [(gives_filterM f _).run]
  split
  · rfl
  · rw [(gives_mapM _ fun i _ => (gives_mapM _ fun y _ => (d i y.1 y.2).map (y.1, ·)).map (i, ·)).run, need]
    split
    · rw [if_pos (by assumption)]; rfl
    · rw [if_neg (by assumption)]; rfl

theorem pieces_seed : ∀ (K : ℕ) (d : Bytes), pieces (.replicate K 64) d = (List.range K).map (seedAt d)
  | 0, _ => rfl
  | K + 1, d => by
    rw [List.replicate_succ, pieces, pieces_seed K, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp [seedAt]) (List.map_congr_left fun k _ => ?_)
    simp only [seedAt, Function.comp, List.drop_drop]; congr 2; omega
variable {D}
theorem seeds_eq (hK : #D.l.audited = D.l.task.audits) (i : Party G) : D.seeds i = (List.range D.l.task.audits).map fun k =>
    ((D.l.audited.sort (· ≤ ·)).getD k 0, seedAt ((D.past.getD 3 {}).entry D.l.task 1 i) k) := by
  rw [RunState.seeds, pieces_seed]
  refine List.ext_getElem (by simp [hK]) fun k h1 h2 => ?_
  have : k < (D.l.audited.sort (· ≤ ·)).length := by simpa [hK] using h2
  simp [List.getElem?_eq_getElem this]
theorem failsAt_false (hK : #D.l.audited = D.l.task.audits) (i : Party G) : failsAt X D i = false ↔ ∀ k < D.l.task.audits,
    let t := D.l.task; let first := D.past.getD 0 {}; let c := (D.l.audited.sort (· ≤ ·)).getD k 0
    (X.gOf "seed" [seedAt ((D.past.getD 3 {}).entry t 1 i) k, (first.common.drop (64 * t.partyList.idxOf i)).take 64, le 2 (t.number i), le 2 c]).read 0 192 =
      ((first.entry t 1 i).drop (192 * c)).take 192 := by
  simp only [failsAt, seeds_eq hK, List.any_eq_false, List.forall_mem_map, List.mem_range, decide_eq_true_eq, not_not]
theorem lookup_map {α β : Type} [DecidableEq α] (f : α → β) : ∀ {l : List α} {a}, a ∈ l → (l.map fun x => (x, f x)).lookup a = some (f a)
  | x :: l, a, h => by
    by_cases e : a = x
    · subst e; simp
    · rw [List.map_cons, List.lookup_cons, show (a == x) = false by simpa using e]
      exact lookup_map f (by simpa [e] using h)
theorem sum_sorted {M : Type} [AddCommMonoid M] (s : Finset (Party G)) (f : Party G → M) :
    ∑ i ∈ s, f i = ∑ p ∈ range #s, (s.sort (· ≤ ·))[p]?.elim 0 f := by
  have list : ∀ l : List (Party G), (l.map f).sum = ∑ p ∈ range l.length, l[p]?.elim 0 f := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [sum_range_succ', ih, add_comm]
  rw [← length_sort (· ≤ ·), ← list, ((s.sort_perm_toList (· ≤ ·)).map f).sum_eq, sum_map_toList]
theorem passesAt_iff (hA : D.l.audited = D.drawn.audited) (hK : #D.l.audited = D.l.task.audits) :
    let t := D.l.task; let R := t.rounders.sort (· ≤ ·); let A := D.drawn.audited
    PassesAt X D ↔ ∃ c ∈ fit G.point t.signers t.f (toldAt D), Small t.audits A D.drawn.rows #t.rounders D.dy
      (xiOf X t.roundingRow D.l.sid D.l.ditherSalt A #t.rounders (fun p => R[p]?.elim 0 t.number)
        fun p => R[p]?.elim [] ((D.past.getD 3 {}).entry t 1)) (fun g => (c 0 g).1) fun g => (c 0 g).2 := by
  intro t R A
  refine exists_congr fun c => and_congr_right fun _ => forall₂_congr fun g _ => ?_
  have e (n) (hn : n ∈ {n ∈ range (2816 * t.audits) | D.drawn.rows g n = true}) : ∑ i ∈ t.rounders, flat ((((((R.map fun i =>
      (i, (D.seeds i).map fun y => (y.1, dithersAt X D i y.1 y.2))).lookup i).getD []).lookup (placeOf A n / 2816))).getD 0) (placeOf A n % 2816) =
      xiOf X t.roundingRow D.l.sid D.l.ditherSalt A #t.rounders (fun p => R[p]?.elim 0 t.number)
        (fun p => R[p]?.elim [] ((D.past.getD 3 {}).entry t 1)) n := by
    have hk : n / 2816 < t.audits := by have := mem_range.1 (mem_filter.1 hn).1; omega
    have l : (A.sort (· ≤ ·)).length = t.audits := by rw [length_sort, ← hK, hA]
    rw [xiOf, sum_sorted, show placeOf A n / 2816 = (A.sort (· ≤ ·)).getD (n / 2816) 0 by unfold placeOf; omega,
      show placeOf A n % 2816 = n % 2816 by unfold placeOf; omega]
    refine sum_congr rfl fun p hp => ?_
    have hp : p < R.length := by simpa [R] using hp
    rw [List.getElem?_eq_getElem hp]
    dsimp only [Option.elim]
    rw [lookup_map _ (List.getElem_mem hp), Option.getD_some, seeds_eq hK, hA, List.map_map]
    have : (List.range t.audits).map ((fun y : ℕ × Bytes => (y.1, dithersAt X D R[p] y.1 y.2)) ∘ fun k =>
        ((A.sort (· ≤ ·)).getD k 0, seedAt ((D.past.getD 3 {}).entry t 1 R[p]) k)) = (A.sort (· ≤ ·)).map fun c => (c, dithersAt X D R[p] c
          (seedAt ((D.past.getD 3 {}).entry t 1 R[p]) ((A.sort (· ≤ ·)).idxOf c))) := by
      refine List.ext_getElem (by simp [← l]) fun k h1 h2 => ?_
      have : k < (A.sort (· ≤ ·)).length := by simpa using h2
      simp [List.getElem?_eq_getElem this, (A.sort_nodup _).idxOf_getElem]
    rw [this, List.getD_eq_getElem _ _ (l ▸ hk), lookup_map _ (List.getElem_mem _), (A.sort_nodup _).idxOf_getElem]
    rfl
  unfold onRow
  rw [← sum_congr rfl e]
  rfl
end Refine.MoulinMajorityFull.Audit
