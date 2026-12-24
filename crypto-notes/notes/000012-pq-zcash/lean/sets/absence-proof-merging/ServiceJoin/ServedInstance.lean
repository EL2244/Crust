import ServiceJoin.JoinLiveness
import ServiceJoin.DerivedCacheTruth
import LedgerRules.QuadSlotGames
import LedgerRules.TermOrder
/-! An instance of Theorems 1 and 2 at the page's sizes: a chain of one year, four lists served, derived and bound, and a spent note refused. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {cv : Bool} {d m K : Nat}

/-- A chain goes on with any block that fits and shows new words. -/
theorem chain_snoc (hP : P.Ok) {vs as s v} (r : Run o P (hQuad P false cv d m K) vs s) (an : Ancs o P (hQuad P false cv d m K) vs as)
    (f : Fits P (hQuad P false cv d m K) vs.length v) (n : (shown v.pairs).Nodup) (h : ∀ x ∈ shown v.pairs, x ∉ shown (acts vs)) :
    ∃ s as, Run o P (hQuad P false cv d m K) (vs ++ [v]) s ∧ Ancs o P (hQuad P false cv d m K) (vs ++ [v]) as := by
  obtain ⟨w, r', a, _⟩ := runQuad_hist o (two := false) hP nofun r
  obtain ⟨s1, c⟩ := s; cases a
  obtain ⟨w', e⟩ := win_live o false hP r' f n h
  obtain ⟨s', e⟩ := (stepQd (cv := cv) (d := d) (m := m) (K := K) o hP f.2.2 w c).2 w' e
  have r2 := Run.snoc r f e
  have sp : ∀ (y : Anc W) k, y.n = vs.length + 1 → k ≤ vs.length + 1 → spW o P (as ++ [y]) k = spW o P as k := fun y k u l => by
    have := P.x_mono l
    simp only [spW, oldOf, spOf, List.filter_append, List.take_append_of_le_length (an.len ▸ l), List.filter_cons, List.filter_nil, u]
    rw [if_neg (c := decide (P.x (vs.length + 1) + 1 = P.x k) = true) (by simp; omega), List.append_nil]
  refine ⟨s', as ++ [⟨vs.length + 1, root o DomainTagNumber.nd P.dH ((vs ++ [v]).map (·.root)), (hQuad P false cv d m K).root o s', spW o P as (vs.length + 1)⟩], r2,
    by simp [an.len], fun k y q => ?_⟩
  rcases Nat.lt_or_ge k as.length with l | l
  · rw [List.getElem?_append_left l] at q
    have l' : k ≤ vs.length := an.le q
    rw [List.take_append_of_le_length l', sp _ k rfl (by omega)]; exact an.opn k y q
  · have u := (List.getElem?_eq_some_iff.1 q).1
    have : k = vs.length + 1 := by have := an.len; simp at u; omega
    subst this
    rw [List.getElem?_append_right l, an.len, Nat.sub_self] at q; cases q
    rw [List.take_of_length_le (by simp), sp _ _ rfl (Nat.le_refl _)]; exact ⟨rfl, rfl, ⟨_, r2, rfl⟩, rfl⟩

/-- Block 0 shows the pair (g, g'), and n empty blocks follow. -/
def oneSpend (o : Ops W) (g g' : W) (n : Nat) : List (View W) := ⟨[(0, g, g')], zero o⟩ :: .replicate n ⟨[], zero o⟩
theorem oneSpend_ex (hP : P.Ok) (hI : 0 < P.dI) (g g' : W) : ∀ n, n + 1 < 2 ^ P.dH → ∃ s as,
    Run o P (hQuad P false cv d m K) (oneSpend o g g' n) s ∧ Ancs o P (hQuad P false cv d m K) (oneSpend o g g' n) as
  | 0, l => chain_snoc (vs := []) (as := (Arch.init o P (hQuad P false cv d m K)).ancs) hP .nil
      Spec.init.anc ⟨l, Nat.one_lt_two_pow (by omega), by simp⟩ (by simp [shown, dated]) nofun
  | n+1, l => by
    obtain ⟨s, as, r, an⟩ := oneSpend_ex hP hI g g' n (by omega)
    have := chain_snoc (v := ⟨[], zero o⟩) hP r an ⟨by simpa [oneSpend] using l, Nat.two_pow_pos _, nofun⟩ .nil nofun
    rwa [oneSpend, List.cons_append, ← List.replicate_succ'] at this
theorem oneSpend_set (g g' : W) (n w) : setOf P false (oneSpend o g g' n) w = if w = 0 then [g] else [] := by
  have : ∀ k, ((List.replicate n (⟨[], zero o⟩ : View W)).zipIdx k).flatMap (fun (v, t) => v.pairs.filterMap fun g => if !false ∧ t / P.E ≠ w then none else
    if g.1 = w then some g.2.1 else if g.1 + 1 = w then some g.2.2 else none) = [] := fun k =>
    List.flatMap_eq_nil_iff.2 fun ⟨v, t⟩ q => by cases List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx q); rfl
  simp only [setOf, oneSpend, List.zipIdx_cons, List.flatMap_cons, this]
  by_cases e : w = 0 <;> simp [e, eq_comm]

/-- ports in use for the keys ka 0, …, ka (c - 1), all born in epoch 0 -/
def born0 (ka : Nat → W) (c : Nat) : Rows W := (List.range c).map fun j => ⟨[ka j], [0], [true], []⟩
local notation "P4" => Par.stdFour
local notation "nf" k:max w:max => finOf (val o) Par.stdFour true k w
/-- the tree with the four segments S(0, 103; L), for the lists of ka 0, …, ka 3 -/
def segments (o : Ops W) (ka : Nat → W) : W := tr o 5 (hl o (fun _ => 0) (fun j => dg0 o 0 fun w => finOf (val o) P4 true (ka j) (.ofNat w)) 0 103)
/-- The chain has 103 closed epochs of 4,096 blocks, and the note of k is spent in its first block. Four other notes are listed.
The service's cache is made by Serve and Join alone (no step reads a key) and holds the four segments; Spend passes on all four notes.
The sizes are the circuits': 4,095 rows and 98 lifts in Serve, 112 values in a lane of Derive, 32 pages.
Own's table has any number K' of rows. At K' = 0 it can read nothing, so every absence comes from Serve. -/
theorem served (ho : Gap.Ord o.lt) (K' : Nat) (ka : Nat → W) (k : W)
    (free : ∀ j < 4, ∀ w < 103, nf (ka j) (.ofNat w) ≠ nf k 0 ∧ o.lt (zero o) (nf (ka j) (.ofNat w)) = true ∧ o.lt (nf (ka j) (.ofNat w)) (oneQuad (val o)) = true) :
    let vs := oneSpend o (nf k 0) (nf k 1) (103 * 4096 + 511)
    ∃ as a, Can o P4 as a ∧ Evt fun D => RecursiveRows.Ctx o P4 13 8 5 D vs as ∧
      (∃ i ≤ 3, ∃ a0, DerB o P4 true 13 5 D 4095 K' 98 65 112 i 0 (hc o (cr a0 a (segments o ka)))) ∧
      ValB o P4 true 13 5 D 4095 K' 98 65 112 a 103 (born0 ka 4) := by
  intro vs
  obtain ⟨s, as, rn, an⟩ := oneSpend_ex (o := o) (cv := true) (d := 13) (m := 8) (K := 16384) stdFour_ok (by decide) (nf k 0) (nf k 1) (103 * 4096 + 511) (by decide)
  have fit : ∀ y, (setOf P4 false vs y).length / 3 < 4 ^ (13 + 1) := fun y => by rw [oneSpend_set]; split <;> simp
  obtain ⟨y, hy⟩ : ∃ y, as[103 * 4096 + 512]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [an.len, oneSpend, List.length_cons, List.length_replicate]; omega)⟩
  have x : Par.x P4 (103 * 4096 + 512) = 103 := by decide
  let A : Arch W _ := { Arch.init o P4 (hQuad P4 false true 13 8 16384) with ancs := as }
  have sp : ∀ j < 4, Span o P4 true (setOf P4 false vs) (ka j) 0 103 := fun j l w _ u =>
    ⟨by rw [oneSpend_set]; split; exact fun q => (free j l w u).1 (List.mem_singleton.1 q); nofun, (free j l w u).2⟩
  obtain ⟨_, _, _, e⟩ := serv_live (A := A) stdFour_ok ho rn an fit (by decide) (dp := 5) (K := 4095) (K' := K') (L := 98) (L' := 65) (n := 112) (sz := 98)
    (l := fun _ => 0) (g := fun j w => nf (ka j) (.ofNat w)) (p := fun j => dg0 o 0 fun w => nf (ka j) (.ofNat w)) (fun _ _ c => if_pos c) (by decide) (by decide) (by decide) 1 _ y hy
    fun j l => x.symm ▸ ⟨by decide, sp j l⟩
  obtain ⟨a0, _, i, li, e1, -, e2⟩ := join_live (A := A) e stdFour_ok ho rn an fit (by decide) (sz := 98) (by decide) (by decide) (by decide) (l := fun _ => 0) (b := fun _ => 0) (ka := ka)
    (t := 1) (t' := 0) hy fun j l => x.symm ▸ ⟨Nat.le_refl _, by decide, by decide, sp j l⟩
  rw [x] at e1 e2
  have v := val_of (e := 103) (ports := born0 ka 4) e2 fun r q _ => by
    obtain ⟨j, l, rfl⟩ := List.mem_map.1 q; have l := List.mem_range.1 l
    exact ⟨j, by omega, 0, UInt64.le_refl _, if_pos ⟨l, by decide⟩⟩
  refine ⟨as, _, ⟨_, y, hy, rfl⟩, ((Evt.sub _).and ((Evt.sub _).and ((Evt.all 8 fun j _ => Evt.mem _).and (e1.and v)))).mp fun D ⟨c1, c2, c3, c4, c5⟩ =>
    ⟨⟨stdFour_ok, ⟨_, s, rn, an⟩, c1, c2, c3, fit, by decide, by decide⟩, ⟨i, li, a0, c4⟩, c5⟩⟩

theorem termOrder : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  have := Term.slt_total a b; unfold Term.lt; cases h : a.slt b <;> cases g : b.slt a <;> simp_all⟩
/-- Free terms, ordered with 0 least and all ones greatest: a hash without collisions. -/
def free : Ops Term := symOps (ended Term.lt (zero (symOps Term.lt)) (oneQuad (val (symOps Term.lt))))
/-- All the hypotheses of Der.tr and Val.sem hold together on that chain, for the served cache and the four spends,
and no derivation lets Spend pass on the spent note. -/
theorem served_free (K' : Nat) : let o := free; let g := finOf (val o) P4 true (.seed 4); let vs := oneSpend o (g 0) (g 1) (103 * 4096 + 511)
    Gap.Ord o.lt ∧ Safe.NumInj o ∧ Ends o ∧ ∃ as a, Can o P4 as a ∧ Evt fun D => NC o.H (zero o) D ∧ RecursiveRows.Ctx o P4 13 8 5 D vs as ∧
      (∃ i ≤ 3, ∃ a0, DerB o P4 true 13 5 D 4095 K' 98 65 112 i 0 (hc o (cr a0 a (segments o .seed)))) ∧
      ValB o P4 true 13 5 D 4095 K' 98 65 112 a 103 (born0 .seed 4) ∧ ¬ Val o P4 true 13 5 D a 103 (born0 (fun _ => .seed 4) 1) := by
  intro o g vs
  have ⟨t, en⟩ := ended_ok termOrder
  have ho : Gap.Ord o.lt := ord_of t
  obtain ⟨as, a, c, e⟩ := served ho K' .seed (.seed 4) fun j l w _ => ⟨fun q => by
    injection q with _ q; injection q with q; injection q; omega, (en _).1 nofun, (en _).2 nofun⟩
  refine ⟨ho, numInj_sym _, en, as, a, c, e.mp fun D ⟨x, d, v⟩ => ⟨nc_sym _ D, x, d, v, fun u => ?_⟩⟩
  have := (u.sem ho (numInj_sym _) en (nc_sym _ D) x c ⟨[.seed 4], [0], [true], []⟩ (List.mem_map.2 ⟨0, by decide, rfl⟩) rfl 0 (Nat.le_refl _) (by decide)).1
  rw [oneSpend_set] at this; exact this (.head _)
/-- a list of the shape that any_live takes: two values of one key, served apart and merged -/
example (k : W) : ∃ y, Lst o P4 true 0 k 0 2 y :=
  ⟨_, .mg (.dn (.bot (a := k)) fun _ => rfl) (.dn (.bot (l := 1) (a := k)) fun _ => rfl) (by omega) (by omega) (by omega)⟩
end LedgerRules.ChainCircuits.Jn
#print axioms LedgerRules.ChainCircuits.Jn.served
#print axioms LedgerRules.ChainCircuits.Jn.served_free
