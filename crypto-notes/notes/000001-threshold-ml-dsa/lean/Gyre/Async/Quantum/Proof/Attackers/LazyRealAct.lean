import Gyre.Async.Quantum.Proof.Attackers.LazyRealDeal
open Gyre.Async.Hashed Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
theorem joined_of_live {c : C L} {x : Proc ℕ (V L)} {s y} (h : c.live x s = some y) : x.joinedAt s = some y := by
  unfold Ctx.live at h
  split at h
  exacts [h, nomatch h]
theorem mem_of_dealtAt {x : Proc ℕ (V L)} {s b keys H} (h : x.dealtAt s b = some (keys, H)) : .dealt s keys H ∈ x.mem := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · split at e
    · rename_i g; cases e; exact g.1 ▸ hy
    · cases e
  · cases e
theorem places_le {s : Sd L} {lvs : List (Leaf ℕ (V L))} (h : placesOk .none s lvs = true) (hf : s.f ≤ 63) : lvs.length ≤ 64 := by
  simp only [placesOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.2
  simp only [Faults.none, Bool.false_eq_true, if_false] at this
  omega
theorem all_eq {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, e => by rw [List.all_cons, List.all_cons, e a (by simp), all_eq fun b hb => e b (by simp [hb])]
theorem rd_all {α : Type} {f : ((i : ι) → X i) → α → Bool} {l : List α} {n k : ℕ} (h : ∀ a ∈ l, Rd n fun t => f t a)
    (hl : l.length ≤ k) : Rd (k * n) fun t => l.all (f t) :=
  Rd.list h hl fun _ _ e => all_eq e
set_option maxHeartbeats 400000 in
theorem realDealing (hB : Dealing L) : RealDealing L := by
  intro ι X ok c o u w μ₀ μ hR hS h1 hμ D hD au x way a hx
  have other := (hB ι X ok c o u w μ₀ μ hR hS h1 hμ au x a hx).mono (Nat.le_add_right _ (2 ^ 18))
  have live {s y} (h : c.live x s = some y) : ok s := hx.joined s y (joined_of_live h)
  cases a <;> try exact other
  case deal s b keys N =>
    refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.prevFor .none x s b) fun prev _ =>
      Rd.ite (p := ((x.dealtHd s b).isNone && decide (keys.length = s.n) && keys.all (fun g => decide (g.length = s.f + 1)) &&
        nOk s y.1 N && (decide (b = 1) || decide (b = 2) && x.has (.fellBack s) || decide (b = 3 ∧ c.circ.rows s prev ≠ 0))) = true)
        (fun e => ?_) fun _ => Rd.const _
    have hz := hS s (live hy)
    have hN : N.length ≤ 63 := by
      simp only [nOk, Bool.and_eq_true, decide_eq_true_eq] at e; have := hz.f; omega
    have := appAll (fun t z => (z, headerOn (D t) c (o t) s y.1 prev N keys z)) (rd_dealt hR hz y.1 prev hN keys y.2)
      fun z => (rd_headerOn hD hR hz (live hy) hμ y.1 prev hN keys z).comp (z, ·)
    refine (this.factor fun t t' e => ?_).mono (by omega)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 : (c.layout s prev).map (fun v => (tab c (o t)).dealPt s y.1 prev N keys y.2 v y.1) =
        (c.layout s prev).map fun v => (tab c (o t')).dealPt s y.1 prev N keys y.2 v y.1 :=
      List.map_congr_left fun v hv => by
        have m : v ∈ vals c s prev := List.mem_cons_of_mem _ hv
        simpa only [dealt, cut, if_pos m] using congrFun (congrFun (congrArg (·.2.2) e1) y.1) v
    have e4 (l) (hl : l ∈ s.members.filter fun l => decide (l ≠ y.1)) :
        (tab c (o t)).mkItem s y.1 prev N keys y.2 l = (tab c (o t')).mkItem s y.1 prev N keys y.2 l := by
      simpa only [dealt, if_pos (List.mem_filter.1 hl).1] using congrFun (congrArg (·.1) e1) l
    rw [header_eq hR, header_eq hR, e2]
    exact congrArg₂ (fun a b => some ({ facts := [.dealt s keys _, .first s y.1 _, .good s y.1 _ [] [], .pts s y.1 _ a] ++ b } :
      Res ℕ (V L))) e3 (List.map_congr_left fun l hl => by rw [e4 l hl])
  case good s i H =>
    refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := x.frame s i (1, none, H.b, 0)) fun z _ => ?_
    cases z <;> try exact Rd.const _
    rename_i H' key item _
    have hz := hS s (live hy)
    refine (Rd.cond (m := u) ((rd_pass hD hR hz way (live hy) hμ i H y.1 key item).comp (decide (H = H' ∨ countedHere .none x s H.b i = some H) &&
      (x.goodOn s i H).isNone && c.onHeld .none x s H && ·)) (rd_stream hR hz H.b i y.1 (key.headD 0) H.prev fun t t' e => ?_)
      (Rd.const none)).mono (by omega)
    exact congrArg (fun a => some ({ facts := [.good s i H key item, .pts s i H a] } : Res ℕ (V L)))
      (List.map_congr_left fun v hv => congrArg (· + _) (e v (List.mem_cons_of_mem _ hv)))
  case answer s b h =>
    refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := x.dealtAt s b) fun ⟨keys, H⟩ hd =>
      Rd.bind₀ (o := x.frame s h (17, none, b, 0)) fun z _ => ?_
    cases z <;> try exact Rd.const _
    rename_i H' ls _
    refine Rd.ite (fun e => ?_) fun _ => Rd.const _
    have hm : ∀ l ∈ ls, l ∈ s.members := by
      simp only [memberSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e; exact e.1.2.2
    refine ((rd_dealt hR (hS s (live hy)) y.1 H.prev (hx.dealt _ _ _ (mem_of_dealtAt hd)).2 keys y.2).factor
      fun t t' e => ?_).mono (by omega)
    refine congrArg (fun a => some ({ facts := [toPosition s y.1 h (.answer b _ a)] } : Res ℕ (V L))) (List.map_congr_left fun l hl => ?_)
    refine congrArg (fun a => c.mkLeaf s y.1 H.prev H.N l (keyOf keys l) a h) ?_
    simpa only [dealt, if_pos (hm l (List.mem_filter.1 hl).1)] using congrFun (congrArg (·.1) e) l
  case forward s b i l =>
    refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := x.firstHd s b i) fun H _ =>
      Rd.bind₀ (o := x.frame s i (18, none, b, 0)) fun z _ => ?_
    cases z <;> try exact Rd.const _
    rename_i lvs _
    dsimp only
    cases lvs.find? fun lf => decide (lf.l = l)
    · exact Rd.const _
    · rename_i lf
      exact ((rd_valid hD hR (hS s (live hy)) way i H l y.1 lf).factor fun t t' e => by
        simp only [Option.filter_some, e]).mono (by omega)
  case rebuild s b i hs =>
    refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := countedHere .none x s b i) fun H _ =>
      Rd.bind₀ (o := s.party i) fun q _ => ?_
    have hz := hS s (live hy)
    dsimp only
    generalize (hs.filterMap _) = lvs
    by_cases e : placesOk .none s lvs = true
    · have hl := places_le e hz.f
      refine (Rd.cond (m := 1 + (2 * μ₀ + u) + (u + 64)) ((rd_all (fun lf _ => rd_valid hD hR hz way i H y.1 lf.h lf) hl).comp fun z =>
        decide (y.1 ≠ i) && (x.ptsOn s i H).isNone && (c.prevFor .none x s b).isSome && (placesOk .none s lvs && z) &&
          !(s.members.any fun h => x.madeTo s y.1 h (5, none, b, i)))
        (Rd.cond (m := u + 64) (rd_testHere hD hR hz way x i H y.1 lvs)
          ((rd_stream hR hz H.b i y.1 ((c.keyFrom s lvs).headD 0) H.prev fun t t' e => ?_).mono (by omega))
          (((Rd.map (fun lf _ => rd_stub hD lf) hl).comp fun zs => some ({ facts := (.failed s b i q ::
            (s.members.filter fun h => decide (h ≠ i)).map fun h => toPosition s y.1 h (.complaint i b zs)) } : Res ℕ (V L))).mono
              (by omega))) (Rd.const none)).mono (by omega)
      exact congrArg (fun a => some ({ facts := [.keyed s i H _, .pts s i H a] } : Res ℕ (V L)))
        (List.map_congr_left fun v hv => congrArg (· + _) (e v (List.mem_cons_of_mem _ hv)))
    · exact Rd.of_all fun _ _ => by simp [e]
  case confirm s b i l =>
    refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := countedHere .none x s b i) fun H _ =>
      Rd.bind₀ (o := s.party i) fun q _ => Rd.bind₀ (o := complaintOf .none x s b i H l) fun zs _ => ?_
    have hz := hS s (live hy)
    by_cases e : placesOk .none s zs = true
    · refine Rd.mono (n := 64 * 9 + 8 + (1 + (2 * μ₀ + u))) ?_ (by omega)
      exact (((rd_all (fun z _ => rd_leads hD way hz.n i H l z) (places_le e hz.f)).pair (rd_rooted hD c way hz.n i H l)).pair
        (rd_testHere hD hR hz way x i H l zs)).comp fun z => if (c.prevFor .none x s b).isSome && !x.has (.failed s b i q) &&
          (placesOk .none s zs && z.1.1 && z.1.2) && !z.2 then some ({ facts := [.failed s b i q] } : Res ℕ (V L)) else none
    · exact Rd.of_all fun _ _ => by simp [e]
  case relay s b i l hs =>
    refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := countedHere .none x s b i) fun H _ =>
      Rd.bind₀ (o := s.party i) fun q _ => ?_
    have hz := hS s (live hy)
    by_cases e : hs.length = s.f + 1
    · refine (Rd.list (k := 64) (L := hs) (fun h _ => rd_helpFrom hD hR hz way x b i H y.1 h) (by have := hz.f; omega)
        fun t t' e => ?_).mono (by omega)
      have e1 : (hs.all fun h => (Hashed.helpFrom (D t) (tab c (o t)) x way s b i H y.1 h).isSome) =
          hs.all fun h => (Hashed.helpFrom (D t') (tab c (o t')) x way s b i H y.1 h).isSome :=
        all_eq fun h hh => by rw [e h hh]
      have e2 : c.atPosition s.f (c.cols s H.prev).length hs (fun h => (Hashed.helpFrom (D t) (tab c (o t)) x way s b i H y.1 h).getD []) l =
          c.atPosition s.f (c.cols s H.prev).length hs (fun h => (Hashed.helpFrom (D t') (tab c (o t')) x way s b i H y.1 h).getD []) l := by
        exact List.map_congr_left fun k _ => congrFun (interp_congr c.I fun h hh => by
          simp only [e h (List.mem_of_mem_take hh)]) l
      exact congrArg₂ (fun (a : Bool) z => if x.has (.failed s b i q) && c.onHeld .none x s H && (complaintOf .none x s b i H l).isSome &&
        memberSet s hs && decide (hs.length = s.f + 1) && a && !x.madeTo s y.1 l (23, none, b, i) then
          some ({ facts := [toPosition s y.1 l (.relay i b z)] } : Res ℕ (V L)) else none) e1 e2
    · exact Rd.of_all fun _ _ => by simp [e]
def entryOf (D : Digs ℕ (V L)) (c : C L) (j : Sd L → Option (ℕ × Share (V L))) : Fact ℕ (V L) → Option (List ℕ × List (List (V L)))
  | .made s l (.deal Hd key item) => let r := c.mkRoot s (((j s).map (·.1)).getD 0) Hd.prev Hd.N l key item
    some (levels D (Plan.lg s.m) (r.dropLast.map (leafDig D)) ++ r.getLast?.toList.map (D.leaf · 0), [])
  | .dealt s keys Hd => (j s).map fun y => let zs := totals c (c.weighs s y.1 Hd) s y.1 Hd.prev Hd.N keys y.2
    (levels D (Plan.lg s.m) (totalDigs D zs), zs.map (·.frag))
  | _ => none
theorem see_eq (p : Game.Setup L) (D c σ) :
    (see p D c σ).2 = σ.procs.flatMap fun x => x.mem.filterMap (entryOf D c x.joinedAt) := rfl
theorem rd_entryOf {D : ((i : ι) → X i) → Digs ℕ (V L)} {ok : Sd L → Prop} {c : C L} {o : ((i : ι) → X i) → C L} {u w μ₀ μ : ℕ}
    (hD : RdD D) (hR : Rds ok c μ₀ μ o) (hS : ∀ s, ok s → Sized c u w s) {x : Proc ℕ (V L)} (hx : Held ok x) {y} (hy : y ∈ x.mem) (j) :
    Rd (if y matches .dealt .. then 256 * u + μ₀ + 2 ^ 12 else 2 ^ 12) fun t => entryOf (D t) (tab c (o t)) j y := by
  cases y <;> try exact Rd.const _
  case made s l pay =>
    cases pay <;> try exact Rd.const _
    rename_i H key item
    have hm := members_le (hS s (hx.made _ _ _ _ _ hy)).n
    generalize e : c.mkRoot s (((j s).map (·.1)).getD 0) H.prev H.N l key item = r
    have hr : r.length ≤ 129 := by rw [← e]; simp [Ctx.mkRoot]; omega
    have := Rd.comp₂ (fun a b => some (a ++ b, ([] : List (List (V L)))))
      (rd_levels7 hD (lg_le hm) (Rd.map (L := r.dropLast) (k := 128) (fun z _ => rd_leafDig hD z) (by simp; omega)))
      (Rd.map (L := r.getLast?.toList) (k := 1) (fun z _ => hD.leaf z 0) (by cases r.getLast? <;> simp))
    subst e
    exact this.mono (by norm_num)
  case dealt s keys H =>
    have hz := hS s (hx.dealt _ _ _ hy).1
    have hm := members_le hz.n
    show Rd (256 * u + μ₀ + 2 ^ 12) fun t => (j s).map _
    cases j s
    · exact Rd.const _
    rename_i y
    have h1 : Rd (192 * u + μ₀) fun t => totals (tab c (o t)) ((tab c (o t)).weighs s y.1 H) s y.1 H.prev H.N keys y.2 :=
      ((rd_dealt hR hz y.1 H.prev (hx.dealt _ _ _ hy).2 keys y.2).pair (hR.colW s y.1 H.prev H.N (H.roots.take s.n))).factor
        fun t t' e => by
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          rw [show (tab c (o t)).weighs s y.1 H = (tab c (o t')).weighs s y.1 H from e2, totals_eq, totals_eq, e1]
    have h2 (zs : List (Leaf ℕ (V L))) (hl : zs.length ≤ 128) : Rd (128 + 896) fun t =>
        some (levels (D t) (Plan.lg s.m) (totalDigs (D t) zs), zs.map (·.frag)) :=
      (rd_levels7 hD (lg_le hm) (rd_totalDigs hD hl)).comp fun z => some (z, zs.map Leaf.frag)
    refine Rd.mono (n := 192 * u + μ₀ + (128 + 896)) ?_ (by omega)
    exact Rd.app (fun t zs => some (levels (D t) (Plan.lg s.m) (totalDigs (D t) zs), zs.map (·.frag))) h1
      fun _ => h2 _ ((List.length_map _).trans_le hm)
end Gyre.Async.Quantum.Lazy.RealD
