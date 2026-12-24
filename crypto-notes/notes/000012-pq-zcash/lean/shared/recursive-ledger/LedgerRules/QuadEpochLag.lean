import LedgerRules.QuadSlotDuties
/-! The window with two = false under a lag that changes at epoch boundaries only (lg j in epoch j): the slot's half. Conjecture: off a boundary it double spends.
    The design's own use of the lag (spine, last) is not covered. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (lg : Nat → Nat) (cv : Bool) (d m K : Nat)
@[reducible] def Par.lagAt (t : Nat) : Par := { P with lag := lg (t / P.E) }
inductive RunL : List (View W) → Win W × Ch W → Prop
  | nil : RunL [] (hQuad P false cv d m K).init
  | snoc {vs s v s'} : RunL vs s → Fits (P.lagAt lg vs.length) (hQuad P false cv d m K) vs.length v →
      (hQuad (P.lagAt lg vs.length) false cv d m K).step o s vs.length v = .ok s' → RunL (vs ++ [v]) s'
variable {P lg cv d m K} (hP : P.Ok) (h0 : P.lag = 0) (hg : ∀ j, lg j + 1 < P.E)
include hP h0 hg
theorem runL {vs s} (r : RunL o P lg cv d m K vs s) :
    ∃ w, Run o P (hGap P false 0) vs w ∧ s.1 = w.strip ∧ s.2.Is o (P.lagAt lg vs.length) false vs := by
  induction r with
  | nil => refine ⟨_, .nil, rfl, ?_, ?_, ?_⟩ <;> simp [hQuad, nlink, Par.x, chQuad, nxt]
  | @snoc vs s v s' _ f e ih =>
    obtain ⟨w, r, a, i⟩ := ih
    obtain ⟨s1, c⟩ := s
    cases a
    have hQ : (P.lagAt lg vs.length).Ok := { hP with lag := hg _ }
    have ff : ∀ g ∈ v.pairs, P.fit false vs.length g := fun g mg =>
      ⟨Nat.le_trans (f.2.2 g mg).1 (Nat.div_le_div_right (by omega)), (f.2.2 g mg).2⟩
    have e' : (v.pairs.foldlM (Win.file P false vs.length) w.strip).map _ = .ok s' := e
    cases q : v.pairs.foldlM (Win.file P false vs.length) w.strip <;> rw [q] at e' <;> cases e'
    next y =>
    obtain ⟨w', e1, e2⟩ := (stepQd (cv := cv) (d := d) (m := m) (K := K) o hP ff w c).1 _ (by simp only [hQuad, q]; rfl)
    obtain ⟨rfl, _⟩ := (fold_ok false hP fun g mg => fit_idx false hP (ff g mg)).1 q
    refine ⟨w', .snoc r ⟨f.1, f.2.1, ff⟩ e1, (Prod.mk.inj e2).1, ?_⟩
    have j := i.step (two := false) o hQ nofun (u := w.strip.add P false vs.length v.pairs) f.2.2 fun z1 z2 => by
      show (w.add P false vs.length v.pairs).s0 = _
      rw [(run_inv o false hP r).st, add_winOf o false hP ff]; exact if_pos (And.intro z1 z2)
    generalize hn : vs ++ [v] = us at *
    have ln : us.length = vs.length + 1 := by simp [← hn]
    by_cases b : us.length / P.E = vs.length / P.E
    · simpa only [Par.lagAt, b] using j
    · have := ep_bounds (P := P) vs.length
      have z : us.length = vs.length / P.E * P.E + P.E := Classical.byContradiction fun z => b (ep_eq (by omega) (by omega))
      have k : ∀ u, u < P.E → (us.length - 1 - u) / P.E = vs.length / P.E := fun u l => ep_eq (by omega) (by omega)
      have := hg (vs.length / P.E); have := hg (us.length / P.E)
      have x1 : nlink (P.lagAt lg vs.length) false us.length = nlink (P.lagAt lg us.length) false us.length :=
        (k (lg _ / 2) (by omega)).trans (k (lg _ / 2) (by omega)).symm
      have x2 : (P.lagAt lg vs.length).x us.length = (P.lagAt lg us.length).x us.length :=
        (k (lg _) (by omega)).trans (k (lg _) (by omega)).symm
      exact ⟨x1 ▸ j.base, x1 ▸ j.last, x2 ▸ j.cur⟩
/-- once, across any such schedule -/
theorem lag_once (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) {D vs s} (r : RunL o P lg cv d m K vs s)
    (nc : NC o.H (zero o) D) (fc : filesCQuad o false (setOf P false vs) (P.x vs.length) ⊆ D) :
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn ps rows, Shows o (hQuad P false cv d m K) mk g.2 →
      Shows o (hQuad P false cv d m K) mk g'.2 → b.toNat ≤ g.1 / P.E → n ≤ vs.length → (P.lagAt lg n).x n = g'.2.1 →
      RunL o P lg cv d m K (vs.take n) sn → (true, mk, b) ∈ ps → ps.length = P.C →
      rowsC o d (rows.drop (m + P.C)) ⊆ D → ¬ HistOk o P (hQuad P false cv d m K) sn g'.2.1 ps rows := by
  obtain ⟨w, r, _, _⟩ := runL o hP h0 hg r
  have i := run_inv o false hP r
  refine i.apart.imp_of_mem fun {a a'} ma ma' ⟨le, ap⟩ mk b n sn ps rows sh sh' hb hn' hx rn hm pl c ⟨hs, ok⟩ => ?_
  have xn : (P.lagAt lg n).x n ≤ P.x n := Nat.div_le_div_right (by omega)
  have xm : P.x n ≤ P.x vs.length := Nat.div_le_div_right (by omega)
  have xl := x62 o hP i
  obtain ⟨_, _, _, j⟩ := runL o hP h0 hg rn
  have rt : (hQuad P false cv d m K).root o sn = chQuad o false (setOf P false vs) (a'.2.1 - false.toNat) := by
    refine j.cur.trans ?_
    rw [List.length_take, Nat.min_eq_left hn', hx]
    exact chQuad_congr o _ fun y l => set_stable false hP i.fit hn' (by have := x_shut (P := P) false n; omega)
  rw [rt] at ok
  have snd := chkQuad_sound o false cv d m hP ho hn sp nc (fun _ y => fc (filesCQuad_mono o (by omega) y)) (by omega) hm
    (by have := congrArg List.length hs; simp [hQuad] at this; omega) c ok
  have i1 := fit_idx false hP (i.fit a ma); have i2 := fit_idx false hP (i.fit a' ma')
  have tm : a.1 / P.E ≤ a'.1 / P.E := Nat.div_le_div_right le
  have pk := pick_shows (K := 0) (t := a.1) o false sh (.inr rfl) i1
  have : a.1 / P.E ≠ a'.2.1 := fun e => ap (a.1 / P.E, nfAt o P mk (a.1 / P.E)) (by rw [shows_dated (K := 0) o false sh', e]; simp) pk
  have : a.1 / P.E ≠ a'.2.1 + 1 := fun e => ap (a.1 / P.E, nfAt o P mk (a.1 / P.E)) (by rw [shows_dated (K := 0) o false sh', e]; simp) pk
  exact snd _ (by simp; omega) hb (.inl rfl) ((mem_setOf P false).2 ⟨a, ma, pk⟩)
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.lag_once
