import Moulin.Proof.Majority.Roster.LoneChainPut
import MoulinUnaided.Proof.Whole.Crs.ChainRuns
import MoulinUnaided.Proof.Whole.Crs.CoinBase
open Common MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Shared.Gauss.Tool.Hyb (avg_comm avg_const)
open MoulinUnaided.Whole.LatticeCommit (Pledge Bits Value)
open MoulinUnaided.Whole.KeyStore (Ring)
open MoulinUnaided.Whole.KeyStore.Chain (look_cons look_filter look_map look_none)
open MoulinUnaided.Whole.CrsLayer.Chain (Tame Level Began Head head_seen)
variable {G : Moulin.Engine.Setup} {β ι : Type} {ρ : Moulin.Engine.Rules G}

abbrev Place := ℕ × Fin 4
abbrev Values := List (Place × Moulin.Engine.Piece × Bits)
abbrev Waits := List (Place × PMF (Moulin.Engine.Piece × Bits))
def meanW : Waits → (Values → ℝ≥0∞) → ℝ≥0∞
  | [], g => g []
  | y :: t, g => avg y.2 fun b => meanW t fun l => g ((y.1, b) :: l)
theorem meanW_avg (p : Waits) (μ : PMF β) (g : Values → β → ℝ≥0∞) : meanW p (fun l => avg μ (g l)) = avg μ fun b => meanW p (g · b) := by
  induction p generalizing g with
  | nil => rfl
  | cons y t ih => simp only [meanW, ih]; exact avg_comm ..
theorem meanW_congr {p : Waits} {g g' : Values → ℝ≥0∞} (h : ∀ l, l.map (·.1) = p.map (·.1) → g l = g' l) : meanW p g = meanW p g' := by
  induction p generalizing g g' with
  | nil => exact h [] rfl
  | cons y p ih => exact congrArg (avg y.2) (funext fun b => ih fun l e => h ((y.1, b) :: l) (congrArg (y.1 :: ·) e))
theorem meanW_append {n : ℕ} (key : Fin n → Place) (μ : Fin n → PMF (Moulin.Engine.Piece × Bits)) (p : Waits) (g : Values → ℝ≥0∞) :
    meanW (.ofFn (fun e => (key e, μ e)) ++ p) g = avg (each n μ) fun y => meanW p fun l => g (.ofFn (fun e => (key e, y e)) ++ l) := by
  induction n generalizing g with
  | zero => exact (avg_const _ _).symm
  | succ n ih =>
    refine Eq.trans ?_ (Moulin.Engine.Base.mean_each_succ _ _).symm
    rw [List.ofFn_succ, List.cons_append, meanW]
    refine congrArg _ (funext fun b => (ih _ _ _).trans ?_)
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.cons_append]
    rfl
theorem take (p : Waits) (x : Place) (y : Moulin.Engine.Piece × Bits) : ∃ (q : Waits) (ins : Moulin.Engine.Piece × Bits → Values → Values),
    (∀ g, meanW p g = avg ((p.lookup x).getD (.pure y)) fun b => meanW q fun l => g (ins b l)) ∧
    (∀ b ∈ ((p.lookup x).getD (.pure y)).support, ∀ l : Values, l.map (·.1) = q.map (·.1) → ((ins b l).lookup x).getD y = b) ∧
    (∀ b l x', x' ≠ x → (ins b l).lookup x' = l.lookup x') ∧ (∀ x', x' ≠ x → q.lookup x' = p.lookup x') ∧ q ⊆ p := by
  induction p with
  | nil => exact ⟨[], fun _ l => l, fun g => (avg_const _ _).symm, fun b hb l e => by
      cases (PMF.mem_support_pure_iff _ _).1 hb; cases List.map_eq_nil_iff.1 e; rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, List.Subset.refl _⟩
  | cons a p ih =>
    obtain ⟨x₀, μ⟩ := a
    by_cases e : x = x₀
    · subst e
      refine ⟨p, fun b l => (x, b) :: l, fun g => by rw [List.lookup_cons_self]; rfl, fun b _ l _ => by rw [List.lookup_cons_self]; rfl,
        fun b l x' h => by rw [look_cons, if_neg h], fun x' h => by rw [look_cons, if_neg h], List.subset_cons_self _ _⟩
    obtain ⟨q, ins, h1, h2, h3, h4, h5⟩ := ih
    rw [look_cons, if_neg e]
    refine ⟨(x₀, μ) :: q, fun b l => l.head?.elim l fun z => z :: ins b l.tail, fun g => ?_, fun b hb l hl => ?_, fun b l x' h => ?_,
      fun x' h => by rw [look_cons, look_cons, h4 x' h], List.cons_subset_cons _ h5⟩
    · simp only [meanW, h1]; exact avg_comm ..
    · obtain _ | ⟨⟨x₁, z⟩, l⟩ := l
      · cases hl
      obtain ⟨rfl, hl'⟩ := List.cons.inj hl
      exact (congrArg (·.getD y) ((look_cons ..).trans (if_neg e))).trans (h2 b hb l hl')
    · obtain _ | ⟨⟨x₁, z⟩, l⟩ := l
      · rfl
      exact (look_cons ..).trans (Eq.trans (by rw [List.tail_cons, h3 b l x' h]) (look_cons ..).symm)

def put (u : Book G ι) (l : Values) (s : Place → Option Moulin.Engine.Piece) : Book G ι := { u with
  notes := { u.notes with kept := u.notes.kept.map fun y => (y.1, (l.lookup y.1).getD y.2) }
  drawn := u.drawn.map fun y => (y.1, fun e => ((s (y.1, e)).getD (y.2 e).1, (y.2 e).2)) }
variable {u : Book G ι} {l l' : Values} {s : Place → Option Moulin.Engine.Piece} {p : Waits} {w w' : Moulin.Engine.World G} {c : ℕ} {j : Moulin.Engine.Party G} {t : Moulin.Engine.Task G}
  {d : Moulin.Engine.Digest G} {e : Moulin.Engine.Echo}
theorem put_kept (x) : (put u l s).notes.kept.lookup x = (u.notes.kept.lookup x).map fun y => (l.lookup x).getD y :=
  look_map _ (fun x y => (l.lookup x).getD y) x
theorem put_drawn (c) : (put u l s).drawn.lookup c = (u.drawn.lookup c).map fun x e => ((s (c, e)).getD (x e).1, (x e).2) :=
  look_map _ (fun c (x : Fin 4 → Moulin.Engine.Piece × Value) e => ((s (c, e)).getD (x e).1, (x e).2)) c
def shown (u : Book G ι) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) (y : Moulin.Engine.Piece × Bits) (m : List ℕ) : Book G ι := { u with
  notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, number e)), sent := ((j, e, d), opening y) :: u.notes.sent }
  moments := m }
theorem shown_put {y m} (h : ∀ x, x ≠ (c, number e) → l.lookup x = l'.lookup x) :
    shown (put u l s) c j e d y m = put (shown u c j e d y m) l' s := by
  simp only [shown, put, List.filter_map]
  congr 2
  exact List.map_congr_left fun x hx => by rw [h x.1 (by simpa using (List.mem_filter.1 hx).2)]
def begun (u : Book G ι) (c : ℕ) (made : List (ℕ × List ℕ)) (o : Fin 4 → Pledge) (r : KeyStore.Ring G ι) (leads : ℕ) : Book G ι := { u with
  notes := { u.notes with made := made, kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
  rings := (c, r) :: u.rings, drawn := (c, fun e => ((o e).1, (o e).2.1)) :: u.drawn, leads := leads }
theorem begun_put {made o r m} (h : ∀ e, l.lookup (c, e) = none) (h' : ∀ e, s (c, e) = none) :
    begun (put u l s) c made o r m = put (begun u c made o r m) l s := by
  simp [begun, put, h, h', List.map_ofFn, Function.comp_def]
theorem begun_late {made r m} {v : Fin 4 → Value} {y : Fin 4 → Moulin.Engine.Piece × Bits} (h1 : ∀ e, u.notes.kept.lookup (c, e) = none)
    (h2 : u.drawn.lookup c = none) : begun (put u l s) c made (fun e => ((y e).1, v e, (y e).2)) r m =
      put (begun u c made (fun e => (0, v e, 0)) r m) (.ofFn (fun e => ((c, e), y e)) ++ l)
        fun x => if x.1 = c then some (y x.2).1 else s x := by
  have e1 : ∀ x ∈ u.notes.kept, x.1.1 ≠ c := fun x hx q => by
    simpa [← q] using List.lookup_eq_none_iff.1 (h1 x.1.2) x hx
  have e2 : ∀ x ∈ u.drawn, x.1 ≠ c := fun x hx q => by simpa [q] using List.lookup_eq_none_iff.1 h2 x hx
  have look (x : Place) : (List.ofFn (fun e => ((c, e), y e)) ++ l).lookup x = if x.1 = c then some (y x.2) else l.lookup x := by
    obtain ⟨a, b⟩ := x
    by_cases q : a = c
    · subst q; fin_cases b <;> simp [List.ofFn_succ, look_cons]
    · simp [List.ofFn_succ, look_cons, q]
  simp only [begun, put, List.map_append, List.map_cons, List.map_ofFn, Function.comp_def, look, if_true, Option.getD_some]
  congr 2
  · exact congrArg _ (List.map_congr_left fun x hx => by rw [if_neg (e1 x hx)])
  · exact List.map_congr_left fun x hx => by simp only [if_neg (e2 x hx)]
def Heads (w : Moulin.Engine.World G) (c : ℕ) : Prop := ∃ j t, Head w c j t ∧ (Moulin.Engine.honest t.old).head? = some j
def Only (w : Moulin.Engine.World G) (S : Values → Place → Option Moulin.Engine.Piece) : Prop :=
  ∀ l x, (S l x).isSome → x.1 < w.runs.length ∧ (Heads w x.1 ∨ x.2 = 3)
theorem Only.level {S} (h : Only w S) (e : Level w w') : Only w' S := fun l x q =>
  ⟨e.length ▸ (h l x q).1, (h l x q).2.imp_left fun ⟨j, t, a, b⟩ => ⟨j, t, (e.head ..).2 a, b⟩⟩
theorem Only.rest {S} (h : Only w S) (he : e ≠ .four) (hj : (Moulin.Engine.honest d.1.old).head? = some j) :
    (put u l (S l')).rest (seenOf w) e d j = u.rest (seenOf w) e d j := by
  refine sum_congr rfl fun i hi => ?_
  generalize hc : Option.filter _ _ = o
  rcases o with _ | c
  · rfl
  obtain ⟨⟨i', d', e'⟩, hz, rfl, q⟩ := of_decide_eq_true (Option.filter_eq_some_iff.1 hc).2
  have no : S l' (c, number e) = none := Option.not_isSome_iff_eq_none.1 fun z => by
    rcases (h _ _ z).2 with ⟨j', t', a, b⟩ | b
    · obtain ⟨rfl, rfl⟩ := a.unique (head_seen hz)
      exact (mem_erase.1 hi).1 (Option.some.inj (b.symm.trans (q ▸ hj)))
    · cases e <;> first | exact he rfl | cases b
  rw [Option.bind_some, Option.bind_some, put_drawn]
  cases u.drawn.lookup c <;> simp [no]
variable (ρ) in
structure Pend (u : Book G ι) (w : Moulin.Engine.World G) (p : Waits) : Prop where
  tame : Tame ρ w
  fresh : ∀ c, w.runs.length ≤ c → (∀ e, u.notes.kept.lookup (c, e) = none) ∧ u.drawn.lookup c = none
  keys : ∀ x ∈ p, x.1.1 < w.runs.length
  held : ∀ c j t, Head w c j t → (Moulin.Engine.honest t.old).head? = some j → ∀ e, e ≠ 3 → (u.notes.kept.lookup (c, e)).isSome → ∀ r x,
    u.rings.lookup c = some r → u.drawn.lookup c = some x → Good G r.source → p.lookup (c, e) = some (Moulin.Engine.Maj.Com.late (r.two j) (x e).2)
theorem Pend.level (h : Pend ρ u w p) (hw : Tame ρ w' ∧ Level w w') : Pend ρ u w' p :=
  ⟨hw.1, hw.2.length ▸ h.fresh, hw.2.length ▸ h.keys, by simpa only [hw.2.head] using h.held⟩
theorem Pend.keep {v : Book G ι} (h : Pend ρ u w p) (e1 : v.notes.kept = u.notes.kept) (e2 : v.rings = u.rings)
    (e3 : v.drawn = u.drawn) : Pend ρ v w p := ⟨h.tame, e1 ▸ e3 ▸ h.fresh, h.keys, e1 ▸ e2 ▸ e3 ▸ h.held⟩
theorem Pend.shown (h : Pend ρ u w p) {y m q} (h1 : ∀ x, x ≠ (c, number e) → q.lookup x = p.lookup x) (h2 : q ⊆ p) :
    Pend ρ (Land.shown u c j e d y m) w q := by
  have kept {x z} (a : (Land.shown u c j e d y m).notes.kept.lookup x = some z) : x ≠ (c, number e) ∧ u.notes.kept.lookup x = some z := by
    simp only [Land.shown, look_filter] at a
    split_ifs at a with b
    exact ⟨b, a⟩
  refine ⟨h.tame, fun n hn => ⟨fun x => Option.eq_none_iff_forall_ne_some.2 fun z a => ?_, (h.fresh n hn).2⟩, fun x m => h.keys x (h2 m),
    fun n i s a b x hx q' r z e1 e2 g => ?_⟩
  · cases ((h.fresh n hn).1 x).symm.trans (kept a).2
  · obtain ⟨z', q'⟩ := Option.isSome_iff_exists.1 q'
    rw [h1 _ (kept q').1]
    exact h.held n i s a b x hx (by rw [(kept q').2]; rfl) r z e1 e2 g
theorem Pend.begun (h : Pend ρ u w p) (hw : Tame ρ w') (b : Began w w' j t) {made o r m} {q : Waits}
    (hq : ∀ x ∈ q, x.1.1 = w.runs.length) (hp : (Moulin.Engine.honest t.old).head? = some j → Good G r.source → ∀ e, e ≠ 3 →
      q.lookup (w.runs.length, e) = some (Moulin.Engine.Maj.Com.late (r.two j) (o e).2.1)) :
    Pend ρ (Land.begun u w.runs.length made o r m) w' (q ++ p) := by
  have len := b.length
  have kept (n e) (ne : n ≠ w.runs.length) : (Land.begun u w.runs.length made o r m).notes.kept.lookup (n, e) = u.notes.kept.lookup (n, e) := by
    simp [Land.begun, List.ofFn_succ, look_cons, ne]
  refine ⟨hw, fun n hn => ⟨fun x => ?_, ?_⟩, fun x hx => ?_, fun n i s a hh x hx k r' z e1 e2 g => ?_⟩
  · rw [kept n x (by omega)]; exact (h.fresh n (by omega)).1 x
  · exact (look_cons ..).trans ((if_neg (by omega)).trans (h.fresh n (by omega)).2)
  · rcases List.mem_append.1 hx with m | m
    exacts [by rw [hq x m]; omega, by have := h.keys x m; omega]
  rw [List.lookup_append]
  rcases (b.head ..).1 a with a | ⟨rfl, rfl, rfl⟩
  · have ne : n ≠ w.runs.length := a.lt.ne
    rw [look_none fun m => by obtain ⟨y, m, e⟩ := List.mem_map.1 m; exact ne (by rw [← hq y m, e]), Option.none_or]
    exact h.held n i s a hh x hx (kept n x ne ▸ k) r' z (((look_cons ..).trans (if_neg ne)).symm.trans e1)
      (((look_cons ..).trans (if_neg ne)).symm.trans e2) g
  · cases List.lookup_cons_self.symm.trans e1
    cases List.lookup_cons_self.symm.trans e2
    rw [hp hh g x hx]; rfl
end MoulinUnaided.Whole.CrsLayer.Land
