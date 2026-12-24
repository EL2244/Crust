import Common.Hops.Proof.LawVia
import Shared.Gauss.Hints.HintRing
import Moulin.Engine.Ring
import Moulin.Model.Window.Defs
import Moulin.Proof.Circuit.Base2
import Moulin.Proof.First.Mean.Base
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Whole.Steps
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open scoped ENNReal
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_bind' avg_map avg_const avg_comm val_ret val_draw val_ask)
variable {G : Setup} {V D Q σ τ τ' α β : Type} [AddCommGroup V] {P S T : Finset (Party G)} {j z : Party G}

theorem avg_congr {p : PMF β} {f g : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = g b) : avg p f = avg p g :=
  (avg_le_avg fun b hb => (h b hb).le).antisymm (avg_le_avg fun b hb => (h b hb).ge)
theorem avg_equiv [Fintype β] [Nonempty β] (e : β ≃ β) (g : β → ℝ≥0∞) : avg (unif β) (fun b => g (e b)) = avg (unif β) g := by
  rw [← Shared.Gauss.Tool.Hyb.avg_map, show (unif β).map e = unif β from Shared.Circuit.Base.uniform_map_equiv e]
theorem avg_prod [Fintype β] [Nonempty β] [Fintype α] [Nonempty α] (g : α × β → ℝ≥0∞) :
    avg (unif (α × β)) g = avg (unif α) fun a => avg (unif β) fun b => g (a, b) := Moulin.Base.mean_flat_prod g
def merge (S : Finset (Party G)) (a b : Streams G V) : Streams G V := fun i i' => if i ∈ S ∨ i' ∈ S then a i i' else b i i'
variable (a b c : Streams G V)
omit [AddCommGroup V] in
theorem merge_empty : merge ∅ a b = b := by funext i i'; simp only [merge, notMem_empty, or_self, if_false]
omit [AddCommGroup V] in
theorem merge_insert : merge (insert j S) (merge S a b) c = merge S a (merge (insert j S) b c) := by
  funext i i'
  by_cases h : i ∈ S ∨ i' ∈ S
  · have : i ∈ insert j S ∨ i' ∈ insert j S := h.imp mem_insert_of_mem mem_insert_of_mem
    simp only [merge, if_pos h, if_pos this]
  · simp only [merge, if_neg h]
theorem pad_merge (h : j ∈ T) : pad (merge T a c) P j = pad a P j := by simp only [pad, merge, h, true_or, or_true, if_true]
theorem pad_add : pad (a + b) P j = pad a P j + pad b P j := by
  rw [pad, pad, pad, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  exacts [rfl, neg_add _ _, (add_zero _).symm]
theorem sum_pad (π : Streams G V) : ∑ j ∈ P \ G.C, pad π P j = 0 := by
  have (j i : Party G) : (if j < i then π j i else if i < j then -π i j else 0) =
      (if j < i then π j i else 0) - if i < j then π i j else 0 := by
    rcases lt_trichotomy j i with h | h | h
    · rw [if_pos h, if_pos h, if_neg h.not_gt, sub_zero]
    · rw [if_neg h.not_lt, if_neg h.not_lt, if_neg h.not_gt, if_neg h.not_gt, sub_zero]
    · rw [if_neg h.not_gt, if_neg h.not_gt, if_pos h, if_pos h, zero_sub]
  simp only [pad, this, sum_sub_distrib]
  rw [sum_comm, sub_self]
def edge (j z : Party G) (v : V) : Streams G V := fun i i' => if i = j ∧ i' = z then v else if i = z ∧ i' = j then -v else 0
theorem pad_edge (hz : z ∈ P \ G.C) (hne : z ≠ j) (v : V) : pad (edge j z v) P j = v := by
  rw [pad, sum_eq_single_of_mem z hz fun i _ hi => ?_]
  · rcases lt_or_gt_of_ne hne with h | h
    · simp only [edge, h.not_gt, h, hne, if_true, if_false, false_and, and_self, neg_neg]
    · simp only [edge, h, if_true, and_self]
  · simp only [edge, hi, hne.symm, and_false, false_and, if_false, neg_zero, ite_self, and_true]
theorem merge_edge (hzS : z ∉ S) (hjS : j ∉ S) (v : V) : merge S a (b + edge j z v) = merge S a b + edge j z v := by
  funext i i'
  by_cases h : i ∈ S ∨ i' ∈ S
  · have : edge j z v i i' = 0 := by
      rw [edge, if_neg, if_neg] <;> rintro ⟨rfl, rfl⟩ <;> exact h.elim (by assumption) (by assumption)
    simp only [merge, if_pos h, Pi.add_apply, this, add_zero]
  · simp only [merge, if_neg h, Pi.add_apply]
variable [Fintype V]
omit [AddCommGroup V] in
theorem avg_merge [Nonempty V] (g : Streams G V → ℝ≥0∞) :
    avg (unif _) (fun b => avg (unif _) fun c => g (merge T b c)) = avg (unif _) g := by
  let e : Streams G V × Streams G V ≃ Streams G V × Streams G V :=
    Involutive.toPerm (fun x => (merge T x.1 x.2, merge T x.2 x.1)) fun x => by
      refine Prod.ext ?_ ?_ <;> funext i i' <;> by_cases h : i ∈ T ∨ i' ∈ T <;> simp only [merge, h, if_true, if_false]
  have := avg_equiv e fun x => g x.1
  simp only [avg_prod, Shared.Gauss.Tool.Hyb.avg_const] at this
  exact this
theorem avg_pad (hz : z ∈ P \ G.C) (hne : z ≠ j) (hzS : z ∉ S) (hjS : j ∉ S) (g : V → ℝ≥0∞) :
    avg (unif _) (fun b => g (pad (merge S a b) P j)) = avg (unif V) g := by
  have e (v : V) : avg (unif _) (fun b => g (pad (merge S a b) P j)) = avg (unif _) fun b => g (pad (merge S a b) P j + v) := by
    rw [← avg_equiv (Equiv.addRight (edge j z v))]
    simp only [Equiv.coe_addRight, merge_edge a _ hzS hjS, pad_add, pad_edge hz hne]
  rw [← Shared.Gauss.Tool.Hyb.avg_const (unif V) (avg _ _), funext e, avg_comm]
  exact (congrArg _ (funext fun b => avg_equiv (Equiv.addLeft _) g)).trans (Shared.Gauss.Tool.Hyb.avg_const _ _)

omit [AddCommGroup V] [Fintype V]
variable {B R : Q → Type} (h : (x : Q) → σ → PMF (B x × σ)) (key : (x : Q) → B x → Option (D × Party G))
  (shows : (x : Q) → B x → Option V → R x)
def via (o : D × Party G → τ → PMF (V × τ)) (x : Q) (w : σ × τ) : PMF (R x × σ × τ) := (h x w.1).bind fun r =>
  (key x r.1).elim (.pure (shows x r.1 none, r.2, w.2)) fun y => (o y w.2).map fun p => (shows x r.1 (some p.1), r.2, p.2)
theorem val_via {o : D × Party G → τ → PMF (V × τ)} {o' : D × Party G → τ' → PMF (V × τ')} (K : τ' → PMF τ) (I : σ × τ' → Prop)
    (step : ∀ x s t, I (s, t) → ∀ r ∈ (h x s).support, ∀ y ∈ key x r.1, ∀ g : V × τ → ℝ≥0∞,
      avg (K t) (fun u => avg (o y u) g) = avg (o' y t) fun p => avg (K p.2) fun u => g (p.1, u))
    (keep : ∀ x w, I w → ∀ r ∈ (via h key shows o' x w).support, I r.2) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) :
    ∀ w, I w → avg (K w.2) (fun u => Hop.val (via h key shows o) (fun a z => fin a z.1) p (w.1, u)) =
      Hop.val (via h key shows o') (fun a z => fin a z.1) p w := by
  induction p with
  | ret a => intro w _; simp only [val_ret, Shared.Gauss.Tool.Hyb.avg_const]
  | draw q k ih => intro w hw; simp only [val_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b w hw)
  | ask x k ih =>
    intro w hw
    simp only [val_ask]
    rw [← avg_congr fun r hr => ih r.1 r.2 (keep x w hw r hr)]
    simp only [via, avg_bind']
    rw [avg_comm]
    refine avg_congr fun r hr => ?_
    rcases e : key x r.1 with _ | y
    · simp only [Option.elim_none, avg_pure]
    · simp only [Option.elim_some, Shared.Gauss.Tool.Hyb.avg_map]
      exact step x w.1 w.2 hw r hr y e fun p => Hop.val _ _ (k (shows x r.1 (some p.1))) (r.2, p.2)
variable [AddCommGroup V] [Fintype V] [DecidableEq D] (P : D → Finset (Party G))
def eager (y : D × Party G) (f : D → Option (Streams G V)) : PMF (V × (D → Option (Streams G V))) :=
  (unif _).map fun π => (pad ((f y.1).getD π) (P y.1) y.2, update f y.1 (some ((f y.1).getD π)))
def oneByOne (y : D × Party G) (k : D → Finset (Party G) × V) : PMF (V × (D → Finset (Party G) × V)) :=
  (if P y.1 \ G.C ⊆ insert y.2 (k y.1).1 then .pure (-(k y.1).2) else unif V).map fun p =>
    (p, update k y.1 (insert y.2 (k y.1).1, (k y.1).2 + p))
abbrev Drawn (G : Setup) (D V : Type) := List (D × Finset (Party G) × Streams G V)
def look (L : Drawn G D V) (d : D) : Finset (Party G) × Streams G V := ((L.find? (·.1 = d)).map (·.2)).getD (∅, 0)
def redraw (y : D × Party G) (t : Drawn G D V × (D → Finset (Party G) × V)) : PMF (V × Drawn G D V × (D → Finset (Party G) × V)) :=
  (unif _).map fun b => let π := merge (look t.1 y.1).1 (look t.1 y.1).2 b; let p := pad π (P y.1) y.2
    (p, (y.1, insert y.2 (look t.1 y.1).1, π) :: t.1, update t.2 y.1 (insert y.2 (t.2 y.1).1, (t.2 y.1).2 + p))
def kern : Drawn G D V → PMF (D → Option (Streams G V))
  | [] => .pure fun _ => none
  | (d, S, π) :: L => (unif _).bind fun b => (kern L).map (update · d (some (merge S π b)))
omit [Fintype V] in
theorem look_cons {L : Drawn G D V} {d d' : D} (S : Finset (Party G)) (π : Streams G V) :
    look ((d', S, π) :: L) d = if d' = d then (S, π) else look L d := by by_cases h : d' = d <;> simp [look, h]
theorem avg_kern (L : Drawn G D V) (d : D) (F : Streams G V → (D → Option (Streams G V)) → ℝ≥0∞)
    (hF : ∀ π f v, F π (update f d v) = F π f) : avg (kern L) (fun f => avg (unif _) fun b => F ((f d).getD b) f) =
      avg (kern L) fun f => avg (unif _) fun b => F (merge (look L d).1 (look L d).2 b) f := by
  induction L generalizing F with
  | nil => simp only [kern, look, List.find?_nil, Option.map_none, Option.getD_none, merge_empty, avg_pure]
  | cons e L ih =>
    obtain ⟨d', S', π'⟩ := e
    simp only [kern, avg_bind', Shared.Gauss.Tool.Hyb.avg_map, look_cons]
    by_cases h : d' = d
    · subst h
      simp only [update_self, Option.getD_some, hF, Shared.Gauss.Tool.Hyb.avg_const, if_true]
      exact avg_comm _ _ _
    · simp only [update_of_ne (Ne.symm h), if_neg h]
      exact congrArg _ (funext fun b' => ih (fun π f => F π (update f d' (some (merge S' π' b')))) fun π f v => by
        rw [update_comm (Ne.symm h), hF])
theorem avg_redraw (y : D × Party G) (t : Drawn G D V × (D → Finset (Party G) × V)) (g : V × (D → Option (Streams G V)) → ℝ≥0∞) :
    avg (kern t.1) (fun f => avg (eager P y f) g) = avg (redraw P y t) fun r => avg (kern r.2.1) fun f => g (r.1, f) := by
  have e := avg_kern t.1 y.1 (fun π f => g (pad π (P y.1) y.2, update f y.1 (some π))) fun π f v => by simp only [update_idem]
  simp only [eager, redraw, Shared.Gauss.Tool.Hyb.avg_map] at e ⊢
  rw [e]
  simp only [kern, avg_bind', Shared.Gauss.Tool.Hyb.avg_map]
  set S := (look t.1 y.1).1
  set old := (look t.1 y.1).2
  have key (a b : Streams G V) (f : D → Option (Streams G V)) :
      g (pad (merge S old a) (P y.1) y.2, update f y.1 (some (merge (insert y.2 S) (merge S old a) b))) =
      g (pad (merge S old (merge (insert y.2 S) a b)) (P y.1) y.2, update f y.1 (some (merge S old (merge (insert y.2 S) a b)))) := by
    rw [merge_insert, ← pad_merge (P := P y.1) (merge S old a) b (mem_insert_self y.2 S), merge_insert]
  simp only [key]
  simp only [avg_comm (unif (Streams G V)) (kern t.1)]
  exact congrArg _ (funext fun f => (avg_merge fun π => g (pad (merge S old π) (P y.1) y.2,
    update f y.1 (some (merge S old π)))).symm)
structure Once (Good : σ → Prop) (sent : σ → D → Finset (Party G)) : Prop where
  good : ∀ x s, Good s → ∀ r ∈ (h x s).support, Good r.2
  quiet : ∀ x s, Good s → ∀ r ∈ (h x s).support, key x r.1 = none → sent r.2 = sent s
  send : ∀ x s, Good s → ∀ r ∈ (h x s).support, ∀ y ∈ key x r.1, y.2 ∈ P y.1 \ G.C ∧ y.2 ∉ sent s y.1 ∧
    sent s y.1 ⊆ P y.1 \ G.C ∧ sent r.2 = update (sent s) y.1 (insert y.2 (sent s y.1))
theorem eager_eq {Good : σ → Prop} {sent : σ → D → Finset (Party G)} (O : Once h key P Good sent) (fin : α → σ → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) (hs : Good s) (h0 : sent s = fun _ => ∅) :
    Hop.val (via h key shows (eager P)) (fun a z => fin a z.1) p (s, fun _ => none) =
      Hop.val (via h key shows (oneByOne P)) (fun a z => fin a z.1) p (s, fun _ => (∅, 0)) := by
  let I (w : σ × Drawn G D V × (D → Finset (Party G) × V)) := Good w.1 ∧ ∀ d, (look w.2.1 d).1 = sent w.1 d ∧
    w.2.2 d = (sent w.1 d, ∑ i ∈ sent w.1 d, pad (look w.2.1 d).2 (P d) i)
  have e₁ := val_via h key shows (o := eager P) (o' := redraw P) (fun t => kern t.1) (fun _ => True)
    (fun _ _ t _ _ _ y _ g => avg_redraw P y t g) (fun _ _ _ _ _ => trivial) fin p (s, [], fun _ => (∅, 0)) trivial
  have e₂ := val_via h key shows (o := oneByOne P) (o' := redraw P) (fun t => .pure t.2) I (fun x s t hI r hr y hy g => ?_)
    (fun x w hI r hr => ?_) fin p (s, [], fun _ => (∅, 0)) ⟨hs, fun d => by simp [look, h0]⟩
  · simp only [kern, avg_pure] at e₁ e₂
    exact e₁.trans e₂.symm
  · obtain ⟨h1, h2, h3, -⟩ := O.send x s hI.1 r hr y hy
    obtain ⟨e1, e2⟩ := hI.2 y.1
    dsimp only at e1 e2
    simp only [avg_pure, oneByOne, redraw, Shared.Gauss.Tool.Hyb.avg_map, e1, e2]
    split_ifs with hd
    · rw [avg_pure, avg_congr fun b _ => ?_, Shared.Gauss.Tool.Hyb.avg_const]
      have h0 := sum_pad (P := P y.1) (merge (sent s y.1) (look t.1 y.1).2 b)
      rw [hd.antisymm (insert_subset h1 h3), sum_insert h2, sum_congr rfl fun i hi => pad_merge _ _ hi] at h0
      rw [eq_neg_of_add_eq_zero_left h0]
    · obtain ⟨z, hz, hn⟩ := not_subset.1 hd
      rw [mem_insert, not_or] at hn
      exact (avg_pad _ hz hn.1 hn.2 h2 fun p => g (p, update t.2 y.1 (insert y.2 (sent s y.1), _ + p))).symm
  · obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases e : key x b.1 with _ | y <;> rw [e] at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨O.good x _ hI.1 b hb, fun d => by dsimp only; rw [O.quiet x _ hI.1 b hb e]; exact hI.2 d⟩
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨π, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
      obtain ⟨-, h2, -, h4⟩ := O.send x _ hI.1 b hb y e
      refine ⟨O.good x _ hI.1 b hb, fun d => ?_⟩
      dsimp only
      rw [h4, look_cons]
      by_cases hd : y.1 = d
      · subst hd
        obtain ⟨e1, e2⟩ := hI.2 y.1
        rw [if_pos rfl, update_self, update_self, e1, e2, sum_insert h2, add_comm]
        exact ⟨rfl, congrArg (_, _ + ·) (sum_congr rfl fun i hi => (pad_merge _ _ hi).symm)⟩
      · rw [if_neg hd, update_of_ne (Ne.symm hd), update_of_ne (Ne.symm hd)]; exact hI.2 d
end MoulinUnaided.Whole.PadLayer
