import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Owed
/-! # Part (b) for many key generations: the price of exact draws in all runs but one -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Part
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Body Got Steps)
open Moulin.Engine.End (price)
open Net (World Seat Base Heard)
open NetBack (debt toll grown grown_mono grown_add one_le_grown weighed advance_le rest_le debt_after sum_set begin_eq entire entire_le)
open scoped ENNReal
variable {N : ℕ} (n : ℕ)

/-- The price of the draws that all parties may still make. -/
def due (w : World N) : ℝ≥0∞ := ∑ j, debt w j n
variable {n} {w : World N} {j : Seat N} {i : ℕ}
theorem due_split {w' : World N} (e : ∀ k, k ≠ j → debt w' k n = debt w k n) : due n w' = debt w' j n + ∑ k ∈ univ.erase j, debt w k n := by
  rw [due, ← add_sum_erase _ _ (mem_univ j)]
  exact congrArg _ (sum_congr rfl fun k m => e k (ne_of_mem_erase m))
theorem due_after {a} (e : (w.runs j)[i]? = some a) : ∃ x, due n w = x + NetBack.owed a ∧ ∀ d y, due n (w.after j i d y).2 = x + NetBack.rest y.1 := by
  obtain ⟨x, p, u⟩ := debt_after (n := n) e
  refine ⟨x + ∑ k ∈ univ.erase j, debt w k n, ?_, fun d y => ?_⟩
  · rw [due_split (j := j) fun _ _ => rfl, p, add_right_comm]
  · rw [due_split (u d y).2, (u d y).1, add_right_comm]
/-- A run that owes nothing lowers the price. -/
theorem due_put {a : Net.Run N} (z : NetBack.owed a = 0) (e) : due n (w.put j i a e) ≤ due n w := by
  have other (k) (ne : k ≠ j) : debt (w.put j i a e) k n = debt w k n := by simp only [debt, Net.World.put, update_of_ne ne]
  rw [due_split other, due_split (w' := w) (j := j) fun _ _ => rfl]
  refine add_le_add_left ?_ _
  simp only [debt, Net.World.put, update_self, List.length_set]
  rcases run : (w.runs j)[i]? with _ | b
  · rw [List.set_eq_of_length_le (List.getElem?_eq_none_iff.1 run)]
  · obtain ⟨x, p, q⟩ := sum_set i run
    rw [p, q, z]
    exact add_le_add_right (add_le_add_right zero_le _) _
theorem due_fresh (l : (w.runs j).length < n) : due n (w.fresh j) + Moulin.Engine.End.total price = due n w := by
  have e (k) (ne : k ≠ j) : debt (w.fresh j) k n = debt w k n := by simp only [debt, Net.World.fresh, update_of_ne ne]
  rw [due_split e, due_split (w' := w) (j := j) fun _ _ => rfl, add_right_comm]
  congr 1
  simp only [debt, Net.World.fresh, update_self, List.length_append, List.length_singleton, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, NetBack.owed, Option.elim_none, add_zero]
  rw [show n - (w.runs j).length = n - ((w.runs j).length + 1) + 1 by omega]
  push_cast; ring
theorem settle_le {a} (e : (w.runs j)[i]? = some a) (d) (p : Steps (Base N) (Net.Ends N)) {b : ℝ≥0∞} (fin : b ≠ ⊤)
    (le : ∀ x, due n w = x + NetBack.owed a → x + toll p.run ≤ b) :
    (∀ r ∈ (w.settle j i d p).support, due n r.2 ≤ b) ∧ ∀ G : Option (Body (Base N)) × World N → ℝ≥0∞,
      mean (w.settle j i d p) (fun r => grown (due n r.2) * G r) ≤ grown b * mean (NetBack.settle w j i d p) G := by
  obtain ⟨x, p₁, u⟩ := due_after (n := n) e
  have l := le x p₁
  refine ⟨fun r m => ?_, fun G => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (u d y).trans_le ((add_le_add_right (rest_le _ _ y hy) _).trans l)
  · rw [Net.settle_eq, NetBack.settle_eq, mean_map, mean_map]
    simp only [u, grown_add, mul_assoc, mean_mul]
    exact (mul_le_mul_right (advance_le _ _ (ne_top_of_le_ne_top fin (le_add_self.trans l)) _) _).trans
      ((mul_assoc ..).symm.trans_le (mul_le_mul_left ((grown_add ..).symm.trans_le (grown_mono l)) _))
section
variable {Q τ : Type} {R : Q → Type} (g : (x : Q) → τ → PMF (R x × τ))
/-- The program p on the table samplers keeps the price under b, and b pays for p' in its place. -/
def Pays (n : ℕ) (b : ℝ≥0∞) {α : Type} (v : α → World N) (p p' : Prog Q R α) : Prop := ∀ t,
  (∀ r ∈ (lawWith g p t).support, due n (v r.1) ≤ b) ∧ ∀ G : α × τ → ℝ≥0∞,
    mean (lawWith g p t) (fun r => grown (due n (v r.1)) * G r) ≤ grown b * mean (lawWith g p' t) G
variable {g} {b : ℝ≥0∞} {α β : Type} {v : α → World N}
theorem Pays.same {p} (e : ∀ t, ∀ r ∈ (lawWith g p t).support, due n (v r.1) ≤ b) : Pays g n b v p p := fun t =>
  ⟨e t, fun _ => (mean_mono _ fun r m => mul_le_mul_left (grown_mono (e t r m)) _).trans_eq (mean_mul ..)⟩
theorem Pays.pure {y : α} (e : due n (v y) ≤ b) : Pays g n b v (pure y) (pure y) := .same fun _ _ m => by rw [mem_lawWith_pure.1 m]; exact e
theorem Pays.bind (u : Prog Q R β) {f f' : β → Prog Q R α} (e : ∀ a, Pays g n b v (f a) (f' a)) : Pays g n b v (u >>= f) (u >>= f') := fun t =>
  ⟨fun r m => let ⟨a, _, m⟩ := mem_lawWith_seq.1 m; (e a.1 a.2).1 r m, fun G => by
    rw [mean_lawWith_seq, mean_lawWith_seq, ← mean_mul]; exact mean_mono _ fun a _ => (e a.1 a.2).2 G⟩
theorem Pays.sample {μ μ' : PMF α} (e : (∀ r ∈ μ.support, due n (v r) ≤ b) ∧ ∀ G : α → ℝ≥0∞,
    mean μ (fun r => grown (due n (v r)) * G r) ≤ grown b * mean μ' G) : Pays g n b v (sample μ) (sample μ') := fun t =>
  ⟨fun r m => e.1 _ (mem_lawWith_sample.1 m).1, fun G => by rw [lawWith_sample, lawWith_sample, mean_map, mean_map]; exact e.2 _⟩
theorem Pays.map {f : β → α} {p p' : Prog Q R β} (e : Pays g n b (v ∘ f) p p') : Pays g n b v (f <$> p) (f <$> p') := fun t =>
  ⟨fun r m => by obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m; exact (e t).1 y hy, fun G => by
    rw [mean_lawWith_map, mean_lawWith_map]; exact (e t).2 _⟩
theorem Pays.still {f : β → α} (p : Prog Q R β) (e : ∀ y, due n (v (f y)) ≤ b) : Pays g n b v (f <$> p) (f <$> p) := .map (.same fun _ _ _ => e _)
/-- **A start or a reply**, where own names the run that start and step play. -/
theorem engine_pays (s : Crs (Base N)) (C toss) (own : Seat N → ℕ → Prop) [∀ j i, Decidable (own j i)]
    (start : World N → Prog Q R (Option (Body (Base N)) × World N))
    (step : Heard N → Got (Base N) → Net.Run N → World N → Prog Q R (Option (Body (Base N)) × World N))
    (one : ∀ w t, ∀ r ∈ (lawWith g (start w) t).support, due n r.1.2 ≤ due n w)
    (two : ∀ r x a w t, ∀ y ∈ (lawWith g (step r x a w) t).support, due n y.1.2 ≤ due n w) (fin : due n w ≠ ⊤) (y) :
    Pays g n (due n w) Prod.snd (Net.engine N n C toss (fun j i w => if own j i then start w else sample (Net.begin N s j i w))
        (fun j i r x a w => if own j i then step r x a w else sample (Net.goes N j i r x a w)) y w)
      (Net.engine N n C toss (fun j i w => if own j i then start w else sample ((NetBack.begin N s j i w).map (·.2)))
        (fun j i r x a w => if own j i then step r x a w else sample (NetBack.goes N j i r x a w)) y w) := by
  rcases y with j | ⟨j, i, r, held⟩ <;> simp only [Net.engine]
  · split_ifs with l q
    · exact .same fun t r m => (one _ t r m).trans (le_self_add.trans_eq (due_fresh l.2))
    · rw [begin_eq]
      refine .sample (settle_le (a := ⟨[], none, none⟩) (by simp [Net.World.fresh]) [] (entire j s) fin fun x e => ?_)
      rw [← due_fresh l.2, e]
      exact add_le_add le_self_add (entire_le ..)
    · exact .pure le_rfl
  rcases run : (w.runs j)[i]? with _ | a
  · exact .pure le_rfl
  rw [Option.filter_some]
  split_ifs with safe q
  rotate_left 2
  · exact .pure le_rfl
  · exact .pure le_rfl
  all_goals
    simp only [Option.elim_some]
    rcases wait : a.wait with _ | ⟨e, k⟩
    · exact .pure le_rfl
    simp only [Option.elim_some]
    split_ifs
  · exact .bind _ fun x => .same fun t y m => two _ _ _ _ t y m
  · exact .pure (due_put rfl _)
  · refine .bind _ fun x => .sample ?_
    rw [Net.goes, NetBack.goes, wait]
    exact settle_le run _ _ fin fun z e => e ▸ add_le_add_right (by rw [NetBack.owed, wait]; exact le_iSup (fun r => toll (k r).run) _) _
  · exact .pure (due_put rfl _)
end
theorem due_start (N n : ℕ) : grown (due n (NetBack.empty N)) ≤ .ofReal (Real.exp (N * n * 2 ^ (-75.79 : ℝ))) ∧ due n (NetBack.empty N) ≠ ⊤ := by
  have le : due n (NetBack.empty N) ≤ .ofReal (N * n * 2 ^ (-75.79 : ℝ)) := by
    refine (sum_le_card_nsmul _ _ ((n : ℝ≥0∞) * .ofReal (2 ^ (-75.79 : ℝ))) fun j _ => ?_).trans ?_
    · simp only [debt, NetBack.empty, List.length_nil, Nat.sub_zero, List.map_nil, List.sum_nil, add_zero]
      exact mul_le_mul_right (Moulin.Engine.End.built.2.trans (ENNReal.ofReal_le_ofReal (by gcongr <;> norm_num))) _
    · rw [nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, card_univ, Fintype.card_fin]
  refine ⟨(grown_mono le).trans_eq ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top le⟩
  rw [grown, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]

/-! ## The layer -/
variable {T : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {m : ℕ} {τ : Type}
  {g : (x : Net.Static T N F c h ⊕ Moulin.Engine.Echo × Net.Digest N) → τ →
    PMF (Two Moulin.Engine.Move.Reply (fun _ => Moulin.Engine.Coins (Base N)) x × τ)}
theorem watch_due {p : Net.Caller T N F c h _} {d t} :
    ∀ r ∈ (lawWith g (Many.up T N F c h (p >>= Many.watch T N F c h m d w)) t).support, due n r.1.2 ≤ due n w := fun r u => by
  rw [Many.up, lawWith_via] at u
  obtain ⟨y, -, u⟩ := mem_lawWith_seq.1 u
  obtain ⟨_, -, u⟩ := mem_lawWith_seq.1 u
  obtain ⟨_, -, u⟩ := mem_lawWith_seq.1 u
  rw [show r = _ from mem_lawWith_pure.1 u]
  rcases y.1 with _ | y
  · exact due_put rfl _
  · dsimp only [Option.elim_some]
    split_ifs
    exacts [due_put rfl _, due_put (by exact ENNReal.iSup_eq_zero.2 fun _ => rfl) _]
theorem pays (s) (x : Bare T N F) (u : Prop × World N × Desk D) (fin : due n u.2.1 ≠ ⊤) :
    Pays g n (due n u.2.1) (·.2.2.1) (tabled T N loads D F c n h m s x u) (serving T N loads D F c n h m s x u) := by
  obtain ⟨lost, w, k⟩ := u
  have go (y) := engine_pays (g := g) s k.fallen (Many.toss T N F c h m) (fun j i => j = h ∧ i = m)
    (fun w => Many.up T N F c h (Net.static T N F c h (.start h (Net.task _)) >>= Many.watch T N F c h m [] w))
    (fun r x a w => Many.up T N F c h (Net.static T N F c h (.reply 0 (Net.heard h (Many.renamed N h m r)) x.held 0) >>=
      Many.watch T N F c h m (r :: a.dg) w)) (fun _ _ => watch_due) (fun _ _ _ _ _ => watch_due) fin y
  rcases x with (x | j | ⟨j, i, r, y⟩ | ⟨e, d⟩ | d | j) | x
  · exact .still _ fun _ => le_rfl
  · exact .map (go (.inl j))
  · exact .map (go (.inr (j, i, r, y)))
  · simp only [tabled, serving]
    split_ifs
    exacts [.still _ fun _ => le_rfl, .pure le_rfl]
  · simp only [tabled, serving]
    split_ifs
    exacts [.still _ fun _ => le_rfl, .pure le_rfl]
  · exact .pure le_rfl
  · exact .pure le_rfl
theorem exact : Exact := fun T N loads D E F c n h m s τ α g X k t G => by
  have main := weighed (under g (tabled T N loads D F c n h m s)) (under g (serving T N loads D F c n h m s))
    (fun u => grown (due n u.1.2.1)) (fun u => due n u.1.2.1 ≠ ⊤)
    (fun x u i r e => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
      exact ne_top_of_le_ne_top i ((pays s x u.1 i u.2).1 y hy))
    (fun x u G i => by rw [under, under, mean_map, mean_map]; exact (pays s x u.1 i u.2).2 _) X ((False, NetBack.empty N, k), t)
    (due_start N n).2 G
  exact (mean_mono _ fun r _ => le_mul_of_one_le_left' (one_le_grown _)).trans (main.trans (mul_le_mul_left (due_start N n).1 _))
end Graupel.Adaptive.Keygen.ManyBack.Part
