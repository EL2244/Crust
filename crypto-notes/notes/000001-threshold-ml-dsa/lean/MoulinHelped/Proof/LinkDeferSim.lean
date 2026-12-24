import MoulinHelped.Proof.LinkDeferRel
open Common Common.Hop MoulinMajority.Linking.Defer MoulinMajority.Linking.Guess
noncomputable section
namespace MoulinHelped.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {S : List (ℕ × Bytes)} {F : List (Place × Stated × ℕ)}

def Sim (S : List (ℕ × Bytes)) (F : List (Place × Stated × ℕ)) (p : Lv α) (p' : Sh α) : Prop :=
  ∀ T T' (W : α → LP Bool) (W' : α → RP Bool) (d : ℝ≥0∞), Tabs S F T T' →
    (∀ a T T', Tabs S F T T' → lazy lv (W a) T true ≤ lazy rv (W' a) T' true + d) →
    lazy lv (p.via (two mixL) >>= W) T true ≤ lazy rv (p'.via (two mix) >>= W') T' true + d
theorem Sim.pure (a : α) : Sim S F (Pure.pure a) (Pure.pure a) := fun T T' _ _ _ h ih => ih a T T' h
theorem Sim.bind {p : Lv α} {p' : Sh α} {f : α → Lv β} {f' : α → Sh β} (a : Sim S F p p') (b : ∀ x, Sim S F (f x) (f' x)) :
    Sim S F (p >>= f) (p' >>= f') := fun T T' W W' d h ih => by
  rw [Hop.via_bind, Hop.via_bind, then_assoc, then_assoc]; exact a T T' _ _ d h fun x T T' h => b x T T' W W' d h ih
theorem Sim.draw (q : PMF α) : Sim S F (sample q) (sample q) := fun T T' W W' d h ih => by
  refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
  rw [← avg_plus]; exact avg_le_avg fun b _ => ih b T T' h
theorem Sim.each {n : ℕ} {f : Fin n → Lv α} {f' : Fin n → Sh α} (a : ∀ i, Sim S F (f i) (f' i)) : Sim S F (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => .pure _
theorem both {A : Type} (q : PMF A) {P : LP Bool} {P' : RP Bool} {T T' d} (f : A → LT) (f' : A → RT)
    (e : avg q (fun a => lazy lv P (f a) true) = lazy lv P T true) (e' : avg q (fun a => lazy rv P' (f' a) true) = lazy rv P' T' true)
    (go : ∀ a, lazy lv P (f a) true ≤ lazy rv P' (f' a) true + d) : lazy lv P T true ≤ lazy rv P' T' true + d := by
  rw [← e, ← e', ← avg_plus]; exact avg_le_avg fun a _ => go a
theorem sim_read (c : Cell) (off : ∀ a b, mix c a b = a) (same : ∀ T T', Tabs S F T T' → T (.inl (.inl c)) = T' (.inl c))
    (keep : ∀ T T' v, Tabs S F T T' → T' (.inl c) = none → Tabs S F (put T (.inl (.inl c)) v) (put T' (.inl c) v)) :
    Sim (α := c.Ans) S F (.ask (.inl c) .ret) (call c) := by
  intro T T' W W' d h ih
  have go (T T') (h : Tabs S F T T') (v) (e : T' (.inl c) = some v) :
      lazy lv (two mixL (.inl c) >>= W) T true ≤ lazy rv (two mix c >>= W') T' true + d :=
    (read_two ((same T T' h).trans e) W (W v) fun b _ => congrArg W (off v b)).trans_le ((ih v T T' h).trans
      (add_le_add (read_two e W' (W' v) fun b _ => congrArg W' (off v b)).ge le_rfl))
  cases e : T' (.inl c) with
  | some v => exact go T T' h v e
  | none => exact both (Cell.law c) _ _ (fill_true (ν := lv) _ ((same T T' h).trans e)) (fill_true (ν := rv) _ e) fun v => go _ _ (keep T T' v h e) v (put_self T' (.inl c) v)
theorem sim_pub (f : Fun) : Sim S F (pub f) (call (Cell.pub f)) :=
  sim_read _ (fun _ _ => rfl) (fun _ _ h => h.pub f) fun _ _ v h n => h.put_pub f n v
theorem sim_free {x : Place} (e : F.lookup x = none) (l : ¬ Late S x) : Sim S F (own x) (call (Cell.own x)) := by
  by_cases p : ∃ h, Point x h
  swap; · exact sim_read _ (mix_off p) (fun _ _ h => (h.free x e).1) fun _ _ v h n => h.put_first e n v fun a => (l a).elim
  obtain ⟨b, p⟩ := p
  intro T T' W W' d h ih
  have go (T T') (h : Tabs S F T T') (u v) (eu : T' (.inl (.own x)) = some u) (ev : T' (.inr (.own x)) = some v) :
      lazy lv (two mixL (.inl (.own x)) >>= W) T true ≤ lazy rv (two mix (.own x) >>= W') T' true + d :=
    ((old ((h.free x e).1.trans eu) _).trans (old (((h.free x e).2 b p).trans ev) _)).trans_le ((ih (mix (.own x) u v) T T' h).trans
      (add_le_add ((old eu _).trans (old ev _)).ge le_rfl))
  have go' (T T') (h : Tabs S F T T') (u) (eu : T' (.inl (.own x)) = some u) :
      lazy lv (two mixL (.inl (.own x)) >>= W) T true ≤ lazy rv (two mix (.own x) >>= W') T' true + d := by
    cases ev : T' (.inr (.own x)) with
    | some v => exact go T T' h u v eu ev
    | none =>
      exact both (spare (.own x)) _ _ (fill_true (ν := lv) _ (((h.free x e).2 b p).trans ev)) (fill_true (ν := rv) _ ev) fun v =>
        go _ _ (h.put_second e l p ev v) u v ((put_ne _ _ (by simp)).trans eu) (put_self T' (.inr (.own x)) v)
  cases eu : T' (.inl (.own x)) with
  | some u => exact go' T T' h u eu
  | none =>
    exact both (unif Stream) _ _ (fill_true (ν := lv) _ ((h.free x e).1.trans eu)) (fill_true (ν := rv) _ eu) fun u =>
      go' _ _ (h.put_first e eu u fun a => (l a).elim) u (put_self T' (.inl (.own x)) u)
theorem sim_cell {x : Place} (a : x.1 ≠ 2) (b : x.2.2.1 ≠ label "pad") : Sim S F (own x) (call (Cell.own x)) := fun T T' W W' d h => by
  refine sim_free ?_ (fun l => l.elim (b ·.2) (a ·.1)) T T' W W' d h
  cases e : F.lookup x with
  | none => rfl
  | some y =>
    obtain ⟨_, _, _, -, p, -⟩ | ⟨_, _, _, _, _, -, p, -⟩ := h.held x y e
    exacts [(p.elim (b ·.2.1) (a ·.1)).elim, (a p).elim]
theorem read_held {x : Place} (f : Stream → Stream) {T : LT} {T' : RT} {W : Stream → LP Bool} {W' : Stream → RP Bool} {d u v}
    (eu : T (la x) = some u) (ev : T (lb x) = some v) (eu' : T' (.inl (.own x)) = some u) (e₁ : ∀ v', f (mix (.own x) u v') = f u)
    (e₂ : mix (.own x) u v = f u) (ih : lazy lv (W (f u)) T true ≤ lazy rv (W' (f u)) T' true + d) :
    lazy lv ((own x).via (two mixL) >>= W) T true ≤ lazy rv ((f <$> (call (Cell.own x) : Sh Stream)).via (two mix) >>= W') T' true + d := by
  have left : lazy lv (two mixL (.inl (.own x)) >>= W) T true = lazy lv (W (mix (.own x) u v)) T true := (old eu _).trans (old ev _)
  refine left.trans_le (le_trans ?_ (add_le_add (read_two eu' (fun u => W' (f u)) (W' (f u)) fun v' _ => congrArg W' (e₁ v')).ge le_rfl))
  rw [e₂]; exact ih
variable (t : HiddenStore G)
def clear : HiddenStore G := { t with fixed := [] }
theorem sim_own {x : Place} (a : t.fixed.lookup x = none → ¬ Late S x) : Sim S t.fixed (own x) (t.own x) := by
  cases e : t.fixed.lookup x with
  | none => simp only [HiddenStore.own, e]; exact sim_free e (a e)
  | some y =>
    intro T T' W W' d h ih
    obtain ⟨b, u, v, rfl, p, full, r, eu, ev, eu'⟩ | ⟨y, r', d', j, w, rfl, two', lab, r, l⟩ := h.held x y e <;> simp only [HiddenStore.own, e]
    · exact read_held (Stream.fill · (modulus b) v) eu ev eu' (fun v' => (congrArg (Stream.fill · (modulus b) v) (p.mix u v')).trans (Byte.fill_swap full v' v))
        ((p.mix u v).trans (Byte.swap_eq full r)) (ih _ T T' h)
    · exact (read_two l W (W (nth w j)) fun b _ => congrArg W (mix_off (fun ⟨_, p⟩ => p.ne ⟨two', lab⟩) _ b)).trans_le
        ((ih _ T T' h).trans (add_le_add (read_two r (fun w => W' (nth w j)) (W' (nth w j)) fun _ _ => rfl).ge le_rfl))
theorem sim_ask (f : Fun) : Sim t.disclosed t.fixed (cells ((clear t).ask f)) (t.ask f) := by
  rcases f with y | ⟨w, y⟩ | _
  · exact sim_pub _
  · simp only [HiddenStore.ask, clear]
    cases e : t.disclosed.find? _ with
    | none => exact sim_pub _
    | some x =>
      refine sim_own t fun _ l => l.elim (fun a => absurd a.1 (show (2 : Fin 3) ≠ 1 by decide)) fun a => a.2.2.2 ?_
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some e)
  · exact sim_pub _
theorem sim_g (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) (a : ∀ c, e = .inl c → t.fixed.lookup (2, c, label w, encode y) = none →
    ¬ Late t.disclosed (2, c, label w, encode y)) : Sim t.disclosed t.fixed (gAt 6 (clear t) e w y) (t.gAt e w y) := by
  cases e
  exacts [sim_own t (a _ rfl), sim_ask t (.g (label w) (encode (_ :: y)))]
theorem sim_kem (e : ℕ ⊕ Bytes) (y : List Bytes) : Sim S F (kemAt 6 e (encode y)) (HiddenStore.prfAt 0 e "pair" y) := by
  cases e
  exacts [sim_cell (show (0 : Fin 3) ≠ 2 by decide) (show label "pair" ≠ _ by decide +kernel), sim_pub _]
theorem sim_echo (s : HiddenStore G) (e : ℕ ⊕ Bytes) (y : List Bytes) : Sim S F (pairAt 6 s e "echo" (encode y)) (HiddenStore.prfAt 1 e "echo" y) := by
  cases e
  exacts [sim_cell (show (1 : Fin 3) ≠ 2 by decide) (show label "echo" ≠ _ by decide +kernel), sim_pub _]

end MoulinHelped.Linking.Defer
