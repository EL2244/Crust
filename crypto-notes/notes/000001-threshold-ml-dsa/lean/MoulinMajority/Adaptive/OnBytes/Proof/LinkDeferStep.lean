-- Counterpart under static corruption: `MoulinMajority.Proof.LinkDeferAll`.
import MoulinMajority.Proof.ByteSpent
import MoulinMajority.Adaptive.OnBytes.Proof.ByteFacts
import MoulinMajority.Proof.LinkDeferBase
import MoulinMajority.Adaptive.OnBytes.Proof.LinkDeferSim
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking.Guess
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {S : Place → Prop} {F : List (Place × Stated × ℕ)}

variable (k : Kit G) (t : HiddenStore G)
def Tied (s : HiddenStore G) (T : LT) (T' : RT) : Prop := Tabs s.Shown (low s) T T' ∧ Heads s
def Step (ε : ℝ≥0∞) (p : Lv (α × HiddenStore G)) (p' : Sh (α × HiddenStore G)) : Prop :=
  ∀ T T' (W : α × HiddenStore G → LP Bool) (W' : α × HiddenStore G → RP Bool) (d : ℝ≥0∞), Tabs t.Shown (low t) T T' →
    (∀ a s T T', Tied s T T' → lazy lv (W (a, clear s)) T true ≤ lazy rv (W' (a, s)) T' true + d) →
    lazy lv (p.via (two mixL) >>= W) T true ≤ lazy rv (p'.via (two mix) >>= W') T' true + (d + ε)
/-- The state s follows t with nothing new stated below the starts of streams. -/
def Follows (s : HiddenStore G) : Prop := low s = low t ∧ (∀ x, t.Shown x → s.Shown x) ∧ (Heads t → Heads s)
variable {t} {ε : ℝ≥0∞}
theorem Follows.same {s : HiddenStore G} (f : s.fixed = t.fixed) (d : t.disclosed ⊆ s.disclosed) (p : t.shownPairs ⊆ s.shownPairs) : Follows t s :=
  ⟨by unfold low; rw [f], fun _ => Or.imp (And.imp_right fun m => List.map_subset _ d m) (And.imp_right fun m => List.map_subset _ p m),
    fun h x e n l => h x e n (f ▸ l)⟩
theorem Follows.refl : Follows t t := ⟨rfl, fun _ => id, id⟩
theorem Follows.trans {s r : HiddenStore G} (a : Follows t s) (b : Follows s r) : Follows t r :=
  ⟨b.1.trans a.1, fun x m => b.2.1 x (a.2.1 x m), fun h => b.2.2 (a.2.2 h)⟩
theorem Follows.tied {s : HiddenStore G} (a : Follows t s) (hd : Heads t) {T T'} (h : Tabs t.Shown (low t) T T') : Tied s T T' :=
  ⟨a.1 ▸ h.mono a.2.1, a.2.2 hd⟩
theorem note_parts (n : ℕ) (x : ℕ ⊕ Bytes) : (t.note n x).fixed = t.fixed ∧ (t.note n x).disclosed = t.disclosed ∧ (t.note n x).shownPairs = t.shownPairs := by
  unfold HiddenStore.note; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem follows_note {s : HiddenStore G} (a : Follows t s) (n x) : Follows t (s.note n x) :=
  a.trans (.same (note_parts n x).1 ((note_parts n x).2.1 ▸ fun _ => id) ((note_parts n x).2.2 ▸ fun _ => id))
theorem clear_note (s : HiddenStore G) (n x) : (clear s).note n x = clear (s.note n x) := by
  unfold HiddenStore.note
  by_cases c : 2 ^ 25 < s.pos + n
  · rw [if_pos c, if_pos (show 2 ^ 25 < (clear s).pos + n from c)]; rfl
  · rw [if_neg c, if_neg (show ¬ 2 ^ 25 < (clear s).pos + n from c)]; rfl
/-- Entries below the starts of streams do not show at level 6. -/
theorem add_low {l : List (Place × Stated × ℕ)} (n : ∀ y ∈ l, ¬ Top y.1) : let s := { t with fixed := t.fixed ++ l }
    clear s = clear t ∧ low s = low t ++ l ∧ (Heads t → Heads s) := by
  refine ⟨?_, ?_, fun h x e p a => h x e p ?_⟩
  · have : l.filter (fun y => decide (Top y.1)) = [] := List.filter_eq_nil_iff.2 fun y m => by simpa using n y m
    simp only [clear, List.filter_append, this, List.append_nil]
  · have : l.filter (fun y => decide (Bottom y.1)) = l := List.filter_eq_self.2 fun y m => decide_eq_true (n y m)
    simp only [low, List.filter_append, this]
  · have : l.lookup x = none := List.lookup_eq_none_iff.2 fun y m => by simpa using fun e : x = y.1 => n y m (e ▸ p)
    simpa only [List.lookup_append, this, Option.or_none] using a
theorem tied_add (hd : Heads t) {l : List (Place × Stated × ℕ)} (n : ∀ y ∈ l, ¬ Top y.1) {T T'} (h : Tabs t.Shown (low t ++ l) T T') :
    Tied { t with fixed := t.fixed ++ l } T T' := ⟨(add_low n).2.1 ▸ h, (add_low n).2.2 hd⟩
variable (hd : Heads t)
include hd
theorem step_of {q : Lv β} {q' : Sh β} (a : Sim t.Shown (low t) q q') (f : β → α × HiddenStore G) {p p'}
    (e : p = (fun b => ((f b).1, clear (f b).2)) <$> q) (e' : p' = f <$> q')
    (keep : ∀ b, Follows t (f b).2 := by exact fun _ => .same rfl (fun _ h => h) fun _ h => h) : Step t ε p p' :=
  fun T T' W W' d h ih => by
  rw [e, e', Hop.via_map, Hop.via_map, map_eq_bind, map_eq_bind f, then_assoc, then_assoc]
  exact (a T T' _ _ d h fun b T T' h => ih _ _ T T' ((keep b).tied hd h)).trans (add_le_add le_rfl le_self_add)
theorem step_now (a : α) (s : HiddenStore G) (keep : Follows t s := by exact .same rfl (fun _ h => h) fun _ h => h) :
    Step t ε (pure (a, clear s)) (pure (a, s)) := step_of hd (.pure ()) (fun _ => (a, s)) rfl rfl fun _ => keep
theorem step_map {q : Lv β} {q' : Sh β} (a : Sim t.Shown (low t) q q') (g : β → α) :
    Step t ε ((fun b => (g b, clear t)) <$> q) ((fun b => (g b, t)) <$> q') := step_of hd a (fun b => (g b, t)) rfl rfl
theorem step_drawn {q : Lv Stream} {q' : Sh Stream} (a : Sim t.Shown (low t) q q') (h : Bool) :
    Step t ε (drawn (clear t) h q) (t.drawn h q') := by unfold drawn HiddenStore.drawn; exact step_map hd a _
omit hd in
theorem first (rare : SpentRare) {x : Place} {h : Bool} (p : Point x h) (e : F.lookup x = none) {P : LP Bool} {P' : RP Bool} {T T' d}
    (a : Tabs S F T T') (go : ∀ T T' u, Tabs S F T T' → T (la x) = some u → lazy lv P T true ≤ lazy rv P' T' true + d) :
    lazy lv P T true ≤ lazy rv P' T' true + (d + .ofReal (1 / 2 ^ 3000)) := by
  cases eu : T (la x) with
  | some u => exact (go T T' u a eu).trans (add_le_add le_rfl le_self_add)
  | none =>
    have eu' := (a.free x e).1.symm.trans eu
    rw [← fill_true P eu, ← fill_true P' eu', ← add_assoc, ← avg_plus]
    have r := rare (modulus h) (by cases h; exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self])
    refine le_trans ?_ (add_le_add le_rfl ((avg_event (unif Stream) _).trans_le r))
    refine le_trans (avg_le_avg fun u _ => ?_) (avg_sum (unif Stream) _ _).le
    by_cases c : Stream.Spent (modulus h) u
    · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (if_pos c).symm)
    · exact le_add_right (go _ _ u (a.put_first e eu' u fun _ => ⟨fun b q => q.one p ▸ c, p.ne⟩) (put_self T (la x) u))
theorem step_marks (rare : SpentRare) {x : Place} {h : Bool} (p : Point x h) (g : Stream → α) (blind : ∀ u v, g (Byte.swap h u v) = g u) :
    Step t (.ofReal (1 / 2 ^ 3000)) ((g ·, clear t) <$> own x) ((g ·, t) <$> call (Cell.own x)) := by
  intro T T' W W' d a ih
  have go (T T') (u : Stream) (a : Tabs t.Shown (low t) T T') (eu : T (la x) = some u) (eu' : T' (.inl (.own x)) = some u) :
      lazy lv (two mixL (.inl (.own x)) >>= fun u => W (g u, clear t)) T true ≤
        lazy rv (two mix (.own x) >>= fun u => W' (g u, t)) T' true + d := by
    have e (v) : g (mix (.own x) u v) = g u := by rw [p.mix, blind]
    exact (read_two eu _ _ fun v _ => congrArg (W ⟨·, clear t⟩) (e v)).trans_le ((ih _ t T T' ⟨a, hd⟩).trans
      (add_le_add (read_two eu' _ _ fun v _ => congrArg (W' ⟨·, t⟩) (e v)).ge le_rfl))
  cases e : (low t).lookup x with
  | some y =>
    obtain ⟨b, u, v, -, -, -, -, eu, -, eu'⟩ | ⟨_, _, _, _, _, -, b, -⟩ | ⟨_, _, _, _, -, b, -⟩ := a.held x y e
    exacts [(go T T' u a eu eu').trans (add_le_add le_rfl le_self_add), (p.ne b).elim, (p.ne b).elim]
  | none => exact first rare p e a fun T T' u a eu => go T T' u a eu ((a.free x e).1.symm.trans eu)
theorem step_draws (rare : SpentRare) {x : Place} {h : Bool} (p : Point x h) :
    Step t (.ofReal (1 / 2 ^ 3000)) (drawn (clear t) h (own x)) (t.draws x h) := by
  intro T T' W W' d a ih
  let f (u : Stream) := W (fun i => Stream.draw u (modulus h) i, clear t)
  have read (T : LT) (u v) (eu : T (la x) = some u) (ev : T (lb x) = some v) (full : ¬ Stream.Spent (modulus h) u) (r : ∀ n, v n < modulus h) :
      lazy lv (two mixL (.inl (.own x)) >>= f) T true = lazy lv (W (v, clear t)) T true := by
    refine ((old eu _).trans (old ev _)).trans ?_
    show lazy lv (f (mix (.own x) u v)) T true = _
    rw [p.mix, Byte.swap_eq full r]
    exact congrArg (fun v => lazy lv (W (v, clear t)) T true) (funext (Byte.fill_draw u r))
  cases e : t.fixed.lookup x with
  | some y =>
    obtain ⟨b, u, v, rfl, p', full, r, eu, ev, -⟩ | ⟨_, _, _, _, _, -, b, -⟩ | ⟨_, _, _, _, -, b, -⟩ := a.held x y ((low_at p.top).trans e)
    · obtain rfl := p.one p'
      simp only [HiddenStore.draws, e]
      exact (read T u v eu ev full r).trans_le ((ih _ t T T' ⟨a, hd⟩).trans (add_le_add le_rfl le_self_add))
    · exact (p.ne b).elim
    · exact (p.ne b).elim
  | none =>
    simp only [HiddenStore.draws, e]; split_ifs with c
    · exact step_drawn hd (sim_low p.top fun _ l => l.1 c) h T T' W W' d a ih
    · have late : Late t.Shown x := ⟨c, p.imp (fun b => ⟨b.1, b.2.1⟩) fun ⟨b, sp, y, i, _, j⟩ =>
        ⟨b, j ▸ (input_label i).2.1, j ▸ (input_label i).2.2⟩⟩
      have e := (low_at p.top).trans e
      let R (v : Drawn) := W' (v, { t with fixed := t.fixed ++ [(x, .draws (modulus h) v, 0)] })
      refine first (P := two mixL (.inl (.own x)) >>= f) (P' := .draw (HiddenStore.flat h) R) rare p e a fun T T' u a eu => ?_
      obtain ⟨ev, full⟩ := (a.unread x e late).1 h p
      rw [← fill_true _ ev, lazy_drawn, ← avg_plus]
      refine le_trans (le_of_eq (congrArg (avg · _) p.spare)) (avg_le_avg fun v m => ?_)
      refine (read _ u v ((put_ne _ _ (by simp)).trans eu) (put_self T (lb x) v) (full u eu) (Byte.flat_lt m)).trans_le ?_
      have n : ∀ y ∈ [(x, Stated.draws (modulus h) v, 0)], ¬ Top y.1 := fun y m => by rw [List.mem_singleton.1 m]; exact p.top
      have := ih v _ _ _ (tied_add hd n (a.add_draws e p late eu (Byte.flat_lt m)))
      rwa [(add_low n).1] at this
theorem step_dith {c : ℕ} {y : List Bytes} (r : Row) (s : c ∉ t.disclosed.map (·.1)) (e : t.fixed.lookup (dp c (encode y) 0) = none) :
    Step t ε ((fun v => (ditherOf r (nth v), clear t)) <$> each 8 fun j => own (dp c (encode y) j))
      ((fun d => (d, { t with fixed := t.fixed ++ (Disclosure.dither y r d).points c })) <$>
        sample ((unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v))) := by
  intro T T' W W' d a ih
  have e := (low_at dp_samp.top).trans e
  have inj : Injective fun j : Fin 8 => dp c (encode y) j := fun a b e => Fin.ext (dp_inj a.2 b.2 e).2.2
  let R (v : Pair) := W' (v, { t with fixed := t.fixed ++ (Disclosure.dither y r v).points c })
  refine le_trans ?_ (add_le_add (lazy_drawn _ R T').ge le_self_add)
  have new (j : Fin 8) : T (la (dp c (encode y) j)) = none := (a.unread _ ((a.group _ _ _ j.2).2 e)
    ⟨fun m => m.elim (s ·.2) fun m => absurd m.1 (show (2 : Fin 4) ≠ 1 by decide),
      .inr ⟨rfl, show label "dither" ≠ _ by decide +kernel, show label "dither" ≠ _ by decide +kernel⟩⟩).2 dp_samp
  have n (v) : ∀ z ∈ (Disclosure.dither y r v).points c, ¬ Top z.1 := fun z m => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact Samp.top ⟨rfl, .inl rfl⟩
  have ih' (w : Fin 8 → Stream) := ih (ditherOf r (nth w)) _ _ _ (tied_add hd (n _) (a.add_dith r e new w))
  simp only [(add_low (n _)).1] at ih'
  rw [fills _ inj new, Hop.via_map, map_eq_bind, then_assoc]
  refine (avg_le_avg fun w _ => (reads _ (fun _ ⟨_, p⟩ => p.ne dp_samp) w (puts_at inj w T) _).trans_le (ih' w)).trans ?_
  rw [avg_plus]
  refine add_le_add (le_of_eq ((joint (unif (Fin 8 → Stream)) (fun v => ditherOf r (nth v))
    fun v w => lazy rv (R v) (put T' (.inl (.dither (c, encode y) r v)) w) true).trans ?_)) le_rfl
  exact congrArg _ (funext fun v => fill_true (ν := rv) (R v) (a.dith c _ r v e))
theorem step_wide {c : ℕ} (s : c ∉ t.disclosed.map (·.1)) (e : t.fixed.lookup (wp c 0) = none) :
    Step t ε ((fun v => (MoulinMajority.wideOf v, clear t)) <$> each 4 fun j => own (wp c j))
      ((fun d => (d, { t with fixed := t.fixed ++ (Disclosure.wide d).points c })) <$> sample ((unif (Fin 4 → Stream)).map MoulinMajority.wideOf)) := by
  intro T T' W W' d a ih
  have e := (low_at wp_samp.top).trans e
  have inj : Injective fun j : Fin 4 => wp c j := fun a b e => Fin.ext (wp_inj a.2 b.2 e).2
  let R (v : Vals) := W' (v, { t with fixed := t.fixed ++ (Disclosure.wide v).points c })
  refine le_trans ?_ (add_le_add (lazy_drawn _ R T').ge le_self_add)
  have new (j : Fin 4) : T (la (wp c j)) = none := (a.unread _ ((a.four _ _ j.2).2 e)
    ⟨fun m => m.elim (s ·.2) fun m => absurd m.1 (show (2 : Fin 4) ≠ 1 by decide),
      .inr ⟨rfl, show label "draw" ≠ _ by decide +kernel, show label "draw" ≠ _ by decide +kernel⟩⟩).2 wp_samp
  have n (v) : ∀ z ∈ (Disclosure.wide v).points c, ¬ Top z.1 := fun z m => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact Samp.top ⟨rfl, .inr rfl⟩
  have ih' (w : Fin 4 → Stream) := ih (MoulinMajority.wideOf w) _ _ _ (tied_add hd (n _) (a.add_wide e new w))
  simp only [(add_low (n _)).1] at ih'
  rw [fills _ inj new, Hop.via_map, map_eq_bind, then_assoc]
  refine (avg_le_avg fun w _ => (reads _ (fun _ ⟨_, p⟩ => p.ne wp_samp) w (puts_at inj w T) _).trans_le (ih' w)).trans ?_
  rw [avg_plus]
  refine add_le_add (le_of_eq ((joint (unif (Fin 4 → Stream)) MoulinMajority.wideOf
    fun v w => lazy rv (R v) (put T' (.inl (.wide c v)) w) true).trans ?_)) le_rfl
  exact congrArg _ (funext fun v => fill_true (ν := rv) (R v) (a.wide c v e))
end MoulinMajority.Adaptive.OnBytes.Linking.Defer
