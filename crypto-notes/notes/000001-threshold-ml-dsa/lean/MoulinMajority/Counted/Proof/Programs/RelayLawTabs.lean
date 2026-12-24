import MoulinMajority.Counted.Proof.Programs.RelaySpec
import MoulinMajority.Proof.LinkDeferTabs
noncomputable section
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority
open Common
open MoulinMajority.Linking.Guess (put put_self put_ne)
open MoulinMajority.Linking.Defer (dp dp_inj lookup_one lookup_points encode_append)
open Moulin.Engine (nth)
variable {G : Setup}

theorem put_keep {Z : Type} {V : Z → Type} {T : Tab V} {z : Z} (v : V z) (n : T z = none) (y w) (e : T y = some w) :
    put T z v y = some w := by
  rw [put_ne _ _ (by rintro rfl; rw [n] at e; cases e), e]
abbrev Look := Place → Option (Stated × ℕ)
abbrev Dithers (x : Place) : Prop := x.1 = 2 ∧ x.2.2.1 = label "dither"
def Entry (t : Shelf G) (T : Tab Cell.Ans) (x : Place) (e : Stated × ℕ) : Prop :=
  (∃ m v, e = (.draws m v, 0) ∧ t.told x = some v ∧ ¬ Dithers x ∧ (x.1 = 2 → ∃ u : Stream, t.held x.2 = some (u.fill m v) ∧ T (.own x) = some u)) ∨
  ∃ y r d j w, e = (.dither y r d, j) ∧ Dithers x ∧ T (.dither y r d) = some w ∧ t.held x.2 = some (nth w j)
structure Tabs (L : Look) (t : Shelf G) (T : Tab Cell.Ans) (T' : Tab Even) : Prop where
  pub : ∀ f, T (.pub f) = T' (.inl f)
  own : ∀ x, T (.own x) = T' (.inr x)
  entry : ∀ x e, L x = some e → Entry t T x e
  empty : ∀ x, L x = none → t.told x = none ∧ (x.1 = 2 → t.held x.2 = none)
  dith : ∀ c b r d, L (dp c b 0) = none → T (.dither (c, b) r d) = none
  group : ∀ c b j, j < 8 → (L (dp c b j) = none ↔ L (dp c b 0) = none)
variable {L : Look} {t t' : Shelf G} {T : Tab Cell.Ans} {T' : Tab Even}
theorem Tabs.same (h : Tabs L t T T') (e : t'.told = t.told) (e' : t'.held = t.held) : Tabs L t' T T' :=
  { h with entry := fun x y l => by unfold Entry; rw [e, e']; exact h.entry x y l, empty := by rw [e, e']; exact h.empty }
theorem Entry.keep {U x e} (h : Entry t T x e) (k : ∀ z v, T z = some v → U z = some v) (e₁ : t'.told x = t.told x)
    (e₂ : x.1 = 2 → t'.held x.2 = t.held x.2) : Entry t' U x e :=
  h.imp (fun ⟨m, v, a, b, c, d⟩ => ⟨m, v, a, e₁ ▸ b, c, fun i => (d i).imp fun _ g => ⟨e₂ i ▸ g.1, k _ _ g.2⟩⟩)
    fun ⟨y, r, d, j, w, a, b, c, f⟩ => ⟨y, r, d, j, w, a, b, k _ _ c, e₂ b.1 ▸ f⟩
theorem Tabs.put_pub (h : Tabs L t T T') (f : Fun) (n : T (.pub f) = none) (v : f.Ans) :
    Tabs L t (put T (.pub f) v) (put T' (.inl f) v) := by
  refine ⟨fun g => ?_, fun x => ?_, fun x e l => (h.entry x e l).keep (put_keep (z := Cell.pub f) v n) rfl fun _ => rfl, h.empty,
    fun c b r d e => ?_, h.group⟩
  · by_cases c : g = f
    · subst c; exact (put_self ..).trans (put_self T' (Sum.inl g) v).symm
    · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), h.pub]
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), h.own x]
  · rw [put_ne _ _ (by simp), h.dith c b r d e]
theorem Tabs.put_own (h : Tabs L t T T') (x : Place) (n : T (.own x) = none) (v : Stream) :
    Tabs L t (put T (.own x) v) (put T' (.inr x) v) := by
  refine ⟨fun g => ?_, fun y => ?_, fun x e l => (h.entry x e l).keep (put_keep (z := Cell.own _) v n) rfl fun _ => rfl, h.empty,
    fun c b r d e => ?_, h.group⟩
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), h.pub]
  · by_cases c : y = x
    · subst c; exact (put_self T (Cell.own y) v).trans (put_self T' (Sum.inr y) v).symm
    · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), h.own y]
  · rw [put_ne _ _ (by simp), h.dith c b r d e]
def more (L : Look) (x : Place) (e : Stated × ℕ) : Look := fun y => if y = x then some e else L y
theorem more_none {x y e} (a : more L x e y = none) : L y = none ∧ y ≠ x := by
  unfold more at a; split_ifs at a with c; exact ⟨a, c⟩
theorem Tabs.add_draws (h : Tabs L t T T') {x : Place} {m v} (p : ¬ Dithers x) (told : t'.told = update t.told x (some v))
    (held : ∀ y, (2, y) ≠ x → t'.held y = t.held y)
    (new : x.1 = 2 → ∃ u : Stream, t'.held x.2 = some (u.fill m v) ∧ T (.own x) = some u) : Tabs (more L x (.draws m v, 0)) t' T T' := by
  have o {y : Place} (c : y ≠ x) : t'.told y = t.told y ∧ (y.1 = 2 → t'.held y.2 = t.held y.2) :=
    ⟨by rw [told, update_of_ne c], fun i => held _ (by rw [← i]; exact c)⟩
  refine ⟨h.pub, h.own, fun y e' l => ?_, fun y a => ?_, fun c b r d a => h.dith c b r d (more_none a).1, fun c b' j l => ?_⟩
  · unfold more at l; split_ifs at l with c
    · cases l; subst c; exact .inl ⟨m, v, rfl, by rw [told, update_self], p, new⟩
    · exact (h.entry y e' l).keep (fun _ _ => id) (o c).1 (o c).2
  · obtain ⟨a, c⟩ := more_none a
    exact ⟨(o c).1.trans (h.empty y a).1, fun i => ((o c).2 i).trans ((h.empty y a).2 i)⟩
  · have o (j) : more L x (.draws m v, 0) (dp c b' j) = L (dp c b' j) := if_neg fun (e : dp c b' j = x) => p (e ▸ ⟨rfl, rfl⟩)
    rw [o, o, h.group c b' j l]
theorem dither_eq (c y j) : ((2, Shelf.dither c y j) : Place) = dp c (encode y) j := by simp only [Shelf.dither, dp, encode_append]
theorem foldl_hold (f : Fin 8 → Key) (inj : Injective f) (v : Fin 8 → Stream) : ∀ (l : List (Fin 8)) (t : Shelf G),
    let s := l.foldl (fun s j => s.hold (f j) (v j)) t
    s = { t with held := s.held, count := s.count } ∧ (∀ j ∈ l, s.held (f j) = some (v j)) ∧ ∀ x, (∀ j ∈ l, x ≠ f j) → s.held x = t.held x
  | [], t => ⟨rfl, by simp, fun _ _ => rfl⟩
  | i :: l, t => by
    obtain ⟨a, b, c⟩ := foldl_hold f inj v l (t.hold (f i) (v i))
    refine ⟨a, fun j m => ?_, fun x m => (c x fun j g => m j (List.mem_cons_of_mem _ g)).trans (update_of_ne (m i List.mem_cons_self) ..)⟩
    by_cases g : j ∈ l
    · exact b j g
    · obtain rfl : j = i := by simpa [g] using m
      exact (c _ fun i' g' e => g (by rw [inj e]; exact g')).trans (update_self ..)
theorem holdAll_spec (t : Shelf G) (c y v) : let s := t.holdAll c y v
    s = { t with held := s.held, count := s.count } ∧ (∀ j : Fin 8, s.held (dp c (encode y) j).2 = some (v j)) ∧
    ∀ x, (¬ ∃ j < 8, (2, x) = dp c (encode y) j) → s.held x = t.held x := by
  obtain ⟨a, b, d⟩ := foldl_hold (fun j => Shelf.dither c y j) (fun a b e => Fin.ext (dp_inj a.2 b.2
    ((dither_eq ..).symm.trans ((congrArg (Prod.mk 2) e).trans (dither_eq ..)))).2.2) v (List.finRange 8) t
  exact ⟨a, fun j => dither_eq c y j ▸ b j (List.mem_finRange j), fun x n => d x fun j _ e => n ⟨j, j.2, e ▸ dither_eq ..⟩⟩
theorem Tabs.add_dith (h : Tabs L t T T') {c : ℕ} {y : List Bytes} (r : Row) (d : Pair) (e : L (dp c (encode y) 0) = none)
    (w : Fin 8 → Stream) : Tabs (fun x => (L x).or (((Disclosure.dither y r d).points c).lookup x)) (t.holdAll c y w)
      (put T (.dither (c, encode y) r d) w) T' := by
  obtain ⟨s₁, s₂, s₃⟩ := holdAll_spec t c y w
  have told : (t.holdAll c y w).told = t.told := by rw [s₁]
  have n (x) (a : (L x).or (((Disclosure.dither y r d).points c).lookup x) = none) : L x = none ∧ ¬ ∃ j < 8, x = dp c (encode y) j := by
    rw [Option.or_eq_none_iff, lookup_points] at a; exact ⟨a.1, fun c => by simp [c] at a⟩
  have off {x : Place} (a : ¬ ∃ j < 8, x = dp c (encode y) j) (i : x.1 = 2) : (t.holdAll c y w).held x.2 = t.held x.2 :=
    s₃ _ (by rw [← i]; exact a)
  refine ⟨fun g => ?_, fun x => ?_, fun x e' l => ?_, fun x a => ?_, fun c' b r' d' a => ?_, fun c' b j l => ?_⟩
  · rw [put_ne _ _ (by simp), h.pub]
  · rw [put_ne _ _ (by simp), h.own]
  · by_cases a : ∃ j < 8, x = dp c (encode y) j
    · rw [lookup_points, dif_pos a] at l
      obtain ⟨lt, b⟩ := a.choose_spec; generalize a.choose = j at l lt b; subst b
      rw [(h.group _ _ _ lt).2 e] at l; cases l
      exact .inr ⟨_, r, d, j, w, rfl, ⟨rfl, rfl⟩, put_self T (Cell.dither (c, encode y) r d) w, by rw [nth, dif_pos lt]; exact s₂ ⟨j, lt⟩⟩
    · rw [lookup_points, dif_neg a, Option.or_none] at l
      exact (h.entry x e' l).keep (put_keep (z := Cell.dither ..) _ (h.dith _ _ _ _ e)) (by rw [told]) (off a)
  · exact ⟨told ▸ (h.empty x (n x a).1).1, fun i => (off (n x a).2 i).trans ((h.empty x (n x a).1).2 i)⟩
  · rw [put_ne _ _ (by rintro ⟨⟩; exact (n _ a).2 ⟨0, by decide, rfl⟩), h.dith c' b r' d' (n _ a).1]
  · have o (j) (l : j < 8) : (L (dp c' b j)).or (((Disclosure.dither y r d).points c).lookup (dp c' b j)) = none ↔
        L (dp c' b j) = none ∧ ¬ (c' = c ∧ b = encode y) := by
      rw [Option.or_eq_none_iff, lookup_points]
      refine and_congr_right fun _ => ⟨fun a ⟨e1, e2⟩ => ?_, fun a => dif_neg fun ⟨i, li, e⟩ => a ⟨(dp_inj l li e).1, (dp_inj l li e).2.1⟩⟩
      rw [dif_pos ⟨j, l, by rw [e1, e2]⟩] at a; cases a
    rw [o j l, o 0 (by decide), h.group c' b j l]
theorem Tabs.held_none (h : Tabs L t T T') (x : Key) : t.held x = none ↔ L (2, x) = none := by
  refine ⟨fun e => ?_, fun e => (h.empty _ e).2 rfl⟩
  cases l : L (2, x) with
  | none => rfl
  | some y =>
    obtain ⟨_, _, -, -, -, g⟩ | ⟨_, _, _, _, _, -, -, -, g⟩ := h.entry _ y l
    · obtain ⟨u, g, -⟩ := g rfl; simp [e] at g
    · simp [e] at g
end MoulinMajority.Counted.Programs.Relay
