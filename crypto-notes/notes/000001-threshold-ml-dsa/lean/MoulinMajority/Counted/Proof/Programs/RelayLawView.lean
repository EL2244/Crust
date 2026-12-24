import MoulinMajority.Counted.Proof.Programs.RelayLawBase
import MoulinMajority.Counted.Proof.Programs.RelayLawTabs
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority
open Common
open MoulinMajority.Linking.Guess (put put_self put_ne)
open MoulinMajority.Linking.Defer (dp lookup_one lookup_points input_label)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}

structure View (s : HiddenStore G) (t : Shelf G) : Prop where
  seeds : t.seeds = s.seeds
  ncts : t.ncts = s.cts.length
  cts : ∀ x, t.cts x = s.cts.idxOf? x
  kems : t.nkems = s.kems.length ∧ t.kems = (s.kems[·]?)
  pairs : t.npairs = s.pairs.length ∧ t.pairs = (s.pairs[·]?)
  names : t.nnames = s.names.length ∧ t.names = (s.names[·]?)
  edges : ∀ x, t.edges x = true ↔ x ∈ s.edges
  made : ∀ x, t.made x = s.made.lookup x
  tagged : ∀ x, t.tagged x = true ↔ x ∈ s.tagged
  shown : ∀ c, t.shown c = s.disclosed.lookup c
  named : ∀ y, t.named y = (s.disclosed.find? (·.2 = y)).map (·.1)
  long : ∀ p ∈ s.disclosed, p.2.length = 64
theorem snoc_get (l : List α) (e : α) {d : DecidableEq ℕ} : @update _ _ d (l[·]?) l.length (some e) = ((l ++ [e])[·]?) := by
  funext i
  simp only [update_apply, List.getElem?_append]
  split_ifs with h h' h'
  · omega
  · simp [h]
  · rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
theorem snoc_lookup [BEq α] [LawfulBEq α] {d : DecidableEq α} (l : List (α × β)) {f : α → Option β} (h : ∀ x, f x = l.lookup x) (a : α) (b : β) (x : α) :
    @update _ _ d f a (some ((f a).getD b)) x = (l ++ [(a, b)]).lookup x := by
  rw [update_apply, List.lookup_append, ← h]
  split_ifs with e
  · subst e; cases f x <;> simp
  · simp [List.lookup_cons, beq_false_of_ne e]
theorem snoc_mem {d : DecidableEq α} {l : List α} {f : α → Bool} (h : ∀ x, f x = true ↔ x ∈ l) (a x : α) :
    @update _ _ d f a true x = true ↔ x ∈ l ++ [a] := by
  rw [update_apply]; split_ifs with e <;> simp [e, h]
variable {s : HiddenStore G} {t : Shelf G} (V : View s t)
include V
theorem View.kem (e) : View { s with kems := s.kems ++ [e] } (t.kem e) :=
  { V with kems := ⟨by simp [Shelf.kem, V.kems.1], by simp only [Shelf.kem, V.kems.1, V.kems.2]; exact snoc_get _ _⟩ }
theorem View.pair (e) : View { s with pairs := s.pairs ++ [e] } (t.pair e) :=
  { V with pairs := ⟨by simp [Shelf.pair, V.pairs.1], by simp only [Shelf.pair, V.pairs.1, V.pairs.2]; exact snoc_get _ _⟩ }
theorem View.name (e) : View { s with names := s.names ++ [e] } (t.name e) :=
  { V with names := ⟨by simp [Shelf.name, V.names.1], by simp only [Shelf.name, V.names.1, V.names.2]; exact snoc_get _ _⟩ }
theorem View.show (c x) (l : x.length = 64) : View { s with disclosed := s.disclosed ++ [(c, x)] } (t.show c x) :=
  { V with
    shown := snoc_lookup _ V.shown c x
    named := fun y => by
      simp only [Shelf.show, update_apply, List.find?_append, V.named]
      split_ifs with e
      · subst e; cases s.disclosed.find? (·.2 = y) <;> simp
      · cases s.disclosed.find? (·.2 = y) <;> simp [Ne.symm e]
    long := fun p m => (List.mem_append.1 m).elim (V.long p) fun m => by rw [List.mem_singleton.1 m]; exact l }
theorem View.ct (x) (y) : update t.cts x (some ((t.cts x).getD t.ncts)) y = (s.cts ++ [x]).idxOf? y := by
  rw [update_apply, V.cts, V.cts, V.ncts]; simp only [List.idxOf?, List.findIdx?_append]
  split_ifs with e
  · subst e; cases s.cts.findIdx? (· == y) <;> simp
  · simp [Ne.symm e]
theorem View.dec (k : Kit G) (h ct) : t.dec k h ct = s.dec k h ct := by simp only [Shelf.dec, HiddenStore.dec, V.cts, V.seeds]
theorem View.unshown (c) : t.shown c = none ↔ c ∉ s.disclosed.map (·.1) := by
  rw [V.shown, List.lookup_eq_none_iff]; simp only [List.mem_map, not_exists, not_and, bne_iff_ne, ne_eq]
  exact forall₂_congr fun _ _ => not_congr eq_comm
theorem View.nameOf (w y) : t.nameOf w y = (s.disclosed.find? fun p => w ≠ label "audit" ∧ encode [p.2] <+: y).map (·.1) := by
  have key (p) (m : p ∈ s.disclosed) : encode [p.2] <+: y ↔ y.take 3 = [2, 2, 0] ∧ p.2 = (y.drop 3).take 64 := by
    have e : encode [p.2] = [2, 2, 0] ++ p.2 := by simp only [encode_form, List.flatMap_singleton, V.long p m]; rfl
    rw [e, List.prefix_iff_eq_take, List.length_append, V.long p m, show ([2, 2, 0] : Bytes).length + 64 = 3 + 64 from rfl, List.take_add]
    refine ⟨fun g => ?_, fun g => by rw [g.1, ← g.2]⟩
    have := List.append_inj' g (by
      have := congrArg List.length g; simp [V.long p m] at this ⊢; omega)
    exact ⟨this.1.symm, this.2⟩
  unfold Shelf.nameOf
  split_ifs with e
  · rw [V.named]; exact congrArg _ (List.find?_congr fun p m => by simp [key p m, e.1, e.2])
  · rw [List.find?_eq_none.2 fun p m => by simpa [key p m] using fun a b => (e ⟨a, b⟩).elim]; rfl
omit V

abbrev ν' : (z : Fun ⊕ Place) → PMF (Even z) := laws Fun.law fun _ => unif _
abbrev Reads (L : Look) (t : Shelf G) (p : Sh α) (p' : Sp α) := Keeps' Cell.law ν' (Tabs L t) p p'
variable {L : Look}
theorem reads_cell (c : Cell) (z : Fun ⊕ Place) (e : Even z → c.Ans) (law : (ν' z).map e = c.law)
    (same : ∀ T T', Tabs L t T T' → T c = (T' z).map e)
    (keep : ∀ T T' v, Tabs L t T T' → T c = none → Tabs L t (put T c (e v)) (put T' z v)) :
    Reads L t (call c) (.ask z fun v => .ret (e v)) := by
  intro T T' K K' h F H
  cases g : T' z with
  | some v => rw [call, val_some _ ((same T T' h).trans (congrArg _ g)), val_some _ g, val_ret, val_ret]; exact H _ _ _ _ ⟨rfl, h⟩
  | none =>
    have g' : T c = none := (same T T' h).trans (congrArg _ g)
    rw [call, val_none _ g', val_none _ g, ← law, _root_.Cost.avg_map]
    exact congrArg _ (funext fun v => by rw [val_ret, val_ret]; exact H _ _ _ _ ⟨rfl, keep T T' v h g'⟩)
theorem reads_pub (f : Fun) : Reads L t (call (Cell.pub f)) (Shelf.pub f) :=
  reads_cell (.pub f) (.inl f) id (PMF.map_id _) (fun _ _ h => by simpa using h.pub f) fun _ _ v h n => h.put_pub f n v
theorem reads_own (x : Place) : Reads L t (call (Cell.own x)) (Shelf.cell x) :=
  reads_cell (.own x) (.inr x) id (PMF.map_id _) (fun _ _ h => by simpa using h.own x) fun _ _ v h n => h.put_own x n v
abbrev look (s : HiddenStore G) : Look := (s.fixed.lookup ·)
theorem reads_held (x : Key) : Reads (look s) t (s.own (2, x)) (t.own x) := by
  intro T T' K K' h F H
  cases e : s.fixed.lookup (2, x) with
  | none => simp only [HiddenStore.own, Shelf.own, e, (h.held_none x).2 e]; exact reads_own _ T T' K K' h F H
  | some y =>
    obtain ⟨m, v, rfl, -, -, g⟩ | ⟨y, r, d, j, w, rfl, -, g, g'⟩ := h.entry _ y e
    · obtain ⟨u, g', g⟩ := g rfl
      simp only [HiddenStore.own, Shelf.own, e, show t.held x = _ from g']
      exact (val_some _ g).trans ((val_ret _).trans ((H _ _ _ _ ⟨rfl, h⟩).trans (val_ret _).symm))
    · simp only [HiddenStore.own, Shelf.own, e, show t.held x = _ from g']
      exact (val_some _ g).trans ((val_ret _).trans ((H _ _ _ _ ⟨rfl, h⟩).trans (val_ret _).symm))
theorem reads_prf (kind e w y) : Reads L t (HiddenStore.prfAt kind e w y) (Shelf.prfAt kind e w (encode y)) := by
  cases e; exacts [reads_own _, reads_pub _]
include V
theorem reads_ask (f : Fun) : Reads (look s) t (s.ask f) (t.ask f) := by
  rcases f with y | ⟨w, y⟩ | _
  · exact reads_pub _
  · simp only [HiddenStore.ask, Shelf.ask, V.nameOf]
    cases e : s.disclosed.find? _ with
    | none => exact reads_pub _
    | some x =>
      have : (encode [x.2]).length = 67 := by simp only [encode_form, List.flatMap_singleton, V.long x (List.mem_of_find?_eq_some e),
        List.length_cons, List.length_append, List.length_reverse, Byte.le_length]; rfl
      simp only [this]; exact reads_held _
  · exact reads_pub _
theorem reads_g (e w y) : Reads (look s) t (s.gAt e w y) (t.gAt e (label w) y) := by
  cases e; exacts [reads_held _, reads_ask V (.g (label w) (encode (_ :: y)))]
end MoulinMajority.Counted.Programs.Relay
