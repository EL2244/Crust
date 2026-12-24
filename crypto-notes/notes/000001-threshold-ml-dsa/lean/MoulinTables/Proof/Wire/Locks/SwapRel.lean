import MoulinTables.Proof.Wire.Locks.SwapCells

/-! # The relation between the tables and the cells -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} (C' : Finset p.Party)

/-- The call is at the true point of a party outside `C⁺`. -/
def Real (K : Cells R) (z : Hash R) : Prop := owner z ∉ C' ∧ Shaped z ∧ ∀ g ∈ guesses z, K (.key g.1) = some g.2
/-- A logged guess is true. -/
def Bad (s : Side R × Cells R) : Prop := ∃ g ∈ s.1.log, s.2 (.key g.1) = some g.2
/-- Why a point is in the table apart. -/
def Asked (S : Side R) (K : Cells R) (z : Hash R) : Prop :=
  owner z ∈ C' ∨ ¬ Shaped z ∨ (∃ g ∈ guesses z, g ∈ S.log) ∨ ∃ g ∈ guesses z, ∃ x, K (.key g.1) = some x ∧ x ≠ g.2
def Coins (T : Tbl R) (K : Cells R) : Prop :=
  ∀ n, (T (.coinKeys n) = none ∧ ∀ l c, OfCoin n l c → K c = none) ∨ ∃ s, T (.coinKeys n) = some s ∧ ∀ l, CoinAt K n l (s l)
def Kits (T : Tbl R) (K : Cells R) : Prop :=
  ∀ κ, (T (.kitKeys κ) = none ∧ ∀ l c, OfKit κ l c → K c = none) ∨ ∃ s, T (.kitKeys κ) = some s ∧ ∀ l, KitAt K κ l (s l)
structure Rel (T : Tbl R) (S : Side R) (K : Cells R) : Prop where
  coin : Coins T K
  kit : Kits T K
  hash : ∀ z, T (.hash z) = if Real C' K z ∧ S.T z = none then (K (.spot (spotOf z))).map (uncast z) else S.T z
  opened : ∀ c ∈ S.opened, K (.key c) ≠ none
  spots : ∀ z : Hash R, Shaped z → K (.spot (spotOf z)) ≠ none → ∀ g ∈ guesses z, K (.key g.1) ≠ none
  asked : ∀ z, S.T z ≠ none → Asked C' S K z
/-- More cells are drawn, and no more spots. -/
def Le (K K' : Cells R) : Prop := (∀ c v, K c = some v → K' c = some v) ∧ ∀ y, K' (.spot y) = K (.spot y)
variable {C'} {T T' : Tbl R} {S S' : Side R} {K K' : Cells R} {z z' : Hash R}

theorem Le.refl (K : Cells R) : Le K K := ⟨fun _ _ e => e, fun _ => rfl⟩
theorem Le.trans {K'' : Cells R} (a : Le K K') (b : Le K' K'') : Le K K'' := ⟨fun c v e => b.1 c v (a.1 c v e), fun y => (b.2 y).trans (a.2 y)⟩
theorem ne_none_of (h : ∀ c v, K c = some v → K' c = some v) {c : Cell p} (e : K c ≠ none) : K' c ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e; rw [h c v hv]; nofun
theorem Asked.mono (a : Asked C' S K z) (l : ∀ g ∈ S.log, g ∈ S'.log) (h : ∀ c v, K c = some v → K' c = some v) : Asked C' S' K' z :=
  a.imp_right (Or.imp_right (Or.imp (fun ⟨g, a, b⟩ => ⟨g, a, l g b⟩) fun ⟨g, a, x, b, c⟩ => ⟨g, a, x, h _ _ b, c⟩))
theorem Rel.bad (h : Rel C' T S K) (r : Real C' K z) (e : S.T z ≠ none) : Bad (S, K) := by
  rcases h.asked z e with a | a | ⟨g, a, b⟩ | ⟨g, a, x, b, c⟩
  · exact absurd a r.1
  · exact absurd r.2.1 a
  · exact ⟨g, b, r.2.2 g a⟩
  · exact absurd (Option.some.inj (b.symm.trans (r.2.2 g a))) c
theorem Rel.grow (h : Rel C' T S K) (l : Le K K') (e : ∀ z, T' (.hash z) = T (.hash z)) (a : Coins T' K') (b : Kits T' K') : Rel C' T' S K' := by
  refine ⟨a, b, fun z => ?_, fun c o => ne_none_of l.1 (h.opened c o), fun z s d g hg => ne_none_of l.1 (h.spots z s (l.2 _ ▸ d) g hg),
    fun z d => (h.asked z d).mono (fun _ e => e) l.1⟩
  rw [e, h.hash, l.2]
  by_cases r : Real C' K z
  · have r' : Real C' K' z := ⟨r.1, r.2.1, fun g hg => l.1 _ _ (r.2.2 g hg)⟩
    simp only [r, r']
  · rw [if_neg fun c => r c.1]
    split_ifs with c
    · rcases d : K (.spot (spotOf z)) with _ | y
      · exact c.2
      · refine absurd ⟨c.1.1, c.1.2.1, fun g hg => ?_⟩ r
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h.spots z c.1.2.1 (by rw [d]; nofun) g hg)
        rw [hv, ← l.1 _ _ hv]; exact c.1.2.2 g hg
    · rfl
theorem le_of_fresh {D : Cell p → Prop} (f : ∀ c, D c → K c = none) (o : ∀ c, ¬ D c → K' c = K c) (s : ∀ y, ¬ D (.spot y)) : Le K K' :=
  ⟨fun c v e => (o c fun d => by rw [f c d] at e; cases e).trans e, fun y => o _ (s y)⟩
theorem CoinAt.mono {n l a} (h : CoinAt K n l a) (e : ∀ c v, K c = some v → K' c = some v) : CoinAt K' n l a := ⟨e _ _ h.1, e _ _ h.2⟩
theorem KitAt.mono {κ l a} (h : KitAt K κ l a) (e : ∀ c v, K c = some v → K' c = some v) : KitAt K' κ l a :=
  ⟨e _ _ h.1, e _ _ h.2.1, e _ _ h.2.2.1, e _ _ h.2.2.2⟩

theorem look_coin (h : Rel C' T S K) (n : Name) : Both (fun r r' => r.1 = r'.1 ∧ Rel C' r.2 S r'.2 ∧ Le K r'.2 ∧ ∀ l, CoinAt r'.2 n l (r'.1 l))
    (ro Table.law (.coinKeys n) T) (lawWith (ro (Cell.law R)) (coinCells n) K) := by
  rcases h.coin n with ⟨e, f⟩ | ⟨s, e, f⟩
  · rw [ro_none _ e, ← PMF.map_id (lawWith _ _ _)]
    refine Both.map ((coin_fresh f).mono ?_)
    rintro s ⟨_, K'⟩ ⟨rfl, a, o⟩
    have l : Le K K' := le_of_fresh (D := fun c => ∃ l, OfCoin n l c) (fun c ⟨l, d⟩ => f l c d) (fun c d => o c fun l e => d ⟨l, e⟩)
      fun y ⟨l, d⟩ => by rcases d with d | d <;> cases d
    refine ⟨rfl, h.grow (T' := update T (.coinKeys n) _) l (fun z => update_of_ne (by simp) _ T) (fun m => ?_) fun κ => ?_, l, a⟩
    · by_cases c : m = n
      · subst c; exact .inr ⟨_, update_self (Table.coinKeys m) _ T, a⟩
      · rw [show update T (.coinKeys n) _ (.coinKeys m) = T (.coinKeys m) from update_of_ne (fun e => c (by cases e; rfl)) _ T]
        refine (h.coin m).imp (fun d => ⟨d.1, fun j y hy => (o y fun l e => c ?_).trans (d.2 j y hy)⟩) fun ⟨t, d, d'⟩ => ⟨t, d, fun j => (d' j).mono l.1⟩
        rcases hy with rfl | rfl <;> rcases e with e | e <;> cases e <;> rfl
    · rw [show update T (.coinKeys n) _ (.kitKeys κ) = T (.kitKeys κ) from update_of_ne (by simp) _ T]
      refine (h.kit κ).imp (fun d => ⟨d.1, fun j y hy => (o y fun l e => ?_).trans (d.2 j y hy)⟩) fun ⟨t, d, d'⟩ => ⟨t, d, fun j => (d' j).mono l.1⟩
      rcases hy with rfl | rfl | rfl | rfl <;> rcases e with e | e <;> cases e
  · rw [ro_some _ e, coin_drawn f]; exact Both.pure ⟨rfl, h, Le.refl K, f⟩
theorem look_kit (h : Rel C' T S K) (κ : Name) : Both (fun r r' => r.1 = r'.1 ∧ Rel C' r.2 S r'.2 ∧ Le K r'.2 ∧ ∀ l, KitAt r'.2 κ l (r'.1 l))
    (ro Table.law (.kitKeys κ) T) (lawWith (ro (Cell.law R)) (kitCells κ) K) := by
  rcases h.kit κ with ⟨e, f⟩ | ⟨s, e, f⟩
  · rw [ro_none _ e, ← PMF.map_id (lawWith _ _ _)]
    refine Both.map ((kit_fresh f).mono ?_)
    rintro s ⟨_, K'⟩ ⟨rfl, a, o⟩
    have l : Le K K' := le_of_fresh (D := fun c => ∃ l, OfKit κ l c) (fun c ⟨l, d⟩ => f l c d) (fun c d => o c fun l e => d ⟨l, e⟩)
      fun y ⟨l, d⟩ => by rcases d with d | d | d | d <;> cases d
    refine ⟨rfl, h.grow (T' := update T (.kitKeys κ) _) l (fun z => update_of_ne (by simp) _ T) (fun n => ?_) fun m => ?_, l, a⟩
    · rw [show update T (.kitKeys κ) _ (.coinKeys n) = T (.coinKeys n) from update_of_ne (by simp) _ T]
      refine (h.coin n).imp (fun d => ⟨d.1, fun j y hy => (o y fun l e => ?_).trans (d.2 j y hy)⟩) fun ⟨t, d, d'⟩ => ⟨t, d, fun j => (d' j).mono l.1⟩
      rcases hy with rfl | rfl <;> rcases e with e | e | e | e <;> cases e
    · by_cases c : m = κ
      · subst c; exact .inr ⟨_, update_self (Table.kitKeys m) _ T, a⟩
      · rw [show update T (.kitKeys κ) _ (.kitKeys m) = T (.kitKeys m) from update_of_ne (fun e => c (by cases e; rfl)) _ T]
        refine (h.kit m).imp (fun d => ⟨d.1, fun j y hy => (o y fun l e => c ?_).trans (d.2 j y hy)⟩) fun ⟨t, d, d'⟩ => ⟨t, d, fun j => (d' j).mono l.1⟩
        rcases hy with rfl | rfl | rfl | rfl <;> rcases e with e | e | e | e <;> cases e <;> rfl
  · rw [ro_some _ e, kit_drawn f]; exact Both.pure ⟨rfl, h, Le.refl K, f⟩
theorem tab_look (z : Table R) (T : Tbl R) : lawWith tab (look z) T = ro Table.law z T := lawWith_call _ _ _
/-- The cells hold the secrets of a view. -/
def Holds (K : Cells R) (v : View p) (s : Secrets R) : Prop := (∀ l, CoinAt K v.list.coin l (s.1 l)) ∧ ∀ (i : Fin 16) l, KitAt K (position v i).kit l (s.2 i l)
theorem look_secrets (h : Rel C' T S K) (v : View p) : Both (fun r r' => r.1 = r'.1 ∧ Rel C' r.2 S r'.2 ∧ Le K r'.2 ∧ Holds r'.2 v r'.1)
    (lawWith tab (secretsOf (.step v)) T) (lawWith (ro (Cell.law R)) (secretCells v) K) := by
  rw [secretsOf, secretCells, lawWith_seq, lawWith_seq, tab_look]
  refine (look_coin h _).seq ?_
  rintro ⟨s, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, l₁, a₁⟩
  rw [lawWith_seq, lawWith_seq]
  refine (each_both (Rel := fun T K => Rel C' T S K) (Le := Le) _ _ Le.refl (fun _ _ _ => Le.trans)
    (fun (i : Fin 16) (a : KitKeys R) K => ∀ l, KitAt K (position v i).kit l (a l)) (fun _ _ _ _ l a j => (a j).mono l.1)
    (fun i T K h => by rw [tab_look]; exact look_kit h _) T₁ K₁ h₁).seq ?_
  rintro ⟨t, T₂⟩ ⟨_, K₂⟩ ⟨rfl, h₂, l₂, a₂⟩
  exact Both.pure ⟨rfl, h₂, l₁.trans l₂, fun l => (a₁ l).mono l₂.1, a₂⟩

/-! ## True points -/
theorem zip_map_mem {α β : Type} {l : List α} {f : α → β} {x : α × β} (h : x ∈ l.zip (l.map f)) : x.2 = f x.1 := by
  induction l with
  | nil => cases h
  | cons a l ih => rcases List.mem_cons.1 h with rfl | h; exacts [rfl, ih h]
theorem zip_unique {α β : Type} {l : List α} {k k' : List β} (P : α → β → Prop) (u : ∀ a b b', P a b → P a b' → b = b') (e : k.length = k'.length)
    (le : k.length ≤ l.length) (h : ∀ x ∈ l.zip k, P x.1 x.2) (h' : ∀ x ∈ l.zip k', P x.1 x.2) : k = k' := by
  induction l generalizing k k' with
  | nil => exact (List.length_eq_zero_iff.1 (Nat.le_zero.1 le)).trans (List.length_eq_zero_iff.1 (e.symm.trans (Nat.le_zero.1 le))).symm
  | cons a l ih =>
    rcases k with _ | ⟨b, k⟩ <;> rcases k' with _ | ⟨b', k'⟩
    · rfl
    · cases e
    · cases e
    · rw [u a b b' (h (a, b) (by simp)) (h' (a, b') (by simp)),
        ih (k := k) (k' := k') (by simpa using e) (by simpa using le) (fun x m => h x (by simp [m])) fun x m => h' x (by simp [m])]
theorem real_point {y : Spot p} {s : Secrets R} (o : Owned C' (.own y : Op R)) (h : Holds K y.view s) : Real C' K (y.point s) := by
  cases y with
  | lock v i j => exact ⟨o, trivial, fun g hg => by obtain rfl := List.mem_singleton.1 hg; exact (h.2 i j).2.1⟩
  | body v i j =>
    refine ⟨o, ⟨by simp only [chainOf]; split_ifs <;> simp, by simp [chainOf]⟩, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact (h.1 j).1
    rcases List.mem_append.1 hg with hg | hg <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    · simp only [chainOf] at hx
      split_ifs at hx
      · exact (h.2 _ j).2.2.1.trans (congrArg some (zip_map_mem hx).symm)
      · simp at hx
    · exact (h.2 _ j).1.trans (congrArg some (zip_map_mem hx).symm)
theorem real_unique (r : Real C' K z) (r' : Real C' K z') (e : spotOf z = spotOf z') : z = z' := by
  cases z <;> cases z' <;> cases e
  · rename_i v i j k k'
    obtain ⟨a, b, c⟩ := k; obtain ⟨a', b', c'⟩ := k'
    have e₁ : a = a' := Option.some.inj ((r.2.2 _ List.mem_cons_self).symm.trans (r'.2.2 _ List.mem_cons_self))
    have s := r.2.1; have s' := r'.2.1
    have e₂ : b = b' := zip_unique (l := firsts v) (fun n x => K (.key (.guard (kitOf v n) j)) = some x)
      (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) (s.1.trans s'.1.symm) (s.1.trans_le (by split_ifs <;> simp))
      (fun x m => r.2.2 ⟨.guard (kitOf v x.1) j, x.2⟩ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem m))))
      fun x m => r'.2.2 ⟨.guard (kitOf v x.1) j, x.2⟩ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem m)))
    have e₃ : c = c' := zip_unique (l := List.range i) (fun n x => K (.key (.rej (kitOf v n) j)) = some x)
      (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) (s.2.trans s'.2.symm) (s.2.trans_le (by simp))
      (fun x m => r.2.2 ⟨.rej (kitOf v x.1) j, x.2⟩ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem m))))
      fun x m => r'.2.2 ⟨.rej (kitOf v x.1) j, x.2⟩ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem m)))
    rw [e₁, e₂, e₃]
  · rename_i v i j k k'
    have e₁ : k = k' := Option.some.inj ((r.2.2 _ List.mem_cons_self).symm.trans (r'.2.2 _ List.mem_cons_self))
    rw [e₁]

end MoulinTables.Wire.Locks
