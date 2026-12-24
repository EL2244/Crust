import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Turn
import Graupel.Adaptive.Keygen.Proof.Plays.Store
/-! # From the game over three parts to the game over the tables: the cells of stored keys -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (honest)
open Graupel.Keygen.Links (Tools Lines Coins among)
open Plays (mem_honest pair_mem)
variable {Λ : Tools} {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k : Desk Λ} {B : Option (Finset Party)} {D : Finset Party} {g : Config (scheme F T N)} {i j : Party} {q : Prop}
  {t : Streams Λ} {U : Class → Prop} {t' : Notes Λ}

/-! ## The cell of a pair -/
theorem cell_input (V : Vault Λ) (i j s) : (V.cell i j s).2 = (min i j, max i j, .stored s) := by
  unfold Vault.cell turned; split_ifs <;> rfl
theorem cell_shown (out : k.vault.store.2 i ⊆ k.fallen) (n : j ≠ i) (s) :
    Shown k.fallen (.inl (k.vault.cell i j s)) ↔ i ∈ k.fallen ∨ j ∈ k.fallen := by
  unfold Vault.cell turned
  split_ifs with c
  · exact iff_of_true (.inl (min_lt_max.2 n.symm)) (((pair_mem i j).1 c).imp (out ·) (out ·))
  · exact (or_iff_right (not_lt.2 min_le_max)).trans (pair_mem i j)
theorem Keyed.input {z} (m : Keyed N k B z) : ∃ i j s, z.2 = (i, j, .stored s) := by
  obtain ⟨_, -, i, -, j, -, rfl⟩ := m; exact ⟨_, _, _, cell_input ..⟩
theorem Keyed.dealing {z} (m : Keyed N k B z) : ¬ Dealing h j z := by
  obtain ⟨x, y, s, c⟩ := m.input
  obtain ⟨n, z⟩ := z
  cases c; exact id
theorem Sealed.hidden {z} (m : Sealed k z) : ¬ Shown k.fallen (.inl z) := by
  obtain ⟨⟨n, x, y⟩, i, j, u⟩ := z
  cases u <;> try exact m.elim
  obtain ⟨c, m⟩ := m
  cases c
  exact fun s => s.elim m.1 fun s => s.elim m.2.1 m.2.2
theorem Keyed.sealed {z} (m : Keyed N k B z) (s : ¬ Shown k.fallen (.inl z)) : Sealed k z := by
  obtain ⟨_, -, i, -, j, l, rfl⟩ := m
  revert s
  unfold Vault.cell turned
  split_ifs with c
  · exact fun s => (s (.inl (min_lt_max.2 l.2.symm))).elim
  · exact fun s => ⟨rfl, not_lt.2 min_le_max, fun u => s (.inr (.inl u)), fun u => s (.inr (.inr u))⟩
theorem kind_inj {p p' : Party × Party} (c : (kind D p).1 = (kind D p').1) : p = p' := by
  unfold kind at c; split_ifs at c <;> cases c <;> rfl
theorem kind_cases (p : Party × Party) : (kind D p).1 = .named p ∨ (kind D p).1 = .hidden p := by
  unfold kind; split_ifs <;> simp
theorem keyValue_named {p : Party × Party} (c : p.1 ∈ D ∨ p.2 ∈ D) : keyValue T N h e P a b D p = e.named p := by
  have (u : (n : Class) × (n.Value ≃ Lines)) (m : u = ⟨.named p, .refl _⟩) : u.2 (values T N h e P a b u.1) = e.named p := by subst m; rfl
  exact this _ (if_pos c)
theorem keyValue_hidden {p : Party × Party} (c : ¬ (p.1 ∈ D ∨ p.2 ∈ D)) (n : p.1 ≠ p.2) : (keyValue T N h e P a b D p).2.2 = P.keys p := by
  have (u : (n : Class) × (n.Value ≃ Lines)) (m : u = ⟨.hidden p, .refl _⟩) : (u.2 (values T N h e P a b u.1)).2.2 = P.keys p := by
    subst m; exact if_neg n
  exact this _ (if_neg c)
/-- The parties outside D agree on the names of their keys and of the session, and they hold named keys for parties of D alone. -/
def Agreed (N : ℕ) (k : Desk Λ) (D : Finset Party) : Prop := (∀ i, k.vault.store.2 i ⊆ D) ∧ ∀ i ∈ honest N D, ∀ j ∈ honest N D, j ≠ i →
  names k i j = names k j i ∧ (k.seats i).hist.1 = (k.seats j).hist.1
/-- A pair has one cell. -/
theorem Keyed.one (A : Agreed N k D) {z z'} (m : Keyed N k (some D) z) (m' : Keyed N k (some D) z')
    (c : (z.2.1, z.2.2.1) = (z'.2.1, z'.2.2.1)) : z = z' := by
  obtain ⟨_, ⟨⟩, i, hi, j, l, rfl⟩ := m
  obtain ⟨_, ⟨⟩, i', hi', j', l', rfl⟩ := m'
  rw [cell_input, cell_input] at c
  obtain ⟨c, c'⟩ := Prod.mk.inj c
  have : i = i' ∧ j = j' ∨ i = j' ∧ j = i' := by
    dsimp only at c c'
    rcases le_total i j with u | u <;> rcases le_total i' j' with u' | u' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, u, u'] at c c' <;> simp [c, c']
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  obtain ⟨u, u'⟩ := A.2 i hi j hi' l.2
  have off (x) : ¬ (min i j ∈ k.vault.store.2 x ∨ max i j ∈ k.vault.store.2 x) := fun m =>
    ((pair_mem i j).1 m).elim (fun m => (mem_honest.1 hi).2 (A.1 x m)) fun m => (mem_honest.1 hi').2 (A.1 x m)
  rw [Vault.cell, Vault.cell, turned, turned, if_neg (off i), min_comm j i, max_comm j i, if_neg (off j), u']
  exact congrArg (fun n => ((n, _), _)) u

/-! ## The cells at a store -/
/-- At the first store the cells of stored keys get their classes. -/
theorem Cells.opened (r : Cells T N h F e P a b k B False g t U t') :
    Cells T N h F e P a b k (some (B.getD k.fallen)) (B = none) g t U t' := by
  rcases B with _ | B
  swap
  · exact { r with keys := fun B' m z u => ⟨fun c => ⟨((r.keys B' m z u).1 c).1, fun s => .inl ((((r.keys B' m z u).1 c).2 s).resolve_right
      fun x => x.1)⟩, (r.keys B' m z u).2⟩ }
  have no {z} : ¬ Keyed N k none z := fun ⟨_, m, _⟩ => nomatch m
  have less {z} (m : Apart N h k none z) : Apart N h k (some k.fallen) z := by
    rcases z with z | z
    exacts [m.imp_right (·.imp_right (no ·|>.elim)), by cases z <;> exact m]
  refine ⟨fun z m => r.same z (mt less m), fun z m s => r.blind z ?_ s, r.masks, r.errors, r.coins, r.deals, fun B' _ z m => ?_,
    fun z s _ => r.blank z s no, nofun, r.secrets⟩
  · rcases z with z | z
    exacts [m.imp_right fun m => .inl (m.elim id (·.sealed s)), by cases z <;> exact m]
  have same (s : Shown k.fallen (.inl z)) : t (.inl z) = t' (.inr (.inl z)) :=
    r.same (.inl z) fun c => c.elim (fun ⟨_, _, c⟩ => m.dealing c) (·.elim (·.hidden s) no)
  refine ⟨fun c => ⟨?_, fun s => .inr ⟨rfl, (same s).symm.trans c⟩⟩, fun y c => ?_⟩
  · rcases kind_cases (D := B') (z.2.1, z.2.2.1) with u | u <;> rw [u]
    exacts [(r.fresh rfl _).2, (r.fresh rfl _).1]
  · split_ifs with s
    exacts [(same s).symm.trans c, nomatch c.symm.trans (r.blank z (m.sealed s) no)]
/-- The first read of the cell z over the parts, where t'' is the table of the layer after it. -/
theorem Cells.read_key (r : Cells T N h F e P a b k (some D) q g t U t') (A : Agreed N k D) {z} (m : Keyed N k (some D) z) {d d'} {t'' : Notes Λ}
    (off : ∀ x, x ≠ .inl z → t'' (.inr x) = t' (.inr x)) (own : t'' (.inr (.inl z)) =
      if Shown k.fallen (.inl z) then some (keyValue T N h e P a b D (z.2.1, z.2.2.1)) else none) :
    Cells T N h F e P a b k (some D) q g (@update _ _ d t (.inl z) (some (keyValue T N h e P a b D (z.2.1, z.2.2.1))))
      (@update _ _ d' U (kind D (z.2.1, z.2.2.1)).1 True) t'' := by
  have cls {n} (x : ∀ p, n ≠ .named p ∧ n ≠ .hidden p) : @update _ _ d' U (kind D (z.2.1, z.2.2.1)).1 True n = U n := put_ne (by
    rcases kind_cases (D := D) (z.2.1, z.2.2.1) with u | u <;> rw [u]
    exacts [(x _).1, (x _).2])
  have ne {x} (c : ¬ Keyed N k (some D) x) : (.inl x : Secret Λ) ≠ .inl z := fun u => c (Sum.inl.inj u ▸ m)
  refine ⟨fun x c => ?_, fun x c s => ?_, fun c => ⟨by rw [cls (by simp)]; exact (r.masks c).1, fun s => (put_ne Sum.inr_ne_inl).trans
    ((r.masks c).2 s)⟩, fun c => ⟨by rw [cls (by simp)]; exact (r.errors c).1, fun s u => (put_ne Sum.inr_ne_inl).trans ((r.errors c).2 s u)⟩,
    fun x c => ⟨by rw [cls (by simp)]; exact (r.coins x c).1, fun s u => (put_ne Sum.inr_ne_inl).trans ((r.coins x c).2 s u)⟩,
    fun x c => ⟨by rw [cls (by simp)]; exact (r.deals x c).1, fun s u => (put_ne (ne fun m => m.dealing u)).trans ((r.deals x c).2 s u)⟩,
    fun _ l x c => ?_, fun x s c => (put_ne (ne c)).trans (r.blank x s c), nofun, r.secrets⟩
  · have n : x ≠ .inl z := by rintro rfl; exact c (.inr (.inr m))
    rw [put_ne n, off x n]; exact r.same x c
  · by_cases n : x = .inl z
    exacts [by subst n; rw [own, if_neg s], (off x n).trans (r.blind x c s)]
  cases l
  by_cases n : x = z
  · subst n
    rw [put_self, own]
    exact ⟨nofun, fun y u => by cases u; split_ifs <;> rfl⟩
  have n' : (.inl x : Secret Λ) ≠ .inl z := fun u => n (Sum.inl.inj u)
  rw [put_ne n', off _ n', put_ne fun u => n (c.one A m (kind_inj u))]
  exact r.keys D rfl x c
/-- A fill of a shown cell by the layer alone. -/
theorem Cells.fill_key (r : Cells T N h F e P a b k (some D) q g t U t') {z} (m : Keyed N k (some D) z) (s : Shown k.fallen (.inl z)) {d} :
    Cells T N h F e P a b k (some D) q g t U (@update _ _ d t' (.inr (.inl z))
      (some ((t' (.inr (.inl z))).getD (keyValue T N h e P a b D (z.2.1, z.2.2.1))))) := by
  have ne {x : Secret Λ} (c : x ≠ .inl z) : (.inr x : Spot ⊕ Secret Λ) ≠ .inr (.inl z) := fun u => c (Sum.inr.inj u)
  refine { r with same := fun x c => ?_, blind := fun x c u => ?_, keys := fun _ l x c => ?_ }
  · rw [put_ne (ne (by rintro rfl; exact c (.inr (.inr m))))]; exact r.same x c
  · rw [put_ne (ne (by rintro rfl; exact u s))]; exact r.blind x c u
  cases l
  by_cases n : x = z
  swap
  · rw [put_ne (ne fun u => n (Sum.inl.inj u))]; exact r.keys D rfl x c
  subst n
  obtain ⟨u, v⟩ := r.keys D rfl x c
  rw [put_self]
  refine ⟨fun w => ⟨(u w).1, fun _ => .inl ?_⟩, fun y w => ?_⟩
  · rcases (u w).2 s with w | ⟨-, w⟩ <;> rw [w] <;> rfl
  · have := v y w
    rw [if_pos s] at this ⊢; rw [this]; rfl

/-! ## The fills at the first store -/
theorem guarded_stored (C i j s) (V : Vault Λ) : guarded N h (call (R := Ask.Ans)) C e P (.inr (.stored i j s)) V = if j ∈ C then
    (·.2.2, V) <$> note (.fill (V.cell i j s) (e.named (min i j, max i j))) else pure (P.keys (min i j, max i j), V) := rfl
/-- From y to y', the layer has filled cells of stored keys alone. -/
def Fills (c : Notes Λ → Prop) (y y' : Tables Λ) : Prop := y'.1 = y.1 ∧ (∀ z, y'.2 (.inl z) = y.2 (.inl z)) ∧ (c y.2 → c y'.2) ∧
  ∀ z, y.2 z ≠ none → y'.2 z ≠ none
theorem keys_fill {k' : Desk Λ} {s} (u : Turned k k' i s) (out : ∀ i, k.vault.store.2 i ⊆ k.fallen) {y : Tables Λ}
    (r : Cells T N h F e P a b k' (some k.fallen) q g t U y.2) : ∀ v ∈ (lawWith tables (k.keys N h e call) y).support,
    v.2.1 = y.1 ∧ (∀ z, v.2.2 (.inl z) = y.2 (.inl z)) ∧ Cells T N h F e P a b k' (some k.fallen) False g t U v.2.2 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
  let c := Cells T N h F e P a b k' (some k.fallen) q g t U
  have refl (y : Tables Λ) : Fills c y y := ⟨rfl, fun _ => rfl, id, fun _ => id⟩
  have trans {y y' y'' : Tables Λ} (l : Fills c y y') (l' : Fills c y' y'') : Fills c y y'' :=
    ⟨l'.1.trans l.1, fun z => (l'.2.1 z).trans (l.2.1 z), l'.2.2.1 ∘ l.2.2.1, fun z => l'.2.2.2 z ∘ l.2.2.2 z⟩
  let Done (i j : Party) (y : Tables Λ) := i ∈ honest N k.fallen ∧ j ∈ k.fallen ∧ j.val < N →
    y.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) ≠ none
  have all := Keygen.Links.each_post (Le := Fills c) refl trans (Pre := fun _ _ => True) (Post := fun i _ y => ∀ j, Done i j y)
    (fun i _ _ _ l p j m => l.2.2.2 _ (p j m)) (fun i y _ v hv => ?_) (fun _ => trivial) w hw
  · refine ⟨all.1.1, all.1.2.1, { all.1.2.2.1 r with keys := fun _ l z m => ⟨fun n => ?_, ((all.1.2.2.1 r).keys _ l z m).2⟩ }⟩
    cases l
    obtain ⟨x, x'⟩ := ((all.1.2.2.1 r).keys _ rfl z m).1 n
    refine ⟨x, fun s => .inl ((x' s).resolve_right fun l => ?_)⟩
    rw [u.keyed] at m
    obtain ⟨_, ⟨⟩, i', hi, j, p, rfl⟩ := m
    rw [u.fallen, cell_shown (out i') p.2] at s
    exact all.2 i' j ⟨hi, s.resolve_left (mem_honest.1 hi).2, p.1⟩ l.2
  refine (Keygen.Links.each_post (Le := Fills c) refl trans (Pre := fun _ _ => True) (Post := fun j _ y => Done i j y)
    (fun j _ _ _ l p m => l.2.2.2 _ (p m)) (fun j y _ v hv => ?_) (fun _ => trivial) v hv).imp_right fun p => ⟨p, fun _ _ => id⟩
  split_ifs at hv with m
  swap
  · rw [mem_lawWith_pure.1 hv]; exact ⟨refl y, fun l => (m l).elim, fun _ _ => id⟩
  beta_reduce at hv
  rw [guarded_stored, if_pos m.2.1, Functor.map_map] at hv
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hv
  rw [note, lawWith_call, tables_fill, PMF.mem_support_pure_iff] at hx
  subst hx
  have n : j ≠ i := by rintro rfl; exact (mem_honest.1 m.1).2 m.2.1
  refine ⟨⟨rfl, fun _ => put_ne (f := y.2) Sum.inl_ne_inr, fun l => ?_, fun z l => ?_⟩, fun _ => by dsimp only; rw [put_self]; nofun, fun _ _ => id⟩
  · have := Cells.fill_key l (z := k.vault.cell i j (k.seats i).hist.1) (by rw [u.keyed]; exact ⟨_, rfl, i, m.1, j, ⟨m.2.2, n⟩, rfl⟩)
      (by rw [u.fallen]; exact (cell_shown (out i) n _).2 (.inr m.2.1)) (d := fun _ _ => propDecidable _)
    rwa [cell_input, keyValue_named ((pair_mem i j).2 (.inr m.2.1))] at this
  · dsimp only
    by_cases c : z = .inr (.inl (k.vault.cell i j (k.seats i).hist.1))
    exacts [by subst c; rw [put_self]; nofun, by rwa [put_ne c]]
end Graupel.Adaptive.Keygen.Wire.Guard
