import LargeTables.Proof.Join.Bad.Forms

/-! # What the programs of a turn write into the table -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {T : Tb F}
local instance (priority := high) : DecidableEq (Z F) := fun _ _ => propDecidable _

/-- The table T' holds all entries of T, and new ones only at points that meet S. -/
def Adds (S : Z F → Prop) (T T' : Tb F) : Prop := (∀ z v, T z = some v → T' z = some v) ∧ ∀ z, ¬ S z → T' z = T z
theorem Adds.refl (S : Z F → Prop) (T : Tb F) : Adds S T T := ⟨fun _ _ h => h, fun _ _ => rfl⟩
theorem Adds.trans {S} {T' T'' : Tb F} (h : Adds S T T') (h' : Adds S T' T'') : Adds S T T'' :=
  ⟨fun z v e => h'.1 z v (h.1 z v e), fun z n => (h'.2 z n).trans (h.2 z n)⟩
theorem Adds.mono {S S'} {T' : Tb F} (h : Adds S T T') (i : ∀ z, S z → S' z) : Adds S' T T' := ⟨h.1, fun z n => h.2 z fun e => n (i z e)⟩
/-- One call. -/
theorem call_adds (z : Z F) : ∀ r ∈ (ro law z T).support, Adds (· = z) T r.2 ∧ r.2 z = some r.1 ∧ used r.2 ≤ used T + 1 := by
  intro r hr
  obtain ⟨e, old⟩ := mem_ro law hr
  rw [e]
  refine ⟨⟨fun y v h => ?_, fun y n => update_of_ne n _ _⟩, update_self .., ?_⟩
  · by_cases hy : y = z
    · subst hy; rw [update_self, old v h]
    · rwa [update_of_ne hy]
  · refine le_trans (Set.encard_le_encard (t := insert z {y | Counted y ∧ T y ≠ none}) fun y hy => ?_) (Set.encard_insert_le _ _)
    by_cases e : y = z
    · exact .inl e
    · exact .inr ⟨hy.1, by have := hy.2; rwa [update_of_ne e] at this⟩

/-- All calls of the program meet S. -/
def Only {α : Type} (S : Z F → Prop) : O F α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only S (k b)
  | .ask z k => S z ∧ ∀ r, Only S (k r)
section Only
variable {α β : Type} {S : Z F → Prop}
theorem Only.bind {x : O F α} {f : α → O F β} (h : Only S x) (hf : ∀ a, Only S (f a)) : Only S (x >>= f) := by
  induction x with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {x : O F α} (h : Only S x) (f : α → β) : Only S (f <$> x) := h.bind fun _ => trivial
theorem Only.call {z : Z F} (h : S z) : Only S (call (R := ZV F) z) := ⟨h, fun _ => trivial⟩
theorem Only.each {n : ℕ} {x : Fin n → O F α} (h : ∀ i, Only S (x i)) : Only S (each n x) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Only.via {Q : Type} {R : Q → Type} (x : Prog Q R α) {k : (z : Q) → O F (R z)} (h : ∀ z, Only S (k z)) : Only S (x.via k) := by
  induction x with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask z f ih => exact (h z).bind ih
theorem Only.adds {x : O F α} (h : Only S x) : ∀ r ∈ (lawWith (ro law) x T).support, Adds S T r.2 := by
  induction x generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .refl ..
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) r hb
  | ask z k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ((call_adds z y hy).1.mono fun _ e => e ▸ h.1).trans (ih y.1 (h.2 _) r hb)
end Only

theorem tags_adds {l : F.Label} {j y} : ∀ r ∈ (lawWith (ro law) (tagsO C l j y) T).support, Adds (fun z => ∃ i, z = keyed (.mac l i j (y i))) T r.2 :=
  Only.adds (Only.each fun i => by split_ifs; exacts [Only.call ⟨i, rfl⟩, trivial])
theorem send_adds {s j l o₁ o₂ y} : ∀ r ∈ (lawWith (ro law) (sendO C s j l o₁ o₂ y) T).support,
    r.1.2 = s.at j (.listed l o₁ o₂ y) ∧ Adds (fun z => ∃ i, z = keyed (.mac l j i y)) T r.2 := fun r hr => by
  refine ⟨?_, Only.adds (Only.map (Only.each fun i => by split_ifs; exacts [Only.call ⟨i, rfl⟩, trivial]) _) r hr⟩
  obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
theorem move_adds {W x} : ∀ r ∈ (lawWith (ro law) (moveO C N ν W x) T).support, Adds (fun z => (∀ y, z ≠ primed y) ∧ ∀ y, z ≠ keyed y) T r.2 :=
  Only.adds (Only.via _ fun | .inl _ => Only.call ⟨nofun, nofun⟩ | .inr _ => Only.call ⟨nofun, nofun⟩)
theorem Adds.used_le {S T'} (h : Adds S T T') (hS : ∀ z, S z → ¬ Counted z) : used T' ≤ used T :=
  Set.encard_le_encard fun z hz => ⟨hz.1, by have := hz.2; rwa [h.2 z fun e => hS z e hz.1] at this⟩
theorem Leads.mono {S T' d g} (h : Leads T d g) (a : Adds S T T') : Leads T' d g := by
  induction h with
  | refl d => exact .refl d
  | step e _ ih => exact .step (a.1 _ _ e) ih
theorem descend_cons (e : F.setting.Pub) (l : List F.setting.Pub) (k : ℕ) (d : F.Dg) : onPrime (F := F) (descend (e :: l) k d) =
    call (R := ZV F) (primed (.chain k d e)) >>= fun a => onPrime (descend l (k + 1) a.1) := rfl
/-- The chain of a pass. -/
theorem descend_adds (l : List F.setting.Pub) (k : ℕ) (d : F.Dg) : ∀ r ∈ (lawWith (ro law) (onPrime (descend l k d)) T).support,
    Adds (fun z => ∃ a b e, z = primed (.chain a b e)) T r.2 ∧ Leads r.2 d r.1 ∧ used r.2 ≤ used T + l.length := by
  induction l generalizing k d T with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨.refl .., .refl _, by simp⟩
  | cons e l ih =>
    intro r hr
    rw [descend_cons, lawWith_call_seq] at hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨a, s, u⟩ := call_adds _ y hy
    obtain ⟨a', s', u'⟩ := ih _ _ r hb
    refine ⟨(a.mono fun _ h => ⟨_, _, _, h⟩).trans a', .step (a'.1 _ _ s) s', u'.trans ?_⟩
    rw [List.length_cons, Nat.cast_succ, add_comm (l.length : ℕ∞), ← add_assoc]; gcongr

/-- The answer is an old digest, or lucky weights. -/
def Spoils (key : KeyOnly.Key) (f : F.setting.Func) (g : F.Dg) (Old : Finset F.Dg) : (z : Z F) → ZV F z → Prop
  | .inl (.inl (.inl (.inl (.name _)))), d => d ∈ Old
  | .inl (.inl (.inl (.inl (.chain ..)))), a => a.1 ∈ Old
  | .inl (.inl (.inr (.weights _))), c => Lucky key f g c
  | _, _ => False
theorem Clear.update {f g Old} (h : Clear key f T g Old) {z : Z F} {v : ZV F z} (hv : ¬ Spoils key f g Old z v) :
    Clear key f (update T z (some v)) g Old where
  name g' x d e := by
    by_cases hz : primed (.name (.inl (.second g' (trueOpened f g), x))) = z
    · subst hz; rw [nameAt, update_self] at e; cases e; exact hv
    · rw [nameAt, update_of_ne hz] at e; exact h.name g' x d e
  chain r d e a hd ha := by
    by_cases hz : primed (.chain r d e) = z
    · subst hz; rw [chainAt, update_self] at ha; cases ha; exact hv
    · rw [chainAt, update_of_ne hz] at ha; exact h.chain r d e a hd ha
  weights d c hd hc := by
    by_cases hz : keyed (.weights d) = z
    · subst hz; rw [weightsAt, update_self] at hc; cases hc; exact hv
    · rw [weightsAt, update_of_ne hz] at hc; exact h.weights d c hd hc
theorem clear_of_mass {f g Old} {ε : ℝ≥0∞} (h : Clear key f T g Old) (z : Z F) (hz : mean (law z) (fun v => ind (Spoils key f g Old z v)) ≤ ε) :
    mean (ro law z T) (fun r => ind ¬ Clear key f r.2 g Old) ≤ ε := by
  rcases e : T z with _ | v
  · rw [ro_none law e, mean_map]; exact (mean_ind_mono _ fun v _ n => by_contra fun s => n (h.update s)).trans hz
  · rw [ro_some law e, mean_pure, ind_neg (not_not.2 h)]; exact zero_le
theorem chain_mass {f g} {Old : Finset F.Dg} {c : ℕ} (hc : #Old ≤ c) (k d e) :
    mean (law (primed (F := F) (.chain k d e))) (fun v => ind (Spoils key f g Old _ v)) ≤ c / Fintype.card F.Dg := by
  show mean (unif (F.Dg × F.setting.Coins)) (fun v => ind (v.1 ∈ Old)) ≤ _
  rw [mean_unif_prod]
  simpa using mean_unif_set (Old : Set F.Dg) c (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hc)
/-- A call of H' or of the weights keeps the table clear, but for a clash or lucky weights. -/
theorem clear_call {f g Old} {c : ℕ} (h : Clear key f T g Old) (hc : #Old ≤ c) (lucky : mean (unif Frame.Weights) (fun c => ind (Lucky key f g c)) ≤ (2 / Common.q) ^ 12)
    (z : Z F) : mean (ro law z T) (fun r => ind ¬ Clear key f r.2 g Old) ≤ c / Fintype.card F.Dg + (2 / Common.q) ^ 12 := by
  refine clear_of_mass h z ?_
  rcases z with (((z | z) | z) | z) | z
  · cases z with
    | name x =>
      exact le_add_right (mean_unif_set (Old : Set F.Dg) c (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hc))
    | chain k d e => exact le_add_right (chain_mass hc k d e)
    | form _ => exact mean_le _ fun _ _ => ind_false.le.trans zero_le
  · exact mean_le _ fun _ _ => ind_false.le.trans zero_le
  · cases z with
    | mac => exact mean_le _ fun _ _ => ind_false.le.trans zero_le
    | weights _ => exact le_add_left lucky
  all_goals exact mean_le _ fun _ _ => ind_false.le.trans zero_le
theorem clear_descend {f g Old} {c : ℕ} (h : Clear key f T g Old) (hc : #Old ≤ c) (l : List F.setting.Pub) (k : ℕ) (d : F.Dg) :
    mean (lawWith (ro law) (onPrime (descend l k d)) T) (fun r => ind ¬ Clear key f r.2 g Old) ≤ l.length * (c / Fintype.card F.Dg) := by
  induction l generalizing k d T with
  | nil => exact (mean_pure _ _).le.trans ((ind_neg (not_not.2 h)).le.trans zero_le)
  | cons e l ih =>
    rw [descend_cons, mean_lawWith_call_seq, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine le_trans (mean_mono _ (g' := fun r => ind (¬ Clear key f r.2 g Old) + l.length * (c / Fintype.card F.Dg)) fun r _ => ?_) ?_
    · by_cases n : Clear key f r.2 g Old
      · exact le_add_left (ih n _ _)
      · rw [ind_pos n]; exact le_add_right (mean_ind_le_one _ _)
    · rw [mean_add_const]; exact (add_le_add (clear_of_mass h _ (chain_mass hc k d e)) le_rfl).trans_eq (add_comm _ _)
theorem Clear.adds {f g Old S T'} (h : Clear key f T g Old) (a : Adds S T T') (hS : ∀ z, S z → ¬ Counted z) : Clear key f T' g Old where
  name g' x d e := h.name g' x d ((a.2 (primed _) fun s => hS _ s trivial).symm.trans e)
  chain r d e b hd hb := h.chain r d e b hd ((a.2 (primed _) fun s => hS _ s trivial).symm.trans hb)
  weights d c hd hc := h.weights d c hd ((a.2 (keyed (.weights d)) fun s => hS _ s trivial).symm.trans hc)
/-- The images of the counted points in the table are few. -/
theorem few_images {β : Type} {c : ℕ} (hc : used T ≤ c) (φ : Z F → β) : ∃ S : Finset β, #S ≤ c ∧ ∀ z, Counted z → T z ≠ none → φ z ∈ S := by
  have fin : {z | Counted z ∧ T z ≠ none}.Finite := Set.finite_of_encard_le_coe hc
  refine ⟨fin.toFinset.image φ, card_image_le.trans ?_, fun z a b => mem_image_of_mem _ (fin.mem_toFinset.2 ⟨a, b⟩)⟩
  have := fin.encard_eq_coe_toFinset_card
  rw [used, this] at hc; exact_mod_cast hc
/-- A table with no name on the true slots is clear for the digests that it holds as inputs. -/
theorem clear_now {f g} {c : ℕ} (hc : used T ≤ c) (none : ∀ g' x, nameAt T (.inl (.second g' (trueOpened f g), x)) = none) : ∃ Old, #Old ≤ c ∧ Clear key f T g Old := by
  obtain ⟨S, hS, mem⟩ := few_images hc fun
    | .inl (.inl (.inl (.inl (.chain _ d _)))) => d | .inl (.inl (.inr (.weights d))) => d | _ => g
  refine ⟨S, hS, fun g' x d e => ?_, fun r d e a hd ha => ?_, fun d w hd hw => ?_⟩
  · rw [none] at e; cases e
  · exact absurd (mem (primed (.chain r d e)) trivial fun n => by rw [chainAt, n] at ha; cases ha) hd
  · exact absurd (mem (keyed (.weights d)) trivial fun n => by rw [weightsAt, n] at hw; cases hw) hd
/-- The slots that names in the table hold. -/
theorem names_few {c : ℕ} (hc : used T ≤ c) : ∃ S : Finset F.Opened, #S ≤ c ∧ ∀ g o x, nameAt T (.inl (.second g o, x)) ≠ none → o ∈ S := by
  obtain ⟨S, hS, mem⟩ := few_images hc fun | .inl (.inl (.inl (.inl (.name (.inl (.second _ o, _)))))) => o | _ => (0 : F.Opened)
  exact ⟨S, hS, fun g o x h => mem (primed (.name (.inl (.second g o, x)))) trivial h⟩
/-- A chain from a clear name ends outside the old digests. -/
theorem Clear.leads {f g Old d d'} (h : Clear key f T g Old) (l : Leads T d d') (hd : d ∉ Old) : d' ∉ Old := by
  induction l with
  | refl d => exact hd
  | step e _ ih => exact ih (h.chain _ _ _ _ hd e)

end LargeTables.Run.Over.Bad
