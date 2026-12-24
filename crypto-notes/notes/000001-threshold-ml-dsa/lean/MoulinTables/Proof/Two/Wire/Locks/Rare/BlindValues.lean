import MoulinTables.Proof.Two.Wire.Locks.Rare.Defs
import MoulinTables.Proof.Two.Wire.Locks.Base
import SeedEngine.Proof.SharingTools

/-! # Values that the mask keeps -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {O : Offs R} {ω : Kept R} {m : Named R} {a : Name} {g l j : p.Party} {b : Bool}
  {x : Residues p} {ε : ℝ}

/-- The attempt was answered with the bit `b`. -/
def Offs.Gave (O : Offs R) (a : Name) (b : Bool) : Prop := ∃ x ∈ O.xs a, x.2 = b
theorem not_apart (h : g ∈ C') {S} : ¬ Apart C' S g := fun c => (mem_sdiff.1 c.1).2 h
theorem seedAt_mask (h : g ∈ C' ∨ O.Gave a b) : m.seedAt C' (hid (mask C' O ω) a) g b = m.seedAt C' (hid ω a) g b := by
  by_cases c : g ∈ C'
  · simp only [Named.seedAt, Named.seeds, if_pos c]
  · have f : (Lone.seed a g b).Free C' O := .inr (h.resolve_left c)
    cases b <;> simp only [Named.seedAt, Named.seeds, if_neg c, hid, mask, if_pos f, if_true, Bool.false_eq_true, if_false, add_sub_cancel]
theorem rho_mask (h : g ∈ C' ∨ l ∈ C' ∨ O.Gave a b) : m.rho C C' (hid (mask C' O ω) a) g l b = m.rho C C' (hid ω a) g l b := by
  unfold Named.rho
  split_ifs with e c
  · subst e; exact seedAt_mask (by tauto)
  · rfl
  · have f : (Lone.pair a g l b).Free C' O := h.imp_left fun h => not_apart h
    simp only [hid, mask, if_pos f]
theorem bunch_mask {a'} (h : j ∈ C' ∨ O.Gave a b) : m.bunch C C' (hid (mask C' O ω) a) a' j b = m.bunch C C' (hid ω a) a' j b := funext fun g => by
  simp only [Named.bunch, rho_mask (.inr h)]
theorem labels_mask (h : g ∈ C') (s s' : Hidden R) : m.labels C' s g = m.labels C' s' g := by simp only [Named.labels, if_pos h]
theorem label_shown (h : O.xs a = some (x, b)) (c : g ∉ C') (i e) :
    (mask C' O ω (.keys a) g).2.1 i e + x i * mask C' O ω (.deltas (R.batch a)) g i e = (ω (.keys a) g).2.1 i e + x i * ω (.deltas (R.batch a)) g i e := by
  simp [mask, c, h, Offs.add, Offs.move]; rfl
theorem labelAt_mask (h : O.xs a = some (x, b)) : m.labelAt C' (hid (mask C' O ω) a) g x = m.labelAt C' (hid ω a) g x := by
  by_cases c : g ∈ C'
  · unfold Named.labelAt; rw [labels_mask c _ (hid ω a)]
  · funext i e; simp only [Named.labelAt, Named.labels, if_neg c, hid]; exact label_shown h c i e
theorem turn_mask {t} (h : ¬ Apart C' (R.garblers a) g ∨ ∃ x ∈ O.xs a, t = cellAt R (∑ n, stride R n (x.1 n))) :
    (mask C' O ω (.keys a) g).2.2.2.2.2 t = (ω (.keys a) g).2.2.2.2.2 t := by
  have f : (Lone.turn a g t).Free C' O := h
  simp only [mask, if_pos f]
theorem own_mask (h : g ∈ C') : (mask C' O ω (.keys a) g).2.2.2 = (ω (.keys a) g).2.2.2 :=
  Prod.ext (if_pos h) (Prod.ext (if_pos h) (funext fun _ => turn_mask (.inl (not_apart h))))
theorem step_mask (h : O.xs a = some (x, b)) (i) : (mask C' O ω (.keys a) g).2.2.2.step i (x i) = (ω (.keys a) g).2.2.2.step i (x i) := by
  by_cases c : g ∈ C'
  · rw [own_mask c]
  · funext e; simp [Own.step, mask, c, h, Offs.add, Offs.move]; rfl
theorem exit_mask (h : O.xs a = some (x, b)) :
    (mask C' O ω (.keys a) g).2.2.2.exit (∑ n, stride R n (x n)) = (ω (.keys a) g).2.2.2.exit (∑ n, stride R n (x n)) := by
  by_cases c : g ∈ C'
  · rw [own_mask c]
  · funext e; simp [Own.exit, mask, c, h, Offs.add, Offs.move, sum_add_distrib, sum_mul]; rfl
theorem coin_mask (h : l ∈ C') (n) : mask C' O ω (.coinKeys n) l = ω (.coinKeys n) l := if_pos h
theorem gate_mask {n e} (h : O.es n l = some e) (c : l ∉ C') : mask C' O ω (.coinKeys n) l =
    ((ω (.coinKeys n) l).1 + (ω (.coinKeys n) l).2.1 * e.1 + (ω (.coinKeys n) l).2.2 * e.2, 0) := by
  simp [mask, c, h, Offs.add, Offs.move, add_assoc]; rfl

/-- An open key keeps its value. -/
theorem val_mask {c : Key p} (o : O.Opens c) (hc : ∀ a j b, c ≠ .tie a j b) : val C' (mask C' O ω) c = val C' ω c := by
  rcases o with ⟨n, l, rfl, e⟩ | ⟨a, ⟨x, b⟩, e, s⟩
  · by_cases h : l ∈ C'
    · simp only [val, coin_mask h]
    · simp [val, gate_mask e h]
  cases c with
  | gate => exact s.elim
  | tie => exact absurd rfl (hc _ _ _)
  | seed a' g b' =>
    obtain ⟨rfl, rfl⟩ := s
    have f : (Lone.seed a' g b').Free C' O := .inr ⟨_, e, rfl⟩
    cases b' <;> simp only [val, mask, if_pos f, if_true, Bool.false_eq_true, if_false, add_sub_cancel]
  | label a' g i y =>
    obtain ⟨rfl, rfl⟩ := s
    by_cases h : g ∈ C'
    · simp only [val, mask, if_pos h]
    · exact funext fun k => label_shown e h i k
  | exit a' g d => obtain ⟨rfl, rfl⟩ := s; exact exit_mask e
  | turn a' g t => obtain ⟨rfl, rfl⟩ := s; exact turn_mask (.inr ⟨_, e, rfl⟩)
theorem gave_of_tie (o : O.Opens (tieKey R C' a j b)) : O.Gave a b := by
  unfold tieKey at o
  split_ifs at o <;> rcases o with ⟨_, _, e, _⟩ | ⟨a', y, e, s⟩
  · cases e
  · obtain ⟨rfl, rfl⟩ := s; exact ⟨y, e, rfl⟩
  · cases e
  · obtain ⟨rfl, rfl⟩ := s; exact ⟨y, e, rfl⟩
theorem tieGuess_key (k : Bunch R) : (tieGuess C' a j b k).1 = tieKey R C' a j b := by unfold tieGuess tieKey; split_ifs <;> rfl
theorem tieKey_gate (n l) : tieKey R C' a j b ≠ .gate n l := by unfold tieKey; split_ifs <;> nofun

/-- The terms of a member of `C⁺` read named points alone. -/
theorem term_mem (hR : R.Ok ε) (hj : j ∈ C') (σ : Setting R) (o : Values R) (y : Pair) (s s' : Secrets R) (l : Label p) (S : Finset p.Party) :
    term C' σ o y s j l S = term C' σ o y s' j l S := by
  cases l with
  | commit a => simp only [term, Points.fill_mem (hR.slots _).1 _ _ hj]
  | list l => rfl
  | step v => simp only [term, Points.fill_mem hR.zero.1 _ _ hj, Points.fill_mem (hR.zero.2.2 _) _ _ hj]
theorem known_mem (hR : R.Ok ε) (sub : C ⊆ C') (σ : Setting R) (s s' : Secrets R) (l : Label p) (S T : Finset p.Party) :
    ∑ i ∈ T ∩ C, term C' σ {} 0 s i l S = ∑ i ∈ T ∩ C, term C' σ {} 0 s' i l S :=
  sum_congr rfl fun _ h => term_mem hR (sub (mem_inter.1 h).2) ..

end MoulinTables.Two.Wire.Locks.Rare
