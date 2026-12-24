import OutsideTables.Proof.Wire.Gates.Shape

/-! # The last boards: what reads and hand-offs leave in the cells -/
noncomputable section
namespace OutsideTables.Wire.Gates
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs)
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (keeps_drawn each_leaves)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {α : Type}

variable (R) in
abbrev Cells := Tab (Cell.Val R)
/-- The ends of a run on cells. -/
abbrev ends (q : Work R α) (T : Cells R) : Set (α × Cells R) := (lawWith (ro (Cell.law R)) q T).support
def Grows (T T' : Cells R) : Prop := ∀ z y, T z = some y → T' z = some y
theorem grows {q : Work R α} {T r} (h : r ∈ ends q T) : Grows T r.2 := fun _ _ => keeps_drawn h
abbrev cell (z : Oracle R) : Cell R := .inr (.oracle z)
theorem mine_ends {z : Own R} {T r} (h : r ∈ ends (mine z) T) : r.2 (.inr z) = some r.1 := by
  have := (mem_ro (Cell.law R) (z := .inr z) (r := r) (by rw [← lawWith_call (h := ro (Cell.law R))]; exact h)).1
  rw [this]; simp
theorem read_ends {M : Notes R} {z : Oracle R} {T r} (h : r ∈ ends (M.read z) T) : M.set z ≠ none ∨ r.2 (cell z) = some r.1 := by
  unfold Notes.read at h
  rcases e : M.set z with _ | v
  · rw [e] at h; exact .inr (mine_ends h)
  · exact .inl (by simp)
theorem reads_ends {β : Type} {M : Notes R} {z : p.Place → Oracle R} {f : (t : p.Place) → (z t).Val → β} {q : p.Place → Work R β}
    (e : ∀ t, q t = f t <$> M.read (z t)) {T r} (h : r ∈ ends (each (p.h + 1) q) T) :
    (∀ t, M.set (z t) ≠ none ∨ ∃ v, r.2 (cell (z t)) = some v ∧ r.1 t = f t v) ∧ ∀ y, (∀ t, y ≠ cell (z t)) → r.2 y = T y := by
  refine ⟨each_leaves (P := fun t v K => M.set (z t) ≠ none ∨ ∃ w, K (cell (z t)) = some w ∧ v = f t w) (fun t K r hr => ?_)
    (fun t a K K' g => Or.imp_right fun ⟨w, a, b⟩ => ⟨w, g _ _ a, b⟩) h, fun y hy => ?_⟩
  · rw [e] at hr
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    exact (read_ends hx).imp_right fun a => ⟨_, a, rfl⟩
  · refine uncounted (o := fun c => decide (c = y)) (free_each fun t => ?_) h (by simp)
    rw [e]; refine Costs.map ?_
    unfold Notes.read; cases M.set (z t)
    exacts [Costs.call (by simpa using (hy t).symm), trivial]
theorem read_off {M : Notes R} {z : Oracle R} {T r} (h : r ∈ ends (M.read z) T) {y} (hy : y ≠ cell z) : r.2 y = T y := by
  refine uncounted (o := fun c => decide (c = y)) ?_ h (by simp)
  unfold Notes.read; cases M.set z
  exacts [Costs.call (by simpa using hy.symm), trivial]
/-- An entry is old or comes from one of the calls, and the calls fill their entries. -/
theorem notes_spec {ι : Type} (S : Seen p) (n : Name) (a : ι → p.Helper) (x : ι → Word) (c : ι → Long) (L : List ι) (k) :
    (∀ y, S.notes n a x c L k = some y → S k = some y ∨ ∃ t, k = (n, a t, c t) ∧ y = x t) ∧
      (S k ≠ none ∨ (∃ t ∈ L, k = (n, a t, c t)) → S.notes n a x c L k ≠ none) := by
  induction L generalizing S with
  | nil => exact ⟨fun _ => .inl, fun h => h.resolve_right nofun⟩
  | cons t L ih =>
    obtain ⟨i₁, i₂⟩ := ih (S.note (n, a t, c t) (x t))
    refine ⟨fun y h => (i₁ y h).elim (fun e => ?_) .inr, fun h => i₂ ?_⟩
    · unfold Seen.note at e
      split_ifs at e with q
      · subst q
        rcases s : S (n, a t, c t) with _ | w <;> rw [s] at e
        exacts [.inr ⟨t, rfl, (Option.some.inj e).symm⟩, .inl e]
      · exact .inl e
    · by_cases q : k = (n, a t, c t)
      · refine .inl ?_
        rw [Seen.note, if_pos q]; cases S (n, a t, c t) <;> nofun
      · rcases h with h | ⟨u, hu, e⟩
        · exact .inl (by rwa [Seen.note, if_neg q])
        · exact .inr ⟨u, (List.mem_cons.1 hu).resolve_left fun v => q (v ▸ e), e⟩
/-- The commitments `s` of the helper `a` are those in the cells. -/
def Sealing (T : Cells R) (b : Name) (a : p.Helper) (x : Order p) (s : Sealed p) : Prop :=
  (∀ i t, i < x.attempts → p.keeper (.attempt (nameOf b i)) t = a → ∃ y : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word),
    T (.inr (.gifts (nameOf b i))) = some y ∧ s.1 i t = (y a).2.2) ∧
  ∀ i t, i < x.coins → p.keeper (.coin (nameOf b i)) t = a → ∃ c : p.Helper → Long, T (.inr (.seals (nameOf b i))) = some c ∧ s.2 i t = c a
theorem Sealing.mono {T T' : Cells R} {b a x s} (h : Sealing T b a x s) (g : Grows T T') : Sealing T' b a x s :=
  ⟨fun i t hi e => (h.1 i t hi e).imp fun _ k => ⟨g _ _ k.1, k.2⟩, fun i t hi e => (h.2 i t hi e).imp fun _ k => ⟨g _ _ k.1, k.2⟩⟩
theorem handing_ends {W : Desk R} {M : Notes R} {a b x T r} (fit : x.Fits) (h : r ∈ ends (handing C Cs W M a b x) T) :
    r.1.2.who = M.who ∧ r.1.2.set = M.set ∧ r.1.2.log = M.log ∧ (∀ b' a', (a', b') ≠ (a, b) → r.1.2.given b' a' = M.given b' a') ∧
      Sealing r.2 b a x r.1.1.sealed := by
  obtain ⟨g, hg, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨k, hk, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨c, hc, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨m, hm, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  refine ⟨rfl, rfl, rfl, fun b' a' ne => ?_, fun i t hi e => ?_, fun i t hi e => ?_⟩
  · by_cases e : b' = b
    · subst e; simp only [update_self]; exact update_of_ne (fun e => ne (by rw [e])) _ _
    · simp only [update_of_ne e]
  · have lt : i < p.most := hi.trans_le fit.2.1
    have := each_leaves (ν := Cell.law R) (P := fun (i : Fin p.most) (v : Gift R × (Bool → Word)) (K : Cells R) => i.val < x.attempts →
        ∃ y : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word), K (.inr (.gifts (nameOf b i))) = some y ∧ v.2 = (y a).2.2)
      (fun i K r hr hi => by
        dsimp only at hr; rw [if_pos hi] at hr
        obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨u, hu, hr'⟩ := mem_lawWith_seq.1 hr
        cases mem_lawWith_pure.1 hr'
        exact ⟨y.1, grows hu _ _ (mine_ends hy), rfl⟩)
      (fun i v K K' g k hi => (k hi).imp fun _ k => ⟨g _ _ k.1, k.2⟩) hg ⟨i, lt⟩ hi
    obtain ⟨y, e₁, e₂⟩ := this
    exact ⟨y, grows hm _ _ (grows hc _ _ (grows hk _ _ e₁)), by simp only [own, hi, e, and_self, if_true, beyond, dif_pos lt, e₂]⟩
  · have lt : i < p.most := hi.trans_le fit.2.2.2
    have := each_leaves (ν := Cell.law R) (P := fun (i : Fin p.most) (v : Long) (K : Cells R) => i.val < x.coins →
        ∃ y : p.Helper → Long, K (.inr (.seals (nameOf b i))) = some y ∧ v = y a)
      (fun i K r hr hi => by
        rw [if_pos hi] at hr
        obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        exact ⟨y.1, mine_ends hy, rfl⟩)
      (fun i v K K' g k hi => (k hi).imp fun _ k => ⟨g _ _ k.1, k.2⟩) hc ⟨i, lt⟩ hi
    obtain ⟨y, e₁, e₂⟩ := this
    exact ⟨y, grows hm _ _ e₁, by simp only [own, hi, e, and_self, if_true, beyond, dif_pos lt, e₂]⟩

end OutsideTables.Wire.Gates
