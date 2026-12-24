import LargeTables.Proof.Wire.Moves.Keeps

/-! # Two senders, step by step -/
noncomputable section
namespace LargeTables.Wire.Moves
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal Blur coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}

abbrev law {α : Type} (q : OnCells R α) (T : Cells R) : PMF (α × Cells R) := lawWith (ro Cell.law) q T
def Grows (K K' : Cells R) : Prop := ∀ c v, K c = some v → K' c = some v
variable (C C') in
/-- A relation between memories and tables that each post keeps. -/
structure Steps (f f' : Sender R) (Rel : Rec R → Set (KeyAt p) → Mem R → Mem R → Cells R → Cells R → Prop) : Prop where
  start : Rel {} ∅ {} {} (fun _ => none) fun _ => none
  agree : ∀ {B U M M' T T'}, Rel B U M M' T T' → ∀ c, Probed c → T c = T' c
  probes : ∀ {B U M M' T T' K K'} X, Rel B U M M' T T' → (∀ c, Probed c → K c = K' c) → (∀ c, ¬ Probed c → K c = T c ∧ K' c = T' c) → Grows T K → Grows T' K' →
    Rel { B with cleared := X } U M M' K K'
  hash : ∀ {B S M M' T T'} z, Good C B S.opened → Rel B S.opened M M' T T' →
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel B S.opened M M' r.2 r'.2) 1 0 (law (hashC C C' z M S) T) (law (hashC C C' z M' S) T')
  send : ∀ {B U M M' T T'} j l J chals, Good C B U → B.Allows C (.send j l J chals) → B.Fresh C (.send j l J chals) → Rel B U M M' T T' →
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel (B.sent C j l J chals) (U ∪ shownKeys C B j J chals l) r.1.2 r'.1.2 r.2 r'.2) 1 0
      (law (sendC f j l J chals B M) T) (law (sendC f' j l J chals B M') T')
/-- Code that reads the cells of tests, under two related tables. -/
theorem Steps.probed {f f' : Sender R} {Rel} (h : Steps C C' f f' Rel) {α : Type} {q : OnCells R α} (hq : Reads Probed q) {B U M M' T T'} (e : Rel B U M M' T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∀ X, Rel { B with cleared := X } U M M' r.2 r'.2) 1 0 (law q T) (law q T') := by
  have a := Thin.same_on (ν := Cell.law) hq (h.agree e)
  intro G G' h1 hG
  rw [mean_congr (law q T) (g := G) (g' := fun r => if r ∈ (law q T).support then G r else 0) fun r hr => (if_pos hr).symm]
  refine a _ G' (fun r => by split_ifs; exacts [h1 r, zero_le]) fun r r' k => ?_
  split_ifs with m
  · exact hG r r' ⟨k.1.1, fun X => h.probes X e k.1.2.1 (fun c n => ⟨k.1.2.2 c n, MoulinTables.Wire.Locks.reads_off hq k.2 n⟩)
      (Swap.grows q T r m) (Swap.grows q T' r' k.2)⟩
  · exact zero_le
theorem Steps.step {f f' : Sender R} {Rel} (F : Fine (R := R) C C') (h : Steps C C' f f' Rel) {x B S M M' T T'} (g : Good C B S.opened) (a : B.Allows C x)
    (fr : B.Fresh C x) (e : Rel B S.opened M M' T T') :
    Coupled (fun r r' => (r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ r.1.2.2.2 = r'.1.2.2.2 ∧ Rel r'.1.2.1 r'.1.2.2.2.opened r.1.2.2.1 r'.1.2.2.1 r.2 r'.2) ∧
      r' ∈ (law (host C C' f' x (B, M', S)) T').support) 1 0 (law (host C C' f x (B, M, S)) T) (law (host C C' f' x (B, M', S)) T') := by
  refine MoulinCores.Wire.Pads.coupled_and ?_ fun _ k => k
  rw [host.eq_def, host.eq_def, if_pos a, if_pos a]
  cases x with
  | hash z =>
    simp only [law, lawWith_map]
    refine Coupled.map ((MoulinCores.Wire.Pads.coupled_and (h.hash z g e) fun _ k => k).mono (fun r r' k => ?_) le_rfl le_rfl)
    exact ⟨(congrArg Prod.fst k.1.1 :), rfl, (congrArg Prod.snd k.1.1 :), (mem_hash k.2).symm ▸ k.1.2⟩
  | send j l J chals =>
    simp only [law, lawWith_map]
    exact Coupled.map ((h.send j l J chals g a fr e).mono (fun r r' k => ⟨k.1, rfl, rfl, k.2⟩) le_rfl le_rfl)
  | test j v π =>
    simp only [law, lawWith_map]
    refine Coupled.map ((MoulinCores.Wire.Pads.coupled_and (h.probed (reads_test (S := S) π) e) fun _ k => k).mono (fun r r' k => ?_) le_rfl le_rfl)
    exact ⟨(congrArg Prod.fst k.1.1 :), by rw [k.1.1], (congrArg Prod.snd k.1.1 :), (mem_test F g a k.2).1.symm ▸ k.1.2 _⟩
  | «show» j v i k =>
    simp only [law, lawWith_map]
    refine Coupled.map ((MoulinCores.Wire.Pads.coupled_and (h.probed (reads_probe _ _ S) e) fun _ k => k).mono (fun r r' k => ?_) le_rfl le_rfl)
    exact ⟨(congrArg Prod.fst k.1.1 :), rfl, (congrArg Prod.snd k.1.1 :), (mem_probe k.2).1.symm ▸ k.1.2 _⟩
theorem Steps.le {f f' : Sender R} {Rel} (F : Fine (R := R) C C') (h : Steps C C' f f' Rel) : Le C C' f f' := by
  intro D fair test rd
  suffices H : ∀ (D : Env R Prop) B S M M' T T', Fair C D B → Good C B S.opened → Rel B S.opened M M' T T' →
      mean (lawWith (under (ro Cell.law) (host C C' f)) D ((B, M, S), T)) (fun r => lazy Cell.law (test r.1 r.2.1.2.2) r.2.2 True) ≤
      mean (lawWith (under (ro Cell.law) (host C C' f')) D ((B, M', S), T')) fun r => lazy Cell.law (test r.1 r.2.1.2.2) r.2.2 True from
    H D _ _ _ _ _ _ fair .start h.start
  intro D
  induction D with
  | ret a => intro B S M M' T T' _ _ e; simp only [lawWith, mean_pure]; rw [MoulinCores.Wire.Locks.lazy_congr (rd a S) (h.agree e)]
  | draw l k ih => intro B S M M' T T' fr g e; simp only [lawWith, mean_bind]; exact mean_mono l fun b hb => ih b _ _ _ _ _ _ (fr b hb) g e
  | ask x k ih =>
    intro B S M M' T T' fr g e
    simp only [lawWith, mean_bind, under, mean_map]
    refine (h.step F g fr.1 fr.2.1 e _ _ (fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro ⟨⟨a, B₁, M₁, S₁⟩, K⟩ ⟨⟨a', B₂, M₂, S₂⟩, K'⟩ ⟨⟨rfl, rfl, rfl, q⟩, m⟩
    obtain ⟨s, b, g'⟩ := keeps F g fr.1 m
    have fa := fr.2.2 a s
    rw [← show B₁ = B.after C x a from b] at fa
    exact ih a _ _ _ _ _ _ fa g' q
/-- Senders that differ in reads that are dropped, and in the form of their draws. -/
theorem blur_le {f f' : Sender R} (F : Fine (R := R) C C') (h : ∀ B U M j l J chals, Good C B U → B.Allows C (.send j l J chals) →
    Blur Cell.law (sendC f j l J chals B M) (sendC f' j l J chals B M)) : Le C C' f f' := by
  intro D fair test _
  have one {x} {s : St R} (g : Good C s.1 s.2.2.opened) (a : s.1.Allows C x) : Blur Cell.law (host C C' f x s) (host C C' f' x s) := by
    rw [host.eq_def, host.eq_def, if_pos a, if_pos a]
    cases x with
    | send j l J chals => exact (h _ _ _ j l J chals g a).left _
    | _ => exact .refl _
  have H : ∀ (D : Env R Prop) (s : St R) T, Fair C D s.1 → Good C s.1 s.2.2.opened →
      lazy Cell.law (D.serve (host C C' f) s >>= fun r => test r.1 r.2.2.2) T = lazy Cell.law (D.serve (host C C' f') s >>= fun r => test r.1 r.2.2.2) T := by
    intro D
    induction D with
    | ret a => exact fun _ _ _ _ => rfl
    | draw l k ih =>
      intro s T fr g
      exact ext_mean fun φ => (mean_bind ..).trans ((mean_congr l fun b hb => congrArg (mean · φ) (ih b s T (fr b hb) g)).trans (mean_bind ..).symm)
    | ask x k ih =>
      intro s T fr g
      have e (u : Sender R) : (Prog.ask x k).serve (host C C' u) s >>= (fun r => test r.1 r.2.2.2) =
          host C C' u x s >>= fun r => (k r.1).serve (host C C' u) r.2 >>= fun r => test r.1 r.2.2.2 := bind_assoc ..
      rw [e, e, one g fr.1, Blur.lazy_seq, Blur.lazy_seq]
      refine ext_mean fun φ => ?_
      rw [mean_bind, mean_bind]
      refine mean_congr _ fun r hr => ?_
      obtain ⟨s', b, g'⟩ := keeps F g fr.1 hr
      rw [ih r.1.1 r.1.2 r.2 (b ▸ fr.2.2 _ s') g']
  have := congrArg (fun l => mean l ind) (H D ({}, {}, {}) (fun _ => none) fair .start)
  simp only [Blur.lazy_seq, mean_bind, mean_ind_true, mean_lawWith_serve] at this
  exact this.le
theorem Le.trans {f f' f'' : Sender R} (a : Le C C' f f') (b : Le C C' f' f'') : Le C C' f f'' := fun D h t r => (a D h t r).trans (b D h t r)

end LargeTables.Wire.Moves
