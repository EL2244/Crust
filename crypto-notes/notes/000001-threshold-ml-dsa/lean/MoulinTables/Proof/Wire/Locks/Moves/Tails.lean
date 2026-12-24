import MoulinTables.Proof.Wire.Locks.Moves.Close

/-! # Locks and streams of a message, on both boards -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds coupled_right)
open scoped ENNReal

section General
variable {Q α β σ τ : Type} {A : Q → Type}
theorem run_only {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)} {P : Q → Prop} {T : σ → τ → Prop}
    (H : ∀ x, P x → ∀ s t, T s t → Coupled (fun r r' => r.1 = r'.1 ∧ T r.2 r'.2) 1 0 (h x s) (h' x t)) {D : Prog Q A α} (o : Only P D) {s t} (hs : T s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ T r.2 r'.2) 1 0 (lawWith h D s) (lawWith h' D t) := by
  induction D generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact coupled_binds l fun b hb => ih b (o b hb) hs
  | ask x k ih => exact coupled_seq (H x o.1 s t hs) fun r r' e => e.1 ▸ ih r.1 (o.2 _) e.2
theorem only_then {P : Q → Prop} {c : Prog Q A α} {f : α → Prog Q A β} (h : Only P c) (h' : ∀ a, Only P (f a)) : Only P (c >>= f) := by
  induction c with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_all {P : Q → Prop} {n : ℕ} {c : Fin n → Prog Q A α} (h : ∀ i, Only P (c i)) : Only P (each n c) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_then (h 0) fun _ => only_then (ih fun i => h i.succ) fun _ => trivial
theorem mean_three {W X Y : Type} [Fintype W] [AddGroup W] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (e : X × Y ≃ X × Y) (c : W)
    {φ : W → Y → ℝ≥0∞} {ψ : X → W → Y → ℝ≥0∞} (h : ∀ l r b, φ l b ≤ ψ (e (r, b)).1 (c + l) (e (r, b)).2) :
    mean (unif W) (fun l => mean (unif Y) (φ l)) ≤ mean (unif X) fun y => mean (unif W) fun w => mean (unif Y) (ψ y w) := by
  rw [mean_comm (unif X), ← mean_unif_equiv (Equiv.addLeft c) fun w => mean (unif X) fun y => mean (unif Y) (ψ y w)]
  refine mean_mono _ fun l _ => ?_
  have := (mean_unif_equiv e fun x => ψ x.1 (c + l) x.2).trans (mean_unif_prod _)
  refine le_of_le_of_eq ?_ this
  rw [mean_unif_prod]
  exact le_mean _ fun r _ => mean_mono _ fun b _ => h l r b
end General

variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B B' : Board R} {K K' : Cells R}
  {I I₂ : View p → Option (Inner R)} {S : Side R} {v : View p} {s : Secrets R} {j : p.Party} {J : Job R}
def padEnd (C : Finset p.Party) (J : Job R) (M : Notes R) (j : p.Party) (l : Label p) (m : l.Msg R) (z : Fin 16 → Vec 5 Fq)
    (b : l.Msg R × (Fin 16 → Vec 5 Fq)) : Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  opening C J (padNotes M j l m) l
  pure ((m + b.1, z + b.2), padNotes M j l m)
def lockEnd (C C' : Finset p.Party) (J : Job R) (M : Notes R) (j : p.Party) (l : Label p) (m : l.Msg R) (z : Fin 16 → Vec 5 Fq)
    (b : l.Msg R × (Fin 16 → Vec 5 Fq)) : Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let M ← closing C C' J (noted M j l m z) l
  pure ((if ∃ v, l = .step v ∧ Apart C' v.list.signers j then m else m + b.1, z + b.2), M)
/-- All that follows the terms `m` on the board with pads gone. -/
def padTail (C C' : Finset p.Party) (J : Job R) (M : Notes R) (s : Secrets R) (j : p.Party) (l : Label p) (m : l.Msg R) :
    Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let z ← lockedO C' J.setting J.values s j l; let b ← streamsO C' J.setting s j l
  padEnd C J M j l m z b
theorem tail_eq (M : Notes R) (l : Label p) (m : l.Msg R) : tail C C' J M s j l m = (do
    let w ← sample (unif (Fin 16 → Vec 5 Fq)); let z ← lockedOr C' J.setting s j w l; let b ← streamsO C' J.setting s j l
    lockEnd C C' J M j l m z b) := rfl
theorem opening_law {l : Label p} {m} : lawWith (host C') (opening C J (padNotes B.toNotes j l m) l) (S, K) =
    .pure ((), { S with opened := after C B S.opened j J l }, K) := by
  cases l with
  | step v =>
    simp only [opening, padNotes, update_self, after]
    split_ifs
    · erw [lawWith_call, host_open]
    · rfl
  | _ => rfl
/-- New cells at spots, one for each released position. -/
theorem own_fresh {W β : Type} [Fintype W] [Nonempty W] (y : Fin 16 → Spot p) (inj : Injective y) (put : ∀ i, W → (y i).Val R)
    (law : ∀ i, Cell.law R (.spot (y i)) = (unif W).map (put i)) (f : ∀ i, (y i).Val R → β) (d : β) (c : Fin 16 → Ops R β)
    (hc : ∀ i, c i = f i <$> op (.own (y i))) (h : ∀ i : Fin 16, Released v i → K (.spot (y i)) = none) :
    ∃ T : (Fin 16 → W) → Cells R, lawWith (host C') (each 16 fun i => if Released v i then c i else pure d) (S, K) =
      (unif (Fin 16 → W)).map (fun b => (fun i : Fin 16 => if Released v i then f i (put i (b i)) else d, S, T b)) ∧
      ∀ b, (∀ i : Fin 16, Released v i → T b (.spot (y i)) = some (put i (b i))) ∧ (∀ c, (∀ i : Fin 16, Released v i → .spot (y i) ≠ c) → T b c = K c) ∧
        Widens K (T b) := by
  choose T e₁ e₂ e₃ using fun b => folds_update (V := Cell.Val R) (fun i : Fin 16 => Released v i) (fun i => .spot (y i))
    (fun _ _ e => inj (Cell.spot.inj e)) put b S K
  refine ⟨T, ?_, fun b => ⟨e₂ b, e₃ b, fun c x hx => (e₃ b c fun i r e => by subst e; rw [h i r] at hx; cases hx).trans hx⟩⟩
  rw [each_new (unif W) c (fun i w => f i (put i w)) d _ (fun i w (s : St R) => (s.1, update s.2 (.spot (y i)) (some (put i w))))
    (fun i s => s.2 (.spot (y i)) = none) (fun i s _ n => ?_) (fun i k w s n e => ?_) _ h, ← unif_pi]
  · simp only [e₁]
  · rw [hc, lawWith_map]; erw [lawWith_call, host_own, ro_none _ n, law]
    simp only [PMF.map_comp]; rfl
  · exact (update_of_ne (fun c => n (inj (Cell.spot.inj c)).symm) ..).trans e
theorem locks_fresh (h : Tied C C' B B' S.opened K K' I) (a : B.Allows C (.send j (.step v) J)) (hj : j ∉ C') :
    ∃ T : (Fin 16 → Vec 5 Fq) → Cells R, lawWith (host C') (lockedO C' J.setting J.values s j (.step v)) (S, K) =
      (unif (Fin 16 → Vec 5 Fq)).map (fun b => (fun i : Fin 16 => if Released v i then J.setting.response C' v J.values i j + b i else 0, S, T b)) ∧
      ∀ b, (∀ i : Fin 16, Released v i → T b (.spot (.lock v i j)) = some (b i)) ∧
        (∀ c, (∀ i : Fin 16, Released v i → .spot (.lock v i j) ≠ c) → T b c = K c) ∧ Widens K (T b) := by
  obtain ⟨T, e, f⟩ := own_fresh (C' := C') (S := S) (K := K) (v := v) (W := Vec 5 Fq) (fun i => .lock v i j) (fun _ _ e => by cases e; rfl) (fun _ => id)
    (fun _ => (PMF.map_id _).symm) (fun i => (J.setting.response C' v J.values i j + ·)) 0 _ (fun _ => rfl) fun i r => by_contra fun n =>
      (h.reached _ n).elim a.2.1 fun o => not_complete a (h.inv.formed a).2 (h.inv.of_acc (.inr a) r o).1
  exact ⟨T, by simp only [lockedO, if_neg hj]; exact e, f⟩
theorem streams_fresh (hj : j ∉ C') (h : ∀ i : Fin 16, Released v i → K (.spot (.body v i j)) = none) :
    ∃ T : (Fin 16 → (p.Party → R.K) × Vec 5 Fq) → Cells R, lawWith (host C') (streamsO C' J.setting s j (.step v)) (S, K) =
      (unif (Fin 16 → (p.Party → R.K) × Vec 5 Fq)).map (fun b => ((((0, 0, 0, fun (i : Fin 16) k =>
        if Released v i ∧ k ∈ v.list.signers then (b i).1 k else 0) : Terms R), fun i : Fin 16 => if Released v i then (b i).2 else 0), S, T b)) ∧
      ∀ b, (∀ i : Fin 16, Released v i → T b (.spot (.body v i j)) = some (b i)) ∧
        (∀ c, (∀ i : Fin 16, Released v i → .spot (.body v i j) ≠ c) → T b c = K c) ∧ Widens K (T b) := by
  obtain ⟨T, e, f⟩ := own_fresh (C' := C') (S := S) (fun i => .body v i j) (fun _ _ e => by cases e; rfl) (fun _ => id) (fun _ => (PMF.map_id _).symm)
    (fun _ => id) 0 (fun i => if j ∈ C' then op (.hash (.body v i j (J.setting.chain C' v s i j))) else op (.own (.body v i j)))
    (fun _ => by rw [if_neg hj, id_map]) h
  refine ⟨T, ?_, f⟩
  rw [streamsO, lawWith_map]; erw [e]; rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun b => Prod.ext (Prod.ext ?_ (funext fun i => ?_)) rfl)
  · simp only [comp_def, Label.gather, Pi.zero_apply, ite_self]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun k => ?_)))
    by_cases r : Released v i <;> simp [r]
  · by_cases r : Released v i <;> simp [r]
theorem only_locked (hj : j ∈ C') (σ : Setting R) (o : Values R) :
    Only (fun x => ∃ z, x = .hash z ∧ owner z ∈ C') (lockedO C' σ o s j (.step v)) := by
  rw [lockedO]
  refine only_all fun i => ?_
  rw [if_pos hj]; split_ifs; exacts [⟨⟨_, rfl, hj⟩, fun _ => trivial⟩, trivial]
theorem only_streams (hj : j ∈ C') (σ : Setting R) : Only (fun x => ∃ z, x = .hash z ∧ owner z ∈ C') (streamsO C' σ s j (.step v)) := by
  rw [streamsO, map_eq_pure_bind]
  refine only_then (only_all fun i => ?_) fun _ => trivial
  rw [if_pos hj]; split_ifs; exacts [⟨⟨_, rfl, hj⟩, fun _ => trivial⟩, trivial]
theorem only_own (hj : j ∉ C') (σ : Setting R) : Only (fun x => ∃ i, x = .own (.body v i j)) (streamsO C' σ s j (.step v)) := by
  rw [streamsO, map_eq_pure_bind]
  refine only_then (only_all fun i => ?_) fun _ => trivial
  rw [if_neg hj]; split_ifs; exacts [⟨⟨_, rfl⟩, fun _ => trivial⟩, trivial]
/-- The result of a message on both boards. -/
def Ends (C C' : Finset p.Party) (B B' : Board R) (j : p.Party) (l : Label p) (J : Job R) (I : View p → Option (Inner R))
    (r r' : ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) × St R) : Prop :=
  r.1.1 = r'.1.1 ∧ r.2.1 = r'.2.1 ∧ Tied C C' (B.note r.1.2 j l J) (B'.note r'.1.2 j l J) r.2.1.opened r.2.2 r'.2.2 I

theorem lockedOr_mem (F : Fine (R := R) C C' ε) (hj : j ∈ C') (w) : lockedOr C' J.setting s j w (.step v) = lockedO C' J.setting J.values s j (.step v) := by
  have e (i : ℕ) := Sums.response_mem F.rings hj J.setting v {} J.values i
  simp only [lockedOr, if_pos hj, lockedO, e]
theorem Tied.ends (F : Fine (R := R) C C' ε) (h : Tied C C' B B' S.opened K K' I) (a : B.Allows C (.send j (.step v) J)) (hs : Has K v s)
    (na : ¬ Apart C' v.list.signers j) (m : Terms R) (hI : ∀ v', v' ≠ v → I₂ v' = I v')
    (hI' : ¬ v.list.signers \ C ⊆ insert j (B.who (.step v)) → I₂ v = I v)
    (sum : v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∀ (i : Fin 16) k, Released v i → k ∈ v.list.signers →
      bodyOf (J.total C C' s (.step v) - theirs C C' J s v - ∑ l ∈ v.list.signers \ C, update (B.sent (.step v)) j m l) i k = 0) 
  {S₂ : Side R} {K₂ K₂' : Cells R} (o : S₂.opened = S.opened) (z : Fin 16 → Vec 5 Fq) (b : Terms R × (Fin 16 → Vec 5 Fq))
    (pl : ∀ c, c.Plain → K₂ c = K₂' c) (g : Widens K K₂) (g' : Widens K' K₂')
    (off : ∀ y, (∀ i, y ≠ .body v i j ∧ y ≠ .lock v i j) → K₂ (.spot y) = K (.spot y) ∧ K₂' (.spot y) = K' (.spot y))
    (sb : ∀ i : Fin 16, K₂ (.spot (.body v i j)) = K₂' (.spot (.body v i j)))
    (sl : ∀ i : Fin 16, ¬ (j ∉ C' ∧ Released v i) → K₂ (.spot (.lock v i j)) = K₂' (.spot (.lock v i j)))
    (hl : j ∉ C' → ∀ i : Fin 16, Released v i → K₂ (.spot (.lock v i j)) = some (z i - J.setting.response C' v J.values i j)) :
    Coupled (Ends C C' B B' j (.step v) J I₂) 1 0
      (lawWith (host C') (padEnd C J B.toNotes j (.step v) m z b) (S₂, K₂))
      (lawWith (host C') (lockEnd C C' J (J.notes C B'.toNotes (.step v)) j (.step v) m z b) (S₂, K₂')) := by
  obtain ⟨N, e, r⟩ := Tied.close (S := S₂) (m := m) (m' := m) (z := z) (I₂ := I₂) F (o ▸ h) a (hs.mono fun c _ => g c) pl g g' off (fun i _ => sb i) sl
    (fun _ => rfl) ⟨_, rfl⟩ hl (fun c => absurd c na) hI (fun n o ap => by
      have ne : o ≠ j := fun e => na (e ▸ ap)
      rw [hI' n, update_of_ne ne]
      exact ⟨fun w => (h.inner v o ap).1 fun c => w (mem_insert_of_mem c), fun w => (h.inner v o ap).2 ((mem_insert.1 w).resolve_left ne)
        fun c => n (c.trans (subset_insert _ _))⟩) sum
  rw [padEnd, lockEnd, lawWith_seq, lawWith_seq, e, opening_law, PMF.pure_bind, PMF.pure_bind, if_neg fun ⟨_, e, c⟩ => na (by cases e; exact c)]
  exact Coupled.pure ⟨rfl, rfl, r⟩
/-- A sender that is not the keeper apart. -/
theorem Tied.tails (F : Fine (R := R) C C' ε) (h : Tied C C' B B' S.opened K K' I) (a : B.Allows C (.send j (.step v) J)) (hs : Has K v s)
    (na : ¬ Apart C' v.list.signers j) (m : Terms R) (hI : ∀ v', v' ≠ v → I₂ v' = I v')
    (hI' : ¬ v.list.signers \ C ⊆ insert j (B.who (.step v)) → I₂ v = I v)
    (sum : v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∀ (i : Fin 16) k, Released v i → k ∈ v.list.signers →
      bodyOf (J.total C C' s (.step v) - theirs C C' J s v - ∑ l ∈ v.list.signers \ C, update (B.sent (.step v)) j m l) i k = 0) :
    Coupled (Ends C C' B B' j (.step v) J I₂) 1 0 (lawWith (host C') (padTail C C' J B.toNotes s j (.step v) m) (S, K))
      (lawWith (host C') (tail C C' J (J.notes C B'.toNotes (.step v)) s j (.step v) m) (S, K')) := by
  have fin := @Tied.ends p R C C' ε B B' K K' I I₂ S v s j J F h a hs na m hI hI' sum
  have old (y : Spot p) (hy : ∃ i, y = .body v i j ∨ y = .lock v i j) : K (.spot y) = K' (.spot y) :=
    h.spots y fun c => by obtain ⟨i, rfl | rfl⟩ := hy <;> exact a.2.1 c.2.1
  rw [padTail, tail_eq, lawWith_sample_seq]
  by_cases hj : j ∈ C'
  · have side {α : Type} {D : Ops R α} (o : Only (fun x => ∃ z, x = .hash z ∧ owner z ∈ C') D) {S₁ : Side R} (e : S₁.opened = S.opened) :=
      run_only (h := host C') (h' := host C') (T := fun s t => s.1 = t.1 ∧ s.1.opened = S.opened ∧ s.2 = K ∧ t.2 = K') (by
        rintro _ ⟨z, rfl, hz⟩ ⟨S₁, _⟩ ⟨_, _⟩ ⟨rfl, o, rfl, rfl⟩
        rw [host_apart hz, host_apart hz]; exact coupled_maps _ fun _ _ => ⟨rfl, rfl, o, rfl, rfl⟩) o (s := (S₁, K)) (t := (S₁, K')) ⟨rfl, e, rfl, rfl⟩
    refine coupled_right _ fun w _ => ?_
    rw [lockedOr_mem F hj, lawWith_seq, lawWith_seq]
    refine coupled_seq (side (only_locked hj _ _) rfl) ?_
    rintro ⟨z, S₁, K₁⟩ ⟨_, _, K₁'⟩ ⟨rfl, rfl, o, e₁, e₂⟩
    dsimp only at o e₁ e₂ ⊢
    rw [e₁, e₂]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (side (only_streams hj _) o) ?_
    rintro ⟨b, S₂, K₂⟩ ⟨_, _, K₂'⟩ ⟨rfl, rfl, o, e₁, e₂⟩
    dsimp only at o e₁ e₂ ⊢
    rw [e₁, e₂]
    have := fin o z b h.plain (fun _ _ e => e) (fun _ _ e => e) (fun _ _ => ⟨rfl, rfl⟩) (fun i => old _ ⟨i, .inl rfl⟩) (fun i _ => old _ ⟨i, .inr rfl⟩)
      fun n => absurd hj n
    exact this
  obtain ⟨T, e, hT⟩ := locks_fresh (s := s) h a hj
  rw [lawWith_seq, e, PMF.bind_map]
  refine coupled_seq (MoulinCores.coupled_unif (Equiv.addLeft fun i : Fin 16 => J.setting.response C' v J.values i j)) ?_
  rintro l _ rfl
  obtain ⟨t₁, t₂, t₃⟩ := hT l
  simp only [comp_def, lockedOr, if_neg hj, pure_bind]
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (run_only (P := fun x => ∃ i, x = .own (.body v i j)) (T := fun s t => s.1 = S ∧ t.1 = S ∧ (∀ i, s.2 (.spot (.body v i j)) =
    t.2 (.spot (.body v i j))) ∧ Widens (T l) s.2 ∧ Widens K' t.2 ∧ ∀ c, (∀ i, c ≠ .spot (.body v i j)) → s.2 c = T l c ∧ t.2 c = K' c) ?_
    (only_own hj _) ⟨rfl, rfl, fun i => (t₂ _ (by simp)).trans (old _ ⟨i, .inl rfl⟩), fun _ _ => id,
      fun _ _ => id, fun _ _ => ⟨rfl, rfl⟩⟩) ?_
  · rintro _ ⟨i, rfl⟩ ⟨_, K₁⟩ ⟨_, K₁'⟩ ⟨rfl, rfl, x₁, x₂, x₃, x₄⟩
    rw [host_own, host_own, ← rd_cell, ← rd_cell]
    refine Coupled.map ((reads_agree (B := fun c => ∃ i, c = .spot (.body v i j)) (p := cell (.spot (.body v i j))) ⟨⟨i, rfl⟩, fun _ => trivial⟩
      fun c ⟨i, e⟩ => e ▸ x₁ i).mono (fun r r' ⟨y₁, y₂, y₃, y₄, y₅⟩ => ⟨y₁, rfl, rfl, fun i => y₂ _ ⟨i, rfl⟩,
        fun c x hx => grows _ _ r y₄ c x (x₂ c x hx), fun c x hx => grows _ _ r' y₅ c x (x₃ c x hx), fun c n => ?_⟩) le_rfl le_rfl)
    have := y₃ c fun ⟨i, e⟩ => n i e
    exact ⟨this.1.trans (x₄ c n).1, this.2.trans (x₄ c n).2⟩
  rintro ⟨b, S₂, K₂⟩ ⟨_, S₂', K₂'⟩ ⟨rfl, e₁, e₂, x₁, x₂, x₃, x₄⟩
  dsimp only at e₁ e₂ x₁ x₂ x₃ x₄ ⊢
  rw [e₁, e₂]
  refine fin rfl _ b (fun c hc => ?_) (fun c x hx => x₂ c x (t₃ c x hx)) x₃ (fun y n => ?_) x₁ (fun i n => ?_) fun _ i r => ?_
  · have := x₄ c fun i e => by subst e; exact hc
    exact this.1.trans ((t₂ c fun i _ e => by subst e; exact hc).trans ((h.plain c hc).trans this.2.symm))
  · have := x₄ (.spot y) fun i e => (n i).1 (Cell.spot.inj e)
    exact ⟨this.1.trans (t₂ _ fun i _ e => (n i).2 (Cell.spot.inj e).symm), this.2⟩
  · have := x₄ (.spot (.lock v i j)) (by simp)
    exact this.1.trans ((t₂ _ fun k r e => n ⟨hj, by cases e; exact r⟩).trans ((old _ ⟨i, .inr rfl⟩).trans this.2.symm))
  · rw [x₂ _ _ (t₁ i r), if_pos r]; simp

end MoulinTables.Wire.Locks
