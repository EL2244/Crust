import NunatakCores.Proof.Detach.Record
/-! # On `E_k` nothing reads the masks of attempt `k`, nor the blocks and dither of a void one -/
noncomputable section
namespace NunatakCores
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Q k : ℕ} {s : Seen p} {x : Ask p} {V V' : Vault p}

/-- Keeps a draw, with its items as copies or as the originals. -/
def Vault.put (copies : Bool) (V : Vault p) (a : Name) (π : Plan p) (x : Draw p) : Vault p :=
  if copies then V.copy a x else V.plant a π x
/-- An entry that draws the cells first, and then the rest from `L`. -/
def lawEntry (copies : Bool) (L : Setting p → Option (Vec 6 ℕ) → PMF (Draw p)) : Entry p := fun σ a π V =>
  ((unif (Vec 6 Fq)).map p.cells).bind fun o => (L σ o).map fun x => (o, V.put copies a π x)
/-- Two draws agree up to their masks, or on the nonce if the entry is void. -/
def Alike (o : Option (Vec 6 ℕ)) (x x' : Draw p) : Prop := x.items.1 = x'.items.1 ∧ (o ≠ none → x.items = x'.items ∧ x.dither = x'.dither)

theorem Seen.note_static (r : x.Shows) {a : Name} (h : ∀ π R, x ≠ .enter a π R) :
    ((s.note x r).tries a).number = (s.tries a).number ∧ ((s.note x r).tries a).plan = (s.tries a).plan ∧
    ((s.note x r).tries a).own = (s.tries a).own := by
  cases x with
  | enter a' π R =>
    have : a ≠ a' := fun e => h π R (e ▸ rfl)
    simp [Seen.note, update_of_ne this]
  | settle a' msg ρ =>
    by_cases e : a = a'
    · subst e; simp [Seen.note]
    · simp [Seen.note, update_of_ne e]
  | _ => simp [Seen.note]

/-- A block of attempt `k`, which is void. -/
def Seen.Burnt (k : ℕ) (s : Seen p) (b : Block p) : Prop :=
  ∃ a, (s.tries a).number = some k ∧ (s.tries a).own = none ∧ s.hold (.block b) = .held a
theorem Seen.Burnt.not_takes {b : Block p} (h : s.Burnt k b) : ¬ s.Takes (.block b) := by
  obtain ⟨a, -, h1, h2⟩ := h
  rintro (t | ⟨a', t, t' | ⟨n, t'⟩⟩)
  · rw [h2] at t; cases t
  · rw [h2] at t; cases t; exact t' h1
  · cases t'
theorem Seen.Burnt.note (w : s.Wf Q) (h : s.Allows Q x) (r : x.Shows) {b : Block p} (l : s.Burnt k b) :
    (s.note x r).Whole k ∨ (s.note x r).Burnt k b := by
  have nt := l.not_takes
  obtain ⟨a, ha, h1, h2⟩ := l
  obtain ⟨e1, e2, e3, -⟩ := Seen.note_entered h r (a := a) (by simp [ha])
  by_cases e : x = .spoil a
  · subst e
    exact .inl ⟨a, ha, .inr fun y hy => if_pos hy⟩
  refine .inr ⟨a, e1.trans ha, e3.trans h1, .trans ?_ h2⟩
  cases x with
  | key | release | settle => rfl
  | nonce n v rest => exact if_neg nofun
  | block b' v => exact if_neg fun e : Item.block b = .block b' => by cases e; rw [h] at h2; cases h2
  | enter a π R => exact if_neg fun e => nt (h.2.2 _ e)
  | showNonce n => exact if_neg nofun
  | showBlock b' => exact if_neg fun e : Item.block b = .block b' => by cases e; exact nt h
  | spoil a' => exact if_neg fun e' => by have := (h.2 _ e').symm.trans h2; cases this; exact e rfl
  | low a' b' c =>
    refine if_neg fun e' : Item.block b = _ => ?_
    have := h.2.symm.trans (e' ▸ h2); cases this; exact (w.settled _ h.1).1 h1
  | resp a' c => exact if_neg nofun

/-- The two vaults agree on all that is read on `E_k`. -/
structure Near (k : ℕ) (s : Seen p) (V V' : Vault p) : Prop where
  nonces : V.nonces = V'.nonces
  cores : ∀ b, ¬ s.Burnt k b → V.cores b = V'.cores b
  other : ∀ a, (s.tries a).number ≠ some k → V.copies a = V'.copies a ∧ V.masks a = V'.masks a ∧ V.dithers a = V'.dithers a
  copied : ∀ a, V.copies a = none ↔ V'.copies a = none
  own : ∀ a, (s.tries a).own ≠ none → V.copies a = V'.copies a ∧ V.dithers a = V'.dithers a

theorem Near.note (w : s.Wf Q) (h : s.Allows Q x) (r : x.Shows) (hx : ∀ a π R, x ≠ .enter a π R) (n : Near k s V V') :
    (s.note x r).Whole k ∨ Near k (s.note x r) V V' := by
  by_cases d : (s.note x r).Whole k
  · exact .inl d
  refine .inr ⟨n.nonces, fun b hb => n.cores b fun l => ((l.note w h r).resolve_left d |> hb), fun a ha => n.other a ?_, n.copied,
    fun a ha => n.own a ?_⟩
  · rwa [← (Seen.note_static r (hx a)).1]
  · rwa [← (Seen.note_static r (hx a)).2.2]
/-- The items of an attempt agree if none of its blocks is burnt. -/
theorem Near.items (n : Near k s V V') {a : Name} (c : V.copies a = V'.copies a)
    (h : ∀ b, ¬ s.Burnt k ((s.tries a).plan.block b)) : (V.draw s a).items = (V'.draw s a).items := by
  simp only [Vault.draw, Vault.items, c, n.nonces, fun b => n.cores _ (h b)]
theorem not_burnt {b : Block p} {t : Hold} (e : s.hold (.block b) = t)
    (h : ∀ a', t = .held a' → (s.tries a').number = some k → (s.tries a').own ≠ none) : ¬ s.Burnt k b :=
  fun ⟨a', h0, h1, h2⟩ => h a' (e.symm.trans h2) h0 h1

theorem Near.enter (w : s.Wf Q) {a π R} (h : s.Allows Q (.enter a π R)) (o : Option (Vec 6 ℕ)) (n : Near k s V V') {U U' : Vault p}
    (hn : U.nonces = U'.nonces)
    (hc : ∀ b, V.cores b = V'.cores b → (s.count = k → o = none → b ≠ π.block b.2) → U.cores b = U'.cores b)
    (off : ∀ a', a' ≠ a → (U.copies a' = V.copies a' ∧ U.masks a' = V.masks a' ∧ U.dithers a' = V.dithers a') ∧
      U'.copies a' = V'.copies a' ∧ U'.masks a' = V'.masks a' ∧ U'.dithers a' = V'.dithers a')
    (h1 : s.count ≠ k → U.copies a = U'.copies a ∧ U.masks a = U'.masks a ∧ U.dithers a = U'.dithers a)
    (h2 : U.copies a = none ↔ U'.copies a = none) (h3 : o ≠ none → U.copies a = U'.copies a ∧ U.dithers a = U'.dithers a) :
    (s.note (.enter a π R) o).Whole k ∨ Near k (s.note (.enter a π R) o) U U' := by
  by_cases d : (s.note (.enter a π R) o).Whole k
  · exact .inl d
  have st (a') (e : a' ≠ a) := Seen.note_static (s := s) (x := .enter a π R) o (a := a') fun _ _ e' => e (by cases e'; rfl)
  refine .inr ⟨hn, fun b hb => hc b (n.cores b fun l => ((l.note w h o).resolve_left d |> hb)) fun e e' e'' => hb ?_,
    fun a' ha => ?_, fun a' => ?_, fun a' ha => ?_⟩
  · exact ⟨a, by simp [Seen.note, e], by simp [Seen.note, e'], if_pos (.inr ⟨b.2, congrArg _ e''⟩)⟩
  · by_cases e : a' = a
    · subst e; exact h1 fun e => ha (by simp [Seen.note, e])
    · obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := off a' e
      rw [e1, e2, e3, e4, e5, e6]; exact n.other a' (by rwa [← (st a' e).1])
  · by_cases e : a' = a
    · subst e; exact h2
    · rw [(off a' e).1.1, (off a' e).2.1]; exact n.copied a'
  · by_cases e : a' = a
    · subst e; exact h3 (by simpa [Seen.note] using ha)
    · obtain ⟨⟨e1, -, e3⟩, e4, -, e6⟩ := off a' e
      rw [e1, e3, e4, e6]; exact n.own a' (by rwa [← (st a' e).2.2])

/-- **Entries whose draws are alike give one chance on `E_k`.** -/
theorem value_near (g : Bytes → Out) (key : Key) (copies : Bool) {L L' : Setting p → Option (Vec 6 ℕ) → PMF (Draw p)}
    (hL : ∀ σ o, Coupled (Alike o) 1 0 (L σ o) (L' σ o)) {α : Type} (D : Caller p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value Q (direct g key (mix key.1.2 k (lawEntry copies L))) {} D (onLost k F) ≤
      value Q (direct g key (mix key.1.2 k (lawEntry copies L'))) {} D (onLost k F) := by
  refine value_le (Rel := Near k) (Doom := Seen.Whole k) (fun x s r _ h d => d.note h r) ?_
    ⟨rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => Iff.rfl, fun _ _ => ⟨rfl, rfl⟩⟩ D
    (fun r => mul_le_one' (one r) (ind_le_one _)) fun a s w d => by rw [onLost, ind_neg (d.not_lost w), mul_zero]
  intro x s V V' w h n d
  have still {x : Ask p} (h : s.Allows Q x) (hx : ∀ a π R, x ≠ .enter a π R) (r : x.Shows) :
      (s.note x r).Whole k ∨ r = r ∧ Near k (s.note x r) V V' := (n.note w h r hx).imp_right fun e => ⟨rfl, e⟩
  cases x with
  | key => exact .pure (still h nofun _)
  | nonce m v rest =>
    refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro y _ rfl
    exact (still h nofun _).imp_right fun e => ⟨rfl, by rw [e.2.nonces], e.2.cores, e.2.other, e.2.copied, e.2.own⟩
  | block b v =>
    refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro y _ rfl
    refine (still h nofun _).imp_right fun e => ⟨rfl, e.2.nonces, fun b' hb => ?_, e.2.other, e.2.copied, e.2.own⟩
    simp only [update_apply, e.2.cores b' hb]
  | enter a π R =>
    rw [direct_enter, direct_enter]
    have new : (s.tries a).number ≠ some k := by simp [h.1]
    simp only [mix]
    split_ifs with h1 h2
    · refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro y _ rfl
      exact (n.enter (U := V.copy a y) (U' := V'.copy a y) w h _ n.nonces (fun _ e _ => e) (fun a' e => by simp [Vault.copy, Vault.keep, e])
        (fun _ => by simp [Vault.copy, Vault.keep]) (by simp [Vault.copy]) fun _ => by simp [Vault.copy, Vault.keep]).imp_right
        fun e => ⟨rfl, e⟩
    · have := (Coupled.refl ((unif (Vec 6 Fq)).map p.cells)).bind (k₂ := 1) (ε₂ := 0)
        (f := fun o => (L (s.setting π R) o).map fun x => (o, V.put copies a π x))
        (f' := fun o => (L' (s.setting π R) o).map fun x => (o, V'.put copies a π x))
        (Rel₂ := fun r r' => (s.note (.enter a π R) r.1).Whole k ∨ r.1 = r'.1 ∧ Near k (s.note (.enter a π R) r.1) r.2 r'.2) ?_
      · rw [one_mul, add_zero] at this; exact this
      rintro o _ rfl
      refine .map ((hL _ o).mono (fun y y' e => ?_) le_rfl le_rfl)
      refine Or.imp_right (fun e => ⟨rfl, e⟩) ?_
      cases copies
      · refine n.enter w h _ (by simp [Vault.put, Vault.plant, n.nonces, e.1]) (fun b e1 e2 => ?_)
          (fun a' e => by simp [Vault.put, Vault.plant, Vault.keep, e]) (fun e => absurd h2 e) (n.copied a)
          fun ho => ⟨(n.other a new).1, by simp [Vault.put, Vault.plant, Vault.keep, (e.2 ho).2]⟩
        simp only [Vault.put, Vault.plant, Bool.false_eq_true, if_false]
        split_ifs with hb
        · rw [(e.2 fun ho => e2 h2 ho hb).1]
        · exact e1
      · exact n.enter w h _ n.nonces (fun _ e _ => e) (fun a' e => by simp [Vault.put, Vault.copy, Vault.keep, e])
          (fun e => absurd h2 e) (by simp [Vault.put, Vault.copy]) fun ho => by
            simp [Vault.put, Vault.copy, Vault.keep, (e.2 ho).1, (e.2 ho).2]
    · have : V.items π = V'.items π := by
        simp only [Vault.items, n.nonces, fun b => n.cores (π.block b) fun l => l.not_takes (h.2.2 _ (π.names_block b))]
      simp only [trueEntry, this]
      refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro y _ rfl
      exact (n.enter (U := V.keep a y) (U' := V'.keep a y) w h _ n.nonces (fun _ e _ => e) (fun a' e => by simp [Vault.keep, e])
        (fun _ => by simp [Vault.keep, (n.other a new).1]) (n.copied a) fun _ => by simp [Vault.keep, (n.other a new).1]).imp_right
        fun e => ⟨rfl, e⟩
  | showNonce m => rw [direct_showNonce, direct_showNonce, n.nonces]; exact .pure (still h nofun _)
  | showBlock b => rw [direct_showBlock, direct_showBlock, n.cores b fun l => l.not_takes h]; exact .pure (still h nofun _)
  | spoil a =>
    by_cases e : (s.tries a).number = some k
    · exact .pure (.inl ⟨a, e, .inr fun y hy => if_pos hy⟩)
    · rw [direct_spoil, direct_spoil, (n.other a e).2.2, n.items (n.other a e).1 fun b =>
        not_burnt (h.2 _ (Plan.names_block _ b)) fun a' e' => by cases e'; exact fun e' => absurd e' e]
      exact .pure (still h nofun _)
  | settle a msg ρ =>
    have i := n.items (n.own a h.1).1 fun b => not_burnt (h.2.2.1 _ (Plan.names_block _ b)) fun a' e' => by
      cases e'; exact fun _ => h.1
    have : (V.draw s a).top (s.tries a).setting ρ = (V'.draw s a).top (s.tries a).setting ρ := by
      unfold Draw.top; rw [i]; simp only [Vault.draw, (n.own a h.1).2]
    rw [direct_settle, direct_settle, this]
    exact .pure (still h nofun _)
  | low a b c =>
    have o := (w.settled a h.1).1
    rw [direct_low, direct_low]
    refine coupled_reply (opened_map (n.copied a) c _ (onSlot_low ?_ ..)) (still h nofun)
    have := n.cores _ (not_burnt h.2 fun a' e' => by cases e'; exact fun _ => o)
    simp only [Vault.draw, (n.own a o).1]
    cases V'.copies a
    exacts [this, rfl]
  | resp a c =>
    rw [direct_resp, direct_resp]
    refine coupled_reply (f := id) (f' := id) (opened_map (n.copied a) c _ ?_) (still h nofun)
    simp only [id, Draw.resp, Vault.draw, (n.own a (w.settled a h.1).1).1]
    cases V'.copies a
    · simp only [Option.getD_none, Vault.items, n.nonces]
    · rfl
  | release a =>
    obtain ⟨c, hc, all⟩ := id h
    have e : (s.tries a).number ≠ some k := fun e => d ⟨a, e, .inl ⟨c, hc, all⟩⟩
    have i := n.items (n.other a e).1 fun b => not_burnt (all _ (Plan.names_block _ b)) nofun
    have : V.draw s a = V'.draw s a := by
      have e' : ∀ U : Vault p, U.draw s a = ⟨(U.draw s a).items, U.masks a, U.dithers a⟩ := fun _ => rfl
      rw [e' V, e' V', i, (n.other a e).2.1, (n.other a e).2.2]
    rw [direct_release, direct_release, this]
    exact .pure (still h nofun _)
end NunatakCores
