import LargeTables.Proof.Join.Keeps.Turn.Served

/-! # A turn under any engine -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {σ : Type} {e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)} {wire : (z : Wire.Table F.rings) → O F z.Val} {π : σ → F.setting.Func}
  {ν : Shares → PMF Pair} {s : F.Home} {t : σ}
/-- The end of a turn is a move. -/
abbrev Turns (x : Move' F) : Prop := Lands (fun r => Moves C C' N X M k₀ (s, π t) (r.1.2, π r.2))
  (served (turn C C' N F.runPorts M.dealt M.matrix M.own (M.last (s, π t)) ν x s) e wire t)

theorem turns_share (he : ∀ c u, Lands (fun r => Did C C' N X M k₀ (.inl c) (π u) r.1 (π r.2)) (e (.inl c) u)) (y ring) :
    Turns (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) (e := e) (wire := wire) (π := π) (ν := ν) (s := s) (t := t) (.share y ring) := by
  unfold Turns turn
  dsimp only
  split
  · next key hk =>
    rw [sv_ite]
    refine .ite (fun h => ?_) fun _ => .same _
    rw [sv_bind]
    exact (stores_land π (fun ρ l y u => he (.store ρ l y) u) _ _ t).bind fun r hr => .share s (π t) key y ring _ hk h.1 h.2 hr
  · exact .same _
theorem turns_draw (he : ∀ c u, Lands (fun r => Did C C' N X M k₀ (.inl c) (π u) r.1 (π r.2)) (e (.inl c) u)) (j) :
    Turns (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) (e := e) (wire := wire) (π := π) (ν := ν) (s := s) (t := t) (.draw j) := by
  unfold Turns turn
  dsimp only
  rw [sv_map]
  erw [sv_port]
  refine .map ((he (.draw j) t).mono fun r h => ?_)
  obtain ⟨a, b⟩ | ⟨b, a, h₁, h₂, h⟩ := h
  · simp only [a, b]; exact .same _
  · simp only [a, h]; exact .draw s (π t) j b h₁ h₂
theorem turns_start (he : ∀ c u, Lands (fun r => Did C C' N X M k₀ (.inl c) (π u) r.1 (π r.2)) (e (.inl c) u)) (j x) :
    Turns (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) (e := e) (wire := wire) (π := π) (ν := ν) (s := s) (t := t) (.start j x) := by
  unfold Turns turn
  dsimp only
  split
  · next next hn =>
    rw [sv_ite]
    refine .ite (fun _ => .same _) fun hd => ?_
    have go (priv) (hp : if x.1 = .first then priv ∈ (M.own j).support else priv = 0) :
        Lands (fun r : (Option (F.Dg × ℕ) × F.Home) × σ => Moves C C' N X M k₀ (s, π t) (r.1.2, π r.2)) (served (do
          let b ← port (F.runPorts.start j x priv)
          pure (b, if b.isSome then { s.at j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) } else s)) e wire t) := by
      rw [sv_bind]
      erw [sv_port]
      refine (he (.start j (.inl x) priv) t).bind fun r h => ?_
      show Moves C C' N X M k₀ _ (_, π r.2)
      obtain ⟨a, b | b⟩ | ⟨y, rid, B, a, h₁, h₂, h₃, h₄, h₅, h₆, b⟩ := h
      · simp only [a, b]; exact .same _
      · simp only [a, b]; exact .spend s (π t) j
      · rw [b, if_pos a]; exact .start s (π t) j x next y rid priv B hn hd hp h₁ h₂ h₃ h₄ h₅ h₆
    rw [sv_ite]
    refine .ite (fun h => ?_) fun h => go 0 (by rw [if_neg h])
    exact fun priv hp => go priv (by rwa [if_pos h])
  · exact .same _
theorem turns_collect (he : ∀ c u, Lands (fun r => Did C C' N X M k₀ (.inl c) (π u) r.1 (π r.2)) (e (.inl c) u)) (j n)
    (res : ∀ o, s.runs j n = some o → size? o = none → Lands (fun r => ∀ a, r.1 = some a → a.2 = (π t).outs j a.1) (e (.inl (.result j n)) t)) :
    Turns (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) (e := e) (wire := wire) (π := π) (ν := ν) (s := s) (t := t) (.collect j n) := by
  unfold Turns turn
  dsimp only
  cases ho : s.runs j n with
  | none => exact .same _
  | some o =>
    simp only [Option.elim]
    rw [sv_bind]
    erw [sv_port]
    have res' : Lands (fun r => size? o = none → ∀ a, r.1 = some a → a.2 = (π t).outs j a.1) (e (.inl (.result j n)) t) := by
      by_cases h : size? o = none
      · exact (res o ho h).mono fun _ a _ => a
      · exact .all _ fun _ a => absurd a h
    refine ((he (.result j n) t).and res').bind fun r ⟨⟨h₁, h₂⟩, h₃⟩ => ?_
    rcases ha : r.1 with _ | a
    · show Moves C C' N X M k₀ _ (_, π r.2)
      rw [h₁]; exact .same _
    have same : Lands (fun r : (Option F.Sent × F.Home) × σ => Moves C C' N X M k₀ (s, π t) (r.1.2, π r.2)) (served (pure (none, s)) e wire r.2) := by
      show Moves C C' N X M k₀ _ (_, π r.2)
      rw [h₁]; exact .same _
    have coll (kid) (hs : s.stage j = .stored kid) : Lands (fun r : (Option F.Sent × F.Home) × σ => Moves C C' N X M k₀ (s, π t) (r.1.2, π r.2))
        (served (pure (none, collected C N s j n o a.1 a.2)) e wire r.2) := by
      show Moves C C' N X M k₀ _ (_, π r.2)
      rw [h₁]; exact .collect s (π t) j n _ a.1 kid a.2 ho hs (h₂ a ha).1
    rcases hs : s.stage j with _ | _ | _ | _ | ⟨l, o₁⟩ | _ | kid <;> rcases o with _ | _ | _ | ⟨g₁, o⟩ <;> first | exact same | exact coll _ hs | skip
    · refine (list_lands ..).mono fun r' h => ?_
      rw [h.1, h.2, h₁, h₃ rfl a ha]; exact .first s (π t) j n a.1 ho hs (h₂ a ha).1
    · dsimp only
      rw [sv_bind]
      refine (Calm.look _ r.2).bind fun c hc => (list_lands ..).mono fun r' h => ?_
      rw [h.1, h.2, hc, h₁, h₃ rfl a ha]; exact .second s (π t) j n a.1 g₁ o l o₁ c.1 ho hs (h₂ a ha).1
theorem turns_take (j a y) :
    Turns (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) (e := e) (wire := wire) (π := π) (ν := ν) (s := s) (t := t) (.take j a y) := by
  unfold Turns turn
  dsimp only
  split
  · next l o₁ o₂ own hs =>
    rw [sv_bind]
    refine (Calm.each (fun i => by split_ifs; exacts [.look _, .pure _]) t).bind fun r hr => ?_
    rw [hr]
    simp only [sv_ite]
    refine .ite (fun _ => .stop s (π t) j l o₁ o₂ own hs) fun h => ?_
    have ey : Entries.at y (.inl j) = own := by by_contra b; exact h (.inl b)
    refine .ite (fun h₁ => ?_) fun h₁ => .ite (fun h₂ => .ite (fun b => (list_lands ..).mono fun r' h => ?_) fun _ => .stop s (π t) j l o₁ o₂ own hs) fun h₂ =>
      .ite (fun h₃ => (list_lands ..).mono fun r' h => ?_) fun h₃ => .stores s (π t) j l o₁ o₂ own y hs h₁ h₂ h₃ ey
    · show Moves C C' N X M k₀ _ (s.at j _, π t)
      split_ifs with b
      · exact .stop s (π t) j l o₁ o₂ own hs
      · exact .opens s (π t) j l o₁ o₂ own y hs h₁ ey fun i e => b ⟨i, e⟩
    · rw [h.1, h.2]; exact .seeds s (π t) j l o₁ o₂ own y hs h₂ ey b
    · rw [h.1, h.2]; exact .images s (π t) j l o₁ o₂ own y hs h₃ ey
  · exact .same _
theorem turns (x : Move' F) (he : ∀ c u, Lands (fun r => Did C C' N X M k₀ (.inl c) (π u) r.1 (π r.2)) (e (.inl c) u))
    (he' : ∀ c, Lands (fun r => Did C C' N X M k₀ (.inr c) (π t) r.1 (π r.2)) (e (.inr c) t))
    (hk : x = .key → ∀ key, M.dealt = some key → k₀ = shownKey key)
    (res : ∀ j n o, s.runs j n = some o → size? o = none → Lands (fun r => ∀ a, r.1 = some a → a.2 = (π t).outs j a.1) (e (.inl (.result j n)) t)) :
    Turns (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) (e := e) (wire := wire) (π := π) (ν := ν) (s := s) (t := t) x := by
  cases x with
  | key =>
    unfold Turns turn
    show Moves C C' N X M k₀ _ (_, π t)
    cases hd : M.dealt with
    | none => exact .same _
    | some key => have := Moves.key (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) s (π t) (by simp [hd]); rw [hk rfl key hd] at this ⊢; exact this
  | share y r => exact turns_share he y r
  | draw j => exact turns_draw he j
  | start j x => exact turns_start he j x
  | collect j n => exact turns_collect he j n (res j n)
  | take j a y => exact turns_take j a y
  | weights g =>
    unfold Turns turn
    dsimp only
    rw [sv_map]
    exact .map ((Calm.look _ t).mono fun r h => h ▸ .same _)
  | matrix => exact .same _
  | move x =>
    have other : Lands (fun r => Moves C C' N X M k₀ (s, π t) (r.1.2, π r.2))
        (served ((fun r => (r.1, { s with desk := r.2 })) <$> s.desk.move C N hashed ν x) e wire t) := by
      rw [sv_map]
      refine .map (((Calm.move _ ν x).lands (move_keeps C N hashed ν s.desk x) t).mono fun r h => ?_)
      rw [h.2]; exact .desk s (π t) _ h.1.1 h.1.2
    rcases x with _ | _ | _ | _ | x <;> try exact other
    cases x <;> try exact other
    exact fun b _ => .desk s (π t) _ rfl rfl
  | engine z =>
    unfold Turns turn
    dsimp only
    rw [sv_map]
    erw [sv_port]
    exact .map ((he' z).mono fun r h => h s)

end LargeTables.Run.Over
