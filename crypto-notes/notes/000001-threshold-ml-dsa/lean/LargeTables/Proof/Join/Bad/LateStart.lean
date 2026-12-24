import LargeTables.Proof.Join.Bad.LateTools

/-! # Calls of the engine on filled states: all but a pass -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

section Plain
variable (c : Cells F) (f : F.setting.Func) (d : F.Dg → Option (Items F))
theorem engine_draw (j) : engineM C C' X key (.inl (.draw j)) (fillF C' c f, d) =
    (fun r => (r.1, fillF C' c r.2.1, r.2.2)) <$> engineM C C' X key (.inl (.draw j)) (f, d) := by
  simp only [engineM, copyBy, engineL, user, onPrime, Functor.map_map]
  change _ <$> via _ (if j ∉ C ∧ f.ready then _ else _) = _
  split_ifs
  · simp only [via_map, via_sample, Functor.map_map]; rfl
  · rfl
theorem engine_result (j n) : engineM C C' X key (.inl (.result j n)) (fillF C' c f, d) =
    (fun r => (r.1, fillF C' c r.2.1, r.2.2)) <$> engineM C C' X key (.inl (.result j n)) (f, d) := by
  simp only [engineM, orderOf_fillF]
  change (match f.passed j n, (orderOf f j n).bind size? with | some g, some m => _ | _, _ => _) = _
  cases f.passed j n <;> cases (orderOf f j n).bind size? <;> first | rfl | (simp only [Functor.map_map]; rfl)
theorem engine_adv (z : F.setting.Adv) (hz : ∀ i n e a y, z ≠ .pass i n e a y) : engineM C C' X key (.inr z) (fillF C' c f, d) =
    (fun r => (r.1, fillF C' c r.2.1, r.2.2)) <$> engineM C C' X key (.inr z) (f, d) := by
  cases z with
  | pass => exact absurd rfl (hz _ _ _ _ _)
  | hash z => simp only [engineM, copyBy, engineL, adversary, onPrime, via_map, Functor.map_map]
  | chosen i n =>
    have e : (if i ∈ C' then (((f.joined i n).bind (fillF C' c f).records).bind (·.priv i)).getD 0 else 0) =
        if i ∈ C' then (((f.joined i n).bind f.records).bind (·.priv i)).getD 0 else 0 := by
      split_ifs with h
      · cases f.joined i n with
        | none => rfl
        | some rid => simp only [Option.bind_some, fillF_records]; cases f.records rid <;> simp [hide_mem _ _ _ h]
      · rfl
    exact congrArg (fun a => (pure (a, fillF C' c f, d) : O F (F.setting.Priv × _))) e
  | _ => rfl
end Plain

/-- The record that a start meets, and the end of a start. -/
def met (f : F.setting.Func) (x : F.setting.Name) (y : F.setting.Request) (rid : F.Dg) : F.setting.Record := (f.records rid).getD { x, prog := y.prog }
def begun (f : F.setting.Func) (j : p.Party) (x : F.setting.Name) (y : F.setting.Request) (a : F.setting.Priv) (rid : F.Dg) : Option (F.Dg × ℕ) × F.setting.Func :=
  if (met f x y rid).x = x ∧ (met f x y rid).priv j = none then (some (rid, f.salts.count j), joinedAt f j rid (met f x y rid) a)
  else (none, { f with salts := f.salts.spend j })
theorem engine_start (f : F.setting.Func) (d : F.Dg → Option (Items F)) (j x a) : engineM C C' X key (.inl (.start j x a)) (f, d) = match X.profile x with
    | none => pure (none, f, d)
    | some y => if f.salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j f.store (f.held j) ρ w).isSome then
        (fun rid => ((begun f j x y a rid).1, (begun f j x y a rid).2, d)) <$> onPrime (call (Hash.name x)) else pure (none, f, d) := by
  simp only [engineM, copyBy, engineL, user, onPrime]
  cases X.profile x with
  | none => rfl
  | some y =>
    simp only
    split_ifs
    · simp only [via_map, Functor.map_map]; rfl
    · rfl
section Begun
variable (c : Cells F) (f : F.setting.Func) (j : p.Party) (x : F.setting.Name) (y : F.setting.Request) (rid : F.Dg)
theorem met_fill : met (fillF C' c f) x y rid = hide C' c rid (met f x y rid) := by
  unfold met; rw [fillF_records]
  cases f.records rid with
  | some B => rfl
  | none =>
    simp only [Option.map_none, Option.getD_none, hide]; split_ifs
    · congr 1; funext i; simp
    · rfl
theorem joined_fill (c' : Cells F) (B : F.setting.Record) (a a' : F.setting.Priv) (off : ∀ k, k ≠ (rid, j) → c' k = c k) (none : B.priv j = none)
    (h : if Hides B ∧ j ∉ C' then conv (c' (rid, j)) = a else a' = a) :
    joinedAt (fillF C' c f) j rid (hide C' c rid B) a = fillF C' c' (joinedAt f j rid B a') := by
  unfold joinedAt fillF; congr 1; funext r
  by_cases e : r = rid
  · subst e
    simp only [update_self, Option.map_some, Option.some.injEq]
    change _ = hide C' c' r { B with priv := update B.priv j (some a') }
    by_cases hB : Hides B
    · have hB' : Hides { B with priv := update B.priv j (some a') } := hB
      simp only [hide, if_pos hB, if_pos hB']
      congr 1; funext i
      by_cases ei : i = j
      · subst ei; by_cases m : i ∈ C' <;> simp_all
      · simp only [update_of_ne ei, off (r, i) (by simp [ei])]
    · have hB' : ¬ Hides { B with priv := update B.priv j (some a') } := hB
      rw [hide_of_not _ _ _ hB, hide_of_not _ _ _ hB']; simp_all
  · simp only [update_of_ne e]
    change (f.records r).map (hide C' c r) = (f.records r).map (hide C' c' r)
    congr 1; funext B'; exact hide_congr _ _ _ _ fun i _ => (off (r, i) (by simp [e])).symm
theorem begun_plain (a) (h : ¬ ((met f x y rid).x = x ∧ (met f x y rid).priv j = none ∧ Hides (met f x y rid) ∧ j ∉ C')) :
    begun (fillF C' c f) j x y a rid = ((begun f j x y a rid).1, fillF C' c (begun f j x y a rid).2) := by
  simp only [begun, met_fill, hide_x]
  by_cases s : (met f x y rid).x = x ∧ (met f x y rid).priv j = none
  · rw [if_pos s, if_pos ⟨s.1, (hide_none ..).2 s.2⟩]
    exact Prod.ext rfl (joined_fill c f j rid c _ a a (fun _ _ => rfl) s.2 (by rw [if_neg fun k => h ⟨s.1, s.2, k⟩]))
  · rw [if_neg s, if_neg fun k => s ⟨k.1, (hide_none ..).1 k.2⟩]; rfl
theorem begun_hidden (w : Raw F) (h : (met f x y rid).x = x ∧ (met f x y rid).priv j = none ∧ Hides (met f x y rid) ∧ j ∉ C') :
    begun (fillF C' c f) j x y (conv w) rid = ((begun f j x y 0 rid).1, fillF C' (update c (rid, j) w) (begun f j x y 0 rid).2) := by
  simp only [begun, met_fill, hide_x]
  rw [if_pos ⟨h.1, (hide_none ..).2 h.2.1⟩, if_pos ⟨h.1, h.2.1⟩]
  exact Prod.ext rfl (joined_fill c f j rid _ _ _ 0 (fun _ k => update_of_ne k ..) h.2.1 (by rw [if_pos h.2.2, update_self]))
end Begun

theorem stable_start (j x) (s : Mid F) : Stable C' fun c => mid C C' N X ν key (.start j x) (fill C' c s) := by
  obtain ⟨H, f, d⟩ := s
  simp only [mid_start, fill, engine_start]
  cases (H.stage j).next x.1 with
  | none => exact .of_map (pure (none, H, f, d)) fun _ => rfl
  | some next =>
    cases X.profile (.inl x) with
    | none => exact Stable.after _ (Ψ := fun _ c => pure (none, H, fillF C' c f, d)) fun _ => .of_map (pure (none, H, f, d)) fun _ => rfl
    | some y =>
      by_cases ok : f.salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j f.store (f.held j) ρ w).isSome
      swap
      · have ok' (c) : ¬ ((fillF C' c f).salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j (fillF C' c f).store ((fillF C' c f).held j) ρ w).isSome) := ok
        simp only [if_neg (ok' _)]
        exact Stable.after _ (Ψ := fun _ c => pure (none, H, fillF C' c f, d)) fun _ => .of_map (pure (none, H, f, d)) fun _ => rfl
      have ok' (c) : (fillF C' c f).salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j (fillF C' c f).store ((fillF C' c f).held j) ρ w).isSome := ok
      simp only [if_pos (ok' _), Functor.map_map]
      let out (r : Option (F.Dg × ℕ) × F.setting.Func) : Option (F.Dg × ℕ) × Mid F :=
        (r.1, if r.1.isSome then { H.at j next with runs := put (G := F.setting) H.runs j (H.salts j) (some x.1) } else H, r.2, d)
      by_cases first : x.1 = .first
      · simp only [if_pos first]
        refine Stable.congr (Φ' := fun c => onPrime (call (Hash.name (G := F.setting) (.inl x))) >>= fun rid => sample (unif (Raw F)) >>= fun w =>
          pure (out (begun (fillF C' c f) j (.inl x) y (conv w) rid))) (Stable.after _ fun rid => ?_) fun c => ?_
        · by_cases h : (met f (.inl x) y rid).x = .inl x ∧ (met f (.inl x) y rid).priv j = none ∧ Hides (met f (.inl x) y rid) ∧ j ∉ C'
          · simp only [begun_hidden _ f j _ y rid _ h]
            exact Stable.of_update (rid, j) _ (out (begun f j (.inl x) y 0 rid)).2
          · simp only [begun_plain _ f j _ y rid _ h]
            exact Stable.after _ (Ψ := fun w c => pure (out (_, fillF C' c (begun f j (.inl x) y (conv w) rid).2)))
              fun w => .of_map (pure (out (begun f j (.inl x) y (conv w) rid))) fun _ => rfl
        · refine (Prog.Same.sample_map (unif (Raw F)) conv _).trans ?_
          simp only [map_eq_pure_bind]
          exact Prog.Same.sample_comm _ _ fun w rid => pure (out (begun (fillF C' c f) j (.inl x) y (conv w) rid))
      · simp only [if_neg first, pure_bind]
        refine .of_map ((fun rid => out (begun f j (.inl x) y 0 rid)) <$> onPrime (call (Hash.name (G := F.setting) (.inl x)))) fun c => ?_
        rw [Functor.map_map]; congr 1; funext rid
        rw [begun_plain c f j _ y rid 0 fun h => first (by obtain ⟨x', e⟩ := h.2.2.1.2; rw [h.1] at e; cases e; rfl)]
        rfl

end LargeTables.Run.Over.Bad
