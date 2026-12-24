import Ml87.ShortLived.Proof.ManyEndShift
-- A copy of `ShortLived.Proof.ManyEndPre` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The end of the bound for many signers, part 2: what each signer draws when it is made, drawn at the start -/
noncomputable section
namespace ShortLived.Many.EndProof
open Common Common.KeyOnly ShortLived ShortLived.Many ShortLived.Many.Plan Classical Finset Function
open scoped ENNReal
variable {S : Signer} (a : Rho × Mat) (W : Widths) {α β : Type}

theorem leaves_mono' {Q' : Type} {R' : Q' → Type} {P P' : β → Prop} {p : Prog Q' R' β} (h : Leaves P p)
    (i : ∀ b, P b → P' b) : Leaves P' p := by
  induction p with
  | ret b => exact i b h
  | draw l k ih => exact fun c => ih c (h c)
  | ask x k ih => exact fun c => ih c (h c)
theorem along_refl {Q' σ : Type} {R' : Q' → Type} (q : Prog Q' R' (β × σ)) : Steps.Along Eq q q :=
  fun _ _ e => Prog.Same.right q fun r => e r.1 r.2 r.2 rfl
/-- Signer `i` is made by `f` from the value `v i`. -/
def makeFrom {U : ℕ} (f : β → Prg (Slot S × Vec 7 ℤ)) (v : Fin U → β) (i : ℕ) : Prg (Slot S × Vec 7 ℤ) :=
  if h : i < U then f (v ⟨i, h⟩) else realSlot S
/-- **Drawing ahead.** A value that each signer draws when it is made may be drawn at the start. -/
theorem make_ahead (U : ℕ) (𝒜 : Adversary S) (μ : PMF β) (f : β → Prg (Slot S × Vec 7 ℤ)) {make : ℕ → Prg (Slot S × Vec 7 ℤ)}
    (e : ∀ i, i < U → (make i).Same (sample μ >>= f)) (fin : (ℕ × Bytes × List Sig) × Desk S → Prg Prop) :
    (played S U 𝒜 a make >>= fin).Same
      (sample (each U fun _ => μ) >>= fun v => played S U 𝒜 a (makeFrom f v) >>= fin) := by
  refine Steps.ahead_same (Rel := Eq) (full := fun i (d : Desk S) => i.val < d.next) (fun _ => μ)
    (k₀ := simHost S U a make) (k := fun v => simHost S U a (makeFrom f v)) ?_ ?_ ?_
    (fun r s t h => h ▸ Prog.Same.refl _) (𝒜 a) rfl
  · rintro x d _ rfl
    by_cases hx : x.isNew = false
    · exact .inl ⟨simHost S U a make x d, fun K => host_congr a U _ _ x hx d, along_refl _⟩
    · cases x with
      | hash y => exact absurd rfl hx
      | signer i m => exact absurd rfl hx
      | new =>
        by_cases hU : d.next < U
        · refine .inr ⟨⟨d.next, hU⟩, fun b => f b >>= fun m => pure (some d.next, made d m), fun K => ?_,
            fun b => Steps.leaves_seq' _ fun m => ?_, ?_⟩
          · rw [host_new a U _ d hU, makeFrom, dif_pos hU]
          · show d.next < d.next + 1; omega
          · rw [host_new a U _ d hU]
            exact .of_same ((e _ hU).left _) (.of_eq (LawfulMonad.bind_assoc ..)) (along_refl _)
        · refine .inl ⟨pure (none, d), fun K => by rw [simHost, if_neg hU], ?_⟩
          rw [simHost, if_neg hU]; exact along_refl _
  · intro i K b x d hi
    by_cases hx : x.isNew = false
    · exact host_congr a U _ _ x hx d
    · cases x with
      | hash y => exact absurd rfl hx
      | signer j m => exact absurd rfl hx
      | new =>
        by_cases hU : d.next < U
        · rw [host_new a U _ d hU, host_new a U _ d hU, makeFrom, makeFrom, dif_pos hU, dif_pos hU]
          have : (⟨d.next, hU⟩ : Fin U) ≠ i := fun e => by rw [← e] at hi; exact lt_irrefl _ hi
          rw [update_of_ne this]
        · rw [simHost, simHost, if_neg hU, if_neg hU]
  · intro i K x d hi
    exact leaves_mono' (host_next a U _ x d) fun r hr => lt_of_lt_of_le hi hr.1
/-- An ideal signer with the shift `x.1` and the key vector `x.2`. -/
def keyed (x : Vec 7 ℤ × Vec 8 Fq) : Prg (Slot S × Vec 7 ℤ) := idealSlot S W (fun o => (x.2, x.2 - o)) x.1
/-- The desk without its shifts. -/
def unshift (d : Desk S) : Desk S := { d with shifts := fun _ => 0 }
/-- No step reads a shift. -/
theorem played_unshift (U : ℕ) (𝒜 : Adversary S) (v : Fin U → Vec 7 ℤ × Vec 8 Fq) :
    (fun r => (r.1, unshift r.2)) <$> played S U 𝒜 a (makeFrom (keyed W) v) =
      played S U 𝒜 a (makeFrom (fun k => keyed W (0, k)) fun i => (v i).2) := by
  refine serve_abs unshift (fun x d => ?_) (𝒜 a) .empty
  cases x with
  | hash y => simp only [simHost, Functor.map_map]; rfl
  | new =>
    by_cases hU : d.next < U
    · rw [host_new a U _ d hU, host_new a U _ (unshift d) hU, makeFrom, makeFrom, dif_pos hU,
        dif_pos (show (unshift d).next < U from hU)]
      simp only [unshift, keyed, idealSlot, _root_.map_bind, map_pure, LawfulMonad.bind_assoc,
        LawfulMonad.pure_bind, made, update_eq_self d.next fun _ => (0 : Vec 7 ℤ)]
    · rw [simHost, simHost, if_neg hU, if_neg (show ¬ (unshift d).next < U from hU)]; rfl
  | signer i m =>
    simp only [simHost, unshift]
    rcases d.slots i with _ | _ | _ <;> simp only [Functor.map_map]
end ShortLived.Many.EndProof
