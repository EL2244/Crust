import NunatakCores.Proof.Plan
/-! # How the record moves: what stays, the event `E_k`, and the record in which it can no longer occur -/
noncomputable section
namespace NunatakCores
open Classical Function Common Common.KeyOnly
variable {p : Profile} {Q k : ℕ} {s : Seen p} {x : Ask p}

theorem Plan.names_nonce (π : Plan p) : π.Names (.nonce π.nonce) := .inl rfl
theorem Plan.names_block (π : Plan p) (b : p.Slot) : π.Names (.block (π.block b)) := .inr ⟨b, rfl⟩
namespace Seen
@[simp] theorem mark_hold (P : Item p → Prop) (h : Hold) (y : Item p) : (s.mark P h).hold y = if P y then h else s.hold y := rfl
@[simp] theorem mark_tries (P : Item p → Prop) (h : Hold) : (s.mark P h).tries = s.tries := rfl
/-- An attempt that was entered keeps its number, plan and cells, and a challenge once it has one. -/
theorem note_entered (h : s.Allows Q x) (r : x.Shows) {a : Name} (ha : (s.tries a).number ≠ none) :
    ((s.note x r).tries a).number = (s.tries a).number ∧ ((s.note x r).tries a).plan = (s.tries a).plan ∧
    ((s.note x r).tries a).own = (s.tries a).own ∧ ((s.tries a).chal ≠ none → ((s.note x r).tries a).chal = (s.tries a).chal) := by
  cases x with
  | enter a' π R =>
    have : a ≠ a' := fun e => ha (e ▸ h.1)
    simp [note, update_of_ne this]
  | settle a' msg ρ =>
    by_cases e : a = a'
    · subst e; simp [note, h.2.1]
    · simp [note, update_of_ne e]
  | _ => simp [note]
/-- An item that was read or shown keeps its state. -/
theorem note_final (h : s.Allows Q x) (r : x.Shows) {y : Item p} (h0 : s.hold y ≠ .unborn) (h1 : s.hold y ≠ .free)
    (h2 : ∀ a, s.hold y ≠ .held a) : (s.note x r).hold y = s.hold y := by
  have takes (z) (t : s.Takes z) : y ≠ z := by
    rintro rfl
    rcases t with t | ⟨a, t, -⟩
    exacts [h1 t, h2 a t]
  cases x with
  | key | release | settle => rfl
  | nonce n v rest => exact if_neg fun e : y = .nonce n => h0 (e ▸ h)
  | block b v => exact if_neg fun e : y = .block b => h0 (e ▸ h)
  | enter a π R => exact if_neg fun e => takes y (h.2.2 y e) rfl
  | showNonce n => exact if_neg (takes _ h)
  | showBlock b => exact if_neg (takes _ h)
  | spoil a => exact if_neg fun e => h2 a (h.2 y e)
  | low a b c => exact if_neg fun e : y = _ => h2 a (e ▸ h.2)
  | resp a c => exact if_neg fun e : y = _ => h2 a (e ▸ h.2)
theorem count_le_note (r : x.Shows) : s.count ≤ (s.note x r).count := by
  cases x <;> simp [note, mark]

/-- `E_k` stays once it has occurred. -/
theorem Lost.note (w : s.Wf Q) (h : s.Allows Q x) (r : x.Shows) (l : s.Lost k) : (s.note x r).Lost k := by
  obtain ⟨a, y, ha, hy, h1, h2, h3⟩ := l
  have ne : (s.tries a).number ≠ none := by simp [ha]
  obtain ⟨e1, e2, -, e4⟩ := note_entered h r ne
  have born := (w.born a y ne hy).1
  have chal : ((s.note x r).tries a).chal = (s.tries a).chal := by
    cases x with
    | enter a' π R => simp [Seen.note, update_of_ne (show a ≠ a' from fun e => ne (e ▸ h.1))]
    | settle a' msg ρ => simp [Seen.note, update_of_ne (show a ≠ a' from fun e => h1 (by subst e; exact h.2.2.1 y hy))]
    | _ => rfl
  refine ⟨a, y, e1.trans ha, e2 ▸ hy, ?_⟩
  rw [chal]
  have keep (P : Item p → Prop) (t : Hold) (ht : P y → t ≠ .held a ∧ t ≠ .spoiled a ∧ ∀ c, t ≠ .read a c) :
      (s.mark P t).hold y ≠ .held a ∧ (s.mark P t).hold y ≠ .spoiled a ∧
        ∀ c, (s.tries a).chal = some c → (s.mark P t).hold y ≠ .read a c := by
    rw [mark_hold]
    split_ifs with e
    exacts [⟨(ht e).1, (ht e).2.1, fun c _ => (ht e).2.2 c⟩, ⟨h1, h2, h3⟩]
  cases x with
  | key | release | settle => exact ⟨h1, h2, h3⟩
  | nonce n v rest => exact keep (· = .nonce n) .free fun _ => by simp
  | block b v => exact keep (· = .block b) .free fun _ => by simp
  | enter a' π R => exact keep π.Names (.held a') fun _ => by simpa using fun e : a' = a => ne (e ▸ h.1)
  | showNonce n => exact keep _ _ fun _ => by simp
  | showBlock b => exact keep _ _ fun _ => by simp
  | spoil a' => exact keep _ _ fun e => by simpa using fun e' : a' = a => h1 (e' ▸ h.2 y e)
  | low a' b c => exact keep _ _ fun e => by simpa using fun e' : a' = a => h1 (e' ▸ e ▸ h.2)
  | resp a' c => exact keep _ _ fun e => by simpa using fun e' : a' = a => h1 (e' ▸ e ▸ h.2)

/-- Attempt `k` has read all its items under its true challenge, or a spoil has shown them with it. -/
def Whole (k : ℕ) (s : Seen p) : Prop := ∃ a, (s.tries a).number = some k ∧
  ((∃ c, (s.tries a).chal = some c ∧ s.All a (.read a c)) ∨ s.All a (.spoiled a))
theorem Whole.note (h : s.Allows Q x) (r : x.Shows) (l : s.Whole k) : (s.note x r).Whole k := by
  obtain ⟨a, ha, l⟩ := l
  obtain ⟨e1, e2, -, e4⟩ := note_entered h r (a := a) (by simp [ha])
  have all (t : Hold) (h0 : t ≠ .unborn) (h1 : t ≠ .free) (h2 : ∀ a, t ≠ .held a) (l : s.All a t) : (s.note x r).All a t := by
    intro y hy
    rw [e2] at hy
    rw [note_final h r (l y hy ▸ h0) (l y hy ▸ h1) (l y hy ▸ h2), l y hy]
  refine ⟨a, e1.trans ha, l.imp ?_ (all _ nofun nofun nofun)⟩
  rintro ⟨c, hc, l⟩
  exact ⟨c, (e4 (by simp [hc])).trans hc, all _ nofun nofun nofun l⟩
theorem Whole.not_lost (w : s.Wf Q) (l : s.Whole k) : ¬ s.Lost k := by
  rintro ⟨a', y, ha', hy, -, h2, h3⟩
  obtain ⟨a, ha, l⟩ := l
  cases w.unique a a' k ha ha'
  rcases l with ⟨c, hc, l⟩ | l
  exacts [h3 c hc (l y hy), h2 (l y hy)]
end Seen

/-- What an opening shows reads the block of its slot alone. -/
theorem onSlot_low {x x' : Draw p} {b : p.Slot} (e : x.items.2 b = x'.items.2 b) (s : Pair) (J : Vec 6 ℕ) (c : Chal) :
    onSlot b (x.low s J c) = onSlot b (x'.low s J c) := by
  funext i
  simp only [onSlot]
  split_ifs with h
  · simp only [Draw.low, Draw.point, Draw.xi', Pi.sub_apply, Pi.add_apply, h, e]
  · rfl
theorem opened_map {β γ : Type} [Fintype β] [Nonempty β] {V V' : Vault p} {a : Name} (e : V.copies a = none ↔ V'.copies a = none)
    (c : Chal) {v v' : β} (f : β → γ) (ev : f v = f v') : (V.opened s a c v).map f = (V'.opened s a c v').map f := by
  simp only [Vault.opened, ne_eq, e]
  split_ifs
  · rfl
  · exact (PMF.pure_map f v).trans (ev ▸ (PMF.pure_map f v').symm)
/-- Equal distributions of the reply, beside states that do not move. -/
theorem coupled_reply {β γ τ τ' : Type} {l l' : PMF β} {f f' : β → γ} (e : l.map f = l'.map f') {t : τ} {t' : τ'}
    {Rel : γ × τ → γ × τ' → Prop} (h : ∀ v, Rel (v, t) (v, t')) :
    Coupled Rel 1 0 (l.map fun v => (f v, t)) (l'.map fun v => (f' v, t')) := by
  have := (Coupled.of_eq e).mono (Rel' := fun v v' => Rel (v, t) (v', t')) (fun _ _ e => e ▸ h _) le_rfl le_rfl
  simpa only [PMF.map_comp, comp_def] using Coupled.map (f := (·, t)) (g := (·, t')) this
end NunatakCores
