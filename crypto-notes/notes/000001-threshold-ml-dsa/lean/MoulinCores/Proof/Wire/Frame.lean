import MoulinCores.Proof.Wire.Matches
import MoulinCores.Proof.Wire.Goes

/-! # Steps that touch no attempt, and the steps inside a batch of attempts -/
noncomputable section
namespace MoulinCores.Wire.Outer
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {N : Counts} {key : Key} {W : Desk R} {V V' : Vault p}
  {y : Name → p.Party → Vec 5 Fq} {B : Book p}

variable (C N) in
/-- A step from one desk to another. -/
def Moves (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (W' : Desk R) (V' : Vault p) (y' : Name → p.Party → Vec 5 Fq)
    (round : Option Name) (sends : Option (p.Party × Label)) : Prop :=
  Kept C N W' V' y' ∧ Still W V y W' V' y' ∧ Change W.book W'.book round sends

theorem sent_congr {B B' : Book p} (e₁ : B'.tops = B.tops) (e₂ : B'.opens = B.opens) (e₃ : B'.releases = B.releases) (j l) :
    Sent B' j l ↔ Sent B j l := by cases l <;> simp only [Sent, e₁, e₂, e₃]
theorem tries_of {B B' : Book p} (req : ∀ n r, B.At n r → B'.At n r) {a r} (h : B.Tries a r) : B'.Tries a r := ⟨req _ _ h.1, h.2⟩
theorem Kept.started (k : Kept C N W V y) {a} (h : a ∈ W.book.rounded) : a ∈ W.book.started := let ⟨_, i⟩ := k.inv; i.linked.rounded h

theorem Kept.frame (k : Kept C N W V y) (i : ∃ s, Inv C B s) {nm : Option ℕ → Option (ℕ → R.Holds)}
    (hn : ∀ n, W.named n ≠ none → nm n = W.named n) (hk : B.key ≠ none → B.keyed)
    (ha : ∀ j n, B.status j n ≠ .idle → B.key ≠ none) (hp : ∀ j n, B.status j n = .passed → nm (some n) ≠ none ∧ nm none ≠ none)
    (req : ∀ n r, W.book.At n r → B.At n r) (made : W.book.made ⊆ B.made)
    (nonces : ∀ n, .nonce n ∈ W.book.made → V'.nonces n = V.nonces n) (kits : ∀ κ, .kit κ ∈ W.book.made → V'.kits κ = V.kits κ)
    (eV : V'.tries = V.tries := by rfl) (e₁ : B.tops = W.book.tops := by rfl) (e₂ : B.opens = W.book.opens := by rfl)
    (e₃ : B.releases = W.book.releases := by rfl) (e₄ : B.started = W.book.started := by rfl) (e₅ : B.entered = W.book.entered := by rfl)
    (e₆ : B.rounded = W.book.rounded := by rfl) (e₇ : B.agreed = W.book.agreed := by rfl) (e₈ : B.asked = W.book.asked := by rfl)
    (e₉ : B.tests = W.book.tests := by rfl) : Moves C N W V y { W with book := B, named := nm } V' y none none := by
  refine ⟨⟨i, hk, ha, hp, fun a j v e => k.marks a j v (e₃ ▸ e), fun a j v e => made (k.kits a j v (e₂ ▸ e)),
    fun a j e => (k.topped a j (e₁ ▸ e)).imp fun _ => tries_of req, fun a e => ?_, fun a e => ?_, fun a j e => k.unused a j (e₅ ▸ e),
    fun a e r x => ?_, ?_, ?_⟩, ⟨req, hn, fun _ _ _ => rfl, fun a _ => ⟨by rw [eV], rfl, rfl⟩, nonces, kits⟩,
    ⟨fun a => by simp [e₆], nofun, fun j l => by simp [sent_congr e₁ e₂ e₃], nofun⟩⟩
  · show B.entered a = ∅; rw [e₅]; exact k.fresh a (e₄ ▸ e)
  · obtain ⟨r, x, z⟩ := k.plans a (e₄ ▸ e)
    exact ⟨r, tries_of req x, by show _ ∧ _ ∧ _ = B.entered a ∧ _ = ∑ j ∈ B.entered a, _; rw [eV, e₅]; exact z⟩
  · have e' : a ∈ W.book.rounded := e₆ ▸ e
    obtain ⟨r', x', -⟩ := k.plans a (k.started e')
    obtain rfl := Book.At.unique (B := B) x (req _ _ x'.1)
    show B.entered a = _; rw [e₅]; exact k.full a e' r x'.1
  · show (∀ a, a ∈ W.tested ↔ ∃ j, B.releases a j ≠ none) ∧ _; rw [e₃]; exact k.tested
  · show (∀ a, B.agreed a = none) ∧ B.asked = ∅ ∧ B.tests = 0; rw [e₇, e₈, e₉]; exact k.idle

/-- The same where the key, the requests and the named points stay, and nobody passes. -/
theorem Kept.calm (k : Kept C N W V y) (i : ∃ s, Inv C B s) (hp : ∀ j n, B.status j n = .passed → W.book.status j n = .passed)
    (ha : ∀ j n, B.status j n ≠ .idle → W.book.key ≠ none) (made : W.book.made ⊆ B.made := by exact subset_rfl)
    (nonces : ∀ n, .nonce n ∈ W.book.made → V'.nonces n = V.nonces n := by exact fun _ _ => rfl)
    (kits : ∀ κ, .kit κ ∈ W.book.made → V'.kits κ = V.kits κ := by exact fun _ _ => rfl)
    (eV : V'.tries = V.tries := by rfl) (e₁ : B.tops = W.book.tops := by rfl) (e₂ : B.opens = W.book.opens := by rfl)
    (e₃ : B.releases = W.book.releases := by rfl) (e₄ : B.started = W.book.started := by rfl) (e₅ : B.entered = W.book.entered := by rfl)
    (e₆ : B.rounded = W.book.rounded := by rfl) (e₇ : B.agreed = W.book.agreed := by rfl) (e₈ : B.asked = W.book.asked := by rfl)
    (e₉ : B.tests = W.book.tests := by rfl) (f₁ : B.key = W.book.key := by rfl) (f₂ : B.keyed = W.book.keyed := by rfl)
    (f₃ : B.requests = W.book.requests := by rfl) : Moves C N W V y { W with book := B } V' y none none :=
  k.frame i (fun _ _ => rfl) (by rw [f₁, f₂]; exact k.keyed) (by rw [f₁]; exact ha) (fun j n e => k.named j n (hp j n e))
    (fun n r e => by unfold Book.At at *; rwa [f₃]) made nonces kits eV e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
theorem Kept.same (k : Kept C N W V y) : Moves C N W V y W V y none none := k.calm k.inv (fun _ _ e => e) k.active

theorem Kept.start (k : Kept C N W V y) {a r π U} (tr : W.book.Tries a r) (hn : a ∉ W.book.started) (h₁ : π.honest = r.honest C)
    (h₂ : π.nonce = r.nonce a.2) (i : ∃ s, Inv C { W.book with started := insert a W.book.started, tries := W.book.tries + 1 } s) :
    Moves C N W V y { W with book := { W.book with started := insert a W.book.started, tries := W.book.tries + 1 } }
      { V with tries := update V.tries a { plan := π, dither := U } } y none none := by
  refine ⟨{ k with inv := i, fresh := fun a' e => k.fresh a' fun x => e (.inr x), plans := fun a' e => ?_ },
    ⟨fun _ _ e => e, fun _ _ => rfl, fun _ _ _ => rfl, fun a' e => ⟨update_of_ne (ne_of_mem_of_not_mem (k.started e) hn) .., rfl, rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun a => by simp, nofun, fun j l => by cases l <;> simp [Sent], nofun⟩⟩
  by_cases x : a' = a
  · subst x
    refine ⟨r, tr, ?_⟩
    simp only [update_self, h₁, h₂, k.fresh _ hn, true_and, sum_empty]
    funext i; simp [modq]
  · obtain ⟨r', z, w⟩ := k.plans a' (e.resolve_left x)
    exact ⟨r', z, by simpa only [update_of_ne x] using w⟩

theorem Kept.enter (k : Kept C N W V y) {a j δ d} (hj : W.book.status j a.1 ≠ .idle) (ha : a ∈ W.book.started) (hn : j ∉ W.book.entered a)
    (i : ∃ s, Inv C { W.book with entered := update W.book.entered a (insert j (W.book.entered a)) } s) :
    Moves C N W V y { W with book := { W.book with entered := update W.book.entered a (insert j (W.book.entered a)) } }
      { V with tries := update V.tries a { V.tries a with
        entered := insert j (V.tries a).entered, noise := (V.tries a).noise + δ, terms := d } }
      (update y a (update (y a) j (y a j + modq δ.1))) none none := by
  obtain ⟨r, tr, h₁, h₂, h₃, h₄⟩ := k.plans a ha
  have nr : a ∉ W.book.rounded := fun e => hn (k.full a e r tr.1 ▸ k.sound.honest tr.1 (by simp [hj]))
  refine ⟨{ k with inv := i, fresh := fun a' e => ?_, plans := fun a' e => ?_, unused := fun a' l e => ?_, full := fun a' e r' x => ?_ },
    ⟨fun _ _ e => e, fun _ _ => rfl, fun _ _ _ => rfl,
      fun a' e => ⟨update_of_ne (ne_of_mem_of_not_mem e nr) .., update_of_ne (ne_of_mem_of_not_mem e nr) .., rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun a => by simp, nofun, fun j l => by cases l <;> simp [Sent], nofun⟩⟩
  · exact (update_of_ne (ne_of_mem_of_not_mem ha e).symm ..).trans (k.fresh a' e)
  · by_cases x : a' = a
    · subst x
      refine ⟨r, tr, ?_⟩
      simp only [update_self, h₁, h₂, h₃, true_and]
      rw [sum_insert hn, update_self, k.unused _ _ hn, zero_add, Prod.fst_add, modq_add, h₄, add_comm]
      exact congrArg _ (sum_congr rfl fun l e => (update_of_ne (ne_of_mem_of_not_mem e hn) ..).symm)
    · obtain ⟨r', z, w⟩ := k.plans a' e
      exact ⟨r', z, by simpa only [update_of_ne x] using w⟩
  · by_cases x : a' = a
    · subst x
      simp only [update_self, mem_insert, not_or] at e ⊢
      rw [update_of_ne e.1]; exact k.unused _ _ e.2
    · simp only [update_of_ne x] at e ⊢; exact k.unused _ _ e
  · exact (update_of_ne (ne_of_mem_of_not_mem e nr) ..).trans (k.full a' e r' x)

theorem Kept.round (k : Kept C N W V y) {a r x w ld} (hr : W.book.At a.1 r) (he : W.book.entered a = r.honest C) (hn : a ∉ W.book.rounded)
    (i : ∃ s, Inv C { W.book with rounded := insert a W.book.rounded } s) :
    Moves C N W V y { W with book := { W.book with rounded := insert a W.book.rounded }, lead := update W.lead a ld }
      { V with tries := update V.tries a { V.tries a with point := x, arc := w } } y (some a) none := by
  refine ⟨{ k with inv := i, plans := fun a' e => ?_, full := fun a' e r' x => ?_ },
    ⟨fun _ _ e => e, fun _ _ => rfl, fun _ _ _ => rfl,
      fun a' e => ⟨update_of_ne (ne_of_mem_of_not_mem e hn) .., rfl, update_of_ne (ne_of_mem_of_not_mem e hn) ..⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun a => by simp [or_comm, eq_comm], fun a' e => ⟨Option.some.inj e ▸ hn, rfl⟩,
      fun j l => by cases l <;> simp [Sent], nofun⟩⟩
  · obtain ⟨r', z, u⟩ := k.plans a' e
    refine ⟨r', z, ?_⟩
    by_cases x : a' = a
    · subst x; simpa only [update_self] using u
    · simpa only [update_of_ne x] using u
  · rcases e with rfl | e
    · rw [← hr.unique x]; exact he
    · exact k.full a' e r' x

end MoulinCores.Wire.Outer
