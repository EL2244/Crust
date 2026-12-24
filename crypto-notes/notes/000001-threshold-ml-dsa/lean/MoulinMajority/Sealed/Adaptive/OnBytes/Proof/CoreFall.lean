import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallStock
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallTruth
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallEnds
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallSwitch
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallOpen
/-! # A fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
namespace Both
theorem Falls.bears (h : w.Falls m j) : G.Bears (w.s.vault.fallen ++ [j]).toFinset := by
  let _ := at' w.s.vault.fallen
  have := h.budget.1
  refine fun ρ => le_trans (card_le_card (inter_subset_inter_left fun i mi => ?_)) (this ρ)
  rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at mi
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases mi with mi | rfl
  · exact .tail _ (h.inv.static.log ▸ (h.inv.static.bad i).2 (corrupt_at.2 mi))
  · exact .head _
/-- The streams after the fall. -/
theorem Falls.pads (h : w.Falls m j) {new₁ new₂ : List ((Label × Mark × Dig × Party G) × Stream)}
    (h₁ : ∀ l y v i P, new₁.lookup (l, y, v, i) = some P ↔ i = j ∧ ∃ S, w.s.formed.lookup (l, v, j) = some S ∧ w.s.held.lookup (l, v, j) = some (y, P) ∧
      ¬ @Mid.Whole G w.s (at' w.s.vault.fallen) l v S)
    (h₂ : ∀ l y v i P, new₂.lookup (l, y, v, i) = some P ↔ (∃ f, ((l, v, i), f) ∈ ripeIn w.B j) ∧ w.s.held.lookup (l, v, i) = some (y, P)) (l y v i P) :
    (new₂ ++ (new₁ ++ w.B.pads)).lookup (l, y, v, i) = some P ↔ ∃ S, w.s.formed.lookup (l, v, i) = some S ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧
      (i ∈ @Setup.corrupt (at' (w.s.vault.fallen ++ [j])) G ∨ @Mid.Whole G w.s (at' (w.s.vault.fallen ++ [j])) l v S) := by
  have sl := @Inv.seals (at' w.s.vault.fallen) G V D w m h.inv
  have gave := @Seals.gave (at' w.s.vault.fallen) G V D w sl
  have old := @Seals.pads (at' w.s.vault.fallen) G V D w sl l y v i
  have up {k} (c : k ∈ @Setup.corrupt (at' w.s.vault.fallen) G) : k ∈ @Setup.corrupt (at' (w.s.vault.fallen ++ [j])) G :=
    corrupt_at.2 (List.mem_append_left _ (corrupt_at.1 c))
  have among' {f} (hi : i ∉ w.s.vault.fallen) (e : w.B.formed.lookup (l, v, i) = some f) : w.s.formed.lookup (l, v, i) = some (among f l) :=
    let ⟨_, u, _⟩ := @Inv.among G V D w m (at' w.s.vault.fallen) h.inv l v i f (mt corrupt_at.1 hi) e; u
  rw [List.lookup_append, List.lookup_append]
  constructor
  · intro c
    rcases e₂ : new₂.lookup (l, y, v, i) with _ | P₂ <;> rw [e₂] at c
    swap
    · cases c
      obtain ⟨⟨f, mf⟩, hd⟩ := (h₂ ..).1 e₂
      obtain ⟨sh, ni, wh⟩ := h.mem_ripe.1 mf
      exact ⟨_, among' (fun u => ni (List.mem_append_left _ u)) (h.mem_shut.1 sh).1, hd, .inr fun k mk => (gave ..).2 (wh k mk)⟩
    rcases e₁ : new₁.lookup (l, y, v, i) with _ | P₁ <;> rw [e₁] at c
    swap
    · cases c
      obtain ⟨rfl, S, a, b, -⟩ := (h₁ ..).1 e₁
      exact ⟨S, a, b, .inl (corrupt_at.2 (by simp))⟩
    obtain ⟨S, a, b, u⟩ := (old P).1 c
    exact ⟨S, a, b, u.imp up fun u k mk => u k (mem_sdiff.2 ⟨(mem_sdiff.1 mk).1, mt up (mem_sdiff.1 mk).2⟩)⟩
  · rintro ⟨S, a, b, u⟩
    rcases e₂ : new₂.lookup (l, y, v, i) with _ | P₂
    swap; · cases b.symm.trans ((h₂ ..).1 e₂).2; rfl
    rcases e₁ : new₁.lookup (l, y, v, i) with _ | P₁
    swap
    · obtain ⟨rfl, _, -, b', -⟩ := (h₁ ..).1 e₁
      cases b.symm.trans b'; rfl
    refine (old P).2 ⟨S, a, b, ?_⟩
    by_contra n
    obtain ⟨n₁, n₂⟩ := not_or.1 n
    by_cases c : i = j
    · subst c; cases e₁.symm.trans ((h₁ ..).2 ⟨rfl, S, a, b, n₂⟩)
    have ni : i ∉ w.s.vault.fallen ++ [j] := by simpa [c] using mt corrupt_at.2 n₁
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 ((gave l v i).1 (by rw [Mid.Gave, a]; rfl))
    cases a.symm.trans (among' (mt corrupt_at.2 n₁) e)
    cases e₂.symm.trans ((h₂ ..).2 ⟨⟨f, h.mem_ripe.2 ⟨h.mem_shut.2 ⟨e, fun o => n₂ fun k mk => (gave ..).2 (o k mk)⟩, ni,
      fun k mk => (gave ..).1 (u.resolve_left (mt corrupt_at.1 ni) k mk)⟩⟩, b⟩)
theorem Falls.step (h : w.Falls m j) : letI := at' (w.s.vault.fallen ++ [j]); ∃ B z u,
    acts w.g (afterFall j (shows w.z j)) w.B (gone w.s.vault.fallen w.z j, w.u) = .pure ((some (mine w.S.recs j, w.s.vault.ring j), B), z, u) ∧
    Inv ⟨w.g, { w.S with log := w.S.log.add (.corrupt j) }, { w.s with vault := w.s.vault.fellAt w.g j }, { B with log := w.B.log.add (.corrupt j) },
      z, u, w.fedX, w.opened⟩ m := by
  let _ := at' (w.s.vault.fallen ++ [j])
  obtain ⟨u₁, sown, listed, st, r₁⟩ := h.stocking
  obtain ⟨new₁, r₂, p₁⟩ := h.telling sown listed st
  obtain ⟨fd, W, en, r₃⟩ := h.closing u₁
  have wd := h.switch en sown listed st
  obtain ⟨said, made, base, z, u, new₂, r₄, wd', p₂⟩ := Wide.opens (w := w.fell j fd W u₁) (ok_bears h.fit h.bears) h.sound (ripeIn w.B j) h.ripe_nodup wd fun y my => by
    obtain ⟨sh, ni, wh⟩ := h.mem_ripe.1 my
    obtain ⟨e, n⟩ := h.mem_shut.1 sh
    obtain ⟨⟨l, v, k⟩, f⟩ := y
    exact ⟨mt corrupt_at.1 ni, e, wh, fun c => by cases c; exact ⟨f, my⟩, @Inv.shut_held G V D w m (at' w.s.vault.fallen) h.inv l v k f
      (fun c => ni (List.mem_append_left _ (corrupt_at.1 c))) e n⟩
  have I := wd'.shut (fun v k c => c.1.elim c.2) (pads := new₂ ++ (new₁ ++ w.B.pads)) (h.pads p₁ p₂)
  refine ⟨{ shell (w.fell j fd W u₁).B w.B.desk w.B.log with pads := new₂ ++ (new₁ ++ w.B.pads), said := said, made := made, base := base }, z, u, ?_, I⟩
  unfold afterFall
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (r₁ _ _)).trans ?_)
  rw [h.shares]
  refine (acts_then _ (r₂ _ _ _)).trans ((acts_then _ (r₃ _ (by rfl) (by rfl))).trans ?_)
  have r₅ := r₄ w.B.desk w.B.log (new₁ ++ w.B.pads)
  unfold ripening
  rw [h.vault]
  exact (acts_then _ (acts_then _ r₅)).trans (acts_pure ..)
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
