import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallStock
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallTruth
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallEnds
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallSwitch
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallOpen
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (corrupt_at ok_bears)
variable {w : Both W} {m : ℕ} {j : Party G}
namespace Both
/-- The streams after the fall. -/
theorem Falls.pads (h : w.Falls m j) {new₁ new₂ : List ((Label × Mark × Dig × Party G) × Stream)} {fd V u}
    (h₁ : ∀ l y v i P, new₁.lookup (l, y, v, i) = some P ↔ i = j ∧ (∃ f, ((l, v, j), f) ∈ shutIn w.F (w.stocked j)) ∧ w.s.held.lookup (l, v, j) = some (y, P))
    (h₂ : ∀ l y v i P, new₂.lookup (l, y, v, i) = some P ↔ (∃ f, ((l, v, i), f) ∈ w.ripe j) ∧ w.s.held.lookup (l, v, i) = some (y, P))
    (wd : @Wide (OnBytes.Core.at' (w.F ++ [j])) G W (w.fell j fd V u) m (fun _ _ => False) (w.Ripe j)) :
    @Padded (OnBytes.Core.at' (w.F ++ [j])) G W (w.fell j fd V u) (new₂ ++ (new₁ ++ w.B.pads)) := by
  intro l y v i P
  have I := h.inv
  have sl := @Inv.seals (OnBytes.Core.at' w.F) G W w m I
  have old := @Seals.pads (OnBytes.Core.at' w.F) G W w sl l y v i
  have up {k} (c : k ∈ @Setup.corrupt (OnBytes.Core.at' w.F) G) : k ∈ @Setup.corrupt (OnBytes.Core.at' (w.F ++ [j])) G :=
    corrupt_at.2 (List.mem_append_left _ (corrupt_at.1 c))
  have among' {f} (hi : i ∉ w.F) (e : w.B.formed.lookup (l, v, i) = some f) : w.s.formed.lookup (l, v, i) = some (among f l, f.seat.ring) :=
    let ⟨_, u, _⟩ := @Inv.among G W w m (OnBytes.Core.at' w.F) I l v i f (mt corrupt_at.1 hi) e; u
  have got {x} (a : w.s.formed.lookup (l, v, i) = some x) : ∃ f, w.B.formed.lookup (l, v, i) = some f :=
    let ⟨f, e, _⟩ := @Seals.ring (OnBytes.Core.at' w.F) G W w sl _ _ a; ⟨f, e⟩
  have free {f} (hi : i ∉ w.F) (e : w.B.formed.lookup (l, v, i) = some f) :=
    (@Inv.free G W w m (OnBytes.Core.at' w.F) I h.apart.1 l v i f (mt corrupt_at.1 hi) e).trans (@Seals.out (OnBytes.Core.at' w.F) G W w sl ..).symm
  have free' {f} (hi : i ∉ w.F ++ [j]) (e : w.B.formed.lookup (l, v, i) = some f) : @Books.Free G W w.B (OnBytes.Core.at' (w.F ++ [j])) ((l, v, i), f) ↔
      @Mid.Out G w.s (OnBytes.Core.at' (w.F ++ [j])) l v (among f l) i f.seat.ring := h.free hi e
  show _ ↔ ∃ x, w.s.formed.lookup (l, v, i) = some x ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧
    (i ∈ @Setup.corrupt (OnBytes.Core.at' (w.F ++ [j])) G ∨ @Mid.Out G w.s (OnBytes.Core.at' (w.F ++ [j])) l v x.1 i x.2)
  rw [List.lookup_append, List.lookup_append]
  constructor
  · intro c
    rcases e₂ : new₂.lookup (l, y, v, i) with _ | P₂ <;> rw [e₂] at c
    swap
    · cases c
      obtain ⟨⟨f, mf⟩, hd⟩ := (h₂ ..).1 e₂
      obtain ⟨sh, ni, wh⟩ := mem_ripe.1 mf
      exact ⟨_, among' (fun u => ni (List.mem_append_left _ u)) (h.mem_shut.1 sh).1, hd, .inr ((free' ni (h.mem_shut.1 sh).1).1 wh)⟩
    rcases e₁ : new₁.lookup (l, y, v, i) with _ | P₁ <;> rw [e₁] at c
    swap
    · cases c
      obtain ⟨rfl, ⟨f, mf⟩, b⟩ := (h₁ ..).1 e₁
      exact ⟨_, among' h.new (h.mem_shut.1 mf).1, b, .inl (corrupt_at.2 (by simp))⟩
    obtain ⟨S, a, b, u⟩ := (old P).1 c
    exact ⟨S, a, b, u.imp up fun u k mk => u k (mem_sdiff.2 ⟨(mem_sdiff.1 mk).1, mt up (mem_sdiff.1 mk).2⟩)⟩
  · rintro ⟨S, a, b, u⟩
    rcases e₂ : new₂.lookup (l, y, v, i) with _ | P₂
    swap; · cases b.symm.trans ((h₂ ..).1 e₂).2; rfl
    rcases e₁ : new₁.lookup (l, y, v, i) with _ | P₁
    swap
    · obtain ⟨rfl, -, b'⟩ := (h₁ ..).1 e₁
      cases b.symm.trans b'; rfl
    refine (old P).2 ⟨S, a, b, ?_⟩
    by_contra n
    obtain ⟨n₁, n₂⟩ := not_or.1 n
    obtain ⟨f, e⟩ := got a
    have hi : i ∉ w.F := mt corrupt_at.2 n₁
    cases a.symm.trans (among' hi e)
    have sh := h.mem_shut.2 (show w.B.formed.lookup ((l, v, i), f).1 = some ((l, v, i), f).2 ∧ _ from ⟨e, fun o => n₂ ((free hi e).1 o)⟩)
    by_cases c : i = j
    · subst c; cases e₁.symm.trans ((h₁ ..).2 ⟨rfl, ⟨f, sh⟩, b⟩)
    have ni : i ∉ w.F ++ [j] := by simpa [c] using hi
    cases e₂.symm.trans ((h₂ ..).2 ⟨⟨f, mem_ripe.2 ⟨sh, ni, (free' ni e).2 (u.resolve_left (mt corrupt_at.1 ni))⟩⟩, b⟩)
/-- The books answer the fall of j, and the relation holds again. -/
theorem Falls.step (h : w.Falls m j) : letI := OnBytes.Core.at' (w.F ++ [j]); ∃ B d z u used,
    acts w.g (afterFall j (w.held j)) w.B (w.d, gone w.F w.z j, w.u, w.used) = .pure ((some (w.s.toChest.store W j), B), d, z, u, used) ∧
    Inv ⟨w.g, { w.S with log := w.S.log.add (.corrupt j) }, w.struck j, { B with log := w.B.log.add (.corrupt j) }, d, z, u, used, w.fedX, w.opened, w.K⟩ m := by
  let _ := OnBytes.Core.at' (w.F ++ [j])
  obtain ⟨u₁, sown, listed, st, r₁⟩ := h.stocking
  obtain ⟨new₁, r₂, p₁⟩ := h.telling sown listed st
  obtain ⟨fd, V, en, r₃⟩ := h.closing u₁
  have wd := h.switch en sown listed st
  obtain ⟨said, made, dealt, base, σ, new₂, r₄, wd', p₂⟩ := Wide.opens (w := w.fell j fd V u₁) (ok_bears h.fit h.bears) h.sound (w.ripe j) h.ripe_nodup wd fun y my => by
    obtain ⟨sh, ni, wh⟩ := mem_ripe.1 my
    obtain ⟨e, n⟩ := h.mem_shut.1 sh
    obtain ⟨⟨l, v, k⟩, f⟩ := y
    exact ⟨mt corrupt_at.1 ni, e, wh, fun c => by cases c; exact ⟨f, my⟩, @Inv.shut_held G W w m (OnBytes.Core.at' w.F) h.inv h.apart.1 l v k f
      (fun c => ni (List.mem_append_left _ (corrupt_at.1 c))) e n⟩
  have I := wd'.shut (fun v k c => c.1.elim c.2) (pads := new₂ ++ (new₁ ++ w.B.pads)) (h.pads p₁ p₂ wd)
  refine ⟨cased ((w.fell j fd V u₁).fed' said made dealt base σ).B w.B.desk w.B.log (new₂ ++ (new₁ ++ w.B.pads)), σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, ?_, I⟩
  unfold afterFall
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (r₁ _ _)).trans ?_)
  rw [h.chest]
  refine (acts_then _ (r₂ _ _ _ _)).trans ((acts_then _ (r₃ _ (by rfl) (by rfl))).trans ?_)
  have r₅ := r₄ w.B.desk w.B.log (new₁ ++ w.B.pads)
  unfold ripening
  exact (acts_then _ ((acts_then _ r₅).trans (acts_pure ..))).trans (acts_pure ..)
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
