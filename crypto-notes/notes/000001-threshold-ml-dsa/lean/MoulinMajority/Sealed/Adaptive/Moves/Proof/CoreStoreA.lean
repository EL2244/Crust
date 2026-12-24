import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreHalf
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFeed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne mem_honest)
theorem digits_inj : ∀ {a b : List ℕ}, a.length = b.length → (∀ x ∈ a, x < 256) → (∀ x ∈ b, x < 256) → Nat.ofDigits 256 a = Nat.ofDigits 256 b → a = b
  | [], [], _, _, _, _ => rfl
  | x :: a, y :: b, l, u, u', e => by
    have hx := u x (.head _); have hy := u' y (.head _)
    simp only [Nat.ofDigits_cons] at e
    have e₁ : x = y := by omega
    rw [e₁, digits_inj (Nat.succ.inj l) (fun z m => u z (.tail _ m)) (fun z m => u' z (.tail _ m)) (by omega)]
theorem code_inj {x y : Dig} (e : code x = code y) : x = y := by
  have := digits_inj (by simp) (fun z m => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 m; exact a.2) (fun z m => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 m; exact a.2) e
  exact List.ofFn_injective (List.map_injective_iff.2 Fin.val_injective this)
theorem tagging_succ (t : Task G) (d : ℕ) (kb : ¬ isBatch t) : tagging t (d + 1) ⊆ tagging t d := by
  cases t with
  | batch => exact (kb rfl).elim
  | keygen => rw [tagging_keygen, tagging_keygen]
  | reshare =>
    unfold tagging; dsimp only; split_ifs with a b b
    exacts [Subset.refl _, subset_union_right, (a (by omega)).elim, Subset.refl _]
theorem tagging_last {t : Task G} (kb : ¬ isBatch t) {d : ℕ} (e : d + 1 = writeK t) : tagging t d = everyone t := by
  cases t with
  | batch => exact (kb rfl).elim
  | keygen => rw [tagging_keygen, everyone_keygen]
  | reshare => exact tagging_early kb (by simp only [writeK] at e; omega)
theorem storers_sub {t : Task G} : storers t ⊆ everyone t := by
  cases t with
  | batch => exact empty_subset _
  | keygen => exact (everyone_keygen _).ge
  | reshare => exact subset_union_right
section
variable {g : Fix G} {K : Lens G}
theorem wrote_kind {y} (e : wrote g K o H = some y) : ¬ isBatch o.t := fun b => by rw [wrote, if_pos (by revert b; cases o.t <;> intro u <;> first | rfl | cases u)] at e; cases e
theorem goes_iff (kb : ¬ isBatch o.t) : Sent W g K o H ↔ Goes g o (streams g K o) H := by rw [Sent, run_key kb]; rfl
end
theorem Tied.held {g} {l n κ} (h : Tied g l n κ o v H) (b : isBatch o.t) : o.ring = κ := by
  induction h with
  | batch _ _ _ e => exact e
  | key _ _ _ _ kb => exact (kb (by revert b; cases o.t <;> intro u <;> first | rfl | cases u)).elim
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
namespace Both
/-- In a batch both ends of a pair hold one name. -/
theorem Stores.batch (h : w.Stores) {k o' v' H'} (a : w.At j o v H) (a' : w.At k o' v' H') (e : o'.t = o.t) (b : isBatch o.t) (n : j ≠ k) : o.ring k = o'.ring j := by
  obtain ⟨-, hj, -, mj, ⟨κ, r₁, t₁⟩, -⟩ := a; obtain ⟨-, hk, -, mk, ⟨κ', r₂, t₂⟩, -⟩ := a'
  rw [t₁.held b, t₂.held (e ▸ b)]; rw [e] at r₂ mk
  generalize o.t = t at *
  cases t with
  | batch S key K =>
    obtain ⟨z, mz, ez⟩ := heldIn_mem r₁ (everyone_batch (t := .batch S key K) rfl ▸ mj) rfl
    obtain ⟨z', mz', ez'⟩ := heldIn_mem r₂ (everyone_batch (t := .batch S key K) rfl ▸ mk) rfl
    exact (ez _).trans ((h.rings j hj k hk _ mz _ mz' rfl n).trans (ez' _).symm)
  | _ => cases b
/-- The first process of k that sealed on the hash where i stands. -/
theorem Inv.sender (h : w.Inv m) (A : w.s.Good) (a : w.At i o v H) {k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (.view, v, k) = some f) : ∃ o' H', w.At k o' v H' ∧ w.Passed k o' H' ∧
    w.Sent o' H' ∧ f.seat.ring = o'.ring ∧ o'.t = o.t ∧ H'.length = H.length ∧ (w.B.Out .view v (tagging o.t (H.length + 1)) k o'.ring →
      w.Spoke v k (w.msg o' H') ∧ (w.B.dealt.lookup (o'.x.rid, k)).isSome) := by
  obtain ⟨o', r, H₀, a', ps, -, sn, -, -, fl, -, -, -, -, -, -, -, -, -, op⟩ := h.records.view v k f hk e
  obtain ⟨e₁, -, -, -, e₂, -⟩ := a'.across A.1 a
  refine ⟨o', _, a', ps, sn, fl.2.2, e₁, e₂, fun u => ?_⟩
  rw [if_pos (by rw [e₁, e₂]; exact u)] at op
  exact ⟨op.1, op.2.2⟩
theorem Inv.agree (h : w.Inv m) (A : w.s.Good) {k l o' H'} (a : w.At k o v H) (ps : w.Passed k o H) (a' : w.At l o' v H') (deep : isBatch o.t ∨ 2 ≤ H.length)
    (ml : l ∈ tagging o.t (H.length + 1)) (n : l ≠ k) : o'.ring k = o.ring l := by
  obtain ⟨e₁, -, -, -, e₂, e₃⟩ := a.across A.1 a'
  by_cases b : isBatch o.t
  · exact (h.stores.batch a a' e₁.symm b n.symm).symm
  have d := deep.resolve_left b
  obtain ⟨e, H₀, rfl⟩ := List.exists_cons_of_length_pos (l := H) (by omega)
  obtain ⟨e', H₁, rfl⟩ := List.exists_cons_of_length_pos (l := H') (by omega)
  obtain ⟨-, -, -, op, -⟩ := ps e H₀ rfl
  have op := (op.resolve_left fun u => by simp [u] at d).2
  obtain ⟨f, u, q⟩ := op l (mem_sdiff.2 ⟨mem_erase.2 ⟨n, tagging_succ _ _ b ml⟩, a'.2.1⟩)
  obtain ⟨o₁, H₂, a₁, -, -, er, -⟩ := h.sender A a.tail.1 a'.2.1 u
  obtain ⟨rfl, -⟩ := a₁.same A.1 h.static.seen (e₃ ▸ a'.tail.1)
  rw [← er, q]
/-- From depth 3 on, and in a batch, an open message means that all messages on its hash are open. -/
theorem Inv.all_said (h : w.Inv m) (A : w.s.Good) (a : w.At i o v H) (ne : H ≠ []) (deep : isBatch o.t ∨ 2 ≤ H.length) (op : w.Open i o v H) :
    ∀ k ∈ tagging o.t (H.length + 1) \ G.corrupt, ∃ o' H', w.At k o' v H' ∧ w.Open k o' v H' ∧ w.Sent o' H' ∧ o'.ring i = o.ring k ∧
      w.Spoke v k (w.msg o' H') ∧ (w.B.dealt.lookup (o'.x.rid, k)).isSome := by
  obtain ⟨gi, out⟩ := op.resolve_left ne
  have gave (k) (mk : k ∈ tagging o.t (H.length + 1) \ G.corrupt) : ∃ f, w.B.formed.lookup (.view, v, k) = some f ∧ (k ≠ i → f.seat.ring i = o.ring k) := by
    by_cases c : k = i
    · obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 gi; exact ⟨f, c ▸ u, fun n => (n c).elim⟩
    · obtain ⟨f, u, q⟩ := out k (mem_sdiff.2 ⟨mem_erase.2 ⟨c, (mem_sdiff.1 mk).1⟩, (mem_sdiff.1 mk).2⟩); exact ⟨f, u, fun _ => q⟩
  intro k mk
  obtain ⟨f, u, q⟩ := gave k mk
  obtain ⟨o', H', a', ps, sn, er, et, el, fin⟩ := h.sender A a (mem_sdiff.1 mk).2 u
  have ot : w.B.Out .view v (tagging o.t (H.length + 1)) k o'.ring := fun l ml => by
    obtain ⟨ml, hl⟩ := mem_sdiff.1 ml; obtain ⟨n, ml⟩ := mem_erase.1 ml
    obtain ⟨f', u', -⟩ := gave l (mem_sdiff.2 ⟨ml, hl⟩)
    obtain ⟨o₁, H₁, a₁, -, -, er₁, -⟩ := h.sender A a hl u'
    exact ⟨f', u', er₁ ▸ h.agree A a' ps a₁ (by rwa [et, el]) (by rwa [et, el]) n⟩
  refine ⟨o', H', a', .inr ⟨Option.isSome_iff_exists.2 ⟨f, u⟩, by rwa [et, el]⟩, sn, ?_, fin ot⟩
  by_cases c : k = i
  · subst c; obtain ⟨rfl, -⟩ := a.same A.1 h.static.seen a'; rfl
  · exact er ▸ q c
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
