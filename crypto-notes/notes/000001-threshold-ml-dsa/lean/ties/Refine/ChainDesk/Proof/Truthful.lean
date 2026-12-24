import Refine.ChainDesk.Proof.Changes
import Refine.ChainDesk.Proof.Ensured
/-! # Receipts on runs of the code -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls)
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P}

theorem of_ok {α : Type} {f : Result α} {p : α → Prop} {x : α} (h : f ⦃ p ⦄) (e : f = ok x) : p x := by
  rw [e] at h; exact (spec_ok x).1 h

theorem ran_reached (hc : Changes H c o) {hash B st me x s ts} (hh : hash 1 = H.part) (hm : Party me)
    (h : Ran H c o hash B st me x s ts) :
    (toShelf s).Good B ∧ Formed x ∧ x.setup.val = st ∧ Reached hash st me.val (session H x) (toShelf s) (ts.map toTest) := by
  induction h with
  | @opens x s ts h w s' g sm so tu f e h1 h2 h3 r =>
    obtain ⟨a, b⟩ := of_ok (((hc.2.1 B s g sm).2.2.2.2.2.2 x f).1 h me w hm (by simp [h3])) r
    refine ⟨a ▸ b, f, e, ?_⟩
    rw [a, e]
    exact .opens so (by simpa [toTest, toShelf] using tu) (by simp [session, h1]) (by simp [session, h2, ChainBoard.stage])
  | @final x x' s ts h w s' _ sm f e h1 n r ih =>
    obtain ⟨a, b⟩ := of_ok (((hc.2.1 B s ih.1 sm).2.2.2.2.2.2 x' f).1 h me w hm fun _ => h1) r
    exact ⟨a ▸ b, f, e, by rw [a, e]; exact .final ih.2.2.2 n⟩
  | @close x s ts e s' _ sm r ih =>
    obtain ⟨a, g⟩ := of_ok ((hc.2.1 B s ih.1 sm).2.1 e) r
    exact ⟨a ▸ g, ih.2.1, ih.2.2.1, a ▸ .close ih.2.2.2⟩
  | @put x s ts n b since s' _ sm hb hn r ih =>
    obtain ⟨a, g⟩ := of_ok ((hc.2.1 B s ih.1 sm).2.2.1 n b since hb) r
    exact ⟨a ▸ g, ih.2.1, ih.2.2.1, a ▸ .put ih.2.2.2 hn⟩
  | @grant x s ts n S k s' _ sm r ih =>
    obtain ⟨a, g⟩ := of_ok ((hc.2.1 B s ih.1 sm).1 n S k) r
    exact ⟨a ▸ g, ih.2.1, ih.2.2.1, a ▸ .grant ih.2.2.2⟩
  | @vote x s ts v h d b s' _ sm hv hb r ih =>
    obtain ⟨a, g⟩ := of_ok ((hc.2.1 B s ih.1 sm).2.2.2.2.1 v h d b hv hb) r
    exact ⟨a ▸ g, ih.2.1, ih.2.2.1, a ▸ .vote ih.2.2.2⟩
  | @fragment x s ts n b s' _ sm hb r ih =>
    obtain ⟨a, g⟩ := of_ok ((hc.2.1 B s ih.1 sm).2.2.2.1 n b hb) r
    exact ⟨a ▸ g, ih.2.1, ih.2.2.1, a ▸ .fragment ih.2.2.2⟩
  | @streams x s ts s' _ e g ih =>
    exact ⟨e ▸ ⟨ih.1.maps, ih.1.short, ih.1.voted, g⟩, ih.2.1, ih.2.2.1, e ▸ .streams ih.2.2.2⟩
  | @reply x s ts r _ sm e ih =>
    obtain ⟨⟨a, g⟩, -, j⟩ := of_ok (((hc.2.1 B s ih.1 sm).2.2.2.2.2.2 x ih.2.1).2 me) e
    refine ⟨a ▸ g, ih.2.1, ih.2.2.1, ?_⟩
    rw [a, List.map_append, j, ih.2.2.1, ← hh]
    exact .reply ih.2.2.2
  | @tested x s ts t parts r _ sm ht e e' ih =>
    have run := of_ok (hc.2.2.1 t) e
    cases parts with
    | none =>
      obtain ⟨⟨a, g⟩, -⟩ := of_ok ((hc.2.1 B s ih.1 sm).2.2.2.2.2.1 t.key t.turn none (by simp)) e'
      exact ⟨a ▸ g, ih.2.1, ih.2.2.1, a ▸ .failed ih.2.2.2⟩
    | some v =>
      obtain ⟨l, hl, hv⟩ := (run (toParts v)).1 rfl
      have short : ∀ y ∈ v.val, Short y.2 := by
        intro y hy
        have : (bytes y.1.val, bytes y.2.val) ∈ toParts v := List.mem_map_of_mem hy
        rw [hv] at this
        obtain ⟨b, hb, e⟩ := List.mem_map.1 this
        have h1 := hl.2.1.1 (nums b) (List.mem_map_of_mem hb)
        have h2 : b = bytes y.2.val := (Prod.mk.inj e).2
        simpa [h2, Short, Refine.Seed.Log.Short] using h1
      obtain ⟨⟨a, g⟩, -⟩ := of_ok ((hc.2.1 B s ih.1 sm).2.2.2.2.2.1 t.key t.turn (some v) (by simpa using short)) e'
      refine ⟨a ▸ g, ih.2.1, ih.2.2.1, ?_⟩
      rw [a, Option.map_some, hv, ← hh]
      exact .passed ih.2.2.2 (List.mem_map_of_mem ht) (hh ▸ hl)

theorem truthful (hc : Changes H c o) : Truthful H c o := by
  intro hash B st me x s ts hh hm h
  obtain ⟨g, f, es, hr⟩ := ran_reached hc hh hm h
  obtain ⟨so, tu, tr⟩ := ensured.2.2.2.2.2.2.1 P hash st me.val _ _ _ hr
  refine ⟨⟨g, so, by simpa [toTest, toShelf] using tu⟩, fun sm e waits jobs s' r => ?_⟩
  obtain ⟨-, a, -⟩ := of_ok (((hc.2.1 B s g sm).2.2.2.2.2.2 x f).2 me) r
  rw [hh] at tr
  exact tr _ waits (es ▸ a.symm)
end Refine.ChainDesk
