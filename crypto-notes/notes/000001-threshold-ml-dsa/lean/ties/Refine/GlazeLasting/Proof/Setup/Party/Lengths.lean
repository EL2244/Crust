import Refine.GlazeLasting.Proof.Setup.Sums
import Refine.GlazeLasting.Statement.SetupSteps
import Refine.GlazeProof.Proof.Runs
/-! # Lengths of what steps 1 to 3 give -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Rust Classical
open Common (Bytes)
open _root_.Moulin (P)
open Refine.MoulinUnaided.Wire
open Glaze (F)

theorem foldlM_keeps {α β : Type} {f : β → α → Option β} (I : ℕ → β → Prop) (step : ∀ k b a b', I k b → f b a = some b' → I (k + 1) b') :
    ∀ (l : List α) k b r, I k b → l.foldlM f b = some r → I (k + l.length) r
  | [], _, _, _, h, e => by cases e; exact h
  | a :: l, k, b, r, h, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨b', e1, e2⟩ := Option.bind_eq_some_iff.1 e
    have := foldlM_keeps I step l (k + 1) b' r (step k b a b' h e1) e2
    rwa [Nat.add_right_comm] at this
theorem mapM_all {α β : Type} {f : α → Option β} {p : β → Prop} : ∀ {l : List α} {x}, (∀ a ∈ l, ∀ b, f a = some b → p b) → l.mapM f = some x → ∀ b ∈ x, p b
  | [], _, _, e => by cases e; nofun
  | a :: l, x, h, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact List.forall_mem_cons.2 ⟨h a (.head _) b e1, mapM_all (fun a ha => h a (.tail _ ha)) e2⟩
theorem drawsP_length {f n x} (h : drawsP f n = some x) : x.length = n := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact Glaze.draws_length e
theorem drawsQ_length' {f n x} (h : drawsQ f n = some x) : x.length = n := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact Glaze.draws_length e
theorem padP_length {π : Pairs} {l ps v x} (h : π.padP l ps v = some x) : x.length = v.length :=
  foldlM_keeps (fun _ (b : List F) => b.length = v.length) (fun _ b o b' hb e => by
    obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [List.length_zipWith, drawsP_length e', min_self, hb]) _ 0 _ _ rfl h
theorem packMod_length (v : List F) : (packMod v).length = (v.length * 44 + 7) / 8 := by simp [packMod, pack, bitsOf_P]
variable {a : Ask} {π : Pairs} {key dg : Bytes}
theorem padFor_length {h x y} (e : padFor a π key dg h x = some y) : y.length = x.length := by
  unfold padFor at e
  obtain ⟨pad, -, e⟩ := Option.bind_eq_some_iff.1 e
  refine foldlM_keeps (fun _ (b : List F) => b.length = x.length) (fun _ b o b' hb e => ?_) _ 0 _ _ rfl e
  dsimp only at e
  split at e <;> (obtain ⟨K, -, e⟩ := Option.bind_eq_some_iff.1 e; cases e; simpa using hb)
theorem bang_le {x : List (List F)} {B} (h : ∀ y ∈ x, y.length ≤ B) (i : ℕ) : x[i]!.length ≤ B := by
  by_cases c : i < x.length
  · rw [getElem!_pos x i c]; exact h _ (List.getElem_mem _)
  · rw [getElem!_neg x i c]; exact Nat.zero_le _
theorem handOver_length (hN : a.N ≤ 32) {v y} (hv : ∀ x ∈ v, x.length ≤ 2 ^ 16) (e : handOver a π key dg v = some y) : y.1.length ≤ 2 ^ 25 := by
  unfold handOver at e
  obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
  have hx := mapM_all (p := fun y => y.length ≤ 2 ^ 16) (fun h _ b e => by rw [padFor_length e]; exact bang_le hv h) e1
  have := foldlM_keeps (fun k (b : Bytes × List F) => b.1.length ≤ k * 2 ^ 20) (fun k b h b' hb e => by
    obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    have := bang_le hx h
    simp only [List.length_append, packMod_length, List.length_zipWith]
    omega) _ 0 _ _ (by simp) e
  have : (a.others π.place).length ≤ 32 := (List.length_erase_le ..).trans (by simpa using hN)
  omega
theorem lift_length [moulin_core.Ext] {v y} (e : lift a π key dg v = some y) :
    y.1.length = (v.length * 44 + 7) / 8 ∧ y.2.length = (a.dealtBy π.place).length := by
  obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨by rw [packMod_length, padP_length e', addAt_length], by simp [Draws.chain]⟩
theorem deal_length (hN : a.N ≤ 32) {o w y} (hw : w.length ≤ 143360) (e : deal a π dg o w = some y) : y.1.length ≤ 2 ^ 27 := by
  unfold deal at e
  obtain ⟨values, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have := foldlM_keeps (fun k (b : Bytes × List ZQ × ℕ) => b.1.length ≤ k * 2 ^ 22) (fun k b j b' hb e => by
    have key : ∀ (s : Option (List ZQ)) (g : List ZQ → Bytes → Bytes × List ZQ × ℕ), (∀ x y, (g x y).1 = b.1 ++ y) →
        (s >>= fun added => if j ≠ π.place ∧ ¬ a.Near π.place j then
          ((drawsQ (between π dg "glaze-lasting/deal-cover" π.place j) w.length).map fun c => packZ (List.zipWith (· + ·) values[b.2.2]! c)) >>= fun sent => pure (g added sent)
          else (some [] : Option Bytes) >>= fun sent => pure (g added sent)) = some b' → b'.1.length ≤ (k + 1) * 2 ^ 22 := fun s g hg e => by
      obtain ⟨added, -, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      · obtain ⟨sent, e1, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨c, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
        cases e
        have := drawsQ_length' e2
        simp only [hg, List.length_append, packZ_length, List.length_zipWith]; omega
      · cases e; rw [hg, List.append_nil]; exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
    dsimp only at e
    split at e
    · exact key _ (fun x y => (b.1 ++ y, _, _)) (fun _ _ => rfl) e
    · split at e <;> exact key _ (fun x y => (b.1 ++ y, _, _)) (fun _ _ => rfl) e) _ 0 _ _ (by simp) e1
  simp only [List.length_range] at this ⊢
  omega

end Refine.GlazeLasting.Setup
