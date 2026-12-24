import MoulinHelped.Proof.Blame.Batch
import MoulinHelped.Proof.Packed.BoundWiden
import MoulinHelped.Proof.Packed.LifeOn
import MoulinHelped.Proof.Selection.Sure
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {ρ : ℕ} {L K : Finset (Party G)} {p p' : Selector G} {S : List (Party G)} {y : Finding G}

def Selector.after (ρ : ℕ) (p : Selector G) (z : Search G) (b : Bool) : Selector G :=
  if b then { (p.pick ρ z).1 with failed := false } else (p.pick ρ z).1
inductive Lived (ρ : ℕ) : Selector G → List (List (Party G) × Finding G) → Selector G → Prop
  | stop (p : Selector G) : Lived ρ p [] p
  | well {p p' : Selector G} {l} (z : Search G) (b : Bool) : Lived ρ (p.after ρ z b) l p' → Lived ρ p l p'
  | fails {p p' : Selector G} {l} {W : List (Party G)} {y : Finding G} (z : Search G) (b : Bool) :
      (p.pick ρ z).2 = some W → Lived ρ ((p.after ρ z b).note ρ W y) l p' →
      Lived ρ p ((if y.misfit.isSome then W else ((p.pick ρ z).1.widen ρ W).1, y) :: l) p'
theorem History.after {n} (h : History ρ L K n p) (z b) : History ρ L K n (p.after ρ z b) := by
  cases b
  · exact .picks z h
  · exact .signs (.picks z h)
theorem History.noted {n} {W : List (Party G)} (h : History ρ L K n p) (z b) (hW : (p.pick ρ z).2 = some W)
    (hy : y.Sound ρ L K (if y.misfit.isSome then W else ((p.pick ρ z).1.widen ρ W).1)) :
    History ρ L K (n + if y.Nonempty then 1 else 0) ((p.after ρ z b).note ρ W y) := by
  obtain ⟨hA, -⟩ := Bound.pick_prefix hW
  obtain ⟨hWS, hSA⟩ := Bound.widen_between (ρ := ρ) (p.pick ρ z).1 hA
  have lo : W <+: (if y.misfit.isSome then W else ((p.pick ρ z).1.widen ρ W).1) := by split_ifs; exacts [List.prefix_refl _, hWS]
  have hi : (if y.misfit.isSome then W else ((p.pick ρ z).1.widen ρ W).1) <+: (p.pick ρ z).1.allowed := by
    split_ifs; exacts [hA, hSA]
  have mis (e : y.misfit.isSome) : (if y.misfit.isSome then W else ((p.pick ρ z).1.widen ρ W).1) = W := if_pos e
  split_ifs with s
  · cases b
    · exact .fails z (p.pick ρ z).1.failed h hW lo hi (Finding.Fair.on ⟨hy, s⟩ mis)
    · exact .fails z false h hW lo hi (Finding.Fair.on ⟨hy, s⟩ mis)
  · obtain ⟨a, b', c, d⟩ := y
    simp only [Finding.Nonempty, not_or, ne_eq, not_not, Option.not_isSome_iff_eq_none] at s
    obtain ⟨rfl, rfl, rfl, rfl⟩ := s
    cases b <;> exact .chance z h hW
theorem Lived.life {l n} (h : Lived ρ p l p') (h₀ : History ρ L K n p) (hl : ∀ x ∈ l, x.2.Sound ρ L K x.1) :
    History ρ L K (n + l.countP (·.2.Nonempty)) p' := by
  induction h generalizing n with
  | stop p => exact h₀
  | well z b _ ih => exact ih (h₀.after z b) hl
  | fails z b hS _ ih =>
    have := ih (h₀.noted z b hS (hl _ List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.countP_cons]
    convert this using 1
    simp only [decide_eq_true_eq]
    omega

theorem pick_size {z : Search G} (h : p.Inv ρ L) (hS : (p.pick ρ z).2 = some S) : G.minBatch ρ ≤ #S.toFinset := by
  have nd := ((pickInv G ρ L p z h).2.1 S hS).1
  obtain ⟨j, U, -, hU, -, e⟩ := pick_spec hS
  set out := (p.prep ρ).outOf ρ z
  set whole := (apart (among (p.prep ρ).disputes out)).take j
  have h1 := ((z.least _ _).1 U hU).2
  have h2 := ends_card whole fun e he => (h.pairs e (by
    rw [← prep_pairs ρ p]; exact (among_sublist _ _).subset ((apart_sublist _).subset (List.mem_of_mem_take he)))).1
  have h3 : whole.length ≤ j := List.length_take_le _ _
  have h4 := le_card_sdiff (out ∪ U ∪ whole.foldr (· ∪ ·) ∅) (G.members ρ)
  have h5 := card_union_le (out ∪ U) (whole.foldr (· ∪ ·) ∅)
  have h6 := card_union_le out U
  rw [List.toFinset_card_of_nodup nd, e]
  unfold places at h1
  split_ifs
  · rw [length_sort]; omega
  · rw [List.length_take, length_sort]; omega
theorem Finding.Sound.congr {S' : List (Party G)} (h : y.Sound ρ L K S) (e : S.toFinset = S'.toFinset) : y.Sound ρ L K S' := by
  have m (i : Party G) : i ∈ S ↔ i ∈ S' := by rw [← List.mem_toFinset, e, List.mem_toFinset]
  simpa only [Finding.Sound, ← e, ← m] using h
theorem Finding.Sound.grow {K' : Finset (Party G)} (h : y.Sound ρ L K S) (e : K ⊆ K') : y.Sound ρ L K' S :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, fun i hi => ⟨(h.2.2.1.2 i hi).1, e (h.2.2.1.2 i hi).2⟩⟩, h.2.2.2⟩
theorem Finding.Sound.on (h : y.Sound ρ L K S) (hS : ∀ i ∈ S, i ∈ G.members ρ) : y.Sound ρ (L ∩ G.members ρ) (K ∩ G.members ρ) S := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨fun i hi => ⟨(h1 i hi).1, mem_inter.2 ⟨(h1 i hi).2, hS i (h1 i hi).1⟩⟩, fun e he => ⟨(h2 e he).1, (h2 e he).2.1, fun d => ?_⟩,
    ⟨h3, fun i hi => ⟨(h4 i hi).1, mem_inter.2 ⟨(h4 i hi).2, hS i (h4 i hi).1⟩⟩⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi, hl⟩ := not_disjoint_iff.1 (h2 e he).2.2
    exact disjoint_left.1 d hi (mem_inter.2 ⟨hl, hS i (List.mem_toFinset.1 ((h2 e he).2.1 hi))⟩)
  · have : S.toFinset \ (L ∩ G.members ρ) = S.toFinset \ L := by
      ext i; simp only [mem_sdiff, mem_inter, List.mem_toFinset]; exact and_congr_right fun hi => by simp [hS i hi]
    rw [this]; exact h5 x hx

variable {g : Oracles} {z : St (later G g)} {m : CoordRuns G}
theorem life_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (key : KeyInfo) {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (u : ℕ → MoulinMajority.Vals)
    (n : ℕ) (hz : Reached g z) (hp : p.Inv key.committee G.corrupt) :
    Gives (strict G g) (lifetime key k n p) m z fun y m' z' => Bad g key u z' ∨ m.Le m' ∧ Lived key.committee p y.2 y.1 ∧
      ∀ x ∈ y.2, (∀ i ∈ x.1, i ∈ G.members key.committee) ∧ x.2.Sound key.committee G.corrupt (G.corrupt ∪ m'.missed) x.1 := by
  have hC : #(G.corrupt ∩ G.members key.committee) ≤ G.f key.committee := by rw [inter_comm]; exact (hG.2 _).2.1
  induction n generalizing p z m with
  | zero => exact Gives.pure (.inr ⟨.refl m, .stop p, nofun⟩)
  | succ n ih =>
    rw [lifetime]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have h₁ := reached_steady.free hf hz
    split
    · rename_i p₁ i W e
      have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
      have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
      obtain ⟨inv, picked, -⟩ := pickInv G key.committee G.corrupt p a.search hp
      have pk := picked _ e2
      obtain ⟨hA, hnd, -, hon⟩ := Bound.pick_prefix e2
      have hsize := pick_size hp e2
      have hndW : (i :: W).Nodup := hnd.sublist hA.sublist
      have fits := Bound.chosen_fits hG (ρ := key.committee) a.signers hndW (fun j hj => hon j (hA.subset hj)) (by
        rw [← List.toFinset_card_of_nodup hndW]; exact (le_max_left _ _).trans hsize)
      have ok : (Task.batch (i :: W).toFinset key ⟨if p₁.failed then 4 else k, 0, 0, chosenSigners key.committee (i :: W) a.signers⟩).Ok :=
        ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, ⟨hsize, fits.1, fits.2⟩, by
          dsimp only; split_ifs
          exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
      subst e1
      obtain ⟨okw, keep, -⟩ := Bound.widen_task hG e2 ok
      obtain ⟨hWS, hSA⟩ := Bound.widen_between (ρ := key.committee) (p.pick key.committee a.search).1 hA
      generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep hWS hSA ⊢
      rcases sw with ⟨S, k', w⟩
      dsimp only at okw keep hWS hSA ⊢
      have hi : k' ≠ 0 → i ∈ (Task.batch S.toFinset key
          ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w, chosenSigners key.committee (i :: W) a.signers⟩).holders :=
        fun _ => by rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
      refine Gives.bind ((batch_rule hG hρ okw h₁ i hi n u).both reached_steady h₁ fun ⟨y, b⟩ m₂ z₂ h₂ h => ?_)
      rcases h with h | ⟨le, h⟩
      · exact Gives.steady (bad_steady key u) h fun _ _ _ h => .inl h
      have inv' : (p.after key.committee a.search b).Inv key.committee G.corrupt := by cases b; exacts [inv, inv.failed false]
      have pk' : Picked key.committee (p.after key.committee a.search b) (i :: W) := by cases b <;> exact pk
      rcases y with _ | y
      · refine Gives.bind ((ih (p := p.after key.committee a.search b) h₂ inv').mono fun r m₃ z₃ h₃ => Gives.pure ?_)
        exact h₃.imp_right fun h₃ => ⟨le.trans h₃.1, .well _ b h₃.2.1, h₃.2.2⟩
      · have hy : y.Sound key.committee G.corrupt (G.corrupt ∪ m₂.missed) (if y.misfit.isSome then i :: W else S) := by
          have h' := h y rfl
          unfold Finding.HoldsIn at h'
          rw [Task.after_home] at h'
          by_cases hm : y.misfit.isSome
          · rw [if_pos hm] at h' ⊢
            exact h'.congr (by rw [list_toFinset, Task.after_old, keep])
          · rw [if_neg hm] at h' ⊢
            exact h'.congr (sort_toFinset _ _)
        have inv'' : ((p.after key.committee a.search b).note key.committee (i :: W) y).Inv key.committee G.corrupt := by
          have hm : y.misfit.isSome → (if y.misfit.isSome then i :: W else S) = i :: W := fun e => if_pos e
          rw [note_set key.committee _ _ hm]
          have lo : i :: W <+: (if y.misfit.isSome then i :: W else S) := by split_ifs; exacts [List.prefix_refl _, hWS]
          have hi' : (if y.misfit.isSome then i :: W else S) <+: (p.pick key.committee a.search).1.allowed := by
            split_ifs; exacts [hA, hSA]
          have pkS := (drawn_of e2 lo hi' hm).picked hp
          have pkS' : Picked key.committee (p.after key.committee a.search b) (if y.misfit.isSome then i :: W else S) := by
            cases b <;> exact pkS
          exact noteInv G _ _ _ _ _ _ hG hC inv' pkS' hy
        refine Gives.bind ((ih (p := (p.after key.committee a.search b).note key.committee (i :: W) y) h₂ inv'').mono
          fun r m₃ z₃ h₃ => Gives.pure ?_)
        refine h₃.imp_right fun h₃ => ⟨le.trans h₃.1, ?_, fun x hx => ?_⟩
        · have lv := Lived.fails (ρ := key.committee) a.search b e2 h₃.2.1
          rwa [hw] at lv
        rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨fun j hj => ?_, hy.grow (union_subset_union_right h₃.1.2.2)⟩
          dsimp only at hj
          split_ifs at hj
          · exact (pk.2.1 j hj).1
          · exact hon j (hSA.subset hj)
        · exact h₃.2.2 x hx
    · exact Gives.pure (.inr ⟨.refl m, .stop p, nofun⟩)

end MoulinHelped
