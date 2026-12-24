import MoulinMajority.Proof.AllKeys.ClashEndStep
import MoulinMajority.Proof.AllKeys.ClashFace
import MoulinMajority.Proof.AllKeys.ClashInv
open Common.Hop
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
open scoped ENNReal
variable {C : Caps} {g : (z : Ora) → z.Ans}

theorem clash_leaves {w : Plants} (a : Box.Output) {l : List KeyState} {L : Hop.Seen Ora.Ans} (h : Inv C g w (l, L)) :
    LeavesL g (fun r => r.1 = true → Apart Up.mark r.2 → ∃ i < C.keys, ∃ j < C.keys, testAt g i j w = 1)
      (clashLast a l) L := by
  unfold clashLast
  split
  · split
    · next _ κ m σ _ _ cls s runs shown pk T t hk =>
      obtain ⟨v, hv, hok, -⟩ := h.2.2 κ _ hk
      have hκ : κ < C.keys := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hk).1 h.1
      have hpk : pk = pkWith (g (.a (rhoOf v.2.1))) v := (hok.2.2 (pk, T) rfl).1
      refine leavesL_bind (leavesL_log _ h.2.1) fun r1 ⟨hc1, hs1⟩ => ?_
      refine leavesL_bind (Q := fun r => r = (muAt g pk m, ⟨.h (trAt g pk ++ m), g _⟩ :: ⟨.h pk.encode, g _⟩ :: r1.2))
        (leavesL_digest pk m r1.2 rfl) fun r2 hr2 => ?_
      subst hr2
      refine leavesL_bind (Q := fun r => r = (trAt g pk, ⟨.h pk.encode, g _⟩ :: ⟨.h (trAt g pk ++ m), g _⟩ ::
        ⟨.h pk.encode, g _⟩ :: r1.2)) (leavesL_map (leavesL_call_h pk.encode _ rfl)) fun r3 hr3 => ?_
      subst hr3
      refine leavesL_pure _ _ fun hb hap => ?_
      dsimp only at hb hap
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not] at hb
      obtain ⟨⟨ok, hmu⟩, hall⟩ := hb
      have aH : ∀ (x y : Bytes) (o o' : Out), (⟨.h x, o⟩ : (z : Ora) × z.Ans) ∈ (⟨.h pk.encode, g _⟩ ::
          ⟨.h (trAt g pk ++ m), g _⟩ :: ⟨.h pk.encode, g _⟩ :: r1.2 : Hop.Seen Ora.Ans) →
          (⟨.h y, o'⟩ : (z : Ora) × z.Ans) ∈ (⟨.h pk.encode, g _⟩ :: ⟨.h (trAt g pk ++ m), g _⟩ :: ⟨.h pk.encode, g _⟩ ::
            r1.2 : Hop.Seen Ora.Ans) → take 64 o = take 64 o' → x = y := fun x y o o' h1 h2 e => by
        have := hap _ h1 _ h2 e
        cases this; rfl
      have inL : ∀ a ∈ L, a ∈ (⟨.h pk.encode, g _⟩ :: ⟨.h (trAt g pk ++ m), g _⟩ :: ⟨.h pk.encode, g _⟩ ::
          r1.2 : Hop.Seen Ora.Ans) := fun a ha =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hs1 ha)))
      have cons : ∀ (y : Bytes) (o : Out), (⟨.h y, o⟩ : (z : Ora) × z.Ans) ∈ L → o = g (.h y) := fun y o hy => h.2.1 _ hy
      have lenT (p : PK) : (trAt g p).length = 64 := length_take64 _
      have hjK {j : ℕ} {k' : KeyState} (hj : l[j]? = some k') : j < C.keys :=
        lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hj).1 h.1
      by_cases hA : muAt g pk m ∈ musOf (l.map KeyState.tries)
      · obtain ⟨j, k', hj, hmu'⟩ := mem_musOf hA
        obtain ⟨v', hv', hok', hmus'⟩ := h.2.2 j k' hj
        obtain ⟨z, hz, ⟨o1, ho1⟩, m', ⟨o2, ho2⟩, hm⟩ := hmus' _ hmu'
        have e1 : trAt g pk ++ m = trAt g z.1 ++ m' :=
          aH _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) (inL _ ho2) (by rw [cons _ _ ho2]; exact hm)
        have e2 : trAt g pk = trAt g z.1 := (List.append_inj e1 (by rw [lenT, lenT])).1
        have e3 : pk.encode = z.1.encode := aH _ _ _ _ List.mem_cons_self (inL _ ho1) (by rw [cons _ _ ho1]; exact e2)
        by_cases ej : j = κ
        · subst ej; rw [hk] at hj; cases hj
          exact (hmu hmu').elim
        · have hz1 : z.1 = pkWith (g (.a (rhoOf v'.2.1))) v' := (hok'.2.2 z hz).1
          refine ⟨κ, hκ, j, hjK hj, testAt_one hv hv' (.inl ⟨Ne.symm ej, ?_⟩)⟩
          have := encode_rho e3; rw [hpk, hz1] at this; exact this
      · obtain ⟨j, k', hj, htr⟩ := mem_musOf (hall ok hA)
        obtain ⟨v', hv', hok', hmus'⟩ := h.2.2 j k' hj
        obtain ⟨z, hz, ⟨o1, ho1⟩, m', ⟨o2, ho2⟩, hm⟩ := hmus' _ htr
        have e1 : pk.encode = trAt g z.1 ++ m' := aH _ _ _ _ List.mem_cons_self (inL _ ho2) (by rw [cons _ _ ho2]; exact hm)
        have e2 : List.take 64 pk.encode = trAt g z.1 := take_encode (lenT _) e1
        have hz1 : z.1 = pkWith (g (.a (rhoOf v'.2.1))) v' := (hok'.2.2 z hz).1
        refine ⟨κ, hκ, j, hjK hj, testAt_one hv hv' (.inr ?_)⟩
        rw [← hpk, ← hz1]; exact e2
    · exact leavesL_pure _ _ nofun
  · exact leavesL_pure _ _ nofun
end MoulinMajority.AllKeys
