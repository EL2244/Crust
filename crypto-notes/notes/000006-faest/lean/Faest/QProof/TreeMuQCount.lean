import Faest.QProof.TreeMuQ
import Faest.Proof.OwPrpInst
/-! The number of PRP queries. -/
namespace Faest
open Prog hiding pure bind
open OwPrp

namespace Ctx
variable {C : Ctx} {d : Nat}

theorem atMost_qPrpHandler (J : Nat) (q) (n : Nat) {m : Nat}
    (h : (C.isNew q = true → C.NoSlot J n) ∨ C.badNew m q = false) :
    (C.qPrpHandler J q n).AtMost QPrpQ.isPrp m := by
  cases q with
  | ro q => exact fun _ => trivial
  | new mu sets =>
    rw [qPrpHandler_new]
    intro i a
    have : AtMost (fun _ => true) (C.blocksP J n (a.setWidth 128) sets) m := by
      refine pr_atMost_mapList_once (P := fun sc => sc.2 = J - n * C.P.tau) (fun sc _ hp => ?_)
        (fun sc hsc => ?_) (pr_zipIdx_once _ _)
      · rw [ite_eq_right fun e : _ ∧ _ => hp (by omega)]
        split
        · exact atMost_unifSet _
        · exact fun _ => trivial
      · split
        · exact (atMost_unifSet _).mono (Nat.zero_le _)
        · split
          · rename_i e
            rcases h with h | h
            · exact absurd e.1 (h rfl _ e.2)
            · refine (atMost_mapList (n := 1) fun tj _ => atMost_ask _).mono ?_
              simpa using (length_le_of_ok h).2 _ (List.fst_mem_of_mem_zipIdx hsc)
          · exact fun _ => trivial
    exact (AtMost.lift (S := PrpSig) (p' := QPrpQ.isPrp) (g := C.inj)
      (fun x => atMost_ask (S := C.QPrpSig) (p := QPrpQ.isPrp) (.prp x)) this).map _

theorem all_qPrpHandler (J : Nat) (q) (n : Nat) :
    All (fun r => r.2 = n + if C.isNew q then 1 else 0) (C.qPrpHandler J q n) := by
  cases q with
  | ro q => exact fun _ => rfl
  | new mu sets =>
    rw [qPrpHandler_new]
    exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ =>
      all_bind.2 (all_of_forall (fun _ => rfl) _)) _)) _)

theorem q_bind_on {S : Sig} {m : Nat} {α β : Type} {p : S.Q → Bool} {P : α → Prop} {a : Prog S α}
    {f : α → QProg S m d β} {n n' : Nat} (h : a.AtMost p n) (hP : All P a)
    (hf : ∀ x, P x → (f x).AtMost p (fun _ => false) n') :
    ((QProg.ofProg a).bind f).AtMost p (fun _ => false) (n + n') := by
  induction a generalizing n with
  | pure x => exact (hf x hP).mono (by omega)
  | unif j k ih => exact fun i => ih i (h i) (hP i)
  | query q k ih =>
    rw [atMost_query] at h
    refine QProg.atMost_query.2 ⟨fun e => by have := h.1 e; omega, fun r => (ih r (h.2 r) (hP r)).mono ?_⟩
    split
    · rename_i e; have := h.1 e; omega
    · omega

theorem q_sim_prp {α : Type} {m : Nat} (J : Nat) (p : QProg C.MuSig C.P.M d α) (n b : Nat)
    (h : (C.Past J n ∧ b = 0) ∨ (b = m ∧ p.AtMost (C.badNew m) (fun _ => false) 0)) :
    (p.simulate (C.qPrpHandler J) (fun _ _ => none) n).AtMost QPrpQ.isPrp (fun _ => false) b := by
  induction p generalizing n b with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i n b (h.imp id fun h => ⟨h.1, h.2 i⟩)
  | gate U _ k ih => exact ih n b h
  | measure c k ih => exact fun i => ih i n b (h.imp id fun h => ⟨h.1, h.2 i⟩)
  | qquery x put _ k ih =>
    refine QProg.atMost_qquery.2 ?_
    simp only [QProg.touches_false, Bool.false_eq_true, ite_false, false_imp_iff, true_and]
    refine ih n b (h.imp id fun h => ⟨h.1, ?_⟩)
    simpa [QProg.touches_false] using (QProg.atMost_qquery.1 h.2).2
  | query q k ih =>
    rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩
    · exact q_bind_on (n := 0) (n' := 0) (atMost_qPrpHandler J q n (.inl fun _ => h _ (Nat.le_refl _)))
        (all_qPrpHandler J q n) fun r hr => ih _ _ _ (.inl ⟨fun n' hn => h n' (by omega), rfl⟩)
    · have ⟨h1, h2⟩ := QProg.atMost_query.1 h
      have hb : C.badNew b q = false := by
        cases e : C.badNew b q
        · rfl
        · exact absurd (h1 e) (by omega)
      simp only [hb, Bool.false_eq_true, ite_false] at h2
      by_cases hs : C.isNew q = true → C.NoSlot J n
      · simpa [QProg.simulate] using q_bind_on (n := 0) (atMost_qPrpHandler J q n (.inl hs))
          (all_qPrpHandler J q n) fun r _ => ih r.1 r.2 b (.inr ⟨rfl, h2 _⟩)
      · have ⟨hq, hs⟩ := Classical.not_imp.1 hs
        exact q_bind_on (n' := 0) (atMost_qPrpHandler J q n (.inr hb)) (all_qPrpHandler J q n)
          fun r hr => ih _ _ _ (.inl ⟨by rw [hr, ite_eq_left hq]; exact past_succ hs, rfl⟩)

theorem qPrpAdv_atMost {B : QProg C.MuSig C.P.M d Bool} {n}
    (hB : B.AtMost (C.badNew n) (fun _ => false) 0) (J : Nat) :
    (C.qPrpAdv B J).AtMost QPrpQ.isPrp (fun _ => false) n :=
  (q_sim_prp J B 0 n (.inr ⟨rfl, hB⟩)).map _

end Ctx
end Faest
