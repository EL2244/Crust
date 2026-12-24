import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Estimates.Repair.Model.Protocol
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Common
variable {Q Q' α β ι : Type} {R : Q → Type} {R' : Q' → Type} {n m k : ℕ}
def Cost (p : Prog Q R α) (n : ℕ) : Prop := Law.Calls (fun _ => true) p n
def CostO (p : OptionT (Prog Q R) α) (n : ℕ) : Prop := Cost p.run n
theorem Cost.le {p : Prog Q R α} (h : Cost p n) (l : n ≤ m) : Cost p m := Law.calls_mono h l
theorem CostO.le {p : OptionT (Prog Q R) α} (h : CostO p n) (l : n ≤ m) : CostO p m := Law.calls_mono h l
theorem Cost.any {p : Prog Q R α} (h : Cost p n) (c : Q → Bool) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have h1 : 1 ≤ n := h.1
    exact ⟨(Bool.toNat_le _).trans h1, fun r => Law.calls_mono (ih r (h.2 r)) (by have := Bool.toNat_le (c x); simp; omega)⟩
theorem cost_pure (a : α) : Cost (pure a : Prog Q R α) 0 := trivial
theorem cost_sample (p : PMF α) : Cost (sample p : Prog Q R α) 0 := calls_sample p
theorem cost_call (x : Q) : Cost (call x : Prog Q R (R x)) 1 := calls_one x
theorem cost_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Cost p n) (h' : ∀ a, Cost (f a) m) : Cost (p >>= f) (n + m) :=
  calls_add h h'
theorem cost_map {p : Prog Q R α} (f : α → β) (h : Cost p n) : Cost (f <$> p) n := calls_add (m := 0) h fun _ => trivial
theorem cost_ite {p p' : Prog Q R α} {b : Prop} {d : Decidable b} (h : Cost p n) (h' : Cost p' m) :
    Cost (@ite _ b d p p') (max n m) := by
  split_ifs
  exacts [h.le (le_max_left _ _), h'.le (le_max_right _ _)]
theorem cost_each {j : ℕ} {f : Fin j → Prog Q R α} (h : ∀ i, Cost (f i) n) : Cost (each j f) (j * n) := calls_each h
theorem cost_elim {o : Option ι} {p : Prog Q R α} {f : ι → Prog Q R α} (h : Cost p n) (h' : ∀ a, Cost (f a) m) :
    Cost (o.elim p f) (max n m) := by
  cases o
  exacts [h.le (le_max_left _ _), (h' _).le (le_max_right _ _)]
theorem cost_via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Cost p n) (hr : ∀ x, Cost (r x) k) :
    Cost (p.via r) (k * n) := calls_via h fun x => by simpa [Cost] using hr x
theorem cost_run {p : OptionT (Prog Q R) α} (h : CostO p n) : Cost p.run n := h
theorem costO_mk {p : Prog Q R (Option α)} (h : Cost p n) : CostO (OptionT.mk p) n := h
theorem costO_lift {p : Prog Q R α} (h : Cost p n) : CostO (OptionT.lift p) n := calls_add (m := 0) h fun _ => trivial
theorem costO_pure (a : α) : CostO (pure a : OptionT (Prog Q R) α) 0 := trivial
theorem costO_failure : CostO (failure : OptionT (Prog Q R) α) 0 := trivial
theorem costO_bind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : CostO p n) (h' : ∀ a, CostO (f a) m) :
    CostO (p >>= f) (n + m) := calls_optionBind h h'
theorem costO_map {p : OptionT (Prog Q R) α} (f : α → β) (h : CostO p n) : CostO (f <$> p) n :=
  calls_optionBind (m := 0) h fun _ => trivial
theorem costO_discard {p : OptionT (Prog Q R) α} (h : CostO p n) : CostO (discard p) n := costO_map _ h
theorem costO_else {p p' : OptionT (Prog Q R) α} (h : CostO p n) (h' : CostO p' m) : CostO (p <|> p') (n + m) :=
  calls_add (p := p.run) h fun | some _ => trivial | none => h'
theorem costO_ite {p p' : OptionT (Prog Q R) α} {b : Prop} {d : Decidable b} (h : CostO p n) (h' : CostO p' m) :
    CostO (@ite _ b d p p') (max n m) := by
  split_ifs
  exacts [h.le (le_max_left _ _), h'.le (le_max_right _ _)]
theorem costO_elim {o : Option ι} {p : OptionT (Prog Q R) α} {f : ι → OptionT (Prog Q R) α} (h : CostO p n)
    (h' : ∀ a, CostO (f a) m) : CostO (o.elim p f) (max n m) := by
  cases o
  exacts [h.le (le_max_left _ _), (h' _).le (le_max_right _ _)]
theorem costO_mapM {l : List ι} {f : ι → OptionT (Prog Q R) α} (hl : l.length ≤ k) (h : ∀ i, CostO (f i) n) :
    CostO (l.mapM f) (k * n) := Law.calls_mono (calls_optionMapM fun i _ => h i) (Nat.mul_le_mul_right _ hl)
theorem costO_forM {l : List ι} {f : ι → OptionT (Prog Q R) Unit} (hl : l.length ≤ k) (h : ∀ i, CostO (f i) n) :
    CostO (l.forM f) (k * n) := Law.calls_mono (calls_optionForM fun i _ => h i) (Nat.mul_le_mul_right _ hl)

variable {G : Setting}
theorem n_le : G.n ≤ G.width := Nat.le_add_right _ _
theorem len_parts {f : PieceSet G → Bool} : ((pieceSets G).filter f).length ≤ G.width :=
  (List.length_filter_le _ _).trans (Nat.le_add_left _ _)
theorem len_range {f : Party G → Bool} : ((List.finRange G.n).filter f).length ≤ G.width :=
  (List.length_filter_le _ _).trans (by simpa using n_le)
theorem len_parties : (parties G).length ≤ G.width := by simpa [parties] using n_le
theorem len_led (i : Party G) : (dealtBy i).length ≤ G.width := len_parts
theorem len_held (i : Party G) : (held i).length ≤ G.width := len_parts
theorem len_sent (i j : Party G) : (sent i j).length ≤ G.width := (List.length_filter_le _ _).trans (len_led i)
theorem len_above (i : Party G) : (above i).length ≤ G.width := len_range
theorem len_below (i : Party G) : (below i).length ≤ G.width := len_range
theorem len_others (i : Party G) : (others i).length ≤ G.width := len_range
theorem len_filter {l : List ι} {f : ι → Bool} (h : l.length ≤ k) : (l.filter f).length ≤ k := (List.length_filter_le _ _).trans h
theorem len_zip {l : List ι} {l' : List α} (h : l.length ≤ k) : (l.zip l').length ≤ k := by
  rw [List.length_zip]; exact (min_le_left _ _).trans h
end Rime.Estimates.Repair.Still.Keygen
