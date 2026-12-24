import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Model.Bytes.DepositPad
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.DepositPad
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind fixed_map)
open Moulin.Engine (nth)
variable {G : Setup} (f : Answers G) (l : Link G)

theorem fixed_list {ι β : Type} {p : ι → Low G β} {v : ι → β} (L : List ι) (h : ∀ i ∈ L, fixed f (p i) = .pure (v i)) :
    fixed f (L.mapM p) = .pure (L.map v) := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.mapM_cons, fixed_bind, h i List.mem_cons_self, PMF.pure_bind, fixed_bind,
      ih fun j m => h j (List.mem_cons_of_mem _ m), PMF.pure_bind]; rfl
theorem fixed_two {α β γ : Type} (F : α → β → γ) {p : Low G α} {q : Low G β} {a b} (h : fixed f p = .pure a) (h' : fixed f q = .pure b) :
    fixed f (F <$> p <*> q) = .pure (F a b) := by
  rw [seq_eq_bind_map, fixed_bind, fixed_map, h, PMF.pure_map, PMF.pure_bind, fixed_map, h', PMF.pure_map]
theorem named : Named := fun G f l => ⟨fun o i j => by
  let one (u : Use) (h : Bool) : Drawn := if u = .online then f (.inr (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h))
    else if o ∈ l.task.partners l.party then f (.inr (.draws (l.runs o) (l.streamId i j u h))) else 0
  refine ⟨fun u => (uses.map fun u n => (((one u false n : ℕ) : Fp), ((one u true n : ℕ) : Fq))).getD (uses.idxOf u) 0, ?_, ?_⟩
  · unfold Link.streamsFor; dsimp only
    rw [fixed_bind, fixed_list f uses fun u _ => fixed_two f _ (a := one u false) (b := one u true)
      (by simp only [one]; split_ifs <;> rfl) (by simp only [one]; split_ifs <;> rfl), PMF.pure_bind]; rfl
  · have m : Use.online ∈ uses := mem_toList.2 (mem_univ _)
    have lt := List.idxOf_lt_length_of_mem m
    show (uses.map _).getD _ 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
    funext n; simp only [one, if_true]; rfl,
  fun keys h => by unfold padOn padOver; simp only [(h _).1, (h _).2]⟩

def piece (y : Bytes) (j : Party G) : Vals := if l.party < j then nth (stream f (l.keys j) [y, l.task.part l.party, l.task.part j])
  else -nth (stream f (l.keys j) [y, l.task.part j, l.task.part l.party])
theorem nth_stream (n y) (k : ℕ) : nth (stream f n y) k = (((nth (f (.inr (.onlinePad n y false)) : Drawn) k : ℕ) : Fp),
    ((nth (f (.inr (.onlinePad n y true)) : Drawn) k : ℕ) : Fq)) := by
  unfold nth; split_ifs
  exacts [rfl, by simp; rfl]
theorem fixed_signed (y : Bytes) (j : Party G) : fixed f (l.signed y j) = .pure (piece f l y j) := by
  unfold Link.signed; dsimp only
  refine (fixed_two f _ rfl rfl).trans (congrArg _ (funext fun k => ?_))
  unfold piece; split_ifs with h
  · rw [min_eq_left h.le, max_eq_right h.le, one_mul, nth_stream]
  · rw [min_eq_right (not_lt.1 h), max_eq_left (not_lt.1 h), neg_one_mul, Pi.neg_apply, nth_stream]
theorem repads : Repads := fun G f l m => by
  show fixed f (l.repad false) = _
  unfold Link.repad
  rw [fixed_map, fixed_list f (v := fun j => piece f l l.ctx j - piece f l l.sid j) _ fun j _ => by
    rw [fixed_bind, fixed_signed, PMF.pure_bind, if_pos (.inl (by decide)), fixed_map, fixed_signed, PMF.pure_map], PMF.pure_map]
  refine congrArg _ ?_
  rw [← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset, sum_sub_distrib]
  unfold padOn padOver; rw [if_pos m, if_pos m]; rfl

theorem pack_two {a b : ℕ} {v v' : Vals} (h : cut (a, b) v = cut (a, b) v') : pack [(false, a), (true, b)] v = pack [(false, a), (true, b)] v' := by
  have one (k) (hk : k < a) : (v k).1 = (v' k).1 := by simpa [cut, hk] using congrArg (fun x : Vals => (x k).1) h
  have two (k) (hk : k < b) : (v k).2 = (v' k).2 := by simpa [cut, hk] using congrArg (fun x : Vals => (x k).2) h
  simp only [pack, span, skip, Bool.false_eq_true, if_false, if_true, zero_add]
  rw [sum_congr rfl fun k m => by rw [one k (mem_range.1 m)], sum_congr (s₁ := range b) rfl fun k m => by rw [two k (mem_range.1 m)]]
variable (t : Task G) (i : Party G) (p : ReadyBatch) (o : OutputShares)
theorem term_pad (e : Vals) : depositShare t i p (update o .pad (o .pad + e)) = cut (size t) (depositShare t i p o + e) := by
  have d : depositProducts t p (update o .pad (o .pad + e)) = depositProducts t p o := by
    unfold depositProducts attemptProducts macTimes macOf imaged authenticated; simp [update_of_ne]
  unfold depositShare; rw [d, update_self]
  funext k; simp only [cut, size, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | exact (add_assoc ..).symm
theorem cut_term : cut (size t) (depositShare t i p o) = depositShare t i p o := by
  unfold depositShare; funext k; simp only [cut, size]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
theorem deposits : Deposits := fun G l p o => by
  have one (e) : cut (size l.task) (depositShare l.task l.party p o + e) = cut (size l.task) (depositShare l.task l.party p (update o .pad (o .pad + e))) := by
    rw [cut_term, term_pad]
  refine ⟨fun e => pack_two (one e), fun y n e => ⟨{ sum := depositShare l.task l.party p o + l.owed }, ?_, ?_, ?_⟩⟩
  · unfold Link.deposits ready; dsimp only; rw [if_pos n, update_self]
  · rw [show y = o .pad + l.owed by rw [e]; abel, term_pad]
  · rw [show y = o .pad + l.owed by rw [e]; abel]; exact pack_two (one _)
end MoulinHelped.DepositPad
