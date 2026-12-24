import Refine.MoulinHelpedSealed.Proof.FormatsTags
/-! # Lengths of messages -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Classical Finset Function Common MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (Mac)
open Refine.Helped (Tables Here RoundOk Flies Sound isListed isTagged partyList)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {X : Tables} {H : Here G} {f : Face G} {N : Setting G V} {t : MoulinHelped.Task G} {i j : Party G}
  {x : Cut G} {c p : Bytes} {d : ℕ} {g : MoulinHelped.Field G} {l : Link G}

theorem packing_forms (t : MoulinHelped.Task G) (i : Party G) (n : ℕ) (b b' : Message G) : (packing t i n b).map (·.1) = (packing t i n b').map (·.1) := by
  unfold packing; split <;> simp
theorem length_flat {α : Type} (L : List α) (u : α → Bytes) (n : ℕ) (h : ∀ a ∈ L, (u a).length = n) : (L.flatMap u).length = n * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons]; ring
theorem packed_length (t : MoulinHelped.Task G) (i : Party G) (n : ℕ) (b : Message G) :
    ((packing t i n b).flatMap fun x => MoulinHelped.pack [x.1] x.2).length = (((packing t i n {}).map (·.1)).map fun y => Form.size [y]).sum := by
  rw [← packing_forms t i n b, List.length_flatMap, List.map_map]
  exact congrArg _ (List.map_congr_left fun x _ => Byte.pack_length ..)
/-- The bytes of a party's part of a field, where o bytes go to the coordinator alone. -/
def partSize (t : MoulinHelped.Task G) (i : Party G) (o : ℕ) : MoulinHelped.Field G → ℕ
  | g@(.deal d) => (dealForm t d).size * (g.targets t i).length
  | .packed n => (((packing t i n {}).map (·.1)).map fun y => Form.size [y]).sum
  | .sum _ x => if t.receivers = ∅ then x.size else if i ∈ t.parties then MoulinHelped.Form.size (x.take 2) else MoulinHelped.Form.size (x.drop 2)
  | .toCoordinator _ x => x.size
  | .octets _ => o
  | g@(.batched _ x) => Form.size [x] + 32 * (g.targets t i).length
  | g@(.echo ..) => (g.entry t i).size + 32 * (g.targets t i).length
  | g => (g.entry t i).size
theorem body_size (l : Link G) (b : Message G) (o : Bytes) (tags : Party G → Mac) : (body l b o tags).length =
    ((l.fields.filter (l.party ∈ ·.senders l.task)).map (partSize l.task l.party o.length)).sum := by
  rw [body, List.length_flatMap]
  refine congrArg _ (List.map_congr_left fun g _ => ?_)
  have tg (L : List (Party G)) : (L.flatMap fun j => List.ofFn (tags j)).length = 32 * L.length := length_flat _ _ _ fun _ _ => List.length_ofFn
  cases g
  case deal => exact length_flat _ _ _ fun _ _ => Byte.pack_length ..
  case packed => exact packed_length ..
  case octets => rfl
  case sum => simp only [partSize]; split_ifs <;> exact Byte.pack_length ..
  case batched => exact List.length_append.trans (congrArg₂ _ (Byte.pack_length ..) (tg _))
  case echo => exact List.length_append.trans (congrArg₂ _ (Byte.pack_length ..) (tg _))
  all_goals exact Byte.pack_length ..
theorem body_length (l : Link G) (b b' : Message G) {o o' : Bytes} (tags tags' : Party G → Mac)
    (h : ∀ S, .octets S ∈ l.fields → l.party ∈ S → o.length = o'.length) : (body l b o tags).length = (body l b' o' tags').length := by
  rw [body_size, body_size]
  refine congrArg _ (List.map_congr_left fun g hg => ?_)
  obtain ⟨hg, sn⟩ := List.mem_filter.1 hg
  cases g <;> first | rfl | exact h _ hg (of_decide_eq_true sn)
theorem sum_filter_le {α : Type} (L : List α) (q : α → Bool) (u : α → ℕ) : ((L.filter q).map u).sum ≤ (L.map u).sum :=
  (List.filter_sublist.map u).sum_le_sum fun _ _ => Nat.zero_le _
theorem round_fits (hb : t matches .batch ..) (h : Sound t) {n o : ℕ} (hn : 2 ≤ n) (ho : o ≤ 2048) (i : Party G) :
    ((t.rounds.getD n []).map (partSize t i o)).sum ≤ 2 ^ 25 - 48 := by
  by_cases c : t.rounds.length ≤ n
  · rw [List.getD_eq_default _ _ c]; simp
  have k := h.lengths; have tr := h.attempts_le; have ol := h.olds_le
  have e1 : (t.partyList.erase i).length ≤ 128 := List.length_erase_le.trans ol
  have e2 : ((Packed.dealtTo t true).erase i).length ≤ 128 := List.length_erase_le.trans (by
    rw [Packed.dealtTo, if_pos rfl, length_sort]; exact (Refine.Helped.Sound.holders_le t).trans ol)
  have sg : (8 + 8 * #t.signers) * t.attempts ≤ 1032 * 32 := Nat.mul_le_mul (by have := Task.keepers_le h.setup h.task; omega) tr
  have g2 := Refine.Helped.groups_le t 2816
  rcases et : t with _ | ⟨S, key, K, _ | k', w, T⟩ | _
  · rw [et] at hb; cases hb
  rotate_left 2
  · rw [et] at hb; cases hb
  on_goal 1 =>
    have hK : K ≤ 32 := by rw [et] at tr; exact tr
    replace sg : (8 + 8 * #t.signers) * K ≤ 1032 * 32 := by rwa [show t.attempts = K by rw [et]; rfl] at sg
  on_goal 2 =>
    have hK : K ≤ 32 := by rw [et] at tr; exact tr
    have ok : Packed.Ok t := ⟨h.setup, h.task, by rw [et]; simp [Task.slots]⟩
    have F := ok.facts
    have kk := (Packed.sized ok).check.2.2.2
    have ca := F.cands_le.1
    have cl := F.claims
    have op (m : ℕ) (hm : 4 ≤ m ∧ m ≤ 11) : Packed.openedIn t m ≤ 2 ^ 22 :=
      (single_le_sum (f := Packed.openedIn t) (fun _ _ => Nat.zero_le _) (mem_Icc.2 hm)).trans (by omega)
    have o3 : Packed.openedIn t 3 ≤ 2 ^ 21 := by simp [Packed.openedIn, Packed.ahead, Packed.zeroed]; omega
    have o4 := op 4 (by omega); have o5 := op 5 (by omega); have o6 := op 6 (by omega); have o7 := op 7 (by omega)
    have o8 := op 8 (by omega); have o9 := op 9 (by omega); have o10 := op 10 (by omega); have o11 := op 11 (by omega)
  all_goals
    have rc : t.receivers = ∅ := by rw [et]; rfl
    generalize e : (MoulinHelped.Task.batch S key _ : MoulinHelped.Task G).rounds.getD n [] = F'
    rw [← et]
    rw [et] at c
    simp only [Task.rounds, checkRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, ← et] at c e
    have : n < 20 := by omega
    interval_cases n <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at e <;> subst e <;>
      simp only [partSize, rc, Field.entry, Field.targets, packing, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append,
        ne_eq, List.append_nil, not_false_eq_true, if_true, Bool.false_eq_true, if_false, ite_self, Nat.reduceEqDiff] <;>
      first | omega | (split_ifs <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bool.false_eq_true, if_false, if_true] <;> omega)
theorem after_batch (hb : t matches .batch ..) : t.afterCommit matches .batch .. := by
  rcases t with _ | ⟨S, key, K, _ | k', w⟩ | _ <;> first | rfl | cases hb
/-- A message of a sealed round fits its stream. -/
theorem body_fits (hb : t matches .batch ..) (h : Sound t) (hd : 2 ≤ d) (i : Party G) :
    (body (linkAt t d i) {} (List.replicate (64 * t.audits) 0) 0).length ≤ 2 ^ 25 - 48 := by
  have := h.audits_le
  rw [body_size, linkAt_task, linkAt_party, linkAt_fields, List.length_replicate]
  refine (sum_filter_le ..).trans ?_
  unfold roundAt
  dsimp only
  split_ifs
  · exact round_fits (after_batch hb) h.after (by omega) (by omega) i
  · exact round_fits hb h hd (by omega) i
/-- The code of an inner message is its body, if the seeds that it shows have the length of the audit. -/
theorem code_eq {past : List (Broadcast G)} (hb : t matches .batch ..) (h : Sound t) (hd : past ≠ []) (y : Inner G)
    (hs : ∀ S, .octets S ∈ (roundAt t (past.length + 1)).2 → i ∈ S → ((List.finRange 64).flatMap fun c => (y.2.1 c).elim [] List.ofFn).length = 64 * t.audits) :
    List.ofFn (N.wire.code t i past y) =
      body (linkAt t (past.length + 1) i) y.1 ((List.finRange 64).flatMap fun c => (y.2.1 c).elim [] List.ofFn) y.2.2 ∧
    48 + (List.ofFn (N.wire.code t i past y)).length ≤ 2 ^ 25 := by
  refine ⟨?_, by rw [List.length_ofFn]; exact N.wire.fits ..⟩
  have e : N.wire.size t i past = (body (linkAt t (past.length + 1) i) y.1 ((List.finRange 64).flatMap fun c => (y.2.1 c).elim [] List.ofFn) y.2.2).length :=
    (min_eq_left (body_fits hb h (by have := List.length_pos_iff.2 hd; omega) i)).trans
      (body_length _ _ _ _ _ fun S a b => by rw [List.length_replicate]; exact (hs S a b).symm)
  refine List.ext_getElem (by rw [List.length_ofFn, e]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2
/-- The seeds of a set of places below 64, in rising order. -/
theorem seeds_eq (A : Finset ℕ) (hA : ∀ c ∈ A, c < 64) (seeds : Fin 64 → Dig) (v : Fin 64 → Option Dig) (hv : ∀ c, v c = if c.val ∈ A then some (seeds c) else none) :
    ((List.finRange 64).flatMap fun c => (v c).elim [] List.ofFn) = (A.sort (· ≤ ·)).flatMap (fun c => List.ofFn (nth seeds c)) ∧
    ((List.finRange 64).flatMap fun c => (v c).elim [] List.ofFn).length = 64 * #A := by
  have s : A.sort (· ≤ ·) = ((List.finRange 64).filter (·.val ∈ A)).map (·.val) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (A.pairwise_sort _) ?_ ?_
    · exact List.pairwise_map.2 (((List.pairwise_le_finRange 64).filter _).imp fun h => h)
    · refine (List.perm_ext_iff_of_nodup (A.sort_nodup _) (((List.nodup_finRange 64).filter _).map Fin.val_injective)).2 fun c => ?_
      simp only [mem_sort, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun m => ⟨⟨c, hA c m⟩, m, rfl⟩, fun ⟨_, m, e⟩ => e ▸ m⟩
  have e : ((List.finRange 64).flatMap fun c => (v c).elim [] List.ofFn) = (A.sort (· ≤ ·)).flatMap (fun c => List.ofFn (nth seeds c)) := by
    rw [s, List.flatMap_map]
    generalize List.finRange 64 = L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, ih, hv, List.filter_cons]
      by_cases m : a.val ∈ A
      · simp only [m, if_true, decide_true, List.flatMap_cons, Option.elim, nth, a.2, dif_pos]
      · simp only [m, if_false, decide_false, Bool.false_eq_true, Option.elim, List.nil_append]
  exact ⟨e, by rw [e, length_flat _ _ 64 fun _ _ => List.length_ofFn, length_sort]⟩
end Refine.MoulinHelpedSealed
