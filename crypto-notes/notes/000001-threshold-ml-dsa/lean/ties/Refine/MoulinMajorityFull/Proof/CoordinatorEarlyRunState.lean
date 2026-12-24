import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyFirst
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN gots typed seedsAt)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {X : Tables} {t : MoulinMajority.Task G} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G} {p : PreCommit G (PrepResult G)}

abbrev first (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) : Link G := { bareLink t 0 i with parts := parts }
def Flew (X : Tables) (t : MoulinMajority.Task G) (n : ℕ) (e : Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G) : Prop :=
  e.1.task = t ∧ e.1.n = n ∧ e.1.attempts = 0 ∧ Fitted e.1 e.2.1 ∧
    ∃ word, WordFits e.1 word ∧ e.2.2.1 = ByteBlame.formReply e.1 e.2.1 word ∧ e.2.2.2 = (took X e.1 e.2.2.1).2.1
structure Stood (X : Tables) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (l : Link G) (p : PreCommit G (PrepResult G)) : Prop where
  (task : l.task = t) (party : l.party = i) (n : l.n = h.length) (attempts : l.attempts = 0) (start : l.start = 0) (parts' : l.parts = parts)
  (live : l.live = 0) (taken : l.taken = 0)
  (nu : 2 ≤ h.length → l.ditherSalt ≠ []) (sid : ∀ e ∈ h.head?, l.sid = X.hashed "rid" (parts ++ sixties e.2.2.1.common))
  (each : ∀ n e, h[n]? = some e → Flew X t n e) (flow : p = (t.plan.party t i).after (gots h))
theorem took_sid (v) : (took X l v).1.sid = if l.n = 0 then X.hashed "rid" (l.parts ++ l.task.partyList.map
    ((l.cut v.common (v.own l.party)).getD ⟨[], []⟩).bytes) else l.sid := rfl
theorem took_two {v l' r x} (ev : Evals X (taking l v) (l', r, x)) : l' = (took X l v).1 ∧ r = (took X l v).2.1 :=
  ⟨congrArg (·.1) (took_eq ev), congrArg (·.2.1) (took_eq ev)⟩
theorem took_nu (v) : (took X l v).1.ditherSalt = if l.n + 1 = 2 then ((l.cut v.common (v.own l.party)).getD ⟨[], []⟩).word else l.ditherSalt := rfl
theorem sid_first (hb : Plain l.task) (tr : l.attempts = 0) (n0 : l.n = 0) {m word} (fit' : Fitted l m) (wf : WordFits l word) :
    (took X l (ByteBlame.formReply l m word)).1.sid = X.hashed "rid" (l.parts ++ sixties (ByteBlame.formReply l m word).common) := by
  obtain ⟨a, b⟩ := nonces_eq (word := word) hb tr fit' n0
  rw [took_sid, if_pos n0, List.map_congr_left fun j u => bytes_first hb tr fit' n0 wf (mem_olds.1 u), a, sixties_flatten b]
theorem stood (hb : Plain t) (c : Chron X (first t i parts) h l p) : Stood X t i parts h l p := by
  induction c with
  | start => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, (PartySteps.after_nil _).symm⟩
  | @step h l s k m word l' r x _ fit' wf ev S =>
    obtain ⟨rfl, rfl⟩ := took_two ev
    obtain rfl := S.task
    refine ⟨rfl, S.party, by rw [List.length_append, ← S.n]; rfl, S.attempts, S.start, S.parts', S.live, S.taken, fun two => ?_, fun e he => ?_, fun n e he => ?_, ?_⟩
    · rw [took_nu]
      split_ifs with e
      · have c := Road.cut_formed (l' := l) (given := 0) hb.batch fit' wf rfl rfl
        have := (Linking.Keep.cut_parts c).1
        rw [Link.fields, if_pos S.attempts, show l.n = 1 by omega] at this
        rw [c]; exact Linking.Keep.word_second this hb.batch.old.tries
      · exact S.nu (by have := S.n; simp at two; omega)
    · rcases h with _ | ⟨e', h⟩
      · cases he
        rw [← S.parts']; exact sid_first hb S.attempts S.n fit' wf
      · cases he
        rw [took_sid, if_neg (by rw [S.n]; simp)]; exact S.sid _ rfl
    · rcases lt_or_ge n h.length with lt | ge
      · rw [List.getElem?_append_left lt] at he; exact S.each n e he
      · obtain rfl : n = h.length := by have := (List.getElem?_eq_some_iff.1 he).1; simp at this; omega
        rw [List.getElem?_concat_length] at he; cases he
        exact ⟨rfl, S.n, S.attempts, fit', word, wf, rfl, rfl⟩
    · rw [Road.gots_append, PartySteps.after_append, ← S.flow, PartySteps.after_fly_cons, PartySteps.after_nil]

def boardAt (l : Link G) (word : Bytes) : Board G :=
  { fields := l.fields, n := l.n, word := word, last := false, logged := decide (l.n < 16) }
def cargoAt (t : MoulinMajority.Task G) (e : Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G) : Cargo :=
  ⟨e.2.2.1.common, (boardAt e.1 []).held t e.2.1⟩
theorem boardAt_on (l : Link G) (word) : (boardAt l word).On l := ⟨rfl, fun _ _ _ => rfl⟩
structure Desks (t : MoulinMajority.Task G) (key : KeyInfo) (nu dr : Bytes) (h : ByteBlame.RoundLog G) (l : Link G) (D : RunState G) : Prop where
  (l : D.l = l) (key : D.key = key) (nu : D.nu = nu) (dr : D.dr = dr) (past : D.past = h.map (cargoAt t)) (due : D.due = none)
  (drawn : ∀ e ∈ h[2]?, D.drawn = e.2.2.2) (kept : D.kept = false)
variable {key : KeyInfo} {nu dr : Bytes} {D : RunState G}
theorem Desks.at (d : Desks t key nu dr h l D) {n e} (he : h[n]? = some e) : D.past.getD n {} = cargoAt t e := by
  rw [d.past, List.getD_eq_getElem?_getD, List.getElem?_map, he]; rfl
theorem rounders_old (r : j ∈ t.rounders) : j ∈ t.parties := mem_olds.1 (List.mem_of_mem_take (List.mem_toFinset.1 r))
theorem unpack_past (n : ℕ) (y : Bytes) {k : ℕ} (u : n ≤ k) : (MoulinMajority.unpack [(true, n)] y k).2 = 0 := by
  simp [MoulinMajority.unpack, cat, span, not_lt.2 u]
theorem sum_toFinset_sort {M : Type} [AddCommMonoid M] (s : Finset (Party G)) (f : Party G → M) : ((s.sort (· ≤ ·)).map f).sum = ∑ j ∈ s, f j := by
  rw [← List.sum_toFinset f (sort_nodup _ _), sort_toFinset]
theorem dy_eq (hb : Plain t) (S : Stood X t i parts h l p) (d : Desks t key nu dr h l D) (three : 3 ≤ h.length) : D.dy = (typed t h).roundingSum t := by
  obtain ⟨e, he⟩ : ∃ e, h[2]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨rfl, n, tr, fit', -⟩ := S.each _ _ he
  funext k
  have F := (fields_first hb tr).2.2.1 n
  have told (j) (u : j ∈ e.1.task.rounders) : ((e.2.1 j).body e.1.task j).toCoordinator = MoulinMajority.unpack [(true, 5632 * e.1.task.attempts)] ((atN e.2.1 j 2).headD []) := by
    have F := fit'.formed (rounders_old u)
    rw [body_told _ _ fun x m => (hb.fields _ (F.1 ▸ List.mem_map_of_mem (f := (·.1)) m)).1]
    exact (told_eq hb tr fit' (rounders_old u)).1 n
  rw [RunState.dy, d.at he, d.l, S.task, hb.cands, ← Nat.mul_assoc, RoundLog.roundingSum, typed, List.getElem?_map, he]
  simp only [cargoAt, Board.held, boardAt, F, n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, Option.map_some,
    Option.elim_some, zero_add]
  rw [if_pos (by simp), List.getD_cons_zero, Byte.unpack_pack, sum_congr rfl fun j u => by rw [told j u]]
  have sum (L : List (Party G)) (f : Party G → Vals) : ((L.map f).sum k).2 = (L.map fun j => (f j k).2).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl
  rw [← sum_toFinset_sort, cut]
  dsimp only
  split_ifs with c
  · exact sum _ _
  · rw [Road.span_one] at c
    exact (List.sum_eq_zero fun x u => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; exact unpack_past _ _ (not_lt.1 c)).symm
def wordAt (X : Tables) (key : KeyInfo) (nu dr : Bytes) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) : Bytes :=
  if l.n = 1 then nu else if l.n = 2 then dr else if l.n = 3 then MoulinMajority.pack [(true, 1536 * l.task.attempts)] (ofQ fun k =>
    nth (imageOf (X.ora (.a key.rho)) (after (2816 * candidateOf l.task r (k / 1536)) ((typed l.task h).roundingSum l.task))) (k % 1536)) else []
theorem word_fits (hb : Plain l.task) (tr : l.attempts = 0) (a : nu.length = 64) (b : dr.length = 64) (r) : WordFits l (wordAt X key nu dr l h r) := by
  have fs := Road.batch_fields hb.batch tr
  refine ⟨fun n e => ?_, fun n e => ?_, fun n e => ((hb.fields _ e).2 _ rfl).elim⟩
  · obtain ⟨rfl, u | u⟩ := fs _ e <;> simp [wordAt, u, a, b]
  · obtain ⟨rfl, u⟩ := fs _ e
    rw [if_pos hb.k] at u
    exact ⟨_, by simp only [wordAt, u]; rfl⟩
theorem computes_boarding (hb : Plain t) (S : Stood X t i parts h l p) (d : Desks t key nu dr h l D) {r} (hr : h.length = 3 → r = D.drawn) :
    Computes X D.boarding (boardAt l (wordAt X key nu dr l h r)) := by
  have : Computes X D.word (wordAt X key nu dr l h r) := by
    unfold RunState.word wordAt
    simp only [d.l, S.attempts, ne_eq, not_true_eq_false, if_false, d.nu, d.dr, S.task, hb.k]
    split_ifs with a b c
    · exact computes_pure _
    · exact computes_pure _
    · rw [dy_eq hb S d (by rw [← S.n]; omega), hr (S.n ▸ c), d.key]
      generalize RoundLog.roundingSum t (typed t h) = y
      exact Computes.map (fun A : Mat => MoulinMajority.pack [(true, 1536 * t.attempts)] (ofQ fun k =>
        nth (imageOf A (after (2816 * candidateOf t D.drawn (k / 1536)) y)) (k % 1536))) (computes_ora (.a key.rho))
    · exact computes_pure _
  have u := this.map (boardAt l)
  rw [RunState.boarding]
  convert u using 2
  simp [d.l, S.attempts, S.start, S.task, hb.k, d.kept]; rfl
end Refine.MoulinMajorityFull.Coordinator.Early
