import Refine.MoulinMajorityFull.Proof.GreetCaps
import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.StartSetup
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open Common _root_.Rust MoulinMajority
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G}

theorem filter_ne_range (n p : ℕ) : (List.range n).filter (fun q => q ≠ p && true) = (List.range n).erase p := by
  rw [List.Nodup.erase_eq_filter List.nodup_range]
  congr 1; funext q; by_cases h : q = p <;> simp [h]

theorem range_erase_parties {α : Type} {L : List α} (hL : L.Nodup) {p : ℕ} (hp : p < L.length) :
    ((List.range L.length).erase p).map (L[·]?) = (L.erase L[p]).map some := by
  rw [map_getElem_erase hL (fun x hx => List.mem_range.1 hx) hp, List.range_eq_range',
    show L.length = L.length - 0 from rfl, range_map_getElem L (Nat.zero_le _) le_rfl]
  simp [List.map_erase (Option.some_injective _)]

theorem made_parties (ht : t.Ok) (hk : (∃ ρ, t = .keygen ρ) ∨ (∃ S key ρ, t = .reshare S key ρ)) {p : ℕ}
    (hp : p < (allParties t).length) :
    (madePlaces t p).map ((allParties t)[·]?) =
      (((t.rounds.getD 0 []).filter ((allParties t)[p] ∈ ·.senders t)).flatMap (·.targets t (allParties t)[p])).map some := by
  have hL := allParties_nodup ht
  have hi : (allParties t)[p] ∈ allParties t := List.getElem_mem hp
  rcases hk with ⟨ρ, rfl⟩ | ⟨S, key, ρ, rfl⟩
  · have hn : (Task.keygen ρ : _root_.MoulinMajority.Task G).receiverList = [] := news_nil_of (by rintro ⟨_, _, _, h⟩; cases h)
    have hA : allParties (Task.keygen ρ : _root_.MoulinMajority.Task G) = (Task.keygen ρ : _root_.MoulinMajority.Task G).partyList := by simp [allParties, hn]
    have hio : (allParties (Task.keygen ρ))[p] ∈ (Task.keygen ρ : _root_.MoulinMajority.Task G).partyList := hA ▸ hi
    unfold madePlaces
    simp only [madeAt]
    rw [filter_ne_range, range_erase_parties hL hp]
    simp [Task.rounds, Field.senders, Field.targets, hn, allParties]
    convert rfl
  · have hdis : ∀ j ∈ (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList, j ∉ (Task.reshare S key ρ : _root_.MoulinMajority.Task G).receiverList :=
      fun j hj => olds_news_disjoint ht hj
    have hlen : (allParties (Task.reshare S key ρ : _root_.MoulinMajority.Task G)).length =
        (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length + (Task.reshare S key ρ : _root_.MoulinMajority.Task G).receiverList.length := by simp [allParties]
    by_cases hpo : p < (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length
    ·
      have hiold : (allParties (Task.reshare S key ρ : _root_.MoulinMajority.Task G))[p] ∈ (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList := by
        simp only [allParties, List.getElem_append_left hpo]; exact List.getElem_mem _
      have hinew := hdis _ hiold
      have hf : (List.range (allParties (Task.reshare S key ρ : _root_.MoulinMajority.Task G)).length).filter (fun q => q ≠ p &&
          decide ((Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length ≤ p ∨ (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length ≤ q)) =
          List.range' (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length (Task.reshare S key ρ : _root_.MoulinMajority.Task G).receiverList.length := by
        rw [hlen, List.range_eq_range', ← List.range'_append_1, List.filter_append]
        rw [List.filter_eq_nil_iff.2 (fun q hq => by
              rw [List.mem_range'_1] at hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_or, not_le]; intro _; omega),
            List.filter_eq_self.2 (fun q hq => by
              rw [List.mem_range'_1] at hq
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
        simp
      unfold madePlaces
      simp only [madeAt]
      rw [hf, show (Task.reshare S key ρ : _root_.MoulinMajority.Task G).receiverList.length =
          (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length + (Task.reshare S key ρ : _root_.MoulinMajority.Task G).receiverList.length -
            (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length by omega,
        range_map_getElem _ (by omega) (by rw [hlen])]
      simp only [allParties] at hiold hinew ⊢
      simp [Task.rounds, Field.senders, Field.targets, hiold, hinew, List.erase_of_not_mem hinew]
    ·
      have hinew : (allParties (Task.reshare S key ρ : _root_.MoulinMajority.Task G))[p] ∈ (Task.reshare S key ρ : _root_.MoulinMajority.Task G).receiverList := by
        have hp' : p - (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length < (Task.reshare S key ρ : _root_.MoulinMajority.Task G).receiverList.length := by omega
        simp only [allParties, List.getElem_append_right (by omega : (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length ≤ p)]
        exact List.getElem_mem _
      have hiold : (allParties (Task.reshare S key ρ : _root_.MoulinMajority.Task G))[p] ∉ (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList :=
        fun h => hdis _ h hinew
      unfold madePlaces
      have hfl : ∀ q, decide ((Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length ≤ p ∨ (Task.reshare S key ρ : _root_.MoulinMajority.Task G).partyList.length ≤ q) = true :=
        fun q => by simp; omega
      simp only [madeAt, hfl]
      rw [filter_ne_range, range_erase_parties hL hp]
      simp only [allParties] at hiold hinew ⊢
      simp [Task.rounds, Field.senders, Field.targets, hiold, hinew]
      convert rfl

theorem setup_fold_eq (g : Party G → ℕ → Bytes × Coins) (ts : List (Party G)) (acc : List (Party G × Bytes × Coins))
    (pos0 n : ℕ) :
    (ts.foldl (fun (a : List (Party G × Bytes × Coins) × ℕ) i => (a.1 ++ [(i, (g i a.2).1, (g i a.2).2)], a.2 + 32))
      (acc, pos0 + 32 * n)) = (acc ++ (ts.zipIdx n).map (fun (i, k) => (i, (g i (pos0 + 32 * k)).1, (g i (pos0 + 32 * k)).2)),
        pos0 + 32 * (n + ts.length)) := by
  induction ts generalizing acc n with
  | nil => simp
  | cons i ts ih =>
    rw [List.foldl_cons, show pos0 + 32 * n + 32 = pos0 + 32 * (n + 1) by ring, ih]
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact Prod.ext rfl (by simp only; ring)

theorem flatMap_find {α β γ : Type} [DecidableEq α] (L : List (α × β)) (hL : (L.map Prod.fst).Nodup)
    (sel : β → List γ) (d : β) :
    (L.map Prod.fst).flatMap (fun j => sel (((L.find? (fun p => decide (p.1 = j))).map Prod.snd).getD d)) =
      L.flatMap (fun p => sel p.2) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    simp only [List.map_cons, List.flatMap_cons, List.find?_cons, decide_true, Option.map_some, Option.getD_some]
    congr 1
    rw [← ih hL.2]
    refine List.flatMap_congr fun j hj => ?_
    have : x.1 ≠ j := fun e => hL.1 (e ▸ hj)
    simp [this]

theorem map_fst_zipIdx' {α : Type} (l : List α) (n : ℕ) : (l.zipIdx n).map Prod.fst = l := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [List.zipIdx_cons, ih]

theorem zipIdx_map' {α β : Type} (f : α → β) (l : List α) (n : ℕ) :
    (l.map f).zipIdx n = (l.zipIdx n).map (fun p => (f p.1, p.2)) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [List.zipIdx_cons, ih]

def sentAt (E : List (Party G × Bytes × Coins)) (j : Party G) : Bytes × Coins :=
  ((E.find? (·.1 = j)).map fun x => (x.2.1, x.2.2)).getD ([], 0)

def capsList [X : Rust.Ext] (keyOf : Party G → Bytes) (u : _root_.MoulinMajority.Stream) (ts : List (Party G)) :
    List (Party G × Bytes × Coins) :=
  (ts.zipIdx 0).map fun p => (p.1, (X.K.enc (keyOf p.1) (fix 32 (u.read (0 + 32 * p.2) 32))).1,
    (X.K.enc (keyOf p.1) (fix 32 (u.read (0 + 32 * p.2) 32))).2)

theorem caps_bytes [X : Rust.Ext] (keyOf : Party G → Bytes) (u : _root_.MoulinMajority.Stream) (L : List (Party G)) (s : Party G)
    (made : List ℕ) (hnd : (made.map fun q => L.getD q s).Nodup) :
    (made.map fun q => L.getD q s).flatMap (fun j => (sentAt (capsList keyOf u (made.map fun q => L.getD q s)) j).1) =
      (capsOf (fun q => keyOf (L.getD q s)) u 0 made).flatMap (·.1) := by
  set E := capsList keyOf u (made.map fun q => L.getD q s) with hE
  unfold sentAt
  have hfst : E.map Prod.fst = made.map fun q => L.getD q s := by
    rw [hE, capsList, List.map_map]
    conv_rhs => rw [← map_fst_zipIdx' (made.map fun q => L.getD q s) 0]
    rfl
  have e1 := flatMap_find E (hfst ▸ hnd) (fun (v : Bytes × Coins) => v.1) ([], 0)
  rw [hfst] at e1
  convert e1 using 2
  rw [hE, capsList, capsOf, zipIdx_map', List.flatMap_map, List.flatMap_map, List.flatMap_map]

theorem sentAt_length [X : Rust.Ext] (keyOf : Party G → Bytes) (u : _root_.MoulinMajority.Stream) (ts : List (Party G)) (j : Party G)
    (hj : j ∈ ts) (henc : ∀ key c, (X.K.enc key c).1.length = 1568) :
    (sentAt (capsList keyOf u ts) j).1.length = 1568 := by
  have hfst : (capsList keyOf u ts).map Prod.fst = ts := by
    rw [capsList, List.map_map]; exact map_fst_zipIdx' ts 0
  have hm : j ∈ (capsList keyOf u ts).map Prod.fst := by rw [hfst]; exact hj
  obtain ⟨x, hx, hx1⟩ := List.mem_map.1 hm
  have hs : ((capsList keyOf u ts).find? (fun y => decide (y.1 = j))).isSome := by
    rw [List.find?_isSome]; exact ⟨x, hx, by simp [hx1]⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  have hym := List.mem_of_find?_eq_some hy
  unfold sentAt
  rw [hy]
  simp only [Option.map_some, Option.getD_some]
  rw [capsList, List.mem_map] at hym
  obtain ⟨p, -, rfl⟩ := hym
  exact henc _ _

def targetsOf (H : Here G) : List (Party G) :=
  (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party)

theorem targetsOf_made (H : Here G) (ht : H.l.task.Ok) (hltr : H.l.attempts = 0) (hn0 : H.l.n = 0)
    (hk : (∃ ρ, H.l.task = .keygen ρ) ∨ (∃ S key ρ, H.l.task = .reshare S key ρ)) {p : ℕ} (hp : p < (allParties H.l.task).length)
    (hseat : (allParties H.l.task)[p] = H.l.party) :
    targetsOf H = (madePlaces H.l.task p).map (fun q => (allParties H.l.task).getD q H.l.party) ∧
      ((madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party).Nodup := by
  have hl0 : H.l.fields = H.l.task.rounds.getD 0 [] := by simp [Link.fields, hltr, hn0]
  have hmadeLt : ∀ q ∈ madePlaces H.l.task p, q < (allParties H.l.task).length := fun q hq => by
    unfold madePlaces at hq; exact List.mem_range.1 (List.mem_of_mem_filter hq)
  refine ⟨?_, ?_⟩
  · have hm := made_parties ht hk hp
    rw [hseat, ← hl0] at hm
    apply List.map_injective_iff.2 (Option.some_injective (Party G))
    rw [List.map_map, ← show (madePlaces H.l.task p).map ((allParties H.l.task)[·]?) = (targetsOf H).map some from hm]
    refine List.map_congr_left fun q hq => ?_
    simp [List.getElem?_eq_getElem (hmadeLt q hq)]
  · refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.filter _ List.nodup_range)
    rw [List.getD_eq_getElem _ _ (hmadeLt a ha), List.getD_eq_getElem _ _ (hmadeLt b hb)] at e
    exact ((allParties_nodup ht).getElem_inj_iff).1 e

theorem setupH_sent [X : Rust.Ext] (d : Duty G) (H : Here G) (u u2 : _root_.MoulinMajority.Stream) (j : Party G) :
    (setupH X.K d H u u2).sent j = sentAt (capsList d.hostKey u (targetsOf H)) j := by
  have e0 := setup_fold_eq (fun i pos => X.K.enc (d.hostKey i) (fix 32 (u.read pos 32))) (targetsOf H) [] 0 0
  simp only [List.nil_append] at e0
  simp only [setupH, sentAt, capsList]
  unfold targetsOf at e0
  rw [e0]
  rfl

end Refine.MoulinMajorityFull
