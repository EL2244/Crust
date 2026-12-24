import Refine.MoulinMajorityFull.Proof.DealMath
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.PackedRunGive
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {t : MoulinMajority.Task G}

def Slim (φ : Form) : Prop := φ.length ≤ 5 ∧ ∀ v ∈ φ, v.2 ≤ 2 ^ 28
def Tame (l : List (Form × ℕ)) : Prop := l.length ≤ 300 ∧ ∀ x ∈ l, Slim x.1 ∧ x.2 ≤ 192
theorem slim_nil : Slim [] := ⟨by simp, by simp⟩
theorem Slim.size {φ : Form} (h : Slim φ) : φ.size ≤ 5 * 2 ^ 31 := by
  refine (List.sum_le_card_nsmul _ (2 ^ 31) fun x m => ?_).trans (by simpa using Nat.mul_le_mul_right _ h.1)
  obtain ⟨v, mv, rfl⟩ := List.mem_map.1 m
  have := h.2 v mv
  unfold MoulinMajority.width; split <;> omega
theorem Tame.size {l} (h : Tame l) : sizeOf' l ≤ 2 ^ 43 ∧ Loops.piecesCount l ≤ 2 ^ 11 := by
  constructor
  · refine (List.sum_le_card_nsmul _ (2 ^ 34) fun x m => ?_).trans (by have := h.1; simp; omega)
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 m
    have := (h.2 v mv).1.size; have := (h.2 v mv).2; omega
  · refine (List.sum_le_card_nsmul _ 6 fun x m => ?_).trans (by have := h.1; simp; omega)
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 m
    have := (h.2 v mv).1.1; omega
theorem tame_map {α : Type} {l : List α} (hl : l.length ≤ 300) {g : α → Form × ℕ} (h : ∀ a ∈ l, Slim (g a).1 ∧ (g a).2 ≤ 192) :
    Tame (l.map g) := ⟨by simpa using hl, fun x m => by obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m; exact h a ma⟩
theorem tame_nil : Tame [] := ⟨by simp, by simp⟩
theorem tame_one {φ : Form} (h : Slim φ) {k : ℕ} (hk : k ≤ 192) : Tame [(φ, k)] := ⟨by simp, by simpa using ⟨h, hk⟩⟩

structure Mild (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : Prop where
  sent : ∀ (l : Link G) j, l.task = t → entrySize l j f + 32 * tagCount t j f ≤ 2 ^ 44
  common : Tame (f.common t)
  part : ∀ j, Tame (privateForms t j f)
theorem mild_of {f : MoulinMajority.Field G} (caps : ∀ a b, f ≠ .ciphertexts a b) (h1 : ∀ (l : Link G) j, l.task = t → Tame (sentForm l j f))
    (h2 : ∀ j, tagCount t j f ≤ 128) (h3 : Tame (f.common t)) (h4 : ∀ j, Tame (privateForms t j f)) : Mild t f := by
  refine ⟨fun l j e => ?_, h3, h4⟩
  have := (h1 l j e).size.1; have := h2 j
  have : entrySize l j f ≤ sizeOf' (sentForm l j f) := by
    unfold entrySize; split
    · exact absurd rfl (caps _ _)
    · omega
  omega
theorem part_plain {f : MoulinMajority.Field G} (h : ∀ j, f.targets t j = []) (hp : ∀ m, f ≠ .packed m) (j : Party G) : Tame (privateForms t j f) := by
  have : f.sources t j = [] := by
    unfold Field.sources
    rw [if_neg (by cases f <;> first | exact absurd rfl (hp _) | simp)]
    simp [h]
  rw [privateForms, this]; exact tame_nil

variable (ht : Ok t)
include ht
theorem olds_len : t.partyList.length ≤ 128 := by rw [Task.partyList, Finset.length_sort]; exact (Packed.sizes G t ht).sizes.2.2.2.2.1
theorem parties_len (b : Bool) : (holders t b).length ≤ 128 := by
  obtain ⟨-, -, -, -, h, -, s, -⟩ := (Packed.sizes G t ht).sizes
  have := Finset.card_le_card s
  cases b <;> simp only [holders, Finset.length_sort, if_true, Bool.false_eq_true, if_false] <;> omega
omit ht in
theorem mild_sum {s φ} (h : Slim φ) : Mild t (.sum s φ) := mild_of nofun
  (fun l j _ => by unfold sentForm; dsimp only; split; exacts [tame_nil, tame_one h (by omega)]) (fun _ => by simp [tagCount])
  (tame_one h (by omega)) (part_plain (fun _ => rfl) nofun)
omit ht in
theorem mild_told {s φ} (h : Slim φ) : Mild t (.toCoordinator s φ) := mild_of nofun
  (fun l j _ => by unfold sentForm; dsimp only; split; exacts [tame_nil, tame_one h (by omega)]) (fun _ => by simp [tagCount])
  tame_nil (part_plain (fun _ => rfl) nofun)
omit ht in
theorem mild_coordinator {f : MoulinMajority.Field G} (h : f.senders t = []) (h1 : ∀ j, f.targets t j = []) (h2 : ∀ m, f ≠ .packed m) (h3 : ∀ a b, f ≠ .ciphertexts a b)
    (h4 : ∀ j, tagCount t j f = 0) (h5 : Tame (f.common t)) : Mild t f := mild_of h3
  (fun l j e => by unfold sentForm; dsimp only; rw [if_pos (by rw [e, h]; simp)]; exact tame_nil) (fun j => by rw [h4]; omega) h5
  (part_plain h1 h2)
theorem mild_octets {s} : Mild t (.octets s) := by
  obtain ⟨-, -, -, -, -, -, c⟩ := (Packed.sizes G t ht).units
  have new := (Packed.sizes G t ht).sizes.2.2.2.2.2.2.2.2.2
  refine mild_of nofun (fun l j e => ?_) (fun _ => by simp [tagCount]) tame_nil (part_plain (fun _ => rfl) nofun)
  unfold sentForm; dsimp only
  have a : t.audits ≤ t.candidates := Nat.le_add_left _ _
  split
  · exact tame_nil
  split
  · exact ⟨by simp [e]; omega, fun x m => by rw [List.eq_of_mem_replicate m]; exact ⟨slim_nil, le_rfl⟩⟩
  split
  · refine tame_map ?_ fun _ _ => ⟨slim_nil, le_rfl⟩
    have := olds_len ht
    rw [e, Task.partners, if_pos (.inr ht.packed)]
    exact List.length_erase_le.trans (by simp [Task.receiverList, new]; omega)
  · exact ⟨by simp [e]; omega, fun x m => by rw [List.eq_of_mem_replicate m]; exact ⟨slim_nil, by simp⟩⟩
theorem mild_list {φ} (h : Slim φ) : Mild t (.list φ) := by
  have d : t.dealers.length ≤ 128 := by
    rw [← List.toFinset_card_of_nodup (dealers_nodup t)]
    exact (Finset.card_le_card (dealers_subset t)).trans (Packed.sizes G t ht).sizes.2.2.2.2.1
  refine mild_of nofun (fun l j e => ?_) (fun _ => by simp [tagCount]) (tame_map (d.trans (by omega)) fun _ _ => ⟨h, by simp⟩)
    (part_plain (fun _ => rfl) nofun)
  unfold sentForm; dsimp only; split
  exacts [tame_nil, tame_one h (by omega)]
theorem mild_echo {w φ ψ} (h : Slim φ) (h' : Slim (φ ++ ψ)) : Mild t (.echo w t.partyList (holders t true) φ ψ) := by
  have o := olds_len ht; have k := parties_len ht true
  have en (j) : Slim ((Field.echo w t.partyList (holders t true) φ ψ).entry t j) := by
    unfold Field.entry; dsimp only; split_ifs <;> first | exact h' | simpa using h
  have tg (j : Party G) : ((holders t true).erase j).length ≤ 128 := List.length_erase_le.trans k
  refine mild_of nofun (fun l j e => ?_) tg (tame_map (o.trans (by omega)) fun _ _ => ⟨en _, by simp⟩) fun j =>
    tame_map ((List.length_filter_le _ _).trans (o.trans (by omega))) fun _ _ => ⟨slim_nil, by simp [Field.piece]⟩
  unfold sentForm; dsimp only; split
  · exact tame_nil
  · subst e
    have := tame_map ((tg j).trans (by omega)) (g := fun _ => (([] : Form), 32)) fun _ _ => ⟨slim_nil, by simp⟩
    exact ⟨by have := tg j; simp [Field.targets]; omega, fun x m => (List.mem_cons.1 m).elim (fun e => e ▸ ⟨en j, by simp⟩) (this.2 x)⟩
theorem mild_packed {m : ℕ} (h2 : 2 ≤ m) (h11 : m ≤ 11) : Mild t (.packed m) := by
  obtain ⟨-, n1, n2, n3, n4, n5, -⟩ := (Packed.sizes G t ht).counts
  obtain ⟨-, -, k63, -⟩ := (Packed.sizes G t ht).sizes
  have vec : ∀ x ∈ vectors t m, x.2.2 ≤ 2 ^ 21 ∨ m ≠ 2 ∧ x.2.2 ≤ 2 ^ 22 := by
    have g0 := gives_le ht false m; have g1 := gives_le ht true m
    by_cases e : m = 2
    · subst e; simp [vectors, gives]; omega
    · simp [vectors, e]; omega
  refine mild_of nofun (fun l j e => ?_) (fun _ => by simp [tagCount]) tame_nil fun j => tame_one (φ := _) ⟨by simp [vectors], fun v mv => ?_⟩ (by omega)
  · unfold sentForm; dsimp only; split
    · exact tame_nil
    subst e
    refine tame_map (by unfold packing; split <;> simp [vectors]) fun x mx => ⟨⟨by simp, fun v mv => ?_⟩, by simp⟩
    rw [List.mem_singleton.1 mv]
    unfold packing at mx
    split at mx
    · rw [List.mem_singleton.1 mx]; have := (shown_le ht (n := m) (by omega) h11).1; dsimp only; omega
    · rcases List.mem_append.1 mx with mx | mx
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 mx
        obtain rfl : m = 2 := by omega
        have hy := (vec y my).resolve_right fun h => h.1 rfl
        have w : 0 < Packed.width l.task := by have := (Packed.sizes G _ ht).sizes; unfold Packed.width; unfold deg at this; omega
        have p : ceilDiv y.2.2 (Packed.width l.task) ≤ 2 ^ 21 := by
          unfold ceilDiv
          refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
          have := Nat.mul_le_mul_right (2 ^ 21) w; rw [Nat.mul_succ]; omega
        show (toldAt l.task j y).length ≤ _
        rw [toldAt, List.length_flatMap]
        refine (List.sum_le_card_nsmul _ (2 ^ 21) fun z mz => ?_).trans (by have := parties_len ht y.1; simp; omega)
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 mz
        rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simpa using p)
      · rw [List.mem_singleton.1 mx]
        have := Nat.mul_le_mul (show l.task.slots - 1 ≤ 63 by omega) n5; dsimp only; omega
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 mv
    have := vec y my
    have : (gotAt t j m y).length ≤ y.2.2 := (List.length_filter_le _ _).trans (by simp)
    dsimp only; omega

structure Shape (t : MoulinMajority.Task G) (F : List (MoulinMajority.Field G)) : Prop where
  (cleared : Cleared t F) (short : F.length ≤ 4) (mild : ∀ f ∈ F, Mild t f)
  (tagged : (F.filter Tagged).length ≤ 1) (listed : (F.filter Listed).length ≤ 1)
  (echo : ∀ f ∈ F, Tagged f = true → ∃ w φ ψ, f = .echo w t.partyList (holders t true) φ ψ ∧ w ≠ "locked" ∧ w ≠ "gv")
  (first : ∀ (i : ℕ) f, F[i]? = some f → Tagged f = true → ∀ i' < i, ∀ f', F[i']? = some f' → Listed f' = false)
  (head : ∃ f ∈ codeFields F, f.senders t ≠ [])
omit ht in
theorem rounds_pk (hk : t.slots ≠ 0) : t.rounds = (let S := t.partyList; let R := t.rounders.sort (· ≤ ·); let W := holders t true
    [[.nonces, .octets R], [.packed 2, .octets S, .word 64], [.packed 3, .echo "dealt" S W, .toCoordinator R [(true, 2816 * t.candidates)], .word 64],
     [.packed 4, .octets R, .toCoordinator W [(false, 40), (true, 40)]], [.packed 5], [.packed 6],
     [.sum t.dealers [(false, 256 * t.attempts)], .packed 7, .image (1536 * t.attempts)], [.packed 8], [.packed 9], [.packed 10],
     [.packed 11, .clear (t.slots * openedIn t 11), .echo "held" S W], [.list [(false, 8), (false, 8), (true, 16)]],
     [.sum S [(false, 16 * (plan t).k1 - 16)]], [.list [(false, 8)]], [.sum S [(false, 16 * (plan t).k2)]], [.list [(false, 8)]],
     [.echo "gate" S W [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]], [.echo "locked" S W]]) := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact absurd rfl hk | rfl
theorem shape_at {n : ℕ} (h1 : 1 ≤ n) (h16 : n ≤ 16) : Shape t (t.rounds.getD n []) := by
  have sz := Packed.sizes G t ht
  obtain ⟨-, -, -, -, -, -, c⟩ := sz.units
  have k := sz.check.2.2.2
  have t32 := (Packed.attempts_bounds ht).2
  have s11 := (shown_le ht (n := 11) (by omega) le_rfl).2
  have o : t.partyList ≠ [] := fun e => by
    have := sz.sizes.2.2.2.1; rw [← Finset.length_sort (· ≤ ·)] at this; change _ ≤ t.partyList.length at this; simp [e] at this
  have d : t.dealers ≠ [] := fun e => by have := dealers_length ht.setup ht.task; simp [e, sz.sizes.2.2.2.2.2.2.2.2.2] at this
  have p {m} := mild_packed ht (m := m)
  have sl {φ : Form} (h : φ.length ≤ 5 ∧ ∀ v ∈ φ, v.2 ≤ 2 ^ 28 := by simp <;> omega) : Slim φ := h
  have w : Mild t (.word 64) := mild_coordinator rfl (fun _ => rfl) nofun nofun (fun _ => rfl) (tame_one slim_nil (by omega))
  have im : Mild t (.image (1536 * t.attempts)) := mild_coordinator rfl (fun _ => rfl) nofun nofun (fun _ => rfl) (tame_one sl (by omega))
  have cl : Mild t (.clear (t.slots * openedIn t 11)) := mild_coordinator rfl (fun _ => rfl) nofun nofun (fun _ => rfl) (tame_one ⟨by simp, by simpa using s11.trans (by omega)⟩ (by omega))
  have e {w} : Mild t (.echo w t.partyList (holders t true)) := mild_echo ht slim_nil slim_nil
  have g : Mild t (.echo "gate" t.partyList (holders t true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]) :=
    mild_echo ht sl sl
  have oc {s} : Mild t (.octets s) := mild_octets ht
  have l1 : Mild t (.list [(false, 8), (false, 8), (true, 16)]) := mild_list ht sl
  have l2 : Mild t (.list [(false, 8)]) := mild_list ht sl
  have t1 {s} : Mild t (.toCoordinator s [(true, 2816 * t.candidates)]) := mild_told sl
  have t2 {s} : Mild t (.toCoordinator s [(false, 40), (true, 40)]) := mild_told sl
  have s1 {s} : Mild t (.sum s [(false, 256 * t.attempts)]) := mild_sum sl
  have s2 {s} : Mild t (.sum s [(false, 16 * (plan t).k1 - 16)]) := mild_sum sl
  have s3 {s} : Mild t (.sum s [(false, 16 * (plan t).k2)]) := mild_sum sl
  rw [rounds_pk ht.packed]
  have F (a b c d : MoulinMajority.Field G) (P : MoulinMajority.Field G → Prop) : True ∧ (P a → P b → P c → ∀ f ∈ [a, b, c], P f) ∧
      (P a → P b → P c → P d → ∀ f ∈ [a, b, c, d], P f) := by simp +contextual
  have one {f : MoulinMajority.Field G} (m : Mild t f) (h1 : codeFields [f] = [f]) (h2 : f ≠ .packed 11) (h3 : f.senders t ≠ [])
      (h4 : Tagged f = true → ∃ w φ ψ, f = .echo w t.partyList (holders t true) φ ψ ∧ w ≠ "locked" ∧ w ≠ "gv") : Shape t [f] :=
    ⟨.inl ⟨h1, by simpa using h2.symm⟩, by simp, by simpa using m, List.length_filter_le _ _, List.length_filter_le _ _,
      by simpa using h4, fun i g hg _ i' hi => by rcases i with _ | i; omega; simp at hg, ⟨f, by simp [h1], h3⟩⟩
  interval_cases n <;> simp only [List.getD_cons_succ, List.getD_cons_zero]
  · exact ⟨.inl ⟨rfl, by simp⟩, by simp, (F _ _ _ .nonces _).2.1 (p (by omega) (by omega)) oc w, by simp [Tagged], by simp [Listed],
      (F _ _ _ .nonces _).2.1 nofun nofun nofun, fun i f hf h => (by
        rcases i with _ | _ | _ | i <;> simp at hf <;> subst hf <;> (cases h)), ⟨_, List.mem_cons_self, o⟩⟩
  · exact ⟨.inl ⟨rfl, by simp⟩, by simp, (F _ _ _ _ _).2.2 (p (by omega) (by omega)) e t1 w, le_rfl, le_rfl,
      (F _ _ _ _ _).2.2 nofun (fun _ => ⟨_, _, _, rfl, by decide, by decide⟩) nofun nofun, fun i f hf h i' hi f' hf' => by
        rcases i with _ | _ | _ | _ | i <;> simp at hf <;> subst hf <;> cases h
        obtain rfl : i' = 0 := by omega
        cases hf'; rfl, ⟨_, List.mem_cons_self, o⟩⟩
  · exact ⟨.inl ⟨rfl, by simp⟩, by simp, (F _ _ _ .nonces _).2.1 (p (by omega) (by omega)) oc t2, by simp [Tagged], by simp [Listed],
      (F _ _ _ .nonces _).2.1 nofun nofun nofun, fun i f hf h => (by
        rcases i with _ | _ | _ | i <;> simp at hf <;> subst hf <;> (cases h)), ⟨_, List.mem_cons_self, o⟩⟩
  · exact one (p (by omega) (by omega)) rfl (by simp) o nofun
  · exact one (p (by omega) (by omega)) rfl (by simp) o nofun
  · exact ⟨.inl ⟨rfl, by simp⟩, by simp, (F _ _ _ .nonces _).2.1 s1 (p (by omega) (by omega)) im, by simp [Tagged], by simp [Listed],
      (F _ _ _ .nonces _).2.1 nofun nofun nofun, fun i f hf h => (by
        rcases i with _ | _ | _ | i <;> simp at hf <;> subst hf <;> (cases h)), ⟨_, List.mem_cons_self, d⟩⟩
  · exact one (p (by omega) (by omega)) rfl (by simp) o nofun
  · exact one (p (by omega) (by omega)) rfl (by simp) o nofun
  · exact one (p (by omega) (by omega)) rfl (by simp) o nofun
  · exact ⟨.inr ⟨_, rfl, rfl, by simp⟩, by simp, (F _ _ _ .nonces _).2.1 (p (by omega) (by omega)) cl e, le_rfl, le_rfl,
      (F _ _ _ .nonces _).2.1 nofun nofun (fun _ => ⟨_, _, _, rfl, by decide, by decide⟩), fun i f hf h i' hi f' hf' => by
        rcases i with _ | _ | _ | i <;> simp at hf <;> subst hf <;> cases h
        rcases i' with _ | _ | i'
        · cases hf'; rfl
        · cases hf'; rfl
        · omega, ⟨_, List.mem_cons_self, o⟩⟩
  · exact one l1 rfl nofun d nofun
  · exact one s2 rfl nofun o nofun
  · exact one l2 rfl nofun d nofun
  · exact one s3 rfl nofun o nofun
  · exact one l2 rfl nofun d nofun
  · exact one g rfl nofun o fun _ => ⟨_, _, _, rfl, by decide, by decide⟩
end Refine.MoulinMajorityFull.PackedRun.Party
