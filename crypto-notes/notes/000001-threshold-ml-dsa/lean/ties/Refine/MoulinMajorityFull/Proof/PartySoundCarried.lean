import Refine.MoulinMajorityFull.Proof.BatchCoordinatorCarried
import Refine.MoulinMajorityFull.Proof.ClaimStep
import Refine.MoulinMajorityFull.Proof.PartyTaskNorm
import Refine.MoulinMajorityFull.Proof.RelayRuns
open Common Refine.MoulinMajorityFull.Coordinator MoulinMajority
open _root_.Rust MoulinMajority moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
namespace SoundCarried
variable {G : Setup}

theorem dealBytes_eq (t : _root_.MoulinMajority.Task G) (i : Party G) (hi : i ∈ t.dealers) (hk : t.slots = 0) :
    dealBytes t i = (Field.targets t i (.deal false)).length * Form.size (dealForm t false) +
      (Field.targets t i (.deal true)).length * Form.size (dealForm t true) := by
  unfold dealBytes
  have hs : ∀ b, i ∈ Field.senders (bareLink t 1 i).task (.deal b) := fun _ => hi
  simp only [hk, if_true]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sentForm_deal, if_pos (hs false), if_pos (hs true),
    List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul, add_zero]
  rfl

theorem head_dealer {t : _root_.MoulinMajority.Task G} {i : Party G} (hi : t.partyList.head? = some i) : i ∈ t.dealers := by
  obtain ⟨l, hl⟩ : ∃ l, t.partyList = i :: l := by
    cases h : t.partyList with
    | nil => rw [h] at hi; cases hi
    | cons a l => rw [h] at hi; cases hi; exact ⟨l, rfl⟩
  cases t with
  | reshare S k ρ => show i ∈ S.sort (· ≤ ·); exact List.mem_of_mem_head? (show i ∈ (S.sort (· ≤ ·)).head? from by
      have : Task.partyList (.reshare S k ρ : _root_.MoulinMajority.Task G) = S.sort (· ≤ ·) := rfl
      rw [← this, hl]; rfl)
  | keygen ρ => show i ∈ ((Task.keygen ρ : _root_.MoulinMajority.Task G).parties.sort (· ≤ ·)).take _; rw [show (Task.keygen ρ : _root_.MoulinMajority.Task G).parties.sort (· ≤ ·) = (Task.keygen ρ : _root_.MoulinMajority.Task G).partyList from rfl, hl]; simp
  | batch S k K => show i ∈ ((Task.batch S k K : _root_.MoulinMajority.Task G).parties.sort (· ≤ ·)).take _; rw [show (Task.batch S k K : _root_.MoulinMajority.Task G).parties.sort (· ≤ ·) = (Task.batch S k K : _root_.MoulinMajority.Task G).partyList from rfl, hl]; simp

theorem carried'_iff {t : _root_.MoulinMajority.Task G} {i : Party G} (hi : t.partyList.head? = some i) (hk : t.slots = 0) :
    Carried' t ↔ dealBytes t i ≤ 2 ^ 24 := by
  rw [dealBytes_eq t i (head_dealer hi) hk]
  unfold Carried'
  rw [hi]
  simp

theorem olds_head {t : _root_.MoulinMajority.Task G} (h : t.parties.Nonempty) : ∃ i, t.partyList.head? = some i := by
  cases e : t.partyList with
  | nil =>
    have hl : t.partyList.length = t.parties.card := Finset.length_sort _
    have hc := Finset.card_pos.2 h
    rw [← hl, e] at hc; simp at hc
  | cons a l => exact ⟨a, rfl⟩

theorem carried_value [X : Rust.Ext] (gok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : ℕ}
    (ok : (Task.batch S key K : _root_.MoulinMajority.Task G).Ok) (hsm : Small (Task.batch S key K : _root_.MoulinMajority.Task G)) (hw : System.Platform.numBits = 64)
    {tt : task.Task} {v : Committee} (hk : tt.kind = kindOf (Task.batch S key K : _root_.MoulinMajority.Task G))
    (hs : tt.parties.val.map (·.val) = (Task.batch S key K : _root_.MoulinMajority.Task G).partyList.map G.point)
    (hr : ∃ n, CommitteeHead v (Task.batch S key K : _root_.MoulinMajority.Task G).f n) (ht : tt.attempts.val = K) :
    Parts.value (batch.carried tt v) = some (decide (Carried' (Task.batch S key K : _root_.MoulinMajority.Task G))) := by
  obtain ⟨i, hi⟩ := olds_head ok.2.1
  obtain ⟨b, eb, hb⟩ := Aeneas.Std.WP.spec_imp_exists (carried_spec gok ok hsm hw hk hs hr ht hi)
  rw [eb, Parts.value, returned_of_ok, hb]
  simp [carried'_iff hi rfl]

theorem points_sort (hG : G.Ok) {ρ : ℕ} {s : List ℕ} (hs : s.Pairwise (· < ·))
    (hin : ∀ x ∈ s, ∃ i ∈ G.members ρ, G.point i = x) :
    (((G.members ρ).filter fun i => G.point i ∈ s).sort (· ≤ ·)).map G.point = s := by
  have mono : StrictMonoOn G.point (G.members ρ) := (hG.2 ρ).1
  have h0 := (Finset.sortedLT_sort ((G.members ρ).filter fun i => G.point i ∈ s)).pairwise
  have h1 : ((((G.members ρ).filter fun i => G.point i ∈ s).sort (· ≤ ·)).map G.point).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ h0
    intro a b ha hb hab
    rw [Finset.mem_sort, Finset.mem_filter] at ha hb
    exact mono ha.1 hb.1 hab
  have mem : ∀ x, x ∈ (((G.members ρ).filter fun i => G.point i ∈ s).sort (· ≤ ·)).map G.point ↔ x ∈ s := by
    intro x
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, hi, rfl⟩ := hin x hx
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
  exact h1.sortedLT.eq_of_mem_iff hs.sortedLT mem

theorem committeeHead_of_laid (hG : G.Ok) {ρ : ℕ} {v : Committee} (hl : Laid G ρ (bytes v.val))
    (hne : (G.members ρ).Nonempty) : ∃ n, CommitteeHead v (G.f ρ) n := by
  obtain ⟨h3, hlen, -⟩ := hl
  have ht := ((hG.2 ρ).2.2).resolve_left hne.ne_empty
  have hmost : Moulin.Proof.Up.most (G.params ρ) ≤ 128 := by cases G.params ρ <;> decide
  have hc : (G.members ρ).card ≤ 128 := Linking.Keep.card_on hG ρ
  match hv : v.val with
  | a :: b :: c :: rest =>
    rw [hv] at h3
    simp only [bytes, List.map_cons, List.take_succ_cons, List.take_zero, List.cons.injEq] at h3
    obtain ⟨ha, -, -⟩ := h3
    have hav : a.val = G.threshold ρ := by
      have := congrArg Fin.val ha
      rw [byte_val, Fin.val_ofNat] at this
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨b.val, a, b, by rw [hv]; rfl, by rw [hv]; rfl, by omega, by rw [hav]; rfl, rfl⟩
  | [] => rw [hv] at hlen; simp at hlen
  | [_] => rw [hv] at hlen; simp at hlen
  | [_, _] => rw [hv] at hlen; simp at hlen

abbrev taskOf (t : Asked) (ρ : ℕ) : _root_.MoulinMajority.Task G := .batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ t.attempts.val

theorem usize_max_big (hw : System.Platform.numBits = 64) : 2 ^ 32 ≤ Usize.max := by
  simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]

theorem carried_iff [X : Rust.Ext] (hG : G.Ok) (hw : System.Platform.numBits = 64) {t : Asked} {ρ : ℕ}
    {rb : Bytes} (hf : t.Fits) (hk : t.kind = 2) (hl : Laid G ρ rb) (hseats : ∀ s ∈ t.parties, ∃ i ∈ G.members ρ, G.point i = s)
    (hok : (taskOf t ρ : _root_.MoulinMajority.Task G).Ok) (hsm : Small (taskOf t ρ : _root_.MoulinMajority.Task G)) :
    Parts.carried X t rb = true ↔ Carried' (taskOf t ρ : _root_.MoulinMajority.Task G) := by
  have hne : (G.members ρ).Nonempty := by
    obtain ⟨i, hi⟩ := hok.2.1
    exact ⟨i, (Finset.mem_filter.1 hi).1⟩
  have key : ∀ (tt : task.Task) (v : Committee), asked tt = t → bytes v.val = rb →
      Parts.value (batch.carried tt v) = some (decide (Carried' (taskOf t ρ : _root_.MoulinMajority.Task G))) := by
    intro tt v ha hv
    subst ha hv
    refine carried_value hG hok hsm hw ?_ ?_ (committeeHead_of_laid hG hl hne) ?_
    · have e : kindNo tt.kind = 2 := hk
      show tt.kind = .Batch
      cases h : tt.kind <;> rw [h] at e <;> first | rfl | exact absurd e (by decide)
    · show tt.parties.val.map (·.val) = (((G.members ρ).filter fun i => G.point i ∈ (asked tt).parties).sort (· ≤ ·)).map G.point
      rw [points_sort hG hf.parties.2.1 hseats]
      rfl
    · show tt.attempts.val = (byte tt.attempts).val; rfl
  constructor
  · intro h
    obtain ⟨tt, v, -, ha, hv, hval⟩ := of_decide_eq_true h
    rw [key tt v ha hv] at hval
    simpa using hval
  · intro hc
    refine decide_eq_true ?_
    have hlen : (encode t.parts).length ≤ Usize.max := by
      have := Asked.short hf; have := usize_max_big hw; omega
    have hrb : rb.length ≤ Usize.max := by
      rw [hl.2.1]; have := usize_max_big hw
      have : (G.members ρ).card ≤ 128 := Linking.Keep.card_on hG ρ
      omega
    obtain ⟨o, eo, ho⟩ := Aeneas.Std.WP.spec_imp_exists
      (task_read_spec (alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes (encode t.parts)) (by simpa [unbytes] using hlen))))
    have ht : taskIn (encode t.parts) = some t := taskIn_eq_some.2 ⟨hf, rfl⟩
    rw [show bytes (alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes (encode t.parts)) (by simpa [unbytes] using hlen))).val =
      encode t.parts by simp [alloc.vec.Vec.deref, alloc.vec.Vec.from_val], ht] at ho
    obtain ⟨tt, rfl, htt⟩ := Option.map_eq_some_iff.1 ho
    have hnorm := Aeneas.Std.WP.spec_imp_exists (task_read_normal (alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes (encode t.parts)) (by simpa [unbytes] using hlen))))
    obtain ⟨o', eo', ho'⟩ := hnorm
    rw [eo] at eo'
    have e' : some tt = o' := by simpa using eo'
    subst e'
    refine ⟨tt, alloc.vec.Vec.from (unbytes rb) (by simpa [unbytes] using hrb), ho' tt rfl, htt, by simp [alloc.vec.Vec.from_val], ?_⟩
    rw [key tt _ htt (by simp [alloc.vec.Vec.from_val])]
    simp [hc]

theorem signers_card_packed {S : Finset (Party G)} {key : KeyInfo} {K k w : ℕ} (hk : k ≠ 0) :
    (Task.batch S key ⟨K, k, w⟩ : _root_.MoulinMajority.Task G).signers.card = min w S.card := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  show ((S.sort (· ≤ ·)).take w).toFinset.card = _
  rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take,
    Finset.length_sort]

theorem carriedPacked_iff [X : Rust.Ext] (hG : G.Ok) (hw : System.Platform.numBits = 64) {t : Asked} {ρ : ℕ}
    {rb : Bytes} {k w : Fin 256} (hf : t.Fits) (hk : t.kind = 4) (hp : t.pack = some (k, w)) (hl : Laid G ρ rb)
    (hseats : ∀ s ∈ t.parties, ∃ i ∈ G.members ρ, G.point i = s) (hk0 : k ≠ 0)
    (hok : (Task.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ ⟨t.attempts.val, k.val, w.val⟩ : _root_.MoulinMajority.Task G).Ok) :
    Parts.carried X t rb = true ↔
      CarriedPacked (G := G) (.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ ⟨t.attempts.val, k.val, w.val⟩) := by
  set T : _root_.MoulinMajority.Task G := .batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ ⟨t.attempts.val, k.val, w.val⟩ with eT
  have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
  have hne : (G.members ρ).Nonempty := by
    obtain ⟨i, hi⟩ := hok.2.1
    exact ⟨i, (Finset.mem_filter.1 hi).1⟩
  have pok : _root_.MoulinMajority.Packed.Ok T := ⟨hG, hok, hkv⟩
  obtain ⟨i, hi⟩ := olds_head hok.2.1
  have hiold : i ∈ T.parties := (Finset.mem_sort _).1 (List.mem_of_mem_head? hi)
  have hne' : T.partyList ≠ [] := by intro h; rw [h] at hi; cases hi
  have hdb : dealBytes T i ≤ 2 ^ 24 ↔ CarriedPacked T := by
    have e : dealBytes T i = Form.size ((packing T (T.partyList.getLast hne') 2 {}).map (·.1)) := by
      rw [dealBytes, if_neg (show ¬ T.slots = 0 from hkv), List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne']
      simp only [Option.getD_some, List.flatMap_singleton, ByteBlame.sentForm, bareLink]
      rw [if_neg (not_not.2 (show _ ∈ Field.senders T (.packed 2) from List.getLast_mem hne'))]
      simp [sizeOf', Form.size, Function.comp_def]
    rw [e]
    unfold CarriedPacked
    rw [List.getLast?_eq_some_getLast hne']
    simp
  have key : ∀ (tt : task.Task) (v : Committee), asked tt = t → bytes v.val = rb →
      Parts.value (batch.carried tt v) = some (decide (CarriedPacked T)) := by
    intro tt v ha hv
    subst hv
    have e4 : kindNo tt.kind = 4 := by rw [show kindNo tt.kind = (asked tt).kind from rfl, ha]; exact hk
    have htk : tt.kind = .Packed := by
      cases h : tt.kind <;> rw [h] at e4 <;> first | rfl | exact absurd e4 (by decide)
    have hpk' : (asked tt).pack = some (byte tt.k, byte tt.w) := by simp [asked, htk]
    rw [ha, hp] at hpk'
    simp only [Option.some.injEq, Prod.mk.injEq] at hpk'
    obtain ⟨ek, ew⟩ := hpk'
    have hkind : tt.kind = kindOf T := by rw [htk]; simp [kindOf, T, hkv]
    have hs : tt.parties.val.map (·.val) = T.partyList.map G.point := by
      show _ = (((G.members ρ).filter fun i => G.point i ∈ t.parties).sort (· ≤ ·)).map G.point
      rw [points_sort hG hf.parties.2.1 hseats, ← ha]; rfl
    have ht : tt.attempts.val = T.attempts := by
      show tt.attempts.val = t.attempts.val; rw [← ha]; rfl
    have hcard : T.signers.card = min w.val T.parties.card := signers_card_packed hkv
    have hlen : T.partyList.length = T.parties.card := Finset.length_sort _
    have h3 := (((hG.2 ρ).2.2).resolve_left hne.ne_empty).1
    have hK := hok.2.2.2
    simp only [T] at hK
    obtain ⟨-, hfk, htw, hwS⟩ := hK.2.2.2.resolve_left (fun h => hkv h.1)
    have hp3 : tt.k.val = T.slots ∧ min tt.w.val T.partyList.length = T.signers.card ∧ 2 * T.f + 1 ≤ T.signers.card := by
      have ekv : tt.k.val = k.val := (congrArg Fin.val ek).symm
      have ewv : tt.w.val = w.val := (congrArg Fin.val ew).symm
      refine ⟨ekv, ?_, ?_⟩
      · rw [ewv, hlen, hcard]
      · rw [hcard]
        show 2 * ((G.threshold ρ - 1) / 2) + 1 ≤ min w.val _
        have hS : T.parties.card = ((G.members ρ).filter fun i => G.point i ∈ t.parties).card := rfl
        rw [hS]
        have : G.threshold ρ ≤ w.val := htw
        have : w.val ≤ ((G.members ρ).filter fun i => G.point i ∈ t.parties).card := hwS
        omega
    obtain ⟨b, eb, hb⟩ := Aeneas.Std.WP.spec_imp_exists
      (carried_packed_spec pok hw hiold hkind hs (committeeHead_of_laid hG hl hne) ht hp3)
    rw [eb, Parts.value, returned_of_ok, hb]
    simp only [hdb]
  constructor
  · intro h
    obtain ⟨tt, v, -, ha, hv, hval⟩ := of_decide_eq_true h
    rw [key tt v ha hv] at hval
    simpa using hval
  · intro hc
    refine decide_eq_true ?_
    have hlen : (encode t.parts).length ≤ Usize.max := by
      have := Asked.short hf; have := usize_max_big hw; omega
    have hrb : rb.length ≤ Usize.max := by
      rw [hl.2.1]; have := usize_max_big hw
      have : (G.members ρ).card ≤ 128 := Linking.Keep.card_on hG ρ
      omega
    obtain ⟨o, eo, ho⟩ := Aeneas.Std.WP.spec_imp_exists
      (task_read_spec (alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes (encode t.parts)) (by simpa [unbytes] using hlen))))
    have ht : taskIn (encode t.parts) = some t := taskIn_eq_some.2 ⟨hf, rfl⟩
    rw [show bytes (alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes (encode t.parts)) (by simpa [unbytes] using hlen))).val =
      encode t.parts by simp [alloc.vec.Vec.deref, alloc.vec.Vec.from_val], ht] at ho
    obtain ⟨tt, rfl, htt⟩ := Option.map_eq_some_iff.1 ho
    have hnorm := Aeneas.Std.WP.spec_imp_exists (task_read_normal (alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes (encode t.parts)) (by simpa [unbytes] using hlen))))
    obtain ⟨o', eo', ho'⟩ := hnorm
    rw [eo] at eo'
    have e' : some tt = o' := by simpa using eo'
    subst e'
    refine ⟨tt, alloc.vec.Vec.from (unbytes rb) (by simpa [unbytes] using hrb), ho' tt rfl, htt, by simp [alloc.vec.Vec.from_val], ?_⟩
    rw [key tt _ htt (by simp [alloc.vec.Vec.from_val])]
    simp [hc]

theorem committeeHead_card (hG : G.Ok) {ρ : ℕ} {v : Committee} (hl : Laid G ρ (bytes v.val))
    (hne : (G.members ρ).Nonempty) : CommitteeHead v (G.f ρ) (G.members ρ).card := by
  obtain ⟨h3, hlen, -⟩ := hl
  have ht := ((hG.2 ρ).2.2).resolve_left hne.ne_empty
  have hmost : Moulin.Proof.Up.most (G.params ρ) ≤ 128 := by cases G.params ρ <;> decide
  have hc : (G.members ρ).card ≤ 128 := Linking.Keep.card_on hG ρ
  match hv : v.val with
  | a :: b :: c :: rest =>
    rw [hv] at h3
    simp only [bytes, List.map_cons, List.take_succ_cons, List.take_zero, List.cons.injEq] at h3
    obtain ⟨ha, hb, -⟩ := h3
    have hav : a.val = G.threshold ρ := by
      have := congrArg Fin.val ha
      rw [byte_val, Fin.val_ofNat] at this
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hbv : b.val = (G.members ρ).card := by
      have := congrArg Fin.val hb
      rw [byte_val, Fin.val_ofNat] at this
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨a, b, by rw [hv]; rfl, by rw [hv]; rfl, by omega, by rw [hav]; rfl, hbv⟩
  | [] => rw [hv] at hlen; simp at hlen
  | [_] => rw [hv] at hlen; simp at hlen
  | [_, _] => rw [hv] at hlen; simp at hlen
end SoundCarried
end Refine.MoulinMajorityFull
