import Rime.Counted.Proof.Bytes.Onto
import Rime.Proof.HashBytes.Read
import Rime.Proof.KeyGeneration.ShellRunList
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
namespace Rime.Counted.Strings
open Classical Finset Function
open Rime
open Common (Bytes)
open Rime.Encoding (setNo digs wide wraps members le16)
variable {x : Caps} {ps : List Bytes} {fs : List Slot} {l m : ℕ}

theorem row_small {ρ : Row} (h : ρ ∈ Rime.rows) : ρ.n ≤ 5 ∧ 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ 5 ≤ ρ.K ∧ ρ.K ≤ 244 ∧ 10 ≤ bits 1 ∧ bits 1 ≤ 13 ∧
    ρ.n.choose (ρ.t - 1) ≤ 10 := (by decide : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5 ∧ 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ 5 ≤ ρ.K ∧ ρ.K ≤ 244 ∧ 10 ≤ bits 1 ∧
      bits 1 ≤ 13 ∧ ρ.n.choose (ρ.t - 1) ≤ 10) _ h
theorem parts_le (h : x.ρ ∈ Rime.rows) : (pieceSets x.G).length ≤ 10 := (Costs.parts_length x.G).trans (row_small h).2.2.2.2.2.2.2
theorem wire_fits (x : Caps) : x.C.w.Fits :=
  ⟨bytes_injective 2592, bytes_injective 1568, bytes_injective 1568, bytes_length (n := 2592), bytes_length (n := 1568)⟩
theorem sound (h : x.ρ ∈ Rime.rows) : x.C.Sound := Whole.sounds.2 _ h _ _ (wire_fits x) (Or.inl rfl)
theorem fills_nil : Fills ps [] ↔ ps = [] := List.forall₂_nil_right_iff
theorem fills_cons {c : ℕ → Prop} : Fills ps ((l, c) :: fs) ↔ ∃ v t, ps = v :: t ∧ v.length = l ∧ c (body v) ∧ Fills t fs :=
  List.forall₂_cons_right_iff.trans ⟨fun ⟨v, t, a, b, e⟩ => ⟨v, t, e, a.1, a.2, b⟩, fun ⟨v, t, e, a, a', b⟩ => ⟨v, t, ⟨a, a'⟩, b, e⟩⟩
theorem fills_free : Fills ps (free l :: fs) ↔ ∃ (d : B l) (t : _), ps = d.bytes :: t ∧ Fills t fs := fills_cons.trans
  ⟨fun ⟨_, t, e, a, _, b⟩ => let ⟨d, u⟩ := of_len a; ⟨d, t, u ▸ e, b⟩, fun ⟨d, t, e, b⟩ => ⟨_, t, e, bytes_length d, trivial, b⟩⟩
theorem fills_two : Fills ps (free 2 :: fs) ↔ ∃ j t, ps = le16 j :: t ∧ j < 2 ^ 16 ∧ Fills t fs := fills_cons.trans
  ⟨fun ⟨_, t, e, a, _, b⟩ => ⟨_, t, (two_bytes a).2.symm ▸ e, (two_bytes a).1, b⟩, fun ⟨_, t, e, _, b⟩ => ⟨_, t, e, rfl, trivial, b⟩⟩
theorem fills_spelt {s : String} : Fills ps (spelt s :: fs) ↔ ∃ t, ps = ascii s :: t ∧ Fills t fs := fills_cons.trans
  ⟨fun ⟨_, t, e, a, c, b⟩ => ⟨t, body_inj (a.trans (ascii_len s).symm) c ▸ e, b⟩, fun ⟨t, e, b⟩ => ⟨_, t, e, ascii_len s, rfl, b⟩⟩
theorem fills_zero : Fills ps ((2, (· = 0)) :: fs) ↔ ∃ t, ps = le16 0 :: t ∧ Fills t fs := fills_cons.trans
  ⟨fun ⟨_, t, e, a, c, b⟩ => ⟨t, by rw [e, ← c, (two_bytes a).2], b⟩, fun ⟨t, e, b⟩ => ⟨_, t, e, rfl, rfl, b⟩⟩
theorem fills_byte : Fills ps ((1, (· < 64)) :: fs) ↔ ∃ (r : Fin 64) (t : _), ps = [Fin.ofNat 256 r] :: t ∧ Fills t fs := fills_cons.trans
  ⟨fun ⟨v, t, e, a, c, b⟩ => ⟨⟨_, c⟩, t, e.trans (congrArg (· :: t) (body_inj (v := [Fin.ofNat 256 (body v)]) a (by
    simp only [body_cons, Fin.val_ofNat, show body [] = 0 from rfl]; omega))), b⟩,
  fun ⟨r, t, e, b⟩ => ⟨_, t, e, rfl, by have := r.2; simp only [body_cons, Fin.val_ofNat, show body [] = 0 from rfl]; omega, b⟩⟩
section
variable (h : x.ρ ∈ Rime.rows)
include h
theorem fills_set : Fills ps (aSet x m :: fs) ↔ ∃ (S : {S : Finset (Fin x.ρ.n) // #S = m}) (t : _), ps = le16 (setNo S.1) :: t ∧ Fills t fs :=
  fills_cons.trans ⟨fun ⟨_, t, e, a, c, b⟩ => let ⟨S, u⟩ := mask_iff.1 c; ⟨S, t, by rw [e, u, (two_bytes a).2], b⟩,
    fun ⟨S, t, e, b⟩ => ⟨_, t, e, rfl, mask_iff.2 ⟨S, (body_le16 ((setNo_lt _).trans_le
      (Nat.pow_le_pow_right two_pos (by have := (row_small h).1; omega)))).symm⟩, b⟩⟩
theorem fills_party : Fills ps (aParty x :: fs) ↔ ∃ (i : Party x.G) (t : _), ps = le16 (number i) :: t ∧ Fills t fs :=
  fills_cons.trans ⟨fun ⟨v, t, e, a, c, b⟩ => ⟨⟨body v - 1, show _ < x.ρ.n by omega⟩, t, by
      change ps = le16 (body v - 1 + 1) :: t
      rw [e, Nat.sub_add_cancel c.1, (two_bytes a).2], b⟩,
    fun ⟨i, t, e, b⟩ => ⟨_, t, e, rfl, by
      have : i.val < x.ρ.n := i.2
      have := (row_small h).1
      rw [body_le16 (by unfold number; omega)]; unfold number; omega, b⟩⟩
theorem fills_try : Fills ps (aTry x :: fs) ↔ ∃ (k : Fin x.ρ.K) (t : _), ps = le16 k :: t ∧ Fills t fs :=
  fills_cons.trans ⟨fun ⟨v, t, e, a, c, b⟩ => ⟨⟨body v, c⟩, t, by rw [e, (two_bytes a).2], b⟩,
    fun ⟨k, t, e, b⟩ => ⟨_, t, e, rfl, by have := k.2; have := row_small h; rw [body_le16 (by omega)]; exact k.2, b⟩⟩
end

theorem entry_fits {e : Entry x.G} (h : SizedEntry e) : entryLen (entryBytes x.C.w e).length := by
  rw [entry_len (wire_fits x), entryLen]
  rcases e with e | e | ⟨a, b, c, d, e⟩ | e
  · have : e.deals.length < 5 := h
    simp only; omega
  · simp
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain rfl : d = none := by simpa using h3
    replace h2 : c.length = a.length := h2
    replace h1 : a.length < 5 := h1
    rcases e with _ | e
    · simp only [Option.elim, Option.isSome_none, Bool.false_eq_true, if_false]; omega
    · have := List.length_pos_iff.2 (h4 e rfl)
      simp only [Option.elim, Option.isSome_none, Bool.false_eq_true, if_false]
      rw [show 64 * a.length + (64 + 64 * c.length + 0) + (64 + 4416 * e.2.length) - 128 = 128 * a.length + 4416 * e.2.length by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 128 * a.length < 4416 by omega)]
      omega
  · simp only; split_ifs <;> omega
theorem split_at (v : Bytes) (a : ℕ) (h : a ≤ v.length) : ∃ s t, v = s ++ t ∧ s.length = a ∧ a + t.length = v.length :=
  ⟨v.take a, v.drop a, (List.take_append_drop ..).symm, by simp; omega, by simp; omega⟩
theorem entry_onto {v : Bytes} (h : entryLen v.length) : ∃ e : Entry x.G, SizedEntry e ∧ entryBytes x.C.w e = v := by
  have three (a : ℕ) (ha : a < 5) (img : Option (Dig × List Wide)) (hi : ∀ z ∈ img, z.2 ≠ []) (s : Bytes) (l : s.length = 64 + 128 * a) :
      ∃ e : Entry x.G, SizedEntry e ∧ entryBytes x.C.w e = s ++ img.elim [] fun z => z.1.bytes ++ z.2.flatMap wide := by
    obtain ⟨s₁, s, rfl, l₁, k⟩ := split_at s (64 * a) (by omega)
    obtain ⟨s₂, s, rfl, l₂, k'⟩ := split_at s 64 (by omega)
    obtain ⟨t, lt, rfl⟩ := digs_onto l₁; obtain ⟨d, rfl⟩ := of_len l₂
    obtain ⟨i, li, rfl⟩ := digs_onto (v := s) (k := a) (by omega)
    exact ⟨.three ⟨t, d, i, none, img⟩, ⟨lt ▸ ha, li.trans lt.symm, by simp, hi⟩, by simp [entryBytes, idsBytes]⟩
  rcases h with h | h | h | h | h | h
  · exact ⟨.four none, trivial, (List.length_eq_zero_iff.1 h).symm⟩
  · obtain ⟨d, rfl⟩ := of_len h; exact ⟨.four (some d), trivial, rfl⟩
  · obtain ⟨s, t, rfl, a, b⟩ := split_at v 1568 (by omega)
    obtain ⟨d, rfl⟩ := of_len a; obtain ⟨k, rfl⟩ := of_len (v := t) (n := 32) (by omega)
    exact ⟨.two ⟨d, k⟩, trivial, rfl⟩
  · obtain ⟨s, t, rfl, a, b⟩ := split_at v 32 (by omega)
    obtain ⟨s', t, rfl, a', b'⟩ := split_at t 64 (by omega)
    obtain ⟨d, rfl⟩ := of_len a; obtain ⟨k, rfl⟩ := of_len a'
    obtain ⟨i, li, rfl⟩ := digs_onto (v := t) (k := t.length / 64) (by omega)
    exact ⟨.one ⟨d, k, i⟩, show i.length < 5 by omega, by simp [entryBytes]⟩
  · simpa using three ((v.length - 64) / 128) (by omega) none nofun v (by omega)
  · obtain ⟨s, t, rfl, a, b⟩ := split_at v (64 + 128 * ((v.length - 128) % 4416 / 128)) (by omega)
    obtain ⟨s', t, rfl, a', b'⟩ := split_at t 64 (by omega)
    obtain ⟨d, rfl⟩ := of_len a'
    obtain ⟨i, li, rfl⟩ := flat_onto (fun _ => wide_onto) (v := t) (k := t.length / 4416) (by omega)
    exact three _ (by omega) (some (d, i)) (by rintro _ ⟨⟩ (rfl : i = []); simp only [List.flatMap_nil, List.length_nil] at *; omega) s a
theorem ids_sum : ∀ n ≤ 5, ((List.finRange n).map fun j => 64 + 64 * ((List.finRange n).filter (j < ·)).length).sum = 32 * n * (n + 1) := by
  intro n h; interval_cases n <;> decide
theorem slice_body (u w : Bytes) : slice (body (u ++ w)) u.length w.length = body w := by
  rw [slice, body_append, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (body_lt u), zero_add, Nat.mod_eq_of_lt (body_lt w)]
def pubSlot (x : Caps) : Slot := (pubStart x - 72 + pubImages x, fun v => under23 14 (slice v (pubStart x - 72) (pubImages x)))
section
variable (h : x.ρ ∈ Rime.rows)
include h
theorem pub_fits {P : Public x.G} (k : ∀ j, Rime.Listed j (P.ids j).2.1 (P.ids j).2.2) : Fills [publicBytes x.C.w P] [pubSlot x] := by
  have a : (P.rho.bytes ++ P.sid.bytes ++ (parties x.G).flatMap fun j => idsBytes x.C.w (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2).length =
      pubStart x - 72 := by
    rw [List.length_append, List.length_flatMap, List.map_congr_left (g := fun j => 64 + 64 * (above j).length) fun j _ => by
      rw [ids_len (wire_fits x), (k j).1, show (P.ids j).2.2 = none by simpa using (k j).2]; rfl]
    have := ids_sum _ (row_small h).1
    change ((parties x.G).map fun j => 64 + 64 * (above j).length).sum = _ at this
    rw [this, pubStart]; simp; omega
  have b : ((pieceSets x.G).flatMap fun C => wide (Wide.of (P.img C))).length = pubImages x := flat_len _ _ (fun _ => wide_len _) _
  refine .cons ⟨by rw [publicBytes, List.length_append, a, b]; rfl, ?_⟩ .nil
  change under23 14 (slice (body (_ ++ _)) _ _)
  rw [← a, ← b, slice_body, under_wides (parts_le h)]
  exact fun C _ i => (Nat.mod_le ..).trans_lt (ZMod.val_lt _)
theorem pub_onto (f : Fills ps [pubSlot x]) :
    ∃ P : Public x.G, (∀ j, Rime.Listed j (P.ids j).2.1 (P.ids j).2.2) ∧ ps = [publicBytes x.C.w P] := by
  obtain ⟨v, _, rfl, l, c, rfl⟩ : ∃ v t, ps = v :: t ∧ _ ∧ _ ∧ t = [] := by simpa only [fills_nil] using fills_cons.1 f
  obtain ⟨s, t, rfl, a, b⟩ := split_at v (pubStart x - 72) (by omega)
  have b : t.length = pubImages x := by omega
  rw [← a, ← b, slice_body] at c
  obtain ⟨g, hg, rfl⟩ := each_onto (fun _ => 4416) _ (Keygen.Shell.On.nodup_parts x.G) t (by simp [b, pubImages, mul_comm])
  choose w hw using fun C => wide_onto (hg C)
  rw [← funext hw, under_wides (parts_le h)] at c
  unfold pubStart at a
  obtain ⟨s₁, s, rfl, a₁, b₁⟩ := split_at s 32 (by omega)
  obtain ⟨s₂, s, rfl, a₂, b₂⟩ := split_at s 64 (by omega)
  obtain ⟨rho, rfl⟩ := of_len a₁; obtain ⟨sid, rfl⟩ := of_len a₂
  obtain ⟨i, hi, rfl⟩ := each_onto (fun j : Party x.G => 64 + 64 * (above j).length) _ (List.nodup_finRange _) s
    (Eq.trans (by omega) (ids_sum _ (row_small h).1).symm)
  have this : ∀ j, ∃ (d : Dig) (l : List Dig), l.length = (above j).length ∧ d.bytes ++ digs l = i j := fun j => by
    obtain ⟨u, u', e, a, b⟩ := split_at (i j) 64 (by rw [hi]; omega)
    obtain ⟨d, rfl⟩ := of_len a; obtain ⟨l, ll, rfl⟩ := digs_onto (v := u') (k := (above j).length) (by rw [hi] at b; omega)
    exact ⟨d, l, ll, e.symm⟩
  choose d l ll e using this
  refine ⟨⟨rho, sid, fun j => (d j, l j, none), fun C k => ((w C k).val : ℕ)⟩, fun j => ⟨ll j, by simp⟩, ?_⟩
  have u : (pieceSets x.G).flatMap g = (pieceSets x.G).flatMap fun C => wide (Wide.of fun k => ((w C k).val : ℕ)) :=
    List.flatMap_congr fun C hC => (hw C).symm.trans (congrArg wide (funext fun k => Fin.ext (by
      simp only [Wide.of, Fin.val_ofNat, ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt (c C hC k), Nat.mod_eq_of_lt (w C k).2])))
  rw [publicBytes, u, ← funext e]
  simp [idsBytes, parties]
end
end Rime.Counted.Strings
