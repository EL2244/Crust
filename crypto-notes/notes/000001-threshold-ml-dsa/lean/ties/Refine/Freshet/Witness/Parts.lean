import Refine.Freshet.Statement.Live
import Refine.Freshet.Proof.Game.Dealt.Lists
import Refine.Freshet.Proof.Table
import Refine.Nilas.Proof.Game.Tables
import Refine.Freshet.Proof.Members
/-! # Parts of the runs through the host -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function
open Refine.RangeKeys.Spec (cut pack zeros lagrange points numbers Expands)
open Refine.RangeKeys (Wide Gives)
open Refine.Nilas.Code (value value_ok sigOf Hashed)
open _root_.Freshet

theorem slice_bytes {b : Bytes} (h : b.length < 2 ^ 32) : bytes (slice b).val = b ∧ (slice b).val.length = b.length := by
  have big := usize_big
  have e : bytes (slice b).val = b := by rw [slice, dif_pos (by omega), Slice.from_val, bytes_unbytes]
  exact ⟨e, by rw [← bytes_length, e]⟩
theorem number_be {x u v : Bytes} {a b n k : ℕ} (e : x.drop a = u ++ be n k ++ v) (hu : u.length = b) (hk : k < 256 ^ n) :
    numberAt x (a + b) n = k := by
  rw [numberAt, Dealt.cut_of_drop e hu (be_length ..), be, List.reverse_reverse, number_le, Nat.mod_eq_of_lt hk]
/-- Terms of the form that a reader gives are read back. -/
theorem read_terms {s : Spec.Setting} {τ : Terms} (h : τ.Ok s) (head rest : Bytes) :
    readTerms s (head ++ τ.bytes ++ rest) head.length = .ok (τ, head.length + τ.bytes.length) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, a3, a4, -⟩ := keyCount_ok h3
  have a5 : τ.first + τ.views < 2 ^ 64 := by unfold keyCount at h3; split at h3; exacts [(nomatch h3), by omega]
  have a6 : s.span ≤ 1024 := by unfold Setting.span; split_ifs <;> omega
  have l : τ.bytes.length = 15 + τ.note.length + 1952 * τ.count := by
    simp only [Terms.bytes, List.length_append, le_length, be_length, h4]; omega
  have lx : (head ++ τ.bytes ++ rest).length = head.length + τ.bytes.length + rest.length := by simp only [List.length_append]
  have d : (head ++ τ.bytes ++ rest).drop head.length = τ.bytes ++ rest := by rw [List.append_assoc, List.drop_left]
  generalize head ++ τ.bytes ++ rest = x at lx d
  generalize head.length = a at lx d
  have e0 : x[a]!.val = τ.note.length := by
    have : x[a]! = (x.drop a)[0]! := by simp
    rw [this, d]
    simp [Terms.bytes, le]
    omega
  have n1 : (le 1 τ.note.length ++ τ.note).length = 1 + τ.note.length := by simp
  have e1 : cut x (a + 1) τ.note.length = τ.note := Dealt.cut_of_drop (u := le 1 τ.note.length)
    (w := be 8 τ.first ++ be 4 τ.views ++ be 2 τ.span ++ τ.keys ++ rest) (by simp only [d, Terms.bytes, List.append_assoc]) (le_length ..) rfl
  have e2 : numberAt x (a + 1 + τ.note.length) 8 = τ.first := by
    rw [Nat.add_assoc]
    exact number_be (v := be 4 τ.views ++ be 2 τ.span ++ τ.keys ++ rest) (by simp only [d, Terms.bytes, List.append_assoc]) n1 (by omega)
  have e3 : numberAt x (a + 1 + τ.note.length + 8) 4 = τ.views := by
    rw [Nat.add_assoc a, Nat.add_assoc a]
    exact number_be (u := le 1 τ.note.length ++ τ.note ++ be 8 τ.first) (v := be 2 τ.span ++ τ.keys ++ rest)
      (by simp only [d, Terms.bytes, List.append_assoc]) (by simp; omega) (by omega)
  have e4 : numberAt x (a + 1 + τ.note.length + 12) 2 = τ.span := by
    rw [Nat.add_assoc a, Nat.add_assoc a]
    exact number_be (u := le 1 τ.note.length ++ τ.note ++ be 8 τ.first ++ be 4 τ.views) (v := τ.keys ++ rest)
      (by simp only [d, Terms.bytes, List.append_assoc]) (by simp; omega) (by omega)
  have e5 : cut x (a + 1 + τ.note.length + 14) (1952 * τ.count) = τ.keys := by
    rw [Nat.add_assoc a, Nat.add_assoc a]
    exact Dealt.cut_of_drop (u := le 1 τ.note.length ++ τ.note ++ be 8 τ.first ++ be 4 τ.views ++ be 2 τ.span) (w := rest)
      (by simp only [d, Terms.bytes, List.append_assoc]) (by simp; omega) h4
  unfold readTerms
  simp only [e0, e1, e2, e3, e4, h3, ok_bind, e5]
  rw [if_neg, if_neg (by omega), l]
  · exact congrArg (fun e => Except.ok (τ, e)) (by omega)
  · rintro (c | c | c)
    · omega
    · rw [c] at e0; exact absurd e0.symm (by simp; omega)
    · omega
/-- A list of four parties that the first c of them sign. -/
theorem signers_first {c : ℕ} (h : c ≤ 4) {rest : Bytes} (l : rest.length = 3309 * c) :
    signers ⟨4⟩ c (listHead ⟨4⟩ (.range' 1 c) ++ rest) = some (.range' 1 c) := by
  have e : listHead ⟨4⟩ (.range' 1 c) = [0, 4, .ofNat 256 (2 ^ c - 1)] := by interval_cases c <;> decide
  have m : marked ⟨4⟩ ([0, 4, .ofNat 256 (2 ^ c - 1)] ++ rest) = .range' 1 c := by
    have : marked ⟨4⟩ ([0, 4, .ofNat 256 (2 ^ c - 1)] ++ rest) =
        ((List.range 8).filter fun i => (Fin.ofNat 256 (2 ^ c - 1)).val.testBit (i % 8)).map (· + 1) := by
      refine congrArg _ (List.filter_congr fun i hi => ?_)
      rw [Nat.div_eq_of_lt (show i < 8 from List.mem_range.1 hi)]; rfl
    rw [this]
    interval_cases c <;> decide
  rw [e, signers, m, if_pos]
  refine ⟨h, by simp [Setting.listLen, l]; omega, rfl, rfl, List.length_range', fun i hi => ?_⟩
  have := List.mem_range'_1.1 hi
  show i ≤ 4
  omega
theorem keyAt_flatten {key : Fin 4 → Bytes} (l : ∀ i, (key i).length = 1952) (i : Fin 4) : keyAt (List.ofFn key).flatten i = key i := by
  have e : (List.ofFn key).flatten = (List.range 4).flatMap fun j => key (.ofNat 4 j) := by
    simp [List.ofFn_succ, List.range_succ]; rfl
  rw [keyAt, e, Dealt.cut_flat _ (fun _ _ => l _) i.isLt, Fin.ofNat_val_eq_self]
theorem flatten_length {key : Fin 4 → Bytes} (l : ∀ i, (key i).length = 1952) : (List.ofFn key).flatten.length = 4 * 1952 := by
  simp [List.ofFn_succ, l]
variable [Lock] {S : ShortLived.Signer}
theorem lax_verify (C : Calls (small S lax)) (g a pk m σ) :
    (C.O g a).verify 65 pk m σ = true ↔ fix 32 pk ≠ a.1 ∧ σ.length = 3309 := by
  have e := C.verify g a pk m σ
  have one {p r : Prop} (e : PMF.pure p = PMF.pure r) : r ↔ p := by
    have : p ∈ (PMF.pure r).support := e ▸ (PMF.mem_support_pure_iff p p).2 rfl
    rw [(PMF.mem_support_pure_iff r p).1 this]
  unfold Keys.check at e
  split at e
  · next c => exact (one e).trans (by simp [c])
  · next c => exact (one e).trans (by simp [c])
/-- Four distinct keys are enrolled. -/
theorem host_enrol (hw : Wide) (C : Calls (small S lax)) (g a) {x : setting.Setting} (hx : SettingIs x ⟨4⟩) {key : Fin 4 → Bytes}
    (inj : Injective key) (l : ∀ i, (key i).length = 1952) : ∃ m : members.Members,
    bytes m.keys.val = (List.ofFn key).flatten ∧ ∀ s : State (small S lax), s.members = none →
      @host _ (small S lax) (C.X (C.O g a)) x a (fun i => (key i, ())) (.enrol (slice (List.ofFn key).flatten)) s =
        pure (some (.ok ([], none)), { s with members := some m }) := by
  have lf := flatten_length l
  have e := (slice_bytes (b := (List.ofFn key).flatten) (by omega)).1
  obtain ⟨r, er, hr⟩ := spec_imp_exists ((@lists (C.O g a) ⟨4⟩ (C.X (C.O g a)) x ⟨hw, C.runs g a, hx⟩).1
    (arr 61#usize (small S lax).frame) (slice (List.ofFn key).flatten))
  have nodup : ((List.range 4).map (keyAt (List.ofFn key).flatten)).Nodup := List.nodup_range.map_on fun i hi j hj c =>
    congrArg Fin.val (inj ((keyAt_flatten l ⟨i, List.mem_range.1 hi⟩).symm.trans (c.trans (keyAt_flatten l ⟨j, List.mem_range.1 hj⟩))))
  rw [e, newMembers, if_neg (by rw [lf]; decide), if_pos nodup] at hr
  rcases r with m | _
  swap; · cases hr
  refine ⟨m, (congrArg Members.keys (Except.ok.inj hr.1)).symm, fun s hs => ?_⟩
  refine (if_pos ⟨hs, fun i _ => by rw [e]; exact keyAt_flatten l i⟩).trans ?_
  rw [step, value_ok er]

end Refine.Freshet.Code
