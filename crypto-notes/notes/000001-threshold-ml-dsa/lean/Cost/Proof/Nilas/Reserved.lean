import Cost.Proof.Nilas.Plan
/-! # The test for strings that are kept for vouches -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)

theorem le_onto (k : ℕ) (y : Bytes) (h : y.length = k) : _root_.Nilas.le k (body y) = y := by
  subst h
  refine List.ext_getElem (by simp [_root_.Nilas.le]) fun i _ hi => Fin.ext ?_
  have := body_getD y i
  simp only [_root_.Nilas.le, List.getElem_ofFn, Fin.ofNat, pow8]
  rw [List.getD_eq_getElem _ _ hi] at this; exact this
theorem pack_onto (y : Bytes) (h : y.length = 1920) : ∃ t : Vec 6 (Fin 1024), bitPack 10 (fun i => (t i : ℕ)) = y := by
  refine ⟨fun i => ⟨body y / 2 ^ (10 * i.val) % 1024, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have all (x : ℕ) : ∀ n, ∑ i : Fin n, x / 2 ^ (10 * i.val) % 1024 * 2 ^ (10 * i.val) = x % 2 ^ (10 * n) := fun n => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => rw [Fin.sum_univ_castSucc, Nat.mul_succ, pow_add, Nat.mod_mul]; simp only [Fin.val_castSucc, Fin.val_last, ih]; rw [Nat.mul_comm (2 ^ (10 * n))]; rfl
  have lt := body_lt y
  rw [h] at lt
  refine Eq.trans ?_ (le_onto 1920 y h)
  unfold bitPack _root_.Nilas.le
  simp only [all, Nat.mod_eq_of_lt (show body y < 2 ^ (10 * (6 * 256)) from lt)]
theorem reserved_iff (T : ℕ) (ctx M : Bytes) : Reserved T ctx M ↔ ctx = vouchContext ∧ T + 2034 ≤ M.length ∧
    (M.getD 64 0).val = T % 256 ∧ (M.getD (T + 2033) 0).val = (M.length - (T + 2034)) % 256 := by
  refine and_congr_right fun _ => ⟨?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · rintro ⟨v, rfl, rfl⟩
    have l : v.pk.encode.length = 1952 := by simp [PK.encode_form, length_pack]
    have le1 (n : ℕ) : _root_.Nilas.le 1 n = [Fin.ofNat 256 n] := by simp [_root_.Nilas.le]
    have l8 (n : ℕ) : (_root_.Nilas.le 8 n).length = 8 := List.length_ofFn
    have get (x z : Bytes) (y : Fin 256) (n : ℕ) (e : x.length = n) : (x ++ y :: z).getD n 0 = y := by subst e; simp
    refine ⟨by simp [Vouch.bytes, Terms.bytes, l, le1, l8]; omega, ?_, ?_⟩
    · rw [show v.bytes = List.ofFn v.h ++ Fin.ofNat 256 v.S.length :: (v.S.map (Fin.ofNat 256) ++ v.pk.encode ++ v.terms.bytes) by
        simp only [Vouch.bytes, le1, List.append_assoc, List.cons_append, List.nil_append], get _ _ _ 64 List.length_ofFn]; rfl
    · rw [show v.bytes.length - (v.S.length + 2034) = v.terms.free.length by simp [Vouch.bytes, Terms.bytes, l, le1, l8]; omega,
        show v.bytes = (List.ofFn v.h ++ _root_.Nilas.le 1 v.S.length ++ v.S.map (Fin.ofNat 256) ++ v.pk.encode ++
          (_root_.Nilas.le 8 v.terms.notBefore ++ _root_.Nilas.le 8 v.terms.notAfter)) ++ Fin.ofNat 256 v.terms.free.length :: v.terms.free by
        simp only [Vouch.bytes, Terms.bytes, le1, List.append_assoc, List.cons_append, List.nil_append],
        get _ _ _ (v.S.length + 2033) (by simp only [List.length_append, List.length_ofFn, le1, l, l8, List.length_map, List.length_singleton]; omega)]; rfl
  · have cut (n : ℕ) (y : Bytes) (e : n ≤ y.length) : ∃ a z : Bytes, y = a ++ z ∧ a.length = n := ⟨y.take n, y.drop n, by simp, by simpa⟩
    obtain ⟨a₁, M, rfl, e₁⟩ := cut 64 M (by omega)
    obtain _ | ⟨t, M⟩ := M; · simp at h1; omega
    simp only [List.length_append, List.length_cons] at h1
    obtain ⟨a₂, M, rfl, e₂⟩ := cut T M (by omega)
    obtain ⟨a₃, M, rfl, e₃⟩ := cut 32 M (by simp at h1; omega)
    obtain ⟨a₄, M, rfl, e₄⟩ := cut 1920 M (by simp at h1; omega)
    obtain ⟨a₅, M, rfl, e₅⟩ := cut 8 M (by simp at h1; omega)
    obtain ⟨a₆, M, rfl, e₆⟩ := cut 8 M (by simp at h1; omega)
    obtain _ | ⟨f, M⟩ := M; · simp at h1; omega
    obtain ⟨t1, ht⟩ := pack_onto a₄ e₄
    have get (x z : Bytes) (y : Fin 256) (n : ℕ) (e : x.length = n) : (x ++ y :: z).getD n 0 = y := by subst e; simp
    rw [get _ _ _ _ e₁] at h2
    rw [show a₁ ++ t :: (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ f :: M))))) = (a₁ ++ t :: (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ a₆))))) ++ f :: M by simp,
      get _ _ _ _ (by simp; omega), show ((a₁ ++ t :: (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ a₆))))) ++ f :: M).length - (T + 2034) = M.length by simp; omega] at h3
    refine ⟨⟨fun i => a₁[i.val], a₂.map Fin.val, ⟨fun i => a₃[i.val], 0, t1⟩, ⟨body a₅, body a₆, M⟩⟩, by simpa, ?_⟩
    have o₁ : List.ofFn (fun i : Fin 64 => a₁[i.val]) = a₁ := List.ext_getElem (by simp [e₁]) fun i _ _ => List.getElem_ofFn ..
    have o₃ : List.ofFn (fun i : Fin 32 => a₃[i.val]) = a₃ := List.ext_getElem (by simp [e₃]) fun i _ _ => List.getElem_ofFn ..
    have le1 (n : ℕ) (y : Fin 256) (e : y.val = n % 256) : _root_.Nilas.le 1 n = [y] := by simp [_root_.Nilas.le, Fin.ofNat, Fin.ext_iff, e]
    have back : (a₂.map Fin.val).map (Fin.ofNat 256) = a₂ := by simp [List.map_map, Function.comp_def]
    simp only [Vouch.bytes, Terms.bytes, PK.encode_form, o₁, o₃, ht, back, le_onto 8 _ e₅, le_onto 8 _ e₆, List.length_map, e₂, le1 _ _ h2, le1 _ _ h3,
      List.append_assoc, List.cons_append, List.nil_append]
theorem reservedCode : ReservedCode := fun T hT => by
  have s : T.size ≤ 8 := Nat.size_le.2 (by omega)
  have : Sized (.num T) 9 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun E ctx M => ?_, ?_⟩
  · let v := code (ctx, M); let j := v.size
    have e : j = (code ctx).size + (code M).size + 1 := rfl
    have a : Ev E v ctx (sized j) .fst 1 := ⟨_, _, rfl, ⟨rfl, by change (code ctx).size ≤ _; omega⟩, le_rfl⟩
    have b : Ev E v M (sized j) .snd 1 := ⟨_, _, rfl, ⟨rfl, by change (code M).size ≤ _; omega⟩, le_rfl⟩
    have d : Ev E v T (sized 9) (.num T) 9 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ s⟩, Nat.succ_le_succ s⟩
    have f : Ev E v vouchContext (sized (8 * 12 + 2)) _ _ := ev_word _ (by decide)
    have h : Ev E v (ctx = vouchContext ∧ T + 2034 ≤ M.length ∧
      (M.getD 64 0).val = T % 256 ∧ (M.getD (T + 2033) 0).val = (M.length - (T + 2034)) % 256) (sized 2) _ _ := inferInstance
    refine Ev.le (h.test (reserved_iff ..).symm) ?_
    have := wd_le j
    have : wd j ≤ j / 8 + 20 := by
      rw [wd_eq]; have : j.size ≤ j / 8 + 8 := Nat.size_le.2 (by have := Nat.lt_two_pow_self (n := j / 8); rw [pow_add]; omega); omega
    change _ ≤ 2 ^ 12 + 2 ^ 5 * j
    generalize wd j = z at *
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
