import Rime.Counted.Proof.Bytes.Parts
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes Vec Fq)
open Cost.Data (code)
variable {x : Caps} {E : Library} {v : Val}

def Sz : Ora x.T → Prop | .h z => Encoding.Sized z | .s z => SizedMasked z | _ => False
theorem own_iff (z : Ora x.T) : x.C.Own z ↔ Sz z ∧ (x.C.code z).length < 2 ^ 64 := by
  rcases z with z | z | z | z
  exacts [.rfl, by simp [Sz, Whole.Coding.Own], .rfl, by simp [Sz, Whole.Coding.Own]]
theorem hasImages (i : Option (Dig × List Wide)) (h : ∀ y ∈ i, y.2.length ≤ 10) :
    Has (maybe (both (sized 514) (many (sized 39937) 10))) i (code i) := ⟨by
  rcases i with _ | i
  exacts [rfl, ⟨rfl, ⟨rfl, Small.out i.1⟩, (many_code fun y _ => ⟨rfl, (Small.out y).trans (by decide +kernel)⟩).le (h i rfl)⟩]⟩
def aboveLens (x : Caps) : List ℕ := List.ofFn fun j : Party x.G => (Rime.above j).length
def lensCode (x : Caps) : Code := quote (code (aboveLens x))
theorem listed_iff (u : Party x.G → Dig × List Dig × Option (B 2592)) :
    ((List.ofFn u).map (fun y => y.2.1.length) = aboveLens x ∧ ∀ y ∈ List.ofFn u, y.2.2 = none) ↔ ∀ j, Rime.Listed j (u j).2.1 (u j).2.2 := by
  simp [aboveLens, Rime.Listed, List.map_ofFn, List.ofFn_inj, funext_iff, forall_and, List.forall_mem_ofFn_iff]
variable (h : x.ρ ∈ Rime.rows)
include h
theorem hasIds {k : ℕ} (u : Party x.G → Dig × List Dig × Option (B 2592)) (hk : ∀ j, (u j).2.1.length ≤ k) :
    Has (many (both (sized 514) (both (many (sized 514) k) (sized 20741))) 5) (List.ofFn u) (code u) := ⟨(many_code fun y hy =>
  ⟨⟨rfl, Small.out _⟩, (hasList _ (by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact hk j)).out, rfl, Small.out _⟩).le
    (by rw [List.length_ofFn]; exact (row_small h).1)⟩
theorem lens_size : (code (aboveLens x)).size ≤ 26 := by
  have := (row_small h).1
  have l : (aboveLens x).length = x.ρ.n := List.length_ofFn
  have m := many_code (l := aboveLens x) (r := sized 4) fun y hy => ⟨rfl, size_lt.2 (by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact (List.length_filter_le ..).trans_lt (by rw [List.length_finRange]; exact this.trans_lt (by decide)))⟩
  exact (code_of_many m).2.trans (by omega)
theorem sized_at : Made 9000 fun c => ∀ E a (z : Ora x.T), (code z).size ≤ a → Few 10 z →
    Ev E (code z) (Sz z) (sized 2) c (210000 + 3 * a) := by
  have A (E v) : Ev E v (aboveLens x) (sized 26) (lensCode x) 26 := ⟨_, _, run_quote E v _, ⟨rfl, lens_size h⟩, lens_size h⟩
  have B : Cost.Sized (lensCode x) 26 := ⟨(Sized.out (c := quote (code (aboveLens x)))).trans (lens_size h)⟩
  apply Exists.intro (pick .fst [pick (.comp .fst .snd) [.num 1, _, .num 0, .num 1,
    pick (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) [.num 1, .num 1, .num 1, .num 1, _] 0,
    pick (.comp .fst (.comp .snd .snd)) [.id, _, .num 1, _, .num 1] 0, _, _, _, .num 1, .num 1, .num 1, .num 1, _, _, .num 1, _,
    .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1] 0, .num 0,
    pick (.comp .fst .snd) [.num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, _] 0, .num 0] 0)
  refine ⟨fun E a z hs hk => ?_, ?_⟩
  · have := size_small a
    rcases z with z | z | z | z
    · cases z with
      | identity => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 0) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | run => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 3) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | pad => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 9) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | tag => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 10) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | give => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 11) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | group => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 12) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | box => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 15) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | id => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 17) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | piece => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 18) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | pieceKey => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 19) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | dealDraw => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 20) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | rootKey => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 21) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | coin => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 22) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | dealDigest => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 23) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | rho => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 24) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | pairKey => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 25) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | image => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 26) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | other => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 2) (m := 3) rfl rfl (ev_false id))) (by simp +ground only; omega)
      | description p =>
        obtain ⟨s, t⟩ := p
        change Val.size (pair (num 0) (pair (num 1) (pair (code s) (code t)))) ≤ a at hs; simp only [Val.size] at hs
        have := hasAll s (a := a) (by omega)
        change Ev E (pair (num 0) (pair (num 1) (pair (code s) (code t)))) _ _ _ _
        exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 1) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _ (s.length < 256) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked]))))
          (by simp +ground only [wd_eq]; omega)
      | round s t u r =>
        change Val.size (pair (num 0) (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (code r)))))) ≤ a at hs; simp only [Val.size] at hs
        have := hasAll t (a := a) (by omega)
        have := hasAll u (a := a) (by omega)
        change Ev E (pair (num 0) (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (code r)))))) _ _ _ _
        exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 6) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _ (t < 65536 ∧ u < 65536) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked]))))
          (by simp +ground only [wd_eq]; omega)
      | pair s t u r q =>
        change Val.size (pair (num 0) (pair (num 8) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code q))))))) ≤ a at hs; simp only [Val.size] at hs
        have := hasAll u (a := a) (by omega)
        have := hasAll r (a := a) (by omega)
        change Ev E (pair (num 0) (pair (num 8) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code q))))))) _ _ _ _
        exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 8) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _ (u < 65536 ∧ r < 65536) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked]))))
          (by simp +ground only [wd_eq]; omega)
      | view s t u r =>
        change Val.size (pair (num 0) (pair (num 7) (pair (code s) (pair (code t) (pair (code u) (code r)))))) ≤ a at hs; simp only [Val.size] at hs
        have := hasAll t (a := a) (by omega)
        change Ev E (pair (num 0) (pair (num 7) (pair (code s) (pair (code t) (pair (code u) (code r)))))) _ _ _ _
        exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 7) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _ (t < 65536) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked]))))
          (by simp +ground only [wd_eq]; omega)
      | mac s t u r =>
        change Val.size (pair (num 0) (pair (num 14) (pair (code s) (pair (code t) (pair (code u) (code r)))))) ≤ a at hs; simp only [Val.size] at hs
        have := hasAll u (a := a) (by omega)
        change Ev E (pair (num 0) (pair (num 14) (pair (code s) (pair (code t) (pair (code u) (code r)))))) _ _ _ _
        exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 14) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _ (u < 65536) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked]))))
          (by simp +ground only [wd_eq]; omega)
      | certify s t u =>
        change Val.size (pair (num 0) (pair (num 16) (pair (code s) (pair (code t) (code u))))) ≤ a at hs; simp only [Val.size] at hs
        have := hasAll t (a := a) (by omega)
        change Ev E (pair (num 0) (pair (num 16) (pair (code s) (pair (code t) (code u))))) _ _ _ _
        exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 16) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _ (t < 65536) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked]))))
          (by simp +ground only [wd_eq]; omega)
      | draw s t u => cases u with
        | nonce => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 4) (m := 3) rfl rfl (Ev.pick (k := 0) (m := 9) rfl rfl (ev_true trivial)))) (by simp +ground only; omega)
        | role => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 4) (m := 3) rfl rfl (Ev.pick (k := 1) (m := 9) rfl rfl (ev_true trivial)))) (by simp +ground only; omega)
        | kem => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 4) (m := 3) rfl rfl (Ev.pick (k := 2) (m := 9) rfl rfl (ev_true trivial)))) (by simp +ground only; omega)
        | sig => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 4) (m := 3) rfl rfl (Ev.pick (k := 3) (m := 9) rfl rfl (ev_true trivial)))) (by simp +ground only; omega)
        | m u r =>
          change Val.size (pair (num 0) (pair (num 4) (pair (code s) (pair (code t) (pair (num 4) (pair (code u) (code r))))))) ≤ a at hs; simp only [Val.size] at hs
          have := hasAll u (a := a) (by omega)
          change Ev E (pair (num 0) (pair (num 4) (pair (code s) (pair (code t) (pair (num 4) (pair (code u) (code r))))))) _ _ _ _
          exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 4) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 9) rfl rfl (Ev.test (inferInstance : Ev E _ (u < 65536) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked])))))
            (by simp +ground only [wd_eq]; omega)
      | entry e => cases e with
        | one e =>
          obtain ⟨s, t, u⟩ := e
          change Val.size (pair (num 0) (pair (num 5) (pair (num 1) (pair (code s) (pair (code t) (code u)))))) ≤ a at hs; simp only [Val.size] at hs
          have := hasList u (k := 10) hk
          change Ev E (pair (num 0) (pair (num 5) (pair (num 1) (pair (code s) (pair (code t) (code u)))))) _ _ _ _
          exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 5) (m := 3) rfl rfl (Ev.pick (k := 1) (m := 5) rfl rfl (Ev.test (inferInstance : Ev E _ (u.length < 5) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked])))))
            (by simp +ground only [wd_eq]; omega)
        | two => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 5) (m := 3) rfl rfl (Ev.pick (k := 2) (m := 5) rfl rfl (ev_true trivial)))) (by simp +ground only; omega)
        | four => exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 5) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 5) rfl rfl (ev_true trivial)))) (by simp +ground only; omega)
        | three e =>
          obtain ⟨s, t, u, r, i⟩ := e
          change Val.size (pair (num 0) (pair (num 5) (pair (num 3) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code i)))))))) ≤ a at hs; simp only [Val.size] at hs
          have := hasList s (k := 10) hk.1
          have := hasList u (k := 10) hk.2.1
          have := hasImages i hk.2.2
          change Ev E (pair (num 0) (pair (num 5) (pair (num 3) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code i)))))))) _ _ _ _
          exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 5) (m := 3) rfl rfl (Ev.pick (k := 3) (m := 5) rfl rfl (Ev.test (inferInstance : Ev E _ (s.length < 5 ∧ u.length = s.length ∧ r = none ∧ ∀ y ∈ i, ¬ y.2 = []) (sized _) _ _) (by simp [Sz, Encoding.Sized, SizedEntry, SizedMasked])))))
            (by simp +ground only [wd_eq]; omega)
      | publicValues P =>
        obtain ⟨s, t, u, r⟩ := P
        have := hasIds h u hk
        change Ev E (pair (num 0) (pair (num 13) (pair (code s) (pair (code t) (pair (code u) _))))) _ _ _ _
        exact Ev.le (Ev.pick (k := 0) (m := 1) rfl rfl (Ev.pick (k := 13) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _
          ((List.ofFn u).map (fun y => y.2.1.length) = aboveLens x ∧ ∀ y ∈ List.ofFn u, y.2.2 = none) (sized _) _ _) (listed_iff u))))
          (by simp +ground only [wd_eq]; omega)
    · exact Ev.le (Ev.pick (k := 1) (m := 1) rfl rfl (ev_false id)) (by simp +ground only; omega)
    · cases z with
      | handle => exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 0) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | token => exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 1) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | nonce => exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 2) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | coin => exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 3) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | mask => exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 4) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | commit => exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 5) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | session => exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 6) (m := 3) rfl rfl (ev_true trivial))) (by simp +ground only; omega)
      | challenges s t =>
        have : Has (many (sized 386) 244) (List.ofFn t) (code t) := ⟨(many_code fun y hy => ⟨rfl, by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; have := hk j; rw [Cost.Met.bytes_size]; omega⟩).le (by simpa using (row_small h).2.2.2.2.1)⟩
        change Ev E (pair (num 2) (pair (num 7) (pair (code s) (code t)))) _ _ _ _
        exact Ev.le (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.pick (k := 7) (m := 3) rfl rfl (Ev.test (inferInstance : Ev E _
          (∀ y ∈ List.ofFn t, y.length = 48) (sized _) _ _) (by simp [Sz, SizedMasked, List.forall_mem_ofFn_iff])))) (by simp +ground only [wd_eq]; omega)
    · exact Ev.le (Ev.pick (k := 3) (m := 1) rfl rfl (ev_false id)) (by simp +ground only; omega)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Strings
