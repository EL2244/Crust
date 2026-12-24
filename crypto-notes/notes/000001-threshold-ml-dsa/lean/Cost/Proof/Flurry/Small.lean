import Cost.Proof.Flurry.Writes
/-! # Flurry on the machine: Name, Offer, Agree, Vouch and Check -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Nilas (size_fn size_nat dig_size code_pair code_some code_of_sized sized_of_code ex_pure)
open Cost.Range (rd sized_num' up_num ev_same ev_and ev_not ev_get ev_left ev_le ev_load ev_store ev_update size_some loaded stored)
variable {G : Setting} {F : Form} {Q σ α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n B W φ φ' : ℕ}
  {S : Rep σ} {r : Rep α} {s : Mem G}

variable (F) [h : Fine F] (k : Codes)
include h
theorem name_made : Made 200 (Plays F k fun x => ∃ i p, x = .name i p) := by
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨i, p, e⟩ _ l hu hs => ?_, ?_⟩
  · subst e
    exact (go (v := pair (code (.name i p : Call F.G)) (pair u v)) (s' := s.afterName i p) P unit (by decide) (mem_up (put_named (x := p) (rd (.comp .snd .snd) 3 hs) (rd (r := sized 8) (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, size_party i⟩)
      (rd (.comp .snd (.comp .snd .fst)) 5 rfl)) (Nat.le_succ n))).le (le_trans (by omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by decide +kernel)
theorem offer_made : Made (k.offer.size + 6000) (Plays F k fun x => ∃ g i, x = .offer g i) := by
  have : Sized k.offer k.offer.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨g, i, e⟩ tame l hu hs => ?_, ?_⟩
  · subst e
    let z := pair (code (.offer g i : Call F.G)) (pair u v)
    have ms : Ev lib z s (memory W n) (.comp .snd .snd) 3 := rd _ _ hs
    have last (e : i ∉ F.G.C) (y₀ : Val) (x : Dig × Cover) (y : Party F.G → Share) (l : (code (x, y)).size ≤ 2 ^ 23 - 3) := go (J := J) (s := s) (s₀ := s) (v := pair (pair z y₀) (code (x, y)))
      (y := (x, y)) (s' := s.afterOffer g i x) P (rd (r := sized (2 ^ 23 - 3)) .snd 1 ⟨rfl, l⟩) (by decide)
      (put_next (put_offer (ev_left (ev_left ms _) _) ((mem_next (ev_left (ev_left ms _) _) hn).as fun _ q => q.1) (a := some ⟨g, i, x⟩)
        (rd (w := pair (num 1) (pair (code g) (pair (code i) (code x)))) (.pair (.num 1) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst))))
          (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .fst .snd)))) 26 ⟨rfl, ⟨rfl, by
            have := bytes_le (k := 64) tame; have := size_party i; have := dig_size x.1; have := cover_size x.2
            change (code g).size + ((code i).size + ((code x.1).size + (code x.2).size + 1) + 1) + 1 ≤ 2 * W + 2 ^ 19; omega⟩, tame, e⟩)) hn)
    exact ((ac_test (ev_not (ev_corrupt (rd (.comp .snd (.comp .snd .fst)) 5 rfl)))).next (fun _ y₀ e =>
      ((ac_part (x := (g, i)) (r' := asCode) (rd (.comp .snd (.comp .fst .fst)) 5 rfl) (ev_left ms _) fun _ _ q q' t w ht => q ▸ P.offer n s _ g i t w hn q' ht tame e).mono
        (T' := both (opt (sized (2 ^ 23 - 3))) (T n s)) (fun y z q => ⟨by
          obtain ⟨_ | o, t⟩ := y
          exacts [congrArg Val.fst q.1.1, ⟨congrArg Val.fst q.1.1, congrArg Val.snd q.1.1, by
            have := q.1.2; rw [q.1.1] at this ⊢; change 2 + (code o).size + 1 ≤ _ at this; change (code o).size ≤ _; omega⟩], q.2⟩) le_rfl).next
        (fun o w q => q.1 ▸ last e y₀ o.1 o.2 (q.1 ▸ q.2)) (stop P (ev_left ms _))) (stop P ms)).le (le_trans (by (try simp only [Nat.size_one, Nat.size_zero]); omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem agree_made : Made (k.give.size + 600) (Plays F k fun x => ∃ κ j, x = .agree κ j) := by
  have : Sized k.give k.give.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨κ, j, e⟩ tame l hu hs => ?_, ?_⟩
  · subst e
    let z := pair (code (.agree κ j : Call F.G)) (pair u v)
    have ms : Ev lib z s (memory W n) (.comp .snd .snd) 3 := rd _ _ hs
    have N := (ranges (F := F)).1.trans (ranges (F := F)).2.1
    have := Nat.mul_le_mul_right φ' N
    exact ((ac_need (mem_key ms (rd (r := sized W) (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, left_le (tagged l)⟩))).next (fun y w ⟨q, _⟩ =>
      (ac_test (key_made (rd .snd 1 q.1))).next (fun _ y₀ _ => by
        have ky : Ev lib (pair (pair z w) y₀) y asCode (.comp .snd .fst) 3 := rd _ _ q.1
        have jj : Ev lib (pair (pair z w) y₀) j asCode (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 := rd _ _ rfl
        have nt : Ev lib (pair (pair z w) y₀) (.agree y.sum : Note) asCode _ _ := (key_sum ky).tag 1 fun _ e => by rw [e]; rfl
        have sz : (code (.agree y.sum : Note)).size ≤ 76813 := size_tag le_rfl (cover_size _)
        exact ((ac_part (code_pair ky (code_pair jj nt)) (ev_left (ev_left ms _) _) fun _ _ e q' t w ht =>
          e ▸ P.give n s _ y j _ t w hn q' ht (key_size q (by omega)) q.2.2.2 (sz.trans (by decide))).mono (fun _ _ => res_opt) le_rfl).next
          (fun tag w' q' => go (s' := s.afterAgree y j) P (ev_snd q') (by decide) (mem_up (put_given (b := 78000) (ev_left (ev_left (ev_left ms _) _) _)
            (ev_left (sized_of_code (code_pair (key_kid ky) (code_pair (key_party ky) (code_pair jj nt))) (by
              have := dig_size y.kid; have := size_party y.i; have := size_party j; simp only [size_two]; omega)) _)) (Nat.le_succ n)))
          (stop P (ev_left (ev_left ms _) _))) (stop P (ev_left ms _))) (stop P ms)).le (le_trans (by (try simp only [Nat.size_one, Nat.size_zero]); omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem vouch_made : Made 800 (Plays F k fun x => ∃ κ, x = .vouch κ) := by
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨κ, e⟩ tame l hu hs => ?_, ?_⟩
  · subst e
    let z := pair (code (.vouch κ : Call F.G)) (pair u v)
    have ms : Ev lib z s (memory W n) (.comp .snd .snd) 3 := rd _ _ hs
    exact ((ac_need (mem_key ms (rd (r := sized W) (.comp .snd .fst) 3 ⟨rfl, tagged l⟩))).next (fun y w ⟨q, _⟩ =>
      (ac_need (key_done (rd .snd 1 q.1))).next (fun dn w₁ ⟨q₁, e₁⟩ =>
        (ac_test (ev_and (key_made (rd (.comp .snd .fst) 3 q.1)) (key_checked (rd (.comp .snd .fst) 3 q.1)))).next (fun _ y₀ _ => by
          obtain rfl : w₁ = pair (code dn.1) (code dn.2) := q₁
          have ky : Ev lib (pair (pair (pair z w) (pair (code dn.1) (code dn.2))) y₀) y asCode (.comp .snd (.comp .fst .fst)) 5 := rd _ _ q.1
          exact go (s' := s.afterVouch y dn.1) P unit (by decide) (mem_up (put_vouched (b := 2 * W + 2 ^ 15 + 9) (ev_left (ev_left (ev_left ms _) _) _)
            (sized_of_code (code_pair (key_party ky) (key_vouch ky (rd (.comp .fst (.comp .snd .fst)) 5 rfl))) (by
              have := size_party y.i; have := vouch_size q (q.2.2.1 dn e₁); rw [size_two]; omega)) (by change _ ≤ 2 * W + 2 ^ 19; omega)) (Nat.le_succ n)))
          (stop P (ev_left (ev_left ms _) _))) (stop P (ev_left ms _))) (stop P ms)).le (le_trans (by (try simp only [Nat.size_one, Nat.size_zero]); omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by decide +kernel)
theorem check_made : Made (k.take.size + 1200) (Plays F k fun x => ∃ κ t, x = .check κ t) := by
  have : Sized k.take k.take.size := ⟨le_rfl⟩
  have N := (ranges (F := F)).2.2.1
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨κ, tag, e⟩ tame l hu hs => ?_, ?_⟩
  · subst e
    let z := pair (code (.check κ tag : Call F.G)) (pair u v)
    have ms : Ev lib z s (memory W n) (.comp .snd .snd) 3 := rd _ _ hs
    have kk : Ev lib z κ (sized W) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ ⟨rfl, left_le (tagged l)⟩
    have one (y : Key F.G) (w y₁ y₀ : Val) (q : keyed' W n y w) (j : Party F.G) {i : Decidable (j ∈ y.D.erase y.i)} := (ac_ite (dec := i) (J := J) (S := T n s) (T := both (opt (sized 10)) (T n s))
      (v := pair (pair (pair (pair z w) y₁) y₀) (code j)) (p := j ∈ y.D.erase y.i) (x := d.take s y j (.agree y.sum) (tag j)) (y := pure True)
      ((ev_and (ev_not (ev_same (sized_of_code (rd .snd 1 rfl) (size_party j)) (sized_of_code (key_party (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 q.1)) (size_party _))
        (p := j = y.i) ⟨code_inj, congrArg _⟩)) (ev_mem (key_set (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 q.1)) (rd .snd 1 rfl))).test mem_erase.symm)
      (fun _ => (ac_part (code_pair (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 q.1) (code_pair (rd .snd 1 rfl) (code_pair
          ((key_sum (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 q.1)).tag (y := (.agree y.sum : Note)) (r' := asCode) 1 fun _ e => by rw [e]; rfl)
          (ev_entry (f := tag) (rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl) (rd .snd 1 rfl)))))
        (ev_left (ev_left (ev_left (ev_left ms _) _) _) _) fun _ _ e q' t w ht =>
          e ▸ P.take n s _ y j _ _ t w hn q' ht (key_size q (by omega)) q.2.2.2 ((size_tag le_rfl (cover_size _)).trans (by decide))).mono (fun _ _ => res_opt) le_rfl)
      fun _ => ac_pure ((ev_true trivial).as fun _ => sized_le (by decide))).le (n' := φ' + 4000) (by simp; omega)
    have := Nat.size_le_size N; rw [show Nat.size 128 = 8 by decide +kernel] at this
    have := Nat.mul_le_mul N (show 4000 + 4 * F.N.size + 65 ≤ 4100 by omega)
    exact ((ac_need (mem_key ms kk)).next (fun y w ⟨q, _⟩ => (ac_need (key_done (rd .snd 1 q.1))).next (fun _ y₁ _ =>
      (ac_test (key_made (rd (.comp .snd .fst) 3 q.1))).next (fun _ y₀ _ => (ac_each (N := F.N) le_rfl fun j => one y w y₁ y₀ q j).next (fun ok t qt =>
        (ac_test (p := ∀ j, ok j) (by
          exact ev_all (F := F) qt)).next (fun _ y₂ _ => go (s' := s.afterCheck κ y) P unit (by decide) (mem_up (put_key
            (ev_left (ev_left (ev_left (ev_left (ev_left ms _) _) _) _) _) (ev_left (ev_left (ev_left (ev_left (ev_left kk _) _) _) _) _)
            ((set_checked (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 q.1) (rd (x := true) (.num 1) 2 rfl)).as fun _ e => ⟨e, q.2⟩)) (Nat.le_succ n)))
          (stop P (ev_left (ev_left (ev_left (ev_left ms _) _) _) _))) (stop P (ev_left (ev_left (ev_left ms _) _) _))) (stop P (ev_left (ev_left ms _) _)))
        (stop P (ev_left ms _))) (stop P ms)).le (le_trans (by
          rw [show φ' + 4000 + 4 * F.N.size + 65 = φ' + (4000 + 4 * F.N.size + 65) by omega, Nat.mul_add F.N]; omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
end Cost.Flurry
