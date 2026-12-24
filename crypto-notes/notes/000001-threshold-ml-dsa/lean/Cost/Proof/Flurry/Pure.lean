import Cost.Proof.Flurry.Plan
import Cost.Proof.Range.Procs
import Common.Regularity.Proof.CellsBall
/-! # Flurry on the machine: rows, charges, gains and counts -/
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
open Cost.Short (ev_fst ev_ff ev_sf ev_both ev_at decNat decNat_made steer_made column_made pick_eq cos_made charge_made dues)
open Cost.Range (rd ev_load ev_store ev_left ev_get)
open Cost.Nilas (size_nat size_fn sized_of_code)
variable {G : Setting} {E : Library} {v : Val} {c : Code} {m n : ℕ}

theorem ev_append {x y : Bytes} {a b c' m'} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') : Ev E v (x ++ y) (sized (a + b))
    (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair c c')) (m + m' + 1 + (6 * a + 2 * b + 4 * wd a + 28) + 1) := inferInstance
/-! ## The row of a key -/
def rowData (D : Fin 129) : ℕ × ℕ × ℤ := ((Rows.entry D).b, 2 ^ (Rows.entry D).b, (Rows.entry D).R)
theorem rowData_small : ∀ D, (code (rowData D).1).size ≤ 5 ∧ (code (rowData D).2.1).size ≤ 18 ∧ (code (rowData D).2.2).size ≤ 22 ∧ (rowData D).1 ≤ 13 := by
  decide +kernel
/-- On the number of makers: `b`, `2^b` and `R` of its row. -/
theorem row_made : Made 8000 fun c => ∀ E (D : ℕ), D ≤ 128 → Ev E (num D) ((Rows.entry D).b, 2 ^ (Rows.entry D).b, (Rows.entry D).R)
    (both (sized 5) (both (sized 18) (sized 22))) c 10000 := by
  have s : (code rowData).size ≤ 7000 := by decide +kernel
  have : Sized (quote (code rowData)) 7000 := ⟨(size_quote _).trans_le s⟩
  apply Exists.intro
  refine ⟨fun E D h => ?_, ?_⟩
  · have r := rowData_small ⟨D, by omega⟩
    refine ((Range.ev_nth (f := rowData) (i := ⟨D, by omega⟩) (N := 129) (b := 9) le_rfl (⟨_, _, run_quote E _ _, rfl, s⟩ : Ev E _ rowData asCode _ 7000)
      (ev_id ⟨rfl, size_nat (k := 8) (show D < _ by omega)⟩)).as fun _ u => ?_).le (by decide)
    subst u; exact ⟨⟨rfl, r.1⟩, ⟨rfl, r.2.1⟩, rfl, r.2.2.1⟩
  · exact Sized.out.trans (by decide +kernel)
def lowBy (N : ℕ) (y : Vec 6 (ZMod (2 ^ 23))) : Fin (6 * 256) → ℕ := fun i => asIs ((y i).val % N)
theorem lowBy_made : Made 100 fun c => ∀ E N y u w, sized 18 N u → table (sized 24) y w → Ev E (pair u w) (lowBy N y) (table (sized 24)) c 900000 :=
  ⟨_, fun E N y u w p p' => have : Has _ N u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.le (by unfold lowBy; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (the number of makers, the matrix, the second part of a sum, `μ`): the point of `H`. -/
theorem point_made : Made 20000 fun c => ∀ E large (D : ℕ) (A : Mat) (x : Cover) (mu : Bytes) a y z, D ≤ 128 → mat A a → table (sized 24) (fun i => (x i).2) y →
    sized 514 mu z → Ev E (pair (num D) (pair a (pair y z))) (mu ++ w1Encode (steered (Rows.row large D).R A (dec (lowPart (Rows.row large D).b x)))) (sized 6660) c (2 ^ 29 - 2 ^ 26) := by
  apply Exists.intro
  refine ⟨fun E large D A x mu a y z h p p' p'' => ?_, ?_⟩
  · have one : Ev E (pair (num D) (pair a (pair y z))) (mu ++ w1Encode (steered (Rows.row large D).R A (dec (lowPart (Rows.row large D).b x)))) (sized 6660) _ _ :=
      (evAfter (c' := .fst) (row_made.spec E D h) rfl).keep (m' := 445000000) fun r q => by
      let u := pair (pair (num D) (pair a (pair y z))) r
      have hb : (Rows.entry D).b ≤ 13 := (rowData_small ⟨D, by omega⟩).2.2.2
      have N : Ev E u (2 ^ (Rows.entry D).b) (sized 18) (.comp .fst (.comp .snd .snd)) 5 := rd _ _ q.2.1
      have low := (N.via (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 p') (lowBy_made.spec E _ _)).as (e' := lowBy (2 ^ (Rows.entry D).b) fun i => (x i).2)
        (r' := table (sized 18)) fun _ t i => ⟨(t i).1, (t i).1 ▸ size_nat (k := 17)
          ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right two_pos (by omega)))⟩
      have zero : Ev E u (fun _ : Fin (6 * 256) => 0) (table (sized 18)) (.num 0) 1 := ⟨_, _, rfl, fun _ => by rw [get_zero]; exact ⟨rfl, by decide⟩, le_rfl⟩
      have d := (ev_both N (ev_both zero low)).comp (decNat_made.spec E _ _ _)
      have e : dec (lowPart (Rows.row large D).b x) = decNat (2 ^ (Rows.entry D).b) (fun _ => 0) (lowBy (2 ^ (Rows.entry D).b) fun i => (x i).2) := funext fun i => by
        rw [ShortLived.dec, decNat, lowBy, asIs, asIs, lowPart, ZMod.val_natCast, zero_add, Nat.mod_mod, pow_succ' 2 (Rows.row large D).b]; rfl
      have col := (rd (E := E) (v := u) (.comp .fst (.comp .snd .fst)) 5 p).comp (column_made.spec E A)
      have s := (ev_both (rd (E := E) (v := u) (.comp .snd (.comp .snd .snd)) 5 q.2.2) (ev_both col d)).comp (steer_made.spec E _ _ _)
      have w1 := s.comp (w1Encode_made.spec E _)
      have mu' : Ev E u mu (sized 514) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := rd _ _ p''
      rw [steered, pick_eq, e]
      exact (ev_append mu' w1).le (by decide +kernel)
    exact one.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Charges -/
abbrev peak : ℕ := 640 * 2 ^ 32
/-- The test of the peak, the challenge that is answered, and its load. -/
def weighed (G : Setting) : Rep (Fin 256 → ℤ) := fun e w => sized 2 (G.Peak e) w.fst ∧ ternary (G.clip e) w.snd.fst ∧ table (upto peak) (G.load e) w.snd.snd
theorem weighed_made : Made 15000 fun c => ∀ E (G : Setting) (o : Out) w, G.P = 640 → sized 2050 o w → Ev E w (sampleInBall o) (weighed G) c (2 ^ 27) := by
  apply Exists.intro
  refine ⟨fun E G o w hP p => ?_, ?_⟩
  · have one : Ev E w (sampleInBall o) (weighed G) _ _ := (ball_tight.spec E o w p).comp fun u b => ((cos_made.spec E u).via (ev_id b) fun _ _ s t =>
      charge_made.spec E _ _ _ s t (ShortLived.charge_le (ShortLived.light_ball o))).keep (m' := 100000) fun d t => by
      have : Has dues (ShortLived.charge (sampleInBall o)) d := ⟨t⟩
      have test := ((inferInstance : Ev E (pair u d) (∀ j, ShortLived.charge (sampleInBall o) j ≤ lit peak) _ _ _).test (p' := G.Peak (sampleInBall o))
        (by simp only [Setting.Peak, hP, lit])).le (n := 50000) (by decide +kernel)
      refine (test.branch (e := sampleInBall o) (r := weighed G) (c' := .pair (.num 1) .id) (c'' := .pair (.num 0) (.pair (.comp (upToBy (.num 256) (.num 0)
        (ap .put .snd (.pair (.comp .snd .fst) (.comp (.pair (.num 0) (.num 0)) .fst)))) .id) (.num 0))) (m' := 4) (m'' := 40000) (fun _ => test_zero) (fun hp => ?_) fun hp => ?_).le (by decide)
      · refine ⟨_, _, rfl, ⟨⟨by simp [code, hp, Val.fst], (by decide : (num 1).size ≤ 2)⟩, ?_, ?_⟩, by decide⟩
        · rw [Setting.clip, if_pos hp]; exact ⟨b, Regularity.abs_sampleInBall_le o⟩
        · exact fun j => by rw [Setting.load, if_pos hp]; exact ⟨(t j).1, by simpa only [hP] using hp j⟩
      · have z : Ev E (pair u d) (fun _ : Fin 256 => (0 : ℤ)) (table (sized 3)) _ _ := evTable (f := fun _ => 0) (N := 256) (s := fun _ => sized 3) (h := fun _ => inferInstance)
        refine (((rd (E := E) (v := pair u d) (x := ()) (r := fun _ w => w = num 0) (.num 0) 1 rfl).two (((ev_id (r := fun _ w => w = pair u d) (x := ()) rfl).comp fun _ e => e ▸ z).two
          (rd (x := ()) (r := fun _ w => w = num 0) (.num 0) 1 rfl))).as ?_).le (by decide +kernel)
        rintro _ ⟨_, _, rfl, rfl, y, _, rfl, a, rfl⟩
        refine ⟨⟨by simp [code, hp, Val.fst], (by decide : (num 0).size ≤ 2)⟩, ?_, fun j => ?_⟩
        · rw [Setting.clip, if_neg hp]; exact ⟨fun i => sized_le (by decide) (a i), fun i => by simp⟩
        · rw [Setting.load, if_neg hp]; exact ⟨get_zero _, Nat.zero_le _⟩
    exact one.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem charge_le (e h : ℕ) (h0 : 0 < h) : charge e h ≤ e := by
  unfold charge
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact (Nat.div_eq_of_lt (by have := Nat.pow_pos (n := 2) h0; omega)).le
  · refine Nat.div_le_of_le_mul ?_
    have : 1 ≤ h ^ 2 := Nat.pow_pos h0
    obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, h ^ 2 = s + 1 := ⟨h ^ 2 - 1, by omega⟩
    rw [hs, show a + 1 + (s + 1) - 1 = a + s + 1 by omega]; nlinarith [Nat.zero_le (a * s)]
theorem part_made : Made 40 fun c => ∀ E e h u w, sized 43 e u → sized 9 h w → 0 < h → Ev E (pair u w) (charge e h) (sized 43) c 2000 :=
  ⟨_, fun E e h u w p p' h0 => have : Has _ e u := ⟨p⟩; have : Has _ h w := ⟨p'⟩
    Ev.mono (r := sized _) (e := charge e h) (by unfold charge; infer_instance) (fun _ t =>
      ⟨t.1, t.1 ▸ (Nat.succ_le_succ (Nat.size_le_size (charge_le e h h0))).trans (p.1 ▸ p.2 :)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev purse : Rep (Fin 128 → ℕ) := table (sized 141)
theorem covers_made : Made 60 fun c => ∀ E (f : Fin 128 → ℕ) x u w, purse f u → sized 65 x w → Ev E (pair u w) (∀ j, x ≤ f j) (sized 2) c 50000 :=
  ⟨_, fun E f x u w p p' => have : Has _ f u := ⟨p⟩; have : Has _ x w := ⟨p'⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem spend_made : Made 60 fun c => ∀ E (f : Fin 128 → ℕ) x u w, purse f u → sized 65 x w → Ev E (pair u w) (fun j => f j - x) purse c 50000 :=
  ⟨_, fun E f x u w p p' => have : Has _ f u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    Ev.le (e := fun j => asIs (f j - x)) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem earn_made : Made 60 fun c => ∀ E (f : Fin 128 → ℕ) x u w, purse f u → sized 80 x w → Ev E (pair u w) (fun j => f j + x) (table (sized 142)) c 50000 :=
  ⟨_, fun E f x u w p p' => have : Has _ f u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    Ev.le (e := fun j => asIs (f j + x)) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (the budget, the loads, the charge of the peak, `h`): the budget after the refund. -/
theorem refund_made : Made 150 fun c => ∀ E (f l : Fin 128 → ℕ) x h u w y z, purse f u → table (upto peak) l w → sized 43 x y → sized 9 h z → 0 < h →
    Ev E (pair (pair u w) (pair y z)) (fun j => f j + (x - charge (l j) h)) (table (sized 142)) c 400000 := by
  apply Exists.intro
  refine ⟨fun E f l x h u w y z p p' q q' h0 => ?_, ?_⟩
  · have one : Ev E (pair (pair u w) (pair y z)) (fun j => f j + (x - charge (l j) h)) (table (sized 142)) _ _ :=
      evTable (N := 128) (f := fun j => f j + (x - charge (l j) h)) (s := fun _ => sized 142) (m := 2500) (h := fun i => by
      let t := pair (pair (pair u w) (pair y z)) i.w
      have a := ev_get (rd (E := E) (v := t) (.comp .fst (.comp .fst .fst)) 5 p) (ev_snd i.ok)
      have b := (ev_get (rd (E := E) (v := t) (.comp .snd (.comp .fst .fst)) 5 p') (ev_snd i.ok)).as (e' := l i.a) (r' := sized 43) fun _ s => ⟨s.1, s.1 ▸ size_nat (k := 42) (s.2.trans_lt (by decide))⟩
      have d := b.via (rd (.comp .snd (.comp .snd .fst)) 5 q') fun _ _ s s' => part_made.spec E _ _ _ _ s s' h0
      have e : Ev E t x (sized 43) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ q
      exact Ev.le (inferInstance : Ev E t (f i.a + (x - charge (l i.a) h)) _ _ _) (by decide +kernel))
    exact one.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Gains -/
/-- The number of givers before `j`, by falling gift and then by place. -/
def rank (J : Finset (Fin n)) (γ : Fin n → ℕ) (j : Fin n) : ℕ := #{k | k ∈ J ∧ (γ j < γ k ∨ γ k = γ j ∧ k < j)}
theorem top_eq (t : ℕ) (J : Finset (Fin n)) (γ : Fin n → ℕ) (ht : 0 < t) :
    ((J.powerset.filter (#· < t)).sup fun K => ∑ j ∈ K, γ j) = ∑ j with j ∈ J ∧ rank J γ j < t - 1, γ j := by
  let r := rank J γ
  have lt {j k : Fin n} (hk : k ∈ J) (h : γ j < γ k ∨ γ k = γ j ∧ k < j) : r k < r j := card_lt_card ⟨fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨hi.1, by omega⟩, fun s => by
      have := s (mem_filter.2 ⟨mem_univ k, hk, h⟩); simp only [mem_filter, mem_univ, true_and] at this; omega⟩
  have inj : Set.InjOn r J := fun a ha b hb e => by
    by_contra ne
    have : a.val ≠ b.val := fun u => ne (Fin.ext u)
    rcases (by omega : (γ a < γ b ∨ γ b = γ a ∧ b.val < a.val) ∨ (γ b < γ a ∨ γ a = γ b ∧ a.val < b.val)) with h | h
    exacts [(lt hb h).ne' e, (lt ha h).ne e]
  have below (j) (hj : j ∈ J) : r j < #J := card_lt_card ⟨fun i hi => (mem_filter.1 hi).2.1, fun s => by have := s hj; simp at this⟩
  have onto : J.image r = range #J := eq_of_subset_of_card_le (fun x hx => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hx; exact mem_range.2 (below j hj))
    (by rw [card_range, card_image_of_injOn inj])
  let K₀ : Finset (Fin n) := {j | j ∈ J ∧ r j < t - 1}
  have sub : K₀ ⊆ J := fun j hj => (mem_filter.1 hj).2.1
  have img : K₀.image r = range (min (t - 1) #J) := by
    ext x; simp only [mem_image, mem_range, K₀, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨j, ⟨a, b⟩, e⟩ => e ▸ lt_min b (below j a), fun h => ?_⟩
    obtain ⟨j, hj, e⟩ := mem_image.1 (onto ▸ mem_range.2 (h.trans_le (min_le_right ..)) : x ∈ J.image r)
    exact ⟨j, ⟨hj, e ▸ h.trans_le (min_le_left ..)⟩, e⟩
  have card : #K₀ = min (t - 1) #J := by rw [← card_image_of_injOn (inj.mono sub), img, card_range]
  refine le_antisymm (Finset.sup_le fun K hK => ?_) (Finset.le_sup (f := fun K => ∑ j ∈ K, γ j) (mem_filter.2 ⟨mem_powerset.2 sub, by rw [card]; omega⟩))
  obtain ⟨hs, hl⟩ := mem_filter.1 hK
  have hs := mem_powerset.1 hs
  have few : #(K \ K₀) ≤ #(K₀ \ K) := by
    have := card_sdiff_add_card_inter K K₀; have := card_sdiff_add_card_inter K₀ K; have := card_le_card hs
    rw [inter_comm K₀] at *; omega
  have le : ∑ j ∈ K \ K₀, γ j ≤ ∑ j ∈ K₀ \ K, γ j := by
    refine (sum_le_card_nsmul _ _ ((K \ K₀).sup γ) fun _ h => le_sup h).trans ((Nat.mul_le_mul_right _ few).trans (card_nsmul_le_sum _ _ _ fun b hb => Finset.sup_le fun a ha => ?_))
    by_contra h
    have a₁ := mem_sdiff.1 ha; have b₁ := (mem_filter.1 (mem_sdiff.1 hb).1).2
    have := lt (j := b) (hs a₁.1) (.inl (not_le.1 h))
    exact a₁.2 (mem_filter.2 ⟨mem_univ _, hs a₁.1, this.trans b₁.2⟩)
  change _ ≤ ∑ j ∈ K₀, γ j
  rw [← sum_inter_add_sum_sdiff K K₀, ← sum_inter_add_sum_sdiff K₀ K, inter_comm K₀]; omega
def gainBy (t : ℕ) (i : Fin n) (ok : Fin n → Prop) (γ : Fin n → ℕ) : ℕ := (if ok i then γ i else 0) + ((∑ j, if ¬ j = i ∧ ok j then γ j else 0) -
  ∑ j, if (¬ j = i ∧ ok j) ∧ #{k | (¬ k = i ∧ ok k) ∧ (γ j < γ k ∨ γ k = γ j ∧ k < j)} < t - 1 then γ j else 0)
theorem gain_eq (t : ℕ) (i : Fin n) (ok : Fin n → Prop) (γ : Fin n → ℕ) (ht : 0 < t) : _root_.Flurry.gain t i {j | ok j} γ = gainBy t i ok γ := by
  rw [_root_.Flurry.gain, less, top_eq t _ γ ht, gainBy, ← sum_filter, ← sum_filter]
  simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, rank]
  congr 2
  exact sum_congr (by ext; simp) fun _ _ => rfl
theorem gain_le (t : ℕ) (i : Fin n) (J : Finset (Fin n)) (γ : Fin n → ℕ) (hn : n ≤ 128) (h : ∀ j, γ j < 2 ^ 64) : _root_.Flurry.gain t i J γ ≤ 2 ^ 72 := by
  have : ∑ j ∈ J.erase i, γ j ≤ 128 * 2 ^ 64 := (sum_le_card_nsmul (J.erase i) γ (2 ^ 64) fun j _ => (h j).le).trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simpa using hn)))
  have := h i
  unfold _root_.Flurry.gain less; split_ifs <;> omega
/-- On ((n, t, i), the tests, the gifts). -/
theorem gain_made : Made 400 fun c => ∀ E n t (i : Fin n) ok γ u w, n ≤ 128 → t ≤ 128 → table (sized 2) ok u → table (sized 65) γ w →
    Ev E (pair (pair (pair (pair (num n) (num t)) (code i)) u) w) (gainBy t i ok γ) (sized 80) c (2 ^ 24) :=
  ⟨_, fun E n t i ok γ u w hn ht p p' => by
    have : Has (upto 128) n (num n) := ⟨rfl, hn⟩; have : Has (sized 9) t (num t) := ⟨rfl, size_nat (k := 8) (by omega)⟩
    have : Has (sized 8) i (code i) := ⟨rfl, size_nat (k := 7) (by omega)⟩
    have : Has _ ok u := ⟨p⟩; have : Has _ γ w := ⟨p'⟩
    exact Ev.mono (r := sized _) (by unfold gainBy; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## Complete requests -/
theorem complete_finite (m : Mem G) (r : Vouch G) (msg : Bytes) : (complete m r msg).Finite ∧ (complete m r msg).ncard ≤ m.revealed.length := by
  have s : complete m r msg ⊆ (m.revealed.map (·.2.2.2)).toFinset := fun ct ⟨_, ⟨i, hi⟩, h⟩ => by
    simpa using ⟨i, r, msg, h i hi⟩
  exact ⟨(Finset.finite_toSet _).subset s, (Set.ncard_le_ncard s (Finset.finite_toSet _)).trans (by
    rw [Set.ncard_coe_finset]; exact (List.toFinset_card_le _).trans (by simp))⟩
/-- The Reveal of `i` completes the request. -/
def Closes (m : Mem G) (i : Party G) (r : Vouch G) (msg : Bytes) (ct : Request G) : Prop :=
  (∀ j, j ∈ ct.S → j ∉ G.C → j = i ∨ (j, r, msg, ct) ∈ m.revealed) ∧ (i, r, msg, ct) ∉ m.revealed
theorem complete_step {m m' : Mem G} {i r msg ct} (e : m'.revealed = (i, r, msg, ct) :: m.revealed) (hT : G.T ≤ #ct.S) (hi : i ∈ ct.S) (hC : i ∉ G.C) :
    (fun y : Vouch G × Bytes => (complete m' y.1 y.2).ncard) =
      update (fun y : Vouch G × Bytes => (complete m y.1 y.2).ncard) (r, msg) ((complete m r msg).ncard + if Closes m i r msg ct then 1 else 0) := by
  have same (r' msg' ct') (ne : (r', msg', ct') ≠ (r, msg, ct)) : ct' ∈ complete m' r' msg' ↔ ct' ∈ complete m r' msg' := by
    simp only [complete, Set.mem_setOf_eq, e, List.mem_cons]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ => or_iff_right fun u => ne (Prod.ext_iff.1 u).2
  have own : ct ∈ complete m' r msg ↔ ∀ j, j ∈ ct.S → j ∉ G.C → j = i ∨ (j, r, msg, ct) ∈ m.revealed := by
    simp only [complete, Set.mem_setOf_eq, e, List.mem_cons, hT, true_and, mem_sdiff, and_imp, Prod.mk.injEq, and_true]
    exact and_iff_right ⟨i, mem_sdiff.2 ⟨hi, hC⟩⟩
  funext ⟨r', msg'⟩
  by_cases h : (r', msg') = (r, msg)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rw [update_self]
    split_ifs with c
    · have new : ct ∉ complete m r' msg' := fun u => c.2 (u.2.2 i (mem_sdiff.2 ⟨hi, hC⟩))
      rw [← Set.ncard_insert_of_notMem new (complete_finite ..).1]
      congr 1; ext x
      by_cases u : x = ct
      · simp [u, own.2 c.1]
      · simp [u, same r' msg' x (by simp [u])]
    · congr 1; ext x
      by_cases u : x = ct
      · subst u
        refine ⟨fun a => ⟨a.1, a.2.1, fun j hj => ?_⟩, fun a => own.2 fun j p p' => .inr (a.2.2 j (mem_sdiff.2 ⟨p, p'⟩))⟩
        have b := own.1 a
        have : (i, r', msg', x) ∈ m.revealed := by_contra fun n => c ⟨b, n⟩
        exact (b j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2).elim (· ▸ this) id
      · exact same r' msg' x (by simp [u])
  · rw [update_of_ne h]; congr 1; ext x; exact same r' msg' x fun u => h (by simp only [Prod.mk.injEq] at u ⊢; exact ⟨u.1, u.2.1⟩)
end Cost.Flurry
