import Cost.Proof.Flurry.Small
/-! # Flurry on the machine: Open, Finish and Enter -/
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
theorem open_made : Made (k.g.size + k.note.size + k.open.size + 12000) (Plays F k fun x => ∃ o e t, x = .open o e t) := by
  have : Sized k.g k.g.size := ⟨le_rfl⟩; have : Sized k.note k.note.size := ⟨le_rfl⟩; have : Sized k.open k.open.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨o, e, sum, ex⟩ tame l hu hs => ?_, ?_⟩
  · subst ex
    let z := pair (code (.open o e sum : Call F.G)) (pair u v)
    have ms : Ev lib z s (memory W n) (.comp .snd .snd) 3 := rd _ _ hs
    have oo : Ev lib z o (sized W) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ ⟨rfl, left_le (tagged l)⟩
    have le : (code e).size ≤ W := le_trans (by rw [size_two, size_two]; omega) (tagged l)
    have ee : Ev lib z e asCode (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := rd _ _ rfl
    have ss : Ev lib z sum asCode (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := rd _ _ rfl
    have := opening_parts (F := F) e
    have fld {v c m} (p : Ev lib v e asCode c m) := And.intro (ev_nth (x := e.grp) (r := asCode) 0 p fun _ q => by subst q; rfl)
      (And.intro (ev_nth (x := e.D) (r := asCode) 1 p fun _ q => by subst q; rfl) (ev_nth (x := e.ds) (r := asCode) 2 p fun _ q => by subst q; rfl))
    have tst (y : Offer F.G) (l : y.grp.length ≤ 64) : Ev lib (pair z (code y)) (OpenOk s y e) (sized 2) _ _ :=
      have f := fld (ev_left ee (code y))
      have i : Ev lib (pair z (code y)) y.i asCode (.comp .fst (.comp .snd .snd)) 5 := rd _ _ rfl
      (ev_and (ev_same (rd (r := sized 514) (.comp .fst .snd) 3 ⟨rfl, bytes_le l⟩) (sized_of_code (b := W) f.1 (by omega)) (p := y.grp = e.grp) ⟨code_inj, congrArg _⟩)
        (ev_and (ev_mem f.2.1 i) (ev_and (ev_enough f.2.1) (ev_and (ev_same (x := y.sent.1)
          (rd (r := sized 514) (w := code y.sent.1) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 ⟨rfl, dig_size _⟩)
          (sized_of_code (ev_entry f.2.2 i) (dig_size _)) (p := y.sent.1 = e.ds y.i) ⟨code_inj, congrArg _⟩)
          ((ev_not (ev_le (Range.ev_num F.U 65 ((ranges (F := F)).2.2.2.1.trans_lt (by decide))) (ev_nth (r := sized 67) (x := s.opened.length) 5 (ev_left ms _)
            fun _ q => ⟨q.count.1, q.count.1 ▸ size_nat (q.count.2.trans_lt hn)⟩))).test (p' := s.opened.length < F.G.U) not_le))))).test .rfl
    have rest (y : Offer F.G) (ly : y.grp.length ≤ 64) (cy : y.i ∉ F.G.C) (ok : OpenOk s y e) (y₀ : Val) (kid : Dig) :=
      let v₃ := pair (pair (pair z (code y)) y₀) (code kid)
      let key := newKey e y sum kid
      have good : keyed' W n key (code key) := ⟨rfl, le.trans (Nat.le_add_right ..), nofun, ok.1 ▸ ly, cy, ok.2.1, ok.2.2.1,
        fun _ => (initial_le _).le.trans (le_trans (by decide) (Nat.le_mul_of_pos_left (2 ^ 72) n.succ_pos))⟩
      have e₃ : Ev lib v₃ e asCode _ _ := ev_left (ev_left (ev_left ee _) _) _
      ac_let (J := J) (S := T n s) (T := ends W n T s) (x := key) (r' := asCode) (p := d.open s o key >>= fun sp => pure (sp, s.afterOpen o key))
        ((code_pair e₃ (code_pair (rd (x := y.i) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl) (code_pair (rd (x := kid) .snd 1 rfl)
          (code_pair (rd (x := true) (.num 1) 2 rfl) (code_pair (rd (x := y.sent.2) (w := code y.sent.2) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 rfl)
          (code_pair (ev_left (ev_left (ev_left ss _) _) _) (code_pair (rd (x := (none : Option (Bytes × Tag))) (.num 0) 1 rfl) (code_pair (rd (x := false) (.num 0) 1 rfl)
          (code_pair ((fld e₃).2.1.comp fun _ q => q ▸ (initial_made F).spec lib e.D) (rd (x := (none : Option Dig)) (.num 0) 1 rfl)))))))))).as fun _ q => q)
        fun kw qk => by
          obtain rfl : kw = code key := qk
          have m₄ : Ev lib (pair v₃ (code key)) s (memory W n) _ _ := ev_left (ev_left (ev_left (ev_left ms _) _) _) _
          have o₄ : Ev lib (pair v₃ (code key)) o (sized W) _ _ := ev_left (ev_left (ev_left (ev_left oo _) _) _) _
          exact (ac_part (code_pair (code_of_sized o₄) (rd .snd 1 rfl)) m₄ fun _ _ q q' t w ht =>
            q ▸ P.open n s _ o key t w hn q' ht o₄.bound (key_size good (by omega)) good.2.2.2 ok.2.2.2.2).next'
            (fun sp t r q => ⟨(opt_code (o := some sp) q.1).1, ex_pure (ends_yes (ev_snd (r := sized 400) (opt_code (o := some sp) q.1).2) (by decide)
              (((put_key (put_offer (ev_left m₄ _) (ev_left o₄ _) (a := none) (rd (.num 0) 1 rfl)) (ev_left o₄ _) (rd (.comp .snd .fst) 3 good)).via
                (code_pair (key_party (rd (.comp .snd .fst) 3 rfl)) (code_pair (key_kid (rd (.comp .snd .fst) 3 rfl)) (key_opening (rd (.comp .snd .fst) 3 rfl))))
                fun _ _ p p' => p' ▸ opened_made.spec _ lib W n _ _ (key.i, key.kid, key.toOpening) hn p (size_party _) good.2.1).as fun _ p => p.unread _ _ _)
              (q.2 (s.afterOpen o key) ⟨List.suffix_cons .., List.suffix_refl _⟩ fun _ => Nat.lt_succ_self _))⟩)
            fun t r q => ⟨opt_code (o := (none : Option Seed)) q.1, ends_no (mem_up m₄ (Nat.le_succ n)) (q.2 s .rfl nofun)⟩
    have := P.up (show W + 7 + 520 ≤ 2 * big W by change _ ≤ 2 * (2 * W + 2 ^ 19); omega)
    have a₃ := Nat.mul_le_mul_right (η (2 * big W)) (show 16 ≤ 4 * F.N + 16 by omega)
    exact ((ac_need (mem_offer ms oo)).next (fun y w ⟨⟨q, ly, cy⟩, _⟩ => q.1 ▸ (ac_test (tst y ly)).next (fun _ y₀ ok =>
      (ac_markedG (x := .key e) (dg := id) (sel := .id) (B := W + 7) P (fun _ => rfl) ((ev_left (ev_left ee _) _).tag 1 fun _ q => by
        subst q; exact ⟨rfl, (size_tag le_rfl le).trans (by omega)⟩) fun _ => rfl).next (fun kid w q => (show w = code (α := Dig) kid from q.1) ▸ rest y ly cy ok y₀ kid)
        (stop P (ev_left (ev_left ms _) _))) (stop P (ev_left ms _))) (stop P ms)).le (le_trans (by (try simp only [Nat.size_one, Nat.size_zero]); omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
omit h in
theorem plainCell_made : Made 200 fun c => ∀ E (x : Cover) w, zeroOr x w → Ev E w (plain x) (vec 6) c 160010 :=
  ⟨_, fun E x w p => (part_zero p (fun e => e ▸ rfl) (plain_load (ev_id rfl))).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem turnedPlain_made : Made 1700 fun c => ∀ E (D : Finset (Party F.G)) (g : Party F.G → ZMod 512) (x : Party F.G → Cover) t, table zeroOr x t →
    Ev E (pair (code D) (pair (code g) t)) (∑ i ∈ D, rot (g i) (plain (x i))) (vec 6) c (128 * 160010 + 2 ^ 30) :=
  let ⟨c, p, l⟩ := turned_made F q (by decide +kernel) plainCell_made.code
  ⟨c, fun E D g x t ht => p E D g (fun j => plain (x j)) t _ fun i _ => plainCell_made.spec E _ _ (ht i), l.trans (Nat.add_le_add_right Sized.out 1500)⟩
variable {F} in
theorem pk_made : Made 9000 fun c => ∀ (a : Rho × Mat) u (y : Key F.G) (g : Party F.G → ZMod 512) (pad : Party F.G → Cover) t, world a u → table zeroOr pad t →
    Ev lib (pair u (pair (code y) (pair (code g) t))) (pkOf a.1 a.2 y g pad) (sized 15618) c (2 ^ 31) := by
  apply Exists.intro
  refine ⟨fun a u y g pad t hu ht => ?_, ?_⟩
  · let v := pair u (pair (code y) (pair (code g) t))
    have ky : Ev lib v y asCode (.comp .fst .snd) 3 := rd _ _ rfl
    have sum := (key_set ky).via (rd (x := ()) (r := fun _ w => w = pair (code g) t) (.comp .snd .snd) 3 rfl) fun _ _ p p' => by
      subst p p'
      exact (turnedPlain_made F).spec lib y.D g pad t ht
    have dif := (plain_load (key_sum ky)).via sum ((subMod q (by decide +kernel)).spec lib _ _)
    rw [← plain_turned] at dif
    have rho : Ev lib v a.1 bytes32 (.comp .fst (.comp .fst .fst)) 5 := rd (w := u.fst.fst) _ _ ⟨by rw [hu.1]; rfl, by rw [hu.1]; exact tag_size a.1⟩
    exact ((Short.ev_both rho (Short.ev_both (rd (.comp .snd .fst) 3 hu.2) (dif.comp (high_made.spec lib _)))).comp fun w p =>
      pkEncode_made.spec lib ⟨a.1, a.2, _⟩ w p).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem finish_made : Made (2 * k.light + k.keep.size + 14000) (Plays F k fun x => ∃ κ sp t, x = .finish κ sp t) := by
  have : Sized k.g k.g.size := ⟨le_rfl⟩; have : Sized k.keep k.keep.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨κ, sp, sum, ex⟩ tame l hu hs => ?_, ?_⟩
  · subst ex
    let z := pair (code (.finish κ sp sum : Call F.G)) (pair u v)
    have ms : Ev lib z s (memory W n) (.comp .snd .snd) 3 := rd _ _ hs
    have kk : Ev lib z κ (sized W) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ ⟨rfl, left_le (tagged l)⟩
    have rest (y : Key F.G) (q : keyed' W n y (code y)) (pad) (t : Val) (qt : table zeroOr pad t) (g : Party F.G → ZMod 512) :=
      let v₃ := pair (pair (pair z (code y)) t) (code g)
      let pk := pkOf a.1 a.2 y g pad
      ac_let (J := J) (S := T n s) (T := ends W n T s) (x := pk) (p := d.keep s κ y (y.vouch pk) g sum >>= fun v => pure (v, s.afterFinish κ y pk v))
        (evAfter (v := v₃) (c' := .pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) (.pair (.comp .snd (.comp .fst .fst)) (.pair .snd (.comp .snd .fst)))) (k := 21)
          (pk_made.spec a u y g pad t hu qt) rfl)
        fun pw qp => by
          have lp : (code pk).size ≤ W + 2 ^ 14 := (qp.1 ▸ qp.2).trans (by omega)
          have lv := vouch_size q lp
          have m₄ : Ev lib (pair v₃ pw) s (memory W n) _ _ := ev_left (ev_left (ev_left (ev_left ms _) _) _) _
          have k₄ : Ev lib (pair v₃ pw) κ (sized W) _ _ := ev_left (ev_left (ev_left (ev_left kk _) _) _) _
          have ky : Ev lib (pair v₃ pw) y asCode (.comp .snd (.comp .fst (.comp .fst .fst))) 7 := rd _ _ rfl
          have vo := key_vouch ky (rd .snd 1 qp.1)
          exact ((ac_part (code_pair (code_of_sized k₄) (code_pair ky (code_pair vo (code_pair (rd (x := g) (.comp .snd .fst) 3 rfl)
            (rd (x := sum) (w := code sum) (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 rfl))))) m₄ fun _ _ e q' t w ht =>
              e ▸ P.keep n s _ κ y _ g sum t w hn q' ht (k₄.bound.trans (by omega)) (key_size q (by omega)) q.2.2.2 (lv.trans (by change _ ≤ 2 * W + 2 ^ 19; omega))).mono
            (fun _ _ => res_opt) le_rfl).next (fun tag w' q' => go (s' := s.afterFinish κ y pk tag) P (ev_snd q') (by decide) (mem_up (put_finished (b := big W)
              (put_key (ev_left m₄ _) (ev_left k₄ _) ((set_done (ev_left ky _) (code_some (code_pair (rd (.comp .snd .fst) 3 qp.1) (rd .snd 1 q'.1)))).as
                fun _ e => ⟨e, q.2.1, fun _ e => Option.some.inj e ▸ lp, q.2.2.2⟩))
              (ev_left (sized_of_code (code_pair (key_party ky) (code_pair (key_grp ky) (code_pair vo (key_ds ky)))) (by
                have := size_party y.i; have := bytes_le q.2.2.2.1; have := size_digs y.ds; simp only [size_two]; change _ ≤ 2 * W + 2 ^ 19; omega)) _)) (Nat.le_succ n)))
            (stop P m₄)
    have a₁ := Nat.mul_le_mul_left F.N (Nat.mul_le_mul_left 2 (P.up (show 1500 ≤ 2 * big W by change _ ≤ 2 * (2 * W + 2 ^ 19); omega)))
    have a₂ := P.up (show 600 ≤ 2 * big W by change _ ≤ 2 * (2 * W + 2 ^ 19); omega)
    have a₃ : (4 * F.N + 16) * η (2 * big W) = 2 * (F.N * (2 * η (2 * big W))) + 16 * η (2 * big W) := by ring
    exact ((ac_need (mem_key ms kk)).next (fun y w ⟨q, _⟩ => by
      obtain rfl := q.1
      have ky : Ev lib (pair z (code y)) y asCode .snd 1 := rd _ _ rfl
      exact ac_elim (key_done ky) (fun _ => (ac_from ((key_set ky).two (((key_grp ky).tag (y := ()) (r' := fun _ w => w = pair (num 0) (code y.grp)) 0 fun _ e => e ▸ rfl).two
          ((rd (x := sp) (r := asCode) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl).two (key_ds ky)))) fun _ ⟨_, _, e, e₁, _, _, e₂, e₃, _, _, e₄, e₅, e₆⟩ => by
            subst e e₁ e₂ e₃ e₄ e₅ e₆
            exact (pads_made F k).spec _ _ _ J d T W η φ φ' P n s y.D (.piece y.grp) sp y.ds (num 0) (code y.grp) (fun _ => rfl)
              (by have := bytes_le q.2.2.2.1; change 1 + _ ≤ _; omega)).next
          (fun pad t qt => (ac_turns P (ev_left ky t)).next (fun g w qg => (show w = code g from qg) ▸ rest y q pad t qt g) (stop P (ev_left (ev_left ms _) _))) (stop P (ev_left ms _)))
        fun dn w e _ => go (s' := s) P (rd (r := sized 258) (w := code dn.2) (.comp .snd .snd) 3 ⟨rfl, tag_size _⟩ (by rw [show w = pair (code dn.1) (code dn.2) from e]; rfl))
          (by decide) (mem_up (ev_left (ev_left ms _) _) (Nat.le_succ n))) (stop P ms)).le (le_trans (by (try simp only [Nat.size_one, Nat.size_zero]); omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by unfold Codes.light; norm_num [size_log]; omega)
theorem enter_made : Made (k.g.size + k.enter.size + 9000) (Plays F k fun x => ∃ g i r ds t v, x = .enter g i r ds t v) := by
  have : Sized k.g k.g.size := ⟨le_rfl⟩; have : Sized k.enter k.enter.size := ⟨le_rfl⟩
  have zero : (code (0 : Fin 128 → ℕ)).size ≤ 128 * (1 + 1) + 1 := size_fn fun _ => le_rfl
  have : Sized (quote (code (0 : Fin 128 → ℕ))) 257 := ⟨(size_quote _).trans_le zero⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d T W η φ φ' P n a u s v x hn ⟨g, i, r, ds, sum, tg, ex⟩ tame l hu hs => ?_, ?_⟩
  · subst ex
    let z := pair (code (.enter g i r ds sum tg : Call F.G)) (pair u v)
    have ms : Ev lib z s (memory W n) (.comp .snd .snd) 3 := rd _ _ hs
    have all : Ev lib z (g, i, r, ds, sum, tg) asCode (.comp .snd .fst) 3 := rd _ _ rfl
    have f₀ := ev_nth (x := g) (r := asCode) 0 all fun _ q => by subst q; rfl
    have f₁ := ev_nth (x := i) (r := asCode) 1 all fun _ q => by subst q; rfl
    have f₂ := ev_nth (x := r) (r := asCode) 2 all fun _ q => by subst q; rfl
    have f₃ := ev_nth (x := ds) (r := asCode) 3 all fun _ q => by subst q; rfl
    have f₄ := ev_nth (x := sum) (r := asCode) 4 all fun _ q => by subst q; rfl
    have f₅ : Ev lib z tg asCode (.comp (tail 5) _) _ := all.comp (m' := 11) fun _ q => by subst q; exact ⟨code tg, _, rfl, rfl, le_rfl⟩
    have r₀ := ev_nth (x := r.D) (r := asCode) 0 f₂ fun _ q => by subst q; rfl
    have r₁ := ev_nth (x := r.kid) (r := asCode) 1 f₂ fun _ q => by subst q; rfl
    have r₂ := ev_nth (x := r.pk) (r := asCode) 2 f₂ fun _ q => by subst q; rfl
    have r₃ : Ev lib z r.terms asCode (.comp (tail 3) _) _ := f₂.comp (m' := 7) fun _ q => by subst q; exact ⟨code r.terms, _, rfl, rfl, le_rfl⟩
    let key := entered g i r ds tg
    have ky : Ev lib z key asCode _ _ := (code_pair ((code_pair f₀ (code_pair r₀ (code_pair f₃ (code_pair (rd (x := ([] : Bytes)) (.num 1) 2 rfl) r₃)))).as
        (e' := key.toOpening) (r' := asCode) fun _ q => q) (code_pair f₁ (code_pair r₁ (code_pair (rd (x := false) (.num 0) 1 rfl) (code_pair (zero_cover.spec lib z)
      (code_pair (zero_cover.spec lib z) (code_pair (code_some (code_pair r₂ f₅)) (code_pair (rd (x := true) (.num 1) 2 rfl)
      (code_pair (x := (0 : Fin 128 → ℕ)) ⟨_, _, run_quote lib z _, rfl, zero⟩ (rd (x := (none : Option Dig)) (.num 0) 1 rfl)))))))))).as fun _ q => q
    have lr : (code g).size + (code r).size + (code ds).size ≤ W := le_trans (by simp only [size_two]; omega) (tagged l)
    have rr : (code r).size = (code r.D).size + ((code r.kid).size + ((code r.pk).size + (code r.terms).size + 1) + 1) + 1 := rfl
    have good (ok : i ∉ F.G.C ∧ i ∈ r.D ∧ F.G.T ≤ #r.D) : keyed' W n key (code key) := ⟨rfl, by
      rw [← opening_parts (F := F)]; have := bytes_size []
      change (code g).size + (code r.D).size + (code ds).size + (code ([] : Bytes)).size + (code r.terms).size + 4 ≤ _; simp only [List.length_nil] at this; omega,
      fun _ e => Option.some.inj e ▸ (by change (code r.pk).size ≤ _; omega), tame, ok.1, ok.2.1, ok.2.2, fun _ => Nat.zero_le _⟩
    have a₂ := P.up (show 600 ≤ 2 * big W by change _ ≤ 2 * (2 * W + 2 ^ 19); omega)
    have a₃ := Nat.mul_le_mul_right (η (2 * big W)) (show 1 ≤ 4 * F.N + 16 by omega)
    have rest (y : Key F.G) (q : keyed' W n y (code y)) (y₀ : Val) := (ac_turns (J := J) (s := s) (n := n) (v := pair (pair z y₀) (code y)) (y := y) P (rd .snd 1 rfl)).next
      (T := ends W n T s) (f := fun t => d.enter s s.next y r t sum tg >>= fun nu => pure (nu, s.afterEnter y nu)) (fun t w qt => by
        have m₃ : Ev lib (pair (pair (pair z y₀) (code y)) w) s (memory W n) _ _ := ev_left (ev_left (ev_left ms _) _) _
        have nx := (mem_next m₃ hn).as (r' := sized 67) fun _ q => q.1
        have ky : Ev lib (pair (pair (pair z y₀) (code y)) w) y asCode (.comp .snd .fst) 3 := rd _ _ rfl
        exact ((ac_part (code_pair (code_of_sized nx) (code_pair ky (code_pair (ev_left (ev_left (ev_left f₂ _) _) _)
          (code_pair (rd .snd 1 qt) (code_pair (ev_left (ev_left (ev_left f₄ _) _) _) (ev_left (ev_left (ev_left f₅ _) _) _)))))) m₃ fun _ _ e q' t' w' ht =>
            e ▸ P.enter n s _ s.next y r t sum tg t' w' hn q' ht (nx.bound.trans (by omega)) (key_size q (by omega)) q.2.2.2
              (by change _ ≤ 2 * W + 2 ^ 19; omega)).mono (fun _ _ => res_opt) le_rfl).next
          (fun nu w' q' => go (s' := s.afterEnter y nu) P (ev_snd q') (by decide) (put_next (put_invited (put_key (ev_left m₃ _) (ev_left nx _)
            ((set_nu (ev_left ky _) (code_some (rd .snd 1 q'.1))).as fun _ e => ⟨e, q.2⟩)) (ev_snd q')) hn)) (stop P m₃))
      (stop P (ev_left (ev_left ms _) _))
    exact ((ac_test (ev_and (ev_not (ev_corrupt f₁)) (ev_and (ev_mem r₀ f₁) (ev_enough r₀)))).next
      (fun _ y₀ ok => ac_let (ev_left ky y₀) fun kw qk => (show kw = code key from qk) ▸ rest key (good ok) y₀) (stop P ms)).le
      (le_trans (by (try simp only [Nat.size_one, Nat.size_zero]); omega) (fee_ge (F := F) ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
/-- The tag of the call in the context is `t`. -/
abbrev tagIs (t : ℕ) : Code := ap .eq (.comp .fst (.comp .fst .fst)) (.num t)
omit h in
theorem run_tag (i t : ℕ) (y u w : Val) : run lib (tagIs t) (pair (pair (pair (num i) y) u) w) = pure (num (if i = t then 1 else 0), 5 + (t.size + 1) + 1 + (i.size + 1 + (t.size + 1)) + 1) := by
  simp only [← num.injEq i t]; rfl
theorem early_made : Made (2 ^ 16 + 16 * k.light + k.offer.size + k.open.size + k.keep.size + k.enter.size) fun c =>
    ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ', Parts d J S k W η φ φ' →
    ∀ n (a : Rho × Mat) u m v s w x, n < 2 ^ 66 → early F x → Tame x → (code x).size ≤ W → world a u → memory W n m v → S n m s w →
      Ex lib 0 J (pair (code x) (pair u (pair v w))) ((_root_.Flurry.step d a.1 a.2 x).run (m, s))
        (fun y z => sized (α := x.Reply) (2 ^ 23) y.1 z.fst ∧ memory W (n + 1) y.2.1 z.snd.fst ∧ S (n + 1) y.2.1 y.2.2 z.snd.snd) c (stepFee F.N W η φ φ' - 2 ^ 11 + 2 ^ 9) := by
  refine ⟨.comp (.ite (tagIs 2) (name_made F k).code (.ite (tagIs 4) (offer_made F k).code (.ite (tagIs 5) (open_made F k).code (.ite (tagIs 6) (agree_made F k).code
    (.ite (tagIs 7) (finish_made F k).code (.ite (tagIs 8) (check_made F k).code (.ite (tagIs 9) (vouch_made F k).code (enter_made F k).code))))))) _,
    fun Q σ R J d T W η φ φ' P n a u s v t w x hn ex tame l hu hs ht => (step_of (m := stepFee F.N W η φ φ' - 2 ^ 11 + 400) tame (fun t w ht => ?_) ht).mono
      (fun _ _ => id) (by omega), Sized.out.trans (by unfold Codes.light; norm_num [size_log]; omega)⟩
  have yes {i c c' n} {p : Prog Q R (Option (x.Value × Mem F.G) × σ)} {r y} (hi : i < 16) (h : Ex lib 0 J (pair (pair (pair (num i) y) (pair u v)) w) p r c n) :
      Ex lib 0 J (pair (pair (pair (num i) y) (pair u v)) w) p r (.ite (tagIs i) c c') (n + 40) := by
    have := Nat.size_le.2 (show i < 2 ^ 4 from hi)
    exact (ex_pos (run_tag i i _ _ _) (by simp) h).mono (fun _ _ => id) (by omega)
  have no (i j : ℕ) {c c' n} {p : Prog Q R (Option (x.Value × Mem F.G) × σ)} {r y} (h : Ex lib 0 J (pair (pair (pair (num i) y) (pair u v)) w) p r c n)
      (hi : i < 16 := by decide) (hj : j < 16 := by decide) (e : i ≠ j := by decide) :
      Ex lib 0 J (pair (pair (pair (num i) y) (pair u v)) w) p r (.ite (tagIs j) c' c) (n + 40) := by
    have := Nat.size_le.2 (show i < 2 ^ 4 from hi); have := Nat.size_le.2 (show j < 2 ^ 4 from hj)
    exact (ex_zero ((run_tag i j _ _ _).trans (by rw [if_neg e])) h).mono (fun _ _ => id) (by omega)
  cases x with
  | g _ | h _ | peek => exact tame.elim
  | commit _ | reveal _ _ _ _ _ _ _ | answer _ _ | give _ _ _ _ | take _ _ _ _ => exact ex.elim
  | name i p =>
    have := ((name_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, _, rfl⟩ tame l hu hs t w ht)
    exact (yes (i := 2) (by decide) this).mono (fun _ _ => id) (by omega)
  | offer g i =>
    have := ((offer_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, _, rfl⟩ tame l hu hs t w ht)
    exact (no 4 2 (yes (i := 4) (by decide) this)).mono (fun _ _ => id) (by omega)
  | «open» o e z =>
    have := ((open_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, _, _, rfl⟩ tame l hu hs t w ht)
    exact (no 5 2 (no 5 4 (yes (i := 5) (by decide) this))).mono (fun _ _ => id) (by omega)
  | agree κ j =>
    have := ((agree_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, _, rfl⟩ tame l hu hs t w ht)
    exact (no 6 2 (no 6 4 (no 6 5 (yes (i := 6) (by decide) this)))).mono (fun _ _ => id) (by omega)
  | finish κ sp z =>
    have := ((finish_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, _, _, rfl⟩ tame l hu hs t w ht)
    exact (no 7 2 (no 7 4 (no 7 5 (no 7 6 (yes (i := 7) (by decide) this))))).mono (fun _ _ => id) (by omega)
  | check κ z =>
    have := ((check_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, _, rfl⟩ tame l hu hs t w ht)
    exact (no 8 2 (no 8 4 (no 8 5 (no 8 6 (no 8 7 (yes (i := 8) (by decide) this)))))).mono (fun _ _ => id) (by omega)
  | vouch κ =>
    have := ((vouch_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, rfl⟩ tame l hu hs t w ht)
    exact (no 9 2 (no 9 4 (no 9 5 (no 9 6 (no 9 7 (no 9 8 (yes (i := 9) (by decide) this))))))).mono (fun _ _ => id) (by omega)
  | enter g i r ds z y =>
    have := ((enter_made F k).spec Q σ R J d T W η φ φ' P n a u s v _ hn ⟨_, _, _, _, _, _, rfl⟩ tame l hu hs t w ht)
    exact (no 13 2 (no 13 4 (no 13 5 (no 13 6 (no 13 7 (no 13 8 (no 13 9 this))))))).mono (fun _ _ => id) (by omega)
omit k in
theorem earlyCode : StepCode F (early F) (2 ^ 16) := fun k => by
  obtain ⟨c, p, l⟩ := early_made F k
  refine ⟨c, fun Q σ R J d T W η φ φ' P n a u s v t w x hn ex tame e hu hs ht => (p Q σ R J d T W η φ φ' P n a u s v t w x hn ex tame e hu hs ht).mono (fun _ _ => id) ?_,
    l.trans (by unfold Codes.heavy; omega)⟩
  have := fee_ge (F := F) F.N W η φ φ'
  omega
end Cost.Flurry
