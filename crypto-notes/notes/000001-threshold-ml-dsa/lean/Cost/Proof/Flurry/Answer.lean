import Cost.Proof.Flurry.Reveal
import Cost.Proof.StepPick
/-! # Flurry on the machine: Answer, and the steps together -/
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
open Cost.Nilas (size_fn size_nat dig_size code_pair code_some code_of_sized sized_of_code)
open Cost.Range (rd up_num ev_same ev_and ev_not ev_get ev_left ev_le ev_load ev_store ev_update loaded stored)
variable {F : Form} {E : Library} {v : Val} {c c' c₀ : Code} {b m m' n n' n₀ W : ℕ}

/-- A need whose refusal knows that nothing was there. -/
theorem need_bind {Q σ α β : Type} {R : Q → Type} {J : Port Q R} {S : Rep σ} {r : Rep α} {o : Option α} {f : α → Act σ R β} {T : Rep (Option β × σ)} (p : Ev lib v o (opt r) c m)
    (yes : ∀ a u, r a u → o = some a → Ac J (pair v u) S (f a) T c' n') (no : o = none → ∀ s w, S s w → Ev lib (pair v w) (none, s) T c₀ n₀) :
    Ac J v S (need o >>= f) T (bindCode (.pair (.comp c .fst) .snd) c' c₀) (m + 4 + n' + n₀ + 30) :=
  Ac.then' (P := fun y z => both (opt r) S y z ∧ y.1 = o) (fun s w hs => Nilas.ex_pure (x := (o, s))
    (((Short.ev_both (ev_left p w) (ev_snd hs)).as fun _ q => ⟨q, rfl⟩).le (by omega)))
    (fun a s z q => ⟨q.1.1.1, yes a _ q.1.1.2 q.2.symm s _ q.1.2⟩) fun s z q => ⟨q.1.1, no q.2.symm s _ q.1.2⟩
theorem take48 {o : Out} (p : Ev E v o (sized 2050) c m) : Ev E v (take 48 o) (sized 386)
    (.comp (ap .add (ap .low .fst cutAt) (ap .shl (.num 1) cutAt)) (.pair c (.num 48))) (m + 20000) :=
  (inferInstance : Ev E v (take 48 o) _ _ _).le (by norm_num [wd_eq, size_log])
theorem upperOr : Made 200 fun c => ∀ E (x : Cover) w, zeroOr x w → Ev E w (upper x) (table (sized (wd (2 ^ 23)))) c 160010 :=
  ⟨_, fun E x w p => (part_zero p (fun e => e ▸ rfl) (upper_load (ev_id rfl))).le (by decide), Sized.out.trans (by decide +kernel)⟩
variable [h : Fine F]
variable (F) in
/-- On (the code of the key, the code of the request, the code of the rotations, the pads, the matrix): the point of `H`. -/
theorem pointOf_made : Made 23000 fun c => ∀ (y : Key F.G) (ct : Request F.G) g pad A t a, table zeroOr pad t → mat A a → ct.mu.length = 64 →
    Ev lib (pair (pair (code y) (code ct)) (pair (pair (code g) t) a)) (point A y.row ct g pad) (sized 6660) c (2 ^ 31) := by
  have w : wd (2 ^ 23) ≤ 25 := by decide +kernel
  apply Exists.intro
  refine ⟨fun y ct g pad A t a p p' l => ?_, ?_⟩
  · let v := pair (pair (code y) (code ct)) (pair (pair (code g) t) a)
    have D := ev_card (E := lib) (v := v) (key_set (rd (.comp .fst .fst) 3 rfl))
    have sum := evAfter (v := v) (c' := .pair (.comp (nth 3) (.comp .snd .fst)) (.comp .fst .snd)) (k := 15)
      ((turned_made F (2 ^ 23) w _).spec lib ct.S g (fun j => upper (pad j)) t _ fun j _ => upperOr.spec lib _ _ (p j)) rfl
    have x := (upper_load (rd (E := lib) (v := v) (x := ct.sum) (.comp (tail 5) (.comp .snd .fst)) 15 rfl)).via sum ((subMod (2 ^ 23) w).spec lib _ _)
    rw [← upper_turned] at x
    have one := (D.two ((rd (x := A) (.comp .snd .snd) 3 p').two (x.two (rd (x := ct.mu) (r := sized 514) (.comp (nth 1) (.comp .snd .fst)) 7 ⟨rfl, bytes_le l.le⟩)))).comp
      fun _ ⟨_, _, e₁, q₁, _, _, e₂, q₂, _, _, e₃, q₃, q₄⟩ => by
        subst e₁ e₂ e₃; rw [q₁.1]
        exact point_made.spec lib F.large #y.D A (ct.sum - ∑ j ∈ ct.S, rot (g j) (pad j)) ct.mu _ _ _ (card_small _) q₂
          (fun i => ⟨(q₃ i).1, (q₃ i).1 ▸ size_nat (ZMod.val_lt _)⟩) q₄
    exact one.le (by decide +kernel)
  · have : Sized (turned_made F (2 ^ 23) w upperOr.code).code 1700 := ⟨Sized.out.trans (Nat.add_le_add_right Sized.out 1500)⟩
    exact Sized.out.trans (by decide +kernel)
omit h in
theorem ev_row {D : ℕ} (p : Ev E v D (sized b) c m) (l : D ≤ 128) : Ev E v (Rows.entry D).b (sized 5) (.comp .fst (.comp row_made.code c)) (m + 10003) :=
  ((p.comp fun _ q => (show _ = num D from q.1) ▸ row_made.spec E D l).comp fun _ q => rd .fst 1 q.1).le (by omega)
omit h in
theorem ac_bindG {G : Setting} {Q σ : Type} {R : Q → Type} {J : Port Q R} {d : _root_.Flurry.Code G σ R} {S k η φ φ'} (P : Parts d J S k W η φ φ') {s j ct x}
    (p : Ev lib v (.bind j ct x : GIn G) (sized b) c m) :
    Ac J v (S n s) (d.callG (.bind j ct x)) (both (opt (asCode (α := Dig))) (S n s)) (notedBy k.g k.note c .id 0) (2 * m + 2 * η (b + 520) + 41) := by
  have e (o : (GIn.bind j ct x).Ans) : code o = code (α := Dig) o :=
    congrArg (fun i : Data Dig => i.code o) (rfl : (inferInstance : Data (GIn.bind j ct x).Ans) = (inferInstance : Data Dig))
  refine (ac_markedG (dg := id) (sel := .id) P (fun _ => rfl) p fun z => by rw [e]; rfl).mono (fun y z q => ⟨?_, q.2⟩) le_rfl
  obtain ⟨_ | o, t⟩ := y
  exacts [q.1, ⟨q.1.1, q.1.2.1.trans (e o)⟩]
variable (F) in
/-- The end of Answer, on ((τ, the public states, and those with the token taken), (the token, the request), (the key, the rotations), (c~, the answer of H)). -/
theorem settle_made (k : Codes) : Made (k.light + k.answer.size + 30000) fun c => ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ',
    Parts d J S k W η φ φ' → ∀ n s v v' (τ : ℕ) (t : Token F.G) ct (y : Key F.G) g (x : Bytes) (o : Out) w, n < 2 ^ 66 → memory W n s v → memory W n (s.taken τ) v' → (code τ).size ≤ W →
    (code t).size ≤ big W → (code t.key).size + (code ct).size ≤ big W → keyed' W n y (code y) → (code x).size ≤ 386 → sized 2050 o w →
    Ac J (pair (pair (code τ) (pair v v')) (pair (pair (code t) (code ct)) (pair (pair (code y) (code g)) (pair (code x) w)))) (S n s)
      (d.callG (.bind y.row.b ct x) >>= fun β => d.answer s τ y t ct g (F.G.clip (sampleInBall o)) β >>= fun z =>
        pure ((shown (G := F.G) (sampleInBall o) z, β), s.afterAnswer τ t.key y ct (sampleInBall o))) (ends W n S (s.taken τ)) c (φ + 2 * η (2 * big W) + 2 ^ 28 + 8 * big W) := by
  have : Sized k.answer k.answer.size := ⟨le_rfl⟩; have : Sized k.note k.note.size := ⟨le_rfl⟩; have : Sized k.g k.g.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d S W η φ φ' P n s v v' τ t ct y g x o w hn hm hm' l ht lt hy lx ho => ?_, ?_⟩
  · let v₀ := pair (pair (code τ) (pair v v')) (pair (pair (code t) (code ct)) (pair (pair (code y) (code g)) (pair (code x) w)))
    have T : Ev lib v₀ τ (sized W) (.comp .fst .fst) 3 := rd _ _ ⟨rfl, l⟩
    have M : Ev lib v₀ s (memory W n) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ hm
    have M' : Ev lib v₀ (s.taken τ) (memory W (n + 1)) (.comp .snd (.comp .snd .fst)) 5 := rd _ _ (hm'.mono (Nat.le_succ n))
    have A : Ev lib v₀ t asCode (.comp .fst (.comp .fst .snd)) 5 := rd _ _ rfl
    have C : Ev lib v₀ ct asCode (.comp .snd (.comp .fst .snd)) 5 := rd _ _ rfl
    have Y : Ev lib v₀ y asCode (.comp .fst (.comp .fst (.comp .snd .snd))) 7 := rd _ _ rfl
    have G : Ev lib v₀ g asCode (.comp .snd (.comp .fst (.comp .snd .snd))) 7 := rd _ _ rfl
    have X : Ev lib v₀ x asCode (.comp .fst (.comp .snd (.comp .snd .snd))) 7 := rd _ _ rfl
    have O : Ev lib v₀ o (sized 2050) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 := rd _ _ ho
    have out {v c m} (p : Ev lib v (s.taken τ) (memory W (n + 1)) c m) (st : σ) (w : Val) (q : S n s st w) :=
      ends_no (α := Option Share × Dig) (T := S) p (P.mono _ _ _ (s.taken τ) _ _ q (Nat.le_succ n) Grown.rfl)
    have row : Ev lib v₀ y.row.b _ _ _ := ev_row (ev_card (key_set Y)) (card_small _)
    have bind := (code_pair (code_of_sized row) (code_pair C X)).tag (y := (.bind y.row.b ct x : GIn F.G)) (r' := sized (big W + 400)) 4 fun _ q => ⟨by rw [q]; rfl, by
      have := row.bound; have := (size_tagged 4 (y.row.b, ct, x)).2
      simp only [size_two] at this; rw [q]; exact this.trans (by omega)⟩
    have e₅ := P.up (show big W + 400 + 520 ≤ 2 * big W by unfold big; omega)
    have one := ac_let bind fun w₁ h₁ => (ac_bindG (n := n) (s := s) P (ev_snd h₁)).then (T := ends W n S (s.taken τ))
      (f := fun β => d.answer s τ y t ct g (F.G.clip (sampleInBall o)) β >>= fun z => pure ((shown (G := F.G) (sampleInBall o) z, β), s.afterAnswer τ t.key y ct (sampleInBall o)))
      (fun β w₂ h₂ => ac_let ((ev_left (ev_left O w₁) w₂).comp fun _ q => weighed_made.spec lib F.G o _ rfl q) fun w₃ h₃ => by
        have up {α : Type} {x : α} {r c m} (p : Ev lib v₀ x r c m) := ev_left (ev_left (ev_left p w₁) w₂) w₃
        have B : Ev lib (pair (pair (pair v₀ w₁) w₂) w₃) β asCode (.comp .snd .fst) 3 := rd _ _ h₂
        exact ((ac_part (T := res (2 ^ 16) (S n s)) ((code_pair (code_of_sized (up T)) (code_pair (up Y) (code_pair (up A) (code_pair (up C) (code_pair (up G) B))))).two
            (rd (x := ()) (r := fun _ w => w = w₃.snd.fst) (.comp .fst (.comp .snd .snd)) 5 rfl)) (up M) fun _ _ ⟨_, _, e, p₁, p₂⟩ p' st x hs => by
              subst e p₁ p₂; exact P.answer n s _ τ y t ct g _ _ β st x hn p' hs l (key_size hy (by omega)) hy.2.2.2 ht (by omega) h₃.2.1).mono
            (fun _ _ => res_opt) le_rfl).then (fun z w₄ h₄ => ac_done fun st x hs => by
          have up' {α : Type} {x : α} {r c m} (p : Ev lib v₀ x r c m) := ev_left (up p) w₄
          have sh := Ev.branch (E := lib) (p := F.G.Peak (sampleInBall o)) (e := shown (G := F.G) (sampleInBall o) z) (r := asCode)
            (ev_left (rd (v := pair (pair (pair v₀ w₁) w₂) w₃) (.comp .fst .snd) 3 h₃.1) w₄) (fun _ => test_zero)
            (fun e => by rw [_root_.Flurry.shown, if_pos e]; exact code_some (ev_snd h₄.1)) fun e => by rw [_root_.Flurry.shown, if_neg e]; exact rd (.num 0) 1 rfl
          have val := sized_of_code (b := 2 ^ 16) (code_pair sh (ev_left B w₄)) (by
            have := Range.size_some (o := shown (G := F.G) (sampleInBall o) z) share_size; have := dig_size β; rw [size_two]; omega)
          have cost := (up' (ev_nth (x := ct.S) (r := asCode) 3 C fun _ q => by subst q; rfl)).comp fun _ (q : _ = code ct.S) => q ▸ (cost_made F).spec lib ct.S
          have room := ((budget_read (up' Y) hy.2.2.2 hn).two (ev_left (rd (v := pair (pair (pair v₀ w₁) w₂) w₃) (.comp .snd (.comp .snd .snd)) 5 h₃.2.2) w₄)).via
            (cost.comp (c' := .pair .snd .fst) (m' := 3) (e' := ()) (r' := fun _ w => ∃ p p', w = pair p p' ∧ sized 43 (charge (F.G.P * 2 ^ 32) (#ct.S - F.G.T + 1)) p ∧
              sized 9 (#ct.S - F.G.T + 1) p') fun _ q => ⟨_, _, rfl, ⟨_, _, rfl, q.2, q.1⟩, le_rfl⟩)
            fun _ _ ⟨_, _, e, p₁, p₂⟩ ⟨_, _, e', p₃, p₄⟩ => by subst e e'; exact refund_made.spec lib _ _ _ _ _ _ _ _ p₁ p₂ p₃ p₄ (Nat.succ_pos _)
          have key := budget_write hy (up' Y) room (Nat.le_succ n) fun j => by
            have : charge (F.G.P * 2 ^ 32) (#ct.S - F.G.T + 1) ≤ 640 * 2 ^ 32 := charge_le _ _ (Nat.succ_pos _)
            exact (Nat.add_le_add (hy.2.2.2.2.2.2.2 j) ((Nat.sub_le ..).trans this)).trans (by omega)
          have last := (put_key (up' M') (up' (ev_nth (x := t.key) (r := sized (big W)) 0 A fun _ q => by
            subst q; exact ⟨rfl, by change (code t.key).size ≤ _; omega⟩)) key).keep fun w q => put_answered (ev_snd q) (ev_left (sized_of_code (b := big W + 10)
              (code_pair (key_party (up' Y)) (up' C)) (by have := size_party y.i; rw [size_two]; omega)) w)
          exact ends_yes (s := s.afterAnswer τ t.key y ct (sampleInBall o)) val (by decide) (last.as fun _ p => p.unread _ _ _)
            (P.mono _ _ _ _ _ _ hs (Nat.le_succ n) Grown.rfl)) (out (up M'))) (out (ev_left M' w₁))
    exact one.le (by unfold big at *; simp only [sz]; omega)
  · exact Sized.out.trans (by unfold Codes.light; simp only [sz]; omega)
variable (F) in
set_option maxHeartbeats 800000 in
theorem answer_made (k : Codes) : Made (6 * k.light + k.answer.size + 60000) (Handles F k fun x : ℕ × (Party F.G → Seed) => .answer x.1 x.2) := by
  have : Sized k.answer k.answer.size := ⟨le_rfl⟩; have : Sized k.h k.h.size := ⟨le_rfl⟩; have : Sized k.note k.note.size := ⟨le_rfl⟩; have : Sized k.g k.g.size := ⟨le_rfl⟩
  have hN := (ranges (F := F)).2.2.1
  apply Exists.intro
  refine ⟨fun Q σ R J d S W η φ φ' P n a u s v ⟨τ, sd⟩ hn _ hx hu hm => ?_, ?_⟩
  · have l := (size_tagged 12 (τ, sd)).1.le.trans hx
    rw [size_two] at l
    let v₀ := pair (code (.answer τ sd : Call F.G)) (pair u v)
    have M : Ev lib v₀ s (memory W n) (.comp .snd .snd) 3 := rd _ _ hm
    have T : Ev lib v₀ τ (sized W) (.comp (nth 1) .fst) 5 := rd _ _ ⟨rfl, by change (code τ).size ≤ _; omega⟩
    have e₁ := P.up (show 1500 ≤ 2 * big W by unfold big; omega); have e₂ := P.up (show big W + 10 ≤ 2 * big W by unfold big; omega)
    have e₃ := P.up (show 6660 + 520 ≤ 2 * big W by unfold big; omega); have e₄ := P.up (show 386 + 520 ≤ 2 * big W by unfold big; omega)
    have e₆ := Nat.mul_le_mul_left F.N (show 2 * η 1500 ≤ 4 * η (2 * big W) by omega)
    have kept (e : ¬ ∃ a ct k, s.tokens τ = some a ∧ a.bound = some ct ∧ s.keys a.key = some k) : s.refused (.answer τ sd) = s := if_neg e
    have one : Ac J v₀ (S n s) (inner d a.1 a.2 s (.answer τ sd)) (ends W n S (s.refused (.answer τ sd))) _ _ :=
      need_bind (mem_token M T) (fun t w₁ ⟨ht, mu⟩ e₁ => by
        obtain ⟨rfl, ht⟩ := ht
        exact need_bind (o := t.bound) (r := asCode) (rd (.comp (tail 3) .snd) 9 (by change opt asCode _ (code t.bound); cases t.bound; exacts [rfl, ⟨rfl, rfl⟩])) (fun ct w₂ hc e₂ => by
          obtain rfl : w₂ = code ct := hc
          have lt : (code t.key).size + (code ct).size ≤ big W := le_trans (by
            change _ ≤ (code t.key).size + (_ + (_ + (code t.bound).size + 1) + 1) + 1; rw [e₂]; change _ ≤ _ + (_ + (_ + (2 + (code ct).size + 1) + 1) + 1) + 1; omega) ht
          have lc : (code ct).size = (code (ct.kid, ct.mu, ct.salt, ct.S, ct.L, ct.sum)).size := rfl
          simp only [size_two] at lc
          exact need_bind (mem_key (ev_left (ev_left M _) _) (rd (x := t.key) (r := sized (big W)) (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, by change (code t.key).size ≤ _; omega⟩))
            (fun y w₃ hy e₃ => by
              obtain rfl := hy.1
              rw [show s.refused (.answer τ sd) = s.taken τ from if_pos ⟨t, ct, y, e₁, e₂, e₃⟩]
              let v₃ := pair (pair (pair v₀ (code t)) (code ct)) (code y)
              have up {α : Type} {x : α} {r c m} (p : Ev lib v₀ x r c m) : Ev lib v₃ x r _ _ := ev_left (ev_left (ev_left p _) _) _
              have Y : Ev lib v₃ y asCode .snd 1 := ev_snd rfl
              have C : Ev lib v₃ ct asCode (.comp .snd .fst) 3 := rd _ _ rfl
              have M' : Ev lib v₃ (s.taken τ) (memory W n) _ _ := put_token (up M) (up T) (rd (.num 0) 1 rfl)
              have out {v c m} (p : Ev lib v (s.taken τ) (memory W n) c m) (st : σ) (w : Val) (q : S n s st w) :=
                ends_no (α := Option Share × Dig) (T := S) (mem_up p (Nat.le_succ n)) (P.mono _ _ _ (s.taken τ) _ _ q (Nat.le_succ n) Grown.rfl)
              exact (ac_from (rd (x := ()) (r := fun _ w => w = pair (code ct.S) (pair (pair (num 1) (code y.kid)) (pair (code sd) (code ct.L))))
                  (.pair (.comp (nth 3) (.comp .snd .fst)) (.pair (.pair (.num 1) (.comp (nth 2) .snd)) (.pair (.comp (tail 2) (.comp .fst (.comp .fst (.comp .fst .fst))))
                    (.comp (nth 4) (.comp .snd .fst))))) 50 rfl) fun _ q => q ▸ (pads_made F k).spec Q σ R J d S W η φ φ' P n s ct.S y.token sd ct.L _ _ (fun _ => rfl)
                      (by have := dig_size y.kid; change 2 + _ ≤ _; omega)).then (fun pad w₄ hp =>
                (ac_spins (B := big W + 10) P (rd (.pair (.num 3) (.pair (.comp (nth 0) (.comp .snd (.comp .fst .fst))) (.pair (.comp (nth 1) (.comp .snd (.comp .fst .fst)))
                    (.pair (.comp (nth 2) (.comp .snd (.comp .fst .fst))) (.pair (.comp (nth 3) (.comp .snd (.comp .fst .fst))) (.comp (nth 4) (.comp .snd (.comp .fst .fst)))))))) 63
                    ⟨rfl, by have := (size_tagged 3 (ct.kid, ct.mu, ct.salt, ct.S, ct.L)).2; simp only [size_two] at this; exact this.trans (by omega)⟩)
                  (rd (.comp (nth 3) (.comp .snd (.comp .fst .fst))) 13 rfl)).then (fun g w₅ hg => by
                  obtain rfl : w₅ = code g := hg
                  have up₅ {α : Type} {x : α} {r c m} (p : Ev lib v₃ x r c m) := ev_left (ev_left p w₄) (code g)
                  exact ac_let (evAfter (c' := .pair (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd (.comp .fst (.comp .fst .fst)))) (.pair (.pair .snd (.comp .snd .fst))
                      (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))))) (k := 35)
                      ((pointOf_made F).spec y ct g pad a.2 w₄ u.snd hp hu.2 (mu ct e₂)) rfl) fun w₆ hpt =>
                    (ac_callH P (ev_snd hpt)).then (fun o₁ w₇ h₇ => ac_let (take48 (ev_snd h₇)) fun w₈ h₈ => (ac_callH P (ev_snd h₈)).then (fun o w₉ h₉ => by
                      obtain ⟨rfl, h₈⟩ := h₈
                      have up₉ {α : Type} {x : α} {r c m} (p : Ev lib v₃ x r c m) := ev_left (ev_left (ev_left (ev_left (up₅ p) w₆) w₇) (code (take 48 o₁))) w₉
                      have G := ev_left (ev_left (ev_left (ev_left (ev_snd (E := lib) (v := pair v₃ w₄) (r := asCode) (x := g) rfl) w₆) w₇) (code (take 48 o₁))) w₉
                      have A : Ev lib v₃ t asCode (.comp .snd (.comp .fst .fst)) 5 := rd _ _ rfl
                      exact ac_from (((up₉ (up T)).two ((up₉ (up M)).two (up₉ M'))).two (((up₉ A).two (up₉ C)).two (((up₉ Y).two G).two
                        ((rd (x := take 48 o₁) (r := asCode) (.comp .snd .fst) 3 rfl).two (ev_snd h₉)))))
                        fun _ ⟨_, _, e₁, ⟨_, _, e₂, p₁, _, _, e₃, p₂, p₃⟩, _, _, e₄, ⟨_, _, e₅, p₄, p₅⟩, _, _, e₆, ⟨_, _, e₇, p₆, p₇⟩, _, _, e₈, p₈, p₉⟩ => by
                          obtain ⟨rfl, -⟩ := p₁
                          subst e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ p₄ p₅ p₆ p₇ p₈
                          exact (settle_made F k).spec Q σ R J d S W η φ φ' P n s _ _ τ t ct y g _ o _ hn p₂ p₃ (by omega) ht lt hy h₈ p₉)
                      (out (ev_left (ev_left (ev_left (up₅ M') w₆) w₇) w₈))) (out (ev_left (up₅ M') w₆))) (out (ev_left M' w₄))) (out M'))
            fun e => by rw [kept (by simp [e₁, e₂, e])]; exact stay P (ev_left (ev_left M _) _))
          fun e => by rw [kept (by simp [e₁, e])]; exact stay P (ev_left M _))
        fun e => by rw [kept (by simp [e])]; exact stay P M
    exact one.le (le_trans (by unfold big at *; omega) (late_fee ..))
  · exact Sized.out.trans (by unfold Codes.light; simp only [sz]; omega)
variable (F) in
/-- Commit, Reveal, Answer, Give and Take, by their tags. -/
theorem late_made (k : Codes) : Made (2 ^ 17 + 16 * k.light + k.commit.size + k.reveal.size + k.answer.size) fun c =>
    ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ', Parts d J S k W η φ φ' →
    ∀ n (a : Rho × Mat) u m v s w x, n < 2 ^ 66 → ¬ early F x → Tame x → (code x).size ≤ W → world a u → memory W n m v → S n m s w →
      Ex lib 0 J (pair (code x) (pair u (pair v w))) ((_root_.Flurry.step d a.1 a.2 x).run (m, s))
        (fun y z => sized (α := x.Reply) (2 ^ 23) y.1 z.fst ∧ memory W (n + 1) y.2.1 z.snd.fst ∧ S (n + 1) y.2.1 y.2.2 z.snd.snd) c (stepFee F.N W η φ φ' - 2 ^ 11) := by
  let cs := List.replicate 10 Code.id ++ [(commit_made F k).code, (reveal_made F k).code, (answer_made F k).code, .id, (give_made F k).code, (take_made F k).code]
  refine ⟨.comp (pick (.comp .fst (.comp .fst .fst)) cs 0) (.pair (.pair .fst (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))) (.comp .snd (.comp .snd .snd))),
    fun Q σ R J d S W η φ φ' P n a u s v t w x hn hk ht hx hu hm hs => ?_, ?_⟩
  · have go {X : Type} {f : X → Call F.G} {y : X} {c : Code} (j : ℕ) (hj : j < 16) (e : (code (f y)).fst = num j) (hc : cs[j]? = some c) (H : Handles F k f c)
        (ht : Tame (f y)) (hx : (code (f y)).size ≤ W) := (step_of ht (c := pick (.comp .fst (.comp .fst .fst)) cs 0) (m := stepFee F.N W η φ φ' - 2 ^ 12 + 1000)
          (fun t w hs => (Ex.pick (m := 5) (e ▸ rfl) hc (H Q σ R J d S W η φ φ' P n a u s v y hn ht hx hu hm t w hs)).mono (fun _ _ => id) (by
            have : j.size ≤ 4 := Nat.size_le.2 hj
            have := Nat.mul_le_mul (show j + 1 ≤ 16 by omega) (show 5 + 3 * j.size + 6 ≤ 23 by omega); omega)) hs).mono (fun _ _ => id)
          (show _ ≤ stepFee F.N W η φ φ' - 2 ^ 11 by unfold stepFee; omega)
    cases x with
    | commit κ => exact go 10 (by decide) rfl rfl (commit_made F k).spec ht hx
    | reveal κ τ salt D L sum msg => exact go (y := (κ, τ, salt, D, L, sum, msg)) 11 (by decide) rfl rfl (reveal_made F k).spec ht hx
    | answer τ sd => exact go (y := (τ, sd)) 12 (by decide) rfl rfl (answer_made F k).spec ht hx
    | give κ j nu γ => exact go (y := (κ, j, nu, γ)) 14 (by decide) rfl rfl (give_made F k).spec ht hx
    | take κ D γ tag => exact go (y := (κ, D, γ, tag)) 15 (by decide) rfl rfl (take_made F k).spec ht hx
    | _ => exact absurd trivial hk
  · have := Sized.out (c := (commit_made F k).code); have := Sized.out (c := (reveal_made F k).code); have := Sized.out (c := (answer_made F k).code)
    have := Sized.out (c := (give_made F k).code); have := Sized.out (c := (take_made F k).code)
    simp only [cs, List.replicate, List.cons_append, List.nil_append, pick, Code.size, Codes.light] at *
    norm_num [size_log]; omega
variable (F) in
theorem lateCode : StepCode F (fun x => ¬ early F x) (2 ^ 17) := fun k =>
  ⟨(late_made F k).code, fun Q σ R J d S W η φ φ' P n a u m v s w x hn hk ht hx hu hm hs =>
    ((late_made F k).spec Q σ R J d S W η φ φ' P n a u m v s w x hn hk ht hx hu hm hs).mono (fun _ _ => id) (by omega),
    (Sized.out (c := (late_made F k).code)).trans (by unfold Codes.heavy; omega)⟩
omit h in
theorem ex_either {Q β : Type} {R : Q → Type} {J : Port Q R} {p : Prop} {x : Prog Q R β} {r : Rep β} {c'' : Code} (t : Ev lib v p (sized b) c m)
    (h' : p → Ex lib 0 J v x r c' n) (h'' : ¬ p → Ex lib 0 J v x r c'' n) : Ex lib 0 J v x r (.ite c c' c'') (m + n + 1) := by
  have : Ex lib 0 J v (if p then x else x) r _ _ := Nilas.ex_if t h' h''
  rwa [ite_self, max_self] at this
variable (F) in
/-- The two halves as one code. The tags 10, 11, 12, 14 and 15 are late. -/
theorem stepCode_of (h₁ : ∀ k : Codes, Made (2 ^ 16 + 16 * k.light + k.offer.size + k.open.size + k.keep.size + k.enter.size) fun c =>
    ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ', Parts d J S k W η φ φ' →
    ∀ n (a : Rho × Mat) u m v s w x, n < 2 ^ 66 → early F x → Tame x → (code x).size ≤ W → world a u → memory W n m v → S n m s w →
      Ex lib 0 J (pair (code x) (pair u (pair v w))) ((_root_.Flurry.step d a.1 a.2 x).run (m, s))
        (fun y z => sized (α := x.Reply) (2 ^ 23) y.1 z.fst ∧ memory W (n + 1) y.2.1 z.snd.fst ∧ S (n + 1) y.2.1 y.2.2 z.snd.snd) c (stepFee F.N W η φ φ' - 2 ^ 11 + 2 ^ 9)) :
    StepCode F (fun _ => True) (2 ^ 18) := fun k => by
  obtain ⟨c₁, p₁, s₁⟩ := h₁ k; obtain ⟨c₂, p₂, s₂⟩ := late_made F k
  have late := fun (j : ℕ) (y z : Val) (l : j < 16) => have : Has (sized 5) j (num j) := ⟨rfl, size_nat (k := 4) l⟩
    ((rd (E := lib) (v := pair (pair (num j) y) z) (x := j) (r := sized 5) (.comp .fst .fst) 3 this.out).comp fun _ q => (show _ = num j from q.1) ▸
      (inferInstance : Ev lib (num j) (10 ≤ j ∧ ¬ j = 13) _ _ _)).le (n := 60) (by decide +kernel)
  apply Exists.intro
  refine ⟨fun Q σ R J d S W η φ φ' P n a u m v s w x hn _ ht hx hu hm hs => ?_, ?_⟩
  · have big : 2 ^ 11 + 100 ≤ stepFee F.N W η φ φ' := by unfold stepFee; omega
    obtain ⟨j, y, l, e, e'⟩ : ∃ j y, j < 16 ∧ code x = pair (num j) y ∧ ((10 ≤ j ∧ ¬ j = 13) ↔ ¬ early F x) := by
      cases x <;> refine ⟨_, _, ?_, rfl, ?_⟩ <;> simp [early]
    exact (ex_either (e ▸ late j y (pair u (pair v w)) l) (fun p => (p₂ Q σ R J d S W η φ φ' P n a u m v s w x hn (e'.1 p) ht hx hu hm hs).mono (fun _ _ => id) (Nat.le_add_right ..))
      fun p => p₁ Q σ R J d S W η φ φ' P n a u m v s w x hn (not_not.1 (mt e'.2 p)) ht hx hu hm hs).mono (fun _ _ => id) (by omega)
  · have : Sized c₁ c₁.size := ⟨le_rfl⟩; have : Sized c₂ c₂.size := ⟨le_rfl⟩
    have : Nat.size 10 = 4 ∧ Nat.size 13 = 4 := by decide +kernel
    exact Sized.out.trans (by unfold Codes.heavy; simp only [sz, this]; omega)
end Cost.Flurry
