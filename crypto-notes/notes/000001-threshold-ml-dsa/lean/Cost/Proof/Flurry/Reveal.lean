import Cost.Proof.Flurry.Spend
import Cost.Proof.Flurry.Hashes
import Flurry.Proof.BaseFrame
/-! # Flurry on the machine: Reveal -/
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
variable {F : Form} {E : Library} {v : Val} {c c' : Code} {b m m' n n' W : ℕ} [h : Fine F]

theorem card_small (S : Finset (Party F.G)) : #S ≤ 128 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (ranges (F := F)).2.2.1)
instance (priority := 1100) : Sized (.num F.G.T) 9 := inferInstanceAs (Sized (.num F.T) 9)
variable (F) in
/-- From the code of a set of signers: `h` and the charge of the peak. -/
theorem cost_made : Made 400 fun c => ∀ E (S : Finset (Party F.G)), Ev E (code S) (#S - F.G.T + 1, charge (F.G.P * 2 ^ 32) (#S - F.G.T + 1)) (both (sized 9) (sized 43)) c 40000 := by
  obtain ⟨hT, hTN, hN, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun E S => ?_, ?_⟩
  · have a := ev_card (E := E) (ev_id (r := asCode) (x := S) rfl)
    have t := Range.ev_num (E := E) (v := code S) F.T 8 (by omega)
    have l : #S ≤ 128 := card_small S
    have w := (inferInstance : Ev E (code S) (#S - F.T + 1) _ _ _).as (e' := #S - F.G.T + 1) (r' := sized 9) fun _ u => ⟨u.1, u.1 ▸ size_nat (k := 8) (by change #S - F.T + 1 < _; omega)⟩
    have one := w.comp fun u q => Short.ev_both (ev_id q) ((Range.ev_num (E := E) (v := u) (F.G.P * 2 ^ 32) 42 (by change 640 * 2 ^ 32 < _; decide)).via (ev_id q)
      fun _ _ p p' => part_made.spec E _ _ _ _ p p' (Nat.succ_pos _))
    exact one.le (by decide +kernel)
  · have : Sized (.num (F.G.P * 2 ^ 32)) 43 := Range.sized_num' (by change 640 * 2 ^ 32 < _; decide)
    exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem subset_made : Made 200 fun c => ∀ E (S D : Finset (Party F.G)), Ev E (pair (code S) (code D)) (S ⊆ D) (sized 2) c 500000 := by
  have hN := (ranges (F := F)).2.2.1
  apply Exists.intro
  refine ⟨fun E S D => ?_, ?_⟩
  · have one := evAll (E := E) (v := pair (code S) (code D)) (f := fun j => ¬ (j ∈ S ∧ ¬ j ∈ D)) (N := 128) (hn := up_num hN) (h := fun ⟨j, _, ok⟩ => by
      obtain ⟨rfl, -⟩ := ok
      exact ev_not (ev_and (ev_mem (rd (.comp .fst .fst) 3 rfl) (rd .snd 1 rfl)) (ev_not (ev_mem (rd (.comp .snd .fst) 3 rfl) (rd .snd 1 rfl)))))
    exact (one.test (by simp [Finset.subset_iff])).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
/-- On (the code of (i, r, msg, ct), the public states): the history gains this Reveal. -/
theorem revealed_made : Made 7000 fun c => ∀ W n B (s : Mem F.G) u i r msg ct, n < 2 ^ 66 → memory W n s u → (code (i, r, msg, ct)).size ≤ B → F.G.T ≤ #ct.S → i ∈ ct.S → i ∉ F.G.C →
    Ev lib (pair (code (i, r, msg, ct)) u) { s with revealed := (i, r, msg, ct) :: s.revealed } (memory W (n + 1)) c (2 ^ 21 + 280 * B) := by
  have hN := (ranges (F := F)).2.2.1
  apply Exists.intro
  refine ⟨fun W n B s u i r msg ct hn hs l hT hi hC => ?_, ?_⟩
  · let v := pair (code (i, r, msg, ct)) u
    let s' : Mem F.G := { s with revealed := (i, r, msg, ct) :: s.revealed }
    have M : Ev lib v s (memory W n) .snd 1 := ev_snd hs
    have X : Ev lib v (i, r, msg, ct) (sized B) .fst 1 := rd _ _ ⟨rfl, l⟩
    simp only [size_two] at l
    have R := ev_nth (r := asSet) (x := s.revealed) 12 M fun _ u => u.revealed.1
    have all := evAll (E := lib) (v := v) (f := fun j => ¬ (j ∈ ct.S ∧ ¬ j ∈ F.G.C ∧ ¬ j = i ∧ ¬ (j, r, msg, ct) ∈ s.revealed)) (N := 128) (hn := up_num hN) (h := fun ⟨j, _, ok⟩ => by
      obtain ⟨rfl, -⟩ := ok
      have J : Ev lib (pair v (code j)) j asCode .snd 1 := ev_snd rfl
      exact ev_not (ev_and (ev_mem (rd (.comp (nth 3) (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 17 rfl) J) (ev_and (ev_not (ev_corrupt J))
        (ev_and (ev_not (ev_same (x := j) (y := i) (sized_of_code J (size_party j)) (rd (r := sized 8) (.comp .fst (.comp .fst .fst)) 5 ⟨rfl, size_party i⟩) ⟨code_inj, congrArg _⟩))
          (ev_not (evMem (h := ev_left R _) (h' := rd (r := sized (B + 8)) (.pair .snd (.comp .snd (.comp .fst .fst))) 7
            ⟨rfl, by have := size_party j; change (code (j, r, msg, ct)).size ≤ _; simp only [size_two]; omega⟩)))))))
    have flag : Ev lib v (if Closes s i r msg ct then 1 else 0 : ℕ) (sized 2) _ _ :=
      (ev_and all (ev_not (evMem (h := R) (h' := X)))).as fun _ q => by
        have e : ((∀ j, ¬ (j ∈ ct.S ∧ ¬ j ∈ F.G.C ∧ ¬ j = i ∧ ¬ (j, r, msg, ct) ∈ s.revealed)) ∧ ¬ (i, r, msg, ct) ∈ s.revealed) = Closes s i r msg ct :=
          propext (and_congr_left' (forall_congr' fun j => by tauto))
        rw [e] at q; exact ⟨q.1.trans (by by_cases c : Closes s i r msg ct <;> simp [code, c]), q.2⟩
    have Y : Ev lib v (r, msg) (sized B) (.pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd .fst)))) 13 :=
      rd _ _ ⟨rfl, by change (code (r, msg)).size ≤ _; simp only [size_two]; omega⟩
    have C := ev_nth (r := table asCode) (x := fun y : Vouch F.G × Bytes => (complete s y.1 y.2).ncard) 13 M fun _ u => u.complete
    have old := sized_of_code (b := 67) (ev_get C Y) (size_nat ((complete_finite s r msg).2.trans_lt (hs.revealed.2.trans_lt hn)))
    have new : Ev lib v ((complete s r msg).ncard + if Closes s i r msg ct then 1 else 0) (sized _) _ _ := inferInstance
    have C' := ev_update C Y (code_of_sized new)
    rw [← complete_step (m' := s') rfl hT hi hC] at C'
    have Z : Ev lib v (i, ct) (sized B) (.pair (.comp .fst .fst) (.comp .snd (.comp .snd (.comp .snd .fst)))) 11 :=
      rd _ _ ⟨rfl, by change (code (i, ct)).size ≤ _; simp only [size_two]; omega⟩
    have D := ev_update (ev_nth (r := table asCode) (x := fun y : Party F.G × Request F.G => s.Bound y.2 y.1) 11 M fun _ u => u.bound) Z
      (rd (x := True) (r := asCode) (.num 1) 2 (show num 1 = code True by simp [code]))
    have e : (fun y : Party F.G × Request F.G => s'.Bound y.2 y.1) = update (fun y : Party F.G × Request F.G => s.Bound y.2 y.1) (i, ct) True := funext fun ⟨j, x⟩ => by
      by_cases u : (j, x) = (i, ct)
      · rw [u, update_self]; exact eq_true ⟨r, msg, List.mem_cons_self⟩
      · rw [update_of_ne u]
        exact propext (exists₂_congr fun _ _ => List.mem_cons.trans (or_iff_right fun p => u (by simp only [Prod.mk.injEq] at p ⊢; exact ⟨p.1, p.2.2.2⟩)))
    rw [← e] at D
    have one := (ev_put 13 (ev_put 12 (ev_put 11 M D) (R.insert (s' := s'.revealed) X (by simp [s']))) C').as (e' := s') (r' := memory W (n + 1))
      fun _ ⟨_, z, e₁, ⟨_, y, e₂, ⟨w, x, e₃, p, p₁⟩, p₂⟩, p₃⟩ => by
        subst e₁ e₂ e₃
        exact { p.mono (Nat.le_succ n) with bound := p₁, revealed := ⟨p₂, Nat.succ_le_succ p.revealed.2⟩, complete := p₃ }
    exact one.le (by norm_num [size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
section
omit h
variable {Q σ α β : Type} {R : Q → Type} {J : Port Q R} {S S' : Rep σ} {r : Rep α} {p : Act σ R α} {f : α → Act σ R β} {T : Rep (Option β × σ)} {c₀ : Code} {n₀ : ℕ}
/-- The rules for bind, with a sum in place of the larger budget. -/
theorem Ac.then (h : Ac J v S p (both (opt r) S') c n) (yes : ∀ a u, r a u → Ac J (pair v u) S' (f a) T c' n') (no : ∀ s w, S' s w → Ev lib (pair v w) (none, s) T c₀ n₀) :
    Ac J v S (p >>= f) T (bindCode c c' c₀) (n + n' + n₀ + 30) := (h.bind yes no).le (by omega)
theorem Ac.then' {P : Rep (Option α × σ)} (h : Ac J v S p P c n)
    (yes : ∀ a s z, P (some a, s) z → z.fst.fst = num 1 ∧ Ex lib 0 J (pair (pair v z.fst.snd) z.snd) ((f a).run s) T c' n')
    (no : ∀ s z, P (none, s) z → z.fst.fst = num 0 ∧ Ev lib (pair v z.snd) (none, s) T c₀ n₀) : Ac J v S (p >>= f) T (bindCode c c' c₀) (n + n' + n₀ + 30) :=
  (h.bind' yes no).le (by omega)
end
omit h in
theorem sz : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 48 = 6 ∧ Nat.size 64 = 7 ∧ Nat.size 128 = 8 ∧ wd 514 = 11 := by decide +kernel
omit h in
theorem set_bound {G : Setting} {t : Token G} {d : Option (Request G)} (p : Ev E v t asCode c m) (p' : Ev E v d asCode c' m') :
    Ev E v { t with bound := d } asCode (.comp (setTail 3) (.pair c c')) (m + m' + 33) :=
  ((p.two p').comp (m' := 31) fun _ ⟨_, _, e, a, b⟩ => by
    subst e a b; exact ⟨tailVal 3 (code t) (code d), _, run_setTail E _ 3 _, rfl, le_rfl⟩).le (by omega)
omit h in
theorem take64 {o : Out} (p : Ev E v o (sized 2050) c m) : Ev E v (take 64 o) (sized 514)
    (.comp (ap .add (ap .low .fst cutAt) (ap .shl (.num 1) cutAt)) (.pair c (.num 64))) (m + 20000) :=
  (inferInstance : Ev E v (take 64 o) _ _ _).le (by norm_num [wd_eq, size_log])
variable (F) in
set_option maxHeartbeats 800000 in
theorem reveal_made (k : Codes) : Made (2 * k.light + k.reveal.size + 12000)
    (Handles F k fun x : ℕ × ℕ × Bytes × Finset (Party F.G) × (Party F.G → Dig) × Cover × Bytes => .reveal x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  have : Sized k.reveal k.reveal.size := ⟨le_rfl⟩; have : Sized k.h k.h.size := ⟨le_rfl⟩; have : Sized k.note k.note.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d S W η φ φ' P n a u s v ⟨κ, τ, salt, D, L, sum, msg⟩ hn ht hx _ hm => ?_, ?_⟩
  · have l := (size_tagged 11 (κ, τ, salt, D, L, sum, msg)).1.le.trans hx
    simp only [size_two] at l
    let v₀ := pair (code (.reveal κ τ salt D L sum msg : Call F.G)) (pair u v)
    have M : Ev lib v₀ s (memory W n) (.comp .snd .snd) 3 := rd _ _ hm
    have K : Ev lib v₀ κ (sized W) (.comp (nth 1) .fst) 5 := rd _ _ ⟨rfl, by change (code κ).size ≤ _; omega⟩
    have T : Ev lib v₀ τ (sized W) (.comp (nth 2) .fst) 7 := rd _ _ ⟨rfl, by change (code τ).size ≤ _; omega⟩
    have X₃ : Ev lib v₀ salt asCode (.comp (nth 3) .fst) 9 := rd _ _ rfl
    have X₄ : Ev lib v₀ D asCode (.comp (nth 4) .fst) 11 := rd _ _ rfl
    have X₅ : Ev lib v₀ L asCode (.comp (nth 5) .fst) 13 := rd _ _ rfl
    have X₆ : Ev lib v₀ sum asCode (.comp (nth 6) .fst) 15 := rd _ _ rfl
    have X₇ : Ev lib v₀ msg (sized W) (.comp (tail 7) .fst) 17 := rd _ _ ⟨rfl, by change (code msg).size ≤ _; omega⟩
    have e₁ := P.up (show W + 2 ^ 14 + 520 ≤ 2 * big W by unfold big; omega)
    have e₂ := P.up (show 514 + W + 520 ≤ 2 * big W by unfold big; omega)
    have one : Ac J v₀ (S n s) (inner d a.1 a.2 s (.reveal κ τ salt D L sum msg)) (ends W n S s) _ _ :=
      (ac_need (mem_key M K)).then (fun y w₁ ⟨hy, _⟩ => (ac_need (key_done (ev_snd hy.1))).then (fun o w₂ ⟨ho, eo⟩ =>
        (ac_need (mem_token (ev_left (ev_left M w₁) w₂) (ev_left (ev_left T w₁) w₂))).then (fun t w₃ ⟨⟨ht, _⟩, _⟩ => by
          obtain ⟨rfl, ht⟩ := ht; obtain rfl : w₂ = code o := ho
          let v₃ := pair (pair (pair v₀ w₁) (code o)) (code t)
          have up {α : Type} {y : α} {r c m} (p : Ev lib v₀ y r c m) : Ev lib v₃ y r _ _ := ev_left (ev_left (ev_left p w₁) _) _
          have Y : Ev lib v₃ y asCode (.comp .snd (.comp .fst .fst)) 5 := rd _ _ hy.1
          have pk : (code o.1).size ≤ W + 2 ^ 14 := hy.2.2.1 o eo
          have cost := (up X₄).comp fun _ q => q ▸ (cost_made F).spec lib D
          have price : Ev lib v₃ (charge (F.G.P * 2 ^ 32) (#D - F.G.T + 1)) (sized 65) _ _ := cost.comp fun _ q => rd .snd 1 (sized_le (by decide) q.2)
          have test := (ev_and (key_checked Y) (ev_and (ev_enough (up X₄)) (ev_and ((up X₄).via (key_set Y) fun _ _ q q' => q ▸ q' ▸ (subset_made F).spec lib D y.D)
            (ev_and (ev_mem (up X₄) (key_party Y)) (ev_and (ev_same (x := t.key) (y := κ) (rd (r := sized (big W)) (.comp .fst .snd) 3 ⟨rfl, le_trans (by
              change _ ≤ (code t.key).size + _ + 1; omega) ht⟩) (up K) ⟨code_inj, congrArg _⟩) (ev_and (Range.ev_none (o := t.bound) (rd (.comp (tail 3) .snd) 9 rfl))
              (ev_and (ev_same (x := t.cm) (y := L y.i) (rd (r := sized 514) (.comp (nth 1) .snd) 5 ⟨rfl, dig_size _⟩) (sized_of_code (ev_entry (up X₅) (key_party Y)) (dig_size _))
                ⟨code_inj, congrArg _⟩) ((budget_read Y hy.2.2.2 hn).via price (covers_made.spec lib _ _))))))))).test (p' := RevealOk κ y t D L) Iff.rfl
          have A : Ev lib v₃ t asCode .snd 1 := ev_snd rfl
          exact (ac_test test).then (fun _ w₄ ⟨_, o₁, _, o₂, o₃, o₄, _⟩ => by
            rw [lift_muOf, LawfulMonad.bind_assoc]
            exact (ac_callH P (rd (r := sized (W + 2 ^ 14)) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 ⟨rfl, pk⟩)).then (fun tr w₅ htr => by
              rw [LawfulMonad.bind_assoc]
              exact (ac_callH P (ev_append (take64 (ev_snd htr)) (ev_left (ev_left (up X₇) w₄) w₅))).then (fun out w₆ hout => by
                rw [LawfulMonad.pure_bind]
                let ct : Request F.G := ⟨y.kid, take 64 out, salt, D, L, sum⟩
                have up' {α : Type} {y : α} {r c m} (p : Ev lib v₃ y r c m) := ev_left (ev_left (ev_left p w₄) w₅) w₆
                have mu := take64 (E := lib) (ev_snd (v := pair (pair v₃ w₄) w₅) hout)
                have lc : (code ct).size ≤ W + 1100 := by
                  have := dig_size y.kid; have := mu.bound
                  change (code (y.kid, take 64 out, salt, D, L, sum)).size ≤ _; simp only [size_two]; omega
                exact ac_let (r' := asCode) (x := ct) ((code_pair (key_kid (up' Y)) (code_pair (code_of_sized mu) (code_pair (up' (up X₃)) (code_pair (up' (up X₄))
                  (code_pair (up' (up X₅)) (up' (up X₆))))))).as fun _ q => q) fun w₇ hc => by
                    obtain rfl : w₇ = code ct := hc
                    have up₇ {α : Type} {y : α} {r c m} (p : Ev lib v₃ y r c m) := ev_left (up' p) (code ct)
                    exact (ac_part (T := fun r z => sized 400 r.1 z.fst ∧ ∀ m', Grown s m' → (r.1.isSome → m'.Bound ct y.i) → S (n + 1) m' r.2 z.snd) (code_pair (code_of_sized (up₇ (up T))) (code_pair (up₇ Y) (code_pair (up₇ A) (ev_snd rfl)))) (up₇ (up M)) fun _ _ p p' st x hs => p ▸
                      P.reveal n s _ τ y t ct st x hn p' hs (by omega) (key_size hy (by omega)) hy.2.2.2 ht (by unfold big; omega) (by simp [ct, take]) o₂ rfl).then'
                      (fun sd st z q => ⟨(opt_code q.1).1, Nilas.ex_pure (by
                        have up₈ {α : Type} {y : α} {r c m} (p : Ev lib v₃ y r c m) := ev_left (up₇ p) z.fst.snd
                        have C : Ev lib (pair (pair (pair (pair (pair v₃ w₄) w₅) w₆) (code ct)) z.fst.snd) ct asCode (.comp .snd .fst) 3 := rd _ _ rfl
                        have key := budget_write hy (up₈ Y) ((budget_read (up₈ Y) hy.2.2.2 hn).via (up₈ price) (spend_made.spec lib _ _)) le_rfl
                          fun l => (Nat.sub_le ..).trans (hy.2.2.2.2.2.2.2 l)
                        have tok := (set_bound (up₈ A) (code_some C)).tag (y := some ({ t with bound := some ct } : Token F.G))
                            (r' := maybe fun a u => sized (big W) a u ∧ ∀ ct ∈ a.bound, ct.mu.length = 64) 1 fun _ q => ⟨rfl, ⟨q, by
                              have := dig_size t.cm; have := cover_size t.sw
                              change Val.size _ ≤ _; rw [show _ = _ from q]; change (code t.key).size + ((code t.cm).size + ((code t.sw).size + (2 + (code ct).size + 1) + 1) + 1) + 1 ≤ 2 * W + 2 ^ 19
                              rw [o₃]; omega⟩, fun x e => by obtain rfl := Option.some.inj e; simp [ct, take]⟩
                        have entry := code_pair (key_party (up₈ Y)) (code_pair (key_vouch (up₈ Y) (up₈ (rd (x := o.1) (r := asCode) (.comp .fst (.comp .snd .fst)) 5 rfl)))
                          (code_pair (code_of_sized (up₈ (up X₇))) C))
                        have last := entry.via ((put_key (up₈ (up M)) (up₈ (up K)) key).keep fun w q => put_token (ev_snd q) (ev_left (up₈ (up T)) w) (ev_left tok w))
                          (k := 2 ^ 21 + 280 * (4 * W + 2 ^ 16)) fun _ _ p p' => p ▸ (revealed_made F).spec W n _ _ _ _ _ _ _ hn p' (by
                            have := size_party y.i; have := vouch_size hy pk; simp only [size_two]; omega) o₁ o₂ hy.2.2.2.2.1
                        exact ends_yes (s := s.afterReveal κ τ y o.1 t msg ct) (ev_snd (opt_code q.1).2) (by decide) (last.as fun _ p => p.unread _ _ _)
                          (q.2 _ ⟨List.suffix_refl _, List.suffix_cons _ _⟩ fun _ => ⟨_, _, List.mem_cons_self⟩))⟩)
                      fun st z q => ⟨opt_code q.1, ends_no (mem_up (up₇ (up M)) (Nat.le_succ n)) (q.2 s Grown.rfl nofun)⟩)
                (stay P (ev_left (ev_left (up M) w₄) w₅))) (stay P (ev_left (up M) w₄))) (stay P (up M)))
          (stay P (ev_left (ev_left M w₁) w₂))) (stay P (ev_left M w₁))) (stay P M)
    exact one.le (le_trans (by unfold big at *; simp only [sz]; omega) (late_fee ..))
  · exact Sized.out.trans (by unfold Codes.light; simp only [sz]; omega)
end Cost.Flurry
