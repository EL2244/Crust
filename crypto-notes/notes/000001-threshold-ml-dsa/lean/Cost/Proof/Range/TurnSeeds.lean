import Cost.Proof.Range.TurnChart
/-! # A request for seeds, as the forger for lists plays it -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open RangeKeys.Lists (playTurn forward meet ownCode mine send keep tell shift movedDeal movedPlan firstWith Got filledShares flush onHold)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf ev_ff)
open Seeds (wts through_wts)
variable {β' : Type} {v : Val} {c c' : Code} {m m' n : ℕ} {E : Library}

/-! ## Values that may be missing -/
abbrev Strand := Fin 17 → Fq
/-- The code of a value, or nothing for the value 0. -/
def orZero : Rep Strand := fun x w => w = code x ∨ x = 0 ∧ w = num 0
theorem strand_made : Made 120 fun c => ∀ E (x : Strand) w, orZero x w → Ev E w x (nums 17) c 1600 :=
  ⟨.ite .id (loadNums 17 17 le_rfl (by decide)).code (.num 0), fun E x w h => (Ev.branch (p := w ≠ num 0) (t := ()) (rt := fun _ u => u = w) (m' := 1570) (rd .id 1 rfl)
    (fun _ e => by rw [e, not_not]) (fun e => by obtain rfl := h.resolve_right fun u => e u.2; exact (loadNums 17 17 le_rfl (by decide)).spec E x) fun e => rd (.num 0) 1 (by
      rcases h with h | h
      exacts [absurd (h.symm.trans (not_not.1 e)) (by rw [code_listed, List.ofFn_succ]; exact nofun), h.1 ▸ nums_zero 17])).le (by decide), Sized.out.trans (by decide +kernel)⟩
/-- On (the code of a reply, the code of a place): the lines at this place. -/
theorem row_made (N Λ : ℕ) (hN : N ≤ 128) (hΛ : Λ ≤ 8192) (d : Code) (hd : d.size ≤ 1) : Made 200 fun c => ∀ (β' : Type) [Data β'] [Zero β'] (π : β' → Fin Λ → Strand), π 0 = 0 →
    (∀ x, run lib d (code x) = pure (code (π x), 1)) → ∀ (o : Option (Fin N → β')) (i : Fin N), Ev lib (pair (code o) (code i)) (π (o.getD 0 i)) (table orZero) c (Λ * 100 + 2000) := by
  have : Sized d 1 := ⟨hd⟩
  have := sized_num hΛ
  apply Exists.intro
  refine ⟨fun β' _ _ π h₀ h o i => ?_, ?_⟩
  · exact (Ev.caseOption (fun o : Option (Fin N → β') => π (o.getD 0 i)) (Nilas.Core.code_maybe (rd (x := o) .fst 1 rfl))
      (rd (.num 0) 1 fun b => .inr ⟨congrFun h₀ b, get_zero _⟩) fun z => (Seeds.ev_loaded hΛ ((ev_nth (f := z.a) hN (ev_snd z.ok)
        (rd (r := sized 8) (.comp .snd .fst) 3 ⟨rfl, size_nat (k := 7) (i.isLt.trans_le hN)⟩)).comp (r' := asCode) (e' := π (z.a i)) fun _ u => ⟨_, 1, u ▸ h _, rfl, le_rfl⟩)).as
          fun _ u b => .inl (u b)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On (weights, the code of a seed with its coefficients). -/
theorem curve_made (f : ℕ) (hf : f ≤ 42) : Made 800 fun c => ∀ (a : Fq × (Fin f → Fq)) (x : Strand × (Fin f → Strand)) w, weighed f a w →
    Ev lib (pair w (code x)) (a.1 • x.1 + ∑ k, a.2 k • x.2 k) (sized 426) c 2100000 := by
  have := sized_num hf
  apply Exists.intro
  refine ⟨fun a x w h => ?_, ?_⟩
  · have one := evAfter (v := pair w (code x)) (c' := .comp .fst .snd) (k := 3) ((loadNums 17 17 le_rfl (by decide)).spec lib x.1) rfl
    have two := (rd (E := lib) (v := pair w (code x)) (.comp .snd .snd) 3 (listed_code (r := asCode) (fun _ => rfl) x.2)).load (hn := up_num hf) (r' := nums 17) fun z =>
      ev_code (ev_id z.ok) ((loadNums 17 17 le_rfl (by decide)).spec lib _)
    exact (sized_of_code (Seeds.ev_store_nums le_rfl (by decide) (((rd .fst 1 h).two (one.two two)).comp (m' := 17 * 116000 + 100) fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ =>
      e ▸ e' ▸ (lin_made 17 17 f le_rfl (by decide) hf).spec lib a _ _ _ _ _ p p' p'')) (opening_size _)).le (n := 2100000) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (weights, (a table of lines, a table of such tables), a lot). -/
theorem mix_made (f Λ : ℕ) (hf : f ≤ 42) (hΛ : Λ ≤ 8192) : Made 900 fun c => ∀ (a : Fq × (Fin f → Fq)) (x : Fin Λ → Strand) (u : Fin f → Fin Λ → Strand) (b : Fin Λ) w t t', weighed f a w →
    table orZero x t → table (table orZero) u t' → Ev lib (pair w (pair (pair t t') (code b))) (a.1 • x b + ∑ k, a.2 k • u k b) (sized 426) c 2100000 := by
  have := sized_num hf
  apply Exists.intro
  refine ⟨fun a x u b w t t' h p p' => ?_, ?_⟩
  · let v := pair w (pair (pair t t') (code b))
    have sb : sized 14 b (code b) := ⟨rfl, size_nat (k := 13) (b.isLt.trans_le hΛ)⟩
    have one := (ev_get (rd (E := lib) (v := v) (.comp .fst (.comp .fst .snd)) 5 p) (rd (.comp .snd .snd) 3 sb)).comp (strand_made.spec lib _)
    have two := ev_table (E := lib) (v := v) (f := fun k => u k b) hf fun k => (ev_get (ev_get (rd (.comp .snd (.comp .fst (.comp .snd .fst))) 7 p')
      (rd (r := sized 7) .snd 1 ⟨rfl, size_nat (k := 6) (by omega)⟩)) (rd (.comp .snd (.comp .snd .fst)) 5 sb)).comp (strand_made.spec lib _)
    exact (sized_of_code (Seeds.ev_store_nums le_rfl (by decide) (((rd .fst 1 h).two (one.two two)).comp (m' := 17 * 116000 + 100) fun _ ⟨_, _, e, q₁, _, _, e', q₂, q₃⟩ =>
      e ▸ e' ▸ (lin_made 17 17 f le_rfl (by decide) hf).spec lib a _ _ _ _ _ q₁ q₂ q₃)) (opening_size _)).le (n := 2100000) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The shares of seeds -/
variable {P : Pool} (κ : Fin P.G.U) (S : Finset (Party P.G))
abbrev Flags (P : Pool) := Option (Spot P → (Fin P.Λ → Strand) × (Fin P.k → Fq))
def seedOf (l j : Spot P) (d : Deal (P.at κ S).G) (o : Option (Spot P → Fin P.Λ → Strand)) (u : Flags P) (i : Spot P) (b : Fin P.Λ) : Low P Strand :=
  if i ∉ (P.list κ S).bad ∧ d.Spare i b then
    if (P.list κ S).Filled i then (Full.poly (G := P.H) · l) <$> keep (G := P.H) (X := P.Y) (.seed (κ, i, b))
    else pure ((shifts κ S j l).1 • o.getD 0 (moved κ S i) b + ∑ k, (shifts κ S j l).2 k • (u.getD 0 (P.E k)).1 b) else pure 0
def sharing (l j : Spot P) (d : Deal (P.at κ S).G) : Low P (Spot P → Fin P.Λ → Strand) := down (.seeds κ j) >>= fun o => each P.N (fun i => down (.points κ (moved κ S i))) >>= fun u =>
  each P.N fun i => each P.Λ fun b => seedOf κ S l j d o (u i) i b
theorem seeds_eq (a) (s : Full.State (P.at κ S).G) (n) (l : Spot P) : (playTurn (X := P.Y) (P.list κ S) P.E a κ s n (.seeds l) : Low P _) =
    (s.1.proc κ l).deal.elim (pure ((none, s), n)) fun d => (firstWith fun j => ¬ (P.list κ S).Filled j ∧ (s.1.proc κ j).deal = (s.1.proc κ l).deal).elim (pure ((none, s), n)) fun j =>
      if l ∉ (P.list κ S).bad ∧ s.1.HoldsDeal κ l d then (fun v => ((some v, s), n)) <$> sharing κ S l (moved κ S j) d else pure ((none, s), n) := by
  rw [playTurn]
  generalize firstWith (G := P.H) _ = x
  cases (s.1.proc κ l).deal <;> cases x <;> try rfl
  simp only [Option.elim, sharing, seedOf, _root_.map_bind, ← shift_eq]
  rfl
variable {κ S} [Sound P] {y : Rates} (P)
theorem lotsOf : P.Λ ≤ 8192 := (ranges (F := P.form)).2.2.2.1
/-- On (((the data, the deal, the two weights), the dealer, its kept lots, the two tables of lines), a lot). -/
theorem seedOf_made : Made 3000 fun c => ∀ (y : Rates) κ S a s n z (l j : Spot P) d o u i w w' t t₁ t₂ (b : Fin P.Λ), hub κ S y.W a s n z → weighed P.H.f (shifts κ S j l) w →
    weighed P.H.f (1, fun k => ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1)) w' → asSet (List.ofFn fun n : Fin P.ny => d.kept i n) t → table orZero (o.getD 0 (moved κ S i)) t₁ →
    table (table orZero) (fun k => (u.getD 0 (P.E k)).1) t₂ → Ex lib 0 (port P y) (pair (pair (pair z (pair (code d) (pair w w'))) (pair (code i) (pair t (pair t₁ t₂)))) (code b))
      (seedOf κ S l j d o u i b) (sized 426) c (y.β + 2120000) := by
  have hf := points (P := P); have hΛ := lotsOf P
  have : Sized (.num P.form.G.f) _ := sized_num hf
  apply Exists.intro
  refine ⟨fun y κ S a s n z l j d o u i w w' t t₁ t₂ b h p p' k r r' => ?_, ?_⟩
  · let v := pair (pair (pair z (pair (code d) (pair w w'))) (pair (code i) (pair t (pair t₁ t₂)))) (code b)
    have hi : Ev lib v i (sized 8) _ _ := rd (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, size_party (F := P.form) i⟩
    have hd : Ev lib v d asCode _ _ := rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl
    have hb : Ev lib v b (sized 14) _ _ := rd .snd 1 ⟨rfl, size_lot (F := P.form) b⟩
    have kept := (ev_not (evMem (h := rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 k) (h' := hb))).test (p' := ∀ n < P.ny, b ≠ d.kept i n) (by
      simp only [List.mem_ofFn, not_exists]
      exact ⟨fun u n hn e => u ⟨n, hn⟩ e.symm, fun u n e => u n n.isLt e.symm⟩)
    have test : Ev lib v (i ∉ (P.list κ S).bad ∧ d.Spare i b) (sized 2) _ _ :=
      ev_and (ev_not (ev_bad' (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 h.2.2.1) hi)) (ev_and (ev_counted hd hi)
        (ev_and (ev_not (ev_same (p := b = d.key i) hb (ev_keyLot hd hi) ⟨code_inj, congrArg _⟩)) kept))
    have label : Ev lib v (κ, i, b) asCode _ _ := code_pair (rd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 h.2.2.2.2)
      (code_pair (code_of_sized hi) (code_of_sized hb))
    have coin : Ex lib 0 (port P y) v (keep (G := P.H) (X := P.Y) (.seed (κ, i, b))) asCode _ (y.β + 700) :=
      (Ex.from (code_pair (x := (1 : ℕ)) (rd (.num 1) 2 rfl) (code_pair (x := (3 : ℕ)) (rd (.num 3) 3 rfl) label)) fun _ e => by
        obtain rfl : _ = _ := e; exact ex_coin (.seed (κ, i, b)) trivial).mono (fun _ _ => id) (by
          have := size_label (F := P.form) (κ, i, b)
          have : (code (.seed (κ, i, b) : Kin P)).size ≤ 544 := show (pair (num 3) (code (κ, i, b))).size ≤ _ by simp only [Val.size, show Nat.size 3 = 2 by decide]; omega
          omega)
    exact (ex_if test (fun _ => ex_if (ev_filled (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 h.1) hi)
      (fun _ => Ex.mapBy coin fun x => (evAfter (c' := .pair (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) .snd) (k := 13)
        ((curve_made _ hf).spec _ x.a w' p') (by rw [show x.w = _ from x.ok]; rfl)).as fun _ e => by rw [one_smul] at e; exact e)
      fun _ => ex_pure (evAfter (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) (.pair (.comp .snd (.comp .snd (.comp .snd .fst))) .snd)) (k := 19)
        ((mix_made _ _ hf hΛ).spec _ _ _ b w t₁ t₂ p r r') rfl))
      fun _ => ex_pure (sized_of_code (zeros 17) (opening_size _))).mono (fun _ _ => id) (by rw [show Nat.size 17 = 5 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On ((the data, the deal, the two weights), (the reply on seeds, the reply on points), the dealer). -/
theorem rowOf_made : Made 4500 fun c => ∀ (y : Rates) κ S a s n z (l j : Spot P) d o (u : Flags P) (i : Spot P) w w', hub κ S y.W a s n z → weighed P.H.f (shifts κ S j l) w →
    weighed P.H.f (1, fun k => ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1)) w' → Ex lib 0 (port P y) (pair (pair z (pair (code d) (pair w w'))) (pair (pair (code o) (code u)) (code i)))
      (each P.Λ fun b => seedOf κ S l j d o u i b) (sized (P.Λ * (426 + 1) + 1)) c (P.Λ * y.β + (P.Λ * 2130000 + 3200000)) := by
  have hf := points (P := P); have hΛ := lotsOf P; have hN := places (P := P)
  have := sized_num hf; have := sized_num hΛ
  have s : P.Λ.size ≤ 14 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun y κ S a s n z l j d o u i w w' h p p' => ?_, ?_⟩
  · let x := pair z (pair (code d) (pair w w')); let v := pair x (pair (pair (code o) (code u)) (code i))
    have hi : Ev lib v i (sized 8) _ _ := rd (.comp .snd .snd) 3 ⟨rfl, size_party (F := P.form) i⟩
    have kept := evAfter (v := v) (c' := .pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd)) (k := 9) ((Seeds.kept_made P.inner).spec lib ⟨d.counted, d.cm, d.key, d.kept⟩ i) rfl
    have row := (rd (E := lib) (v := v) (x := o) (r := asCode) (.comp .fst (.comp .fst .snd)) 5 rfl).via (code_of_sized (ev_moved (rd (.comp .fst (.comp .fst .fst)) 5 h.1) hi))
      fun _ _ e e' => e ▸ e' ▸ (row_made P.N P.Λ hN hΛ .id le_rfl).spec _ id rfl (fun _ => rfl) o (moved κ S i)
    have rows := ev_table (E := lib) (v := v) (f := fun k : Fin P.H.f => (u.getD 0 (P.E k)).1) hf fun k =>
      evAfter (c' := .pair (.comp .snd (.comp .fst (.comp .snd .fst))) .snd) (k := 9) ((row_made P.N P.Λ hN hΛ .fst le_rfl).spec _ Prod.fst rfl (fun _ => rfl) u (P.E k)) rfl
    refine (Ex.from ((rd (x := ()) (r := fun _ t => t = x) .fst 1 rfl).two ((code_of_sized hi).two (kept.two (row.two rows))))
      fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, t, _, e₃, p₃, t₁, t₂, e₄, p₄, p₅⟩ => by
        subst e₁ e₂ e₃ e₄ p₁ p₂
        exact ex_coded le_rfl fun b => (seedOf_made P).spec y κ S a s n z l j d o u i w w' t t₁ t₂ b h p p' p₃ p₄ p₅).mono (fun _ _ => id) (by
      have := Nat.mul_le_mul_left P.Λ (show 2120000 + 11 * P.Λ.size + 75 ≤ 2121000 by omega)
      rw [show Nat.size 42 = 6 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On ((the data, the deal, the two weights), the place below). -/
theorem sharing_made : Made 5000 fun c => ∀ (y : Rates) κ S a s n z (l j : Spot P) d w w', hub κ S y.W a s n z → weighed P.H.f (shifts κ S j l) w →
    weighed P.H.f (1, fun k => ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1)) w' → Ex lib 0 (port P y) (pair (pair z (pair (code d) (pair w w'))) (code j))
      (sharing κ S l j d) (sized (P.N * (P.Λ * (426 + 1) + 1 + 1) + 1)) c (P.N * P.Λ * (y.β + 2 ^ 23) + 2 ^ 29 + (P.N + 1) * y.move + y.f' + y.f'') := by
  have hN := places (P := P)
  have := sized_num hN
  have s : P.N.size ≤ 8 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun y κ S a s n z l j d w w' h p p' => ?_, ?_⟩
  · let x := pair z (pair (code d) (pair w w')); let v := pair x (code j)
    have sz (i : Spot P) : (code (κ, i)).size ≤ 523 := size_pair (F := P.form) κ i
    have one : Ev lib v (.seeds κ j : Down P) (sized (y.W + 2 ^ 23)) _ _ := sized_of_code ((code_pair (x := (3 : ℕ)) (rd (.num 3) 3 rfl) (code_pair (x := (2 : ℕ)) (rd (.num 2) 3 rfl)
      (code_pair (rd (x := κ) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 h.2.2.2.2) (code_pair (rd (x := j) .snd 1 rfl)
        (rd (x := (Ask.spares : Ask P.inner.G)) (.pair (.num 4) (.num 0)) 6 rfl))))).as fun _ e => e)
      (show (pair (num 3) (pair (num 2) (pair (code κ) (pair (code j) (pair (num 4) (num 0)))))).size ≤ _ by
        have := size_session (F := P.form) κ; have := size_party (F := P.form) j
        simp only [Val.size, Nat.size_zero, show Nat.size 2 = 2 by decide, show Nat.size 3 = 2 by decide, show Nat.size 4 = 3 by decide]; omega)
    have two (t : Val) (i : Spot P) : Ex lib 0 (port P y) (pair (pair v t) (code i)) (down (.points κ (moved κ S i))) (asCode (α := Flags P)) _ (y.move + 50) :=
      (ex_send (x := .points κ (moved κ S i)) Bool.false_ne_true trivial nofun (sized_of_code ((code_pair (x := (2 : ℕ)) (rd (.num 2) 3 rfl)
        (code_pair (rd (x := κ) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 h.2.2.2.2)
          (code_of_sized (ev_moved (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 h.1) (rd (r := sized 8) .snd 1 ⟨rfl, size_party (F := P.form) i⟩))))).as fun _ e => e)
        (show (pair (num 2) (code (κ, moved κ S i))).size ≤ _ by have := sz (moved κ S i); simp only [Val.size, show Nat.size 2 = 2 by decide]; omega))).mono (fun _ _ e => e.1.1)
          (by simp only [heavy, Seeds.isSeeds, Bool.false_eq_true, if_false]; omega)
    refine (ex_then ((ex_send (x := .seeds κ j) Bool.false_ne_true trivial nofun one).mono (r₁ := asCode (α := Option (Spot P → Fin P.Λ → Strand))) (fun _ _ e => e.1.1) le_rfl) fun o =>
      ex_then (Ex.each (s := fun _ => asCode (α := Flags P)) (hk := up_num (le_refl P.N)) (h := fun ⟨i, _, ok⟩ => by obtain ⟨rfl, -⟩ := ok; exact two o.w i)) fun u =>
        ex_coded (φ := P.Λ * y.β + P.Λ * 2130000) (a := 3200100) le_rfl fun i => (Ex.from ((rd (x := ()) (r := fun _ t => t = pair x (code o.a))
          (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.comp .snd (.comp .fst .fst))) 13 (by rw [← show o.w = code o.a from o.ok])).two ((ev_get (rd (.comp .snd .fst) 3 u.ok)
            (rd (r := sized 8) .snd 1 ⟨rfl, size_party (F := P.form) i⟩)).two (rd (x := i) (r := asCode) .snd 1 rfl))) fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, p₃⟩ => by
              subst e₁ e₂ p₁ p₂ p₃
              exact ((rowOf_made P).spec y κ S a s n z l j d o.a (u.a i) i w w' h p p').after (c' := .pair (.comp .fst .fst) (.pair (.pair (.comp .snd .fst) (.comp .fst .snd)) (.comp .snd .snd)))
                (k := 15) rfl).mono (fun _ _ => id) (by omega)).mono (fun _ _ => id) ?_
    have := Nat.mul_le_mul hN (show 3200100 + 11 * P.N.size + 75 ≤ 3200300 by omega)
    have := Nat.mul_le_mul hN (show 50 + 4 * P.N.size + 28 ≤ 110 by omega)
    have e₁ : P.N * (y.move + 50 + 4 * P.N.size + 28) = P.N * y.move + P.N * (50 + 4 * P.N.size + 28) := by ring
    have e₂ : P.N * (P.Λ * y.β + P.Λ * 2130000) = P.N * P.Λ * y.β + P.N * P.Λ * 2130000 := by ring
    simp only [heavy, Seeds.isSeeds, if_true, e₁, e₂, Nat.mul_add (P.N * P.Λ), Nat.add_mul P.N 1]; omega
  · exact Sized.out.trans (by decide +kernel)
variable {P} in
abbrev sown (κ : Fin P.G.U) (S : Finset (Party P.G)) (s : Full.State (P.at κ S).G) (n : RangeKeys.Lists.Notes P.H) :
    Rep ((Option (Spot P → Fin P.Λ → Strand) × Full.State (P.at κ S).G) × RangeKeys.Lists.Notes P.H) := fun r w => sized (wide P.form) r.1.1 w ∧ r.1.2 = s ∧ r.2 = n
variable {P} in
theorem no_seeds {s n} : Ex lib 0 (port P y) v (pure ((none, s), n)) (sown κ S s n) (.num 0) 1 :=
  ex_pure (rd _ _ ⟨⟨rfl, le_trans (show 1 ≤ _ by decide) (wide_large (F := P.form))⟩, rfl, rfl⟩)
variable {P} in
theorem ev_named {W a s n z} {l : Spot P} (h : hub κ S W a s n z) : Ev lib (pair z (code l)) (κ, l) (sized 523) (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) .snd) 11 :=
  sized_of_code (code_pair (rd (x := κ) _ 9 h.2.2.2.2) (rd (x := l) .snd 1 rfl)) (size_pair (F := P.form) κ l)
/-- On (((the data, the party), its deal), the first place that holds it). -/
theorem held_made : Made 12000 fun c => ∀ (y : Rates) κ S a (s : Full.State (P.at κ S).G) n z (l j : Spot P) d, Tidy d → hub κ S y.W a s.1 n z →
    Ex lib 0 (port P y) (pair (pair (pair z (code l)) (code d)) (code j)) (if l ∉ (P.list κ S).bad ∧ s.1.HoldsDeal κ l d then
      (fun v => ((some v, s), n)) <$> sharing κ S l (moved κ S j) d else pure ((none, s), n)) (sown κ S s n) c
      (P.N * P.Λ * (y.β + 2 ^ 23) + 2 ^ 39 + 2 ^ 30 + (P.N + 1) * y.move + y.f' + y.f'') := by
  have : Sized (shiftCode P).code 500 := ⟨(shiftCode P).choose_spec.2⟩
  apply Exists.intro
  refine ⟨fun y κ S a s n z l j d td h => ?_, ?_⟩
  · let v := pair z (code l)
    let t := pair (pair v (code d)) (code j)
    have hl : Ev lib t l (sized 8) _ _ := rd (.comp .snd (.comp .fst .fst)) 5 ⟨rfl, size_party (F := P.form) l⟩
    have st : Ev lib t s.1 (full (P.at κ S) y.W) _ _ := rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 h.2.2.1
    have ch : Ev lib t () (chart κ S) _ _ := rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 h.1
    have holds := ((code_of_sized (ev_left (ev_left (ev_named h) (code d)) (code j))).two ((rd (x := d) (r := asCode) (.comp .snd .fst) 3 rfl).two st)).comp fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ =>
      e ▸ e' ▸ p ▸ p' ▸ (holdsDeal_made P.form).spec lib y.W s.1 _ κ l d p'' td
    have far := ev_moved ch (ev_snd (r := sized 8) ⟨rfl, size_party (F := P.form) j⟩)
    have w₁ := (ch.two ((code_of_sized far).two (code_of_sized hl))).comp (e' := shifts κ S (moved κ S j) l) (r' := weighed P.H.f) (c' := (shiftCode P).code) (m' := 2 ^ 18)
      fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => by subst e e' p' p''; exact (shiftCode P).spec κ S _ _ l p
    have nat : Ev lib t l.val (sized 8) _ _ := hl.as fun _ => id
    have w₂ : Ev lib t ((1 : Fq), fun k : Fin P.H.f => ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1)) (weighed P.H.f) _ _ := ev_both (rd (.num 1) 2 ⟨rfl, by decide +kernel⟩)
      ((inferInstance : Ev lib t ((l.val + 1 : ℕ) : Fq) (sized _) _ _).comp fun _ u => u.1 ▸ (powers_made (F := P.form)).spec lib _)
    have run : Ex lib 0 (port P y) t (sharing κ S l (moved κ S j) d) (sized (P.N * (P.Λ * (426 + 1) + 1 + 1) + 1)) _ _ := Ex.from
      (n' := P.N * P.Λ * (y.β + 2 ^ 23) + 2 ^ 29 + (P.N + 1) * y.move + y.f' + y.f'') (c' := (sharing_made P).code) (((rd (x := ()) (r := fun _ u => u = z) (.comp .fst (.comp .fst .fst)) 5 rfl).two
        ((rd (x := d) (r := asCode) (.comp .snd .fst) 3 rfl).two (w₁.two w₂))).two (code_of_sized far)) fun _ ⟨_, _, e, ⟨_, _, e₁, p₁, _, _, e₂, p₂, w, w', e₃, p₃, p₄⟩, p₅⟩ => by
          subst e e₁ e₂ e₃ p₂ p₅
          rw [p₁]; exact (sharing_made P).spec y κ S a s.1 n z l _ d w w' h p₃ p₄
    exact (ex_if (ev_and (ev_not (ev_bad' st hl)) holds) (fun _ => Ex.mapBy run fun x => (codeSome (h := ev_snd x.ok)).as (r' := sown κ S s n) fun _ u => ⟨sized_le (by
          have := Nat.mul_le_mul_left P.N (show P.Λ * (426 + 1) + 1 + 1 ≤ (P.Λ + 2) * 2 ^ 18 by omega)
          change _ ≤ (P.N + 1) * (P.Λ + 2) * 2 ^ 18; rw [Nat.mul_assoc, Nat.add_mul P.N 1]; omega) u, rfl, rfl⟩) fun _ => no_seeds).mono (fun _ _ => id) (by rw [show wd q = 24 by decide +kernel]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem seedsCode : SeedsCode P := by
  have : Sized (firstCode P).code 1000 := ⟨(firstCode P).choose_spec.2⟩
  apply Exists.intro
  refine ⟨fun y κ S a s n z l h => ?_, ?_⟩
  · have deal : Ev lib (pair z (code l)) (s.1.proc κ l).deal (maybe fun d w => w = code d ∧ Tidy d) _ _ :=
      (ev_deal (ev_proc (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 h.2.2.1) (ev_named h))).as fun _ u => u.1 ▸ maybe_code u.2
    have first := (firstCode P).spec κ S y.W a s.1 n z l h
    have inner (d : Deal (P.at κ S).G) (td : Tidy d) := ex_opt (fun o : Option (Spot P) => o.elim (pure ((none, s), n)) fun j => if l ∉ (P.list κ S).bad ∧ s.1.HoldsDeal κ l d then
      (fun v => ((some v, s), n)) <$> sharing κ S l (moved κ S j) d else pure ((none, s), n)) (ev_left first (code d)) (fun _ => no_seeds) fun ⟨j, _, ok⟩ _ => by
        obtain ⟨rfl, -⟩ := ok
        exact (held_made P).spec y κ S a s n z l j d td h
    rw [seeds_eq]
    exact (ex_opt (fun o => o.elim _ _) deal (fun _ => no_seeds) fun ⟨d, _, ok⟩ _ => by obtain ⟨rfl, td⟩ := ok; exact inner d td).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range.Lists
