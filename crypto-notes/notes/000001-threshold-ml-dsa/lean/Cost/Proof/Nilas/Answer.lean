import Cost.Proof.Nilas.Finish
/-! # Nilas on the machine: Answer -/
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
open Cost.Short (ev_up ev_sf ev_ff ev_both ev_at ev_fst)
open ShortLived (dec steered charge worst column)
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Code} {b k m m' n g L : ℕ}

theorem ex_keep {x : α} {p : Prog Q R β} {r : Rep α} {r' : Rep β} (h : Ev E v x r c m) (h' : ∀ u, r x u → Ex E 0 J (pair v u) p r' c' m') :
    Ex E 0 J v p r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  (Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v () (fun _ u => u = v) .id 1).two h) fun _ ⟨_, u, e, e', t⟩ => e ▸ e' ▸ h' u t).mono (fun _ _ => id) (by omega)
/-- The high part of the steered sum. On (world, sum). -/
theorem steered_made (hb : b ≤ 16) {R : ℤ} (hR : |R| < 2 ^ 18) : Made 6400 fun c => ∀ E a (x : Pad b) u w, world a u → pad b x w →
    Ev E (pair u w) (steered R a.2 (dec x)) w1vec c 436000000 := by
  have : Sized (.num (2 ^ b)) 18 := ⟨Short.power_fits hb⟩
  have hR' : (code R).size ≤ 22 := code_int (b := 18) (by have := Int.natCast_natAbs R; omega)
  have : Sized (quote (code R)) 22 := ⟨(size_quote _).trans_le hR'⟩
  apply Exists.intro
  refine ⟨fun E a x u w p p' => ?_, ?_⟩
  · have N := ev_num (E := E) (v := pair u w) (2 ^ b) 18 (Short.power_fits hb)
    have o : Ev E (pair u w) (fun _ : Fin (6 * 256) => 0) (table (sized 18)) (.num 0) 1 :=
      ⟨_, _, rfl, fun _ => ⟨get_zero _, by rw [get_zero]; decide⟩, le_rfl⟩
    have y : Ev E (pair u w) (fun i => (x i).val) (table (sized 18)) .snd 1 := ⟨_, _, rfl, fun i => ⟨(p' i).1, (p' i).2.trans (wd_pad hb)⟩, le_rfl⟩
    have e : dec x = Short.decNat (2 ^ b) (fun _ => 0) fun i => (x i).val := funext fun i => by
      rw [ShortLived.dec, Short.decNat, asIs, zero_add, Nat.mod_eq_of_lt (ZMod.val_lt _), pow_succ']; rfl
    have d := (ev_both N (ev_both o y)).comp (Short.decNat_made.spec E _ _ _)
    have col := (⟨_, _, rfl, p.2, le_rfl⟩ : Ev E (pair u w) a.2 mat (.comp .snd .fst) 3).comp (Short.column_made.spec E _)
    have r : Ev E (pair u w) R (sized 22) (quote (code R)) 22 := ⟨_, _, run_quote _ _ _, ⟨rfl, hR'⟩, hR'⟩
    rw [steered, Short.pick_eq, e]
    exact ((ev_both r (ev_both col d)).comp (Short.steer_made.spec E _ _ _)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- The test of the ledger. On (ledger, (open Reveals, charges)). -/
theorem allows_made (B : ℕ) (hB : B ≤ 2 ^ 20) : Made 400 fun c => ∀ E (l d : Fin 128 → ℕ) (k : ℕ) w,
    both (table (sized 54)) (both (sized 15) Short.dues) (l, k, d) w → Ev E w (∀ j, l j + worst * k + d j ≤ B * 2 ^ 32) (sized 2) c 400000 := by
  have s : (B * 2 ^ 32).size + 1 ≤ 54 := Nat.succ_le_succ (Nat.size_le.2 (by omega))
  have : Sized (.num (B * 2 ^ 32)) 54 := ⟨s⟩
  apply Exists.intro
  refine ⟨fun E l d k w p => ?_, ?_⟩
  · have : Var w l _ .fst 1 := ⟨fun _ => ⟨_, _, rfl, p.1, le_rfl⟩⟩
    have : Var w k _ (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p.2.1, le_rfl⟩⟩
    have : Var w d (table (sized 45)) (.comp .snd .snd) 3 :=
      ⟨fun _ => ⟨_, _, rfl, fun j => sized_le (by decide +kernel) (upto_sized (p.2.2 j)), le_rfl⟩⟩
    have (u : Val) : Ev E u (lit (B * 2 ^ 32)) (sized 54) (.num (B * 2 ^ 32)) 54 := ev_num _ 54 s
    exact (Ev.want (e := ∀ j, l j + lit worst * k + d j ≤ lit (B * 2 ^ 32)) (r := sized 2)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem charged_made : Made 200 fun c => ∀ E (l d : Fin 128 → ℕ) u w, table (sized 54) l u → Short.dues d w →
    Ev E (pair u w) (fun j => l j + d j) asCode c 100000 :=
  ⟨_, fun E l d u w p p' => by
    have : Has _ l u := ⟨p⟩
    have : Has (table (sized 45)) d w := ⟨fun j => sized_le (by decide +kernel) (upto_sized (p' j))⟩
    exact (Ev.store (inferInstance : Ev E (pair u w) (fun j => asIs (l j + d j)) (table (sized _)) _ _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The response. On ((rotations, nonce), (challenge, (rotations, share))) and the place. -/
theorem response_made : Made 3500 fun c => ∀ E (g g' : Fin 128 → ZMod 512) (y s : Pair) (x : Fin 256 → ℤ) (i : ℕ) u w,
    both (both (sized 1600) (little 24)) (both ball (both (sized 1600) (little 24))) ((g, y), x, g', s) u → sized 9 i w →
    Ev E (pair u w) (rot (turn g i) y.1 + scale x (rot (turn g' i) s.1)) (sized 60000) c 720000000 :=
  ⟨_, fun E g g' y s x i u w p p' => by
    have : Has _ i w := ⟨p'⟩
    have j : Ev E (pair u w) (Fin.ofNat 128 i) (sized _) _ _ := Ev.wantCode
    have half {t : Pair} {c m} (h : Ev E (pair u w) t (little 24) c m) : Ev E (pair u w) t.1 (ints 5 24) (.comp .fst (.comp loadPair.code c)) (m + 300000 + 1 + 1 + 1) :=
      (h.comp fun _ e => e.1 ▸ loadPair.spec E 24 t e.2).comp fun _ e => ⟨_, 1, rfl, e.1, le_rfl⟩
    have a := (ev_at (turns_of (⟨_, _, rfl, p.1.1, le_rfl⟩ : Ev E (pair u w) g _ (.comp .fst (.comp .fst .fst)) 5)) j).via
      (half (⟨_, _, rfl, p.1.2, le_rfl⟩ : Ev E (pair u w) y _ (.comp .snd (.comp .fst .fst)) 5)) (rotInt.spec E _ _)
    have b := (ev_at (turns_of (⟨_, _, rfl, p.2.2.1, le_rfl⟩ : Ev E (pair u w) g' _ (.comp .fst (.comp .snd (.comp .snd .fst))) 7)) j).via
      (half (⟨_, _, rfl, p.2.2.2, le_rfl⟩ : Ev E (pair u w) s _ (.comp .snd (.comp .snd (.comp .snd .fst))) 7)) (rotInt.spec E _ _)
    have d := (⟨_, _, rfl, p.2.1, le_rfl⟩ : Ev E (pair u w) x _ (.comp .fst (.comp .snd .fst)) 5).via b (scaleInt5.spec _ _ E _ _)
    have e : Ev E (pair u w) (rot (g (Fin.ofNat 128 i)) y.1 + scale x (rot (g' (Fin.ofNat 128 i)) s.1)) (table (sized _)) _ _ := inferInstance
    have ⟨_, _, _, t, _⟩ := e.out
    exact (sized_of_code e.store ((size_fn fun i => (t i).1 ▸ (t i).2).trans (by decide +kernel))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
variable {P : Params}
theorem Good.use {r : Party P L} (h : Good r) {e : Nonce P.b} (he : r.nonces n = some e) :
    Good { r with nonces := update r.nonces n none, spent := e :: r.spent } := { h with
  tidy := fun k hk => by by_cases u : k = n <;> simp [u, h.tidy k hk]
  spent := by
    have hn : n < r.made := not_le.1 fun u => by rw [h.tidy _ u] at he; cases he
    have : #{k ∈ range r.made | (update r.nonces n none k).isSome} < #{k ∈ range r.made | (r.nonces k).isSome} :=
      card_lt_card ⟨fun k hk => by by_cases u : k = n <;> simp_all, fun s => by simpa using s (x := n) (by simp [hn, he])⟩
    have := h.spent
    change r.spent.length + 1 + #{k ∈ range r.made | (update r.nonces n none k).isSome} ≤ r.made; omega
  nonces := fun k x hx => by
    by_cases u : k = n
    · simp [u] at hx
    · exact h.nonces k x (by simpa [u] using hx)
  used := fun x hx => (List.mem_cons.1 hx).elim (· ▸ h.nonces n e he) (h.used x) }
variable (P) [Ok P]
def used (n : ℕ) (r : Party P L) (e : Nonce P.b) : Party P L := { r with nonces := update r.nonces n none, spent := e :: r.spent }
def answering (a : Rho × Mat) (n : ℕ) (ops : List Seed) (r : Party P L) (o : Opened) (e : Nonce P.b) (β : Binding P.b) :
    _root_.Nilas.Code (stock L).PK P.b (Result (stock L).PK P.b (Vec 5 ℤ)) :=
  if ops.length ≠ P.T then pure (.error .malformed, r)
  else if ¬ r.answered < r.count then pure (.error .ownCommitment, r) else
    ((o.S.zip ops).mapM fun x => G (.nonce o.kid x.1 x.2)) >>= fun got => if got.map (·.1) ≠ β.ds then pure (.error .opening, used P n r e) else
      challengeOf hashH β.mu (steered P.R a.2 (dec (β.sum - turned β.g (got.map (·.2))))) >>= fun x =>
        if ¬ ∀ j, r.ledger j + worst * (r.count - r.answered - 1) + charge x.2 j ≤ P.B * 2 ^ 32 then pure (.error .budget, used P n r e)
        else pure (.ok (rot (turn β.g (o.S.idxOf r.i)) e.y.1 + scale x.2 (rot (turn o.r (o.S.idxOf r.i)) r.s.1)),
          { used P n r e with ledger := fun j => r.ledger j + charge x.2 j, answered := r.answered + 1 })
omit [Ok P] in
theorem answer_eq (a n ops) (r : Party P L) : _root_.Nilas.answer P a n ops r = r.opened.elim (pure (.error .ownCommitment, r)) fun o =>
    (r.nonces n).elim (pure (.error .ownCommitment, r)) fun e => e.bound.elim (pure (.error .ownCommitment, r)) (answering P a n ops r o e) := by
  unfold _root_.Nilas.answer; split
  next o y op cm β h1 h2 => conv_rhs => rw [h1, h2]
                            rfl
  next h =>
    cases h1 : r.opened <;> cases h2 : r.nonces n <;> try rfl
    rename_i o e; obtain ⟨y, op, cm, _ | β⟩ := e
    exacts [rfl, (h _ _ _ _ _ h1 h2).elim]
/-- On (the code of number and openings, (world, run)). -/
theorem answer_made : Made 40000 fun c => ∀ L g a (r : Party P L) n ops u w, world a u → party r w → let x := code (n, ops)
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair x (pair u w)) ((_root_.Nilas.answer P a n ops r).via onO) (both (sized (2 ^ 16)) party) c
      (stepFee g x.size) := by
  have hb := (Ok.b (P := P)).2
  apply Exists.intro
  refine ⟨fun L g a r n ops u w q p => ?_, ?_⟩
  · intro x
    have hT := Ok.T (P := P)
    have ex : x.size = (code n).size + (code ops).size + 1 := rfl
    let v := pair x (pair u w)
    have R : Var v r party (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p, le_rfl⟩⟩
    have aN : Var v n (sized x.size) (.comp .fst .fst) 3 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, by change (code n).size ≤ _; omega⟩, le_rfl⟩⟩
    have aO : Var v ops asCode (.comp .snd .fst) 3 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aW : Var v a world (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, q, le_rfl⟩⟩
    rw [answer_eq]
    refine Ex.mono (via_opt (inferInstance : Ev lib v r.opened _ _ _) (fun _ => via_pure (refuse inferInstance Ev.want)) fun o ho =>
      via_opt (ev_at (inferInstance : Ev lib _ r.nonces _ _ _) (Ev.want (r := sized x.size))) (fun _ => via_pure (refuse inferInstance Ev.want)) fun e he =>
      via_opt (inferInstance : Ev lib _ e.a.bound _ _ _) (fun _ => via_pure (refuse inferInstance Ev.want)) fun β hβ => by
      let v' := pair (pair (pair v o.w) e.w) β.w
      have R' : Ev lib v' r party _ _ := Ev.want
      have D : Ev lib v' ops asCode _ _ := Ev.want
      have s1 := ev_length (as_many D) (ev_T P) hT
      have good : Good (used P n r e.a) := p.2.2.use he
      unfold answering
      exact via_if (Ev.want (e := ¬ ops.length = P.T) (r := sized 2)) (fun _ => via_pure (refuse inferInstance R')) fun h1 =>
        via_if (Ev.want (r := sized 2)) (fun _ => via_pure (refuse inferInstance R')) fun h2 =>
        ex_keep (ev_set R' (code_op R') (code_opened R') (code_key R') (code_made R') (code_count R') (code_answered R') (code_ledger R')
          (code_cons (code_of_non (ev_sf e.ok)) (code_spent R')) (put_nonce (code_nonces R') (Ev.want (r := sized x.size)) code_none) good) fun r₁ hr₁ =>
        via_then (Ex.from (ev_both (inferInstance : Ev lib _ o.a.kid _ _ _) (ev_both (inferInstance : Ev lib _ o.a.S _ _ _)
          (seeds (ev_up D) ((not_not.1 h1).le.trans hT)))) fun z z' => (got_made 5 (by decide)).spec L _ _ g _ _ _ _ _ z z' fun y _ _ _ h =>
            ex_G (x := .nonce o.a.kid y.1 y.2) (k := 2 ^ 11) 5 h (by decide)) fun got => by
        let v₂ := pair (pair v' r₁) got.w
        have U : Ev lib v₂ (used P n r e.a) party _ _ := ev_sf hr₁
        have s2 := (ev_snd (E := lib) (v := pair v' r₁) got.ok).via (as_bound (inferInstance : Ev lib v₂ β.a.ds _ _ _) (β.ok.2.2.le.trans hT)
          fun d _ => dig_size d) (firsts_made.spec _ lib _ _)
        have s3 := (turns_of (inferInstance : Ev lib v₂ β.a.g _ _ _)).via ((ev_snd got.ok).comp (seconds_made.spec _ lib _))
          ((turnedMod _ (wd_pad' hb)).spec lib _ _)
        have s4 := (Ev.want (e := a) (r := world)).via ((pad_of (inferInstance : Ev lib v₂ β.a.sum _ _ _)).via s3 ((subMod _ (wd_pad' hb)).spec lib _ _))
          ((steered_made hb (Ok.R (P := P))).spec lib _ _)
        have s5 := Ex.from (ev_both (inferInstance : Ev lib v₂ β.a.mu _ _ _) s4) fun z z' =>
          (challenge_code.spec (points L hb g) _ _ z.fst z.snd rfl z'.1 z'.2).after (c' := .pair .fst .snd) (k := 3) rfl
        rw [← challenge_via] at s5; dsimp only at s5
        exact via_if (Ev.want (e := ¬ got.a.map (·.1) = β.a.ds) (r := sized 2)) (fun _ => via_pure (refuse inferInstance U)) fun _ =>
          via_then (x := challengeOf hashH β.a.mu (steered P.R a.2 (dec (β.a.sum - turned β.a.g (got.a.map (·.2)))))) (r := drawn) s5 fun y =>
          ex_keep ((Short.cos_made.spec lib _).via (ev_snd y.ok) fun s t s' t' => Short.charge_made.spec lib _ s t s' t'.1 t'.2) fun d hd => by
            let v₃ := pair (pair v₂ y.w) d
            have R₃ : Ev lib v₃ r party _ _ := Ev.want
            have U₃ : Ev lib v₃ (used P n r e.a) party _ _ := ev_up (ev_up U)
            have l := (inferInstance : Ev lib v₃ r.ledger _ _ _).load fun z => ev_id z.ok
            have t := (ev_both l (ev_both (Ev.wantCode (e := r.count - r.answered - 1)) (ev_snd hd))).comp ((allows_made P.B (Ok.B (P := P))).spec lib _ _ _)
            have z := (ev_both (ev_both (inferInstance : Ev lib v₃ β.a.g _ _ _) (inferInstance : Ev lib v₃ e.a.y _ _ _)) (ev_both (ev_sf y.ok.1)
              (ev_both (inferInstance : Ev lib v₃ o.a.r _ _ _) (inferInstance : Ev lib v₃ r.s _ _ _)))).via
              ((inferInstance : Ev lib v₃ o.a.S _ _ _).via (inferInstance : Ev lib v₃ r.i _ _ _) (place_made.spec lib _ _)) (response_made.spec lib _ _ _ _ _ _)
            exact via_if (Ev.want (r := sized 2)) (fun _ => via_pure (refuse inferInstance U₃)) fun h3 => via_pure (accept z
              (ev_set U₃ (code_op U₃) (code_opened U₃) (code_key U₃) (code_made U₃) (code_count U₃) (code_of_sized (Ev.wantCode (e := r.answered + 1)))
                (l.via (ev_snd hd) (charged_made.spec lib _ _)) (code_spent U₃) (code_nonces U₃) { good with
                  counts := ⟨good.counts.1, good.counts.2.1, not_not.1 h2⟩
                  ledger := fun j => le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) (not_not.1 h3 j) }))) (fun _ _ => id) ?_
    unfold stepFee; rw [points_g]
    have := toll_mono g (show 2 ^ 13 ≤ x.size + 2 ^ 19 by omega)
    generalize toll g (2 ^ 11) = a at *; generalize toll g (x.size + 2 ^ 19) = a' at *; generalize toll g (2 ^ 13) = a'' at *
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
