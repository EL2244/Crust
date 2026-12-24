import Cost.Proof.Nilas.Reveal
/-! # Nilas on the machine: Offer, Commit and Finish -/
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
open ShortLived (enc)
variable {α X : Type} {E : Library} {v w : Val} {c c' : Code} {b k m m' n g L : ℕ}

theorem little_of {s : Pair} (h : pairOf k s w) : Little k s := ⟨fun i => (h.1 i).1 ▸ (h.1 i).2, fun i => (h.2 i).1 ▸ (h.2 i).2⟩
theorem stored {s : Pair} (h : Ev E v s (pairOf k) c m) : Ev E v s asCode (.comp storePair.code c) (m + 400000 + 1) :=
  (h.comp (storePair.spec E k s)).as fun _ u => u.1
theorem six_of {t : Vec 6 Fq} (h : Ev E v t asCode c m) : Ev E v t (vec 6) (.comp loadSix.code c) (m + 160000 + 1) :=
  h.comp fun _ e => e ▸ loadSix.spec E t
theorem pad_of {t : Pad b} (h : Ev E v t asCode c m) : Ev E v t (pad b) (.comp loadPad.code c) (m + 160000 + 1) :=
  h.comp fun _ e => e ▸ loadPad.spec E b t
theorem code_fst [Data α] [Data X] {x : α × X} (h : Ev E v x asCode c m) : Ev E v x.1 asCode (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ e => ⟨code x.1, 1, e ▸ rfl, rfl, le_rfl⟩
theorem code_snd [Data α] [Data X] {x : α × X} (h : Ev E v x asCode c m) : Ev E v x.2 asCode (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ e => ⟨code x.2, 1, e ▸ rfl, rfl, le_rfl⟩
theorem code_zero : Ev E v (0 : ℕ) asCode (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem code_none [Data α] : Ev E v (none : Option α) asCode (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem zeros_made : Made 300 fun c => ∀ E v, Ev E v (fun _ : Fin 128 => 0) asCode c 300 :=
  have s : (code fun _ : Fin 128 => 0).size ≤ 300 := by decide +kernel
  ⟨_, fun E v => ⟨_, _, run_quote E v _, rfl, s⟩, (size_quote _).trans_le s⟩
theorem wd_pad' (hb : b ≤ 16) : wd (2 ^ b) ≤ 25 := (wd_pad hb).trans (by decide)
/-- The image of a short pair, from the world and the pair. -/
theorem ev_image {a : Rho × Mat} {s : Pair} (h : Ev E v a world c m) (h' : Ev E v s (pairOf 24) c' m') :
    Ev E v (Common.image a.2 s) (vec 6) (.comp (Short.image_wide 24).code (.pair (.comp .snd c) c')) (m + m' + 310700000) :=
  ((h.comp fun u p => (⟨_, _, rfl, p.2, le_rfl⟩ : Ev E u a.2 mat .snd 1)).via h' ((Short.image_wide 24).spec E _ _)).le (by omega)
/-- The body of a nonce's commitment, from the image and the code of the pad. -/
theorem body_made (hb : b ≤ 16) : Made 1200 fun c => ∀ E (t : Vec 6 Fq) (x : Pad b) u, vec 6 t u →
    Ev E (pair u (code x)) (enc b t + x) asCode c 8000000 :=
  ⟨_, fun E t x u p => (((pad_of (code_of_sized ((ev_fst p).store.comp fun _ e => e ▸ (Short.enc_made hb).spec E t))).via (pad_of (ev_snd rfl))
    ((addMod _ (wd_pad' hb)).spec E _ _)).store).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (P : Params) [Ok P]
/-- On (the code of party, committee and place, ((share, opening), world)). -/
theorem offer_made : Made 7000 fun c => ∀ L g a p (C : Committee (stock L).PK) i s op y z u, p < 2 ^ 32 → C.Ok ∧ C.t = P.T → 1 ≤ i ∧ i ≤ 128 →
    pairOf 24 s y → sized 386 op z → world a u → let x := code (p, C, i)
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair x (pair (pair y z) u)) ((offer P a p C i s op).via onO) (both party (sized 40000)) c
      (stepFee g x.size) := by
  apply Exists.intro
  refine ⟨fun L g a p C i s op y z u hp hC hi q₁ q₂ q₃ => ?_, ?_⟩
  · intro x
    have ex : x.size = (code p).size + ((code C).size + (code i).size + 1) + 1 := rfl
    let v := pair x (pair (pair y z) u)
    have aP : Var v p asCode (.comp .fst .fst) 3 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aC : Var v C asCode (.comp .fst (.comp .snd .fst)) 5 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aI : Var v i asCode (.comp .snd (.comp .snd .fst)) 5 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aS : Var v s (pairOf 24) (.comp .fst (.comp .fst .snd)) 5 := ⟨fun _ => ⟨_, _, rfl, q₁, le_rfl⟩⟩
    have aO : Var v op asCode (.comp .snd (.comp .fst .snd)) 5 := ⟨fun _ => ⟨_, _, rfl, q₂.1, le_rfl⟩⟩
    have aW : Var v a world (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, q₃, le_rfl⟩⟩
    unfold offer
    refine Ex.mono (via_then (ex_G (k := x.size + 2 ^ 19) 1 (sized_of_code (b := x.size) (aC.out lib) (by omega)) (by omega)) fun h =>
      via_then (ex_G (k := 2 ^ 11) 2 (sized_of_code (b := 911) (code_pair (ev_snd h.ok) (code_pair (Ev.want (e := i)) (Ev.want (e := op)))) (by
        have := dig_size h.a; have := size_nat (x := i) (k := 8) (by omega); have := q₂.1 ▸ q₂.2
        change (code h.a).size + ((code i).size + (code op).size + 1) + 1 ≤ _; omega)) (by decide)) fun t => by
      let v' := pair (pair v h.w) t.w
      have d : Ev lib v' t.a.1 asCode _ _ := code_fst (ev_snd t.ok)
      have f := code_pair (Ev.want (E := lib) (v := v') (e := p)) (code_pair (Ev.want (e := C)) (code_pair (ev_sf h.ok) (code_pair (Ev.want (e := i))
        (code_pair (stored (Ev.want (e := s) (r := pairOf 24))) (code_pair (Ev.want (e := op)) (code_pair d (code_pair (code_none (α := Opened))
          (code_pair (code_none (α := Vec 6 Fq)) (code_pair code_zero (code_pair code_zero (code_pair code_zero (code_pair (zeros_made.spec _ _)
            (⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib v' ([] : List (Nonce P.b)) asCode (.num 0) 1)))))))))))))
      have i1 := ev_image (Ev.want (E := lib) (v := v') (e := a)) (Ev.want (e := s))
      have i2 := six_of (code_snd (ev_snd (E := lib) (v := pair v h.w) t.ok))
      have i3 : Ev lib v' (Common.image a.2 s + t.a.2) (vec 6) _ _ := inferInstance
      exact via_pure (ev_both (ev_party (r := ⟨p, C, h.a, i, s, op, t.a.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩) f
        (⟨_, _, rfl, fun _ => get_zero _, le_rfl⟩ : Ev lib v' _ _ (.num 0) 1)
        ⟨hp, hC, hi, little_of q₁, nofun, by simp, by simp, fun _ _ => rfl, by simp, nofun, nofun⟩)
        (sized_of_code (code_pair d i3.store) (by
          have := dig_size t.a.1; have := size_six (Common.image a.2 s + t.a.2)
          change (code t.a.1).size + (code (Common.image a.2 s + t.a.2)).size + 1 ≤ _; omega)))) (fun _ _ => id) ?_
    unfold stepFee
    generalize toll g (2 ^ 11) = a; generalize toll g (x.size + 2 ^ 19) = a'
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
variable {P} in
omit [Ok P] in
theorem Good.make {r : Party P L} (h : Good r) {e : Nonce P.b} (g : GoodNonce P.T e) (hc : r.made < P.cap) :
    Good { r with nonces := update r.nonces r.made (some e), made := r.made + 1 } := { h with
  counts := ⟨hc, h.counts.2⟩
  tidy := fun k (hk : r.made + 1 ≤ k) => (update_of_ne (by omega) ..).trans (h.tidy k (by omega))
  spent := by
    have e : #{k ∈ range r.made | (update r.nonces r.made (some e) k).isSome} = #{k ∈ range r.made | (r.nonces k).isSome} :=
      congrArg card (filter_congr fun k hk => by rw [update_of_ne (mem_range.1 hk).ne])
    have := h.spent
    change _ + #{k ∈ range (r.made + 1) | _} ≤ r.made + 1
    rw [range_add_one, filter_insert]
    split_ifs
    · exact (Nat.add_le_add_left (card_insert_le ..) _).trans (by rw [e]; exact Nat.succ_le_succ this)
    · rw [e]; exact this.trans (Nat.le_succ _)
  nonces := fun k x hx => by
    by_cases u : k = r.made
    · subst u; simp only [update_self, Option.mem_def, Option.some.injEq] at hx; exact hx ▸ g
    · exact h.nonces k x (by simpa [u] using hx) }
omit [Ok P] in
theorem commit_eq (a y op) (r : Party P L) : commit P a y op r = r.opened.elim (pure (.error .state, r)) fun o =>
    if r.made < P.cap then G (.nonce o.kid r.i op) >>= fun x => pure (.ok (x.1, enc P.b (Common.image a.2 y) + x.2),
      { r with nonces := update r.nonces r.made (some ⟨y, op, x.1, none⟩), made := r.made + 1 }) else pure (.error .budget, r) := by
  unfold commit; split
  next o h => rw [Option.elim.eq_def]; split <;> simp_all
  next h => rw [Option.elim.eq_def]; split <;> simp_all
/-- On ((nonce, opening), (world, run)). -/
theorem commit_made : Made 8000 fun c => ∀ L g a (r : Party P L) s op y z u w, pairOf 24 s y → sized 386 op z → world a u → party r w →
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair (pair y z) (pair u w)) ((commit P a s op r).via onO) (both (sized (2 ^ 15)) party) c
      (stepFee g 0) := by
  apply Exists.intro
  refine ⟨fun L g a r s op y z u w q₁ q₂ q₃ p => ?_, ?_⟩
  · let v := pair (pair y z) (pair u w)
    have R : Var v r party (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p, le_rfl⟩⟩
    have aS : Var v s (pairOf 24) (.comp .fst .fst) 3 := ⟨fun _ => ⟨_, _, rfl, q₁, le_rfl⟩⟩
    have aO : Var v op asCode (.comp .snd .fst) 3 := ⟨fun _ => ⟨_, _, rfl, q₂.1, le_rfl⟩⟩
    have aW : Var v a world (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, q₃, le_rfl⟩⟩
    rw [commit_eq]
    refine Ex.mono (via_opt (inferInstance : Ev lib v r.opened _ _ _) (fun _ => via_pure (refuse inferInstance Ev.want)) fun o ho => by
      have := ev_cap (E := lib) (v := pair v o.w) P
      have R' : Ev lib (pair v o.w) r party _ _ := Ev.want
      exact via_if (Ev.want (r := sized 2)) (fun h1 => via_then (ex_G (k := 2 ^ 11) 5 (sized_of_code (b := 911)
        (code_pair (code_of_sized (inferInstance : Ev lib _ o.a.kid _ _ _)) (code_pair (code_i R') (Ev.want (e := op)))) (by
          have := dig_size o.a.kid; have := size_nat (x := r.i) (k := 8) (by have := p.2.2.i.2; omega); have := q₂.1 ▸ q₂.2
          change (code o.a.kid).size + ((code r.i).size + (code op).size + 1) + 1 ≤ _; omega)) (by decide)) fun t => by
        let v' := pair (pair v o.w) t.w
        have R'' : Ev lib v' r party _ _ := Ev.want
        have d : Ev lib v' t.a.1 asCode _ _ := code_fst (ev_snd t.ok)
        have i1 := (ev_image (Ev.want (E := lib) (v := v') (e := a)) (Ev.want (e := s))).via (code_snd (ev_snd t.ok)) fun y z y' z' =>
          z' ▸ (body_made (Ok.b (P := P)).2).spec lib _ t.a.2 y y'
        have e := code_pair (stored (Ev.want (E := lib) (v := v') (e := s) (r := pairOf 24))) (code_pair (Ev.want (e := op))
          (code_pair d (code_none (α := Binding P.b))))
        exact via_pure (accept (sized_of_code (b := 30000) (code_pair d i1) (by
            have := dig_size t.a.1; have := pad_size (Ok.b (P := P)).2 (enc P.b (Common.image a.2 s) + t.a.2)
            change (code t.a.1).size + (code (enc P.b (Common.image a.2 s) + t.a.2)).size + 1 ≤ _; omega))
          (ev_set R'' (code_op R'') (code_opened R'') (code_key R'') (code_of_sized (Ev.wantCode (e := r.made + 1))) (code_count R'')
            (code_answered R'') (code_ledger R'') (code_spent R'') (put_nonce (code_nonces R'') (inferInstance : Ev lib _ r.made _ _ _)
              (code_some (e.as (e' := (⟨s, op, t.a.1, none⟩ : Nonce P.b)) fun _ => id))) (p.2.2.make ⟨little_of q₁, nofun⟩ h1))))
        fun _ => via_pure (refuse inferInstance R')) (fun _ _ => id) ?_
    unfold stepFee
    generalize toll g (2 ^ 11) = a; generalize toll g (0 + 2 ^ 19) = a'
    norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
