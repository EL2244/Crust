import Cost.Proof.Nilas.Open
/-! # Nilas on the machine: Reveal, Commit and Offer -/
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
open Cost.Short (ev_up ev_sf ev_both ev_at)
variable {E : Library} {v w : Val} {c c' : Code} {b k m m' n g L : ℕ}

theorem format_made : Made 300 fun c => ∀ E (ctx M : Bytes) a b u w, sized a ctx u → sized b M w →
    Ev E (pair u w) (formatted ctx M) (sized (a + b + 16)) c (1000 + 40 * (a + b)) := by
  apply Exists.intro
  refine ⟨fun E ctx M a b u w p p' => ?_, ?_⟩
  · have : Has _ ctx u := ⟨p⟩; have : Has _ M w := ⟨p'⟩
    have z : Ev E (pair u w) (0 : Fin 256) (sized 1) (.num 0) 1 := (ev_num 0 1).fin rfl
    have h : Ev E (pair u w) ((0 : Fin 256) :: Fin.ofNat 256 ctx.length :: (ctx ++ M)) (sized _) _ _ := Ev.wantCode
    refine h.mono (fun _ => sized_le (by omega)) ?_
    have := wd_le a
    generalize wd a = y at *
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem pk_made : Made 1200 fun c => ∀ E a (t : Vec 6 Fq) u, world a u → Ev E (pair u (code t)) (PK.of a t) pkey c 9000000 :=
  ⟨_, fun E a t u p => by
    have h1 : Ev E (pair u (code t)) a.1 bytes32 (.comp .fst (.comp .fst .fst)) 5 :=
      ⟨code a.1, 5, by obtain ⟨x, y, rfl⟩ : ∃ x y, u = pair x y := by cases u with | num => cases p.1 | pair x y => exact ⟨x, y, rfl⟩
                       obtain rfl : x = _ := p.1; rfl, ⟨rfl, Small.out (α := Rho) _⟩, le_rfl⟩
    have h2 : Ev E (pair u (code t)) a.2 mat (.comp .snd .fst) 3 := ⟨_, _, rfl, p.2, le_rfl⟩
    have h3 := evAfter (v := pair u (code t)) (c' := .snd) (loadSix.spec E t) rfl
    have h4 : Ev E (pair u (code t)) (high t) t1vec _ _ := inferInstance
    exact ((ev_both h1 (ev_both h2 h4)).as (e' := PK.of a t) (r' := pkey) fun _ => id).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
variable {P : Params} {r : Party P L}
theorem card_keep {f : ℕ → Option (Nonce b)} {e e' : Nonce b} (h : f n = some e) (s : Finset ℕ) :
    #{k ∈ s | (update f n (some e') k).isSome} = #{k ∈ s | (f k).isSome} :=
  congrArg card (filter_congr fun k _ => by by_cases u : k = n <;> simp [u, h])
theorem Good.bind (h : Good r) {e e' : Nonce P.b} (he : r.nonces n = some e) (g : GoodNonce P.T e') (hc : r.count < P.cap) :
    Good { r with nonces := update r.nonces n (some e'), count := r.count + 1 } := { h with
  counts := ⟨h.counts.1, hc, h.counts.2.2.trans (Nat.le_succ _)⟩
  tidy := fun k hk => by
    have u : k ≠ n := by rintro rfl; rw [h.tidy _ hk] at he; cases he
    exact (update_of_ne u ..).trans (h.tidy k hk)
  spent := (card_keep he _).symm ▸ h.spent
  nonces := fun k x hx => by
    by_cases u : k = n
    · subst u; simp only [update_self, Option.mem_def, Option.some.injEq] at hx; exact hx ▸ g
    · exact h.nonces k x (by simpa [u] using hx) }
variable (P) [Ok P]
def revealing (a : Rho × Mat) (n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) (r : Party P L) (o : Opened) (t : Vec 6 Fq)
    (e : Nonce P.b) : _root_.Nilas.Code (stock L).PK P.b (Result (stock L).PK P.b Seed) :=
  if ds.length ≠ P.T then pure (.error .malformed, r)
  else if ¬ (e.bound = none ∧ ds[r.place o.S]? = some e.cm) then pure (.error .ownCommitment, r)
  else if P.cap ≤ r.count then pure (.error .budget, r)
  else if 255 < ctx.length then pure (.error .malformed, r)
  else digest hashH (PK.of a t) (formatted ctx M) >>= fun mu => G (.spin o.kid mu salt ds) >>= fun g =>
    pure (.ok e.op, { r with nonces := update r.nonces n (some { e with bound := some ⟨mu, salt, ds, sum, g⟩ }), count := r.count + 1 })
omit [Ok P] in
theorem reveal_eq (a n salt ds sum ctx M) (r : Party P L) : reveal P a n salt ds sum ctx M r = r.opened.elim (pure (.error .state, r)) fun o =>
    r.key.elim (pure (.error .state, r)) fun t => (r.nonces n).elim (pure (.error .state, r)) (revealing P a n salt ds sum ctx M r o t) := by
  unfold reveal; split
  next o t e h1 h2 h3 => conv_rhs => rw [h1, h2, h3]
                         rfl
  next h => cases h1 : r.opened <;> cases h2 : r.key <;> cases h3 : r.nonces n <;> first | rfl | exact (h _ _ _ h1 h2 h3).elim
theorem reveal_made : Made 20000 fun c => ∀ L g a (r : Party P L) n salt ds sum ctx M u w, world a u → party r w → let x := code (n, salt, ds, sum, ctx, M)
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair x (pair u w)) ((reveal P a n salt ds sum ctx M r).via onO) (both (sized 400) party) c
      (stepFee g x.size) := by
  apply Exists.intro
  refine ⟨fun L g a r n salt ds sum ctx M u w q p => ?_, ?_⟩
  · intro x
    have hT := Ok.T (P := P)
    have ex : x.size = (code n).size + ((code salt).size + ((code ds).size + ((code sum).size + ((code ctx).size + (code M).size + 1) + 1) + 1) + 1) + 1 := rfl
    let v := pair x (pair u w)
    have R : Var v r party (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p, le_rfl⟩⟩
    have aN : Var v n (sized x.size) (.comp .fst .fst) 3 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, by change (code n).size ≤ _; omega⟩, le_rfl⟩⟩
    have aL : Var v salt asCode (.comp .fst (.comp .snd .fst)) 5 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aD : Var v ds asCode (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aU : Var v sum asCode (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aC : Var v ctx (sized (code ctx).size) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 :=
      ⟨fun _ => ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩⟩
    have aM : Var v M (sized (code M).size) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 :=
      ⟨fun _ => ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩⟩
    have aW : Var v a world (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, q, le_rfl⟩⟩
    rw [reveal_eq]
    refine Ex.mono (via_opt (inferInstance : Ev lib v r.opened _ _ _) (fun _ => via_pure (refuse inferInstance Ev.want)) fun o ho =>
      via_opt (inferInstance : Ev lib _ r.key _ _ _) (fun _ => via_pure (refuse inferInstance Ev.want)) fun t ht =>
      via_opt (ev_at (inferInstance : Ev lib _ r.nonces _ _ _) (Ev.want (r := sized x.size))) (fun _ => via_pure (refuse inferInstance Ev.want)) fun e he => by
      let v' := pair (pair (pair v o.w) t.w) e.w
      have R' : Ev lib v' r party _ _ := Ev.want
      have D : Ev lib v' ds asCode _ _ := Ev.want
      have s1 := ev_length (as_many D) (ev_T P) hT
      have t1 : Ev lib v' (¬ ds.length = P.T) (sized 2) _ _ := Ev.want
      have := ev_cap (E := lib) (v := v') P
      have t3 : Ev lib v' (P.cap ≤ r.count) (sized 2) _ _ := Ev.want
      have t4 : Ev lib v' (255 < ctx.length) (sized 2) _ _ := Ev.want
      have t4 := t4.le (n := 1000 + 5 * x.size) (by have := wd_le (code ctx).size; generalize wd (code ctx).size = y at *; norm_num [wd_eq, size_log]; omega)
      unfold revealing
      exact via_if t1 (fun _ => via_pure (refuse inferInstance R')) fun h1 => by
        have h1 := not_not.1 h1
        have s2 := (ev_both (ev_both (inferInstance : Ev lib v' o.a.S _ _ _) (inferInstance : Ev lib _ r.i _ _ _))
          (ev_both (as_bound D (h1.le.trans hT) fun d _ => dig_size d) (inferInstance : Ev lib _ e.a.cm _ _ _))).comp (stands_made.spec lib _ _ _ _)
        have t2 : Ev lib v' (¬ (e.a.bound = none ∧ ds[o.a.S.idxOf r.i]? = some e.a.cm)) (sized 2) _ _ := Ev.want
        exact via_if t2 (fun _ => via_pure (refuse inferInstance R')) fun _ => via_if t3 (fun _ => via_pure (refuse inferInstance R')) fun h3 =>
          via_if t4 (fun _ => via_pure (refuse inferInstance R')) fun _ =>
          via_then (Ex.from (ev_both ((Ev.want (e := a) (r := world)).via (Ev.want (e := t.a) (r := sized 38401)) fun y z y' z' =>
              z'.1 ▸ pk_made.spec lib a t.a y y') ((Ev.want (e := ctx)).via (Ev.want (e := M)) (format_made.spec lib ctx M _ _))) fun z z' =>
              (digest_code.spec (points L (Ok.b (P := P)).2 g) ((code ctx).size + (code M).size + 16) (x.size + 2 ^ 19) _ _ z.fst z.snd rfl z'.1 z'.2 (by omega)).after
                (c' := .pair .fst .snd) (k := 3) rfl) fun mu =>
          via_then (ex_G (k := x.size + 2 ^ 19) 6 (sized_of_code (b := 70000) (code_pair (code_of_sized (inferInstance : Ev lib _ o.a.kid _ _ _))
            (code_pair (code_of_sized (ev_snd mu.ok.1)) (code_pair (Ev.want (e := salt)) (Ev.want (e := ds))))) (by
              have := dig_size o.a.kid; have := mu.ok.1.1 ▸ mu.ok.1.2; have := size_digs (h1.le.trans hT)
              have : (code salt).size ≤ 258 := Small.out (α := Salt) _
              change (code o.a.kid).size + ((code mu.a).size + ((code salt).size + (code ds).size + 1) + 1) + 1 ≤ _; omega)) (by omega)) fun y => by
            let v'' := pair (pair v' mu.w) y.w
            have R'' : Ev lib v'' r party _ _ := Ev.want
            have β : Ev lib v'' (mu.a, salt, ds, sum, y.a) asCode _ _ := code_pair (code_of_sized (ev_sf mu.ok.1)) (code_pair Ev.want
              (code_pair Ev.want (code_pair Ev.want (ev_snd y.ok))))
            have e' := code_pair ((inferInstance : Ev lib v'' e.a.y _ _ _).as (r' := asCode) fun _ z => z.1)
              (code_pair (code_of_sized (inferInstance : Ev lib v'' e.a.op _ _ _)) (code_pair (code_of_sized (inferInstance : Ev lib v'' e.a.cm _ _ _))
                (code_some (β.as (e' := (⟨mu.a, salt, ds, sum, y.a⟩ : Binding P.b)) fun _ => id))))
            exact via_pure (accept (inferInstance : Ev lib _ e.a.op _ _ _) (ev_set R'' (code_op R'') (code_opened R'') (code_key R'') (code_made R'')
              (code_of_sized (Ev.wantCode (e := r.count + 1))) (code_answered R'') (code_ledger R'') (code_spent R'')
              (put_nonce (code_nonces R'') (Ev.want (r := sized x.size))
                (code_some (e'.as (e' := ({ e.a with bound := some ⟨mu.a, salt, ds, sum, y.a⟩ } : Nonce P.b)) fun _ => id)))
              (p.2.2.bind he ⟨e.ok.2.1, fun β hβ => by cases hβ; exact ⟨mu.ok.2, h1⟩⟩ (not_le.1 h3))))) (fun _ _ => id) ?_
    unfold stepFee; rw [points_g]
    generalize toll g (2 ^ 11) = a; generalize toll g (x.size + 2 ^ 19) = a'
    norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
theorem stepCodes : StepCodes P := ⟨open_made P, reveal_made P⟩
end Cost.Nilas
