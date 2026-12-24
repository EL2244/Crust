import Cost.Proof.Nilas.Offer
/-! # Open and Reveal inside `toCore` -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas.Core
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_fst ev_at ev_both ev_up image_wide)
variable {α β : Type} {P : Params} {L U ℓ k m m' m'' n n' b g γ : ℕ} {E : Library} {v w t₀ : Val} {c c' c'' : Code} {a : Rho × Mat} {d : Desk P (stock L)}

theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {F : α → Prop} (f : (x : Q) → Prog Q' R' (R x)) : ∀ {p : Prog Q R α}, Leaves F p → Leaves F (p.via f)
  | .ret _, h => h | .draw _ _, h => fun b => leaves_via f (h b)
  | .ask x _, h => leaves_bind (F := fun _ => True) (fun r _ => leaves_via f (h r)) (leaves_all (f x))
def byCase {Q : Type} {R : Q → Type} (f : Abort → Prog Q R β) (f' : α → Prog Q R β) : Except Abort α → Prog Q R β | .error e => f e | .ok x => f' x
theorem ex_out {Q : Type} {R : Q → Type} {J : Port Q R} [Data α] {o : Except Abort α} {f : Abort → Prog Q R β} {f' : α → Prog Q R β} {r : Rep β}
    (h : Ev E v o (sized b) c m) (h' : ∀ e, o = .error e → Ex E 0 J v (f e) r c' m') (h'' : ∀ s, o = .ok s → Ex E 0 J v (f' s) r c'' m'') :
    Ex E 0 J v (byCase f f' o) r (.ite (.comp .fst c) c'' c') (m + m' + m'' + 3) := by
  obtain ⟨_, j, e, ⟨rfl, -⟩, l⟩ := h.out
  have e' : run E (.comp .fst c) v = pure ((code o).fst, j + 1 + 1) := by rw [run, e]; rfl
  cases o with
  | error x => exact (ex_zero e' (h' x rfl)).mono (fun _ _ => id) (by omega)
  | ok x => exact (ex_pos e' nofun (h'' x rfl)).mono (fun _ _ => id) (by omega)
section
variable {Q : Type} {R : Q → Type} {J : Port Q R} {r : Rep α} {r' : Rep β}
theorem ex_ifs {p : Prop} {_ : Decidable p} {x y : Prog Q R β} (h : Ev E v p (sized b) c m) (h' : p → Ex E 0 J v x r' c' m')
    (h'' : ¬ p → Ex E 0 J v y r' c'' m'') : Ex E 0 J v (if p then x else y) r' (.ite c c' c'') (m + m' + m'' + 1) :=
  (ex_if h h' h'').mono (fun _ _ => id) (by omega)
theorem ex_opts {o : Option α} (f : Option α → Prog Q R β) (h : Ev E v o (maybe r) c m) (h' : o = none → Ex E 0 J v (f none) r' c' m')
    (h'' : ∀ z : Held r, o = some z.a → Ex E 0 J (pair v z.w) (f (some z.a)) r' c'' m'') : Ex E 0 J v (f o) r' (orElse c c'' c') (m + m' + m'' + 11) :=
  (ex_opt f h h' h'').mono (fun _ _ => id) (by omega)
end
theorem ev_ites {p : Prop} {_ : Decidable p} {x y : α} {s : Rep α} (h : Ev E v p (sized b) c m) (h' : p → Ev E v x s c' m') (h'' : ¬ p → Ev E v y s c'' m'') :
    Ev E v (if p then x else y) s (.ite c c' c'') (m + m' + m'' + 1) := (ev_ite h h' h'').le (by omega)
theorem run_at (c : Code) (j : ℕ) {u : Val} (h : run E c v = pure (u, j)) : run E c v = pure (u, j) := h
theorem run_pair {x y : Val} {i j : ℕ} (h : run E c v = pure (x, i)) (h' : run E c' v = pure (y, j)) : run E (.pair c c') v = pure (pair x y, i + j + 1) := by
  rw [run, h, h']; rfl
theorem or_zero {k : ℕ} [NeZero k] {o : Option (Vec 6 (ZMod k))} (h : Ev E v o (sized b) c m) :
    Ev E v (o.getD 0) (ring k) (onSome c (.num 0) (.comp loadMod.code .snd)) (m + 160020) :=
  (Ev.caseOption (fun o : Option (Vec 6 (ZMod k)) => o.getD 0) (code_maybe (code_of_sized h)) (zeroMod k) fun z =>
    (ev_snd z.ok).comp fun _ e => (show _ = code z.a from e) ▸ loadMod.spec E k z.a).le (by omega)
theorem neg_made : Made 100 fun c => ∀ E (x : ZMod 512) w, sized (wd 512) x w → Ev E w (-x) (sized (wd 512)) c 400 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact ((inferInstance : Ev E w (-x) (sized _) _ _).tight (Small.out _)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- A refusal of the step, or a step that leaves no binding: the run is kept. -/
theorem kept_ev {e : Except Abort Seed} {r : Party P L} {c₁ c₂ c₃ : Code} {m₁ m₂ m₃ : ℕ} (hl' : ℓ < U) (he : Ev E v e (sized 400) c m) (hd : Ev E v d (deskAt U a t₀ n) c₁ m₁)
    (hl : Ev E v ℓ (sized b) c₂ m₂) (hr : Ev E v r party c₃ m₃) : Ev E v (e, d.put ℓ r) (res U (n + 1) t₀ a)
      (.pair c (.comp (setAt 2) (.pair c₁ (.comp statePut.code (.pair (.comp (nth 2) c₁) (.pair c₂ c₃)))))) (m + 2 * m₁ + m₂ + m₃ + 2 * b + 101) :=
  (ev_both (he.as fun _ => sized_le (by decide)) (later (put_run hl' hd hl hr) (Nat.le_succ n))).le (by omega)
theorem shown_ev (z : Held (both (sized 386) (deskAt U a t₀ n) : Rep (Seed × Desk P (stock L)))) :
    Ev E (pair v z.w) ((.ok z.a.1 : Except Abort Seed), z.a.2) (res U n t₀ a) (.pair (.pair (.num 1) (.comp .fst .snd)) (.comp .snd .snd)) 11 :=
  accept (ev_in (.comp .fst .snd) 3 rfl z.ok.1) (ev_in (.comp .snd .snd) 3 rfl z.ok.2)

/-! ## Open -/
def keyTarget (ℓ : ℕ) (d : Desk P (stock L)) (r : Party P L) (S : List ℕ) (ds : List Dig) (sum : Vec 6 Fq) (o : Opened) : Lower P L (Vec 6 Fq) := do
  let x ← othersShare P (stock L) d r.h S ds o.r (r.place S)
  let off := sum - x - rot (turn o.r (r.place S)) (d.body ℓ)
  let t ← core P (stock L) (.key (turn o.r (r.place S)) off)
  pure (rot (-turn o.r (r.place S)) (t.getD 0 - off))
/-- On ((the desk, the number of the run), (the run, the binding), (the places, the digests, the sum)). -/
theorem keyTarget_made : Made 6000 fun c => ∀ (P : Params) [Ok P] L g γ U a t₀ n (d : Desk P (stock L)) ℓ r S ds sum o b u₁ u₂ u₃ u₄ u₅ u₆,
    deskAt U a t₀ n d u₁ → sized b ℓ u₂ → party r u₃ → opn o u₄ → many (sized 9) 128 S u₅ → many (sized 514) 128 ds u₆ →
    Ex lib 0 (LP P L g γ) (pair (pair u₁ u₂) (pair (pair u₃ u₄) (pair u₅ (pair u₆ (code sum))))) (keyTarget ℓ d r S ds sum o) (vec 6) c
      (128 * toll g (2 ^ 11) + toll g (2 ^ 16) + γ + 2 * b + 740000000) := by
  apply Exists.intro
  refine ⟨fun P _ L g γ U a t₀ n d ℓ r S ds sum o b u₁ u₂ u₃ u₄ u₅ u₆ p₁ p₂ p₃ p₄ p₅ p₆ => ?_, ?_⟩
  · let v := pair (pair u₁ u₂) (pair (pair u₃ u₄) (pair u₅ (pair u₆ (code sum))))
    have hr := ev_in (E := lib) (v := v) (.comp .fst (.comp .fst .snd)) 5 rfl p₃
    have args := ev_both (opn_r (ev_in (E := lib) (v := v) (.comp .snd (.comp .fst .snd)) 5 rfl p₄)) ((ev_in (E := lib) (v := v) (.comp .fst (.comp .snd .snd)) 5 rfl p₅).via (field_i hr) (place_made.spec lib S r.i))
    have key := Ex.once (J := LP P L g γ) (δ := 0) (r' := vec 6) (fun _ => keyTarget ℓ d r S ds sum o) (r := fun _ w => both (table (sized (wd 512))) (sized 9) (o.r, r.place S) w)
      (x := ()) (args.as fun _ => id) fun z => by
      let v' := pair v z.w
      have pre := ((get_sharePads (ev_in (E := lib) (v := v') (.comp .fst (.comp .fst .fst)) 5 rfl p₁)).two (field_h (ev_up (u := z.w) hr))).two
        (((ev_in (E := lib) (v := v') (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl p₅).two (ev_in (E := lib) (v := v') (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 rfl p₆)).two ((ev_in (E := lib) (v := v') (.comp .fst .snd) 3 rfl z.ok.1).two (ev_in (E := lib) (v := v') (.comp .snd .snd) 3 rfl z.ok.2)))
      have oth : Ex lib 0 (LP P L g γ) v' (othersShare P (stock L) d r.h S ds o.r (r.place S)) (vec 6) _ _ := Ex.from pre
        fun _ ⟨_, _, e, ⟨_, _, e₁, q₁, q₂⟩, _, _, e₂, ⟨_, _, e₃, q₃, q₄⟩, _, _, e₄, q₅, q₆⟩ => by
          subst e e₁ e₂ e₃ e₄; obtain ⟨rfl, -⟩ := q₂
          exact (others_made q wd_q 8 (by decide)).spec P L g γ _ (fun i dg => priv P (stock L) (.sharePad r.h i dg)) r.h S ds o.r _ _ _ _ _ _
            (fun i dg => priv_ex (.sharePad r.h i dg)) q₁ q₃ q₄ q₅ q₆
      exact ex_then oth fun x => by
        let v₂ := pair v' x.w
        have tn := ev_turn (ev_in (E := lib) (v := v₂) (.comp .fst (.comp .snd .fst)) 5 rfl z.ok.1) (ev_in (E := lib) (v := v₂) (.comp .snd (.comp .snd .fst)) 5 rfl z.ok.2)
        have off := ((evAfter (v := v₂) (c' := .comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) (k := 11) (loadSix.spec lib sum) rfl).via (ev_snd x.ok) ((subMod q wd_q).spec lib _ _)).via
          (tn.via (ev_at (get_body (ev_in (E := lib) (v := v₂) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl p₁)) (ev_in (E := lib) (v := v₂) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl p₂)) (Short.rot_made.spec lib _ _)) ((subMod q wd_q).spec lib _ _)
        exact Ex.once (x := ()) (r := fun _ w => vec 6 (sum - x.a - rot (turn o.r (r.place S)) (d.body ℓ)) w) (fun _ => _) (off.as fun _ => id) fun y => by
          have tn := ev_up (u := y.w) tn
          have ho := ev_snd (E := lib) (v := v₂) (r := vec 6) y.ok
          let mv : ShortLived.Move (Pad P.b) (Mat × Pad P.b) := .key (turn o.r (r.place S)) (sum - x.a - rot (turn o.r (r.place S)) (d.body ℓ))
          have call : Ev lib (pair v₂ y.w) mv (sized (2 ^ 16)) _ _ := (sized_pair tn (sized_of_code (store_ring ho) (vec_size _))).tag 1 fun _ u =>
            ⟨by rw [u.1]; rfl, (size_tag le_rfl u.2).trans (by decide +kernel)⟩
          have asked : Ex lib 0 (LP P L g γ) (pair v₂ y.w) (core P (stock L) mv) (sized (2 ^ 17)) _ _ := Ex.from call (n' := γ + toll g (2 ^ 16) + 2 ^ 16 + 8) fun _ u => by
            obtain ⟨rfl, l⟩ := u
            exact (core_ex mv).mono (fun _ _ => id) (by have := toll_mono g l; omega)
          exact ex_then asked fun t => ex_pure (((ev_up tn).comp (neg_made.spec lib _)).via
            ((or_zero (k := q) (ev_snd t.ok)).via (ev_up ho) ((subMod q wd_q).spec lib _ _)) (Short.rot_made.spec lib _ _))
    exact key.mono (fun _ _ => id) (by rw [Nat.size_one]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (a) in
def opening (u ℓ : ℕ) (d : Desk P (stock L)) (r : Party P L) (S : List ℕ) (ds : List Dig) (sum : Vec 6 Fq) (r' : Party P L) (e : Except Abort Seed) :
    Lower P L (Except Abort Seed × Desk P (stock L)) :=
  byCase (fun e => pure (.error e, d.put ℓ r')) (fun s => r'.opened.elim (pure (.ok s, d.put ℓ r')) fun o =>
    (if ℓ = u then keyTarget ℓ d r S ds sum o else pure (image a.2 r.s)) >>= fun t => (fun x => (.ok x.1, x.2)) <$> showShare P (stock L) ℓ r' t d) e
theorem open_eq (u : ℕ) (S ds salt sum terms) : coreHost P (stock L) U u a (.open ℓ S ds salt sum terms) d = (d.g.runs ℓ).elim (pure (.error .state, d)) fun r =>
    if r.p ∈ d.g.corrupt then pure (.error .state, d) else («open» P S ds salt sum terms r).via (answerG P (stock L) d) >>= fun y => opening a u ℓ d r S ds sum y.2 y.1 := by
  unfold coreHost; dsimp only
  cases d.g.runs ℓ with
  | none => rfl
  | some r =>
    refine if_congr Iff.rfl rfl (congrArg (Prog.bind _) (funext fun y => ?_))
    obtain ⟨_ | s, _, _, _, _, _, _, _, _ | o, _, _, _, _, _, _, _⟩ := y <;> try rfl
    unfold opening keyTarget byCase
    by_cases h : ℓ = u
    · simp only [h, ne_eq, not_true, if_false, if_true, Option.elim, LawfulMonad.bind_assoc]
    · simp only [h, ne_eq, not_false_iff, if_false, if_true, Option.elim]
theorem open_leaves (S ds salt sum terms) (r : Party P L) :
    Leaves (fun y => ∀ s, y.1 = .ok s → SignerSet P.T r.L S r.i ∧ ds.length = P.T) («open» P S ds salt sum terms r) := by
  unfold «open»
  split_ifs with h1 h2
  all_goals first | exact fun _ _ _ _ => by simpa using h2 | exact fun _ e => by cases e
/-- On (the code of the request, the desk). -/
theorem open_made (P : Params) [Ok P] (h₁ : StepCodes P) (u : ℕ) (hu : u < 2 ^ 64) : Made 25000 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ S ds salt sum terms w,
    deskAt U a t₀ n d w → let x := code (ℓ, S, ds, salt, sum, terms)
    Ex lib 0 (LP P L g γ) (pair x w) (coreHost P (stock L) U u a (.open ℓ S ds salt sum terms) d) (res U (n + 1) t₀ a) c
      (stepFee (dearer g) x.size + 128 * toll g (2 ^ 11) + toll g (2 ^ 16) + γ + 20 * x.size + 2 ^ 30) := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  apply Exists.intro
  refine ⟨fun L g γ U a t₀ n d ℓ S ds salt sum terms w p => ?_, ?_⟩
  · intro x
    have sz : x.size = (code ℓ).size + (code (S, ds, salt, sum, terms)).size + 1 := rfl
    have pl : sized x.size ℓ (code ℓ) := ⟨rfl, by omega⟩
    have fee : stepFee (dearer g) (code (S, ds, salt, sum, terms)).size ≤ stepFee (dearer g) x.size := by
      have := toll_mono (dearer g) (show (code (S, ds, salt, sum, terms)).size + 2 ^ 19 ≤ x.size + 2 ^ 19 by omega); unfold stepFee; omega
    rw [open_eq]
    have key := live_ex (g := g) (γ := γ) (fun r => («open» P S ds salt sum terms r).via (answerG P (stock L) d) >>= fun y => opening a u ℓ d r S ds sum y.2 y.1)
      (ev_snd (v := x) p) (ev_in (E := lib) (.comp .fst .fst) 3 rfl pl) (Nat.le_succ n) fun r hr => by
      have hl' := state_below (get_state (ev_id (E := lib) p)) hr
      have f : w.fst = pair w.fst.fst w.fst.snd := congrArg Val.fst p.1.1
      have step := ex_cells (g := g) (γ := γ) p.1.2.1 p.1.2.2.1 (h₁.1.spec L (dearer g) r.a S ds salt sum terms r.w r.ok)
      rw [← f] at step
      replace step : Ex lib 0 (LP P L g γ) _ ((«open» P S ds salt sum terms r.a).via (answerG P (stock L) d)) _ _ _ := via_cells d _ ▸ step
      have step' := step.after (v := pair (pair x w) r.w) (c' := .pair (.pair (.comp .snd (.comp .fst .fst)) .snd) (.comp .fst (.comp .snd .fst))) (k := 13) rfl
      have told : Ex lib 0 (LP P L g γ) _ _ (fun (y : Except Abort Seed × Party P L) z => both (sized 400) party y z ∧ ∀ s, y.1 = .ok s → SignerSet P.T r.a.L S r.a.i ∧ ds.length = P.T) _ _ :=
        ⟨(step'.out.leaves (leaves_via _ (open_leaves S ds salt sum terms r.a))).mono fun _ _ _ u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩⟩
      exact ex_then told fun y => by
        obtain ⟨⟨e, r'⟩, yw, ⟨pe, pr⟩, ok⟩ := y
        let v := pair (pair (pair x w) r.w) yw
        have keep := kept_ev hl' (ev_in (E := lib) (v := v) (.comp .fst .snd) 3 rfl pe) (ev_in (E := lib) (v := v) (.comp .snd (.comp .fst .fst)) 5 rfl p) (ev_in (E := lib) (v := v) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl pl) (ev_in (E := lib) (v := v) (.comp .snd .snd) 3 rfl pr)
        exact ex_out (ev_in (E := lib) (v := v) (.comp .fst .snd) 3 rfl pe) (fun _ z => by subst z; exact ex_pure keep) fun s z => by
          subst z
          obtain ⟨⟨a1, -, a2, -⟩, a3⟩ := ok s rfl
          have := Ok.T (P := P); have := r.ok.2.2.list.1.2.2.1
          exact ex_opts (fun o : Option Opened => o.elim (pure (.ok s, d.put ℓ r') : Lower P L (Except Abort Seed × Desk P (stock L))) fun o => (if ℓ = u then keyTarget ℓ d r.a S ds sum o else pure (image a.2 r.a.s)) >>=
            fun t => (fun x => (.ok x.1, x.2)) <$> showShare P (stock L) ℓ r' t d) (field_opened (ev_in (E := lib) (v := v) (.comp .snd .snd) 3 rfl pr)) (fun _ => ex_pure keep) fun o _ =>
            ex_then (ex_ifs (ev_eq (ev_in (E := lib) (v := pair v o.w) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl pl) (ev_num64 hu))
              (fun _ => (keyTarget_made.spec P L g γ U a t₀ n d ℓ r.a S ds sum o.a _ _ _ _ _ _ _ p pl r.ok o.ok
                (many_bound (by omega) fun j hj => size_nat (k := 8) (by have := (a2 j hj).2; omega)) (many_small (by omega))).after
                (c' := .pair (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (.pair (.pair (.comp .snd (.comp .fst .fst)) .snd) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))))))))) (k := 69) rfl)
              fun _ => ex_pure ((world_mat (get_world (ev_in (E := lib) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl p))).via ((field_s (ev_in (E := lib) (.comp .snd (.comp .fst .fst)) 5 rfl r.ok)).comp fun _ e => e ▸ loadPair.spec lib 24 _ r.ok.2.2.s)
                ((image_wide 24).spec lib _ _))) fun t =>
              Ex.mapBy ((showShare_made.spec P L g γ U a t₀ n d ℓ r' t.a _ _ _ _ _ hl' p pl pr t.ok).after (c' := .pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (.pair (.comp .snd (.comp .snd (.comp .fst .fst))) .snd))) (k := 31) rfl) shown_ev
    exact key.mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Reveal -/
variable (a) in
def slotTarget (ℓ j : ℕ) (d : Desk P (stock L)) (r : Party P L) (ds : List Dig) (sum : Pad P.b) (msg : Bytes) (o : Opened) (f : Fin 128 → ZMod 512) : Lower P L (Pad P.b) := do
  let x ← othersNonce P (stock L) d o.kid o.S ds f (r.place o.S)
  let t ← core P (stock L) (.open r.count msg (turn f (r.place o.S)) (a.2, sum - x - rot (turn f (r.place o.S)) (d.bodies (ℓ, j))))
  pure (rot (-turn f (r.place o.S)) (t.getD 0))
/-- On ((the desk, the numbers of the run and the nonce), (the run, the binding), (the digests, the sum), (the message, the rotations)). -/
theorem slotTarget_made (P : Params) [Ok P] : Made 6000 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ j r ds sum msg o f b u₁ u₂ u₃ u₄ u₅ u₆ u₇,
    deskAt U a t₀ n d u₁ → sized b (ℓ, j) u₂ → party r u₃ → opn o u₄ → many (sized 514) 128 ds u₅ → sized b msg u₆ → sized 1600 f u₇ →
    Ex lib 0 (LP P L g γ) (pair (pair u₁ u₂) (pair (pair u₃ u₄) (pair (pair u₅ (code sum)) (pair u₆ u₇)))) (slotTarget a ℓ j d r ds sum msg o f) (pad P.b) c
      (128 * toll g (2 ^ 11) + toll g (b + 300000) + γ + 3 * b + 740000000) := by
  have hb := (Ok.b (P := P)).2
  apply Exists.intro
  refine ⟨fun L g γ U a t₀ n d ℓ j r ds sum msg o f b u₁ u₂ u₃ u₄ u₅ u₆ u₇ p₁ p₂ p₃ p₄ p₅ p₆ p₇ => ?_, ?_⟩
  · let v := pair (pair u₁ u₂) (pair (pair u₃ u₄) (pair (pair u₅ (code sum)) (pair u₆ u₇)))
    have hr := ev_in (E := lib) (v := v) (.comp .fst (.comp .fst .snd)) 5 rfl p₃
    have ho := ev_in (E := lib) (v := v) (.comp .snd (.comp .fst .snd)) 5 rfl p₄
    have args := ev_both ((ev_in (E := lib) (v := v) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 rfl p₇).comp fun _ e => e.1 ▸ loadTurns.spec lib f) ((opn_S ho).via (field_i hr) (place_made.spec lib o.S r.i))
    have key := Ex.once (J := LP P L g γ) (δ := 0) (r' := pad P.b) (fun _ => slotTarget a ℓ j d r ds sum msg o f)
      (r := fun _ w => both (table (sized (wd 512))) (sized 9) (f, r.place o.S) w) (x := ()) (args.as fun _ => id) fun z => by
      let v' := pair v z.w
      have pre := ((get_noncePads (ev_in (E := lib) (v := v') (.comp .fst (.comp .fst .fst)) 5 rfl p₁)).two (opn_kid (ev_up (u := z.w) ho))).two
        (((opn_S (ev_up (u := z.w) ho)).two (ev_in (E := lib) (v := v') (.comp .fst (.comp .fst (.comp .snd (.comp .snd .fst)))) 9 rfl p₅)).two ((ev_in (E := lib) (v := v') (.comp .fst .snd) 3 rfl z.ok.1).two (ev_in (E := lib) (v := v') (.comp .snd .snd) 3 rfl z.ok.2)))
      have oth : Ex lib 0 (LP P L g γ) v' (othersNonce P (stock L) d o.kid o.S ds f (r.place o.S)) (pad P.b) _ _ := Ex.from pre
        fun _ ⟨_, _, e, ⟨_, _, e₁, q₁, q₂⟩, _, _, e₂, ⟨_, _, e₃, q₃, q₄⟩, _, _, e₄, q₅, q₆⟩ => by
          subst e e₁ e₂ e₃ e₄; obtain ⟨rfl, -⟩ := q₂
          exact (others_made (2 ^ P.b) wide_pad 10 (by decide)).spec P L g γ _ (fun i dg => priv P (stock L) (.noncePad o.kid i dg)) o.kid o.S ds f _ _ _ _ _ _
            (fun i dg => priv_ex (.noncePad o.kid i dg)) q₁ q₃ q₄ q₅ q₆
      exact ex_then oth fun x => by
        let v₂ := pair v' x.w
        have hd := ev_in (E := lib) (v := v₂) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl p₁
        have tn := ev_turn (ev_in (E := lib) (v := v₂) (.comp .fst (.comp .snd .fst)) 5 rfl z.ok.1) (ev_in (E := lib) (v := v₂) (.comp .snd (.comp .snd .fst)) 5 rfl z.ok.2)
        have off := ((evAfter (v := v₂) (c' := .comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))) (k := 11) (loadPad.spec lib _ sum) rfl).via (ev_snd x.ok) ((subMod _ wide_pad).spec lib _ _)).via
          (tn.via (ev_at (get_bodies hd) (ev_in (E := lib) (v := v₂) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl p₂)) ((rotMod _ wide_pad).spec lib _ _)) ((subMod _ wide_pad).spec lib _ _)
        have hm : Ev lib v₂ a.2 (sized 250000) (.comp (.comp .snd .fst) _) _ := (get_world hd).comp fun _ e =>
          ⟨_, 3, rfl, by rw [e.1]; exact ⟨rfl, (size_mat a.2).trans (by decide)⟩, le_rfl⟩
        let mv : ShortLived.Move (Pad P.b) (Mat × Pad P.b) := .open r.count msg (turn f (r.place o.S)) (a.2, sum - x.a - rot (turn f (r.place o.S)) (d.bodies (ℓ, j)))
        have call : Ev lib v₂ mv (sized (b + 300000)) _ _ := (sized_pair (field_count (ev_up (u := x.w) (ev_up (u := z.w) hr))) (sized_pair (ev_in (E := lib) (v := v₂) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 rfl p₆)
          (sized_pair tn (sized_pair hm (sized_of_code (store_ring off) (pad_size hb _)))))).tag 2 fun _ u =>
          ⟨by rw [u.1]; rfl, by have := u.2; simp only [Val.size, wd_eq, size_log] at *; norm_num at *; omega⟩
        have asked : Ex lib 0 (LP P L g γ) v₂ (core P (stock L) mv) (sized (2 ^ 17)) _ _ := Ex.from call (n' := γ + toll g (b + 300000) + b + 300008) fun _ u => by
          obtain ⟨rfl, l⟩ := u
          exact (core_ex mv).mono (fun _ _ => id) (by have := toll_mono g l; omega)
        exact ex_then asked fun t => ex_pure (((ev_up tn).comp (neg_made.spec lib _)).via (or_zero (k := 2 ^ P.b) (ev_snd t.ok)) ((rotMod _ wide_pad).spec lib _ _))
    exact key.mono (fun _ _ => id) (by rw [show Nat.size 2 = 2 from rfl]; omega)
  · exact Sized.out.trans (by decide +kernel)
def noted (u ℓ j : ℕ) (d : Desk P (stock L)) (r : Party P L) (lg : List (ℕ × Vouch × Bytes)) : Desk P (stock L) :=
  { d with g := { d.g with log := lg }, slots := if ℓ = u then update d.slots j r.count else d.slots }
variable (a) in
def tied (u ℓ j : ℕ) (d : Desk P (stock L)) (r : Party P L) (ds : List Dig) (sum : Pad P.b) (msg : Bytes) (r' : Party P L) (o : Opened) (e : Nonce P.b) (β : Binding P.b) :
    Lower P L (Except Abort Seed × Desk P (stock L)) :=
  (if ℓ = u then slotTarget a ℓ j d r ds sum msg o β.g else pure (ShortLived.enc P.b (image a.2 e.y))) >>= fun t => (fun x => (.ok x.1, x.2)) <$>
    showNonce P (stock L) ℓ r' o.kid j e t (noted u ℓ j d r ((r'.vouch a).elim d.g.log fun z => (r.p, z, msg) :: d.g.log))
theorem tied_made (P : Params) [Ok P] (u : ℕ) (hu : u < 2 ^ 64) : Made 16000 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ j (salt : Salt) ds sum ctx M r r' o e β w u₁ u₂ u₃,
    ℓ < U → r'.nonces j = some e → ds.length ≤ 128 → deskAt U a t₀ n d w → party r u₁ → party r' u₂.snd → opn o u₃ → let x := code (ℓ, j, salt, ds, sum, ctx, M)
    Ex lib 0 (LP P L g γ) (pair (pair (pair (pair (pair (pair x w) u₁) u₂) u₃) (code e)) (code β)) (tied a u ℓ j d r ds sum (formatted ctx M) r' o e β)
      (res U (n + 1) t₀ a) c (128 * toll g (2 ^ 11) + toll g (x.size + 2 ^ 19) + γ + 60 * x.size + 1070000000) := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  apply Exists.intro
  refine ⟨fun L g γ U a t₀ n d ℓ j salt ds sum ctx M r r' o e β w u₁ u₂ u₃ hl' he few p pq pr po => ?_, ?_⟩
  · intro x
    have sz : x.size = (code ℓ).size + ((code j).size + ((code salt).size + ((code ds).size + ((code sum).size + ((code ctx).size + (code M).size + 1) + 1) + 1) + 1) + 1) + 1 := rfl
    have pl : sized x.size ℓ (code ℓ) := ⟨rfl, by omega⟩
    have pj : sized x.size j (code j) := ⟨rfl, by omega⟩
    have plj : sized (x.size + 16) (ℓ, j) (pair (code ℓ) (code j)) := ⟨rfl, by change (code ℓ).size + (code j).size + 1 ≤ _; omega⟩
    have := toll_mono g (show x.size + 16 + 300000 ≤ x.size + 2 ^ 19 by omega)
    obtain rfl : u₃ = code o := po.1
    let v₃ := pair (pair (pair (pair (pair (pair x w) u₁) u₂) (code o)) (code e)) (code β)
    have hl := ev_in (E := lib) (v := v₃) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl pl
    have msg := (ev_in (E := lib) (v := v₃) (r := sized (code ctx).size) (x := ctx) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))))))) 23 rfl ⟨rfl, le_rfl⟩).via
      (ev_in (E := lib) (v := v₃) (r := sized (code M).size) (x := M) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))))))) 23 rfl ⟨rfl, le_rfl⟩) (format_made.spec lib ctx M _ _)
    have target := Ex.once (J := LP P L g γ) (δ := 0) (fun z => slotTarget a ℓ j d r ds sum z o β.g) msg fun z =>
      ((slotTarget_made P).spec L g γ U a t₀ n d ℓ j r ds sum z.a o β.g _ _ _ _ _ _ _ _ p plj pq po (many_small few)
        (sized_le (by omega) z.ok) ⟨rfl, turns_size _⟩).after (v := pair v₃ z.w)
        (run_pair (run_pair (run_at (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl) (run_pair (run_at (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 rfl) (run_at (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 rfl))) (run_pair (run_pair (run_at (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl) (run_at (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl)) (run_pair (run_pair (run_at (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))))))) 21 rfl) (run_at (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))))))) 23 rfl)) (run_pair (run_at .snd 1 rfl) (run_at (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 rfl)))))
    have plain := (world_mat (get_world (ev_in (E := lib) (v := v₃) (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl p))).via (ev_in (E := lib) (v := v₃) (r := asCode) (x := e.y) (.comp .fst (.comp .snd .fst)) 5 rfl rfl)
      fun u _ q z => z ▸ (rounded_made P).spec lib a.2 e.y u q (pr.2.2.nonces j e he).1
    have key := ex_then (f := fun t => (fun x => (.ok x.1, x.2)) <$> showNonce P (stock L) ℓ r' o.kid j e t
      (noted u ℓ j d r ((r'.vouch a).elim d.g.log fun z => (r.p, z, formatted ctx M) :: d.g.log))) (r' := res U (n + 1) t₀ a)
      (x := if ℓ = u then slotTarget a ℓ j d r ds sum (formatted ctx M) o β.g else pure (ShortLived.enc P.b (image a.2 e.y))) (ex_ifs (ev_eq hl (ev_num64 hu)) (fun _ => target) fun _ => ex_pure plain) fun t => by
      have hd := ev_in (E := lib) (v := pair v₃ t.w) (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl p
      have slots : Ev lib (pair v₃ t.w) (if ℓ = u then update d.slots j r.count else d.slots) (table (sized 15)) _ _ := ev_ites (ev_eq (ev_up hl) (ev_num64 hu))
        (fun _ => ev_put (get_slots hd) (ev_in (E := lib) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 rfl pj) (field_count (ev_in (E := lib) (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl pq))) fun _ => get_slots hd
      exact Ex.once (x := ()) (fun _ => _) (r := fun _ z => deskAt U a t₀ n (noted u ℓ j d r ((r'.vouch a).elim d.g.log fun z => (r.p, z, formatted ctx M) :: d.g.log)) z)
        ((set_slots hd slots).as fun _ => id) fun z => Ex.mapBy (((showNonce_made P).spec L g γ U a t₀ n _ ℓ r' o.kid j e t.a _ _ _ _ _ _ hl' he z.ok pl pr pj t.ok).after
          (v := pair (pair v₃ t.w) z.w) (run_pair (run_pair (run_at .snd 1 rfl) (run_pair (run_at (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 rfl) (run_at (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl))) (run_pair (run_at (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))))))) 21 rfl) (run_pair (run_at (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))))) 19 rfl) (run_pair (run_at (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl) (run_at (.comp .snd .fst) 3 rfl)))))) shown_ev
    exact key.mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
variable (a) in
def binding (u ℓ j : ℕ) (d : Desk P (stock L)) (r : Party P L) (ds : List Dig) (sum : Pad P.b) (msg : Bytes) (r' : Party P L) (e : Except Abort Seed) :
    Lower P L (Except Abort Seed × Desk P (stock L)) :=
  byCase (fun e => pure (.error e, d.put ℓ r')) (fun s => r'.opened.elim (pure (.ok s, d.put ℓ r')) fun o => (r'.nonces j).elim (pure (.ok s, d.put ℓ r')) fun e =>
    e.bound.elim (pure (.ok s, d.put ℓ r')) (tied a u ℓ j d r ds sum msg r' o e)) e
theorem reveal_eq (u j : ℕ) (salt ds sum ctx M) : coreHost P (stock L) U u a (.reveal ℓ j salt ds sum ctx M) d = (d.g.runs ℓ).elim (pure (.error .state, d)) fun r =>
    if r.p ∈ d.g.corrupt then pure (.error .state, d) else (reveal P a j salt ds sum ctx M r).via (answerG P (stock L) d) >>= fun y =>
      binding a u ℓ j d r ds sum (formatted ctx M) y.2 y.1 := by
  unfold coreHost; dsimp only
  cases d.g.runs ℓ with
  | none => rfl
  | some r =>
    refine if_congr Iff.rfl rfl (congrArg (Prog.bind _) (funext fun y => ?_))
    obtain ⟨_ | s, r'⟩ := y
    · rfl
    unfold binding tied slotTarget byCase noted
    dsimp only
    rcases r'.opened with _ | o
    · rfl
    rcases r'.nonces j with _ | ⟨y, op, cm, _ | β⟩
    · rfl
    · rfl
    by_cases h : ℓ = u
    · simp only [h, ne_eq, not_true, if_false, if_true, Option.elim, LawfulMonad.bind_assoc]; cases r'.vouch a <;> rfl
    · simp only [h, ne_eq, not_false_iff, if_false, if_true, Option.elim]; cases r'.vouch a <;> rfl
theorem reveal_leaves (j salt ds sum ctx M) (r : Party P L) : Leaves (fun y => ∀ s, y.1 = .ok s → ds.length = P.T) (reveal P a j salt ds sum ctx M r) := by
  by_cases h : ds.length = P.T
  · exact Sim.bind_ret (reveal P a j salt ds sum ctx M r) ▸ leaves_bind (f := .ret) (F := fun _ => True) (G := fun y : Except Abort Seed × Party P L => ∀ s, y.1 = .ok s → ds.length = P.T) (fun y _ _ _ => h) (leaves_all _)
  · unfold reveal; split
    · rw [if_pos h]; exact fun _ e => nomatch e
    · exact fun _ e => nomatch e
/-- On (the code of the request, the desk). -/
theorem reveal_made (P : Params) [Ok P] (h₁ : StepCodes P) (u : ℕ) (hu : u < 2 ^ 64) : Made 38000 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ j salt ds sum ctx M w,
    deskAt U a t₀ n d w → let x := code (ℓ, j, salt, ds, sum, ctx, M)
    Ex lib 0 (LP P L g γ) (pair x w) (coreHost P (stock L) U u a (.reveal ℓ j salt ds sum ctx M) d) (res U (n + 1) t₀ a) c
      (stepFee (dearer g) x.size + 128 * toll g (2 ^ 11) + toll g (x.size + 2 ^ 19) + γ + 100 * x.size + 2 ^ 30) := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  apply Exists.intro
  refine ⟨fun L g γ U a t₀ n d ℓ j salt ds sum ctx M w p => ?_, ?_⟩
  · intro x
    have sz : x.size = (code ℓ).size + (code (j, salt, ds, sum, ctx, M)).size + 1 := rfl
    have sz' : (code (j, salt, ds, sum, ctx, M)).size = (code j).size + ((code salt).size + ((code ds).size + ((code sum).size + ((code ctx).size + (code M).size + 1) + 1) + 1) + 1) + 1 := rfl
    have pl : sized x.size ℓ (code ℓ) := ⟨rfl, by omega⟩
    have pj : sized x.size j (code j) := ⟨rfl, by omega⟩
    have fee : stepFee (dearer g) (code (j, salt, ds, sum, ctx, M)).size ≤ stepFee (dearer g) x.size := by
      have := toll_mono (dearer g) (show (code (j, salt, ds, sum, ctx, M)).size + 2 ^ 19 ≤ x.size + 2 ^ 19 by omega); unfold stepFee; omega
    rw [reveal_eq]
    have key := live_ex (g := g) (γ := γ) (fun r => (reveal P a j salt ds sum ctx M r).via (answerG P (stock L) d) >>= fun y => binding a u ℓ j d r ds sum (formatted ctx M) y.2 y.1)
      (ev_snd (v := x) p) (ev_in (E := lib) (.comp .fst .fst) 3 rfl pl) (Nat.le_succ n) fun r hr => by
      have hl' := state_below (get_state (ev_id (E := lib) p)) hr
      have f : w.fst = pair w.fst.fst w.fst.snd := congrArg Val.fst p.1.1
      have step := ex_cells (g := g) (γ := γ) p.1.2.1 p.1.2.2.1 (h₁.2.spec L (dearer g) a r.a j salt ds sum ctx M _ r.w p.1.2.2.2.1 r.ok)
      rw [← f] at step
      replace step : Ex lib 0 (LP P L g γ) _ ((reveal P a j salt ds sum ctx M r.a).via (answerG P (stock L) d)) _ _ _ := via_cells d _ ▸ step
      have step' := step.after (v := pair (pair x w) r.w) (c' := .pair (.pair (.comp .snd (.comp .fst .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) .snd)) (.comp .fst (.comp .snd .fst))) (k := 21) rfl
      have told : Ex lib 0 (LP P L g γ) _ _ (fun (y : Except Abort Seed × Party P L) z => both (sized 400) party y z ∧ ∀ s, y.1 = .ok s → ds.length = P.T) _ _ :=
        ⟨(step'.out.leaves (leaves_via _ (reveal_leaves j salt ds sum ctx M r.a))).mono fun _ _ _ u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩⟩
      exact ex_then told fun y => by
        obtain ⟨⟨e, r'⟩, yw, ⟨pe, pr⟩, ok⟩ := y
        let v := pair (pair (pair x w) r.w) yw
        have keep := kept_ev hl' (ev_in (E := lib) (v := v) (.comp .fst .snd) 3 rfl pe) (ev_in (E := lib) (v := v) (.comp .snd (.comp .fst .fst)) 5 rfl p) (ev_in (E := lib) (v := v) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl pl) (ev_in (E := lib) (v := v) (.comp .snd .snd) 3 rfl pr)
        exact ex_out (ev_in (E := lib) (v := v) (.comp .fst .snd) 3 rfl pe) (fun _ z => by subst z; exact ex_pure keep) fun s z => by
          subst z
          have := ok s rfl; have := Ok.T (P := P)
          let F := tied a u ℓ j d r.a ds sum (formatted ctx M) r'
          exact ex_opts (fun o : Option Opened => o.elim (pure (.ok s, d.put ℓ r')) fun o => (r'.nonces j).elim (pure (.ok s, d.put ℓ r')) fun e =>
              e.bound.elim (pure (.ok s, d.put ℓ r')) (F o e)) (field_opened (ev_in (E := lib) (v := v) (.comp .snd .snd) 3 rfl pr)) (fun _ => ex_pure keep) fun o _ =>
            ex_opts (fun e : Option (Nonce P.b) => e.elim (pure (.ok s, d.put ℓ r')) fun e => e.bound.elim (pure (.ok s, d.put ℓ r')) (F o.a e))
              (field_nonce (ev_in (E := lib) (v := pair v o.w) (.comp .snd (.comp .snd .fst)) 5 rfl pr) (ev_in (E := lib) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl pj)) (fun _ => ex_pure (ev_up keep)) fun e he => by
            obtain ⟨e, _, rfl⟩ := e
            let v₂ := pair (pair v o.w) (code e)
            have hb : Ev lib v₂ e.bound (maybe asCode) _ _ := code_maybe (code_snd (code_snd (code_snd (ev_snd (x := (e.y, e.op, e.cm, e.bound)) rfl))))
            exact ex_opts (fun β : Option (Binding P.b) => β.elim (pure (.ok s, d.put ℓ r')) (F o.a e)) hb (fun _ => ex_pure (ev_up (ev_up keep))) fun β _ => by
              obtain ⟨β, _, rfl⟩ := β
              exact (tied_made P u hu).spec L g γ U a t₀ n d ℓ j salt ds sum ctx M r.a r' o.a e β w _ _ _ hl' he (by omega) p r.ok pr o.ok
    exact key.mono (fun _ _ => id) (by rw [show (code (ℓ, j, salt, ds, sum, ctx, M)).size = x.size from rfl]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas.Core
