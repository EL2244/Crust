import Cost.Proof.Nilas.Corrupts
/-! # Offer, Commit, Answer and corruption inside `toCore` -/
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

variable (U a t₀ n) in
abbrev res [Data α] : Rep (Except Abort α × Desk P (stock L)) := both (sized (2 ^ 19)) (deskAt U a t₀ n)
theorem refused [Data α] (e : Abort) {j : Code} (he : Ev E v e (sized 5) j 5) (h : Ev E v d (deskAt U a t₀ n) c m) (hn : n ≤ n') :
    Ev E v ((.error e : Except Abort α), d) (res U n' t₀ a) (.pair (.pair (.num 0) j) c) (m + 9) := (refuse he (later h hn)).le (by omega)
/-- A request to a run that exists and whose party is not corrupt. -/
theorem live_ex [Data α] (f : Party P L → Lower P L (Except Abort α × Desk P (stock L))) (hd : Ev lib v d (deskAt U a t₀ n) c m) (hl : Ev lib v ℓ (sized b) c' m')
    (hn : n ≤ n') (h : ∀ z : Held party, d.g.runs ℓ = some z.a → Ex lib 0 (LP P L g γ) (pair v z.w) (f z.a) (res U n' t₀ a) c'' m'') :
    Ex lib 0 (LP P L g γ) v ((d.g.runs ℓ).elim (pure (.error .state, d)) fun r => if r.p ∈ d.g.corrupt then pure (.error .state, d) else f r) (res U n' t₀ a)
      (orElse (ap .get (.comp (nth 2) (.comp (nth 2) c)) c') (.ite (ap .get (.comp (nth 1) (.comp (nth 2) (.comp c .fst))) (.comp (nth 0) (.comp .fst .snd)))
        (.pair (.pair (.num 0) (.num 0)) (.comp c .fst)) c'') (.pair (.pair (.num 0) (.num 0)) c)) (3 * m + m' + m'' + 2 * b + 150) := by
  have key := ex_opt (J := LP P L g γ) (fun o : Option (Party P L) => o.elim (pure (.error .state, d)) fun r => if r.p ∈ d.g.corrupt then pure (.error .state, d) else f r)
    (ev_at (state_runs (get_state hd)) hl) (fun _ => ex_pure (refused (α := α) .state inferInstance hd hn)) fun z hz =>
    ex_if (evMem (h := state_corrupt (get_state (ev_up hd))) (h' := field_p (ev_snd z.ok))) (fun _ => ex_pure (refused .state inferInstance (ev_up hd) hn)) fun _ => h z hz
  exact key.mono (fun _ _ => id) (by omega)
theorem ev_num64 (h : k < 2 ^ 64) : Ev E v k (sized 65) (.num k) 65 := ev_num k 65 (Nat.succ_le_succ (Nat.size_le.2 h))
theorem ev_eq {x y j : ℕ} (h : Ev E v x (sized b) c m) (h' : Ev E v y (sized j) c' m') : Ev E v (x = y) (sized 2) (ap .eq c c') (m + m' + b + j + 2) :=
  (inferInstance : Ev E v (x = y) (sized 2) _ _).le (by omega)
theorem ev_ite {p : Prop} {_ : Decidable p} {x y : α} {s : Rep α} (h : Ev E v p (sized b) c m) (h' : p → Ev E v x s c' m') (h'' : ¬ p → Ev E v y s c'' m'') :
    Ev E v (if p then x else y) s (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ => test_zero) (fun e => by rw [if_pos e]; exact h' e) fun e => by rw [if_neg e]; exact h'' e
theorem upto_sized_ev [Ok P] {x : ℕ} (h : Ev E v x (upto P.cap) c m) : Ev E v x (sized 15) c m :=
  h.as fun _ u => ⟨u.1, u.1 ▸ size_nat (k := 14) ((u.2.trans Ok.cap).trans_lt (by decide))⟩
theorem little_zero : Little 24 (0 : Pair) := ⟨fun _ => by change (code (0 : ℤ)).size ≤ _; decide, fun _ => by change (code (0 : ℤ)).size ≤ _; decide⟩
theorem zero_made : Made 400 fun c => ∀ E v, Ev E v (0 : Pair) (little 24) c 700000 :=
  ⟨_, fun E v => by
    have z : Ev E v (0 : ℤ) (sized 24) (.pair (.num 0) (.num 0)) 3 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
    have x := code_pair (evTable (E := E) (v := v) (n := 5 * 256) (s := fun _ => sized 24) (f := fun _ => (0 : ℤ))
      (h := fun i => (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E _ (0 : ℤ) (sized 24) (.pair (.num 0) (.num 0)) 3))).store
      (evTable (E := E) (v := v) (n := 6 * 256) (s := fun _ => sized 24) (f := fun _ => (0 : ℤ))
      (h := fun i => (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E _ (0 : ℤ) (sized 24) (.pair (.num 0) (.num 0)) 3))).store
    exact (x.as fun _ e => ⟨e, little_zero⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- Zero for the guessed run, and else a draw. -/
theorem secret_ex {l : PMF Pair} {u : ℕ} {s : Code} (hu : u < 2 ^ 64) (hl : Ev lib v ℓ (sized b) c m) (hs : Ex lib 0 (LP P L g γ) v (sample l) (pairOf 24) s (2 ^ 30)) :
    Ex lib 0 (LP P L g γ) v (if ℓ = u then pure 0 else sample l) (little 24) (.ite (ap .eq c (.num u)) zero_made.code (.comp storePair.code s)) (m + b + 2 ^ 30 + 500000) :=
  (ex_if (ev_eq hl (ev_num64 hu)) (fun _ => ex_pure (zero_made.spec lib v)) fun _ => hs.recode (r₁ := little 24) fun z => storePair.spec lib 24 z.a z.w z.ok).mono
    (fun _ _ => id) (by omega)
theorem handle_made (k : ℕ) [NeZero k] (hk : k ≤ 2 ^ 23) : Made 800 fun c => ∀ (P : Params) L g γ v {_ : Fintype (Dig × Vec 6 (ZMod k))},
    Ex lib 0 (LP P L g γ) v (sample (unif (Dig × Vec 6 (ZMod k)))) (both (sized 514) (ring k)) c 300000 := by
  have s : k.size ≤ 24 := Nat.size_le.2 (by omega)
  have : Sized (.num k) 25 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun P L g γ v _ => ?_, ?_⟩
  · have (w : Val) : Up lib w k k (.num k) 25 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, Nat.succ_le_succ s⟩
    have (w : Val) : Ex lib 0 (LP P L g γ) w (sample (unif Dig)) (sized 514) (bytes_fixed 64).code _ := (bytes_fixed 64).spec lib 0 _ _ _ w
    have key : Ex lib 0 (LP P L g γ) v (sample (unif (Dig × Vec 6 (ZMod k)))) (both (sized 514) (table (sized (wd k)))) _ _ := inferInstance
    exact key.mono (fun _ _ => id) (by simp only [wd_eq]; generalize k.size = j at s ⊢; norm_num [size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem store_ring {k : ℕ} [NeZero k] {x : Vec 6 (ZMod k)} (h : Ev E v x (ring k) c m) :
    Ev E v x asCode (.comp (upToBy .snd (.num 0) storeRound) (.pair c (.num (6 * 256)))) (m + 200000) :=
  (h.store (N := 6 * 256)).le (by simp only [wd_eq, show Nat.size (6 * 256) = 11 by decide +kernel]; omega)

/-! ## Commit -/
theorem good_made {r : Party P L} (z : Good r) (h : r.made < P.cap) {e : Nonce P.b} (he : GoodNonce P.T e) :
    Good { r with nonces := update r.nonces r.made (some e), made := r.made + 1 } := by
  refine ⟨z.p, z.list, z.i, z.s, z.opened, ⟨h, z.counts.2⟩, z.ledger, fun j hj => ?_, ?_, fun j x hx => ?_, z.used⟩
  · have hj : r.made + 1 ≤ j := hj
    exact (update_of_ne (by omega) ..).trans (z.tidy j (by omega))
  · have := z.spent
    have e : #{k ∈ range r.made | (update r.nonces r.made (some e) k).isSome} = #{k ∈ range r.made | (r.nonces k).isSome} :=
      congrArg card (filter_congr fun k hk => by rw [update_of_ne (mem_range.1 hk).ne])
    change r.spent.length + #{k ∈ range (r.made + 1) | (update r.nonces r.made (some _) k).isSome} ≤ r.made + 1
    rw [range_add_one, filter_insert]
    split_ifs
    · exact (Nat.add_le_add_left (card_insert_le _ _) _).trans (by omega)
    · omega
  · by_cases u : j = r.made
    · subst u
      obtain rfl : e = x := Option.some.inj ((update_self r.made _ r.nonces).symm.trans hx)
      exact he
    · exact z.nonces j x ((update_of_ne u ..).symm.trans hx)
theorem zero_seed : Ev E v (0 : Seed) asCode (word (List.replicate 48 0)) 386 := code_of_sized (inferInstance : Ev E v (0 : Seed) (sized (8 * 48 + 2)) _ _)
instance : Sized (word (List.replicate 48 0)) 386 := ⟨Sized.out.trans (by simp)⟩
variable (a) in
def committed (u ℓ : ℕ) (d : Desk P (stock L)) (r : Party P L) (o : Opened) (y : Pair) (x : Dig × Pad P.b) : Except Abort (Dig × Pad P.b) × Desk P (stock L) :=
  let body := ShortLived.enc P.b (image a.2 y) + x.2
  (.ok (x.1, body), { d.put ℓ { r with nonces := update r.nonces r.made (some ⟨y, 0, x.1, none⟩), made := r.made + 1 } with
    bodies := update d.bodies (ℓ, r.made) body, noncePads := if ℓ = u then d.noncePads else update d.noncePads (o.kid, r.i, x.1) (some x.2) })
theorem commit_eq (u : ℕ) : coreHost P (stock L) U u a (.commit ℓ) d = (d.g.runs ℓ).elim (pure (.error .state, d)) fun r =>
    if r.p ∈ d.g.corrupt then pure (.error .state, d) else r.opened.elim (pure (.error .state, d)) fun o => if r.made < P.cap then
      (if ℓ = u then pure 0 else sample P.nonce) >>= fun y => committed a u ℓ d r o y <$> sample (unif (Dig × Pad P.b)) else pure (.error .budget, d) := by
  unfold coreHost; dsimp only
  cases d.g.runs ℓ with
  | none => rfl
  | some r =>
    obtain ⟨_, _, _, _, _, _, _, _ | o, _, _, _, _, _, _, _⟩ := r
    · rfl
    · refine if_congr Iff.rfl rfl (if_congr Iff.rfl ?_ rfl)
      unfold committed; split_ifs <;> rfl
theorem committed_made (P : Params) [Ok P] (u : ℕ) (hu : u < 2 ^ 64) : Made 9000 fun c => ∀ L U a t₀ n (d : Desk P (stock L)) ℓ r o y x w u₁ u₂ u₃, ℓ < U →
    r.made < P.cap → Little 24 y → deskAt U a t₀ n d w → party r u₁ → opn o u₂ → both (sized 514) (pad P.b) x u₃ →
    Ev lib (pair (pair (pair (pair (pair (code ℓ) w) u₁) u₂) (code y)) u₃) (committed a u ℓ d r o y x) (res U n t₀ a) c (330000000 + 9 * (code ℓ).size) := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  have hb := (Ok.b (P := P)).2
  apply Exists.intro
  refine ⟨fun L U a t₀ n d ℓ r o y x w u₁ u₂ u₃ hl' lt hy p pr po px => ?_, ?_⟩
  · have pl : sized (code ℓ).size ℓ (code ℓ) := ⟨rfl, le_rfl⟩
    let v := pair (pair (pair (pair (pair (code ℓ) w) u₁) u₂) (code y)) u₃
    have body := ((world_mat (get_world (ev_in (E := lib) (v := v) (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl p))).via (ev_in (E := lib) (v := v) (r := asCode) (x := y) (.comp .snd .fst) 3 rfl rfl)
      fun u _ p z => z ▸ (rounded_made P).spec lib a.2 y u p hy).via (ev_in (E := lib) (v := v) (.comp .snd .snd) 3 rfl px.2) ((addMod (2 ^ P.b) wide_pad).spec lib _ _)
    have key := body.keep (y := committed a u ℓ d r o y x) (r' := res U n t₀ a) (m' := 1000000 + 9 * (code ℓ).size) fun bw hbw => by
      let v' := pair v bw
      have hd := ev_in (E := lib) (v := v') (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl p
      have hl := ev_in (E := lib) (v := v') (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl pl
      have hr := ev_in (E := lib) (v := v') (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl pr
      have hcm := ev_in (E := lib) (v := v') (.comp .fst (.comp .snd .fst)) 5 rfl px.1
      have hpd := ev_in (E := lib) (v := v') (.comp .snd (.comp .snd .fst)) 5 rfl px.2
      have hy' := ev_in (E := lib) (v := v') (r := asCode) (x := y) (.comp .snd (.comp .fst .fst)) 5 rfl rfl
      have hb' := ev_snd (E := lib) (v := v) hbw
      have hm := upto_sized_ev (field_made hr)
      have nx : Ev lib v' (r.made + 1) (sized _) _ _ := inferInstance
      have e : Ev lib v' (some (⟨y, 0, x.1, none⟩ : Nonce P.b)) asCode _ _ :=
        code_some ((code_pair hy' (code_pair zero_seed (code_pair (code_of_sized hcm) (ev_in (x := (none : Option (Binding P.b))) (.num 0) 1 rfl rfl)))).as fun _ => id)
      have r' := ev_set hr (code_op hr) (code_opened hr) (code_key hr) (code_of_sized nx) (code_count hr) (code_answered hr) (code_ledger hr) (code_spent hr)
        (ev_put (code_nonces hr) hm e) (good_made pr.2.2 lt ⟨hy, nofun⟩)
      have put := ev_put (get_noncePads hd) (sized_pair (opn_kid (ev_in (E := lib) (v := v') (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl po)) (sized_pair (field_i hr) hcm))
        (hpd.tag (r' := maybe (pad P.b)) (y := some x.2) 1 fun _ u => ⟨rfl, u⟩)
      have pads : Ev lib v' (if ℓ = u then d.noncePads else update d.noncePads (o.kid, r.i, x.1) (some x.2)) (table (maybe (pad P.b))) _ _ :=
        ev_ite (ev_eq hl (ev_num64 hu)) (fun _ => get_noncePads hd) fun _ => put
      have reply := accept (b := 2 ^ 19) (sized_pair hcm (sized_of_code (store_ring hb') (pad_size hb _)))
        (set_noncePads (set_bodies (put_run hl' hd hl r') (ev_put (get_bodies hd) (sized_pair hl hm) hb')) pads)
      exact reply.le (by norm_num [size_log]; omega)
    exact key.le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On (the number of the run, the desk). -/
theorem commit_made (P : Params) [Ok P] (u : ℕ) (hu : u < 2 ^ 64) : Made 42000 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ w, deskAt U a t₀ n d w →
    Ex lib 0 (LP P L g γ) (pair (code ℓ) w) (coreHost P (stock L) U u a (.commit ℓ) d) (res U n t₀ a) c (2 ^ 31 + 12 * (code ℓ).size) := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  have pw : 2 ^ P.b ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) ((Ok.b (P := P)).2.trans (by decide))
  apply Exists.intro
  refine ⟨fun L g γ U a t₀ n d ℓ w p => ?_, ?_⟩
  · have pl : sized (code ℓ).size ℓ (code ℓ) := ⟨rfl, le_rfl⟩
    rw [commit_eq]
    have key := live_ex (g := g) (γ := γ) (fun r => r.opened.elim (pure (.error .state, d)) fun o => if r.made < P.cap then
        (if ℓ = u then pure 0 else sample P.nonce) >>= fun y => committed a u ℓ d r o y <$> sample (unif (Dig × Pad P.b)) else pure (.error .budget, d))
      (ev_snd (v := code ℓ) p) (ev_fst pl) le_rfl fun r hr => ex_opt (J := LP P L g γ) (fun o : Option Opened => o.elim (pure (.error .state, d)) fun o => if r.a.made < P.cap then
        (if ℓ = u then pure 0 else sample P.nonce) >>= fun y => committed a u ℓ d r.a o y <$> sample (unif (Dig × Pad P.b)) else pure (.error .budget, d))
        (field_opened (ev_snd r.ok)) (fun _ => ex_pure (refused .state inferInstance (ev_in (E := lib) (.comp .snd .fst) 3 rfl p) le_rfl)) fun o ho => by
      let v := pair (pair (pair (code ℓ) w) r.w) o.w
      have hm := upto_sized_ev (field_made (ev_in (E := lib) (v := v) (.comp .snd .fst) 3 rfl r.ok))
      have cap := ev_cap (E := lib) (v := v) P
      have test : Ev lib v (r.a.made < P.cap) (sized 2) _ _ := inferInstance
      exact ex_if test (fun lt => ex_then (secret_ex hu (ev_in (E := lib) (.comp .fst (.comp .fst .fst)) 5 rfl pl) ((Ok.nonce (P := P)).spec _ _ _ _)) fun y =>
        Ex.mapBy ((handle_made (2 ^ P.b) pw).spec P L g γ _) fun x => y.ok.1 ▸ (committed_made P u hu).spec L U a t₀ n d ℓ r.a o.a y.a x.a w _ _ _
          (state_below (get_state (ev_id (E := lib) p)) hr) lt y.ok.2 p r.ok o.ok x.ok) fun _ => ex_pure (refused .budget inferInstance (ev_in (E := lib) (.comp .snd (.comp .fst .fst)) 5 rfl p) le_rfl)
    exact key.mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas.Core
