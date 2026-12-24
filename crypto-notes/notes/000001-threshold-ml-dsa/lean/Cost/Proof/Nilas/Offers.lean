import Cost.Proof.Nilas.Makes
/-! # Offer, Answer and corruption inside `toCore` -/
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

theorem ex_if' {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prop} [Decidable p] {x y : Prog Q R β} {r : Rep β} (h : Ev E v p (sized b) c m) (h' : p → Ex E 0 J v x r c' m')
    (h'' : ¬ p → Ex E 0 J v y r c'' m'') : Ex E 0 J v (if p then x else y) r (.ite c c' c'') (m + max m' m'' + 1) := ex_if h h' h''
/-! ## Offer -/
theorem part_fst [Data α] [Data β] {x : α × β} (h : Ev E v x (sized b) c m) : Ev E v x.1 (sized b) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, by obtain ⟨rfl, l⟩ := u; exact ⟨rfl, le_trans ((Nat.le_add_right _ _).trans (Nat.le_succ _)) l⟩, le_rfl⟩
theorem part_snd [Data α] [Data β] {x : α × β} (h : Ev E v x (sized b) c m) : Ev E v x.2 (sized b) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, by obtain ⟨rfl, l⟩ := u; exact ⟨rfl, le_trans ((Nat.le_add_left _ _).trans (Nat.le_succ _)) l⟩, le_rfl⟩
/-- The test of a committee. On (the key, (the committee, the place)). -/
theorem listed_made (P : Params) [Ok P] : Made 1000 fun c => ∀ E L (pk : (stock L).PK) (C : Committee (stock L).PK) (i : ℕ),
    Ev E (pair (code pk) (code (C, i))) (C.Ok ∧ C.t = P.T ∧ C.key i = some pk) (sized 2) c (2 ^ 20 + 400 * (code (C, i)).size) := by
  have : Sized (.num (2 ^ 64)) 66 := ⟨by decide +kernel⟩
  apply Exists.intro
  refine ⟨fun E L pk C i => ?_, ?_⟩
  · let v := pair (code pk) (code (C, i)); let B := (code (C, i)).size
    have x : Ev E v ((C.t, C.n, C.last, C.keys), i) (sized B) .snd 1 := ev_snd ⟨rfl, le_rfl⟩
    have ht := part_fst (part_fst x); have hn := part_fst (part_snd (part_fst x)); have hz := part_fst (part_snd (part_snd (part_fst x)))
    have hk := part_snd (part_snd (part_snd (part_fst x))); have hi := part_snd x
    dsimp only at ht hn hz hk hi
    have two := ev_num (E := E) (v := v) 2 3; have big := ev_num (E := E) (v := v) (2 ^ 64) 66 (by decide +kernel); have top := ev_num (E := E) (v := v) 128 9
    have t1 : Ev E v (2 ≤ C.t) (sized 2) _ _ := inferInstance
    have t2 : Ev E v (C.t ≤ C.n) (sized 2) _ _ := inferInstance
    have t3 : Ev E v (C.n ≤ 128) (sized 2) _ _ := inferInstance
    have t4 : Ev E v (C.last < 2 ^ 64) (sized 2) _ _ := inferInstance
    have ok := t1.andThen fun _ => t2.andThen fun _ => t3.andThen fun l => t4.andThen fun _ =>
      ev_length (hk.as fun _ u => u.1 ▸ (many_of_code C.keys (u.1 ▸ u.2)).1) (hn.tight (size_nat (k := 8) (by omega))) l
    have key := ok.andThen (p' := C.t = P.T ∧ C.key i = some pk) fun l => (ev_eq ht (ev_T P)).andThen fun _ => by
      have ks : Ev E v C.keys (many (sized (2 ^ 18)) 128) _ _ := hk.as fun _ u => u.1 ▸ many_bound (by omega) fun y _ => size_instance y
      have one := ev_num (E := E) (v := v) 1 2
      have hp : Ev E v pk (sized (2 ^ 18)) .fst 1 := ev_fst ⟨rfl, size_instance pk⟩
      have at' : Ev E v C.keys[i - 1]? (maybe (sized (2 ^ 18))) _ _ := inferInstance
      have zero : Ev E v (i = 0) (sized 2) _ _ := ev_eq hi (ev_num 0 1)
      have both : Ev E v (C.key i) _ _ _ := ev_ite zero (fun _ => evNone) fun _ => at'
      exact Ev.caseOption (fun o => o = some pk) both (ev_false nofun) fun z => by
        have := ev_snd (E := E) (v := v) z.ok; have := ev_up (u := z.w) hp
        exact (inferInstance : Ev E (pair v z.w) (z.a = pk) (sized 2) _ _).test (by simp)
    refine key.le ?_
    repeat grw [max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)]
    omega
  · exact Sized.out.trans (by decide +kernel)
variable (a) in
def offered (u ℓ : ℕ) (d : Desk P (stock L)) (p : ℕ) (C : Committee (stock L).PK) (i : ℕ) (h : Dig) (s : Pair) (x : Dig × Vec 6 Fq) :
    Except Abort (Dig × Vec 6 Fq) × Desk P (stock L) :=
  let body := image a.2 s + x.2
  let r : Party P L := ⟨p, C, h, i, s, 0, x.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
  let g : State P (stock L) := { d.g with runs := update d.g.runs ℓ (some r), next := ℓ + 1 }
  let pads := if ℓ = u then d.sharePads else update d.sharePads (h, i, x.1) (some x.2)
  (.ok (x.1, body), { d with g := g, body := update d.body ℓ body, sharePads := pads })
theorem offer_eq (u p : ℕ) (C i) : coreHost P (stock L) U u a (.offer p C i) d = d.g.keys[p]?.elim (pure (.error .malformed, d)) fun k =>
    if p ∉ d.g.corrupt ∧ C.Ok ∧ C.t = P.T ∧ C.key i = some k.1 then priv P (stock L) (.list C) >>= fun h =>
      if U ≤ d.g.next then pure (.error .state, { d with g := { d.g with next := d.g.next + 1 } }) else
        (if d.g.next = u then pure 0 else sample P.share) >>= fun s => offered a u d.g.next d p C i h s <$> sample (unif (Dig × Vec 6 Fq))
    else pure (.error .malformed, d) := by
  unfold coreHost; dsimp only
  cases d.g.keys[p]? with
  | none => rfl
  | some k =>
    refine if_congr Iff.rfl (congrArg (Prog.bind _) (funext fun h => if_congr Iff.rfl rfl ?_)) rfl
    unfold offered; split_ifs <;> rfl
theorem offered_made (U u : ℕ) (hU : U < 2 ^ 64) (hu : u < 2 ^ 64) : Made 7500 fun c => ∀ (P : Params) L a t₀ n (d : Desk P (stock L)) p C i h s x w u₁ u₂, d.g.next < U →
    p < 2 ^ 32 → C.Ok → C.t = P.T → 1 ≤ i ∧ i ≤ 128 → Little 24 s → deskAt U a t₀ n d w → both (sized 514) (vec 6) x u₂ →
    Ev lib (pair (pair (pair (pair (pair (code (p, C, i)) w) u₁) (code h)) (code s)) u₂) (offered a u d.g.next d p C i h s x) (res U n t₀ a) c 320000000 := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  have : Sized (quote (code fun _ : Fin 128 => (0 : ℕ))) 257 := ⟨(size_quote _).trans_le (by decide +kernel)⟩
  apply Exists.intro
  refine ⟨fun P L a t₀ n d p C i h s x w u₁ u₂ lt hp hC hT hi hs pd px => ?_, ?_⟩
  · let v := pair (pair (pair (pair (pair (code (p, C, i)) w) u₁) (code h)) (code s)) u₂
    have body := ((world_mat (get_world (ev_in (E := lib) (v := v) (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl pd))).via (evAfter (v := v) (c' := .comp .snd .fst) (k := 3) (loadPair.spec lib 24 s hs) rfl)
      ((image_wide 24).spec lib _ _)).via (ev_in (E := lib) (v := v) (.comp .snd .snd) 3 rfl px.2) ((addMod q wd_q).spec lib _ _)
    have key := body.keep (y := offered a u d.g.next d p C i h s x) (r' := res U n t₀ a) (m' := 1000000) fun bw hbw => by
      let v' := pair v bw
      have hd := ev_in (E := lib) (v := v') (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl pd
      have hl : Ev lib v' d.g.next (sized 65) _ _ := (state_next (get_state hd)).as fun _ e =>
        ⟨e.1.trans (congrArg num (min_eq_left lt.le)), e.1 ▸ size_nat (k := 64) ((min_le_right _ _).trans_lt hU)⟩
      have hp' := ev_in (E := lib) (v := v') (r := asCode) (x := p) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl rfl
      have hC' := ev_in (E := lib) (v := v') (r := asCode) (x := C) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 rfl rfl
      have hi' := ev_in (E := lib) (v := v') (r := sized 9) (x := i) (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 rfl ⟨rfl, size_nat (x := i) (k := 8) (by omega)⟩
      have hh := ev_in (E := lib) (v := v') (r := sized 514) (x := h) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl ⟨rfl, dig_size h⟩
      have hs' := ev_in (E := lib) (v := v') (r := asCode) (x := s) (.comp .snd (.comp .fst .fst)) 5 rfl rfl
      have hcm := ev_in (E := lib) (v := v') (.comp .fst (.comp .snd .fst)) 5 rfl px.1
      have hpd := ev_in (E := lib) (v := v') (.comp .snd (.comp .snd .fst)) 5 rfl px.2
      have hb' := ev_snd (E := lib) (v := v) hbw
      have z {β : Type} [Data β] (y : β) (e : code y = num 0) : Ev lib v' y asCode (.num 0) 1 := ev_in (.num 0) 1 rfl e.symm
      have led : Ev lib v' (fun _ : Fin 128 => (0 : ℕ)) asCode (quote (code fun _ : Fin 128 => (0 : ℕ))) 257 :=
        ⟨_, _, run_quote _ _ _, rfl, by decide +kernel⟩
      let r : Party P L := ⟨p, C, h, i, s, 0, x.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
      have hr : Ev lib v' r party _ _ := ((code_pair hp' (code_pair hC' (code_pair (code_of_sized hh) (code_pair (code_of_sized hi') (code_pair hs' (code_pair zero_seed
        (code_pair (code_of_sized hcm) (code_pair (z (none : Option Opened) rfl) (code_pair (z (none : Option (Vec 6 Fq)) rfl) (code_pair (z (0 : ℕ) rfl)
          (code_pair (z (0 : ℕ) rfl) (code_pair (z (0 : ℕ) rfl) (code_pair led (z ([] : List (Nonce P.b)) rfl)))))))))))))).two (z (0 : ℕ) rfl)).as
        fun _ ⟨_, _, e, e₁, e₂⟩ => by
          subst e e₁ e₂
          exact ⟨rfl, fun _ => get_zero _, hp, ⟨hC, hT⟩, hi, hs, nofun, ⟨Nat.zero_le _, Nat.zero_le _, le_rfl⟩, fun _ => Nat.zero_le _, fun _ _ => rfl,
            by simp [r], nofun, nofun⟩
      have nx : Ev lib v' (d.g.next + 1) (sized _) _ _ := inferInstance
      have st := state_set (lg := d.g.log) (j := d.g.next + 1) (get_state hd) (ev_put (state_runs (get_state hd)) hl
        (hr.tag (r' := maybe party) (y := some r) 1 fun _ u => ⟨rfl, u⟩)) (nx.as fun _ e => ⟨e.1.trans (congrArg num (min_eq_left lt).symm), min_le_right _ _⟩)
        (update_below pd.1.2.2.2.2.1.2.2.2.2 lt)
      have put := ev_put (get_sharePads hd) (sized_pair hh (sized_pair hi' hcm)) (hpd.tag (r' := maybe (vec 6)) (y := some x.2) 1 fun _ u => ⟨rfl, u⟩)
      have pads : Ev lib v' (if d.g.next = u then d.sharePads else update d.sharePads (h, i, x.1) (some x.2)) (table (maybe (vec 6))) _ _ :=
        ev_ite (ev_eq hl (ev_num64 hu)) (fun _ => get_sharePads hd) fun _ => put
      have reply := accept (b := 2 ^ 19) (sized_pair hcm (sized_of_code (store_ring hb') (vec_size _)))
        (set_sharePads (set_body (set_state hd st) (ev_put (get_body hd) hl hb')) pads)
      exact reply.le (by decide +kernel)
    exact key.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (a U) in
def seated (u : ℕ) (d : Desk P (stock L)) (p : ℕ) (C : Committee (stock L).PK) (i : ℕ) (h : Dig) : Lower P L (Except Abort (Dig × Vec 6 Fq) × Desk P (stock L)) :=
  if U ≤ d.g.next then pure (.error .state, { d with g := { d.g with next := d.g.next + 1 } }) else
    (if d.g.next = u then pure 0 else sample P.share) >>= fun s => offered a u d.g.next d p C i h s <$> sample (unif (Dig × Vec 6 Fq))
theorem seated_made (P : Params) [Ok P] (U u : ℕ) (hU : U < 2 ^ 64) (hu : u < 2 ^ 64) : Made 40000 fun c => ∀ L g γ a t₀ n (d : Desk P (stock L)) p C i h w u₁,
    p < 2 ^ 32 → C.Ok → C.t = P.T → 1 ≤ i ∧ i ≤ 128 → deskAt U a t₀ n d w →
    Ex lib 0 (LP P L g γ) (pair (pair (pair (code (p, C, i)) w) u₁) (code h)) (seated U a u d p C i h) (res U n t₀ a) c 1500000000 := by
  have : Sized (.num u) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hu)⟩
  have : Sized (.num U) 65 := ⟨Nat.succ_le_succ (Nat.size_le.2 hU)⟩
  apply Exists.intro
  refine ⟨fun L g γ a t₀ n d p C i h w u₁ hp hC hT hi pd => ?_, ?_⟩
  · let v := pair (pair (pair (code (p, C, i)) w) u₁) (code h)
    have hd := ev_in (E := lib) (v := v) (.comp .snd (.comp .fst .fst)) 5 rfl pd
    have hn : Ev lib v (min d.g.next U) (sized 65) _ _ := (state_next (get_state hd)).as fun _ e =>
      ⟨e.1, e.1 ▸ size_nat (k := 64) ((min_le_right _ _).trans_lt hU)⟩
    have top := ev_num64 (E := lib) (v := v) hU
    have full := (inferInstance : Ev lib v (U ≤ min d.g.next U) (sized 2) _ _).test (p' := U ≤ d.g.next) (by simp)
    have stay (l : U ≤ d.g.next) := hd.as (e' := { d with g := { d.g with next := d.g.next + 1 } }) (r' := deskAt U a t₀ n) fun _ u =>
      ⟨⟨u.1.1, u.1.2.1, u.1.2.2.1, u.1.2.2.2.1, ⟨u.1.2.2.2.2.1.1, u.1.2.2.2.2.1.2.1, u.1.2.2.2.2.1.2.2.1, u.1.2.2.2.2.1.2.2.2.1.trans
        (congrArg num ((min_eq_right l).trans (min_eq_right (l.trans (Nat.le_succ _))).symm)), u.1.2.2.2.2.1.2.2.2.2⟩, u.1.2.2.2.2.2⟩, u.2⟩
    have key := ex_if' (r := res U n t₀ a) full (fun l => ex_pure (refused .state inferInstance (stay l) le_rfl)) fun l =>
      ex_then (f := fun s => offered a u d.g.next d p C i h s <$> sample (unif (Dig × Vec 6 Fq)))
        (secret_ex (g := g) (γ := γ) hu (hn.as (e' := d.g.next) fun _ e => by rwa [min_eq_left (le_of_not_ge l)] at e) ((Ok.share (P := P)).spec _ _ _ _)) fun s =>
        Ex.mapBy ((handle_made q (by decide)).spec P L g γ _) fun x => s.ok.1 ▸ (offered_made U u hU hu).spec P L a t₀ n d p C i h s.a x.a w _ _ (lt_of_not_ge l)
          hp hC hT hi s.ok.2 pd x.ok
    exact key.mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas.Core
