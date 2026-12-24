import Cost.Proof.Range.TurnBase
/-! # What a step of the forger for lists sends below -/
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
variable {P : Pool} [Sound P] {κ : Fin P.G.U} {S : Finset (Party P.G)} {y : Rates} {a : Rho × Mat} {s : State (P.at κ S).G} {n : RangeKeys.Lists.Notes P.H}
  {z t v : Val} {l : Spot P} {W : ℕ} {c c' c'' : Code} {m m' m'' : ℕ}

/-! ## The input -/
abbrev inp (z : Val) (l : Spot P) (t : Val) : Val := pair z (pair (code l) t)
abbrev chartIn : Code := .comp .fst .fst
abbrev worldIn : Code := .comp .fst (.comp .snd .fst)
abbrev stateIn : Code := .comp .fst (.comp .snd (.comp .snd .fst))
abbrev notesIn : Code := .comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))
abbrev sessionIn : Code := .comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))
abbrev partyIn : Code := .comp .fst .snd
abbrev fieldIn : Code := .comp .snd .snd
abbrev nameIn : Code := .pair sessionIn partyIn
omit [Sound P] in
theorem in_chart (h : hub κ S W a s n z) : Ev lib (inp z l t) () (chart κ S) chartIn 3 := rd _ _ h.1
omit [Sound P] in
theorem in_state (h : hub κ S W a s n z) : Ev lib (inp z l t) s (full (P.at κ S) W) stateIn 7 := rd _ _ h.2.2.1
omit [Sound P] in
theorem in_notes (h : hub κ S W a s n z) : Ev lib (inp z l t) n (noted (P := P)) notesIn 9 := rd _ _ h.2.2.2.1
omit [Sound P] in
theorem in_session (h : hub κ S W a s n z) : Ev lib (inp z l t) κ asCode sessionIn 9 := rd _ _ h.2.2.2.2
theorem in_party : Ev lib (inp z l t) l (sized 8) partyIn 3 := rd _ _ ⟨rfl, size_party (F := P.form) l⟩
theorem in_name (h : hub κ S W a s n z) : Ev lib (inp z l t) (κ, l) (sized 523) nameIn 13 :=
  sized_of_code (code_pair (in_session h) (code_of_sized in_party)) (size_pair (F := P.form) κ l)
omit [Sound P] in
theorem ev_nothing : Ev lib v (⟨0, 0, 0⟩ : Got P.H) (got (P := P)) (.num 0) 1 := rd _ _ got_zero
abbrev tellCode (c c' c'' : Code) : Code := .comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 2) (.pair (.comp .fst c') (.pair (ap .get (.comp .fst c) (.comp .snd c')) c'')))))
theorem ex_light {x : Ask P.inner.G} (hn : Range.Neat (.ask κ (moved κ S l) x : Move P.inner.G)) (hl : heavy (.base (.ask κ (moved κ S l) x) : Down P) = false)
    (h₀ : Ev lib v () (chart κ S) c m) (h₁ : Ev lib v (κ, l) (sized 523) c' m') (h₂ : Ev lib v x asCode c'' m'') (e : (code x).size ≤ y.W + 2 ^ 22 + 2 ^ 21) :
    Ex lib 0 (port P y) v (tell (X := P.Y) (P.list κ S) κ l x : Low P (Option x.Value)) asCode (tellCode c c' c'') (m + 2 * m' + m'' + 50 + y.move) :=
  (ex_tell hn h₀ (code_of_sized h₁) (sized_of_code h₂ e)).mono (fun _ _ u => u.1) (by rw [hl, if_neg Bool.false_ne_true]; omega)
theorem ex_heavy {x : Ask P.inner.G} (hn : Range.Neat (.ask κ (moved κ S l) x : Move P.inner.G))
    (h₀ : Ev lib v () (chart κ S) c m) (h₁ : Ev lib v (κ, l) (sized 523) c' m') (h₂ : Ev lib v x asCode c'' m'') (e : (code x).size ≤ y.W + 2 ^ 22 + 2 ^ 21) :
    Ex lib 0 (port P y) v (tell (X := P.Y) (P.list κ S) κ l x : Low P (Option x.Value))
      (fun (r : Option x.Value) w => w = code r ∧ Shows (.ask κ (moved κ S l) x : Move P.inner.G) r) (tellCode c c' c'') (m + 2 * m' + m'' + 50 + y.move + y.f') :=
  (ex_tell hn h₀ (code_of_sized h₁) (sized_of_code h₂ e)).mono (fun _ _ u => u) (by split_ifs <;> omega)
omit [Sound P] in
/-- A step whose reply is dropped. -/
theorem ex_drop {β : Type} {p : Low P β} {r : Rep β} (h : Ex lib 0 (port P y) v p r c m) :
    Ex lib 0 (port P y) v ((fun _ => (⟨0, 0, 0⟩ : Got P.H)) <$> p) (got (P := P)) (.comp (.num 0) (.pair .id c)) (m + 4) := Ex.mapBy h fun _ => ev_nothing
abbrev any {β : Type} : Rep β := fun _ _ => True
omit [Sound P] in
theorem ex_none {β : Type} : Ex lib 0 (port P y) v (pure none : Low P (Option β)) any (.num 0) 1 := ex_pure (rd _ _ trivial)
omit [Sound P] in
theorem ex_any {β : Type} {p : Low P β} {r : Rep β} (h : Ex lib 0 (port P y) v p r c m) : Ex lib 0 (port P y) v p any c m := h.mono (fun _ _ _ => trivial) le_rfl
instance (priority := 1300) : Sized (.num P.form.G.f) 7 := sized_num' ((few (F := P.form)).trans_lt (by decide))
/-- The bound on each step. -/
abbrev ahead (P : Pool) (y : Rates) : ℕ := P.Λ * y.lot + (2 ^ 39 + 2 ^ 38 + 2 ^ 37) + (P.N + 1) * y.move + y.f'
theorem move_le : y.move ≤ (P.N + 1) * y.move := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
abbrev L₀ (κ : Fin P.G.U) (S : Finset (Party P.G)) := P.list κ S

/-! ## Dealings and spare lots -/
variable (P) in
theorem deal_ahead : Made 600 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) t, hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l t) (forward (X := P.Y) (P.list κ S) a s κ l n .deal : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l t h => ?_, ?_⟩
  · have test := ev_and (ev_not (ev_filled (in_chart (l := l) (t := t) h) in_party)) (ev_not (ev_dealt (in_state h) (in_name h)))
    have yes := Ex.mapBy (f := fun o => ((⟨0, 0, 0⟩ : Got P.H), update n κ (update (n κ) l o))) (r' := both (got (P := P)) (noted (P := P)))
      (ex_heavy (y := y) (x := .deal) trivial (in_chart (l := l) (t := t) h) (in_name h) (rd (.pair (.num 0) (.num 0)) 3 rfl) (le_trans (show 3 ≤ 2 ^ 21 by decide) (Nat.le_add_left ..)))
      fun o => ev_both ev_nothing ((ev_update (f := fun e : Fin P.G.U × Party P.G => n e.1 e.2) (r := asCode) (ev_left (rd (v := inp z l t) (r := table asCode) (x := fun e : Fin P.G.U × Party P.G => n e.1 e.2) notesIn 9 h.2.2.2.1) _) (ev_left (in_name h) _) (rd (r := asCode) .snd 1 o.ok.1)).as fun _ u => by
        have e := update_pair (F := P.form) (κ := κ) (l := l) n o.a
        exact fun i => (u i).trans (congrArg code (congrFun e i).symm))
    have := move_le (P := P) (y := y)
    exact (ex_if test (fun _ => yes) fun _ => ex_pure (ev_both ev_nothing (in_notes h))).mono (fun _ _ => id) (by unfold ahead; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem spares_ahead (h1 : FirstCode P) : Made 1300 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) t, hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l t) (forward (X := P.Y) (P.list κ S) a s κ l n .spares : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  have : Sized h1.code 1000 := ⟨(Exists.choose_spec h1).2⟩
  apply Exists.intro
  refine ⟨fun y κ S a s n z l t h => ?_, ?_⟩
  · let f (o : Option (Spot P)) : Low P (Got P.H × RangeKeys.Lists.Notes P.H) := o.elim (pure (⟨0, 0, 0⟩, n)) fun j =>
      (fun w => (⟨w.getD 0, 0, 0⟩, n)) <$> tell (X := P.Y) (P.list κ S) κ j .spares
    have first := evAfter (v := inp z l t) (c' := .pair .fst partyIn) (k := 5) (h1.spec κ S y.W a s n z l h) rfl
    have := move_le (P := P) (y := y)
    exact (Ex.caseOption f first (ex_pure (ev_both ev_nothing (in_notes h))) fun j => Ex.mapBy (f := fun w => ((⟨w.getD 0, 0, 0⟩ : Got P.H), n))
      (ex_heavy (y := y) (l := j.a) (x := .spares) trivial (ev_left (in_chart h) _) (sized_of_code (code_pair (ev_left (in_session h) _) (code_of_sized (ev_snd j.ok))) (size_pair (F := P.form) κ j.a))
        (rd (.pair (.num 4) (.num 0)) 6 rfl) (le_trans (show 6 ≤ 2 ^ 21 by decide) (Nat.le_add_left ..)))
      fun o => ev_both (rd (r := got (P := P)) (w := pair o.w (num 0)) (.pair .snd (.num 0)) 3 ⟨⟨o.a, o.ok.1, rfl, o.ok.2⟩, ⟨none, rfl, rfl⟩, none, rfl, rfl⟩) (ev_left (ev_left (in_notes h) _) _)).mono
      (fun _ _ => id) (by unfold ahead; omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The other requests, at places that are not filled -/
theorem ex_unless {p : Low P (Got P.H)} {d : Decidable ((P.list κ S).Filled l)} (h : hub κ S y.W a s n z) (h' : Ex lib 0 (port P y) (inp z l t) p (got (P := P)) c m) :
    Ex lib 0 (port P y) (inp z l t) ((·, n) <$> @ite _ ((P.list κ S).Filled l) d (pure ⟨0, 0, 0⟩) p) (both (got (P := P)) (noted (P := P)))
      (.comp (.pair .snd (.comp notesIn .fst)) (.pair .id (.ite (.ite (.ite (ap .sub (.num P.form.G.f) (ap .get (.comp .fst chartIn) partyIn)) (.num 0) (.num 1)) (.num 0) (.num 1)) (.num 0) c)))
      (m + 100) :=
  (Ex.mapBy (f := (·, n)) (ex_if (ev_filled (in_chart h) in_party) (fun _ => ex_pure ev_nothing) fun _ => h') fun o => ev_both (ev_snd o.ok) (ev_left (in_notes h) _)).mono
    (fun _ _ => id) (by omega)
theorem digests_size (f : Fin P.Λ → Dig) : (code f).size ≤ 2 ^ 22 + 2 ^ 15 :=
  (size_fn fun i => Nilas.dig_size (f i)).trans (by have := (ranges (F := P.form)).2.2.2.1; change P.form.Λ * 515 + 1 ≤ _; omega)
def giving (κ : Fin P.G.U) (S : Finset (Party P.G)) (l i : Spot P) (o : Fin P.form.Λ → Dig × Cover (P.at κ S).G) : Low P (Option Unit) :=
  tell (X := P.Y) (P.list κ S) κ l (.give (moved κ S i) fun b => (o b).1)
theorem take_ahead (hR : RouteCode P.form) : Made 75000 fun c => ∀ (y : Rates) κ S a s n z (l i : Spot P), hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l (code i)) (forward (X := P.Y) (P.list κ S) a s κ l n (.take i) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  have : Sized hR.code (2 ^ 16) := ⟨(Exists.choose_spec hR).2⟩
  have hΛ : P.form.Λ ≤ 8192 := (ranges (F := P.form)).2.2.2.1
  apply Exists.intro
  refine ⟨fun y κ S a s n z l i h => ?_, ?_⟩
  · let v := inp z l (code i)
    have hi : Ev lib v i (sized 8) fieldIn 3 := rd _ _ ⟨rfl, size_party (F := P.form) i⟩
    have test := ev_and (ev_not (ev_bad' (in_state h) hi)) (ev_dealt (in_state h) (sized_of_code (code_pair (in_session h) (code_of_sized hi)) (size_pair (F := P.form) κ i)))
    have lot (b : Fin P.form.Λ) : Ex lib 0 (port P y) (pair v (code b)) (ownCode (X := P.Y) (P.list κ S) (sealed (G := (P.at κ S).G) a.2 (κ, i, b)) : Low P _) (sized 69701)
        (ownBy hR.code (.comp (sealed_made P.form).code (.pair (.comp worldIn .fst) (.pair (.comp sessionIn .fst) (.pair (.comp fieldIn .fst) .snd)))) (.comp chartIn .fst)) (y.lot + 100) := by
      have e := (sealed_made P.form).spec (V := P.at κ S) (y.γ + 2 ^ 11 + 2 ^ 11) (y.α + 2 ^ 11 + 2 ^ 11) (y.δ + 2 ^ 11 + 2 * (y.β + 2 ^ 11) + 2 ^ 31) a _ (κ, i, b) h.2.1
      rw [Common.via_self] at e
      exact (ex_own hR (ev_left (in_chart h) _) (e.after (v := pair v (code b)) (c' := .pair (.comp worldIn .fst) (.pair (.comp sessionIn .fst) (.pair (.comp fieldIn .fst) .snd))) (k := 27)
        (by rw [show code (κ, i, b) = pair z.snd.snd.snd.snd (pair (code i) (code b)) by rw [h.2.2.2.2]; rfl]; rfl))).mono
        (fun r w u => ⟨u, by rw [show w = code r from u]; exact sealed_size (F := P.form) r⟩) (by simp only [Rates.lot]; omega)
    have give := ex_then (r' := any) (f := giving κ S l i)
      (ex_coded (N := 8192) hΛ lot) fun o => by
        have g := ev_load (E := lib) (v := pair v o.w) (N := 8192) hΛ (rd (r := asCode) (x := o.a) .snd 1 o.ok.1)
        exact Nilas.ex_keep g fun w hw => by
          have d := Seeds.ev_coded (E := lib) (v := pair (pair v o.w) w) (f := fun b => (o.a b).1) hΛ fun b =>
            ev_part (ev_get (rd (.comp .snd .fst) 3 hw) (rd (r := sized 14) .snd 1 ⟨rfl, size_lot (F := P.form) b⟩)) .fst 1
          exact ex_any (p := giving κ S l i o.a) (r := asCode) (ex_light (y := y) (x := .give (moved κ S i) fun b => (o.a b).1) trivial rfl (ev_left (ev_left (in_chart h) _) _) (ev_left (ev_left (in_name h) _) _)
            ((code_pair (x := (2 : ℕ)) (rd (.num 2) 3 rfl) (code_pair (code_of_sized (ev_moved (ev_left (ev_left (in_chart h) _) _) (ev_left (ev_left hi _) _))) d)).as fun _ u => u) (by
              have := digests_size (P := P) fun b => (o.a b).1; have := size_party (F := P.form) (moved κ S i)
              change (pair (num 2) (pair (code (moved κ S i)) (code fun b => (o.a b).1))).size ≤ _
              simp only [Val.size, show Nat.size 2 = 2 by decide]; omega))
    have take := ex_any (ex_heavy (y := y) (x := .take (moved κ S i)) trivial (in_chart h) (in_name h)
      ((code_pair (x := (1 : ℕ)) (rd (.num 1) 2 rfl) (code_of_sized (ev_moved (in_chart h) hi))).as fun _ u => u) (by
        have := size_party (F := P.form) (moved κ S i)
        change (pair (num 1) (code (moved κ S i))).size ≤ _; simp only [Val.size, Nat.size_one]; omega))
    have := move_le (P := P) (y := y)
    have := Nat.mul_le_mul_right (1 + 3 + 1 + 2 * 14 + 2 + 1 + 1 + 240) hΛ
    exact (ex_unless h (ex_drop (ex_if test (fun _ => ex_if (ev_filled (in_chart h) hi) (fun _ => give) fun _ => take) fun _ => ex_none))).mono (fun _ _ => id)
      (by simp only [s8192, ahead] at *; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
theorem give_ahead : Made 600 fun c => ∀ (y : Rates) κ S a s n z (l i : Spot P) cm, (code (i, cm)).size ≤ y.W → hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l (code (i, cm))) (forward (X := P.Y) (P.list κ S) a s κ l n (.give i cm) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l i cm hW h => ?_, ?_⟩
  · have hi : Ev lib (inp z l (code (i, cm))) i (sized 8) (.comp .fst fieldIn) 5 := rd _ _ ⟨rfl, size_party (F := P.form) i⟩
    have give := ex_any (ex_light (y := y) (x := .give (moved κ S i) cm) trivial rfl (in_chart h) (in_name h)
      ((code_pair (x := (2 : ℕ)) (rd (.num 2) 3 rfl) (code_pair (code_of_sized (ev_moved (in_chart h) hi)) (rd (x := cm) (.comp .snd fieldIn) 5 rfl))).as fun _ u => u) (by
        have := digests_size (P := P) cm; have := size_party (F := P.form) (moved κ S i)
        change (pair (num 2) (pair (code (moved κ S i)) (code cm))).size ≤ _
        simp only [Val.size, show Nat.size 2 = 2 by decide]; omega))
    have := move_le (P := P) (y := y)
    exact (ex_unless h (ex_drop (ex_if (ev_bad' (in_state h) hi) (fun _ => give) fun _ => ex_none))).mono (fun _ _ => id) (by unfold ahead; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem echoDeal_ahead (hM : MovedCode P) : Made 1500 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) (d : Deal (P.at κ S).G), Tidy d → (code d).size ≤ y.W → hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l (code d)) (forward (X := P.Y) (P.list κ S) a s κ l n (.echoDeal d) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l d ht hW h => ?_, ?_⟩
  · have e := evAfter (v := inp z l (code d)) (c' := .pair chartIn fieldIn) (k := 7) (hM.1.spec κ S _ d h.1) rfl
    obtain ⟨_, _, -, ⟨rfl, sz⟩, -⟩ := e.out
    have := move_le (P := P) (y := y)
    exact (ex_unless h (ex_drop (ex_light (y := y) (x := .echoDeal (movedDeal (P.list κ S) d)) (tidy_moved κ S ht) rfl (in_chart h) (in_name h)
      ((code_pair (x := (3 : ℕ)) (rd (.num 3) 3 rfl) (e.as fun _ u => u.1)).as fun _ u => u) (by
        change (pair (num 3) (code (movedDeal (P.list κ S) d))).size ≤ _
        simp only [Val.size, show Nat.size 3 = 2 by decide]; omega)))).mono (fun _ _ => id) (by unfold ahead; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem echoPlan_ahead (hM : MovedCode P) : Made 8500 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) (π : Plan (P.at κ S).G), Tidy π.deal → (code π).size ≤ y.W → hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l (code π)) (forward (X := P.Y) (P.list κ S) a s κ l n (.echoPlan π) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l π ht hW h => ?_, ?_⟩
  · have e := evAfter (v := inp z l (code π)) (c' := .pair chartIn fieldIn) (k := 7) (hM.2.spec κ S _ π h.1) rfl
    obtain ⟨_, _, -, ⟨rfl, sz⟩, -⟩ := e.out
    have test := (code_of_sized (in_name (l := l) (t := code π) h)).via ((rd (r := asCode) (x := π.deal) (.comp .fst fieldIn) 5 rfl).two (in_state h)) fun _ _ p ⟨_, _, e₁, p₁, p₂⟩ => by
      subst e₁ p p₁; exact (holdsDeal_made P.form).spec lib y.W s _ κ l π.deal p₂ ht
    have tl := ex_any (ex_light (y := y) (x := .echoPlan (movedPlan (P.list κ S) π)) (tidy_moved κ S ht) rfl (in_chart h) (in_name h)
      ((code_pair (x := (5 : ℕ)) (rd (.num 5) 4 rfl) (e.as fun _ u => u.1)).as fun _ u => u) (by
        change (pair (num 5) (code (movedPlan (P.list κ S) π))).size ≤ _
        simp only [Val.size, show Nat.size 5 = 3 by decide]; omega))
    have := move_le (P := P) (y := y)
    exact (ex_unless h (ex_drop (ex_if test (fun _ => tl) fun _ => ex_none))).mono (fun _ _ => id) (by unfold ahead; omega)
  · exact Sized.out.trans (by decide +kernel)
omit [Sound P] in
theorem got_ops {o : Option (Fin P.H.D → Fin 17 → Fq)} : Ev lib (pair v (code o)) (⟨0, o.getD 0, 0⟩ : Got P.H) (got (P := P)) (.pair (.num 0) (.pair .snd (.num 0))) 5 :=
  rd _ _ ⟨⟨none, rfl, rfl, nofun⟩, ⟨o, rfl, rfl⟩, none, rfl, rfl⟩
omit [Sound P] in
theorem got_z {o : Option (Vec 5 Fq)} : Ev lib (pair v (code o)) (⟨0, 0, o.getD 0⟩ : Got P.H) (got (P := P)) (.pair (.num 0) (.pair (.num 0) .snd)) 5 :=
  rd _ _ ⟨⟨none, rfl, rfl, nofun⟩, ⟨none, rfl, rfl⟩, o, rfl, rfl⟩
variable (P) in
theorem openKey_ahead : Made 500 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) t, hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l t) (forward (X := P.Y) (P.list κ S) a s κ l n .openKey : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l t h => ?_, ?_⟩
  · have := move_le (P := P) (y := y)
    exact (ex_unless h (Ex.mapBy (f := fun o => (⟨0, o.getD 0, 0⟩ : Got P.H)) (ex_light (y := y) (x := .openKey) trivial rfl (in_chart h) (in_name h) (rd (.pair (.num 6) (.num 0)) 6 rfl)
      (le_trans (show 6 ≤ 2 ^ 21 by decide) (Nat.le_add_left ..))) fun ⟨o, _, e⟩ => by subst e; exact got_ops)).mono (fun _ _ => id) (by unfold ahead; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
theorem vouch_ahead : Made 6500 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) ops terms, (code (ops, terms)).size ≤ y.W → hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l (code (ops, terms))) (forward (X := P.Y) (P.list κ S) a s κ l n (.vouch ops terms) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l ops terms hW h => ?_, ?_⟩
  · let v := inp z l (code (ops, terms))
    have test := Ev.caseOption (E := lib) (v := v) (r' := sized 2) (fun o : Option (Plan (P.at κ S).G) => ∃ π ∈ o, s.HoldsPlan κ l π) (plan_of (ev_proc (in_state h) (in_name h)))
      (ev_false (by simp)) fun π => (((code_of_sized (ev_left (in_name h) _)).via ((ev_snd π.ok).two (ev_left (in_state h) _)) fun _ _ p ⟨_, _, e₁, p₁, p₂⟩ => by
        subst e₁ p; rw [p₁.1]; exact (holdsPlan_made P.form).spec lib y.W s _ κ l π.a p₂ p₁.2).test (by simp))
    have tl := ex_any (ex_light (y := y) (x := .vouch ops terms) trivial rfl (in_chart (l := l) (t := code (ops, terms)) h) (in_name h) (rd (.pair (.num 7) fieldIn) 8 rfl) (by
      change (pair (num 7) (code (ops, terms))).size ≤ _
      simp only [Val.size, show Nat.size 7 = 3 by decide]; omega))
    have := move_le (P := P) (y := y)
    exact (ex_unless h (ex_drop (ex_if test (fun _ => tl) fun _ => ex_none))).mono (fun _ _ => id) (by unfold ahead; omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Requests that are held -/
local instance : Data Val := ⟨id⟩
variable (P) in
/-- On ((the data, the party, a field), the plan, the request), (the index, a party): the test whether that party echoed the request. -/
theorem echo_made : Made 300 fun c => ∀ κ S W a s n z (l : Spot P) t (π : Plan (P.at κ S).G) i (r : Request (P.at κ S).G) (j : Spot P), hub κ S W a s n z → Tidy π.deal → Brief W i r →
    Ev lib (pair (pair (pair (pair (inp z l t) (code π)) (code r)) (code i)) (code j)) (s.Echoed κ π i r j) (sized 2) c (2 ^ 31 + 2 ^ 17) := by
  apply Exists.intro
  refine ⟨fun κ S W a s n z l t π i r j h ht br => ?_, ?_⟩
  · let u := pair (pair (pair (pair (inp z l t) (code π)) (code r)) (code i)) (code j)
    have hs := h.2.2.1
    have p : Ev lib u (s.proc κ j) (process W) _ _ := ev_proc (ev_left (ev_left (ev_left (ev_left (in_state h) _) _) _) _)
      (sized_of_code (code_pair (ev_left (ev_left (ev_left (ev_left (in_session h) _) _) _) _) (rd (x := j) .snd 1 rfl)) (size_pair (F := P.form) κ j))
    have one := ev_same (p := (s.proc κ j).plan = some π) ((ev_plan p).as (r' := sized (2 ^ 30 + 3)) fun _ u => ⟨u.1, u.1 ▸ size_some size_plan⟩)
      (sized_of_code (b := 2 ^ 30 + 3) (code_some (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl)) (size_some size_plan)) (some_same' (hs.2.1 (κ, j)).2.2.1.2 ht)
    have cell := ev_get ((ev_req p).as fun _ u => u.1) (rd (r := sized 14) (x := i) (.comp .snd .fst) 3 ⟨rfl, size_nat br.1⟩)
    have tail := cell.comp (c' := .comp .snd .snd) (m' := 3) (e' := (code ((s.proc κ j).req i)).snd.snd) (r' := sized 29700) fun z e => ⟨_, 3, rfl, ⟨e ▸ rfl, by
      rw [show z = _ from e]
      cases g : (s.proc κ j).req i
      exacts [(by decide : (num 0).size ≤ 29700), size_tail ((hs.2.1 (κ, j)).2.2.2.2.1.2 i _ g)]⟩, le_rfl⟩
    have two := ev_same (p := ∃ r' ∈ (s.proc κ j).req i, r'.mu = r.mu ∧ r'.sum = r.sum) tail
      (rd (r := sized 29700) (x := (code r).snd) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 ⟨rfl, size_tail br⟩) (by
        cases (s.proc κ j).req i
        · exact ⟨nofun, nofun⟩
        · exact ⟨fun e => ⟨_, rfl, Prod.ext_iff.1 (code_inj (α := Bytes × Pad (P.at κ S).G.b) (a := (_, _)) (b := (r.mu, r.sum)) e)⟩, fun ⟨_, e, a, b⟩ => by
            cases e; exact congrArg (code (α := Bytes × Pad (P.at κ S).G.b)) (Prod.ext a b)⟩)
    exact (ev_and one two).le (by norm_num)
  · exact Sized.out.trans (by decide +kernel)
/-- One request of a flush. -/
def flushAt (s : State (P.at κ S).G) (i : ℕ) (π : Plan (P.at κ S).G) (r : Request (P.at κ S).G) (j : Spot P) : Low P (Option Unit) :=
  if ¬ (P.list κ S).Filled j ∧ s.Echoed κ π i r j then ((s.proc κ j).req i).elim (pure none) fun r' => tell (X := P.Y) (P.list κ S) κ j (.request i r'.msg r'.sum) else pure none
variable (P) in
theorem flush_made : Made 900 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) t (π : Plan (P.at κ S).G) i (r : Request (P.at κ S).G), hub κ S y.W a s n z → Tidy π.deal → Brief y.W i r →
    Ex lib 0 (port P y) (pair (pair (pair (inp z l t) (code π)) (code r)) (code i)) (each P.N (flushAt s i π r)) any c (P.N * y.move + (2 ^ 38 + 2 ^ 30)) := by
  have hN : P.N ≤ 128 := (ranges (F := P.form)).2.1
  have : Sized (.num P.N) 9 := sized_num' (hN.trans_lt (by decide))
  apply Exists.intro
  refine ⟨fun y κ S a s n z l t π i r h ht br => ?_, ?_⟩
  · let u := pair (pair (pair (inp z l t) (code π)) (code r)) (code i)
    have one (j : Spot P) := by
      have hj : Ev lib (pair u (code j)) j (sized 8) .snd 1 := rd _ _ ⟨rfl, size_party (F := P.form) j⟩
      have ch : Ev lib (pair u (code j)) () (chart κ S) _ _ := ev_left (ev_left (ev_left (ev_left (in_chart h) _) _) _) _
      have nm : Ev lib (pair u (code j)) (κ, j) (sized 523) _ _ :=
        sized_of_code (code_pair (ev_left (ev_left (ev_left (ev_left (in_session h) _) _) _) _) (code_of_sized hj)) (size_pair (F := P.form) κ j)
      have hi : Ev lib (pair u (code j)) i (sized 14) (.comp .snd .fst) 3 := rd _ _ ⟨rfl, size_nat br.1⟩
      have rq := request_of (ev_proc (ev_left (ev_left (ev_left (ev_left (in_state h) _) _) _) _) nm) hi
      have go := Ex.caseOption (J := port P y) (r' := any) (fun o : Option (Request (P.at κ S).G) => (o.elim (pure none) fun r' =>
          tell (X := P.Y) (P.list κ S) κ j (.request i r'.msg r'.sum) : Low P (Option Unit))) rq ex_none fun w =>
        ex_any (ex_light (y := y) (l := j) (x := .request i w.a.msg w.a.sum) trivial rfl (ev_left ch _) (ev_left nm _)
          ((code_pair (x := (8 : ℕ)) (rd (.num 8) 5 rfl) (code_pair (code_of_sized (ev_left hi _)) (code_pair
            (ev_part (x := w.a) (y := w.a.msg) (rd .snd 1 w.ok.1) .fst 1) (ev_part (x := w.a) (y := w.a.sum) (rd .snd 1 w.ok.1) (.comp .snd .snd) 3)))).as fun _ u => u) (by
            have := size_nat br.1; have := w.ok.2.2.1; have := Nilas.pad_size (small (F := P.form)).2.1 w.a.sum
            change (pair (num 8) (pair (code i) (pair (code w.a.msg) (code w.a.sum)))).size ≤ _
            simp only [Val.size, show Nat.size 8 = 4 by decide]; omega))
      exact (show Ex lib 0 (port P y) (pair u (code j)) (flushAt s i π r j) any _ (y.move + (2 ^ 31 + 2 ^ 18)) from
        (ex_if (ev_and (ev_not (ev_filled ch hj)) ((echo_made P).spec κ S y.W a s n z l t π i r j h ht br)) (fun _ => go) fun _ => ex_none).mono (fun _ _ => id) (by omega))
    have s8 : P.N.size ≤ 8 := Nat.size_le.2 (by omega)
    exact ex_any ((Ex.each (N := P.N) (hk := up_num le_rfl) (s := fun _ => any) (h := fun ⟨j, _, ok⟩ => by obtain ⟨rfl, -⟩ := ok; exact one j)).mono (fun _ _ => id) (by
      have := Nat.mul_le_mul hN (show 2 ^ 31 + 2 ^ 18 + 4 * P.N.size + 28 ≤ 2 ^ 31 + 2 ^ 19 by omega)
      rw [show y.move + (2 ^ 31 + 2 ^ 18) + 4 * P.N.size + 28 = y.move + (2 ^ 31 + 2 ^ 18 + 4 * P.N.size + 28) by omega, Nat.mul_add]; omega))
  · exact Sized.out.trans (by decide +kernel)
omit [Sound P] in
theorem onHold_eq (i : ℕ) (p : Low P (Got P.H)) : onHold (X := P.Y) (P.list κ S) s κ l i p = (s.proc κ l).plan.elim (pure ⟨0, 0, 0⟩) fun π => ((s.proc κ l).req i).elim (pure ⟨0, 0, 0⟩) fun r =>
    if s.HoldsRequest κ l π i r then each P.N (flushAt s i π r) >>= fun _ => p else pure ⟨0, 0, 0⟩ := by
  unfold onHold
  cases (s.proc κ l).plan <;> cases (s.proc κ l).req i <;> first | rfl | exact congrArg (ite _ · _) (bind_bind ..)
abbrev up3 (c : Code) : Code := .comp (.comp c .fst) .fst
abbrev holdCode (P : Pool) [Sound P] (ci c : Code) : Code := orElse (.comp (.comp .fst (.comp .snd .snd)) (ap .get (.comp (.comp .fst .snd) stateIn) nameIn))
  (orElse (ap .get (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) (.comp (ap .get (.comp (.comp .fst .snd) stateIn) nameIn) .fst)) (.comp ci .fst))
    (.ite (.comp (echoed_made P.form).code (.pair (up3 nameIn) (.pair (.comp .snd .fst) (.pair (.pair (up3 ci) .snd) (up3 stateIn)))))
      (.comp (.comp c (.comp .fst (.comp .fst .fst))) (.pair .id (.comp (flush_made P).code (.pair .id (up3 ci))))) (.num 0)) (.num 0)) (.num 0)
theorem ex_hold {i : ℕ} {p : Low P (Got P.H)} {ci : Code} (h : hub κ S y.W a s n z) (hi : Ev lib (inp z l t) i (sized y.W) ci 5) (hp : Ex lib 0 (port P y) (inp z l t) p (got (P := P)) c m) :
    Ex lib 0 (port P y) (inp z l t) (onHold (X := P.Y) (P.list κ S) s κ l i p : Low P _) (got (P := P)) (holdCode P ci c) (m + P.N * y.move + (2 ^ 39 + 2 ^ 38 + 2 ^ 31) + 2 * y.W) := by
  rw [onHold_eq]
  have pr := ev_proc (in_state (l := l) (t := t) h) (in_name h)
  refine (ex_opt (fun o : Option (Plan (P.at κ S).G) => (o.elim (pure ⟨0, 0, 0⟩) fun π => ((s.proc κ l).req i).elim (pure ⟨0, 0, 0⟩) fun r =>
      if s.HoldsRequest κ l π i r then each P.N (flushAt s i π r) >>= fun _ => p else pure ⟨0, 0, 0⟩ : Low P (Got P.H))) (plan_of pr) (fun _ => ex_pure ev_nothing) fun π e =>
    ex_opt (fun o : Option (Request (P.at κ S).G) => (o.elim (pure ⟨0, 0, 0⟩) fun r =>
      if s.HoldsRequest κ l π.a i r then each P.N (flushAt s i π.a r) >>= fun _ => p else pure ⟨0, 0, 0⟩ : Low P (Got P.H))) (request_of (ev_left pr _) (ev_left hi _))
      (fun _ => ex_pure ev_nothing) fun r e' => ex_if (holds_of e e' (ev_left (ev_left (in_name h) _) _) (rd (.comp .snd .fst) 3 π.ok) (ev_left (ev_left hi _) _) (ev_snd r.ok)
        (ev_left (ev_left (in_state h) _) _)) (fun _ => ex_then (m := 2 + (5 + 2 + 2) + (P.N * y.move + (2 ^ 38 + 2 ^ 30)) + 1) (r := any) ?_ fun _ => hp.after (k := 5) rfl)
        fun _ => ex_pure ev_nothing).mono (fun _ _ => id) (by omega)
  exact (Ex.from ((ev_id (r := fun _ u => u = pair (pair (inp z l t) π.w) r.w) (x := ()) rfl).two (ev_left (ev_left hi _) _)) fun _ ⟨_, _, e₁, e₂, e₃⟩ => by
    subst e₁ e₂; rw [e₃.1, π.ok.1, r.ok.1]; exact (flush_made P).spec y κ S a s n z l t π.a i r.a h π.ok.2 r.ok.2).mono (fun _ _ => id) (by omega)
theorem held_le (e : m ≤ y.move + 200) : m + P.N * y.move + (2 ^ 39 + 2 ^ 38 + 2 ^ 31) + 2 * y.W + 100 ≤ ahead P y + 2 * y.W := by
  unfold ahead; rw [Nat.add_mul]; omega
variable (P) in
theorem open_ahead : Made 8000 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) (i : ℕ), (code i).size ≤ y.W → hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l (code i)) (forward (X := P.Y) (P.list κ S) a s κ l n (.open i) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y + 2 * y.W) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l i hW h => ?_, ?_⟩
  · exact (ex_unless h (ex_hold h ((rd (r := sized y.W) fieldIn 3 ⟨rfl, hW⟩).le (by decide)) (Ex.mapBy (f := fun o => (⟨0, o.getD 0, 0⟩ : Got P.H))
      (ex_light (y := y) (x := .open i) trivial rfl (in_chart h) (in_name h) (rd (.pair (.num 9) fieldIn) 9 rfl) (by
        change (pair (num 9) (code i)).size ≤ _
        simp only [Val.size, show Nat.size 9 = 4 by decide]; omega)) fun ⟨o, _, e⟩ => by subst e; exact got_ops))).mono (fun _ _ => id) (held_le (by omega))
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
theorem answer_ahead : Made 8000 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) (i : ℕ) ops, (code (i, ops)).size ≤ y.W → hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l (code (i, ops))) (forward (X := P.Y) (P.list κ S) a s κ l n (.answer i ops) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y + 2 * y.W) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n z l i ops hW h => ?_, ?_⟩
  · have e : (code i).size ≤ y.W := le_trans (by change _ ≤ (code i).size + (code ops).size + 1; omega) hW
    exact (ex_unless h (ex_hold h (rd (r := sized y.W) (.comp .fst fieldIn) 5 ⟨rfl, e⟩) (Ex.mapBy (f := fun o => (⟨0, 0, o.getD 0⟩ : Got P.H))
      (ex_light (y := y) (x := .answer i ops) trivial rfl (in_chart h) (in_name h) (rd (.pair (.num 10) fieldIn) 9 rfl) (by
        change (pair (num 10) (code (i, ops))).size ≤ _
        simp only [Val.size, show Nat.size 10 = 4 by decide]; omega)) fun ⟨o, _, e⟩ => by subst e; exact got_z))).mono (fun _ _ => id) (held_le (by omega))
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
theorem request_ahead : Made 200 fun c => ∀ (y : Rates) κ S a s n z (l : Spot P) t i msg sum, hub κ S y.W a s n z →
    Ex lib 0 (port P y) (inp z l t) (forward (X := P.Y) (P.list κ S) a s κ l n (.request i msg sum) : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y) :=
  ⟨_, fun y κ S a s n z l t i msg sum h => (ex_unless h (ex_pure ev_nothing)).mono (fun _ _ => id) (by unfold ahead; omega), Sized.out.trans (by decide +kernel)⟩

/-! ## All requests -/
abbrev askTag : Code := .comp .fst (.comp .snd .snd)
abbrev strip : Code := .pair .fst (.pair partyIn (.comp .snd fieldIn))
variable (P) in
theorem forwardCode (hR : RouteCode P.form) (hM : MovedCode P) (h1 : FirstCode P) : ForwardCode P := by
  let cases : List Code := [.comp (deal_ahead P).code strip, .comp (take_ahead hR).code strip, .comp (give_ahead P).code strip, .comp (echoDeal_ahead hM).code strip,
    .comp (spares_ahead h1).code strip, .comp (echoPlan_ahead hM).code strip, .comp (openKey_ahead P).code strip, .comp (vouch_ahead P).code strip,
    .comp (request_ahead P).code strip, .comp (open_ahead P).code strip, .comp (answer_ahead P).code strip]
  refine ⟨pick askTag cases 0, fun y κ S a s n z l x neat hW h => ?_, by unfold cases; exact Sized.out.trans (by decide +kernel)⟩
  have fin (j : ℕ) (t : Val) {c} (e : code x = pair (num j) t) (hj : j ≤ 10) (hc : cases[j]? = some (.comp c strip))
      (H : Ex lib 0 (port P y) (inp z l t) (forward (X := P.Y) (P.list κ S) a s κ l n x : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y + 2 * y.W)) :
      Ex lib 0 (port P y) (pair z (code (l, x))) (forward (X := P.Y) (P.list κ S) a s κ l n x : Low P _) (both (got (P := P)) (noted (P := P))) (pick askTag cases 0)
        (P.Λ * y.lot + 2 ^ 40 + (P.N + 2) * y.move + y.f' + y.W) := by
    have := Nat.size_le.2 (show j < 2 ^ 4 by omega)
    have := Nat.mul_le_mul (show j + 1 ≤ 11 by omega) (show 5 + 3 * j.size + 6 ≤ 23 by omega)
    rw [show code (l, x) = pair (code l) (pair (num j) t) from congrArg (pair (code l)) e]
    exact (Ex.pick (tag := askTag) (k := j) (m := 5) rfl hc (H.after (c' := strip) (k := 11) rfl)).mono (fun _ _ => id) (by
      unfold ahead; rw [show P.N + 2 = P.N + 1 + 1 from rfl, Nat.succ_mul (P.N + 1)]; simp only [Rates.move]; omega)
  have more {t c} (H : Ex lib 0 (port P y) (inp z l t) (forward (X := P.Y) (P.list κ S) a s κ l n x : Low P _) (both (got (P := P)) (noted (P := P))) c (ahead P y)) :=
    H.mono (fun _ _ => id) (Nat.le_add_right _ (2 * y.W))
  have part (j : ℕ) (t : Val) (e : code x = pair (num j) t) : t.size ≤ y.W := le_trans (by rw [e]; simp only [Val.size]; omega) hW
  cases x with
  | deal => exact fin 0 _ rfl (by decide) rfl (more ((deal_ahead P).spec y κ S a s n z l _ h))
  | take i => exact fin 1 _ rfl (by decide) rfl (more ((take_ahead hR).spec y κ S a s n z l i h))
  | give i cm => exact fin 2 _ rfl (by decide) rfl (more ((give_ahead P).spec y κ S a s n z l i cm (part 2 _ rfl) h))
  | echoDeal d => exact fin 3 _ rfl (by decide) rfl (more ((echoDeal_ahead hM).spec y κ S a s n z l d neat (part 3 _ rfl) h))
  | spares => exact fin 4 _ rfl (by decide) rfl (more ((spares_ahead h1).spec y κ S a s n z l _ h))
  | echoPlan π => exact fin 5 _ rfl (by decide) rfl (more ((echoPlan_ahead hM).spec y κ S a s n z l π neat (part 5 _ rfl) h))
  | openKey => exact fin 6 _ rfl (by decide) rfl (more ((openKey_ahead P).spec y κ S a s n z l _ h))
  | vouch ops terms => exact fin 7 _ rfl (by decide) rfl (more ((vouch_ahead P).spec y κ S a s n z l ops terms (part 7 _ rfl) h))
  | request i msg sum => exact fin 8 _ rfl (by decide) rfl (more ((request_ahead P).spec y κ S a s n z l _ i msg sum h))
  | «open» i => exact fin 9 _ rfl (by decide) rfl ((open_ahead P).spec y κ S a s n z l i (part 9 _ rfl) h)
  | answer i ops => exact fin 10 _ rfl (by decide) rfl ((answer_ahead P).spec y κ S a s n z l i ops (part 10 _ rfl) h)
end Cost.Range.Lists
