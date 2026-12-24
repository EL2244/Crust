import Cost.Proof.Range.TurnMeet
import Cost.Proof.Range.TurnForward
import Cost.Proof.Range.TurnSeeds
/-! # One request of the forger for lists, as code -/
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
variable {P : Pool} {α : Type} {v : Val} {c c' c'' : Code} {m m' m'' b : ℕ} {κ : Fin P.G.U} {S : Finset (Party P.G)} {y : Rates} [Sound P]

abbrev Step' (κ : Fin P.G.U) (S : Finset (Party P.G)) := Hashed.Steps P.B P.X κ S
abbrev played (κ : Fin P.G.U) (S : Finset (Party P.G)) (a : Rho × Mat) (s : Full.State (P.at κ S).G) (n : Noted P) (t : Step' κ S) :
    Low P (((t.move κ).Reply × Full.State (P.at κ S).G) × Noted P) := playTurn (X := P.Y) (P.list κ S) P.E a κ s n t
abbrev after' (W : ℕ) {β : Type} [Data β] : Rep ((β × Full.State (P.at κ S).G) × Noted P) := fun r z => both (sized (wide P.form)) (fullState W) r.1 z.fst ∧ noted r.2 z.snd
/-- The input with its chart: ((the code of (κ, S, request), the context, the state, the notes), the chart). -/
abbrev laid (κ : Fin P.G.U) (S : Finset (Party P.G)) (t u w v ch : Val) : Val := pair (pair (pair (code κ) (pair (code S) t)) (pair u (pair w v))) ch
structure Ready' (κ : Fin P.G.U) (S : Finset (Party P.G)) (W : ℕ) (a : Rho × Mat) (s : Full.State (P.at κ S).G) (n : Noted P) (u w v ch : Val) : Prop where
  (c : ctx (P.at κ S) a u) (s : fullState W s w) (n : noted n v) (ch : chart κ S () ch)
abbrev ctxAt : Code := .comp .fst (.comp .snd .fst)
abbrev stAt : Code := .comp .fst (.comp .snd (.comp .snd .fst))
abbrev notesAt : Code := .comp .snd (.comp .snd (.comp .snd .fst))
abbrev nameOf : Code := .comp .fst (.comp .fst .fst)
abbrev turnAt : Code := .comp .snd (.comp .snd (.comp .fst .fst))
def hubCode : Code := .pair .snd (.pair (.comp .fst ctxAt) (.pair (.pair (.comp .fst (.comp .fst stAt)) (.pair (.comp .fst (.comp .snd (.comp .fst stAt)))
  (.pair (.comp .snd ctxAt) (.comp .snd (.comp .snd (.comp .snd (.comp .fst stAt))))))) (.pair notesAt nameOf)))
instance : Sized hubCode 90 := ⟨by decide⟩
variable {a : Rho × Mat} {s : Full.State (P.at κ S).G} {n : Noted P} {t u w ch : Val} {W : ℕ}
omit [Sound P] in
theorem ev_hub (h : Ready' κ S W a s n u w v ch) : Ev lib (laid κ S t u w v ch) () (fun _ z => hub κ S W a s.1 n z) hubCode 90 :=
  ⟨_, _, rfl, ⟨h.ch, h.c.1, full_of h.s.1 h.c.2, h.n, rfl⟩, by decide⟩
omit [Sound P] in
theorem ev_stay {β : Type} [Data β] {x : β} {v' : Val} (h : Ev lib v' x (sized (wide P.form)) c m) (h₁ : Ev lib v' s (fullState W) c' m') (h₂ : Ev lib v' n noted c'' m'') :
    Ev lib v' ((x, s), n) (after' W) (.pair (.pair c c') c'') (m + m' + m'' + 2) :=
  ((ev_both (ev_both h h₁) h₂).as fun _ p => p).le (by omega)
theorem ev_deny {β : Type} [Data β] (h : Ready' κ S W a s n u w v ch) : Ev lib (laid κ S t u w v ch) (((none : Option β), s), n) (after' W) (.pair (.pair (.num 0) stAt) notesAt) 17 :=
  ev_stay (rd (.num 0) 1 ⟨rfl, le_trans (show 1 ≤ _ by decide) wide_large⟩) (rd stAt 7 h.s) (rd notesAt 7 h.n)
theorem ev_open (h : Ready' κ S W a s n u w v ch) {i : Spot P} (hi : Ev lib (laid κ S t u w v ch) i (sized 8) c 12) : Ev lib (laid κ S t u w v ch)
    (s.1.dealt κ i) (sized 2) (ap .get (.comp .fst (.comp .fst stAt)) (.pair nameOf c)) 1100 :=
  (sized_of_code (ev_get (f := fun e : Fin P.form.U × Fin P.form.N => s.1.dealt e.1 e.2) (x := (κ, i))
    (rd (.comp .fst (.comp .fst stAt)) 11 h.s.1.1) (sized_of_code (code_pair (rd nameOf 5 rfl) (code_of_sized hi)) (size_pair (F := P.form) κ i))) (Small.out _)).le (by decide)
instance (priority := 1300) sizedN' : Sized (.num P.N) 9 := sized_num' ((extents (P := P)).1.trans_lt (by decide))
instance (priority := 1300) sizedL' : Sized (.num P.Λ) 15 := sized_num' ((extents (P := P)).2.1.trans_lt (by decide))
theorem moves_le (y : Rates) : (P.N + 2) * y.move + 2 ^ 32 + y.W ≤ (P.N + 3) * (y.f + 2 ^ 32 + 2 ^ 6 * y.W + y.Γ) := by
  have := Nat.mul_le_mul_left (P.N + 2) (show y.move ≤ y.f + 2 ^ 32 + 2 ^ 6 * y.W + y.Γ by unfold Rates.move; omega)
  rw [show P.N + 3 = P.N + 2 + 1 from rfl, Nat.add_mul (P.N + 2)]; omega
variable (P) in
theorem ask_played (hR : RouteCode P.form) (hS : ShiftCode P) (hF : ForwardCode P) : Made (2 ^ 20 + 2 ^ 19) fun c => ∀ (y : Rates) κ S a s n u w v ch (l : Spot P) (x : Ask (P.at κ S).G),
    Range.Neat (.ask κ l x : Move (P.at κ S).G) → (code x).size ≤ y.W → Ready' κ S y.W a s n u w v ch → Ex lib 0 (port P y) (laid κ S (code (0, l, x)) u w v ch) (played κ S a s n (.ask l x))
      (after' y.W) c (actFee P.form y.W (needFees y) x + P.Λ * y.lot + 2 ^ 40 + (P.N + 2) * y.move + y.f' + y.W) := by
  have hA := actCode P.form (earlyCode P.form) (lateCode P.form)
  have : Sized hF.code (2 ^ 18) := ⟨(Exists.choose_spec hF).2⟩
  have : Sized hA.code (2 ^ 17 + 2 ^ 8) := ⟨(Exists.choose_spec hA).2⟩
  apply Exists.intro
  refine ⟨fun y κ S a s n u w v ch l x hn hx h => ?_, ?_⟩
  · let z := laid κ S (code (0, l, x)) u w v ch
    have fw : Ex lib 0 (port P y) z (forward (X := P.Y) (P.list κ S) a s.1 κ l n x : Low P _) (both got noted) _ _ :=
      Ex.from ((ev_hub h).two (rd (r := asCode) (x := (l, x)) (.comp .snd turnAt) 9 rfl)) fun _ ⟨_, _, e, p, q⟩ => by rw [e, q]; exact hF.spec y κ S a s.1 n _ l x hn hx p
    refine (ex_if (evMem (h := rd (.comp .fst (.comp .snd ctxAt)) 9 h.c.2.1) (h' := rd (r := sized 8) (x := l) (.comp .fst (.comp .snd turnAt)) 11 ⟨rfl, size_party (F := P.form) l⟩))
      (fun _ => ex_pure (ev_deny h)) fun _ => ex_then fw fun g => by
        have act := (hA.spec y.W (needFees y) a u s.1 w.fst κ l x hn hx h.c h.s.1).after (v := pair z g.w)
          (c' := .comp (.pair (.pair nameOf (.comp .snd turnAt)) (.pair ctxAt (.comp .fst stAt))) .fst) (k := 33) rfl
        have H : Via lib 0 (port P y) (pair z g.w) (meet' κ S a g.a.2 g.a.1) (stepPort (P.at κ S).G y.W (needFees y)) (.pair (.comp .snd .fst) (.pair (.comp ctxAt .fst)
            (.pair (.comp .snd .snd) (.comp .fst .snd)))) (meet_made P hR hS).code 30 :=
          ⟨pair ch (pair u (pair g.w.snd g.w.fst)), _, rfl, by decide, (meet_made P hR hS).spec y κ S a _ _ _ ⟨h.ch, h.c, g.ok.2, g.ok.1⟩⟩
        exact Ex.mapBy (f := fun r => ((r.1, r.2, s.2), g.a.2)) (r' := after' y.W) (Ex.via (H := H) (h := act)) fun r =>
          rd (w := pair (pair r.w.fst (pair r.w.snd w.snd)) g.w.snd) (.pair (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.comp (.comp .snd stAt) (.comp .fst .fst))))
            (.comp .snd (.comp .snd .fst))) 27 ⟨⟨r.ok.1, r.ok.2, h.s.2⟩, g.ok.2⟩).mono (fun _ _ => id) (by simp only [actFee]; omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev ownTurn (r : Code) : Code := .comp (.pair .snd (.comp notesAt .fst)) (.pair .id (viaCode (.comp r (.pair (.pair nameOf turnAt) (.pair ctxAt stAt))) .snd mineCode))
/-- A filled dealer is played as the protocol plays it. -/
theorem ex_filled (hF : FullCode P.form) (x : Step' κ S) (hn : Seeds.Neat (x.move κ)) (hx : (code x).size ≤ y.W) (h : Ready' κ S y.W a s n u w v ch) :
    Ex lib 0 (port P y) (laid κ S (code x) u w v ch) ((·, n) <$> (Full.host (G := (P.at κ S).G) a (fun _ => ()) (x.move κ) s).via (mine' κ S)) (after' y.W)
      (ownTurn (hF P.k (extents (P := P)).2.2.2.2).code) (turnFee P.form y.W (y.γ + 2 ^ 11) (y.α + 2 ^ 11 + (y.δ + 2 ^ 11) + 2 * (y.β + 2 ^ 11) + 2 ^ 32) (y.β + 2 ^ 11) x + 60) :=
  have e : turnFee P.form y.W (y.γ + 2 ^ 11) (y.α + 2 ^ 11 + (y.δ + 2 ^ 11) + 2 * (y.β + 2 ^ 11) + 2 ^ 32) (y.β + 2 ^ 11) (G := (P.at κ S).G) (X := dealing (P.at κ S).G P.r P.k) x =
    turnFee P.form y.W (y.γ + 2 ^ 11) (y.α + 2 ^ 11 + (y.δ + 2 ^ 11) + 2 * (y.β + 2 ^ 11) + 2 ^ 32) (y.β + 2 ^ 11) x := rfl
  (Ex.mapBy (ex_mine (rd .snd 1 h.ch) (((hF P.k (extents (P := P)).2.2.2.2).spec (P.at κ S) (fun _ => ()) y.W _ _ _ _ a u s w κ x hn hx h.c h.s).after (k := 27) rfl)) fun r =>
    ⟨pair r.w v, 11, rfl, ⟨r.ok, h.n⟩, le_rfl⟩).mono (fun _ _ => id) (by omega)
theorem masks_size (x : Fin P.k → Fq) : (code x).size ≤ 401 := (Seeds.nums_size x).trans (by have := (extents (P := P)).2.2.2.2; omega)
theorem wide_rows {β : Type} [Data β] (o : Option (Spot P → β)) (h : ∀ x : β, (code x).size ≤ (P.Λ + 1) * 2 ^ 10) : (code o).size ≤ wide P.form :=
  (size_some fun f => size_fn fun i => h (f i)).trans (by change P.N * ((P.Λ + 1) * 2 ^ 10 + 1) + 1 + 3 ≤ (P.N + 1) * (P.Λ + 2) * 2 ^ 18; nlinarith)
abbrev Pts (P : Pool) := Spot P → (Fin P.Λ → Fin 17 → Fq) × (Fin P.k → Fq)
def pointed' (κ : Fin P.G.U) (S : Finset (Party P.G)) (w : Pts P) : Pts P := fun j => if j ∈ (P.list κ S).bad then w (moved κ S j) else 0
def rated (κ : Fin P.G.U) (S : Finset (Party P.G)) (i : Spot P) (w : Spot P → Fin P.k → Fq) : Spot P → Fin P.k → Fq :=
  shift (P.list κ S) P.E (moved κ S i) (w (moved κ S i)) fun k => w (P.E k)
omit [Sound P] in
theorem points_eq (i : Spot P) : played κ S a s n (.points i) = if s.1.dealt κ i ∧ ¬ (P.list κ S).Filled i then
    (fun o : Option (Pts P) => ((o.map (pointed' κ S), s), n)) <$> down (.points κ (moved κ S i))
    else (·, n) <$> (Full.host (G := (P.at κ S).G) a (fun _ => ()) ((Turn.points i).move κ) s).via (mine' κ S) := rfl
variable (P) in
/-- On ((the chart, the corrupt set), the code of the points from below). -/
theorem pointed_made : Made 1500 fun c => ∀ κ S ch t (o : Option (Pts P)), chart κ S () ch → asSet (P.list κ S).bad t →
    Ev lib (pair (pair ch t) (code o)) (o.map (pointed' κ S)) (sized (wide P.form)) c (2 ^ 24) := by
  obtain ⟨N, L, -, -, K⟩ := extents (P := P)
  have := sized_num K
  apply Exists.intro
  refine ⟨fun κ S ch t o h h' => ?_, ?_⟩
  · let z := pair (pair ch t) (code o)
    exact (sized_of_code (Ev.caseOption (fun o : Option (Pts P) => o.map (pointed' κ S)) (Nilas.Core.code_maybe (ev_snd (v := pair ch t) rfl)) (rd (.num 0) 1 rfl) fun x =>
      code_some ((code_pair (x := (0 : Fin P.Λ → Fin 17 → Fq)) (y := (0 : Fin P.k → Fq))
        (Seeds.ev_coded (m := 1500) L fun _ => (zeros (k := q) 17).le (show _ ≤ 1500 by rw [size_17]; omega)) ((zeros (k := q) P.k).le (show _ ≤ 1500 by
          have := Nat.size_le.2 (show P.k < 2 ^ 5 by omega); have := Nat.mul_le_mul K (show 7 * P.k.size + 47 ≤ 82 by omega); omega))).keep fun e he =>
            Seeds.ev_coded (m := 2000) (N.trans (by decide)) fun j => by
              have hj : Ev lib (pair (pair (pair z x.w) e) (code j)) j (sized 8) .snd 1 := ev_snd ⟨rfl, size_party (F := P.form) j⟩
              exact (ev_if (evMem (h := rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 h') (h' := hj))
                (ev_nth (n := P.form.N) (f := x.a) N (rd (.comp .snd (.comp .fst .fst)) 5 x.ok) (ev_moved (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 h) hj))
                (rd (.comp .snd .fst) 3 he)).le (by decide))) (wide_rows _ fun x => by
                  have := size_fn fun b => Seeds.op_size (x.1 b); have := masks_size x.2
                  change (code x.1).size + (code x.2).size + 1 ≤ _; omega)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
theorem points_played (hF : FullCode P.form) : Made (2 ^ 19 + 3000) fun c => ∀ (y : Rates) κ S a s n u w v ch (i : Spot P), (code (.points i : Step' κ S)).size ≤ y.W → Ready' κ S y.W a s n u w v ch →
    Ex lib 0 (port P y) (laid κ S (code (1, i)) u w v ch) (played κ S a s n (.points i)) (after' y.W) c (turnFee P.form y.W y.γ y.lot y.β (.points i : Step' κ S) + y.move + 2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n u w v ch i hx h => ?_, ?_⟩
  · let z := laid κ S (code (1, i)) u w v ch
    have hi : Ev lib z i (sized 8) _ 12 := (rd (.comp .snd turnAt) 9 ⟨rfl, size_party (F := P.form) i⟩).le (by decide)
    have mv : Ev lib z (.points κ (moved κ S i) : Down P) (sized (y.W + 2 ^ 23)) _ _ := sized_of_code ((code_pair (x := (2 : ℕ)) (rd (.num 2) 3 rfl)
      (code_pair (rd (x := κ) nameOf 5 rfl) (code_of_sized (ev_moved (rd .snd 1 h.ch) hi)))).as fun _ u => u) (show (pair (num 2) (code (κ, moved κ S i))).size ≤ _ by
        have := size_pair (F := P.form) κ (moved κ S i); simp only [Val.size, show Nat.size 2 = 2 by decide]; omega)
    have sent := Ex.mapBy (f := fun o : Option (Pts P) => ((o.map (pointed' κ S), s), n)) (r' := after' y.W)
      (ex_send (x := .points κ (moved κ S i)) Bool.false_ne_true trivial nofun mv) fun o => ev_stay
        (evAfter (c' := .pair (.comp (.pair .snd (.comp .fst (.comp .snd ctxAt))) .fst) .snd) (k := 15) ((pointed_made P).spec κ S ch _ o.a h.ch h.c.2.1) (by rw [o.ok.1.1]; rfl))
        (rd (.comp stAt .fst) 9 h.s) (rd (.comp notesAt .fst) 9 h.n)
    rw [points_eq]
    refine (ex_if (ev_and (ev_open h hi) (ev_not (ev_filled (rd .snd 1 h.ch) hi))) (fun _ => sent) fun _ => ex_filled hF (.points i) trivial hx h).mono
      (fun _ _ => id) ?_
    have := Nat.mul_le_mul_left P.Λ (show y.α + 2 ^ 11 + (y.δ + 2 ^ 11) + 2 * (y.β + 2 ^ 11) + 2 ^ 32 + (y.β + 2 ^ 11 + 2 ^ 33) ≤ y.lot + (y.β + 2 ^ 33) by unfold Rates.lot; omega)
    simp only [turnFee, heavy, Seeds.isSeeds, Bool.false_eq_true, if_false] at *; omega
  · exact Sized.out.trans (by decide +kernel)
omit [Sound P] in
theorem scores_eq (i : Spot P) (φ) : played κ S a s n (.scores i φ) = if s.1.dealt κ i ∧ (κ, i) ∉ s.2 ∧ ¬ (P.list κ S).Filled i then
    (fun o : Option (Spot P → Fin P.k → Fq) => ((o.map (rated κ S i), s.1, insert (κ, i) s.2), n)) <$> down (.scores κ (moved κ S i) φ)
    else (·, n) <$> (Full.host (G := (P.at κ S).G) a (fun _ => ()) ((Turn.scores i φ).move κ) s).via (mine' κ S) := rfl
variable (P) in
/-- On ((the chart, the code of the dealer), the code of the scores from below). -/
theorem rated_made (hS : ShiftCode P) : Made 2000 fun c => ∀ κ S ch (i : Spot P) (o : Option (Spot P → Fin P.k → Fq)), chart κ S () ch →
    Ev lib (pair (pair ch (code i)) (code o)) (o.map (rated κ S i)) (sized (wide P.form)) c (2 ^ 29) := by
  obtain ⟨N, L, f, -, K⟩ := extents (P := P)
  have : Sized hS.code 500 := ⟨(Exists.choose_spec hS).2⟩
  apply Exists.intro
  refine ⟨fun κ S ch i o h => ?_, ?_⟩
  · let z := pair (pair ch (code i)) (code o)
    exact (sized_of_code (Ev.caseOption (fun o : Option (Spot P → Fin P.k → Fq) => o.map (rated κ S i)) (Nilas.Core.code_maybe (ev_snd (v := pair ch (code i)) rfl)) (rd (.num 0) 1 rfl)
      fun x => code_some ((ev_code (ev_snd x.ok) ((Seeds.rows_made P.N 128 P.k N (by decide) K).spec lib x.a)).keep fun e he =>
        Seeds.ev_coded (m := 2200000) (N.trans (by decide)) fun l => by
          let r := pair (pair (pair z x.w) e) (code l)
          have ch' : Ev lib r () (chart κ S) _ _ := rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 h
          have mi := ev_moved ch' (rd (r := sized 8) (x := i) (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 ⟨rfl, size_party (F := P.form) i⟩)
          have sw := (ch'.two (mi.two (rd (r := asCode) (x := l) .snd 1 rfl))).comp fun _ ⟨_, _, e₁, q₁, _, _, e₂, q₂, q₃⟩ => by
            rw [e₁, e₂, q₂.1, q₃]; exact hS.spec κ S _ _ _ q₁
          have all := (sw.two ((ev_get (rd (.comp .snd .fst) 3 he) mi).two (rd (r := table (nums P.k)) (x := fun k => x.a (P.E k))
            (.comp .snd .fst) 3 fun k => he (P.E k)))).comp fun _ ⟨_, _, e₁, q₁, _, _, e₂, q₂, q₃⟩ => e₁ ▸ e₂ ▸ (lin_made P.k 16 _ K (by decide) f).spec lib _ _ _ _ _ _ q₁ q₂ q₃
          exact (Seeds.ev_store_nums (N := 16) K (by decide) (all.as (e' := rated κ S i x.a l) fun _ p => by rw [rated, shift_eq]; exact p)).le (show _ ≤ 2200000 by decide)))
      (wide_rows _ fun x => (masks_size x).trans (by omega))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_marked {i : Spot P} {v' : Val} (h : Ev lib v' s (fullState W) c m) (h' : Ev lib v' (κ, i) asCode c' m') :
    Ev lib v' (s.1, insert (κ, i) s.2) (fullState W) (.pair (.comp .fst c) (ap .put (.comp .snd c) (.pair c' (.num 1)))) (2 * m + m' + 1100) :=
  ((ev_both (h.comp (r' := state W) (e' := s.1) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩) ((h.comp (r' := asSet) (e' := s.2) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩).op .put
    (z := insert (κ, i) s.2) (r'' := asSet) (k := 1046) (h'.two (rd (r := fun _ u => u = num 1) (x := ()) (.num 1) 2 rfl)) fun _ _ p ⟨_, _, e, p₁, p₂⟩ => by
      subst e p₁ p₂; have := size_pair (F := P.form) κ i
      exact ⟨asSet_put p fun _ => Set.mem_insert_iff, by change 2 * (code (κ, i)).size ≤ _; omega⟩)).as fun _ p => p).le (by omega)
variable (P) in
theorem scores_played (hF : FullCode P.form) (hS : ShiftCode P) : Made (2 ^ 19 + 4000) fun c => ∀ (y : Rates) κ S a s n u w v ch (i : Spot P)
    (φ : Full.Weights (P.at κ S).G (dealing (P.at κ S).G P.r P.k)), (code (.scores i φ : Step' κ S)).size ≤ y.W →
    Ready' κ S y.W a s n u w v ch → Ex lib 0 (port P y) (laid κ S (code (3, i, Seeds.matrix φ)) u w v ch) (played κ S a s n (.scores i φ)) (after' y.W) c
      (turnFee P.form y.W y.γ y.lot y.β (.scores i φ : Step' κ S) + y.move + 2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun y κ S a s n u w v ch i φ hx h => ?_, ?_⟩
  · let z := laid κ S (code (3, i, Seeds.matrix φ)) u w v ch
    have hi : Ev lib z i (sized 8) _ 12 := (rd (.comp .fst (.comp .snd turnAt)) 11 ⟨rfl, size_party (F := P.form) i⟩).le (by decide)
    have key : Ev lib z (κ, i) asCode _ _ := code_pair (rd nameOf 5 rfl) (code_of_sized hi)
    have small : (pair (num 4) (pair (code κ) (pair (code (moved κ S i)) (code (Seeds.matrix φ))))).size ≤ y.W + 2 ^ 23 := by
      have := size_session (F := P.form) κ; have := size_party (F := P.form) (moved κ S i)
      have : (pair (num 3) (pair (code i) (code (Seeds.matrix φ)))).size ≤ y.W := hx
      simp only [Val.size, show Nat.size 4 = 3 by decide] at *; omega
    have mv : Ev lib z (.scores κ (moved κ S i) φ : Down P) (sized (y.W + 2 ^ 23)) _ _ := (code_pair (x := (4 : ℕ)) (rd (.num 4) 4 rfl)
      (code_pair (rd (x := κ) nameOf 5 rfl) (code_pair (code_of_sized (ev_moved (rd .snd 1 h.ch) hi)) (rd (x := Seeds.matrix φ) (.comp .snd (.comp .snd turnAt)) 11 rfl)))).as
        fun _ u => ⟨u, by rw [show _ = _ from u]; exact small⟩
    have sent := Ex.mapBy (f := fun o : Option (Spot P → Fin P.k → Fq) => ((o.map (rated κ S i), s.1, insert (κ, i) s.2), n)) (r' := after' y.W)
      (ex_send (x := .scores κ (moved κ S i) φ) Bool.false_ne_true trivial nofun mv) fun o => ev_stay (s := (s.1, insert (κ, i) s.2))
        (evAfter (c' := .pair (.comp (.pair .snd (.comp .fst (.comp .snd turnAt))) .fst) .snd) (k := 17) ((rated_made P hS).spec κ S ch i o.a h.ch) (by rw [o.ok.1.1]; rfl))
        (ev_marked (rd (.comp stAt .fst) 9 h.s) (ev_left key _)) (rd (.comp notesAt .fst) 9 h.n)
    have test := ev_and (ev_open h hi) (ev_and (ev_not (evMem (h := rd (.comp .snd stAt) 9 h.s.2) (h' := sized_of_code key (size_pair (F := P.form) κ i)))) (ev_not (ev_filled (rd .snd 1 h.ch) hi)))
    rw [show played κ S a s n (.scores i φ) = _ from scores_eq i φ]
    refine (ex_if test (fun _ => sent) fun _ => ex_filled hF (.scores i φ) trivial hx h).mono
      (fun _ _ => id) ?_
    have := Nat.mul_le_mul_left P.Λ (show y.α + 2 ^ 11 + (y.δ + 2 ^ 11) + 2 * (y.β + 2 ^ 11) + 2 ^ 32 + (y.β + 2 ^ 11 + 2 ^ 33) ≤ y.lot + (y.β + 2 ^ 33) by unfold Rates.lot; omega)
    simp only [turnFee, heavy, Seeds.isSeeds, Bool.false_eq_true, if_false] at *; omega
  · exact Sized.out.trans (by decide +kernel)
def seedFee (f : ℕ) : Step' κ S → ℕ | .seeds _ => f | _ => 0
abbrev seedsBy (c : Code) : Code := .comp (.pair (.pair .snd (.comp stAt .fst)) (.comp notesAt .fst)) (.pair .id (.comp c (.pair hubCode (.comp .snd turnAt))))
def turnCases (hR : RouteCode P.form) (hF : FullCode P.form) (hS : ShiftCode P) (hA : ForwardCode P) (hD : SeedsCode P) : List Code :=
  [(ask_played P hR hS hA).code, (points_played P hF).code, seedsBy hD.code, (scores_played P hF hS).code]
omit [Sound P] in
theorem seeds_played (hD : SeedsCode P) (h : Ready' κ S y.W a s n u w v ch) (l : Spot P) : Ex lib 0 (port P y) (laid κ S (code (2, l)) u w v ch) (played κ S a s n (.seeds l))
    (fun r w => sized (α := Option (Spot P → Fin P.Λ → Fin 17 → Fq)) (wide P.form) r.1.1 w ∧ r.1.2 = s ∧ r.2 = n) (.comp hD.code (.pair hubCode (.comp .snd turnAt)))
    (P.N * P.Λ * (y.β + 2 ^ 23) + 2 ^ 40 + (P.N + 1) * y.move + y.f' + y.f'' + 101) :=
  (Ex.from ((ev_hub h).two (rd (r := asCode) (x := l) (.comp .snd turnAt) 9 rfl)) fun _ ⟨_, _, e, p, q⟩ => by rw [e, q]; exact hD.spec y κ S a s n _ l p).mono (fun _ _ => id) (by omega)
theorem turn_case (hR : RouteCode P.form) (hF : FullCode P.form) (hS : ShiftCode P) (hA : ForwardCode P) (hD : SeedsCode P) (t : Step' κ S) (hn : Seeds.Neat (t.move κ))
    (hW : (code t).size ≤ y.W) (h : Ready' κ S y.W a s n u w v ch) : Ex lib 0 (port P y) (laid κ S (code t) u w v ch) (played κ S a s n t) (after' y.W)
      (pick (.comp .fst turnAt) (turnCases hR hF hS hA hD) 0) (turnFee P.form y.W y.γ y.lot y.β t + P.Λ * y.lot + (P.N + 2) * y.move + 2 ^ 25 + y.W + y.f' + seedFee y.f'' t) := by
  have one : ∃ j ≤ 3, ∃ c m, (code t).fst = num j ∧ (turnCases hR hF hS hA hD)[j]? = some c ∧ Ex lib 0 (port P y) (laid κ S (code t) u w v ch) (played κ S a s n t) (after' y.W) c m ∧
      m + 200 ≤ turnFee P.form y.W y.γ y.lot y.β t + P.Λ * y.lot + (P.N + 2) * y.move + 2 ^ 25 + y.W + y.f' + seedFee y.f'' t := by
    have few : y.move ≤ (P.N + 2) * y.move := Nat.le_mul_of_pos_left _ (by omega)
    rcases t with ⟨l, x⟩ | i | l | ⟨i, φ⟩
    · refine ⟨0, by decide, _, _, rfl, rfl, (ask_played P hR hS hA).spec y κ S a s n u w v ch l x hn (le_trans ?_ hW) h, ?_⟩
      · change _ ≤ (pair (num 0) (pair (code l) (code x))).size; simp only [Val.size]; omega
      · change _ ≤ (lots P.form (G := (P.at κ S).G) x + 2 ^ 8) * y.lot + dealt' P.form (G := (P.at κ S).G) x * (y.lot + 2 ^ 36) + 4 * toll (y.γ + 2 ^ 13) (y.W + 2 ^ 15) + 2 ^ 42 + 2 ^ 12 * y.W +
          P.Λ * y.lot + (P.N + 2) * y.move + 2 ^ 25 + y.W + y.f' + 0
        simp only [actFee, needFees, Nat.add_mul (lots _ _)]; generalize y.lot = L; omega
    · exact ⟨1, by decide, _, _, rfl, rfl, (points_played P hF).spec y κ S a s n u w v ch i hW h, by omega⟩
    · refine ⟨2, by decide, seedsBy hD.code, _, rfl, rfl, ex_more (seeds_played hD h l) fun r =>
        rd (w := pair (pair r.w w) v) _ 21 ⟨⟨r.ok.1, by rw [r.ok.2.1]; exact h.s⟩, by rw [r.ok.2.2]; exact h.n⟩, ?_⟩
      have : (P.N + 1) * y.move ≤ (P.N + 2) * y.move := Nat.mul_le_mul_right _ (by omega)
      change _ ≤ P.N * P.Λ * (y.β + 2 ^ 23) + 2 ^ 40 + P.Λ * y.lot + (P.N + 2) * y.move + 2 ^ 25 + y.W + y.f' + y.f''; omega
    · exact ⟨3, by decide, _, _, rfl, rfl, (scores_played P hF hS).spec y κ S a s n u w v ch i φ hW h, by omega⟩
  obtain ⟨j, hj, c, m, e, hc, H, l⟩ := one
  have := Nat.size_le.2 (show j < 2 ^ 2 by omega)
  have := Nat.mul_le_mul (show j + 1 ≤ 4 by omega) (show 9 + 3 * j.size + 6 ≤ 21 by omega)
  exact (Ex.pick (tag := .comp .fst turnAt) (k := j) (m := 9) (v := laid κ S (code t) u w v ch) (congrArg (fun y => (pure (y, 9) : Run _)) e) hc H).mono (fun _ _ => id) (by omega)
theorem turn_of (hR : RouteCode P.form) (hF : FullCode P.form) (hC : ChartCode P) (hS : ShiftCode P) (hA : ForwardCode P) (hD : SeedsCode P) : TurnCode P := by
  have : Sized hC.code (2 ^ 19) := ⟨(Exists.choose_spec hC).2⟩
  have : Sized hD.code (2 ^ 16) := ⟨(Exists.choose_spec hD).2⟩
  have all (y : Rates) (a u κ S s w n v) (t : Step' κ S) (hn : Seeds.Neat (t.move κ)) (hW : (code t).size ≤ y.W) (hu : ctx (P.at κ S) a u) (hs : fullState y.W s w) (hv : noted n v) :
      Ex lib 0 (port P y) (pair (code (κ, S, t)) (pair u (pair w v))) (played κ S a s n t) (after' y.W)
        (.comp (pick (.comp .fst turnAt) (turnCases hR hF hS hA hD) 0) (.pair .id (.comp hC.code (.comp .fst (.comp .snd .fst)))))
        (turnFee P.form y.W y.γ y.lot y.β t + P.Λ * y.lot + (P.N + 3) * (y.f + 2 ^ 32 + 2 ^ 6 * y.W + y.Γ) + y.f' + seedFee y.f'' t) :=
    (Ex.from ((ev_id (r := fun _ z => z = pair (code (κ, S, t)) (pair u (pair w v))) (x := ()) rfl).two (evAfter (c' := .comp .fst (.comp .snd .fst)) (k := 5) (hC.spec κ S) rfl))
      fun _ ⟨_, ch, e, p, q⟩ => by subst e p; exact turn_case hR hF hS hA hD t hn hW ⟨hu, hs, hv, q⟩).mono (fun _ _ => id) (by have := moves_le (P := P) y; omega)
  exact ⟨_, fun W f f' f'' γ α δ β Γ a u κ S s w n v t hn hW _ hu hs hv => (all ⟨W, f, f', f'', γ, α, δ, β, Γ⟩ a u κ S s w n v t hn hW hu hs hv).mono (fun _ _ => id)
    (by cases t <;> exact le_rfl), by unfold turnCases; exact Sized.out.trans (by decide +kernel)⟩
theorem turnCode (P : Pool) [Sound P] (hR : RouteCode P.form) (hF : FullCode P.form) : TurnCode P :=
  turn_of hR hF (chartCode P) (shiftCode P) (forwardCode P hR (movedCode P) (firstCode P)) (seedsCode P)
end Cost.Range.Lists
