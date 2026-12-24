import Cost.Proof.Range.TurnBase
/-! # How the forger for lists meets the needs of a step -/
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
variable {P : Pool} {α : Type} {v : Val} {c c' c'' : Code} {m m' m'' b : ℕ} {κ : Fin P.G.U} {S : Finset (Party P.G)} {y : Rates}

abbrev Noted (P : Pool) := RangeKeys.Lists.Notes P.H
theorem ex_more {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r r' : Rep α} (h : Ex lib 0 J v p r c m) (h' : ∀ z : Held r, Ev lib (pair v z.w) z.a r' c' m') :
    Ex lib 0 J v p r' (.comp c' (.pair .id c)) (m + m' + 3) := by
  have := ex_then (f := pure) h fun z => ex_pure (h' z); rwa [bind_pure] at this
theorem dealt_zero : dealt 0 (num 0) := ⟨nums_zero 17, nums_zero (5 * 256)⟩
theorem loadDealt : Made 250 fun c => ∀ E (x : Dealt), Ev E (code x) x dealt c 120000 :=
  ⟨_, fun E x => Ev.le (ev_both (evAfter (c' := .fst) (k := 1) ((loadNums 17 17 le_rfl (by decide)).spec E x.1) rfl)
    (evAfter (c' := .snd) (k := 1) ((loadNums (5 * 256) 1280 le_rfl (by decide)).spec E x.2) rfl)) (by decide), Sized.out.trans (by decide +kernel)⟩
variable [Sound P]
theorem extents : P.N ≤ 128 ∧ P.Λ ≤ 8192 ∧ P.form.G.f ≤ 42 ∧ P.form.G.D ≤ 43 ∧ P.k ≤ 16 :=
  let ⟨_, a, _, b, _, _, _, c, d⟩ := ranges (F := P.form); ⟨a, b, c, d, (Sound.out (P := P)).2.2.1⟩
instance (priority := 1300) sizedF' : Sized (.num P.form.G.f) 7 := sized_num' ((extents (P := P)).2.2.1.trans_lt (by decide))
instance (priority := 1300) sizedD' : Sized (.num P.form.G.D) 7 := sized_num' ((extents (P := P)).2.2.2.1.trans_lt (by decide))
theorem ev_noted {n : Noted P} {k : Fin P.G.U} {i : Spot P} (h : Ev lib v n noted c m) (h' : Ev lib v (k, i) asCode c' m') :
    Ev lib v (n k i) (maybe asCode) (ap .get c c') (m + m' + 1050) :=
  (Nilas.Core.code_maybe (ev_get (f := fun e : Fin P.G.U × Party P.G => n e.1 e.2) (h.as fun _ u => u) (sized_of_code h' (size_pair (F := P.form) k i)))).le (by omega)
variable (P) in
/-- On (the notes, the code of a label): the points below of that lot. -/
theorem noteAt_made : Made 700 fun c => ∀ (n : Noted P) w (e : Label P.H), noted n w → Ev lib (pair w (code e)) (n.at P.E e) (table dealt) c 5300000 := by
  obtain ⟨N, L, f, -⟩ := extents (P := P)
  apply Exists.intro
  refine ⟨fun n w e h => ?_, ?_⟩
  · exact (Ev.caseOption (fun o : Option ((Lot P.H → Dig × Cover P.H) × (Lot P.H → Party P.H → Dealt)) => fun k => o.elim 0 (·.2 e.2.2 (P.E k)))
      (ev_noted (ev_fst h) (rd (x := (e.1, e.2.1)) (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))) 9 rfl))
      (rd (.num 0) 1 fun _ => (get_zero _).symm ▸ dealt_zero) fun z => by
        have row := ev_nth (E := lib) (v := pair (pair w (code e)) z.w) (n := P.form.Λ) (f := z.a.2) (i := e.2.2) L (rd (.comp .snd .snd) 3 (congrArg Val.snd z.ok))
          (rd (r := sized 14) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, size_lot (F := P.form) _⟩)
        exact (ev_load (n := P.form.N) N row).comp fun t u => ev_table (n := P.form.G.f) (f := fun k => z.a.2 e.2.2 (P.E k)) f fun k =>
          ev_code (ev_get (x := P.E k) (ev_fst u) (rd (r := sized 8) .snd 1 ⟨rfl, size_party (F := P.form) _⟩)) (loadDealt.spec lib _)).le (by norm_num [size_log])
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
/-- On (weights, a value, values): their sum with these weights. -/
theorem thru_made : Made 1200 fun c => ∀ (a : Fq × (Fin P.form.G.f → Fq)) (x : Dealt) (u : Fin P.form.G.f → Dealt) w₁ w₂ w₃, weighed _ a w₁ → dealt x w₂ → table dealt u w₃ →
    Ev lib (pair w₁ (pair w₂ w₃)) (a.1 • x + ∑ k, a.2 k • u k) dealt c 151000000 := by
  have f := (extents (P := P)).2.2.1
  apply Exists.intro
  refine ⟨fun a x u w₁ w₂ w₃ p₁ p₂ p₃ => ?_, ?_⟩
  · let v := pair w₁ (pair w₂ w₃)
    have t := parted (F := P.form) (rd (E := lib) (v := v) (.comp .snd .snd) 3 p₃)
    have one := ((ev_fst p₁).two ((rd (v := v) (.comp .fst (.comp .fst .snd)) 5 p₂.1).two t.1)).comp fun _ ⟨_, _, e, q₁, _, _, e', q₂, q₃⟩ =>
      e ▸ e' ▸ (lin_made 17 17 _ le_rfl (by decide) f).spec lib a x.1 _ _ _ _ q₁ q₂ q₃
    have two := ((ev_fst p₁).two ((rd (v := v) (.comp .snd (.comp .fst .snd)) 5 p₂.2).two t.2)).comp fun _ ⟨_, _, e, q₁, _, _, e', q₂, q₃⟩ =>
      e ▸ e' ▸ (lin_made (5 * 256) 1280 _ le_rfl (by decide) f).spec lib a x.2 _ _ _ _ q₁ q₂ q₃
    exact ((ev_both one two).as (e' := a.1 • x + ∑ k, a.2 k • u k) (r' := dealt) fun _ p => ⟨by simpa [Prod.fst_sum] using p.1, by simpa [Prod.snd_sum] using p.2⟩).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_thru {a x u c₁ c₂ c₃ m₁ m₂ m₃} (h₁ : Ev lib v a (weighed P.form.G.f) c₁ m₁) (h₂ : Ev lib v x dealt c₂ m₂) (h₃ : Ev lib v u (table dealt) c₃ m₃) :
    Ev lib v (a.1 • x + ∑ k, a.2 k • u k) dealt (.comp (thru_made P).code (.pair c₁ (.pair c₂ c₃))) (m₁ + m₂ + m₃ + 151000003) :=
  ((h₁.two (h₂.two h₃)).comp fun _ ⟨_, _, e, q₁, _, _, e', q₂, q₃⟩ => e ▸ e' ▸ (thru_made P).spec a x u _ _ _ q₁ q₂ q₃).le (by omega)
omit [Sound P] in
theorem ev_true {l : Spot P} (h : Ev lib v () (chart κ S) c m) (h' : Ev lib v l (sized 8) c' m') :
    Ev lib v (wts (G := P.H) (trueAt κ S) l) (weighed P.form.G.f) (ap .get (.comp (.comp .fst (.comp .snd .snd)) c) c') (m + m' + 24) :=
  (ev_get (h.comp (r' := table (weighed P.form.G.f)) (e' := wts (G := P.H) (trueAt κ S)) fun _ u => ⟨_, 5, rfl, u.2.2.1, le_rfl⟩) h').le (by omega)
/-- The chart, the context, the notes, and what came from below. -/
def bench (κ : Fin P.G.U) (S : Finset (Party P.G)) (a : Rho × Mat) (n : Noted P) (g : Got P.H) (w : Val) : Prop :=
  chart κ S () w.fst ∧ ctx (P.at κ S) a w.snd.fst ∧ noted n w.snd.snd.fst ∧ got g w.snd.snd.snd
abbrev meet' (κ : Fin P.G.U) (S : Finset (Party P.G)) (a : Rho × Mat) (n : Noted P) (g : Got P.H) (x : Need (P.at κ S).G) : Low P x.Ans := meet (X := P.Y) (P.list κ S) P.E a n g x
def needFees (y : Rates) : Fees := ⟨y.γ + 2 ^ 13, y.lot, y.lot + 2 ^ 36, 192 * y.lot, 0⟩
variable {a : Rho × Mat} {n : Noted P} {g : Got P.H} {w : Val}
abbrev realBy (P : Pool) [Sound P] (r : Code) : Code := ownBy r (.comp (needsCode P.form) (.pair (.comp .fst (.comp .snd .fst)) .snd)) (.comp .fst .fst)
/-- A need that the forger meets as the protocol does. -/
theorem ex_real (hR : RouteCode P.form) (h : bench κ S a n g w) (x : Need (P.at κ S).G) (hx : Ready y.W x) (ho : ¬ Opens x) :
    Ex lib 0 (port P y) (pair w (needed x)) (ownCode (X := P.Y) (P.list κ S) (real a.2 x) : Low P x.Ans) (fun r u => u = code r ∧ Met x r) (realBy P hR.code)
      ((stepPort (P.at κ S).G y.W (needFees y)).fee x - 1000) := by
  obtain ⟨j, e, l, -⟩ := real_ex (γ := y.γ + 2 ^ 11 + 2 ^ 11) (α := y.α + 2 ^ 11 + 2 ^ 11) (β := y.δ + 2 ^ 11 + 2 * (y.β + 2 ^ 11) + 2 ^ 31) (σ := 0) x hx h.2.1.1 (absurd · ho)
  refine (ex_own hR (rd (.comp .fst .fst) 3 h.1) (e.after (k := 7) rfl)).mono (fun _ _ => id) ?_
  have N := (extents (P := P)).1
  rcases x with x | _ | _ | _ | _ | _ | _ | _ <;> first | exact absurd trivial ho | simp only [stepPort, realFees, needFees, Rates.lot] at *
  · have := toll_up (y.γ + 2 ^ 11 + 2 ^ 11 + 2 ^ 11) (code (0, x)).size
    rw [show y.γ + 2 ^ 11 + 2 ^ 11 + 2 ^ 11 + 2 ^ 11 = y.γ + 2 ^ 13 by omega] at this; omega
  all_goals omega
theorem zeroSealed : Made 70000 fun c => ∀ v, Ev lib v (0 : Dig × Cover P.H) asCode c 70000 :=
  have s := (sealed_size (F := P.form) 0).trans (show 69701 ≤ 70000 by decide)
  ⟨quote (code (0 : Dig × Cover P.H)), fun v => ⟨_, _, run_quote lib v _, rfl, s⟩, (size_quote _).trans_le s⟩
/-- The label of a need on one lot: on (the bench, (a tag, the code of `e`)) or (the bench, (a tag, the code of (`e`, `l`))). -/
theorem filled_at {e : Label (P.at κ S).G} {t : Val} (h : bench κ S a n g w) (he : Ev lib (pair w t) e asCode c 5) : Ev lib (pair w t) ((P.list κ S).Filled e.2.1) (sized 2)
    (.ite (.ite (ap .sub (.num P.form.G.f) (ap .get (.comp .fst (.comp .fst .fst)) (.comp (.comp .fst .snd) c))) (.num 0) (.num 1)) (.num 0) (.num 1)) 80 :=
  (ev_filled (rd (.comp .fst .fst) 3 h.1) (sized_of_code (ev_part he (.comp .fst .snd) 3 (y := e.2.1)) (size_party (F := P.form) _))).le (by decide)
variable (P) in
theorem sealed_met (hR : RouteCode P.form) : Made 180000 fun c => ∀ (y : Rates) κ S a n g w (e : Label (P.at κ S).G), bench κ S a n g w →
    Ex lib 0 (port P y) (pair w (needed (.sealed e))) (meet' κ S a n g (.sealed e)) asCode c (y.lot - 300) := by
  have : Sized hR.code (2 ^ 16) := ⟨(Exists.choose_spec hR).2⟩
  apply Exists.intro
  refine ⟨fun y κ S a n g w e h => ?_, ?_⟩
  · exact (ex_if (filled_at h ((rd (r := asCode) (x := e) (.comp .snd .snd) 3 rfl).le (show 3 ≤ 5 by decide))) (fun _ => (ex_real (y := y) hR h (.sealed e) trivial nofun).mono (fun _ _ u => u.1) le_rfl) fun _ =>
      ex_pure (Ev.caseOption (fun o : Option ((Lot P.H → Dig × Cover P.H) × (Lot P.H → Party P.H → Dealt)) => o.elim 0 (·.1 e.2.2))
        (ev_noted (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 h.2.2.1) (rd (x := (e.1, e.2.1)) (.comp (.pair .fst (.comp .fst .snd)) (.comp .snd .snd)) 9 rfl))
        (zeroSealed.spec _) fun z => ev_nth (n := P.form.Λ) (f := z.a.1) (extents (P := P)).2.1 (rd (.comp .fst .snd) 3 (congrArg Val.fst z.ok))
          (rd (r := sized 14) (x := e.2.2) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 ⟨rfl, size_lot (F := P.form) _⟩))).mono (fun _ _ => id)
      (by simp only [stepPort, needFees, Rates.lot]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
theorem points_met (hR : RouteCode P.form) : Made 112000 fun c => ∀ (y : Rates) κ S a n g w (e : Label (P.at κ S).G), bench κ S a n g w →
    Ex lib 0 (port P y) (pair w (needed (.points e))) (meet' κ S a n g (.points e)) asCode c (y.lot + 2 ^ 36 - 300) := by
  have : Sized hR.code (2 ^ 16) := ⟨(Exists.choose_spec hR).2⟩
  have N := (extents (P := P)).1
  apply Exists.intro
  refine ⟨fun y κ S a n g w e h => ?_, ?_⟩
  · have far : Ev lib (pair w (needed (.points e))) (RangeKeys.through (G := P.H) (trueAt κ S) 0 (n.at P.E e)) asCode _ _ :=
      (evAfter (c' := .pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.comp .snd .snd)) (k := 11) ((noteAt_made P).spec n _ e h.2.2.1) rfl).keep fun t u =>
        Seeds.ev_coded (n := P.form.N) (N.trans (by decide)) fun l => by
          rw [through_wts]
          exact (ev_thru (ev_true (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 h.1) (rd .snd 1 ⟨rfl, size_party (F := P.form) l⟩)) (rd (.num 0) 1 dealt_zero)
            (rd (.comp .snd .fst) 3 u)).comp (storeDealt.spec lib _)
    exact (ex_if (filled_at h ((rd (r := asCode) (x := e) (.comp .snd .snd) 3 rfl).le (show 3 ≤ 5 by decide))) (fun _ => (ex_real (y := y) hR h (.points e) trivial nofun).mono (fun _ _ u => u.1) le_rfl)
      fun _ => ex_pure far).mono (fun _ _ => id) (by simp only [stepPort, needFees, Rates.lot]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
theorem spare_met (hR : RouteCode P.form) : Made 114000 fun c => ∀ (y : Rates) κ S a n g w (e : Label (P.at κ S).G) l, bench κ S a n g w →
    Ex lib 0 (port P y) (pair w (needed (.spare e l))) (meet' κ S a n g (.spare e l)) (fun r u => u = code r ∧ Little 24 r.2.1) c (y.lot - 300) := by
  have : Sized hR.code (2 ^ 16) := ⟨(Exists.choose_spec hR).2⟩
  obtain ⟨N, L, -⟩ := extents (P := P)
  apply Exists.intro
  refine ⟨fun y κ S a n g w e l h => ?_, ?_⟩
  · obtain ⟨o, e₁, e₂, e₃⟩ := h.2.2.2.1
    let v := pair w (needed (.spare e l))
    let x := g.spares (moved κ S e.2.1) e.2.2
    have small : Little 24 x.2.1 := by
      unfold x; rw [e₂]; cases o
      exacts [⟨fun _ => (by decide : (code (0 : ℤ)).size ≤ 24), fun _ => (by decide : (code (0 : ℤ)).size ≤ 24)⟩, e₃ _ rfl _ _]
    have cell : Ev lib v x asCode _ _ := e₂ ▸ Ev.caseOption (fun o : Option (Spot P → Fin P.Λ → Dealt × Pair × (Fin 17 → Fq)) => o.getD 0 (moved κ S e.2.1) e.2.2)
      (Nilas.Core.code_maybe (rd (v := v) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 e₁)) (zeroSpare_made.spec lib _) fun z =>
        ev_nth (n := P.form.Λ) L (ev_nth (n := P.form.N) (f := z.a) N (ev_snd z.ok) (ev_moved (rd (.comp .fst (.comp .fst .fst)) 5 h.1)
          (rd (r := sized 8) (x := e.2.1) (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .snd .fst))))) 11 ⟨rfl, size_party (F := P.form) _⟩)))
          (rd (r := sized 14) (x := e.2.2) (.comp .snd (.comp .snd (.comp .fst (.comp .snd (.comp .snd .fst))))) 11 ⟨rfl, size_lot (F := P.form) _⟩)
    have far : Ev lib v (RangeKeys.through (G := P.H) (trueAt κ S) (x.2.2, modq x.2.1.1) (n.at P.E e) l, x.2) (fun r u => u = code r ∧ Little 24 r.2.1) _ _ := cell.keep fun t u => by
      subst u
      have op := evAfter (v := pair v (code x)) (c' := .comp .snd (.comp .snd .snd)) (k := 5) ((loadNums 17 17 le_rfl (by decide)).spec lib x.2.2) rfl
      have vc := (evAfter (v := pair v (code x)) (c' := .comp .fst (.comp .snd .snd)) (k := 5) (Nilas.loadPair.spec lib 24 x.2.1 small) rfl).comp fun t p =>
        evAfter (v := t) (c' := .fst) (k := 1) (modq5.spec 24 lib x.2.1.1 _ p.1) rfl
      have at' := evAfter (v := pair v (code x)) (c' := .comp (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.comp .fst (.comp .snd .snd))) .fst) (k := 15)
        ((noteAt_made P).spec n _ e h.2.2.1) rfl
      rw [through_wts]
      exact (code_pair ((ev_thru (x := (x.2.2, modq x.2.1.1)) (ev_true (rd (.comp .fst (.comp .fst .fst)) 5 h.1)
        (rd (r := sized 8) (x := l) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, size_party (F := P.form) l⟩)) (ev_both op vc) at').comp (storeDealt.spec lib _))
        (rd (x := x.2) (.comp .snd .snd) 3 rfl)).as fun _ p => ⟨p, small⟩
    exact (ex_if (filled_at h (rd (.comp .fst (.comp .snd .snd)) 5 rfl)) (fun _ => ex_real (y := y) hR h (.spare e l) trivial nofun) fun _ => ex_pure far).mono (fun _ _ => id)
      (by simp only [stepPort, needFees, Rates.lot]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P) in
/-- On (the bench, the code of (κ, π, w, l)): the shares of the lots of filled honest dealers. -/
theorem filled_made (hR : RouteCode P.form) : Made 70000 fun c => ∀ (y : Rates) κ S a n g w k (π : Plan (P.at κ S).G) (o : Option ℕ) (l : Spot P), Tidy π.deal → (∀ v ∈ o, v < 2 ^ 13) →
    bench κ S a n g w → Ex lib 0 (port P y) (pair w (code (k, π, o, l))) (filledShares (X := P.Y) (P.list κ S) k l π o : Low P _) (table dealt) c (43 * y.lot) := by
  have : Sized hR.code (2 ^ 16) := ⟨(Exists.choose_spec hR).2⟩
  have d := (extents (P := P)).2.2.2.1
  apply Exists.intro
  refine ⟨fun y κ S a n g w k π o l t ho h => ?_, ?_⟩
  · let v := pair w (code (k, π, o, l))
    refine (Ex.each (N := 43) (hk := up_as P.form.G.D d) (s := fun _ => dealt) (h := fun i => by
      have p := evAfter (v := pair v i.w) (c' := .pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) .snd)) (k := 19)
        ((place_made P.form).spec lib π o i.a t ho) (by rw [i.ok.1]; rfl)
      exact Ex.from (ev_id (r := fun _ z => z = pair v i.w) (x := ()) rfl |>.two p) fun _ ⟨_, _, e, e₁, e₂⟩ => by
        subst e e₁; obtain ⟨rfl, -⟩ := e₂
        have who : Ev lib (pair (pair v i.w) (code (π.place o i.a))) (π.place o i.a).1 (sized 8) _ _ := rd (.comp .fst .snd) 3 ⟨rfl, size_party (F := P.form) _⟩
        have ch {u} : Ev lib (pair (pair v i.w) u) () (chart κ S) _ _ := rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 h.1
        exact ex_if (ev_and (ev_not (evMem (h := rd (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 h.2.1.2.1) (h' := who))) (ev_filled ch who))
          (fun _ => Ex.mapBy (f := (·.share l)) (ex_own hR ch (ask_coins (code_pair (rd (x := k) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl) (ev_snd rfl)))) fun z =>
            evAfter (c' := .pair .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))))) (k := 15) (shareOf.spec lib z.a l _ z.ok) rfl)
          fun _ => ex_pure (rd (.num 0) 1 dealt_zero))).mono (fun _ _ => id) (by simp only [size_43, Rates.lot]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_shifts (hS : ShiftCode P) {l : Spot P} (h : Ev lib v () (chart κ S) c m) (h' : Ev lib v l (sized 8) c' m') :
    Ev lib v (shifts κ S (moved κ S l) l) (weighed P.form.G.f) (.comp hS.code (.pair c (.pair (ap .get (.comp .fst c) c') c'))) (2 * m + 2 * m' + 2 ^ 18 + 23) :=
  ((h.two ((ev_moved h h').two h')).comp fun _ ⟨_, _, e, q₁, _, _, e', q₂, q₃⟩ => by rw [e, e', q₂.1, q₃.1]; exact hS.spec κ S _ _ _ q₁).le (by omega)
variable (P) in
theorem openings_met (hR : RouteCode P.form) (hS : ShiftCode P) : Made 73000 fun c => ∀ (y : Rates) κ S a n g w k π o l, Ready (G := (P.at κ S).G) y.W (.openings k π o l) → bench κ S a n g w →
    Ex lib 0 (port P y) (pair w (code (k, π, o, l))) (meet' κ S a n g (.openings k π o l)) asCode c (44 * y.lot) := by
  have : Sized hS.code 500 := ⟨(Exists.choose_spec hS).2⟩
  obtain ⟨-, -, f, d, -⟩ := extents (P := P)
  apply Exists.intro
  refine ⟨fun y κ S a n g w k π o l hx h => ?_, ?_⟩
  · have ho : ∀ v ∈ o.map (·.1), v < 2 ^ 13 := by simpa using fun a b u => (hx.2 (a, b) u).1
    have a' : Ev lib (code (k, π, o, l)) (o.map (·.1)) asCode (.ite (.comp .fst (.comp .snd .snd)) (.pair (.num 1) (.comp (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))) (.num 0)) 20 :=
      (Ev.branch (p := o ≠ none) (t := o) (rt := asCode) (m' := 12) (m'' := 1) (rd _ 5 rfl) (fun _ e => by subst e; cases o; exacts [⟨fun _ h => h rfl, fun _ => rfl⟩, ⟨nofun, fun h => (h nofun).elim⟩])
        (fun hp => by obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hp; exact ⟨_, _, rfl, rfl, le_rfl⟩)
        fun hp => by obtain rfl : o = none := not_not.1 hp; exact ⟨_, _, rfl, rfl, le_rfl⟩).le (by decide)
    have b' := code_pair (rd (E := lib) (v := code (k, π, o, l)) (x := k) .fst 1 rfl) (code_pair (rd (x := π) (.comp .fst .snd) 3 rfl)
      (code_pair a' (rd (x := l) (.comp .snd (.comp .snd .snd)) 5 rfl)))
    obtain ⟨p, e₁, e₂⟩ := h.2.2.2.2.1
    let v := pair w (code (k, π, o.map (·.1), l))
    have main : Ex lib 0 (port P y) v (meet' κ S a n g (.openings k π o l)) asCode _ _ := Ex.mapBy ((filled_made P hR).spec y κ S a n g w k π _ l hx.1 ho h) fun z =>
      Seeds.ev_coded (n := P.form.G.D) (m := 9000000) (d.trans (by decide)) fun i => Ev.le ((ev_place (V := P.at κ S) hx.1 ho i (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl)
        (rd (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 rfl) (ev_snd ⟨rfl, (size_place (F := P.form) i).trans (by decide +kernel)⟩)).keep fun t u => by
          obtain ⟨rfl, -⟩ := u
          let e := π.place (o.map (·.1)) i
          let x := pair (pair (pair v z.w) (code i)) (code e)
          have ch : Ev lib x () (chart κ S) _ _ := rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 h.1
          have hi : Ev lib x i (sized 7) _ _ := rd (.comp .snd .fst) 3 ⟨rfl, size_place (F := P.form) i⟩
          have ops : Ev lib x (g.ops i) (nums 17) _ _ := e₂ ▸ Ev.caseOption (fun p : Option (Fin P.H.D → Fin 17 → Fq) => p.getD 0 i) (Nilas.Core.code_maybe
            (rd (v := x) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 e₁)) (rd (.num 0) 1 (nums_zero 17)) fun s =>
              ev_code (ev_nth (n := P.form.G.D) (f := s.a) d (ev_snd s.ok) (ev_left hi _)) ((loadNums 17 17 le_rfl (by decide)).spec lib _)
          have at' := (evAfter (v := x) (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))))
            (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) .snd)) (k := 25) ((noteAt_made P).spec n _ (k, e) h.2.2.1) rfl).comp fun _ s => (parted (F := P.form) (ev_id s)).1
          have far := ((ev_shifts hS ch (rd (r := sized 8) (x := l) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13
            ⟨rfl, size_party (F := P.form) l⟩)).two (ops.two at')).comp fun _ ⟨_, _, r, q₁, _, _, r', q₂, q₃⟩ => r ▸ r' ▸ (lin_made 17 17 _ le_rfl (by decide) f).spec lib _ _ _ _ _ _ q₁ q₂ q₃
          exact Seeds.ev_store_nums (N := 17) le_rfl (by decide) (ev_if (ev_filled ch (rd (r := sized 8) (x := e.1) (.comp .fst .snd) 3 ⟨rfl, size_party (F := P.form) _⟩))
            ((ev_get (rd (.comp .snd (.comp .fst .fst)) 5 z.ok) hi).comp (c' := .fst) (e' := (z.a i).1) (r' := nums 17) fun _ s => ⟨_, 1, rfl, s.1, le_rfl⟩)
            (far.as (e' := shift (P.list κ S) P.E (moved κ S l) (g.ops i) (fun j => (n.at P.E (k, e) j).1) l) fun _ s => by rw [shift_eq]; exact s))) (by decide)
    exact (Ex.from ((rd (r := fun _ z => z = w) (x := ()) .fst 1 rfl).two (evAfter (c' := .snd) (k := 1) b' rfl)) fun _ ⟨_, _, e, e₁, e₂⟩ => by
      subst e e₁ e₂; exact main).mono (fun _ _ => id) (by simp only [Rates.lot]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- What the noted points of the lot at place `i` add to a share at `l`. -/
def away (κ : Fin P.G.U) (S : Finset (Party P.G)) (n : Noted P) (k : Fin P.G.U) (π : Plan (P.at κ S).G) (o : Option ℕ) (l : Spot P) (i : Fin P.form.G.D) : Dealt :=
  if (P.list κ S).Filled (π.place o i).1 then 0 else (shifts κ S (moved κ S l) l).1 • 0 + ∑ j, (shifts κ S (moved κ S l) l).2 j • n.at P.E (k, π.place o i) j
omit [Sound P] in
theorem away_sum (k π o l) : ∑ j, (shifts κ S (moved κ S l) l).2 j • RangeKeys.Lists.noted (P.list κ S) P.E k n π o j = ∑ i, (away κ S n k π o l i).2 := by
  simp only [RangeKeys.Lists.noted, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold away; split_ifs <;> simp [Prod.snd_sum]
variable (P) in
/-- On (the bench, the code of (κ, π, w, l)): the sum of all parts of a share but the value from below. -/
theorem whole_made (hR : RouteCode P.form) (hS : ShiftCode P) : Made 76000 fun c => ∀ (y : Rates) κ S a n g w k (π : Plan (P.at κ S).G) (o : Option ℕ) (l : Spot P), Tidy π.deal →
    (∀ v ∈ o, v < 2 ^ 13) → bench κ S a n g w → Ex lib 0 (port P y) (pair w (code (k, π, o, l))) (filledShares (X := P.Y) (P.list κ S) k l π o : Low P _)
      (fun x u => vec 5 (∑ i, (x i).2 + ∑ i, (away κ S n k π o l i).2) u) c (44 * y.lot) := by
  have : Sized hS.code 500 := ⟨(Exists.choose_spec hS).2⟩
  have d := (extents (P := P)).2.2.2.1
  apply Exists.intro
  refine ⟨fun y κ S a n g w k π o l t ho h => ?_, ?_⟩
  · let v := pair w (code (k, π, o, l))
    have far : Ev lib v (away κ S n k π o l) (table dealt) _ _ := ev_table (n := P.form.G.D) d fun i => (ev_place (V := P.at κ S) t ho i (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl)
      (rd (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 rfl) (ev_snd ⟨rfl, (size_place (F := P.form) i).trans (by decide +kernel)⟩)).keep fun s u => by
        obtain ⟨rfl, -⟩ := u
        let x := pair (pair v (code i)) (code (π.place o i))
        have ch : Ev lib x () (chart κ S) _ _ := rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 h.1
        exact ev_if (ev_filled ch (rd (r := sized 8) (x := (π.place o i).1) (.comp .fst .snd) 3 ⟨rfl, size_party (F := P.form) _⟩)) (rd (.num 0) 1 dealt_zero)
          (ev_thru (ev_shifts hS ch (rd (r := sized 8) (x := l) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 ⟨rfl, size_party (F := P.form) l⟩))
            (rd (.num 0) 1 dealt_zero) (evAfter (v := x) (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))
              (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) .snd)) (k := 21) ((noteAt_made P).spec n _ (k, π.place o i) h.2.2.1) rfl))
    exact (ex_more ((filled_made P hR).spec y κ S a n g w k π o l t ho h) (r' := fun x u => vec 5 (∑ i, (x i).2 + ∑ i, (away κ S n k π o l i).2) u) fun z =>
      ((evAfter (c' := .snd) (k := 1) ((sum_made P.form).spec (V := P.at κ S) lib _ _ z.ok) rfl).via
        (ev_left (far.comp ((sum_made P.form).spec (V := P.at κ S) lib _)) _) (addFive.spec lib _ _)).as fun _ => id).mono (fun _ _ => id) (by simp only [size_43, Rates.lot]; omega)
  · exact Sized.out.trans (by decide +kernel)
omit [Sound P] in
theorem response_eq (A C z : Vec 5 Fq) (k π j l x) : A + ∑ i, (away κ S n k π (some j) l i).2 + scale x (C + ∑ i, (away κ S n k π none l i).2) +
    ((shifts κ S (moved κ S l) l).1 • z + ∑ i, (shifts κ S (moved κ S l) l).2 i • (0 : Fin P.form.G.f → Vec 5 Fq) i) = A + scale x C + shift (P.list κ S) P.E (moved κ S l) z
      (fun i => RangeKeys.Lists.noted (P.list κ S) P.E k n π (some j) i + scale x (RangeKeys.Lists.noted (P.list κ S) P.E k n π none i)) l := by
  rw [shift_eq, ← away_sum, ← away_sum, show ∑ i, (shifts κ S (moved κ S l) l).2 i • (0 : Fin P.form.G.f → Vec 5 Fq) i = 0 from sum_eq_zero fun _ _ => smul_zero _, add_zero]
  simp only [Common.scale_add, Common.scale_sum, Common.scale_smul, smul_add, sum_add_distrib]
  exact (by intros; abel : ∀ A B C D E : Vec 5 Fq, A + B + (C + D) + E = A + C + (E + (B + D))) _ _ _ _ _
variable (P) in
theorem response_met (hR : RouteCode P.form) (hS : ShiftCode P) : Made 170000 fun c => ∀ (y : Rates) κ S a n g w k π j l x, Ready (G := (P.at κ S).G) y.W (.response k π j l x) →
    bench κ S a n g w → Ex lib 0 (port P y) (pair w (code (k, π, j, l, x))) (meet' κ S a n g (.response k π j l x)) asCode c (90 * y.lot) := by
  have : Sized hS.code 500 := ⟨(Exists.choose_spec hS).2⟩
  have f := (extents (P := P)).2.2.1
  apply Exists.intro
  refine ⟨fun y κ S a n g w k π j l x hx h => ?_, ?_⟩
  · obtain ⟨p, e₁, e₂⟩ := h.2.2.2.2.2
    let v := pair w (code (k, π, j, l, x))
    refine (ex_then (((whole_made P hR hS).spec y κ S a n g w k π (some j) l hx.1 (by simpa using hx.2.1) h).after (v := v) (c' := .pair .fst (.comp (.pair .fst (.pair (.comp .fst .snd)
      (.pair (.pair (.num 1) (.comp .fst (.comp .snd .snd))) (.comp .fst (.comp .snd (.comp .snd .snd)))))) .snd)) (k := 26) rfl) fun o =>
        ex_then (((whole_made P hR hS).spec y κ S a n g w k π none l hx.1 nofun h).after (c' := .pair (.comp .fst .fst) (.comp (.pair .fst (.pair (.comp .fst .snd)
          (.pair (.num 0) (.comp .fst (.comp .snd (.comp .snd .snd)))))) (.comp .snd .fst))) (k := 23) rfl) fun o' => by
          let u := pair (pair v o.w) o'.w
          have ch : Ev lib u x ball _ _ := (rd (E := lib) (v := u) (x := x) (w := code x) (r := Cost.listed (sized 5)) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) 13
            (Exists.intro _ (And.intro (code_listed x) fun i => And.intro rfl (hx.2.2 i)))).load fun z => ev_id z.ok
          have b : Ev lib u (∑ i, (o'.a i).2 + ∑ i, (away κ S n k π none l i).2) (vec 5) .snd 1 := ev_snd o'.ok
          have z : Ev lib u g.z (vec 5) _ _ := e₂ ▸ Ev.caseOption (fun p : Option (Vec 5 Fq) => p.getD 0) (Nilas.Core.code_maybe
            (rd (v := u) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))))) 15 e₁)) (rd (.num 0) 1 (nums_zero (5 * 256))) fun s =>
              ev_code (ev_snd s.ok) (loadFive.spec lib _)
          have far := ((ev_shifts hS (rd (v := u) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 h.1) (rd (r := sized 8) (x := l)
            (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) 13 ⟨rfl, size_party (F := P.form) l⟩)).two (z.two (rd (.num 0) 1
              (Seeds.table_zero (α := Fin P.form.G.f) (nums_zero (5 * 256)))))).comp fun _ ⟨_, _, r, q₁, _, _, r', q₂, q₃⟩ => r ▸ r' ▸ (lin_made (5 * 256) 1280 _ le_rfl (by decide) f).spec lib _ _ _ _ _ _ q₁ q₂ q₃
          refine ex_pure ((((ev_sf o.ok).via (inferInstance : Ev lib u (scale x (∑ i, (o'.a i).2 + ∑ i, (away κ S n k π none l i).2)) (vec 5) _ _) (addFive.spec lib _ _)).via far
            (addFive.spec lib _ _)).store (N := 5 * 256) |>.as fun _ s => s.trans (congrArg code ?_))
          exact response_eq ..).mono (fun _ _ => id)
      (by simp only [wd_eq, show Nat.size 256 = 9 by decide, show Nat.size (5 * 256) = 11 by decide, Rates.lot]; omega)
  · exact Sized.out.trans (by decide +kernel)
def meetCases (P : Pool) [Sound P] (hR : RouteCode P.form) (hS : ShiftCode P) : List Code := [realBy P hR.code, realBy P hR.code, realBy P hR.code, (sealed_met P hR).code, (points_met P hR).code,
  (spare_met P hR).code, .comp (openings_met P hR hS).code (.pair .fst (.comp .snd .snd)), .comp (response_met P hR hS).code (.pair .fst (.comp .snd .snd))]
variable (P) in
theorem meet_made (hR : RouteCode P.form) (hS : ShiftCode P) : Made (2 ^ 20) fun c => ∀ (y : Rates) κ S a n g w, bench κ S a n g w →
    Vias lib 0 (stepPort (P.at κ S).G y.W (needFees y)) (port P y) w (meet' κ S a n g) c := by
  have : Sized hR.code (2 ^ 16) := ⟨(Exists.choose_spec hR).2⟩
  refine ⟨pick (.comp .fst .snd) (meetCases P hR hS) 0, fun y κ S a n g w h => Vias.of (fun _ _ h => nomatch h.1) fun x v hx => ?_, by
    unfold meetCases; exact Sized.out.trans (by decide +kernel)⟩
  obtain rfl : v = needed x := Sum.inl.inj hx.1
  have one : ∃ j ≤ 7, ∃ c m, (needed x).fst = num j ∧ (meetCases P hR hS)[j]? = some c ∧ Ex lib 0 (port P y) (pair w (needed x)) (meet' κ S a n g x) (fun r u => u = code r ∧ Met x r) c m ∧
      m + 200 ≤ (stepPort (P.at κ S).G y.W (needFees y)).fee x := by
    have big : 2 ^ 33 ≤ y.lot := Nat.le_add_left ..
    rcases x with x | ⟨e, op⟩ | ⟨e, op⟩ | e | e | ⟨e, l⟩ | ⟨k, π, o, l⟩ | ⟨k, π, j, l, x⟩
    · exact ⟨0, by decide, _, _, rfl, rfl, ex_real hR h (.hash x) trivial nofun, by
        have : 2 ^ 13 ≤ toll (y.γ + 2 ^ 13) (code (0, x)).size := (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        simp only [stepPort, needFees]; omega⟩
    · exact ⟨1, by decide, _, _, rfl, rfl, ex_real hR h (.commit e op) trivial nofun, by simp only [stepPort, needFees]; omega⟩
    · exact ⟨2, by decide, _, _, rfl, rfl, ex_real hR h (.test e op) trivial nofun, by simp only [stepPort, needFees]; omega⟩
    · exact ⟨3, by decide, _, _, rfl, rfl, ((sealed_met P hR).spec y κ S a n g w e h).mono (fun _ _ u => ⟨u, trivial⟩) le_rfl, by simp only [stepPort, needFees]; omega⟩
    · exact ⟨4, by decide, _, _, rfl, rfl, ((points_met P hR).spec y κ S a n g w e h).mono (fun _ _ u => ⟨u, trivial⟩) le_rfl, by simp only [stepPort, needFees]; omega⟩
    · exact ⟨5, by decide, _, _, rfl, rfl, (spare_met P hR).spec y κ S a n g w e l h, by simp only [stepPort, needFees]; omega⟩
    · exact ⟨6, by decide, .comp (openings_met P hR hS).code (.pair .fst (.comp .snd .snd)), _, rfl, by simp only [meetCases, List.getElem?_cons_succ, List.getElem?_cons_zero], (((openings_met P hR hS).spec y κ S a n g w k π o l hx.2 h).after (k := 5) rfl).mono (fun _ _ u => ⟨u, trivial⟩) le_rfl, by
        change 44 * y.lot + 5 + 1 + 200 ≤ 192 * y.lot; generalize y.lot = L at *; omega⟩
    · exact ⟨7, by decide, .comp (response_met P hR hS).code (.pair .fst (.comp .snd .snd)), _, rfl, by simp only [meetCases, List.getElem?_cons_succ, List.getElem?_cons_zero], (((response_met P hR hS).spec y κ S a n g w k π j l x hx.2 h).after (k := 5) rfl).mono (fun _ _ u => ⟨u, trivial⟩) le_rfl, by
        change 90 * y.lot + 5 + 1 + 200 ≤ 192 * y.lot; generalize y.lot = L at *; omega⟩
  obtain ⟨j, hj, c, m, e, hc, H, l⟩ := one
  have := Nat.size_le.2 (show j < 2 ^ 3 by omega)
  have := Nat.mul_le_mul (show j + 1 ≤ 8 by omega) (show 3 + 3 * j.size + 6 ≤ 18 by omega)
  exact ⟨_, Ex.pick (tag := .comp .fst .snd) (m := 3) (congrArg (fun y => (pure (y, 3) : Run _)) e) hc H, by omega⟩
end Cost.Range.Lists
