import Cost.Proof.Range.LateTools
import Cost.Proof.Range.Procs
/-! # Echoes of a request, pads and the share of a response -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open ShortLived (charge worst)
open Cost.Nilas (ex_then ex_if ex_pure ex_keep code_pair code_some sized_of_code via_if via_opt via_pure via_then dig_size pad_size size_fn size_nat)
open Short (ev_both Few)
variable {α : Type} {F : Form} {V : View F} {W : ℕ} {y : Fees} {E : Library} {v w : Val} {c c' : Code} {b k m m' : ℕ}

local instance : Data Val := ⟨id⟩
abbrev lift (G : Setting) (x : Need G) : Step G x.Ans := call (R := Need.Ans) x
theorem wide_large : 2 ^ 19 ≤ wide F := by
  have : 1 * 2 ≤ (F.N + 1) * (F.Λ + 2) := Nat.mul_le_mul (by omega) (by omega)
  unfold wide; omega
theorem deny [Data α] {s : State V.G} (h : Ev E v s (full V W) c m) : Ev E v ((none : Option α), s) (left' V W) (.pair (.num 0) c) (m + 2) :=
  (ev_both (⟨_, 1, rfl, ⟨rfl, le_trans (by decide) wide_large⟩, le_rfl⟩ : Ev E v (none : Option α) (sized (wide F)) (.num 0) 1) h).le (by omega)
theorem grant [Data α] {x : α} {s : State V.G} (h : Ev E v x asCode c m) (e : (code x).size ≤ 2 ^ 18) (h' : Ev E v s (full V W) c' m') :
    Ev E v (some x, s) (left' V W) (.pair (.pair (.num 1) c) c') (m + m' + 4) :=
  (ev_both (sized_of_code (code_some h) ((size_tag le_rfl e).trans (le_trans (by decide) wide_large))) h').le (by omega)
theorem first_same {X : Type} [Data X] (o : Option (Dig × X)) (d : Dig) : code (code o).snd.fst = code d ↔ o.map (·.1) = some d := by
  cases o with
  | none =>
    have : 0 < pack (List.ofFn d) := by rw [pack_eq]; positivity
    exact ⟨fun e => absurd (num.inj (show num 0 = num (pack (List.ofFn d)) from e)) this.ne, nofun⟩
  | some x => exact ⟨fun e => congrArg some (code_inj (show code x.1 = code d from e)), fun e => by cases e; rfl⟩
variable [h : Roomy F]
include h
instance : Few F.n := ⟨ranges.2.2.2.2.2.2.1.trans (by decide)⟩
theorem size_tail {i : ℕ} {r : Request V.G} (u : Brief W i r) : (code r).snd.size ≤ 29700 := by
  have := pad_size (small (F := F)).2.1 r.sum; have a : (code r.mu).size = 514 := by rw [bytes_size, u.2.2]
  change (code r.mu).size + (code r.sum).size + 1 ≤ _; omega
theorem size_request {i : ℕ} {r : Request V.G} (u : Brief W i r) : (code r).size ≤ W + 29701 := by
  have := size_tail u; have := u.2.1; change (code r.msg).size + (code r).snd.size + 1 ≤ _; omega
variable (F) in
/-- On (the code of (κ, l), the code of the plan, the code of (index, request), the state). -/
theorem echoed_made : Made 5600 fun c => ∀ {V : View F} E W (s : State V.G) w κ (l : Party V.G) π i r, full V W s w → Tidy π.deal → Brief W i r →
    Ev E (pair (code (κ, l)) (pair (code π) (pair (code (i, r)) w))) (Quorum (s.Echoed κ π i r)) (sized 2) c (2 ^ 39) := by
  apply Exists.intro
  refine ⟨fun {V} E W s w κ l π i r hs t br => ?_, ?_⟩
  · let u := pair (code (κ, l)) (pair (code π) (pair (code (i, r)) w))
    exact (ev_quorum (v := u) (fun j => (ev_bad' (rd (.comp (.comp .snd (.comp .snd .snd)) .fst) 7 hs) (ev_snd (r := sized 8) ⟨rfl, size_party j⟩)).le (by decide)) fun j => by
      have a : Ev E (pair u (code j)) (s.proc κ j) (process W) _ _ := ev_proc (rd (.comp (.comp .snd (.comp .snd .snd)) .fst) 7 hs)
        (rd (r := sized 523) (.pair (.comp .fst (.comp .fst .fst)) .snd) 7 ⟨rfl, size_pair κ j⟩)
      have one := ev_same (p := (s.proc κ j).plan = some π) ((ev_plan a).as (r' := sized (2 ^ 30 + 3)) fun _ u => ⟨u.1, u.1 ▸ size_some size_plan⟩)
        (sized_of_code (b := 2 ^ 30 + 3) (code_some (rd (.comp (.comp .fst .snd) .fst) 5 rfl)) (size_some size_plan)) (some_same' (hs.2.1 (κ, j)).2.2.1.2 t)
      have cell := ev_get ((ev_req a).as fun _ u => u.1) (rd (r := sized 14) (x := i) (.comp (.comp .fst (.comp .fst (.comp .snd .snd))) .fst) 9 ⟨rfl, size_nat br.1⟩)
      have tail := cell.comp (c' := .comp .snd .snd) (m' := 3) (e' := (code ((s.proc κ j).req i)).snd.snd) (r' := sized 29700) fun z e => ⟨_, 3, rfl, ⟨e ▸ rfl, by
        rw [show z = _ from e]
        cases g : (s.proc κ j).req i
        exacts [(by decide : (num 0).size ≤ 29700), size_tail ((hs.2.1 (κ, j)).2.2.2.2.1.2 i _ g)]⟩, le_rfl⟩
      have two := ev_same (p := ∃ r' ∈ (s.proc κ j).req i, r'.mu = r.mu ∧ r'.sum = r.sum) tail
        (rd (r := sized 29700) (x := (code r).snd) (.comp (.comp .snd (.comp .snd (.comp .fst (.comp .snd .snd)))) .fst) 11 ⟨rfl, size_tail br⟩) (by
          cases (s.proc κ j).req i
          · exact ⟨nofun, nofun⟩
          · exact ⟨fun e => ⟨_, rfl, Prod.ext_iff.1 (code_inj (α := Bytes × Pad V.G.b) (a := (_, _)) (b := (r.mu, r.sum)) e)⟩, fun ⟨_, e, a, b⟩ => by
              cases e; exact congrArg (code (α := Bytes × Pad V.G.b)) (Prod.ext a b)⟩)
      exact ev_and one two).le (by norm_num)
  · exact Sized.out.trans (by decide +kernel)
theorem size_opening (op : Fin 17 → Fq) : (code op).size ≤ 443 := (size_fn (b := 25) fun i => (Small.out (op i)).trans (by decide +kernel)).trans (by decide)
theorem size_ops (ops : Fin F.G.D → Fin 17 → Fq) : (code ops).size ≤ 20000 :=
  (size_fn fun i => size_opening (F := F) (ops i)).trans (by have := (ranges (F := F)).2.2.2.2.2.2.2.2; omega)
theorem ev_place {π : Plan V.G} {o : Option ℕ} {c'' m''} (t : Tidy π.deal) (ho : ∀ i ∈ o, i < 2 ^ 13) (i : Fin V.G.D) (a : Ev E v π asCode c m)
    (b : Ev E v o asCode c' m') (e : Ev E v i (sized (wd 43)) c'' m'') :
    Ev E v (π.place o i) (sized 23) (.comp (place_made F).code (.pair c (.pair c' c''))) (m + m' + m'' + 524300) :=
  (a.via (code_pair b (e.as fun _ u => u.1)) fun _ _ p p' => p ▸ p' ▸ (place_made F).spec E π o i t ho).le (by omega)
variable (F) in
theorem tests_made : Made 500 fun c => ∀ {V : View F} W y κ (π : Plan V.G) (o : Option ℕ) (ops : Fin V.G.D → Fin 17 → Fq), Tidy π.deal → (∀ i ∈ o, i < 2 ^ 13) →
    Ex lib 0 (stepPort V.G W y) (pair (code κ) (pair (code π) (pair (code o) (code ops)))) (each V.G.D fun i => lift V.G (.test (κ, π.place o i) (ops i)))
      (table asCode) c (43 * y.φ + 2 ^ 25) := by
  have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  apply Exists.intro
  refine ⟨fun {V} W y κ π o ops t ho => ?_, ?_⟩
  · let u := pair (code κ) (pair (code π) (pair (code o) (code ops)))
    have one (i : Held (sized (wd 43) : Rep (Fin V.G.D))) := (code_pair (code_pair (rd (E := lib) (v := pair u i.w) (x := κ) (.comp .fst .fst) 3 rfl)
      ((ev_place t ho i.a (rd (.comp .fst (.comp .snd .fst)) 5 rfl) (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl) (ev_snd i.ok)).as fun _ u => u.1))
      (ev_nth d (rd (x := ops) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 rfl) (ev_snd i.ok))).tag 2 (y := ())
        (r' := fun _ w => w = needed (.test (κ, π.place o i.a) (ops i.a)) ∧ w.size ≤ 1000) fun z e => by
          subst e
          have := size_label (κ, π.place o i.a); have := size_opening (F := F) (ops i.a)
          exact ⟨rfl, by change Nat.size 2 + 1 + ((code (κ, π.place o i.a)).size + (code (ops i.a)).size + 1) + 1 ≤ _; norm_num [size_log]; omega⟩
    have fee (e op) : (stepPort V.G W y).fee (.test e op) = y.φ := rfl
    have two (i : Held (sized (wd 43) : Rep (Fin V.G.D))) : Ex lib 0 (stepPort V.G W y) (pair u i.w) (lift V.G (.test (κ, π.place o i.a) (ops i.a))) asCode _
        (y.φ + 2 ^ 19 + 2 ^ 12) := (ex_step (one i) trivial).mono (fun _ _ u => u.1) (by
          rw [fee]; conv_lhs => norm_num [wd_eq, size_log]
          omega)
    exact (Ex.each (N := 43) (f := fun i => lift V.G (.test (κ, π.place o i) (ops i))) (s := fun _ => asCode) (hk := up_as F.G.D d) (h := two)).mono (fun _ _ => id) (by norm_num [size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem verdict_made : Made 1600 fun c => ∀ {V : View F} (π : Plan V.G) (o : Option ℕ) (g : Fin V.G.D → Option (Dig × Cover V.G)) a z w dd, Tidy π.deal → (∀ i ∈ o, i < 2 ^ 13) →
    table asCode g w → Ev lib (pair (pair a (pair (code π) (pair (code o) z))) w)
      (@ite _ (∀ i, (g i).map (·.1) = some (π.deal.cm (π.place o i).1 (π.place o i).2)) dd (some (∑ i, (g i).elim 0 (·.2))) none) (maybe (covered F.r.b)) c (2 ^ 28) := by
  have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  apply Exists.intro
  refine ⟨fun {V} π o g a z w dd t ho hg => ?_, ?_⟩
  · let u := pair (pair a (pair (code π) (pair (code o) z))) w
    have test := evAll (E := lib) (v := u) (N := 43) (f := fun i => (g i).map (·.1) = some (π.deal.cm (π.place o i).1 (π.place o i).2)) (hn := up_as F.G.D d) (h := fun i => ev_same (x := (code (g i.a)).snd.fst)
      ((ev_get (rd (.comp .snd .fst) 3 hg) (ev_snd i.ok)).comp (c' := .comp .fst .snd) (m' := 3) (r' := sized 514) fun z e => ⟨_, 3, rfl, ⟨e ▸ rfl, by
        rw [show z = _ from e]; cases g i.a; exacts [(by decide : (num 0).size ≤ 514), dig_size _]⟩, le_rfl⟩)
      ((rd (x := π) (r := asCode) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl).via (ev_place t ho i.a (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl)
        (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl) (ev_snd i.ok)) fun _ _ p p' => p ▸ p'.1 ▸ (digestAt_made F).spec lib π _)
      (first_same _ _))
    exact (Ev.branch test (fun _ => test_zero) (fun hp => by
      rw [if_pos hp]
      exact (evAfter (v := u) (c' := .snd) (k := 1) ((covers_made (D := F.G.D) (d.trans (by decide)) (small (F := F)).2.1).spec lib g w hg fun i e => by
        have := hp i; rw [e] at this; cases this) rfl).tag 1 (y := some (∑ i, (g i).elim 0 (·.2))) (r' := maybe (covered F.r.b)) fun _ u => ⟨rfl, u⟩)
      fun hp => by rw [if_neg hp]; exact rd (.num 0) 1 rfl).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
/-- On (the code of κ, the code of the plan, the code of the key or index, the code of the openings). -/
theorem pads_made : Made 2200 fun c => ∀ {V : View F} W y κ (π : Plan V.G) (o : Option ℕ) ops, Tidy π.deal → (∀ i ∈ o, i < 2 ^ 13) →
    Ex lib 0 (stepPort V.G W y) (pair (code κ) (pair (code π) (pair (code o) (code ops)))) ((pads κ π o ops).via (lift V.G)) (maybe (covered F.r.b)) c
      (43 * y.φ + 2 ^ 28 + 2 ^ 26) := by
  refine ⟨.comp (verdict_made F).code (.pair .id (tests_made F).code), fun {V} W y κ π o ops t ho => ?_, Sized.out.trans (by decide +kernel)⟩
  unfold pads
  rw [Common.via_bind, Common.via_each]
  simp only [Common.via_call]
  exact Ex.mono (ex_then ((tests_made F).spec W y κ π o ops t ho) fun g => by
    exact Nilas.via_pure ((verdict_made F).spec π o g.a _ _ g.w _ t ho g.ok)) (fun _ _ => id) (by omega)
variable (F) in
/-- On (the code of (κ, l), the code of the plan, the code of the index, the challenge, the state). -/
theorem respond_made : Made 600 fun c => ∀ {V : View F} W y (s : State V.G) w κ (l : Party V.G) π i (x : Fin 256 → ℤ) z, full V W s w → Tidy π.deal → i < 2 ^ 13 → ball x z →
    Ex lib 0 (stepPort V.G W y) (pair (code (κ, l)) (pair (code π) (pair (code i) (pair z w)))) ((respond s κ l π i x).via (lift V.G)) (left' V W) c
      (y.ψ + 2 ^ 31) := by
  apply Exists.intro
  refine ⟨fun {V} W y s w κ l π i x z hs t hi hz => ?_, ?_⟩
  · let u := pair (code (κ, l)) (pair (code π) (pair (code i) (pair z w)))
    have S : Ev lib u s (full V W) _ _ := rd (.comp .snd (.comp .snd (.comp .snd .snd))) 7 hs
    have I : Ev lib u i (sized 14) _ _ := rd (.comp .fst (.comp .snd .snd)) 5 ⟨rfl, size_nat hi⟩
    have K := (ev_known (ev_proc S (rd (r := sized 523) .fst 1 ⟨rfl, size_pair κ l⟩))).as fun _ u => u.1
    have T := (K.via I ((fits_made F.n F.r.B (small (F := F)).2.2.2.1).spec lib _ _)).test (p' := ∀ j, (s.proc κ l).load i j ≤ V.G.B * 2 ^ 32)
      (forall_congr' fun j => by rw [load_eq])
    have X := (rd (E := lib) (v := u) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 hz).store (N := 256)
    have sx : (code x).size ≤ 1600 := (size_fn fun k => (hz k).1 ▸ (hz k).2).trans (by decide)
    have A := (code_pair (rd (E := lib) (v := u) (x := κ) (.comp .fst .fst) 3 rfl) (code_pair (rd (x := π) (.comp .fst .snd) 3 rfl)
      (code_pair (I.as fun _ u => u.1) (code_pair (rd (x := l) (.comp .snd .fst) 3 rfl) X)))).tag 7 (y := ())
        (r' := fun _ w => w = needed (.response κ π i l x) ∧ w.size ≤ 2 ^ 30 + 3000) fun z e => by
          subst e
          have := size_session κ; have := size_plan π; have := size_nat hi; have := size_party l
          exact ⟨rfl, by
            change Nat.size 7 + 1 + ((code κ).size + ((code π).size + ((code i).size + ((code l).size + (code x).size + 1) + 1) + 1) + 1) + 1 ≤ _
            norm_num [size_log] at *; omega⟩
    unfold respond
    exact (via_if T (fun _ => by
      rw [Common.via_map, Common.via_call]
      exact Ex.mapBy (ex_step A ⟨t, hi, fun k => (hz k).1 ▸ (hz k).2⟩) fun r => grant (rd .snd 1 r.ok.1) ((Small.out _).trans (by decide +kernel)) (ev_left S _))
      fun _ => via_pure (deny S)).mono (fun _ _ => id) (by
        rw [show (stepPort V.G W y).fee (.response κ π i l x) = y.ψ from rfl]; norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range
