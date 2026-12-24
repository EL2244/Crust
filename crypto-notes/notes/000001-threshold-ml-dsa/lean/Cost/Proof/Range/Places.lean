import Cost.Proof.Range.Through
/-! # The places of a key or nonce in the simulation -/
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
open Cost.Nilas (ex_if ex_then ex_opt ex_pure pad loadPad loadPair storePair dig_size vec_size pad_size code_pair code_some code_of_sized wd_pad)
open Cost.Nilas.Core (table_put ev_put code_fst code_snd code_maybe ev_in sized_pair loadMod)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {α β : Type} {X : Fixed K} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' j j' b : ℕ}
variable [Roomy F]
def Fair (π : Plan V.G) (w : Option ℕ) : Prop := Tidy π.deal ∧ ∀ v ∈ w, v < 2 ^ 13
theorem many_places : F.G.D ≤ 64 := (ranges (F := F)).2.2.2.2.2.2.2.2.trans (by decide)
/-- The label at a place, on (the code of (session, plan, index), the place). -/
theorem label_made : Made 400 fun c => ∀ E (κ : Fin F.U) (π : Plan V.G) w (i : Fin V.G.D) u, Fair π w → u = code i →
    Ev E (pair (code (κ, π, w)) u) ((κ, π.place w i) : Label V.G) asCode c 525000 :=
  ⟨_, fun E κ π w i u h e => (code_pair (ev_in (x := κ) (.comp .fst .fst) 3 rfl rfl) (code_of_sized (evAfter
    (c' := .pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) .snd)) (k := 13) ((place_made F).spec E π w i h.1 h.2) (by rw [e]; rfl)))).le (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_bad {e : Fin F.U × Fin F.N × Fin F.Λ} {E} (h : Ev E v e asCode c n) : Ev E v (e.2.1 ∈ V.C) (sized 2) (ap .get (corrupt_made V.C).code (.comp .fst (.comp .snd c))) (n + 5030) :=
  (ev_corrupt (Nilas.sized_of_code (code_fst (code_snd h)) (size_party _))).le (by omega)
theorem first_made : Made 6000 fun c => ∀ E (κ : Fin F.U) (π : Plan V.G) w, Fair π w → Ev E (code (κ, π, w)) (π.first w) asCode c 34000000 := by
  apply Exists.intro
  refine ⟨fun E κ π w h => ?_, ?_⟩
  · have one := Ev.upToBy (E := E) (v := code (κ, π, w)) (n := V.G.D) (x := ()) (r := fun _ s => s = num 0) (e := π.first w) (r' := fun x s => s.snd = code x)
      (fun i s => (s = num 0 ∧ ∀ j : Fin V.G.D, j.val < i → (π.place w j).1 ∈ V.C) ∨ s = pair (num 1) (code (π.first w))) (up_of many_places E _).ev
      (ev_in (.num 0) 1 rfl rfl) (fun s e => .inl ⟨e, fun _ u => absurd u (Nat.not_lt_zero _)⟩) (m := 530100)
      (c := .ite .snd .snd (.ite (ap .get (corrupt_made V.C).code (.comp .fst (.comp .snd (.comp (label_made (V := V)).code .fst)))) (.num 0) (.pair (.num 1) (.comp .snd .fst))))
      (fun i hi s hs => by
        rcases hs with ⟨rfl, low⟩ | rfl
        · obtain ⟨t, k, e₁, e₂, e₃⟩ := (ev_bad (ev_up (u := num 0) (label_made.spec E κ π w ⟨i, hi⟩ _ h rfl))).out
          by_cases z : (π.place w ⟨i, hi⟩).1 ∈ V.C
          · refine ⟨_, _, run_else rfl (run_then e₁ (by rw [e₂.1]; simp [code, z]) rfl), .inl ⟨rfl, fun j hj => ?_⟩, by rw [Nat.size_zero]; omega⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with u | u
            exacts [low j u, (Fin.ext u : j = ⟨i, hi⟩) ▸ z]
          · have f : π.first w = ⟨i, hi⟩ := by
              rw [Plan.first, dif_pos ⟨_, z⟩]; exact (Fin.find_eq_iff _).2 ⟨z, fun j hj => not_not.2 (low j hj)⟩
            rw [show t = num 0 by rw [e₂.1]; simp [code, z]] at e₁
            exact ⟨_, _, run_else rfl (run_else e₁ rfl), .inr (by rw [f]; rfl), by rw [Nat.size_one]; omega⟩
        · exact ⟨_, _, run_then (x := pair _ _) rfl nofun rfl, .inr rfl, by omega⟩)
      fun s hs => by
        rcases hs with ⟨rfl, low⟩ | rfl
        · rw [Plan.first, dif_neg fun ⟨j, u⟩ => u (low j j.isLt)]; rfl
        · rfl
    exact (one.comp (r' := asCode) fun _ p => ev_in .snd 1 rfl p).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_first {E} {i k : Fin F.G.D} (h : Ev E v i asCode c n) (h' : Ev E v k asCode c' n') : Ev E v (i = k) (sized 2) (ap .eq c c') (n + n' + 20) :=
  (ev_same (Nilas.sized_of_code h (size_place _)) (Nilas.sized_of_code h' (size_place _)) ⟨code_inj, congrArg _⟩).le (by omega)
theorem ev_or {p p' : Prop} {E} (h : Ev E v p (sized 2) c n) (h' : Ev E v p' (sized 2) c' n') : Ev E v (p ∨ p') (sized 2) (.ite c (.num 1) c') (n + n' + 5) :=
  (h.branch (fun _ => test_zero) (fun e => (ev_true (.inl e)).le (show _ ≤ n' + 2 by omega)) fun e => (h'.as fun _ u => by
    rwa [show (p ∨ p') = p' by simp [e]]).le (Nat.le_add_right _ 2)).le (by omega)
/-- Where the context of a round holds the plan, the first honest place and the place of the round. -/
abbrev atPlace (V : View F) : Code := .comp (label_made (V := V)).code (.pair (.comp .fst .fst) .snd)
theorem ev_place' {κ : Fin F.U} {π : Plan V.G} {w} {i : Fin V.G.D} {x u : Val} (h : Fair π w) (hu : sized 9 i u) :
    Ev lib (pair (pair (code (κ, π, w)) x) u) ((κ, π.place w i) : Label V.G) asCode (atPlace V) 525010 :=
  (evAfter (k := 5) (label_made.spec lib κ π w i u h hu.1) rfl).le (by decide)
theorem sumCover : Made 700 fun c => ∀ E (f : Fin F.G.D → Vec 6 Fq × Pad F.r.b) w, table (cov F) f w → Ev E w (∑ i, f i) (cov F) c 190000000 :=
  ⟨_, fun E f w p => (Ev.sum (cov F) (hn := up_of many_places E _) (ev_in (.num 0) 1 rfl cov_zero) (fun i => ev_at (ev_fst p) (ev_snd i.ok))
    fun z => evAfter (c' := .pair .fst .snd) (k := 3) (addCover.spec E _ _ _ _ z.ok.1 z.ok.2) rfl).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem sumFive : Made 400 fun c => ∀ E (f : Fin F.G.D → Vec 5 Fq) w, table (vec 5) f w → Ev E w (∑ i, f i) (vec 5) c 76000000 :=
  ⟨_, fun E f w p => (Ev.sum (vec 5) (hn := up_of many_places E _) (ev_in (.num 0) 1 rfl (nums_zero _)) (fun i => ev_at (ev_fst p) (ev_snd i.ok))
    fun z => evAfter (c' := .pair .fst .snd) (k := 3) (addFive.spec E _ _ _ _ z.ok.1 z.ok.2) rfl).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem rest_made : Made 20000 fun c => ∀ (X : Fixed K) κ π w, Fair π w → Acts X (code (κ, π, w)) (rest κ π w) (cov F) c (320000000 + 2 ^ 12 * X.γ) 0 := by
  apply Exists.intro
  refine ⟨fun X κ π w h => ?_, ?_⟩
  · have one := Acts.keep (first_made.spec lib κ π w h) fun x hx => by
     have all := (Acts.each (k := V.G.D) (v := pair (code (κ, π, w)) x) (X := X) (r := cov F) (N := 64) ((many_places (F := F)).trans (by decide)) (many_places (F := F)) cov_zero
      (f := fun i => if i = π.first w then pure 0 else if (π.place w i).1 ∈ V.C then own (.pad (κ, π.place w i) (π.deal.cm (π.place w i).1 (π.place w i).2))
        else get >>= fun K => pure ((K (κ, π.place w i)).elim 0 (·.2))) (n := 63 * X.γ + 1400000) (j := 0) fun i u hu => by
        have zero := acts_pure (X := X) (ev_in (E := lib) (v := pair (pair (code (κ, π, w)) x) u) (.num 0) 1 rfl (cov_zero (F := F)))
        have more := Acts.keep (m := if (π.place w i).1 ∈ V.C then own (.pad (κ, π.place w i) (π.deal.cm (π.place w i).1 (π.place w i).2))
            else get >>= fun K => pure ((K (κ, π.place w i)).elim 0 (·.2))) (ev_place' (κ := κ) (x := x) h hu) fun e he => by
          let v := pair (pair (pair (code (κ, π, w)) x) u) e
          have lab : Ev lib v ((κ, π.place w i) : Label V.G) asCode .snd 1 := ev_snd he
          have dg := (ev_in (E := lib) (v := v) (r := asCode) (x := π) (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 rfl rfl).via (code_snd lab)
            fun _ _ a b => by rw [show _ = code _ from a, show _ = code _ from b]; exact (digestAt_made F).spec lib π (π.place w i)
          have ask := ((acts_pad (X := X) (κ, π.place w i) (π.deal.cm (π.place w i).1 (π.place w i).2)).map (f := id) fun z =>
            evAfter (c' := .snd) (k := 1) (loadCover.spec lib F z.a) (by rw [z.ok]; rfl))
          rw [id_map] at ask
          have bad := Acts.from (x := ()) (r := fun _ t => t = pair (num 1) (code (2, ((κ, π.place w i) : Label V.G), π.deal.cm (π.place w i).1 (π.place w i).2)))
            (((ev_num (E := lib) (v := v) 1 1 (by decide)).two (code_pair (code_of_sized (ev_num 2 2 (by decide))) (code_pair lab (code_of_sized dg)))).as
              fun _ ⟨_, _, e, a, b⟩ => by rw [e, a.1, b]; rfl) fun _ p => by rw [p]; exact ask
          have good := acts_read (X := X) (f := fun K => (K (κ, π.place w i)).elim 0 (·.2)) fun s t d =>
            (ev_shown lab d).comp fun _ p => by rw [show _ = code _ from p]; exact shownPad_made.spec lib _
          exact Acts.ite (ev_bad lab) (fun _ => bad.le (show _ ≤ 63 * X.γ + 700000 by omega) le_rfl) fun _ => good.le (by omega) le_rfl
        exact (Acts.ite (ev_first (code_of_sized (ev_snd hu)) (ev_sf hx)) (fun _ => zero.le (show _ ≤ 63 * X.γ + 1300000 by omega) le_rfl)
          fun _ => more.le (by omega) le_rfl).le (by omega) le_rfl).bind (f := fun pad => pure (∑ i, pad i)) fun z =>
        acts_pure (evAfter (c' := .snd) (k := 1) (sumCover.spec lib z.a z.w z.ok) rfl)
     exact all
    exact one.le (by omega) le_rfl
  · exact Sized.out.trans (by decide +kernel)
/-- On (the code of (session, plan, index), the code of the party). -/
theorem side_made : Made 80000 fun c => ∀ (X : Fixed K) κ π w l, Fair π w → Acts X (pair (code (κ, π, w)) (code l)) (side X.E κ π w l) (vec 5) c 55000000000 0 := by
  apply Exists.intro
  refine ⟨fun X κ π w l h => ?_, ?_⟩
  · have one := Acts.from (X := X) (v := pair (code (κ, π, w)) (code l)) (x := ()) (r := fun _ t => t = pair (code (κ, π, w)) (pair (code (π.first w)) (code l)))
      (((ev_fst (r := asCode) rfl).two ((ev_up (first_made.spec lib κ π w h)).two (ev_snd (r := asCode) rfl))).as
        fun _ ⟨_, _, e, a, _, _, e', b, b'⟩ => by rw [e, e', a, b, b']) fun _ p => by
      rw [p]
      have all := (Acts.each (k := V.G.D) (X := X) (v := pair (code (κ, π, w)) (pair (code (π.first w)) (code l))) (r := vec 5) (N := 43) ((many_places (F := F)).trans (by decide)) (ranges (F := F)).2.2.2.2.2.2.2.2 (nums_zero _)
        (f := fun i => if (π.place w i).1 ∈ V.C ∨ i = π.first w then pure 0 else vecShare X.E (κ, π.place w i) l) (n := 1276000000) (j := 0) fun i u hu => by
        let v := pair (pair (code (κ, π, w)) (pair (code (π.first w)) (code l))) u
        have lab := ev_place' (κ := κ) (x := pair (code (π.first w)) (code l)) h hu
        have zero := acts_pure (X := X) (ev_in (E := lib) (v := v) (.num 0) 1 rfl (nums_zero (5 * 256)))
        have more := Acts.on (code_pair lab (ev_in (x := l) (.comp .snd (.comp .snd .fst)) 5 rfl rfl)) (vecShare_made.spec X (κ, π.place w i) l)
        exact (Acts.ite (ev_or (ev_bad lab) (ev_first (code_of_sized (ev_snd hu)) (ev_in (x := π.first w) (.comp .fst (.comp .snd .fst)) 5 rfl rfl)))
          (fun _ => zero.le (show _ ≤ 1275000000 by decide) le_rfl) fun _ => more.le (by decide) le_rfl).le (by decide) le_rfl).bind
        (f := fun y => pure (∑ i, y i)) fun z => acts_pure (evAfter (c' := .snd) (k := 1) (sumFive.spec lib z.a z.w z.ok) rfl)
      exact all
    exact one.le (by decide) le_rfl
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range
