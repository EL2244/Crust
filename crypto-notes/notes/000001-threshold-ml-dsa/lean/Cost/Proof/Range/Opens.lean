import Cost.Proof.Range.Needs
/-! # Openings and responses in the simulation -/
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
theorem ev_mat {s w} (d : desk' X s w) : Ev lib (pair v w) X.A asCode (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))))) 13 :=
  ev_in _ 13 rfl d.2.2.2.2.2.2.1
theorem sixOut : Made 200 fun c => ∀ E (o : Option (Vec 6 Fq)), Ev E (code o) (o.getD 0) (vec 6) c 161000 :=
  ⟨_, fun E o => (Ev.caseOption (fun o : Option (Vec 6 Fq) => o.getD 0) (code_maybe (ev_id rfl)) (ev_in (.num 0) 1 rfl (nums_zero _)) fun z =>
    ev_code (ev_snd z.ok) (loadMod.spec E q z.a)).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem padOut : Made 200 fun c => ∀ E (F : Form) (o : Option (Pad F.r.b)), Ev E (code o) (o.getD 0) (pad F.r.b) c 161000 :=
  ⟨_, fun E F o => (Ev.caseOption (fun o : Option (Pad F.r.b) => o.getD 0) (code_maybe (ev_id rfl)) (ev_in (.num 0) 1 rfl (cov_zero (F := F)).2) fun z =>
    ev_code (ev_snd z.ok) (loadPad.spec E _ z.a)).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem fiveOut : Made 500 fun c => ∀ E (o : Option (Vec 5 ℤ)) w, sized (2 ^ 17) o w → Ev E w (modq (o.getD 0)) (vec 5) c 4030000000 :=
  ⟨_, fun E o w p => (Ev.caseOption (fun o : Option (Vec 5 ℤ) => modq (o.getD 0)) (r := sized (2 ^ 17))
    (ev_id (by obtain ⟨rfl, l⟩ := p; cases o; exacts [rfl, ⟨rfl, rfl, le_trans (Nat.le_succ_of_le (Nat.le_add_left _ _)) l⟩]))
    ((ev_in (.num 0) 1 rfl (nums_zero (5 * 256))).as fun _ u => by rwa [show modq (Option.getD none 0 : Vec 5 ℤ) = 0 by funext i; simp [modq]]) fun z =>
    (((ev_snd z.ok).as fun _ u => listed_of_code (r := sized (2 ^ 17)) u fun _ l => ⟨rfl, l⟩).load (N := 5 * 256) fun y => ev_id y.ok).comp fun t u =>
      modq5.spec _ E z.a t u).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
omit [Roomy F] in
theorem acts_move (m : ToSigner V.G) (hm : ¬ m.isHash) {B : ℕ} (hB : (code m).size ≤ B) : Acts X (pair (num 0) (code m)) (signer m) (sized (2 ^ 17))
    (.pair (.comp .ask .fst) .snd) (B + X.m + toll X.γ B + 6) 0 := (acts_signer m).le (by
  have := toll_mono X.γ hB
  have e : (J X).fee (.inl m) = X.m + toll X.γ (code m).size := by cases m; exacts [absurd rfl hm, rfl, rfl, rfl]
  omega) le_rfl
abbrev Told (V : View F) := Option (ℕ × Request V.G)
/-- The content of the signer's lot, on (the code of (session, plan, index), the code of the request, the label). -/
theorem planted_made : Made 30000 fun c => ∀ (X : Fixed K) W κ π (w : Told V), Tidy π.deal → (∀ x ∈ w, Brief W x.1 x.2) →
    Acts X (pair (code (κ, π, w.map (·.1))) (pair (code w) (code ((κ, π.place (w.map (·.1)) (π.first (w.map (·.1)))) : Label V.G)))) (planted X.A κ π w) (cov F) c
      (340000000 + 2 ^ 12 * X.γ + X.m + toll X.γ (W + 2 ^ 19) + W) 0 := by
  apply Exists.intro
  refine ⟨fun X W κ π w tidy brief => ?_, ?_⟩
  · have fair : Fair π (w.map (·.1)) := ⟨tidy, fun v hv => by obtain ⟨x, hx, rfl⟩ := Option.mem_map.1 hv; exact (brief x hx).1⟩
    let e : Label V.G := (κ, π.place (w.map (·.1)) (π.first (w.map (·.1))))
    let v₀ := pair (code (κ, π, w.map (·.1))) (pair (code w) (code e))
    let last (u : Cover V.G) : RangeKeys.Sim V.G (Cover V.G) := w.elim (signer (.key 0 (π.sum - u.1)) >>= fun t => pure (t.getD 0 - (π.sum - u.1), 0))
      fun x => signer (.open x.1 x.2.msg 0 (X.A, x.2.sum - u.2)) >>= fun t => pure (0, t.getD 0)
    have eq : planted X.A κ π w = own (.sealed e) >>= fun o : Dig × Cover V.G => rest κ π (w.map (·.1)) >>= fun y => last (o.2 + y) := by
      unfold planted; cases w <;> rfl
    rw [eq]
    have one := ((acts_sealed (X := X) e).up (v := v₀) (.comp .snd .snd) rfl).bind (f := fun o => rest κ π (w.map (·.1)) >>= fun y => last (o.2 + y)) fun o => by
      have y := ((rest_made.spec X κ π _ fair).up (v := pair v₀ o.w) (.comp .fst .fst) rfl).bind (f := fun y => last (o.a.2 + y)) fun y => by
        have sum := (ev_code (code_snd (ev_sf (E := lib) (a := v₀) (d := y.w) o.ok)) (loadCover.spec lib F _)).via (ev_snd y.ok) (addCover.spec lib _ _)
        have z := Acts.keep (m := last (o.a.2 + y.a)) (X := X) sum fun t ht => by
          let v := pair (pair (pair v₀ o.w) y.w) t
          have key := Acts.keep (X := X) (m := signer (.key 0 (π.sum - (o.a.2 + y.a).1)) >>= fun t => pure (t.getD 0 - (π.sum - (o.a.2 + y.a).1), (0 : Pad F.r.b)))
            ((ev_code (ev_in (E := lib) (v := v) (r := asCode) (x := π.sum) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .snd
              (.comp .fst (.comp .fst (.comp .fst .fst))))))))) 19 rfl rfl) (loadMod.spec lib q _)).via (ev_in (.comp .fst .snd) 3 rfl ht.1) ((subMod q wd_q).spec lib _ _)) fun a ha => by
            have ask := Acts.from (X := X) (x := ()) (m := signer (.key 0 (π.sum - (o.a.2 + y.a).1))) (r := fun _ z => z = pair (num 0) (code (.key 0 (π.sum - (o.a.2 + y.a).1) : ToSigner V.G)))
              (((ev_num (E := lib) (v := pair v a) 0 0 (by decide)).two ((ev_num 1 1 (by decide)).two ((ev_num 0 0 (by decide)).two (((ev_snd ha).store (N := 6 * 256)).le (show _ ≤ 200000 by decide +kernel))))).as
                fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, p₄⟩ => by rw [e₁, e₂, e₃, p₁.1, p₂.1, p₃.1, p₄]; rfl) fun _ p => by
                rw [p]
                exact acts_move (X := X) (B := 2 ^ 16) (.key 0 (π.sum - (o.a.2 + y.a).1)) Bool.false_ne_true (by
                  have := size_six (π.sum - (o.a.2 + y.a).1)
                  change Nat.size 1 + 1 + (1 + (code (π.sum - (o.a.2 + y.a).1)).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega)
            have z := ask.bind (f := fun t => pure (t.getD 0 - (π.sum - (o.a.2 + y.a).1), (0 : Pad F.r.b))) (r' := cov F) fun r => acts_pure (ev_both
              ((ev_code (code_of_sized (ev_snd r.ok)) (sixOut.spec lib _)).via (ev_sf ha) ((subMod q wd_q).spec lib _ _)) (ev_in (.num 0) 1 rfl (cov_zero (F := F)).2))
            have tl := toll_mono X.γ (show 2 ^ 16 ≤ W + 2 ^ 19 by omega)
            exact z.le (n' := 4000000 + X.m + toll X.γ (W + 2 ^ 19)) (by omega) le_rfl
          have opn (x : ℕ × Request V.G) (hx : w = some x) := Acts.le (X := X) (v := v) (r := cov F) (j := 0) (n := 7000000 + X.m + toll X.γ (W + 2 ^ 19) + W)
              (m := signer (.open x.1 x.2.msg 0 (X.A, x.2.sum - (o.a.2 + y.a).2)) >>= fun t => pure ((0 : Vec 6 Fq), t.getD 0)) (e := le_rfl) (e' := le_rfl) <| by
            obtain ⟨b₁, b₂, -⟩ := brief x hx
            have rq := ev_in (E := lib) (v := v) (r := asCode) (x := x) (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 rfl
              (congrArg (fun o : Told V => (code o).snd) hx)
            have fl : Ev lib v (x.2.msg, x.2.mu, x.2.sum) asCode _ _ := (code_snd rq).as fun _ => id
            have off := (((ev_code (code_snd (code_snd fl)) (loadPad.spec lib _ _)).via (ev_in (.comp .snd .snd) 3 rfl ht.2) ((subMod _ wide_pad).spec lib _ _)).store (N := 6 * 256)).le (show _ ≤ 3000000 by decide +kernel)
            have mv := acts_desk (X := X) (v := v) (r := fun _ z => z = pair (num 0) (code (.open x.1 x.2.msg 0 (X.A, x.2.sum - (o.a.2 + y.a).2) : ToSigner V.G))) (x := ())
              fun s u d => (((ev_num 0 0 (by decide)).two ((ev_num 2 2 (by decide)).two (code_pair (ev_up (code_fst rq)) (code_pair (ev_up (code_fst fl))
                (code_pair (ev_in (x := (0 : ZMod 512)) (.num 0) 1 rfl rfl) (code_pair (ev_mat d) (ev_up off))))))).as
                fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, p₃⟩ => by rw [e₁, e₂, p₁.1, p₂.1, p₃]; rfl)
            have sz : (code (.open x.1 x.2.msg 0 (X.A, x.2.sum - (o.a.2 + y.a).2) : ToSigner V.G)).size ≤ W + 222000 := by
              have := size_mat X.A; have := pad_size (small (F := F)).2.1 (x.2.sum - (o.a.2 + y.a).2); have : x.1.size ≤ 13 := Nat.size_le.2 b₁
              change Nat.size 2 + 1 + (x.1.size + 1 + ((code x.2.msg).size + (1 + ((code X.A).size + (code (x.2.sum - (o.a.2 + y.a).2)).size + 1) + 1) + 1) + 1) + 1 ≤ _
              rw [show Nat.size 2 = 2 by decide]; omega
            have z := mv.bind (f := fun _ => signer (.open x.1 x.2.msg 0 (X.A, x.2.sum - (o.a.2 + y.a).2)) >>= fun t => pure ((0 : Vec 6 Fq), t.getD 0)) (r' := cov F) fun a => by
              have z := ((acts_move (X := X) (.open x.1 x.2.msg 0 (X.A, x.2.sum - (o.a.2 + y.a).2)) Bool.false_ne_true sz).up (v := pair v a.w) .snd (by rw [a.ok]; rfl)).bind
                (f := fun t => pure ((0 : Vec 6 Fq), t.getD 0)) (r' := cov F) fun r => acts_pure (ev_both (ev_in (.num 0) 1 rfl (cov_zero (F := F)).1)
                  (ev_code (code_of_sized (ev_snd r.ok)) (padOut.spec lib F _)))
              exact z
            have tl := toll_mono X.γ (show W + 222000 ≤ W + 2 ^ 19 by omega)
            have : Nat.size 0 = 0 := rfl
            exact z.le (by omega) le_rfl
          have test : Ev lib v (w = none) (sized 2) _ _ := ev_none (ev_in (r := asCode) (x := w) (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 rfl rfl)
          have both := @Acts.ite _ _ _ _ X v (cov F) _ _ _ _ _ 0 _ _ (propDecidable _) (m := last (o.a.2 + y.a)) (m' := last (o.a.2 + y.a)) test
            (fun h => by simp only [last, h, Option.elim_none]; exact key.le (show _ ≤ 7000000 + X.m + toll X.γ (W + 2 ^ 19) + W by omega) le_rfl) fun h => by
              obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
              have := opn x hx
              simp only [last, hx, Option.elim_some]; exact this
          rw [ite_self] at both
          exact both
        exact z
      exact y
    exact one.le (by omega) le_rfl
  · exact Sized.out.trans (by decide +kernel)
theorem acts_skip {m : RangeKeys.Sim V.G α} (h : Acts X v m r c n j) : Acts X v (discard m) any (onward c (.pair (.comp (.num 0) .fst) .snd)) (n + 21) j :=
  (h.map (f := Function.const α ()) fun z => ev_in (.num 0) 1 rfl trivial).le (by omega) le_rfl
theorem opsOut : Made 300 fun c => ∀ E (f : Fin F.G.D → RangeKeys.Op) w, table (nums 17) f w → Ev E w f asCode c 200000 :=
  ⟨_, fun E f w p => (ev_store many_places (evTable (N := 64) (hn := up_of many_places _ _) (s := fun _ => asCode) (f := f) (h := fun i =>
    (ev_at (ev_fst p) (ev_snd i.ok)).comp fun t u => (storeNums 17 17 le_rfl (by decide)).spec E _ t u))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (the code of (session, plan, request, party), the bit that tells the guessed session). -/
theorem openings_need : Made 225000 fun c => ∀ (X : Fixed K) W τ κ π (w : Told V) l g, Tidy π.deal → (∀ x ∈ w, Brief W x.1 x.2) → sized 2 (τ = some κ) g →
    Acts X (pair (code (κ, π, w, l)) g) (simulated X.E X.A τ (.openings κ π w l)) (asCode : Rep (Fin V.G.D → RangeKeys.Op)) c
      (66000000000 + 2 ^ 12 * X.γ + X.m + toll X.γ (W + 2 ^ 19) + W) 44 := by
  apply Exists.intro
  refine ⟨fun X W τ κ π w l g tidy brief hg => ?_, ?_⟩
  · have fair : Fair π (w.map (·.1)) := ⟨tidy, fun v hv => by obtain ⟨x, hx, rfl⟩ := Option.mem_map.1 hv; exact (brief x hx).1⟩
    have hD := (ranges (F := F)).2.2.2.2.2.2.2.2
    let w' := w.map (·.1); let e : Label V.G := (κ, π.place w' (π.first w'))
    let a : RangeKeys.Sim V.G Unit := discard (each V.G.D fun i => if (π.place w' i).1 ∈ V.C ∨ i = π.first w' then pure () else reveal X.A (κ, π.place w' i))
    let b : RangeKeys.Sim V.G Unit := if τ = some κ then display e (planted X.A κ π w) else reveal X.A e
    let d : RangeKeys.Sim V.G (Fin V.G.D → RangeKeys.Op) := each V.G.D fun i => if (π.place w' i).1 ∈ V.C then pure 0 else opShare X.E (κ, π.place w' i) l
    have eq : simulated X.E X.A τ (.openings κ π w l) = a >>= fun _ => b >>= fun _ => d := by
      simp only [simulated, a, b, d]; split_ifs <;> rfl
    rw [eq]
    have idx : Ev lib (code (κ, π, w, l)) w' asCode (.ite (.comp .fst (.comp .snd .snd)) (.pair (.num 1) (.comp .fst (.comp .snd (.comp .fst (.comp .snd .snd))))) (.num 0)) 30 := by
      cases w
      exacts [⟨_, _, run_else rfl rfl, rfl, by decide⟩, ⟨_, _, run_then (x := pair _ _) rfl nofun rfl, rfl, by decide⟩]
    have ctx := code_pair (ev_in (E := lib) (v := code (κ, π, w, l)) (x := κ) .fst 1 rfl rfl) (code_pair (ev_in (x := π) (.comp .fst .snd) 3 rfl rfl) idx)
    let v := pair (code (κ, π, w')) (pair (code (π.first w')) (pair (code l) (pair (code w) g)))
    have one := Acts.from (X := X) (x := ()) (r := fun _ t => t = v) (m := a >>= fun _ => b >>= fun _ => d) (((ev_up (u := g) ctx).keep fun t ht =>
        ((ev_snd ht).two ((ev_code (ev_snd ht) (first_made.spec lib κ π w' fair)).two ((ev_in (r := asCode) (x := l) (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl rfl).two
          ((ev_in (r := asCode) (x := w) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl rfl).two (ev_in (r := fun _ z => z = g) (x := ()) (.comp .snd .fst) 3 rfl rfl))))).as
          fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, _, _, e₄, p₄, p₅⟩ => by rw [e₁, e₂, e₃, e₄, p₁, p₂, p₃, p₄, p₅])) fun _ p => by
      rw [p]
      have pa := acts_skip (Acts.each (k := V.G.D) (X := X) (v := v) (r := any) (N := 43) ((many_places (F := F)).trans (by decide)) hD (d := ()) trivial
        (f := fun i => if (π.place w' i).1 ∈ V.C ∨ i = π.first w' then pure () else reveal X.A (κ, π.place w' i)) (n := 1406000000) (j := 1) fun i u hu => by
          have lab := ev_place' (κ := κ) (x := pair (code (π.first w')) (pair (code l) (pair (code w) g))) fair hu
          have zero := acts_pure (X := X) (ev_in (E := lib) (v := pair v u) (r := any) (x := ()) (.num 0) 1 rfl trivial)
          exact (Acts.ite (ev_or (ev_bad (V := V) lab) (ev_first (code_of_sized (ev_snd hu)) (ev_in (x := π.first w') (.comp .fst (.comp .snd .fst)) 5 rfl rfl)))
            (fun _ => zero.le (show _ ≤ 1405000000 by decide) (Nat.zero_le 1)) fun _ => (Acts.on lab (reveal_made.spec X _)).le (by decide) le_rfl).le (by decide) le_rfl)
      have lab : Ev lib v e asCode _ _ := evAfter (c' := .pair .fst (.comp .fst .snd)) (k := 5) (label_made.spec lib κ π w' (π.first w') _ fair rfl) rfl
      have pl := Acts.from (X := X) (x := ()) (r := fun _ t => t = pair (code (κ, π, w')) (pair (code w) (code e)))
        (((ev_fst (r := asCode) rfl).two ((ev_in (r := asCode) (x := w) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 rfl rfl).two lab)).as
          fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, p₃⟩ => by rw [e₁, e₂, p₁, p₂, p₃]) fun _ p => by rw [p]; exact planted_made.spec X W κ π w tidy brief
      have pb : Acts X v b any _ _ 1 := Acts.ite (ev_in (.comp .snd (.comp .snd (.comp .snd .snd))) 7 rfl hg)
        (fun _ => (acts_display lab pl).le (show _ ≤ 1405000000 + 2 ^ 12 * X.γ + X.m + toll X.γ (W + 2 ^ 19) + W by omega) le_rfl)
        fun _ => (Acts.on lab (reveal_made.spec X _)).le (by omega) le_rfl
      have pd := (Acts.each (k := V.G.D) (X := X) (v := v) (r := nums 17) (N := 43) ((many_places (F := F)).trans (by decide)) hD (nums_zero 17)
        (f := fun i => if (π.place w' i).1 ∈ V.C then pure 0 else opShare X.E (κ, π.place w' i) l) (n := 53000000) (j := 0) fun i u hu => by
          have lab := ev_place' (κ := κ) (x := pair (code (π.first w')) (pair (code l) (pair (code w) g))) fair hu
          have zero := acts_pure (X := X) (ev_in (E := lib) (v := pair v u) (.num 0) 1 rfl (nums_zero 17))
          have more := Acts.on (code_pair lab (ev_in (x := l) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl rfl)) (opShare_made.spec X (κ, π.place w' i) l)
          exact (Acts.ite (ev_bad (V := V) lab) (fun _ => zero.le (show _ ≤ 52000000 by decide) le_rfl) fun _ => more.le (by decide) le_rfl).le (by decide) le_rfl).map (f := id)
        fun z => evAfter (c' := .snd) (k := 1) (opsOut.spec lib z.a z.w z.ok) rfl
      rw [id_map] at pd
      have z := pa.bind (f := fun _ => b >>= fun _ => d) fun t => by
        have z := (pb.up (v := pair v t.w) .fst rfl).bind (f := fun _ => d) fun t' => pd.up (v := pair (pair v t.w) t'.w) (.comp .fst .fst) rfl
        exact z
      exact z
    exact one.le (n' := 66000000000 + 2 ^ 12 * X.γ + X.m + toll X.γ (W + 2 ^ 19) + W) (j' := 44) (by omega) (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem mixed_made : Made 5000 fun c => ∀ E (k : Fin 256 → ℤ) (x y : Vec 5 Fq) u₁ u₂ u₃, ball k u₁ → vec 5 x u₂ → vec 5 y u₃ →
    Ev E (pair u₁ (pair u₂ u₃)) (x + scale k y) (vec 5) c 90200000 :=
  ⟨_, fun E k x y u₁ u₂ u₃ p₁ p₂ p₃ => ((ev_in (.comp .fst .snd) 3 rfl p₂).via ((ev_fst p₁).via (ev_in (.comp .snd .snd) 3 rfl p₃) (Steps.Fast.scaleFive.spec E k y))
    (addFive.spec E _ _)).le (by decide), Sized.out.trans (by decide +kernel)⟩
omit [Roomy F] in
theorem ev_mixed {k x y} (h : Ev lib v k ball c n) (h' : Ev lib v x (vec 5) c' n') (h'' : Ev lib v y (vec 5) c'' n'') :
    Ev lib v (x + scale k y) (vec 5) (.comp mixed_made.code (.pair c (.pair c' c''))) (n + n' + n'' + 90200003) :=
  ((h.two (h'.two h'')).comp fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, p₃⟩ => by rw [e₁, e₂]; exact mixed_made.spec lib _ _ _ _ _ _ p₁ p₂ p₃).le (by omega)
/-- On (the code of (session, plan, index, party, challenge), the bit that tells the guessed session). -/
theorem response_need : Made 420000 fun c => ∀ (X : Fixed K) τ κ π i l (k : Fin 256 → ℤ) g, Tidy π.deal → i < 2 ^ 13 → (∀ j, (code (k j)).size ≤ 5) → sized 2 (τ = some κ) g →
    Acts X (pair (code (κ, π, i, l, k)) g) (simulated X.E X.A τ (.response κ π i l k)) (asCode : Rep (Vec 5 Fq)) c (120000000000 + X.m + 2 * X.γ) 0 := by
  apply Exists.intro
  refine ⟨fun X τ κ π i l k g tidy hi hk hg => ?_, ?_⟩
  · have f₁ : Fair π (some i) := ⟨tidy, fun _ h => Option.some.inj h ▸ hi⟩
    have f₂ : Fair π none := ⟨tidy, nofun⟩
    let y : Label V.G := (κ, π.place (some i) (π.first (some i))); let x : Label V.G := (κ, π.place none (π.first none))
    let a : RangeKeys.Sim V.G (Vec 5 Fq) := signer (.answer i) >>= fun z : Option (Vec 5 ℤ) => own (.points y) >>= fun u : Fin V.G.f → Dealt =>
      own (.points x) >>= fun u' : Fin V.G.f → Dealt => pure (RangeKeys.through X.E (modq (z.getD 0)) (fun n => (u n).2 + scale k (u' n).2) l)
    let b : RangeKeys.Sim V.G (Vec 5 Fq) := vecShare X.E y l >>= fun s => vecShare X.E x l >>= fun s' => pure (s + scale k s')
    let d (top : Vec 5 Fq) : RangeKeys.Sim V.G (Vec 5 Fq) := side X.E κ π (some i) l >>= fun s => side X.E κ π none l >>= fun s' => pure (top + s + scale k s')
    have eq : simulated X.E X.A τ (.response κ π i l k) = (if τ = some κ then a else b) >>= d := by
      simp only [simulated, a, b, d]; split_ifs <;> simp only [LawfulMonad.bind_assoc, pure_bind] <;> rfl
    rw [eq]
    let v₀ := code (κ, π, i, l, k)
    have c₁ : Ev lib v₀ (κ, π, some i) asCode (.pair .fst (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .fst (.comp .snd .snd))))) 20 := ⟨_, _, rfl, rfl, by decide⟩
    have c₂ : Ev lib v₀ (κ, π, (none : Option ℕ)) asCode (.pair .fst (.pair (.comp .fst .snd) (.num 0))) 20 := ⟨_, _, rfl, rfl, by decide⟩
    have lab (w : Option ℕ) (f : Fair π w) {c} (h : Ev lib v₀ (κ, π, w) asCode c 20) := h.via (ev_code h (first_made.spec lib κ π w f)) fun t u p p' => by
      rw [show t = code _ from p]; exact label_made.spec lib κ π w _ u f p'
    have bl : Ev lib v₀ k ball _ 30000 := (ev_load (N := 256) le_rfl (ev_in (r := asCode) (x := k) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 rfl rfl)).mono
      (fun _ p j => ⟨p j, p j ▸ hk j⟩) (by decide +kernel)
    have one := Acts.from (X := X) (v := pair v₀ g) (m := (if τ = some κ then a else b) >>= d) (((ev_fst (r := fun _ z => z = v₀) (x := ()) rfl).two ((ev_up (lab _ f₁ c₁)).two
        ((ev_up (lab _ f₂ c₂)).two ((ev_up bl).two (ev_snd hg))))).as (r' := fun (_ : Unit) z => ∃ t, z = pair v₀ t ∧
        t.fst = code y ∧ t.snd.fst = code x ∧ ball k t.snd.snd.fst ∧ sized 2 (τ = some κ) t.snd.snd.snd) (e' := ())
        fun _ ⟨_, _, e₀, p₀, _, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, p₄⟩ => by rw [e₀, p₀, e₁, e₂, e₃]; exact ⟨_, rfl, p₁, p₂, p₃, p₄⟩) fun _ ⟨t, e₀, t₁, t₂, t₃, t₄⟩ => by
      rw [e₀]
      let v := pair v₀ t
      have hl := ev_in (E := lib) (v := v) (r := asCode) (x := l) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 rfl rfl
      have hy := ev_in (E := lib) (v := v) (r := asCode) (x := y) (.comp .fst .snd) 3 rfl t₁
      have hx := ev_in (E := lib) (v := v) (r := asCode) (x := x) (.comp .fst (.comp .snd .snd)) 5 rfl t₂
      have hk' := ev_in (E := lib) (v := v) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 rfl t₃
      have s₃ : Nat.size 3 = 2 := by decide
      have si : i.size ≤ 13 := Nat.size_le.2 hi
      have pa := ((acts_move (X := X) (.answer i) Bool.false_ne_true (B := 20) (by change Nat.size 3 + 1 + (i.size + 1) + 1 ≤ _; omega)).up (v := v) (.pair (.num 0) (.pair (.num 3) (.comp .fst (.comp .snd (.comp .snd .fst))))) rfl).bind
          (f := fun z : Option (Vec 5 ℤ) => own (.points y) >>= fun u : Fin V.G.f → Dealt => own (.points x) >>= fun u' : Fin V.G.f → Dealt =>
            pure (RangeKeys.through X.E (modq (z.getD 0)) (fun n => (u n).2 + scale k (u' n).2) l)) (r' := vec 5) fun z => by
        have q₁ := (Acts.on (ev_up (u := z.w) hy) (acts_points (X := X) y)).bind (f := fun u => own (.points x) >>= fun u' : Fin V.G.f → Dealt =>
            pure (RangeKeys.through X.E (modq (Option.getD z.a 0)) (fun n => (u n).2 + scale k (u' n).2) l)) (r' := vec 5) fun u => by
          have q₂ := (Acts.on (ev_up (u := u.w) (ev_up (u := z.w) hx)) (acts_points (X := X) x)).bind (f := fun u' =>
              pure (RangeKeys.through X.E (modq (Option.getD z.a 0)) (fun n => (u.a n).2 + scale k (u'  n).2) l)) (r' := vec 5) fun u' => by
            let v' := pair (pair (pair v z.w) u.w) u'.w
            have q₃ := acts_desk (X := X) (v := v') (x := RangeKeys.through X.E (modq (Option.getD z.a 0)) (fun n => (u.a n).2 + scale k (u'.a n).2) l) fun s w dk => by
              have w₁ := ev_weights (ev_up (u := u'.w) (ev_up (u := u.w) (ev_up (u := z.w) hl))) dk
              have w₂ := evAfter (v := pair v' w) (c' := .comp .snd (.comp .fst (.comp .fst .fst))) (k := 7) (fiveOut.spec lib z.a z.w z.ok) rfl
              have w₃ := ((ev_vecs (ev_in (v := pair v' w) (.comp .snd (.comp .fst .fst)) 5 rfl u.ok)).two (ev_vecs (ev_in (v := pair v' w) (.comp .snd .fst) 3 rfl u'.ok))).keep
                (y := fun n => (u.a n).2 + scale k (u'.a n).2) (r' := table (vec 5)) fun g ⟨g₁, g₂, eg, p₁, p₂⟩ => by
                  subst eg
                  have m := evTable (E := lib) (v := pair (pair v' w) (pair g₁ g₂)) (N := 42) (hn := up_of few _ _) (s := fun _ => vec 5)
                    (f := fun n => (u.a n).2 + scale k (u'.a n).2) (h := fun n => ev_mixed (ev_up (ev_up (ev_up (ev_up (ev_up (ev_up hk'))))))
                      (ev_at (f := fun n => (u.a n).2) (ev_in (.comp .fst (.comp .snd .fst)) 5 rfl p₁) (ev_snd n.ok))
                      (ev_at (f := fun n => (u'.a n).2) (ev_in (.comp .snd (.comp .snd .fst)) 5 rfl p₂) (ev_snd n.ok)))
                  exact m
              have z := (ev_lin (N := 1280) le_rfl (by decide) few w₁ w₂ w₃).le (show _ ≤ 8000000000 by decide +kernel)
              exact z
            exact q₃
          exact q₂
        exact q₁
      have pb := (Acts.on (code_pair hy hl) (vecShare_made.spec X y l)).bind (f := fun s => vecShare X.E x l >>= fun s' => pure (s + scale k s')) (r' := vec 5) fun s => by
        have q₁ := (Acts.on (ev_up (u := s.w) (code_pair hx hl)) (vecShare_made.spec X x l)).bind (f := fun s' => pure (s.a + scale k s')) fun s' =>
          acts_pure (ev_mixed (ev_up (ev_up hk')) (ev_sf s.ok) (ev_snd s'.ok))
        exact q₁
      have top : Acts X v (if τ = some κ then a else b) (vec 5) _ _ 0 := Acts.ite (ev_in (.comp .snd (.comp .snd (.comp .snd .snd))) 7 rfl t₄)
        (fun _ => pa.le (show _ ≤ 9000000000 + X.m + 2 * X.γ by
          have : toll X.γ 20 = 2 * X.γ := Nat.mul_comm _ _
          rw [Nat.size_zero]; omega) le_rfl) fun _ => pb.le (by omega) le_rfl
      have sd (w : Option ℕ) (f : Fair π w) {c} (h : Ev lib v₀ (κ, π, w) asCode c 20) := Acts.from (X := X) (v := v) ((ev_up h).two hl) fun _ ⟨_, _, e, p, p'⟩ => by
        rw [e, show _ = code _ from p, show _ = code l from p']; exact side_made.spec X κ π w l f
      have z := top.bind (f := d) (r' := asCode) fun o => by
        have q₁ := ((sd _ f₁ c₁).up (v := pair v o.w) .fst rfl).bind (f := fun s => side X.E κ π none l >>= fun s' => pure (o.a + s + scale k s')) (r' := asCode) fun s => by
          have q₂ := ((sd _ f₂ c₂).up (v := pair (pair v o.w) s.w) (.comp .fst .fst) rfl).bind (f := fun s' => pure (o.a + s.a + scale k s')) (r' := asCode) fun s' =>
            acts_pure ((ev_mixed (ev_up (ev_up (ev_up hk'))) ((ev_in (.comp .snd (.comp .fst .fst)) 5 rfl o.ok).via (ev_sf s.ok) (addFive.spec lib _ _)) (ev_snd s'.ok)).comp
              fun t p => (storeNums (5 * 256) 1280 le_rfl (by decide)).spec lib _ t p)
          exact q₂
        exact q₁
      exact z
    exact one.le (n' := 120000000000 + X.m + 2 * X.γ) (j' := 0) (by omega) le_rfl
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range
