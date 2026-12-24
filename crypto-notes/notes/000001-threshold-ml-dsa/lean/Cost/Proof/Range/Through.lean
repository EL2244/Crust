import Cost.Proof.Range.Shown
import Cost.Proof.Range.Procs
import Cost.Proof.Nilas.Makes
/-! # Values of polynomials, shares and answers of G -/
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

theorem ev_code [Data α] {x : α} {y : β} {E} (h : Ev E v x asCode c n) (h' : Ev E (code x) y r' c' n') : Ev E v y r' (.comp c' c) (n + n' + 1) :=
  h.comp fun _ p => by rw [show _ = code x from p]; exact h'
abbrev nums (k : ℕ) : Rep (Fin k → Fq) := table (sized (wd q))
theorem nums_zero (k : ℕ) : nums k 0 (num 0) := fun _ => by rw [get_zero]; exact ⟨rfl, by rw [wd_eq]; exact Nat.le_add_left _ _⟩
theorem through_eq {M : Type} [AddCommGroup M] [Module Fq M] (E : Fin V.G.f ↪ Party V.G) (x : M) (u : Fin V.G.f → M) (l) :
    RangeKeys.through E x u l = (weights E l).1 • x + ∑ k, (weights E l).2 k • u k := by
  rw [RangeKeys.through, Fintype.sum_option]; rfl
/-- On (the weights, the value at 0, the values at the other points). -/
theorem lin_made (k K f : ℕ) (hk : k ≤ K) (hK : K ≤ 2048) (hf : f ≤ 42) : Made 400 fun c => ∀ E (a : Fq × (Fin f → Fq)) (x : Fin k → Fq) (u : Fin f → Fin k → Fq) w₁ w₂ w₃,
    weighed f a w₁ → nums k x w₂ → table (nums k) u w₃ → Ev E (pair w₁ (pair w₂ w₃)) (a.1 • x + ∑ j, a.2 j • u j) (nums k) c (K * 116000 + 100) := by
  have := sized_num (hk.trans hK); have := sized_num hf
  have s : K.size ≤ 12 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun E a x u w₁ w₂ w₃ p₁ p₂ p₃ => ?_, ?_⟩
  · have e : a.1 • x + ∑ j, a.2 j • u j = fun i => a.1 * x i + ∑ j, a.2 j * u j i := funext fun i => by simp [Finset.sum_apply]
    rw [e]
    exact (evTable (N := K) (hn := up_of hk E _) (s := fun _ => sized (wd q)) (f := fun i => a.1 * x i + ∑ j, a.2 j * u j i) (m := 115000) (h := fun i => by
      let v := pair (pair w₁ (pair w₂ w₃)) i.w
      have hi : sized 13 i.a i.w := sized_le (by rw [wd_eq]; omega) i.ok
      have a₁ := ev_in (E := E) (v := v) (.comp .fst (.comp .fst .fst)) 5 rfl p₁.1
      have x₁ := ev_at (ev_in (E := E) (v := v) (.comp .fst (.comp .snd .fst)) 5 rfl p₂) (ev_snd hi)
      have sum : Ev E v (∑ j, a.2 j * u j i.a) (sized (wd q)) _ _ := evSum (N := 42) (hn := up_of hf E _) (h := fun j =>
        (ev_both (ev_at (ev_in (E := E) (v := pair v j.w) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl p₁.2) (ev_snd j.ok))
          (ev_at (ev_at (ev_in (E := E) (v := pair v j.w) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 rfl p₃) (ev_snd j.ok)) (ev_sf hi))).once
          (f := fun y : Fq × Fq => y.1 * y.2) fun _ => inferInstance)
      have one := (ev_both a₁ x₁).once (f := fun y : Fq × Fq => y.1 * y.2) fun _ => inferInstance
      exact ((ev_both one sum).once (f := fun y : Fq × Fq => y.1 + y.2) fun _ => inferInstance).mono
        (fun _ p => ⟨p.1, p.1 ▸ Small.out (α := Fq) _⟩) (by decide +kernel))).le (by
      have := Nat.mul_le_mul_left K (show 115000 + 2 * K.size + 11 + 2 * K.size + 17 ≤ 116000 by omega)
      rw [wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem loadNums (k K : ℕ) (hk : k ≤ K) (hK : K ≤ 2048) : Made 100 fun c => ∀ E (x : Fin k → Fq), Ev E (code x) x (nums k) c (K * 90 + 40) := by
  have := sized_num (hk.trans hK)
  have s : K.size ≤ 12 := Nat.size_le.2 (by omega)
  exact ⟨_, fun E x => (ev_load hk (ev_id rfl)).mono (fun _ p i => ⟨p i, p i ▸ Small.out (α := Fq) _⟩)
    (by have := Nat.mul_le_mul_left K (show 4 * K.size + 41 ≤ 90 by omega); omega), Sized.out.trans (by decide +kernel)⟩
theorem storeNums (k K : ℕ) (hk : k ≤ K) (hK : K ≤ 2048) : Made 100 fun c => ∀ E (x : Fin k → Fq) w, nums k x w → Ev E w x asCode c (K * 140 + 40) := by
  have := sized_num (hk.trans hK)
  have s : K.size ≤ 12 := Nat.size_le.2 (by omega)
  exact ⟨_, fun E x w p => (ev_store hk (ev_id fun i => (p i).1)).le
    (by have := Nat.mul_le_mul_left K (show 7 * K.size + 47 ≤ 140 by omega); omega), Sized.out.trans (by decide +kernel)⟩
variable [Roomy F]
theorem few : F.G.f ≤ 42 := (small (F := F)).2.2.2.2.2
/-- The two parts of the points of a lot, as tables. -/
theorem parts_made : Made 400 fun c => ∀ E (u : Fin F.G.f → Dealt), Ev E (code u) u
    (fun u w => table (nums 17) (fun n => (u n).1) w.fst ∧ table (vec 5) (fun n => (u n).2) w.snd) c 5200000 := by
  apply Exists.intro
  refine ⟨fun E u => ?_, ?_⟩
  · have l : Ev E (code u) u (Cost.listed asCode) .id 1 := ev_id (listed_code (r := asCode) (fun _ => rfl) u)
    have a := l.load (hn := up_of few E _) (r' := fun x w => nums 17 x.1 w) fun z =>
      ⟨(evAfter (v := z.w) (c' := .fst) (k := 1) ((loadNums 17 17 le_rfl (by decide)).spec E z.a.1) (by rw [z.ok]; rfl)).out⟩
    have b := l.load (hn := up_of few E _) (r' := fun x w => vec 5 x.2 w) fun z =>
      ⟨(evAfter (v := z.w) (c' := .snd) (k := 1) ((loadNums (5 * 256) 1280 le_rfl (by decide)).spec E z.a.2) (by rw [z.ok]; rfl)).out⟩
    exact ((a.two b).as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit [Roomy F] in
theorem acts_get {f : Shown V.G → RangeKeys.Sim V.G α} (h : ∀ s w i, At X i s w →
    Ex lib 0 (J X) (pair v w) (lift' (f s.1) s) (fun y z => r y.1 z.fst ∧ At X (i + j) y.2 z.snd ∧ (j = 0 → y.2.1 = s.1)) c n) : Acts X v (get >>= f) r c n j := h
/-- The weights at a party, from the desk'. -/
theorem ev_weights {l : Party V.G} {s w} (h : Ev lib v l asCode c n) (hd : desk' X s w) : Ev lib (pair v w) (weights X.E l) (weighed V.G.f)
    (ap .get (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) (.comp c .fst)) (n + 40) :=
  (ev_at (ev_in (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) 9 rfl hd.2.2.2.2.1) ((ev_up h).as fun _ p => ⟨p, p ▸ size_party l⟩)).le (by omega)
theorem shownOp_made : Made 200 fun c => ∀ E (o : Option (RangeKeys.Op × Vec 6 Fq × Pad F.r.b)), Ev E (code o) (o.elim 0 (·.1)) (nums 17) c 2000 :=
  ⟨_, fun E o => (Ev.caseOption (fun o : Option (RangeKeys.Op × Vec 6 Fq × Pad F.r.b) => o.elim 0 (·.1)) (code_maybe (ev_id rfl)) (ev_in (.num 0) 1 rfl (nums_zero 17)) fun z =>
    evAfter (c' := .comp .fst .snd) (k := 3) ((loadNums 17 17 le_rfl (by decide)).spec E z.a.1) (by rw [z.ok]; rfl)).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem shownPad_made : Made 500 fun c => ∀ E (o : Option (RangeKeys.Op × Vec 6 Fq × Pad F.r.b)), Ev E (code o) (o.elim 0 (·.2)) (cov F) c 331000 :=
  ⟨_, fun E o => (Ev.caseOption (fun o : Option (RangeKeys.Op × Vec 6 Fq × Pad F.r.b) => o.elim 0 (·.2)) (code_maybe (ev_id rfl)) (ev_in (.num 0) 1 rfl cov_zero) fun z =>
    evAfter (c' := .comp .snd .snd) (k := 3) (loadCover.spec E F z.a.2) (by rw [z.ok]; rfl)).le (by decide), Sized.out.trans (by decide +kernel)⟩
omit [Roomy F] in
theorem ev_lin {k N : ℕ} (hk : k ≤ N) (hK : N ≤ 2048) (hf : V.G.f ≤ 42) {l} {x : Fin k → Fq} {u : Fin V.G.f → Fin k → Fq} (h : Ev lib v (weights X.E l) (weighed V.G.f) c n)
    (h' : Ev lib v x (nums k) c' n') (h'' : Ev lib v u (table (nums k)) c'' n'') : Ev lib v (RangeKeys.through X.E x u l) (nums k)
      (.comp (lin_made k N _ hk hK hf).code (.pair c (.pair c' c''))) (n + n' + n'' + N * 116000 + 103) := by
  rw [through_eq]
  exact ((h.two (h'.two h'')).comp fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, p₃⟩ => by
    subst e₁ e₂; exact (lin_made k N _ hk hK hf).spec lib _ _ _ _ _ _ p₁ p₂ p₃).le (by omega)
theorem ev_ops {u : Fin F.G.f → Dealt} (h : Ev lib v u asCode c n) :
    Ev lib v (fun n => (u n).1) (table (nums 17)) (.comp .fst (.comp (parts_made (F := F)).code c)) (n + 5200003) :=
  ((h.comp fun _ p => p ▸ parts_made.spec lib u).comp (r' := table (nums 17)) (e' := fun n => (u n).1) fun _ p => ev_in .fst 1 rfl p.1).le (by omega)
theorem ev_vecs {u : Fin F.G.f → Dealt} (h : Ev lib v u asCode c n) :
    Ev lib v (fun n => (u n).2) (table (vec 5)) (.comp .snd (.comp (parts_made (F := F)).code c)) (n + 5200003) :=
  ((h.comp fun _ p => p ▸ parts_made.spec lib u).comp (r' := table (vec 5)) (e' := fun n => (u n).2) fun _ p => ev_in .snd 1 rfl p.2).le (by omega)
/-- Shares, on the code of (the label, the party). -/
theorem opShare_made : Made 3000 fun c => ∀ (X : Fixed K) e l, Acts X (code (e, l)) (opShare X.E e l) (nums 17) c 51000000 0 := by
  apply Exists.intro
  refine ⟨fun X e l => ?_, ?_⟩
  · have one := (Acts.on (ev_in (v := code (e, l)) (x := e) .fst 1 rfl rfl) (acts_points (X := X) e)).bind
      (f := fun u => get >>= fun K => pure (RangeKeys.through X.E ((K e).elim 0 (·.1)) (fun n => (u n).1) l)) fun u => by
      have y := acts_read (X := X) (v := pair (code (e, l)) u.w) (f := fun K => RangeKeys.through X.E ((K e).elim 0 (·.1)) (fun n => (u.a n).1) l) fun s w d => by
        have a := ev_weights (ev_in (v := pair (code (e, l)) u.w) (r := asCode) (x := l) (.comp .snd .fst) 3 rfl rfl) d
        have b := (ev_shown (ev_in (v := pair (code (e, l)) u.w) (r := asCode) (x := e) (.comp .fst .fst) 3 rfl rfl) d).comp fun _ p => by
          rw [show _ = code _ from p]; exact shownOp_made.spec lib _
        have z := ev_lin (le_refl 17) (by decide) few a b (ev_ops (v := pair (pair (code (e, l)) u.w) w) (ev_sf u.ok))
        exact z
      exact y
    exact one.le (by decide) le_rfl
  · exact Sized.out.trans (by decide +kernel)
theorem vecShare_made : Made 64000 fun c => ∀ (X : Fixed K) e l, Acts X (code (e, l)) (vecShare X.E e l) (vec 5) c (2 ^ 30 + 200000000) 0 := by
  apply Exists.intro
  refine ⟨fun X e l => ?_, ?_⟩
  · have one := (Acts.on (ev_in (v := code (e, l)) (x := e) .fst 1 rfl rfl) (acts_points (X := X) e)).bind
      (f := fun u => own (.vec e) >>= fun x : Pair => pure (RangeKeys.through X.E (modq x.1) (fun n => (u n).2) l)) fun u => by
     have y' := (Acts.on (ev_in (v := pair (code (e, l)) u.w) (x := e) (.comp .fst .fst) 3 rfl rfl) (acts_vec (X := X) e)).bind (f := fun x : Pair => pure (RangeKeys.through X.E (modq x.1) (fun n => (u.a n).2) l)) fun x => by
      have y := acts_desk (X := X) (v := pair (pair (code (e, l)) u.w) x.w) (x := RangeKeys.through X.E (modq x.a.1) (fun n => (u.a n).2) l) fun s w d => by
        let v := pair (pair (code (e, l)) u.w) x.w
        have a := ev_weights (ev_in (v := v) (r := asCode) (x := l) (.comp .snd (.comp .fst .fst)) 5 rfl rfl) d
        have b := (ev_code (ev_in (E := lib) (v := pair v w) (r := asCode) (x := x.a) (.comp .snd .fst) 3 rfl x.ok.1) (loadPair.spec lib 24 x.a x.ok.2)).comp fun t p => evAfter (v := t) (c' := .fst) (k := 1) (modq5.spec 24 lib x.a.1 _ p.1) rfl
        have z := ev_lin (N := 1280) le_rfl (by decide) few a b (ev_vecs (ev_in (v := pair v w) (.comp .snd (.comp .fst .fst)) 5 rfl u.ok))
        exact z
      exact y
     exact y'
    exact one.le (by decide) le_rfl
  · exact Sized.out.trans (by decide +kernel)
/-- The content of a lot, on its label. -/
theorem content_made : Made 70000 fun c => ∀ (X : Fixed K) (e : Label V.G), Acts X (code e) (content X.A e.2.2 <$> own (.vec e)) (cov F) c (2 ^ 30 + 320000000) 0 := by
  have hb := (small (F := F)).2.1
  apply Exists.intro
  refine ⟨fun X e => ?_, ?_⟩
  · rw [← bind_pure_comp]
    have one := (acts_vec (X := X) e).bind (f := fun x => pure (content X.A e.2.2 x)) fun x => acts_desk (x := content X.A e.2.2 x.a) fun s w d => by
      let v := pair (pair (code e) x.w) w
      have im := (ev_in (E := lib) (v := v) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))))) 13 rfl d.2.2.2.2.2.2.2).via
        ((ev_in (E := lib) (v := v) (r := asCode) (x := x.a) (.comp .snd .fst) 3 rfl x.ok.1).comp fun _ p => by
          rw [show _ = code _ from p]; exact loadPair.spec lib 24 x.a x.ok.2) ((Short.image_wide 24).spec lib X.A x.a)
      have z := im.keep (y := content X.A e.2.2 x.a) (r' := cov F) fun t ht => by
        have a := ev_in (E := lib) (v := pair v t) (r := sized 14) (x := e.2.2.val) (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 rfl ⟨rfl, size_lot e.2.2⟩
        have b := ev_num (E := lib) (v := pair v t) F.ks 14 ((ranges (F := F)).2.2.2.2.1.trans_lt (by decide))
        have test : Ev lib (pair v t) (e.2.2.val < F.ks) (sized 2) _ _ := inferInstance
        have yes := ev_both (ev_snd (E := lib) (v := v) ht) (ev_in (.num 0) 1 rfl (cov_zero (F := F)).2)
        have no := ev_both (ev_in (E := lib) (v := pair v t) (.num 0) 1 rfl (cov_zero (F := F)).1) ((((ev_snd ht).store (N := 6 * 256)).comp fun _ p => by
          rw [show _ = code _ from p]; exact (Short.enc_made hb).spec lib _).comp fun _ p => by rw [p.1]; exact loadPad.spec lib _ _)
        exact Nilas.Core.ev_ite test (fun _ => yes) fun _ => no
      exact z
    exact one.le (by decide +kernel) le_rfl
  · exact Sized.out.trans (by decide +kernel)
theorem reveal_made : Made 76000 fun c => ∀ (X : Fixed K) (e : Label V.G), Acts X (code e) (reveal X.A e) any c (2 ^ 30 + 330000000) 1 :=
  ⟨_, fun X e => (acts_display (ev_id rfl) (content_made.spec X e)).le (by decide) le_rfl, Sized.out.trans (by decide +kernel)⟩
end Cost.Range
