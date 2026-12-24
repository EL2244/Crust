import Cost.Proof.Flurry.SimBind
/-! # The two cores of the simulator -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Acted
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_of sized_num nums nums_zero ev_load ev_store ev_get ev_update ev_code ev_left ev_and ev_not ev_same loadNums storeNums field_made ex_two)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure code_pair code_some sized_of_code code_of_sized rotMod size_nat dig_size writes_mono table_after)
open Cost.Nilas.Core (ev_ite ev_in ev_eq code_fst code_snd code_maybe)
open Cost.Short (ev_both)
open Circuit Shape
open _root_.Flurry.Sampled (redraw_bind)
open ShortLived.Draw (norm2 spread_eq)
variable {F : Form} {α β υ Z : Type} {V : Z → Type} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' k : ℕ}

theorem ex_fixes {J : Port (Bytes ⊕ Own F.G) (Plain F.G)} {w : Hosting F V υ} {u : υ} {r : Rep α} {r' : Rep (β × Kept F.G × υ)} {p : Prog _ (Over F.G V) α} {p'}
    {f : α → Prog _ (Over F.G V) (β × Kept F.G)} (l : Fixes w p p') (h : Ex lib 0 J v p' r c m) (h' : ∀ z : Held r, Ex lib 0 J (pair v z.w) (sv w (f z.a) u) r' c' m') :
    Ex lib 0 J v (sv w (p >>= f) u) r' (.comp c' (.pair .id c)) (m + m' + 3) := by
  have : sv w (p >>= f) u = p' >>= fun x => sv w (f x) u := by rw [sv, redraw_bind, serve_bind', l, bind_map_left, _root_.map_bind]; rfl
  exact this ▸ ex_then h h'
theorem ex_sure {Q : Type} {R : Q → Type} {J : Port Q R} {x : α} {r : Rep α} (h : Ev lib v x r c m) : Ex lib 0 J v (sample (pure x)) r c m := Ex.alike (.sure _ _) (ex_pure h)
def norms (D : Fin 129) : ℕ × ℕ := (norm2 (Rows.entry D).y1, norm2 (Rows.entry D).y2)
theorem norms_small : ∀ D, 10 ≤ (norms D).1 ∧ (norms D).1 < 2 ^ 23 ∧ 10 ≤ (norms D).2 ∧ (norms D).2 < 2 ^ 23 := by decide +kernel
theorem normsMade : Made 7000 fun c => ∀ E (D : Fin 129), Ev E (num D) (norms D) asCode c 9000 := by
  have s : (code norms).size ≤ 6600 := by decide +kernel
  have : Sized (quote (code norms)) 6600 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E D => (Range.ev_nth (f := norms) (i := D) (N := 129) (b := 9) le_rfl (⟨_, _, run_quote E _ _, rfl, s⟩ : Ev E _ norms asCode _ 6600)
    (ev_id ⟨rfl, size_nat (k := 8) (D.isLt.trans (by decide))⟩)).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem wide_bell (D : Fin 129) (j : ℕ) : (F.G.row D).wide j = bell ((norms D).1 * j, (norms D).2 * j) := by
  change gauss₂ (ShortLived.Draw.spread _ * _) (ShortLived.Draw.spread _ * _) = gauss₂ _ _
  rw [spread_eq, spread_eq]; simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]; rfl
variable [hF : Fine F] {X : Frame υ} {a b : ℕ} {M : Mem F.G} {s : Kept F.G × υ}
omit hF in
theorem ev_counter {n : ℕ} (h : Ev E v s (Stores X a b M) c m) (hn : n < 2 ^ 66) (l : M.opened.length ≤ n) : Ev E v s.1.count (sized 67) (getAt 19 c) (m + 2 * 19 + 6) :=
  ev_field 19 h fun _ p => ⟨p.count.1, p.count.1 ▸ size_nat (k := 66) ((p.count.2.trans l).trans_lt hn)⟩
omit hF in
theorem ev_reset {i : Slot F.G} (h : Ev E v s (Stores X a b M) c m) (h' : Ev E v i (sized k) c' m') : Ev E v ({ s.1 with off := update s.1.off i 0 }, s.2) (Stores X a b M)
    (.comp (setField 21) (.pair c (ap .put (getAt 21 c) (.pair c' (.num 0))))) (2 * m + m' + 2 * k + 320) :=
  (set_field (s' := ({ s.1 with off := update s.1.off i 0 }, s.2)) 21 h (ev_update (ev_field 21 h fun _ p => p.off.1) h' (rd (x := 0) (r := asCode) (.num 0) 1 rfl)) ⟨rfl, rfl⟩
    fun _ _ f p => { f with off := ⟨p, f.off.2.reset rfl⟩ }).le (by omega)
omit hF in
theorem ev_secret {n : ℕ} {x : Pair} (h : Ev E v s (Stores X a b M) c m) (h' : Ev E v x modded c' m') (hn : n < 2 ^ 66) (l : M.opened.length ≤ n) :
    Ev E v ({ s.1 with secret := update s.1.secret s.1.count x }, s.2) (Stores X a b M)
      (.comp (setField 20) (.pair c (ap .put (getAt 20 c) (.pair (getAt 19 c) c')))) (3 * m + m' + 500) :=
  (set_field (s' := ({ s.1 with secret := update s.1.secret s.1.count x }, s.2)) 20 h (ev_update (ev_field 20 h fun _ p => p.secret) (ev_counter h hn l) h') ⟨rfl, rfl⟩
    fun _ _ f p => { f with secret := p }).le (by omega)
theorem hintMade (hg : Leak.GaussCode) : Made 40000 fun c => ∀ Z υ (V : Z → Type) (w : Hosting F V υ) (X : Frame υ) g n M (τ : ℕ) ct D e a s t B, (code τ).size ≤ 67 →
    (code ct).size ≤ B → D ≤ 128 → ternary e a → s.1.off (ct, D) + 1 ≤ 128 → Stores X n n M s t →
    Ex lib 0 (JP F.G g) (pair (pair (code τ) (pair (code ct) (pair (num D) a))) t) (sv w (ownHint τ (ct, D) e s.1) s.2) (both (maybe modded) (Stores X n n M)) c (2 ^ 39 + 2 ^ 28 + 8 * B) := by
  have : Sized hg.code (2 ^ 13) := ⟨hg.choose_spec.2⟩
  apply Exists.intro
  refine ⟨fun Z υ V w X g n M τ ct D e a s t B hτ hc hD he l hS => ?_, ?_⟩
  · let v := pair (pair (code τ) (pair (code ct) (pair (num D) a))) t
    let D' : Fin 129 := ⟨D, by omega⟩
    have S : Ev lib v s (Stores X n n M) .snd 1 := ev_snd hS
    have I : Ev lib v (ct, D) (sized (B + 9 + 1)) _ _ := ev_two (rd (.comp (nth 1) .fst) 5 ⟨rfl, hc⟩) (rd (.comp (nth 2) .fst) 7 ⟨rfl, size_nat (k := 8) (show D < _ by omega)⟩)
    have K : Ev lib v (s.1.off (ct, D) + 1) (sized 10) _ _ := (ev_off S I (by omega)).nat .add (d := 10) (k := 11) (Range.ev_num 1 1 (by decide)) fun p p' =>
      ⟨rfl, Nat.lt_succ_of_le (Nat.size_le.2 (by omega)), by simp only [Op.run, Val.nat]; omega⟩
    have nm := norms_small D'
    have N := evAfter (v := v) (c' := .comp (nth 2) .fst) (k := 7) (normsMade.spec lib D') rfl
    have mul {x : ℕ} {c m} (h : Ev lib v x asCode c m) (hx : x < 2 ^ 23) := (sized_of_code h (size_nat hx)).nat .mul (z := x * (s.1.off (ct, D) + 1)) (d := 34) (k := 300) K fun p p' =>
      ⟨rfl, Nat.lt_succ_of_le (Nat.size_le.2 ((Nat.mul_le_mul hx.le l).trans_lt (by decide))), by
        simp only [Op.run, Val.nat]; exact (Nat.mul_le_mul p.succ_le p'.succ_le).trans (by decide)⟩
    have r : InRange ((norms D').1 * (s.1.off (ct, D) + 1), (norms D').2 * (s.1.off (ct, D) + 1)) :=
      ⟨nm.1.trans (Nat.le_mul_of_pos_right _ (by omega)), (Nat.mul_le_mul nm.2.1.le l).trans (by decide), nm.2.2.1.trans (Nat.le_mul_of_pos_right _ (by omega)),
        (Nat.mul_le_mul nm.2.2.2.le l).trans (by decide)⟩
    have fx : Fixes w (sample ((F.G.row D).wide (s.1.off (ct, D) + 1))) (sample (Leak.gaussPair ((norms D').1 * (s.1.off (ct, D) + 1)) ((norms D').2 * (s.1.off (ct, D) + 1)))) := by
      rw [show F.G.row D = F.G.row D' from rfl, wide_bell, ← drawer_bell r]; exact .sample _
    have main : Ex lib 0 (JP F.G g) v (sv w (ownHint τ (ct, D) e s.1) s.2) (both (maybe modded) (Stores X n n M)) _ _ :=
      (map_eq_pure_bind _ _ : ownHint τ (ct, D) e s.1 = _) ▸ ex_fixes fx (ex_gauss hg (code_of_sized (mul (code_fst N) nm.2.1)) (code_of_sized (mul (code_snd N) nm.2.2.2)) r) fun z => ex_pure (ev_both
        (((ev_get (ev_field 20 (ev_left S _) fun _ p => p.secret) (rd (.comp .fst (.comp .fst .fst)) 5 ⟨rfl, hτ⟩)).keep fun y p => ev_modded (x := scale₂ e (s.1.secret τ) + z.a)
          ((((rd (r := ball) (.comp (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .fst .fst))) 11 he.1).via (rd (.comp .fst .snd) 3 p.1) (Steps.Fast.scaleFive.spec lib _ _)).via
            (rd (.comp .fst (.comp .snd .fst)) 5 z.ok.1) (addFive.spec lib _ _)).as fun _ q => by rwa [Regularity.scale_modq, ← Common.Ladder.modq_add] at q)
          ((((rd (r := ball) (.comp (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .fst .fst))) 11 he.1).via (rd (.comp .snd .snd) 3 p.2) (Steps.Fast.scaleSix.spec lib _ _)).via
            (rd (.comp .snd (.comp .snd .fst)) 5 z.ok.2) ((addMod q wd_q).spec lib _ _)).as fun _ q => by rwa [Regularity.scale_modq, ← Common.Ladder.modq_add] at q)).tag
          (r' := maybe modded) (y := some (scale₂ e (s.1.secret τ) + z.a)) 1 fun _ p => ⟨rfl, p⟩) (ev_reset (ev_left S _) (ev_left I _)))
    exact main.mono (fun _ _ => id) (by simp only [sizes]; omega)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem ev_turn {τ x : ℕ} (hτ : τ < 2 ^ 64) (h : Ev E v x (sized 67) c m) : Ev E v (x = τ) (sized 2) (ap .eq c (.num τ)) (m + 200) :=
  (ev_eq h (Range.ev_num τ 64 hτ)).le (by omega)
/-- The host that passes each call on. -/
def through (F : Form) : Hosting F (fun _ : Bytes => Out) Unit := fun x u => (·, u) <$> call x
omit hF in
theorem serve_through : ∀ p : Prog _ (Plain F.G) α, p.serve (through F) () = (·, ()) <$> p
  | .ret _ => rfl | .draw l k => congrArg (Prog.draw l) (funext fun b => serve_through (k b)) | .ask x k => congrArg (Prog.ask x) (funext fun r => serve_through (k r))
theorem soloMade (hg : Leak.GaussCode) {τ : ℕ} (hτ : τ < 2 ^ 64) : ∃ ck cl : Code, ck.size ≤ 20000 ∧ cl.size ≤ 40000 ∧
    ∀ X : Frame Unit, Cored (solo (target X.A X.t τ)) (through F) X ck cl (2 ^ 39 + 2 ^ 29) := by
  have : Sized hg.code (2 ^ 13) := ⟨hg.choose_spec.2⟩
  have : Sized (.num τ) 65 := ⟨size_nat hτ⟩
  have key : Made 20000 fun c => ∀ (X : Frame Unit) g n M rest a s t, n < 2 ^ 66 → M.opened.length ≤ n → vec 6 rest a → Stores X n n M s t → Ex lib 0 (JP F.G g) (pair a t)
      (sv (through F) ((solo (target X.A X.t τ)).key rest s.1) s.2) (both (vec 6) (Stores X n n M)) c (2 ^ 39 + 2 ^ 29) := by
    apply Exists.intro
    refine ⟨fun X g n M rest a s t hn l p hS => ?_, ?_⟩
    · have S : Ev lib (pair a t) s (Stores X n n M) .snd 1 := ev_snd hS
      have main : Ex lib 0 (JP F.G g) (pair a t) (sv (through F) ((solo (target X.A X.t τ)).key rest s.1) s.2) (both (vec 6) (Stores X n n M)) _ _ :=
        ex_fixes fixes_piece (ex_gauss hg (rd (.num 50) 7 rfl) (rd (.num 10) 5 rfl) (by unfold InRange; decide)) fun x => ex_fixes (.unif _)
          (ex_sure (ev_ite (ev_turn hτ (ev_counter (ev_left S _) hn l)) (fun _ => (ev_field 1 (ev_left S _) fun _ p => p.vector).via (rd (.comp .fst .fst) 3 p) ((subMod q wd_q).spec lib _ _))
            fun _ => (ev_field 0 (ev_left S _) fun _ p => p.mat).via (ev_snd x.ok) (imageMod.spec lib _ _))) fun y => ex_pure (ev_both (ev_snd y.ok)
            (ev_secret (up2 S) (rd (.comp .snd .fst) 3 x.ok) hn l))
      exact main.mono (fun _ _ => id) (by omega)
    · exact Sized.out.trans (by decide +kernel)
  exact ⟨key.code, (hintMade (F := F) hg).code, Sized.out, Sized.out, fun X => ⟨fun _ _ => rfl, rfl, key.spec X, fun g n M τ' ct D e a s t B a₁ a₂ a₃ a₄ a₅ a₆ =>
    ((hintMade hg).spec _ _ _ _ X g n M τ' ct D e a s t B a₁ a₂ a₃ a₄ a₅ a₆).mono (fun _ _ => id) (by omega)⟩⟩
abbrev hinted (F : Form) : Hosting F (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair) Leak.Mem := Nilas.beside Own.Ans hinting
theorem leakMade (hg : Leak.GaussCode) (hh : Leak.HintCode) {τ : ℕ} (hτ : τ < 2 ^ 64) : ∃ ck cl : Code, ck.size ≤ 20000 ∧ cl.size ≤ 600000 ∧
    ∀ X : Frame Leak.Mem, X.U = Leak.mem → Cored (leaking X.A τ X.t) (hinted F) X ck cl (2 ^ 44) := by
  have : Sized hg.code (2 ^ 13) := ⟨hg.choose_spec.2⟩
  have : Sized hh.code 550000 := ⟨hh.choose_spec.2⟩
  have : Sized (.num τ) 65 := ⟨size_nat hτ⟩
  have key : Made 20000 fun c => ∀ (X : Frame Leak.Mem) g n M rest a s t, n < 2 ^ 66 → M.opened.length ≤ n → Stores X n n M s t → Ex lib 0 (JP F.G g) (pair a t)
      (sv (hinted F) ((leaking X.A τ X.t).key rest s.1) s.2) (both (vec 6) (Stores X n n M)) c (2 ^ 44) := by
    apply Exists.intro
    refine ⟨fun X g n M rest a s t hn l hS => ?_, ?_⟩
    · have S : Ev lib (pair a t) s (Stores X n n M) .snd 1 := ev_snd hS
      have e : sv (hinted F) ((leaking X.A τ X.t).key rest s.1) s.2 = if s.1.count = τ then pure (X.t, s) else sv (hinted F) (ownKey (trueKey X.A) rest s.1) s.2 := by
        dsimp only [leaking]; split_ifs <;> rfl
      have main : Ex lib 0 (JP F.G g) (pair a t) (if s.1.count = τ then pure (X.t, s) else sv (hinted F) (ownKey (trueKey X.A) rest s.1) s.2) (both (vec 6) (Stores X n n M)) _ _ :=
        ex_if (ev_turn hτ (ev_counter S hn l)) (fun _ => ex_pure (ev_both (ev_field 1 S fun _ p => p.vector) S)) fun _ =>
          ex_fixes fixes_piece (ex_gauss hg (rd (.num 50) 7 rfl) (rd (.num 10) 5 rfl) (by unfold InRange; decide)) fun x => ex_fixes (.unif _)
          (ex_sure ((ev_field 0 (ev_left S _) fun _ p => p.mat).via (ev_snd x.ok) (imageMod.spec lib _ _))) fun y => ex_pure (ev_both (ev_snd y.ok)
            (ev_secret (up2 S) (rd (.comp .snd .fst) 3 x.ok) hn l))
      exact e ▸ main.mono (fun _ _ => id) (by omega)
    · exact Sized.out.trans (by decide +kernel)
  have last : Made 600000 fun c => ∀ (X : Frame Leak.Mem), X.U = Leak.mem → ∀ g n M (τ' : ℕ) ct D e a s t B, (code τ').size ≤ 67 → (code ct).size ≤ B → D ≤ 128 → ternary e a →
      s.1.off (ct, D) + 1 ≤ 128 → Stores X n n M s t → Ex lib 0 (JP F.G g) (pair (pair (code τ') (pair (code ct) (pair (num D) a))) t)
        (sv (hinted F) ((leaking X.A τ X.t).last τ' (ct, D) e s.1) s.2) (both (maybe modded) (Stores X n n M)) c (2 ^ 44 + 8 * B) := by
    apply Exists.intro
    refine ⟨fun X hU g n M τ' ct D e a s t B a₁ a₂ a₃ a₄ a₅ hS => ?_, ?_⟩
    · let v := pair (pair (code τ') (pair (code ct) (pair (num D) a))) t
      let x : Ask := ⟨D, s.1.off (ct, D) + 1, e⟩
      have S : Ev lib v s (Stores X n n M) .snd 1 := ev_snd hS
      have I : Ev lib v (ct, D) (sized (B + 9 + 1)) _ _ := ev_two (rd (.comp (nth 1) .fst) 5 ⟨rfl, a₂⟩) (rd (.comp (nth 2) .fst) 7 ⟨rfl, size_nat (k := 8) (show D < _ by omega)⟩)
      have K : Ev lib v (s.1.off (ct, D) + 1) (sized 10) _ _ := (ev_off S I (by omega)).nat .add (d := 10) (k := 11) (Range.ev_num 1 1 (by decide)) fun p p' =>
        ⟨rfl, Nat.lt_succ_of_le (Nat.size_le.2 (by omega)), by simp only [Op.run, Val.nat]; omega⟩
      have e' : sv (hinted F) ((leaking X.A τ X.t).last τ' (ct, D) e s.1) s.2 = if τ' = τ then (fun r => (r.1, { s.1 with off := update s.1.off (ct, D) 0 }, r.2)) <$>
          sample (Leak.hintBy x s.2) else sv (hinted F) (ownHint τ' (ct, D) e s.1) s.2 := by dsimp only [leaking]; split_ifs <;> rfl
      have main : Ex lib 0 (JP F.G g) v (if τ' = τ then (fun r => (r.1, { s.1 with off := update s.1.off (ct, D) 0 }, r.2)) <$> sample (Leak.hintBy x s.2) else
          sv (hinted F) (ownHint τ' (ct, D) e s.1) s.2) (both (maybe modded) (Stores X n n M)) _ _ :=
        ex_if (ev_turn hτ (rd (.comp .fst .fst) 3 ⟨rfl, a₁⟩)) (fun _ => Ex.mapBy (r := both (maybe (pairOf 140)) Leak.mem) (Ex.from (n' := 2 ^ 44 - 2 ^ 30) (((rd (x := ()) (r := fun _ z => z = num D) (.comp (nth 2) .fst) 7 rfl).two
          (K.two (rd (r := ball) (.comp (.comp .snd (.comp .snd .snd)) .fst) 7 a₄.1))).two (ev_field 2 S fun _ p => p.low)) fun _ ⟨_, _, e₀, ⟨_, _, e₁, p₁, _, _, e₂, p₂, p₃⟩, p₄⟩ => by
            rw [e₀, e₁, p₁, e₂, p₂.1]; exact hh.spec x s.2 _ _ ⟨a₃, a₅, a₄.2⟩ p₃ (hU ▸ p₄) _ _ _) fun z => ev_both
          (Ev.caseOption id (rd (r := maybe (pairOf 140)) (.comp .fst .snd) 3 z.ok.1) (rd (r := maybe modded) (.num 0) 1 rfl) fun o =>
            ((ev_snd o.ok).comp (modPair.spec lib 140 o.a · (le_refl 140))).tag (y := some o.a) 1 fun _ q => ⟨rfl, q⟩)
          (set_field (s' := ({ s.1 with off := update s.1.off (ct, D) 0 }, z.a.2)) 2 (ev_reset (ev_left S _) (ev_left I _)) (rd (r := X.U) (x := z.a.2) (.comp .snd .snd) 3 (by rw [hU]; exact z.ok.2)) ⟨rfl, rfl⟩
            fun _ _ f p => { f with low := p }))
          fun _ => (hintMade hg).spec _ _ _ _ X g n M τ' ct D e a s t B a₁ a₂ a₃ a₄ a₅ hS
      exact e' ▸ main.mono (fun _ _ => id) (by simp only [sizes]; omega)
    · exact Sized.out.trans (by decide +kernel)
  exact ⟨key.code, last.code, Sized.out, Sized.out, fun X hU => ⟨fun _ _ => rfl, rfl, fun g n M rest a s t hn l _ hS => key.spec X g n M rest a s t hn l hS, last.spec X hU⟩⟩
end Cost.Flurry.Acted
