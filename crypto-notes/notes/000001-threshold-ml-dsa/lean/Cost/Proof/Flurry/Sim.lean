import Cost.Proof.Flurry.SimCores
/-! # The simulator on the machine -/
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
variable {F : Form} {α υ Z : Type} {V : Z → Type} [hF : Fine F]

/-- The simulator with the guard of Reveal in its own code. -/
def wary (A : Mat) (core : Core F.G V) : _root_.Flurry.Code F.G (Kept F.G) (Over F.G V) :=
  { sim A core with reveal := fun m τ k a ct => test (¬ m.Bound ct k.i) >>= fun _ => (sim A core).reveal m τ k a ct }
omit hF in
theorem guard_wary (A : Mat) (core : Core F.G V) : _root_.Flurry.guard (wary A core) = _root_.Flurry.guard (sim A core) := by
  simp only [_root_.Flurry.guard, wary]
  congr 1; funext m τ k a ct s
  refine (act_run_bind s _ _).trans (.trans ?_ (act_run_bind s _ _).symm)
  rw [test_run, pure_bind, pure_bind]
  split_ifs with h
  · rfl
  · exact (act_run_bind s _ _).trans (by rw [test_run, pure_bind, if_pos h])
omit hF in
theorem served_h {core : Core F.G V} {w : Hosting F V υ} (h : ∀ y, Fixes w (core.h y) (toH F.G y)) (e : ∀ y, redraw drawer (core.h y) = core.h y) (y) (s : Kept F.G × υ) :
    Prod.fst <$> (readH core.h y s.1).serve w s.2 = readH (toH F.G) y s.1 := by
  rw [← redraw_readH e, fixes_read h, Functor.map_map]; exact id_map _
omit hF in
theorem served_g {w : Hosting F V υ} (o : Owns w) (x) (s : Kept F.G × υ) : Prod.fst <$> (readG (V := V) x s.1).serve w s.2 = readG x s.1 := by
  have : Fixes w (readG x s.1) (readG x s.1) := by
    cases x with
    | commit st sd =>
      show Fixes w ((s.1.cells (st, sd)).elim _ _) ((s.1.cells (st, sd)).elim _ _)
      cases s.1.cells (st, sd); exacts [(o _).bind fun _ => (o _).bind fun _ => .pure _, .pure _]
    | _ => exact o _
  rw [← redraw_readG (f := drawer), this, Functor.map_map]; exact id_map _
omit hF in
theorem fees_le {G : Setting} {Q σ : Type} {R : Q → Type} {c : _root_.Flurry.Code G σ R} {J : Port Q R} {S k W η φ φ' ψ ψ'} (P : Parts c J S k W η φ φ') (h : φ ≤ ψ) (h' : φ' ≤ ψ') :
    Parts c J S k W η ψ ψ' :=
  { P with
    offer := fun _ _ _ _ _ _ _ a b c d e => (P.offer _ _ _ _ _ _ _ a b c d e).mono (fun _ _ => id) h
    «open» := fun _ _ _ _ _ _ _ a b c d e f i => (P.open _ _ _ _ _ _ _ a b c d e f i).mono (fun _ _ => id) h
    keep := fun _ _ _ _ _ _ _ _ _ _ a b c d e f i => (P.keep _ _ _ _ _ _ _ _ _ _ a b c d e f i).mono (fun _ _ => id) h
    enter := fun _ _ _ _ _ _ _ _ _ _ _ a b c d e f i => (P.enter _ _ _ _ _ _ _ _ _ _ _ a b c d e f i).mono (fun _ _ => id) h
    commit := fun _ _ _ _ _ _ a b c d e => (P.commit _ _ _ _ _ _ a b c d e).mono (fun _ _ => id) h
    reveal := fun _ _ _ _ _ _ _ _ _ a b c d e f i j l m n => (P.reveal _ _ _ _ _ _ _ _ _ a b c d e f i j l m n).mono (fun _ _ => id) h
    answer := fun _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f i j l => (P.answer _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f i j l).mono (fun _ _ => id) h
    give := fun _ _ _ _ _ _ _ _ a b c d e f => (P.give _ _ _ _ _ _ _ _ a b c d e f).mono (fun _ _ => id) h'
    take := fun _ _ _ _ _ _ _ _ _ a b c d e f => (P.take _ _ _ _ _ _ _ _ _ a b c d e f).mono (fun _ _ => id) h' }
omit hF in
theorem ex_same {Q β : Type} {R : Q → Type} {J : Port Q R} {v c n} {p p' : Prog Q R β} {r : Rep β} (e : p = p') (h : Ex lib 0 J v p' r c n) : Ex lib 0 J v p r c n := e ▸ h
omit hF in
theorem budgets (N H h B W φ : ℕ) (a : h ≤ H) (b : W ≤ B) : let T := φ + 2 ^ 40 + (2 * N + 4) * H + 2 ^ 7 * (N + 1) * B
    N * h + 2 ^ 37 ≤ T ∧ φ + (N + 1) * h + 2 ^ 39 + 2 ^ 31 + 4 * W ≤ T ∧ (N + 1) * H + 2 ^ 31 + 8 * B ≤ T ∧ 1400000 ≤ T ∧
    φ + (N + 2) * H + 2 ^ 33 + N * (6 * B) + 40 * B ≤ T ∧ (N + 1) * h + 2 ^ 32 + N * (2 * B) + 12 * B ≤ T ∧
    T + 16 * B ≤ φ + 2 ^ 40 + (2 * N + 4) * H + 2 ^ 8 * (N + 1) * B := by
  have := Nat.mul_le_mul_left N a
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm N]; omega
def simCodes (hg : Leak.GaussCode) (ck cl : Code) : Codes := ⟨tableG, tableH, noteMade.code, (offerMade (F := F)).code, (openMade (F := F) hg ck).code, (keepMade (F := F)).code,
  (enterMade (F := F)).code, (commitMade (F := F)).code, (revealMade (F := F) cl).code, (answerMade (F := F)).code, (giveMade (F := F)).code, (takeMade (F := F)).code⟩
theorem simulates (hg : Leak.GaussCode) (guard : GuardCode F) {core : Mat → Vec 6 Fq → Core F.G V} {w : Hosting F V υ} {U : Rep υ} {ck cl : Code} {φ : ℕ} (o : Owns w)
    (e : ∀ A t y, redraw drawer ((core A t).h y) = (core A t).h y) (C : ∀ A t w₀ n₀, Cored (core A t) w ⟨U, A, t, w₀, n₀⟩ ck cl φ) (z : ck.size + cl.size ≤ 2 ^ 20) :
    Simulates (fun A t => (redrawn drawer (_root_.Flurry.guard (sim A (core A t)))).under w) Prod.fst (fun e => (.empty, e)) U (φ + 2 ^ 40) := by
  have N := few (F := F)
  refine ⟨fun A t s => ⟨fun y => served_h (C A t (num 0) 0).h (e A t) y s, fun x => served_g o x s⟩, ?_⟩
  obtain ⟨k, l₁, l₂, P⟩ := guard (simCodes (F := F) hg ck cl)
  refine ⟨k, .pair (.pair (.num 0) (.num 0)) (.pair (.num 0) (.pair (.comp .snd .fst) (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (quote
    (pair (num 0) (pair (num 0) (pair (num 0) (pair (num 0) (pair (num 1) (num 0))))))))))), getAt 7 .id,
    onSome (ap .get (getAt 14 .snd) .fst) (.num 0) (.pair (.num 1) (.comp .fst .snd)), fun A t w₀ n₀ n => Stores ⟨U, A, t, w₀, n₀⟩ n n, l₁.trans ?_, l₂.trans ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, fun a u t v x y p p' p'' => ?_, fun A t w₀ n₀ n m s z h => ⟨h.tabled, ?_, ?_, ?_, ?_, fun kid => ?_⟩, fun g A t w₀ n₀ W => ?_⟩
  · have := Sized.out (c := tableG); have := Sized.out (c := tableH); have := Sized.out (c := noteMade.code); have := Sized.out (c := (giveMade (F := F)).code)
    have := Sized.out (c := (takeMade (F := F)).code); clear l₁ l₂ P; simp only [Codes.light, simCodes]; omega
  · have := Sized.out (c := (offerMade (F := F)).code); have := Sized.out (c := (openMade (F := F) hg ck).code); have := Sized.out (c := (keepMade (F := F)).code)
    have := Sized.out (c := (enterMade (F := F)).code); have := Sized.out (c := (commitMade (F := F)).code); have := Sized.out (c := (revealMade (F := F) cl).code)
    have := Sized.out (c := (answerMade (F := F)).code); clear l₁ l₂ P; simp only [Codes.heavy, simCodes]; omega
  · have z (φ : Shape) {m : ℕ} : (Shape.table (num 0) φ).Writes keyBits (num 0) (num 0) m := ⟨∅, fun _ _ _ => rfl, by simp [apart]⟩
    refine ⟨_, _, rfl, ⟨_, _, _, _, [], rfl, ⟨Tbl.blank, fun _ => rfl, le_rfl, z _⟩, ⟨table_zero fun _ => rfl, fun key => by rw [get_zero]; exact Nat.zero_le _, fun _ u => absurd rfl u, z _, le_rfl, z _⟩,
      ⟨p.2, p', p'', asSet_zero (by simp [Kept.empty]), table_zero fun _ => by simp [Kept.empty, asCode, code], table_zero fun _ => by simp [Kept.empty, asCode, code],
        asSet_zero (by simp [Kept.empty]), ⟨by simp [Kept.empty, Kept.Good, code, at', Val.fst, Val.snd], (by decide : (num 1).size ≤ 2)⟩, table_zero fun _ => table_zero fun _ => nums_zero _,
        table_zero fun _ => nums_zero _, asSet_zero (by simp [Kept.empty]), table_zero fun _ => ⟨table_zero fun _ => nums_zero _, modded_zero⟩, table_zero fun _ => cov_zero,
        table_zero fun _ => rfl, table_zero fun _ => rfl, table_zero fun _ => cov_zero, table_zero fun _ => nums_zero _, table_zero fun _ => nums_zero _,
        table_zero fun _ => nums_zero _, ⟨rfl, Nat.zero_le _⟩, table_zero fun _ => modded_zero, table_zero fun _ => rfl, fun _ _ => Nat.zero_le _⟩⟩, by decide⟩
  · obtain ⟨_, _, _, _, _, -, p, -⟩ := h; exact p.2.2.1
  · obtain ⟨tbl, x, c, rest, T, rfl, p, q, -⟩ := h
    exact ⟨(n - n₀) * 2 ^ 17 + 1, by omega, ⟨_, Nat.lt_succ_self _, p.2.2.2, trivial⟩, (n - n₀) * 2 ^ 18, by omega, q.2.2.2.2.2, trivial⟩
  · obtain ⟨tbl, x, c, rest, T, rfl, p, q, f⟩ := h
    have z (φ : Shape) (u : Val) : (Shape.table (num 0) φ).Writes keyBits u u ((n - n) * 2 ^ 17) ∧ (Shape.table (num 0) φ).Writes keyBits u u ((n - n) * 2 ^ 18) :=
      ⟨⟨∅, fun _ _ _ => rfl, by simp [apart_self]⟩, ∅, fun _ _ _ => rfl, by simp [apart_self]⟩
    exact ⟨tbl, x, c, rest, T, rfl, ⟨p.1, p.2.1, le_rfl, (z _ _).1⟩, ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, le_rfl, (z _ _).2⟩, f⟩
  · exact (ev_field 7 (ev_id h) fun _ p => p.good).le (by decide)
  · have a := ev_get (ev_field 14 (ev_snd (E := lib) (v := code kid) h) fun _ p => p.plant) (rd (x := kid) .fst 1 ⟨rfl, dig_size kid⟩)
    exact Ev.le (Ev.caseOption (·.map (·.1)) a (rd (r := sized 70) (.num 0) 1 ⟨rfl, by decide⟩) fun y =>
      (rd (.comp .fst .snd) 3 y.ok.1).tag (y := some y.a.1) 1 fun u p => ⟨by rw [p.1]; rfl, size_tag (by decide) p.2⟩) (by decide +kernel)
  · let X : Frame υ := ⟨U, A, t, w₀, n₀⟩
    have f₁ : hashFee g (2 ^ 18) + 16000 ≤ hashFee g (2 * big W) := by
      have := toll_mono g (show 2 ^ 18 + 2 ^ 10 ≤ 2 * big W + 2 ^ 10 by simp only [big]; omega)
      have : 2 ^ 19 ≤ big W := Nat.le_add_left _ _
      clear l₁ l₂; unfold hashFee; omega
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := budgets F.N _ _ _ W φ (fee_mono g (show 2 ^ 11 ≤ 2 * big W by simp only [big]; omega)) (show W ≤ big W by simp only [big]; omega)
    have main : Parts ((redrawn drawer (wary A (core A t))).under w) (JP F.G g) (fun n => Stores X n n) (simCodes (F := F) hg ck cl) W (hashFee g)
        (φ + 2 ^ 40 + (2 * F.N + 4) * hashFee g (2 * big W) + (2 ^ 7 * (F.N + 1) * big W)) (hashFee g (2 * big W)) :=
      { up := fun _ _ => fee_mono g
        mono := fun _ _ _ _ _ _ h l gr => h.mono l l gr
        g := fun n m x s z h => ex_same (served_g o x s) <| (tableG_ex (g := g) h.tabled x).mono (fun _ _ => id) (by
          have := toll_mono g (show (code x).size + 600 ≤ (code x).size + 2 ^ 10 by omega); have := long_le (g := g) (pair (num 1) (code (.g x : Own F.G))); clear f₁ b₁ b₂ b₃ b₄ b₅ b₆ b₇; unfold hashFee; omega)
        h := fun n m y s z h => ex_same (served_h (C A t w₀ n₀).h (e A t) y s) <| (tableH_ex (g := g) h.tabled y).mono (fun _ _ => id) (by
          have := toll_mono g (show (code y).size + 2 ≤ (code y).size + 2 ^ 10 by omega); clear f₁ b₁ b₂ b₃ b₄ b₅ b₆ b₇; unfold hashFee; omega)
        note := fun n m x d s z h => (noteMade.spec F υ X n n m s z x d h).le (by clear * -; unfold hashFee; omega)
        offer := fun n m u grp i s z hn hm h hg _ => (offerMade.spec _ _ _ (core A t) w X o g W n m u grp i s z hn hm h hg).mono (fun _ _ => id) b₁
        «open» := fun n m u x y s z hn hm h ho _ gk _ => ((openMade hg ck).spec _ _ _ (core A t) w X o cl φ (C A t w₀ n₀) g W n m u x y s z hn hm h ho gk.1).mono (fun _ _ => id) b₂
        keep := fun n m u κ y r x sum s z _ hm h hκ _ gk hr => (keepMade.spec _ _ _ (core A t) w X o g W n m u κ y r x sum s z hm h hκ gk.1 hr).mono (fun _ _ => id) b₃
        enter := fun n m u κ y r x sum d s z _ hm h hκ _ gk hr => (enterMade.spec _ _ _ (core A t) w X o g W n m u κ y r x sum d s z hm h hκ gk.1 hr).mono (fun _ _ => id) b₃
        commit := fun n m u y s z _ _ h _ _ => (commitMade.spec _ _ _ (core A t) w X o g n m _ u y s z h).mono (fun _ _ => id) b₄
        reveal := fun n m u x y a ct s z _ hm h _ _ _ _ hc hu _ _ => ((revealMade cl).spec _ _ _ (core A t) w X o ck φ (C A t w₀ n₀) g W n m u x y a ct s z hm h hc hu).mono (fun _ _ => id) b₅
        answer := fun n m u x y a ct x' d d' β s z _ hm h _ _ _ ha hc hd => (answerMade.spec _ _ _ (core A t) w X o g W n m u x y a ct x' d d' β s z hm h ha hc hd).mono (fun _ _ => id) b₆
        give := fun n m u y j x s z _ hm h _ _ hx => (giveMade.spec _ _ _ (core A t) w X o g W n m u y j x s z hm h hx).mono (fun _ _ => id) (le_trans (Nat.add_le_add_left (by decide) _) f₁)
        take := fun n m u y j x d s z _ hm h _ _ hx => (takeMade.spec _ _ _ (core A t) w X o g W n m u y j x d s z hm h hx).mono (fun _ _ => id) f₁ }
    have := P _ _ _ _ _ _ _ _ _ _ main
    rw [← guard_under, ← redrawn_guard, guard_wary] at this
    exact fees_le this b₇ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
omit hF in
theorem ex_alone {β : Type} {J : Port (Bytes ⊕ Own F.G) (Plain F.G)} {v c n} {p : Act (Kept F.G) (Plain F.G) β} {K} {r : Rep (Option β × Kept F.G × Unit)}
    (h : Ex lib 0 J v ((p.under (through F)).run (K, ())) r c n) : Ex lib 0 J v (p.run K) (fun y => r (y.1, y.2, ())) c n := by
  rw [under_run, serve_through, Functor.map_map] at h
  have := h.out.left (fun y => (y.1, y.2.1)) (P' := fun y z j => r (y.1, y.2, ()) z.1 ∧ z.2 + j ≤ n) fun _ _ _ => id
  exact ex_same ((Law.bind_assoc ..).trans (Sim.bind_ret _)).symm ⟨this⟩
omit hF in
theorem simulates_alone {c : Mat → Vec 6 Fq → _root_.Flurry.Code F.G (Kept F.G) (Plain F.G)} {φ}
    (h : Simulates (fun A t => (c A t).under (through F)) Prod.fst (fun e => (.empty, e)) (fun _ _ => True) φ) : Simulates c id (fun _ : Unit => .empty) (fun _ _ => True) φ := by
  have e {β} (p : Prog _ (Plain F.G) β) : Prod.fst <$> p.serve (through F) () = p := by rw [serve_through, Functor.map_map]; exact id_map _
  obtain ⟨h₀, k, st, go, pl, S, a₁, a₂, a₃, a₄, a₅, b₁, b₂, P⟩ := h
  refine ⟨fun A t s => ⟨fun y => (e _).symm.trans ((h₀ A t (s, ())).1 y), fun x => (e _).symm.trans ((h₀ A t (s, ())).2 x)⟩, k, st, go, pl,
    fun A t w₀ n₀ n m K => S A t w₀ n₀ n m (K, ()), a₁, a₂, a₃, a₄, a₅, fun a u t v e z p p' p'' => ⟨(b₁ a u t v e z p p' p'').out⟩, fun A t w₀ n₀ n m s => b₂ A t w₀ n₀ n m (s, ()), fun g A t w₀ n₀ W => ?_⟩
  have P := P g A t w₀ n₀ W
  exact {
    up := P.up
    mono := fun _ _ _ _ s => P.mono _ _ _ _ (s, ())
    g := fun n m x s w h => e ((c A t).g x s) ▸ P.g n m x (s, ()) w h
    h := fun n m x s w h => e ((c A t).h x s) ▸ P.h n m x (s, ()) w h
    note := fun n m x d s w h => ⟨(P.note n m x d (s, ()) w h).out⟩
    offer := fun _ _ _ _ _ s _ a b c d e => ex_alone (P.offer _ _ _ _ _ (s, ()) _ a b c d e)
    «open» := fun _ _ _ _ _ s _ a b c d e f i => ex_alone (P.open _ _ _ _ _ (s, ()) _ a b c d e f i)
    keep := fun _ _ _ _ _ _ _ _ s _ a b c d e f i => ex_alone (P.keep _ _ _ _ _ _ _ _ (s, ()) _ a b c d e f i)
    enter := fun _ _ _ _ _ _ _ _ _ s _ a b c d e f i => ex_alone (P.enter _ _ _ _ _ _ _ _ _ (s, ()) _ a b c d e f i)
    commit := fun _ _ _ _ s _ a b c d e => ex_alone (P.commit _ _ _ _ (s, ()) _ a b c d e)
    reveal := fun _ _ _ _ _ _ _ s _ a b c d e f i j l m n => ex_alone (P.reveal _ _ _ _ _ _ _ (s, ()) _ a b c d e f i j l m n)
    answer := fun _ _ _ _ _ _ _ _ _ _ _ s _ a b c d e f i j l => ex_alone (P.answer _ _ _ _ _ _ _ _ _ _ _ (s, ()) _ a b c d e f i j l)
    give := fun _ _ _ _ _ _ s _ a b c d e f => ex_alone (P.give _ _ _ _ _ _ (s, ()) _ a b c d e f)
    take := fun _ _ _ _ _ _ _ s _ a b c d e f => ex_alone (P.take _ _ _ _ _ _ _ (s, ()) _ a b c d e f) }
omit hF in
theorem simulates_le {σ : Type} {c : Mat → Vec 6 Fq → _root_.Flurry.Code F.G σ (Plain F.G)} {kept first} {U : Rep υ} {φ ψ} (h : Simulates c kept first U φ) (l : φ ≤ ψ) :
    Simulates c kept first U ψ :=
  let ⟨h₀, k, st, go, pl, S, a₁, a₂, a₃, a₄, a₅, b₁, b₂, P⟩ := h
  ⟨h₀, k, st, go, pl, S, a₁, a₂, a₃, a₄, a₅, b₁, b₂, fun g A t w₀ n₀ W => fees_le (P g A t w₀ n₀ W) (by omega) le_rfl⟩
end Cost.Flurry.Acted
namespace Cost.Flurry
open Acted
theorem simCode {F : Form} [hF : Fine F] (gauss : Leak.GaussCode) (hint : Leak.HintCode) (near : Leak.GaussNear) (guard : GuardCode F) : SimCode F := by
  refine ⟨drawer, drawer_near near, fun _ _ => drawer_finite, fun τ hτ => ?_⟩
  have hτ : τ < 2 ^ 64 := hτ.trans_le hF.out.2.2.2.1
  obtain ⟨ck, cl, a, b, C⟩ := soloMade (F := F) gauss hτ
  obtain ⟨ck', cl', a', b', C'⟩ := leakMade (F := F) gauss hint hτ
  exact ⟨simulates_alone (simulates_le (simulates gauss guard (fun _ _ => rfl) (fun _ _ _ => rfl) (fun A t w₀ n₀ => C ⟨_, A, t, w₀, n₀⟩) (by omega)) (by decide)),
    simulates_le (simulates gauss guard (fun _ _ => rfl) (fun _ _ _ => rfl) (fun A t w₀ n₀ => C' ⟨_, A, t, w₀, n₀⟩ rfl) (by omega)) (by decide)⟩
end Cost.Flurry
