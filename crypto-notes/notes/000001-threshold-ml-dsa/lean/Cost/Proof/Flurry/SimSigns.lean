import Cost.Proof.Flurry.SimKeys
import Cost.Proof.Flurry.Pure
/-! # The simulator's parts that write: Open, Reveal and Answer -/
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
variable {F : Form} {α β υ Z : Type} {V : Z → Type} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' k : ℕ} [hF : Fine F]

/-- The parts of a core as code. A key runs on (the rest of the vector, the state), and a hint on ((the number of the piece, the code of the request, the number
of makers, the challenge), the state). -/
structure Cored (core : Core F.G V) (w : Hosting F V υ) (X : Frame υ) (ck cl : Code) (φ : ℕ) : Prop where
  h : ∀ y, Fixes w (core.h y) (toH F.G y)
  early : core.early = putOff
  key : ∀ g n M rest a s t, n < 2 ^ 66 → M.opened.length ≤ n → vec 6 rest a → Stores X n n M s t →
    Ex lib 0 (JP F.G g) (pair a t) (sv w (core.key rest s.1) s.2) (both (vec 6) (Stores X n n M)) ck φ
  last : ∀ g n M (τ : ℕ) ct D e a s t B, (code τ).size ≤ 67 → (code ct).size ≤ B → D ≤ 128 → ternary e a → s.1.off (ct, D) + 1 ≤ 128 → Stores X n n M s t →
    Ex lib 0 (JP F.G g) (pair (pair (code τ) (pair (code ct) (pair (num D) a))) t) (sv w (core.last τ (ct, D) e s.1) s.2) (both (maybe modded) (Stores X n n M)) cl (φ + 8 * B)
omit hF in
theorem Stores.rebase {X : Frame υ} {a b : ℕ} {M M' : Mem F.G} {s w} (h : Stores X a b M s w) (e : s.1.count ≤ M'.opened.length) (e' : Counted' M' s.1) : Stores X a b M' s w :=
  let ⟨tbl, x, t, rest, T, e₀, p, q, f⟩ := h; ⟨tbl, x, t, rest, T, e₀, p, q, { f with count := ⟨f.count.1, e⟩, off := ⟨f.off.1, e'⟩ }⟩
theorem ev_count {S : Finset (Party F.G)} (h : Ev E v S asCode c m) : Ev E v #S (fun x w => w = num x ∧ x ≤ 128)
    (.comp (upToBy (.num F.N) (.num 0) (ap .add .snd (.comp (ap .get (.comp .snd .fst) .snd) .fst))) (.pair .id (Range.loaded F.N c))) (m + 20000) :=
  ((ev_set h).keep (m' := 9900) fun y p => ((evCount (g := fun j => j ∈ S) (d := fun _ => ⟨inferInstance⟩) (hn := up_of few E _) (b := 2) (h := fun i =>
    ev_get (rd (.comp .snd .fst) 3 p) (ev_snd i.ok))).as fun _ u => by
      rwa [show Finset.filter (fun j => j ∈ S) univ = S by ext; simp] at u).le (by decide +kernel)).le (by omega)
theorem set_size (S : Finset (Party F.G)) : (code S).size ≤ 385 := (Small.out (α := Fin F.N → Bool) _).trans (by have := few (F := F); omega)
omit hF in
theorem name_lt (st : Label F.G) (h : (Label.name st).size ≤ 514) : (Label.name st).nat < 2 ^ 513 := by
  cases st <;> exact Nat.size_le.1 (Nat.le_of_succ_le_succ h)
theorem ex_turns {g : ℕ} {y : Key F.G} (h : Ev lib v y asCode c m) : Ex lib 0 (JP F.G g) v (byPlace y.D <$> mine' (.g (.turn y.kid))) (table (sized (wd 512)))
    (.comp (.comp (placeMade (F := F)).code (.pair (.comp (.comp (.comp .fst (.comp .snd .fst)) c) .fst) .snd))
      (.pair .id (.comp Nilas.askSide (.pair (.num 1) (.pair (.num 2) (.comp (nth 2) c)))))) (2 * m + hashFee g 524 + 2300100) :=
  (Ex.mapBy (ex_own (z := .g (.turn y.kid)) (ev_tag 1 (ev_tag (y := GIn.turn y.kid) 2 (key_kid h) rfl) rfl)) fun z =>
    (ev_left (key_D h) _).via (ev_snd z.ok) fun _ _ p p' => by rw [show _ = code y.D from p, show _ = code (α := Fin F.G.N → ZMod 512) z.a from p']; exact placeMade.spec lib _ _).mono
    (fun _ _ => id) (by rw [show 514 + 5 + 5 = 524 from rfl]; omega)
omit hF in
theorem parts_le (ct : Request F.G) : (code ct.mu).size + (code ct.salt).size ≤ (code ct).size := by
  change _ ≤ _ + ((code ct.mu).size + ((code ct.salt).size + _ + 1) + 1) + 1; omega
/-- On the code of a request. -/
theorem spinMade : Made 800 fun c => ∀ g (ct : Request F.G) B, (code ct).size ≤ B →
    Ex lib 0 (JP F.G g) (code ct) (byPlace ct.S <$> mine' (.g (.spin ct.kid ct.mu ct.salt ct.S ct.L))) (table (sized (wd 512))) c (hashFee g (B + 10) + 2300200) := by
  apply Exists.intro
  refine ⟨fun g ct B hB => ?_, ?_⟩
  · have s : (code (ct.kid, ct.mu, ct.salt, ct.S, ct.L)).size ≤ B := le_trans (by
      change (code ct.kid).size + ((code ct.mu).size + ((code ct.salt).size + ((code ct.S).size + (code ct.L).size + 1) + 1) + 1) + 1 ≤
        (code ct.kid).size + ((code ct.mu).size + ((code ct.salt).size + ((code ct.S).size + ((code ct.L).size + (code ct.sum).size + 1) + 1) + 1) + 1) + 1; omega) hB
    exact (Ex.mapBy (ex_own (z := .g (.spin ct.kid ct.mu ct.salt ct.S ct.L)) (ev_tag 1 (ev_tag (y := GIn.spin ct.kid ct.mu ct.salt ct.S ct.L) 3
      (rd (x := (ct.kid, ct.mu, ct.salt, ct.S, ct.L)) (.pair .fst (.pair (nth 1) (.pair (nth 2) (.pair (nth 3) (nth 4))))) 29 ⟨rfl, s⟩) rfl) rfl)) fun z =>
      (rd (x := ct.S) (r := asCode) (.comp (nth 3) .fst) 9 rfl).via (ev_snd z.ok) fun _ _ p p' => by
        rw [show _ = code ct.S from p, show _ = code (α := Fin F.G.N → ZMod 512) z.a from p']; exact placeMade.spec lib _ _).mono (fun _ _ => id) (by rw [show B + 5 + 5 = B + 10 from rfl]; omega)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem ev_minus {x : ZMod 512} (h : Ev E v x (sized (wd 512)) c m) : Ev E v (-x) (sized (wd 512)) (ap .mod (ap .sub (.num 512) c) (.num 512)) (m + 300) :=
  (((((Range.ev_num 512 10 (by decide)).nat .sub (z := 512 - x.val) (d := 11) (k := 22) (h.as (e' := x.val) (r' := sized 11) fun _ p => ⟨p.1, p.2.trans (by decide +kernel)⟩)
    fun p p' => ⟨rfl, (Nat.size_le_size (Nat.sub_le 512 _)).trans_lt (by decide), by simp [Op.run, Val.nat]; omega⟩).nat .mod (z := (512 - x.val) % 512) (d := 11) (k := 150)
    (Range.ev_num 512 10 (by decide)) fun p p' => ⟨rfl, (Nat.size_le_size (Nat.mod_lt _ (by decide)).le).trans_lt (by decide), by
      simp only [Op.run, Val.nat]; exact (Nat.mul_le_mul p.succ_le (show Nat.size 512 + 1 ≤ 11 by decide)).trans (by decide)⟩).as
    fun _ p => ⟨p.1.trans (congrArg num (ZMod.neg_val' x).symm), p.2.trans (by decide +kernel)⟩)).le (by omega)
/-- What Open keeps of a maker's piece. On (the code of (o, key), the opening, the image, the piece, the state). -/
def shown (K : Kept F.G) (o : ℕ) (y : Key F.G) (sp : Seed) (t : Vec 6 Fq) (x : Pair) : Kept F.G :=
  { K.write (.piece y.grp y.i) sp (y.ds y.i, y.body - ofPlain t) with
    pieces := update K.pieces y.kid (update (K.pieces y.kid) y.i (K.points o, x)), opens := update K.opens y.kid (update (K.opens y.kid) y.i (y.body - ofPlain t)) }
theorem shownMade : Made 4000 fun c => ∀ υ (X : Frame υ) a b (M : Mem F.G) s w (o : ℕ) y sp t u x z W, Stores X a b M s w → (code o).size ≤ W → y.grp.length ≤ 64 → vec 6 t u →
    modded x z → Ev lib (pair (code (o, y)) (pair (code sp) (pair u (pair z w)))) (shown s.1 o y sp t x, s.2) (Stores X a (b + 1) M) c (2 * W + 3300000) := by
  apply Exists.intro
  refine ⟨fun υ X a b M s w o y sp t u x z W h ho hg ht hx => ?_, ?_⟩
  · let v := pair (code (o, y)) (pair (code sp) (pair u (pair z w)))
    have Y : Ev lib v y asCode (.comp .snd .fst) 3 := rd _ 3 rfl
    have S : Ev lib v s (Stores X a b M) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 := rd _ 7 h
    have d : Ev lib v (y.body - ofPlain t) cov _ _ := (key_body Y).keep fun e p => ev_cov
      ((rd (.comp .fst .snd) 3 p.1).via (rd (nth 2 |>.comp .fst) 7 ht) ((subMod q wd_q).spec lib _ _))
      (rd (x := upper (y.body - ofPlain t)) (.comp .snd .snd) 3 fun i => by simpa [upper, ofPlain] using p.2 i)
    exact (d.keep fun e p => by
      have key := ev_two (key_kid (ev_left Y e)) (key_i (ev_left Y e))
      have one := ((code_pair (code_pair (code_of_sized (ev_tag (y := Label.piece y.grp y.i) 0 (ev_two (key_grp (ev_left Y e) hg) (key_i (ev_left Y e))) rfl))
        (rd (x := sp) (r := asCode) (.comp (nth 1) .fst) 5 rfl)) (code_pair (Range.ev_nth few (key_ds (ev_left Y e)) (key_i (ev_left Y e)))
        ((ev_snd p).comp (covStore.spec lib _)))).two (ev_left S e)).comp fun _ ⟨_, _, e, p, p'⟩ => by
          rw [e, show _ = code _ from p]; exact writeMade.spec F υ X a b M s _ _ _ _ p' (name_lt _ ((bytes_size y.grp).trans_le (by omega)))
      have two := set_field (s' := ({ s.1.write (.piece y.grp y.i) sp (y.ds y.i, y.body - ofPlain t) with
          pieces := update s.1.pieces y.kid (update (s.1.pieces y.kid) y.i (s.1.points o, x)) }, s.2)) (M' := M) 11 one
        (ev_update (ev_field 11 (ev_left S e) fun _ p => p.pieces) key (y := (s.1.points o, x)) (((ev_get (ev_field 8 (ev_left S e) fun _ p => p.points)
          (rd (.comp .fst (.comp .fst .fst)) 5 ⟨rfl, ho⟩)).two (rd (.comp (nth 3) .fst) 9 hx)).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩))
        ⟨rfl, rfl⟩ fun _ _ f p => { f with pieces := (congrArg (table _ · _) (update_two s.1.pieces y.kid y.i _)).mpr p }
      exact set_field (s' := (shown s.1 o y sp t x, s.2)) 12 two (ev_update (ev_field 12 (ev_left S e) fun _ p => p.opens) key (ev_snd p)) ⟨rfl, rfl⟩
        fun _ _ f p => { f with opens := (congrArg (table _ · _) (update_two s.1.opens y.kid y.i _)).mpr p }).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem piece_bell : gauss₂ F.G.π1 F.G.π2 = bell (50, 10) := by
  change gauss₂ (ShortLived.Draw.spread [1, 7]) (ShortLived.Draw.spread [1, 3]) = _
  rw [ShortLived.Draw.spread_eq, ShortLived.Draw.spread_eq]; rfl
omit hF in
theorem fixes_piece {w : Hosting F V υ} : Fixes w (sample (gauss₂ F.G.π1 F.G.π2)) (sample (Leak.gaussPair 50 10)) := by
  rw [piece_bell, ← drawer_bell (n := (50, 10)) (by unfold InRange; decide)]; exact .sample _
omit hF in
theorem ex_gauss (hg : Leak.GaussCode) {Q : Type} {R : Q → Type} {J : Port Q R} {a b : ℕ} (h : Ev lib v a (fun x w => w = num x) c m) (h' : Ev lib v b (fun x w => w = num x) c' m')
    (e : InRange (a, b)) : Ex lib 0 J v (sample (Leak.gaussPair a b)) modded (.comp modPair.code (.comp hg.code (.pair c c'))) (m + m' + 2 ^ 39 + 12000010) :=
  ((Ex.from (h.two h') fun _ ⟨_, _, e₀, p, p'⟩ => by rw [e₀, p, p']; exact hg.spec a b e.1 e.2.1 e.2.2.1 e.2.2.2 Q R J).recode
    fun z => modPair.spec lib 30 _ _ (by decide) z.ok).mono (fun _ _ => id) (by omega)
omit hF in
theorem sizes : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 10 = 4 ∧ Nat.size 50 = 6 ∧ Nat.size 512 = 10 ∧ wd 512 = 11 ∧ wd 256 = 10 ∧ wd 48 = 7 ∧
    Nat.size 48 = 6 ∧ Nat.size 384 = 9 ∧ Nat.size 8 = 4 ∧ wd 384 = 10 := by decide +kernel
theorem openMade (hg : Leak.GaussCode) (ck : Code) : Made (ck.size + 30000) fun c => ForAll F fun Z υ V core w X => ∀ cl φ, Cored core w X ck cl φ →
    ∀ g W n M u (o : ℕ) y s t, n < 2 ^ 66 → memory W n M u → Stores X n n M s t → (code o).size ≤ W → y.grp.length ≤ 64 →
    Ex lib 0 (JP F.G g) (pair (code (o, y)) (pair u t)) (sv w (((sim X.A core).open M o y).run s.1) s.2) (fun r z => sized 400 r.1 z.fst ∧
      ∀ m', Grown M m' → (r.1.isSome → M.opened.length < m'.opened.length) → Stores X (n + 1) (n + 1) m' r.2 z.snd) c
      (φ + (F.N + 1) * hashFee g (2 ^ 11) + 2 ^ 39 + 2 ^ 31 + 4 * W) := by
  have : Sized ck ck.size := ⟨le_rfl⟩
  have : Sized hg.code (2 ^ 13) := ⟨hg.choose_spec.2⟩
  apply Exists.intro
  refine ⟨fun Z υ V core w X ow cl φ C g W n M u o y s t hn hM hS ho hg' => ?_, ?_⟩
  · let v := pair (code (o, y)) (pair u t)
    let M₁ : Mem F.G := { M with opened := (y.i, y.kid, y.toOpening) :: M.opened }
    have M' : Ev lib v M (memory W n) (.comp .fst .snd) 3 := rd _ 3 hM
    have S : Ev lib v s (Stores X n n M) (.comp .snd .snd) 3 := rd _ 3 hS
    have Y : Ev lib v y asCode (.comp .snd .fst) 3 := rd _ 3 rfl
    have a := fee_mono g (show 524 ≤ 2 ^ 11 by decide); have b := fee_mono g (show 514 + 8 + 1 + 5 + 514 + 1 + 5 ≤ 2 ^ 11 by decide)
    have main : Ex lib 0 (JP F.G g) v (sv w (((sim X.A core).open M o y).run s.1) s.2) (fun r z => res 400 (Stores X n (n + 1) M₁) r z ∧ r.1.isSome = true) _ _ :=
      ex_looks (.up (.unif _)) (Nilas.Core.seed_ex v) fun sp => ex_with (ev_set (key_D (ev_left Y _))) fun d D => ex_either
        (ev_final 0 (ev_snd D) (key_i (up2 Y)) fun j => (sized_of_code (ev_get (ev_nth 6 (up3 M') fun _ p => p.opened) (ev_two (ev_snd j.ok) (key_kid (up3 Y))))
          (Small.out _)).le (n := 0 + 1200) (by decide))
        (fun _ => ex_looks (.map (.up (ow _)) _) (ex_turns (up2 Y)) fun r => ex_get (ex_with (ev_row (k := 514) (key_ds (up3 Y))) fun e ds =>
          ex_looks (.each fun j => .ite _ (.up (ow _)) (.pure _)) (ex_each (r := cov) (hashFee g (2 ^ 11)) (m := 312000) fun j => (ex_if
            (ev_both_in (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 D) (ev_snd j.ok))
            (fun _ => (ex_own (z := .pad (.piece y.grp j.a) (y.ds j.a)) (ev_tag 2 (ev_two (ev_tag (y := Label.piece y.grp j.a) 0 (ev_two (key_grp (up2 (up3 Y)) hg') (ev_snd j.ok)) rfl)
              (ev_get (rd (.comp .snd .fst) 3 ds) (ev_snd j.ok))) rfl)).recode fun z => ev_code (x := (z.a : Cover)) (ev_id z.ok) (covLoad.spec lib _))
            fun _ => ex_pure (ev_get (ev_field 12 (up2 (up3 S)) fun _ p => p.opens) (ev_two (key_kid (up2 (up3 Y))) (ev_snd j.ok)))).mono (fun _ _ => id) (by omega))
          fun pad => ex_act (Ex.from ((show Ev lib _ (plain (y.sum - rot (r.a y.i) y.body - ∑ j ∈ y.D.erase y.i, rot (r.a j) (pad.a j))) (vec 6) _ _ from by
              rw [show plain (y.sum - rot (r.a y.i) y.body - ∑ j ∈ y.D.erase y.i, rot (r.a j) (pad.a j)) =
                plain y.sum - rot (r.a y.i) (plain y.body) - ∑ j ∈ y.D.erase y.i, rot (r.a j) (plain (pad.a j)) by
                  simp only [← plain_rot, ← plain_sum]; rfl]
              exact ((cov_plain (key_sum (up2 (up3 Y)))).via ((ev_get (rd (.comp .snd (.comp .fst .fst)) 5 r.ok) (key_i (up2 (up3 Y)))).via (cov_plain (key_body (up2 (up3 Y))))
                ((rotMod q wd_q).spec lib _ _)) ((subMod q wd_q).spec lib _ _)).via (ev_total (p := fun j => j ∈ y.D ∧ ¬ j = y.i) (fun j => by simp [and_comm])
                (fun j => ev_and (ev_get (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 D) (ev_snd j.ok)) (ev_not (ev_same (ev_snd j.ok) (key_i (up3 (up3 Y))) code_inj_iff)))
                (fun j => (ev_get (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 r.ok) (ev_snd j.ok)).via (cov_plain (ev_get (rd (.comp .snd .fst) 3 pad.ok) (ev_snd j.ok)))
                  ((rotMod q wd_q).spec lib _ _)) ((addMod q wd_q).spec lib)) ((subMod q wd_q).spec lib _ _)).two (up2 (up3 S)))
            fun _ ⟨_, _, e, p, p'⟩ => e ▸ C.key g n M _ _ s _ hn hM.count.2 p p') fun x => ex_modify (S := Stores X n (n + 1) M₁) (by
              have S' : Ev lib (pair (pair (pair (pair (pair (pair v sp.w) d) r.w) e) pad.w) x.w) x.a.2 (Stores X n n M) (.comp .snd .snd) 3 := rd _ 3 x.ok.2
              have T' : Ev lib (pair (pair (pair (pair (pair (pair v sp.w) d) r.w) e) pad.w) x.w) x.a.1 (vec 6) (.comp .fst .snd) 3 := rd _ 3 x.ok.1
              have lt := x.ok.2.fields.count.2.trans hM.count.2
              have cnt := ev_field (r := sized 67) (x := x.a.2.1.count) 19 S' fun _ p => ⟨p.count.1, p.count.1 ▸ size_nat (k := 66) (lt.trans_lt hn)⟩
              have one := ((up3 (up3 (rd (x := ()) (r := fun _ z => z = code (o, y)) .fst 1 rfl))).two ((up4 (ev_left (ev_snd sp.ok) _)).two
                (((ev_minus (ev_get (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 r.ok) (key_i (up3 (up3 Y))))).via T' ((rotMod q wd_q).spec lib _ _)).two
                ((rd (x := (0 : Pair)) (.num 0) 1 modded_zero).two S')))).comp fun _ ⟨_, _, e, p, _, _, e', p', _, _, e'', a, _, _, e''', b, b'⟩ => by
                  rw [e, p, e', p'.1, e'', e''']; exact shownMade.spec υ X n n M _ _ o y _ _ _ _ _ W b' ho hg' a b
              have two := set_field (s' := ({ shown x.a.2.1 o y sp.a (rot (-r.a y.i) x.a.1) 0 with plant := update x.a.2.1.plant y.kid (some (x.a.2.1.count, x.a.1)) }, x.a.2.2))
                (M' := M) 14 one (ev_update (ev_field 14 S' fun _ p => p.plant) (key_kid (up3 (up3 Y))) ((ev_both cnt T').tag (r' := maybe (both (sized 67) (vec 6))) (y := some (x.a.2.1.count, x.a.1)) 1 fun _ p => ⟨rfl, p⟩))
                ⟨rfl, rfl⟩ fun _ _ f p => { f with plant := p }
              exact set_field 19 two (cnt.nat .add (z := x.a.2.1.count + 1) (d := 68) (k := 69) (Range.ev_num 1 1 (by decide)) fun p p' =>
                ⟨rfl, Nat.lt_succ_of_le (Nat.size_le.2 (by omega)), by simp only [Op.run, Val.nat]; omega⟩) ⟨rfl, rfl⟩
                fun _ _ f p => { f with count := ⟨p.1, Nat.succ_le_succ f.count.2⟩ })
            fun y' p' => ex_pure ((ev_some (up3 (up3 (ev_snd sp.ok))) (ev_snd p')).as fun _ p => ⟨p, rfl⟩)))
        fun _ => ex_looks (.up fixes_piece) (ex_gauss hg (rd (.num 50) 7 rfl) (rd (.num 10) 5 rfl) (by unfold InRange; decide)) fun x =>
          ex_modify (S := Stores X n (n + 1) M₁) (Ev.as (r := Stores X n (n + 1) M) (e := (shown s.1 o y sp.a (image X.A x.a) x.a, s.2)) (((up3 (rd (x := ()) (r := fun _ z => z = code (o, y)) .fst 1 rfl)).two ((up2 (ev_snd sp.ok)).two
            (((ev_field 0 (up3 S) fun _ p => p.mat).via (ev_snd x.ok) (imageMod.spec lib _ _)).two ((ev_snd x.ok).two (up3 S))))).comp
              fun _ ⟨_, _, e, p, _, _, e', p', _, _, e'', a, _, _, e''', b, b'⟩ => by
                rw [e, p, e', p'.1, e'', e''']; exact shownMade.spec υ X n n M _ _ o y _ _ _ _ _ W b' ho hg' a b) fun _ p =>
              p.rebase (p.fields.count.2.trans (Nat.le_succ _)) p.fields.off.2) fun y' p' => ex_pure ((ev_some (up3 (ev_snd sp.ok)) (ev_snd p')).as fun _ p => ⟨p, rfl⟩)
    exact main.mono (fun r z p => ⟨p.1.1, fun m' gr l => (p.1.2.mono (Nat.le_succ n) le_rfl (grown_refl _)).rebase (p.1.2.fields.count.2.trans (l p.2))
      (Counted'.mono (m := M) p.1.2.fields.off.2 gr.2)⟩) (by rw [Nat.add_mul]; simp only [sizes]; omega)
  · exact Sized.out.trans (by simp only [sizes]; omega)
end Cost.Flurry.Acted
