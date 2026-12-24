import Cost.Proof.Flurry.SimSigns
/-! # The simulator's Reveal and Answer -/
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

omit hF in
theorem sameMade : Made 100 fun c => ∀ E (x y : Fin 256 → ℤ) u w, ball x u → ball y w → Ev E (pair u w) (x = y) (sized 2) c 30000 :=
  ⟨_, fun E x y u w p p' => ((evAll (N := 256) (hn := up_of le_rfl E _) (f := fun i => x i = y i) (h := fun i => ev_same (ev_get (rd (.comp .fst .fst) 3 p) (ev_snd i.ok))
    (ev_get (rd (.comp .snd .fst) 3 p') (ev_snd i.ok)) code_inj_iff)).test funext_iff.symm).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
omit hF in
theorem ex_set {J : Port (Bytes ⊕ Own F.G) (Plain F.G)} {w : Hosting F V υ} {K K' : Kept F.G} {u : υ} {r' : Rep (Option β × Kept F.G × υ)} {f : PUnit → Act (Kept F.G) (Over F.G V) β}
    {S : Rep (Kept F.G × υ)} (h : Ev lib v (K', u) S c m) (h' : ∀ y, S (K', u) y → Ex lib 0 J (pair v y) (sv w ((f ⟨⟩).run K') u) r' c' m') :
    Ex lib 0 J v (sv w ((set K' >>= f).run K) u) r' (.comp c' (.pair .id c)) (m + m' + 3) := ex_modify (d := fun _ => K') (K := K) h h'
/-- The known part of a response. On (the codes of the key and of the set, the masks, the turns, the challenge, the base, the pieces). -/
theorem payMade : Made 25000 fun c => ∀ (y : Key F.G) (S : Finset (Party F.G)) (vs : Party F.G → Share) (r : Party F.G → ZMod 512) e (b : Share) (ps : Dig → Party F.G → (Party F.G → Share) × Pair)
    w₁ w₂ w₃ w₄ w₅, table (vec 5) vs w₁ → table (sized (wd 512)) r w₂ → ball e w₃ → vec 5 b w₄ →
    table (fun (y : (Party F.G → Share) × Pair) w => table (vec 5) y.1 w.fst ∧ modded y.2 w.snd) (fun y : Dig × Party F.G => ps y.1 y.2) w₅ →
    Ev lib (pair (code (y, S)) (pair w₁ (pair w₂ (pair w₃ (pair w₄ w₅))))) (scale e (_root_.Flurry.weight S y.i • (b + ∑ j ∈ y.D \ F.G.C,
      rot (r j) ((ps y.kid j).1 y.i + line F.G.C y.i • modq (ps y.kid j).2.1))) + _root_.Flurry.signed (S ∩ F.G.C) y.i vs) (vec 5) c (2 ^ 31) := by
  apply Exists.intro
  refine ⟨fun y S vs r e b ps w₁ w₂ w₃ w₄ w₅ p₁ p₂ p₃ p₄ p₅ => ?_, ?_⟩
  · let v := pair (code (y, S)) (pair w₁ (pair w₂ (pair w₃ (pair w₄ w₅))))
    have Y : Ev lib v y asCode (.comp .fst .fst) 3 := rd _ 3 rfl
    have S' : Ev lib v S asCode (.comp .snd .fst) 3 := rd _ 3 rfl
    have main : Ev lib v (scale e (_root_.Flurry.weight S y.i • (b + ∑ j ∈ y.D \ F.G.C, rot (r j) ((ps y.kid j).1 y.i + line F.G.C y.i • modq (ps y.kid j).2.1))) +
        _root_.Flurry.signed (S ∩ F.G.C) y.i vs) (vec 5) _ _ :=
      (ev_both (ev_both (ev_set (key_D Y)) (ev_set S')) (ev_code (code_of_sized (key_i Y)) ((line_made F.N few F.C).spec lib y.i))).keep fun z p => by
      have I := key_i (ev_left Y z)
      have lt (j : Index F) : Ev lib (pair (pair v z) j.w) (y.i < j.a) (sized 2) _ _ :=
        (ev_not (Range.ev_le (x := j.a.val) (y := y.i.val) (rd .snd 1 j.ok) ⟨(ev_left I j.w).out⟩)).test (not_le.trans Fin.lt_def.symm)
      have gt (j : Index F) : Ev lib (pair (pair v z) j.w) (j.a < y.i) (sized 2) _ _ :=
        (ev_not (Range.ev_le (x := y.i.val) (y := j.a.val) ⟨(ev_left I j.w).out⟩ (rd .snd 1 j.ok))).test (not_le.trans Fin.lt_def.symm)
      have inS (j : Index F) : Ev lib (pair (pair v z) j.w) (j.a ∈ S ∩ F.G.C) (sized 2) _ _ := ev_both_in (rd (.comp .snd (.comp .fst (.comp .snd .fst))) 7 p.1.2) (ev_snd j.ok)
      have mask (j : Index F) : Ev lib (pair (pair v z) j.w) (vs j.a) (vec 5) _ _ := ev_get (rd (.comp (nth 1) (.comp .fst .fst)) 7 p₁) (ev_snd j.ok)
      have piece (j : Index F) := ev_get (rd (E := lib) (v := pair (pair v z) j.w) (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) (.comp .fst .fst)) 13 p₅)
        (ev_two (key_kid (up2 Y)) (ev_snd j.ok))
      have sum := ev_total (S := y.D \ F.G.C) (p := fun j => j ∈ y.D ∧ ¬ j ∈ F.G.C) (fun _ => mem_sdiff)
        (fun j => ev_and (ev_get (rd (.comp .fst (.comp .fst (.comp .snd .fst))) 7 p.1.1) (ev_snd j.ok)) (ev_not (ev_corrupt (ev_snd j.ok))))
        (f := fun j => rot (r j) ((ps y.kid j).1 y.i + line F.G.C y.i • modq (ps y.kid j).2.1))
        (fun j => (ev_get (rd (.comp (nth 2) (.comp .fst .fst)) 9 p₂) (ev_snd j.ok)).via ((piece j).keep fun a q =>
          (ev_get (rd (.comp .fst .snd) 3 q.1) (up2 I)).via ((rd (.comp .snd (.comp .snd (.comp .fst .fst))) 7 p.2).via (rd (.comp .fst (.comp .snd .snd)) 5 q.2.1)
            (smul_made.spec lib _ _)) (addFive.spec lib _ _)) (rotFive.spec lib _ _)) (addFive.spec lib)
      have own := (rd (.comp (nth 4) .fst) 11 p₄).via sum (addFive.spec lib _ _)
      have wt := ev_code (code_pair (ev_left S' z) (code_of_sized I)) ((weight_made F.N few).spec lib S y.i)
      have one := (rd (.comp (nth 3) .fst) 9 p₃).via (wt.via own (smul_made.spec lib _ _)) (Steps.Fast.scaleFive.spec lib _ _)
      exact one.via ((ev_total (S := {j ∈ S ∩ F.G.C | y.i < j}) (fun _ => mem_filter) (fun j => ev_and (inS j) (lt j)) mask (addFive.spec lib)).via
        (ev_total (S := {j ∈ S ∩ F.G.C | j < y.i}) (fun _ => mem_filter) (fun j => ev_and (inS j) (gt j)) mask (addFive.spec lib)) (subFive.spec lib _ _)) (addFive.spec lib _ _)
    exact main.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem answerMade : Made 32000 fun c => ForAll F fun Z υ V core w X => ∀ g W n M u (τ : ℕ) y a ct t e d β s z, memory W n M u → Stores X n n M s z → (code a).size ≤ big W →
    (code ct).size ≤ big W → ternary e d →
    Ex lib 0 (JP F.G g) (pair (pair (code (τ, y, a, ct, t, β)) d) (pair u z)) (sv w (((sim X.A core).answer M τ y a ct t e β).run s.1) s.2) (res (2 ^ 16) (Stores X n n M)) c
      ((F.N + 1) * hashFee g (2 ^ 11) + 2 ^ 32 + F.N * (2 * big W) + 12 * big W) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X o g W n M u τ y a ct t e d β s z hM hS ha hc he => ?_, ?_⟩
  · let v := pair (pair (code (τ, y, a, ct, t, β)) d) (pair u z)
    have M' : Ev lib v M (memory W n) (.comp .fst .snd) 3 := rd _ 3 hM
    have S : Ev lib v s (Stores X n n M) (.comp .snd .snd) 3 := rd _ 3 hS
    have Y : Ev lib v y asCode (.comp (nth 1) (.comp .fst .fst)) 7 := rd _ 7 rfl
    have C : Ev lib v ct (sized (big W)) (.comp (nth 3) (.comp .fst .fst)) 11 := rd _ 11 ⟨rfl, hc⟩
    have T : Ev lib v ct.S asCode _ _ := part (code_of_sized C) (nth 3) 7
    have B : Ev lib v β (sized 514) (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) (.comp .fst .fst)) 13 := rd _ 13 ⟨rfl, dig_size _⟩
    have k : (code a.key).size ≤ big W := le_trans (by change _ ≤ (code a.key).size + _ + 1; omega) ha
    have f₁ := fee_mono g (show 524 ≤ 2 ^ 11 by decide); have f₂ := fee_mono g (show 514 + (514 + (8 + 8 + 1) + 1) + 1 + 5 + 300 ≤ 2 ^ 11 by decide)
    have same : Ev lib v (∀ c' ∈ s.1.chal ct, c' = e) (sized 2) _ _ := Ev.caseOption (fun o => ∀ c' ∈ o, c' = e) (ev_get (ev_field 13 S fun _ p => p.chal) C) (ev_true nofun)
      fun x => ((ev_snd x.ok).via (rd (.comp .snd (.comp .fst .fst)) 5 he.1) (sameMade.spec lib _ _)).test (by simp)
    have main : Ex lib 0 (JP F.G g) v (sv w (((sim X.A core).answer M τ y a ct t e β).run s.1) s.2) (res (2 ^ 16) (Stores X n n M)) _ _ :=
      ex_get (ex_test same (fun _ => ex_with (ev_set T) fun d' D => ex_looks (.each fun j => .ite _ (looks_pair o M _ _ _) (.pure _))
        (ex_each (r := vec 5) (hashFee g (2 ^ 11)) (m := 150000) fun j => (ex_if (ev_both_in (rd (.comp .snd .fst) 3 D) (ev_snd j.ok))
          (fun _ => (ex_pair (up2 M') (key_i (up2 Y)) (ev_snd j.ok) (ev_tag (y := Paired.mask y.kid β (min y.i j.a) (max y.i j.a)) 2 (ev_two (key_kid (up2 Y)) (ev_two (up2 B)
            (ev_two (ev_least (key_i (up2 Y)) (ev_snd j.ok)) (ev_most (key_i (up2 Y)) (ev_snd j.ok))))) rfl)).recode fun x => ev_load5 (x := x.a) (ev_id x.ok))
          fun _ => ex_pure (rd (.num 0) 1 (nums_zero _))).mono (fun _ _ => id) (by omega))
        fun vs => ex_looks (.map (.up (o _)) _) (ex_turns (up2 Y)) fun r => ex_get (ex_with
          (((code_pair (up3 Y) (up3 T)).two ((rd (.comp .snd .fst) 3 vs.ok).two ((ev_snd r.ok).two ((up3 (rd (r := ball) (.comp .snd .fst) 3 he.1)).two
            ((ev_get (ev_field 9 (up3 S) fun _ p => p.base) (up3 (rd (.comp .fst (.comp (nth 2) (.comp .fst .fst))) 11 ⟨rfl, k⟩))).two
              (ev_field 11 (up3 S) fun _ p => p.pieces)))))).comp fun _ ⟨_, _, e₀, p₀, _, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, _, _, e₄, p₄, p₅⟩ => by
                rw [e₀, show _ = code (y, ct.S) from p₀, e₁, e₂, e₃, e₄]; exact payMade.spec y ct.S _ _ e _ s.1.pieces _ _ _ _ _ p₁ p₂ p₃ p₄ p₅)
          fun pw pay => ex_either (ev_final (2 * big W) (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 D) (key_i (up4 Y)) fun j =>
              (evMem (h := ev_nth 14 (up2 (up3 M')) fun _ p => p.answered) (h' := ev_two (ev_snd j.ok) (up2 (up3 C)))).le (n := 2 * big W + 100) (by omega))
            (fun _ => ex_pure (ev_some (ev_store5 (((ev_snd pay).via (ev_get (ev_field 18 (up4 S) fun _ p => p.debt) (up4 C)) (addFive.spec lib _ _)).via
              (ev_get (ev_field 17 (up4 S) fun _ p => p.z) (up4 C)) (addFive.spec lib _ _))) (up4 S)))
            fun _ => ex_looks (.up (.unif _)) ((field_made (5 * 256) (by decide)).spec _ _ _ _) fun x => ex_set (S := Stores X n n M) (set_field 18 (up2 (up3 S))
              (ev_update (ev_field 18 (up2 (up3 S)) fun _ p => p.debt) (up2 (up3 C)) (((ev_get (ev_field 18 (up2 (up3 S)) fun _ p => p.debt) (up2 (up3 C))).via
                (rd (.comp .snd .fst) 3 pay) (addFive.spec lib _ _)).via (ev_load5 (ev_snd x.ok)) (subFive.spec lib _ _))) ⟨rfl, rfl⟩ fun _ _ f p => { f with debt := p })
              fun y' p' => ex_pure (ev_some (k := 32001) (rd (.comp .snd .fst) 3 ⟨x.ok, x.ok ▸ share_size _⟩) (ev_snd p')))) (ev_none S))
    exact main.mono (fun _ _ => id) (by rw [Nat.add_mul]; omega)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem tops_24 {x : Vec 6 (ZMod (2 ^ 23))} {w : Val} (h : tops x w) : table (sized 24) x w := fun i => ⟨(h i).1, (h i).1 ▸ size_nat (ZMod.val_lt (x i))⟩
omit hF in
theorem enc_tops {b : ℕ} (hb : b ≤ 13) {x : Vec 6 Fq} {w : Val} (t : table (sized 50) (Short.encNat (2 ^ b) x) w) : tops (upper (full (enc b x))) w := fun i => by
  have e : (enc b x i).val = Short.encNat (2 ^ b) x i := by rw [ShortLived.enc, Short.encNat, asIs, ← pow_succ']; exact ZMod.val_natCast ..
  have l : (enc b x i).val < 2 ^ 23 := (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have e' : code (upper (full (enc b x)) i) = code (Short.encNat (2 ^ b) x i) := by
    rw [← e]; generalize enc b x = y at l ⊢
    exact congrArg num (ZMod.val_cast_of_lt l)
  have s := Small.out (α := ZMod (2 ^ 23)) (upper (full (enc b x)) i)
  exact ⟨(t i).1.trans e'.symm, by rw [(t i).1, ← e']; exact s⟩
omit hF in
theorem lessMade : Made 300 fun c => ∀ E b (x : Cover) (y : Pad b) u w, cov x u → tops (upper (full y)) w → Ev E (pair u w) (x - full y) cov c 2500020 :=
  ⟨_, fun E b x y u w p p' => (ev_cov (rd (x := plain (x - full y)) (.comp .fst .fst) 3 fun i => (congrArg (sized _ · _) (sub_zero (x i).1)).mpr (p.1 i))
    ((rd (.comp .snd .fst) 3 p.2).via (ev_snd p') ((subMod _ wd_top).spec E (upper x) (upper (full y))))).le (by decide), Sized.out.trans (by decide +kernel)⟩
/-- The pad that shows the vector `x`. On (the codes of the key and the token, the number of makers, the turns, `x`). -/
theorem padMade : Made 12000 fun c => ∀ (y : Key F.G) (a : Token F.G) (g : Party F.G → ZMod 512) x u w, table (sized (wd 512)) g u → vec 6 x w →
    Ev lib (pair (code (y, a)) (pair (num #y.D) (pair u w))) (a.sw - full (enc y.row.b (rot (-g y.i) x))) cov c 12000000 := by
  apply Exists.intro
  refine ⟨fun y a g x u w p p' => ?_, ?_⟩
  · let v := pair (code (y, a)) (pair (num #y.D) (pair u w))
    have hD : #y.D ≤ 128 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (few (F := F)))
    have hb : (Rows.entry #y.D).b ≤ 13 := (entry_small _ (entry_mem _)).2.1
    have N : Ev lib v (2 ^ (Rows.entry #y.D).b) (sized 18) _ _ := (evAfter (v := v) (c' := nth 1) (k := 3) (row_made.spec lib _ hD) rfl).comp (c' := .comp .fst .snd) fun _ q => ⟨_, 3, rfl, q.2.1, le_rfl⟩
    have e := (N.via ((ev_minus (ev_get (rd (nth 2) 5 p) (key_i (rd (.comp .fst .fst) 3 rfl)))).via (rd (.comp .snd (.comp .snd .snd)) 5 p') ((rotMod q wd_q).spec lib _ _))
      (Short.encNat_made.spec lib _ _)).as (e' := upper (full (enc y.row.b (rot (-g y.i) x)))) (r' := tops) fun _ => enc_tops hb
    have main : Ev lib v (a.sw - full (enc y.row.b (rot (-g y.i) x))) cov _ _ :=
      (ev_code (part (y := a.sw) (rd (x := a) (.comp .snd .fst) 3 rfl) (nth 2) 5) (covLoad.spec lib _)).via e (lessMade.spec lib _ _ _)
    exact main.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- The point of `H`. On (the code of the request, the number of makers, the matrix, the turns, the pads). -/
theorem pointMade : Made 24000 fun c => ∀ (y : Key F.G) (ct : Request F.G) A (g : Party F.G → ZMod 512) (pads : Party F.G → Cover) a u w, mat A a → table (sized (wd 512)) g u →
    table cov pads w → ct.mu.length = 64 → Ev lib (pair (code ct) (pair (num #y.D) (pair a (pair u w)))) (point A y.row ct g pads) (sized 6660) c (2 ^ 31) := by
  apply Exists.intro
  refine ⟨fun y ct A g pads a u w p p' p'' hm => ?_, ?_⟩
  · let v := pair (code ct) (pair (num #y.D) (pair a (pair u w)))
    have hD : #y.D ≤ 128 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (few (F := F)))
    have C : Ev lib v ct asCode .fst 1 := rd _ 1 rfl
    have sum : Ev lib v (upper (ct.sum - ∑ j ∈ ct.S, rot (g j) (pads j))) tops _ _ := (ev_set (part (y := ct.S) C (nth 3) 7)).keep fun d D => by
      rw [show upper (ct.sum - ∑ j ∈ ct.S, rot (g j) (pads j)) = upper ct.sum - ∑ j ∈ ct.S, rot (g j) (upper (pads j)) by simp only [← upper_rot, ← upper_sum]; rfl]
      exact (cov_top (ev_code (part (y := ct.sum) (ev_left C d) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) 9) (covLoad.spec lib _))).via
        (ev_total (fun _ => Iff.rfl) (fun j => ev_get (rd (.comp .snd .fst) 3 D) (ev_snd j.ok)) (fun j => (ev_get (rd (.comp (nth 3) (.comp .fst .fst)) 11 p') (ev_snd j.ok)).via
          (cov_top (ev_get (rd (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) (.comp .fst .fst)) 11 p'') (ev_snd j.ok))) ((rotMod _ wd_top).spec lib _ _))
          ((addMod _ wd_top).spec lib)) ((subMod _ wd_top).spec lib _ _)
    have main : Ev lib v (point A y.row ct g pads) (sized 6660) _ _ := ((rd (x := ()) (r := fun _ z => z = num #y.D) (nth 1) 3 rfl).two ((rd (nth 2) 5 p).two (sum.two
      (sized_of_code (part (y := ct.mu) C (nth 1) 3) ((bytes_size _).trans_le (by omega : _ ≤ 514)))))).comp fun _ ⟨_, _, e, q, _, _, e', q', _, _, e'', r, r'⟩ => by
        rw [e, q, e', e'']; exact point_made.spec lib F.large _ A _ _ _ _ _ hD q' (tops_24 r) r'
    exact main.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem point_length (A ρ) (ct : Request F.G) (g pads) (h : ct.mu.length = 64) : (point A ρ ct g pads).length = 832 := by
  rw [_root_.Flurry.point, List.length_append, h, Common.Ladder.w1Encode_length]
omit hF in
theorem looks_pads {w : Hosting F V υ} {K} (o : Owns w) (y : Key F.G) (ct) : Looks w K (padsOf y ct)
    (each F.G.N fun j => if j ∈ ct.S ∩ F.G.C then mine' (.pad (y.token j) (ct.L j)) else pure (K.pads ct j)) :=
  .each fun j => .ite _ (.up (o _)) (.get (.pure _))
omit hF in
theorem fixes_read {core : Core F.G V} {w : Hosting F V υ} (h : ∀ y, Fixes w (core.h y) (toH F.G y)) (y) (K : Kept F.G) : Fixes w (readH core.h y K) (readH (toH F.G) y K) := by
  unfold readH; cases K.set y; exacts [h y, .pure _]
/-- On (the codes of the key, the token and the opening, a pad, the state): the opening of a nonce is written. -/
theorem ev_opening {X : Frame υ} {a b : ℕ} {M : Mem F.G} {s} {y : Key F.G} {t : Token F.G} {sd : Seed} {x : Cover} {c₁ c₂ c₃ c₄ c₅ : Code} {m₁ m₂ m₃ m₄ m₅ : ℕ}
    (h₁ : Ev lib v y asCode c₁ m₁) (h₂ : Ev lib v t asCode c₂ m₂) (h₃ : Ev lib v sd (sized 386) c₃ m₃) (h₄ : Ev lib v x cov c₄ m₄) (h₅ : Ev lib v s (Stores X a b M) c₅ m₅) :
    Ev lib v (s.1.write (y.token y.i) sd (t.cm, x), s.2) (Stores X a (b + 1) M) (.comp writeMade.code (.pair (.pair (.pair (.pair (.num 1) (.pair (.comp (nth 2) c₁) (.comp (nth 1) c₁))) c₃)
      (.pair (.comp (nth 1) c₂) (.comp covStore.code c₄))) c₅)) (2 * m₁ + m₂ + m₃ + m₄ + m₅ + 420100) :=
  (((code_pair (code_pair (code_of_sized (ev_tag (y := y.token y.i) 1 (ev_two (key_kid h₁) (key_i h₁)) rfl)) (code_of_sized h₃))
    (code_pair (part (y := t.cm) h₂ (nth 1) 3) (h₄.comp (covStore.spec lib _)))).two h₅).comp fun _ ⟨_, _, e, p, p'⟩ => by
      rw [e, show _ = code _ from p]; exact writeMade.spec F υ X a b M s _ _ _ _ p' (name_lt _ (dig_size _))).le (by omega)
def closed (A : Mat) (K : Kept F.G) (y : Key F.G) (a : Token F.G) (ct : Request F.G) (sd : Seed) (g : Party F.G → ZMod 512) (t : Vec 6 Fq) (pads : Party F.G → Cover) (o : Out)
    (e : Fin 256 → ℤ) (x : Pair) : Kept F.G :=
  let p := a.sw - full (enc y.row.b (rot (-g y.i) (image A x - scale e t - K.early ct)))
  { K.write (y.token y.i) sd (a.cm, p) with set := update K.set (point A y.row ct g (update pads y.i p)) o, z := update K.z ct (modq x.1), chal := update K.chal ct e }
/-- The last step of a last binder. On ((the codes of the key, the token, the request and the opening), (the number of makers, the turns), (the planted image, the pads),
(the answer of `H`, the challenge), the hint, the state). -/
theorem closeMade : Made 52000 fun c => ∀ υ (X : Frame υ) n (M : Mem F.G) s (y : Key F.G) (a : Token F.G) ct (sd : Seed) g (t : Vec 6 Fq) pads (o : Out) e x w₁ w₂ w₃ w₄ w₅ w B,
    table (sized (wd 512)) g w₁ → vec 6 t w₂ → table cov pads w₃ → ball e w₄ → modded x w₅ → Stores X n n M s w → (code ct).size ≤ B → ct.mu.length = 64 →
    Ev lib (pair (pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair (pair w₂ w₃) (pair (code o) w₄))) (pair w₅ w))
      (closed X.A s.1 y a ct sd g t pads o e x, s.2)
      (Stores X (n + 1) (n + 1) M) c (2 ^ 32 + 6 * B) := by
  apply Exists.intro
  refine ⟨fun υ X n M s y a ct sd g t pads o e x w₁ w₂ w₃ w₄ w₅ w B p₁ p₂ p₃ p₄ p₅ hS hc hm => ?_, ?_⟩
  · let v := pair (pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair (pair w₂ w₃) (pair (code o) w₄))) (pair w₅ w)
    let p := a.sw - full (enc y.row.b (rot (-g y.i) (image X.A x - scale e t - s.1.early ct)))
    have S : Ev lib v s (Stores X n n M) (.comp .snd .snd) 3 := rd _ 3 hS
    have Y : Ev lib v y asCode (.comp .fst (.comp .fst (.comp .fst .fst))) 7 := rd _ 7 rfl
    have T : Ev lib v a asCode (.comp (nth 1) (.comp .fst (.comp .fst .fst))) 9 := rd _ 9 rfl
    have C : Ev lib v ct (sized B) (.comp (nth 2) (.comp .fst (.comp .fst .fst))) 11 := rd _ 11 ⟨rfl, hc⟩
    have D : Ev lib v () (fun _ z => z = num #y.D) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 := rd _ 7 rfl
    have G : Ev lib v g (table (sized (wd 512))) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 := rd _ 7 p₁
    have e' : Ev lib v e ball (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := rd _ 7 p₄
    have x' : Ev lib v x modded (.comp .fst .snd) 3 := rd _ 3 p₅
    have img := (((ev_field 0 S fun _ p => p.mat).via x' (imageMod.spec lib _ _)).via (e'.via (rd (.comp .fst (.comp .fst (.comp .snd .fst))) 7 p₂) (Steps.Fast.scaleSix.spec lib _ _))
      ((subMod q wd_q).spec lib _ _)).via (ev_get (ev_field 16 S fun _ p => p.early) C) ((subMod q wd_q).spec lib _ _)
    have P : Ev lib v p cov _ _ := ((code_pair Y T).two (D.two (G.two img))).comp fun _ ⟨_, _, e, q, _, _, e', q', _, _, e'', r, r'⟩ => by
      rw [e, show _ = code (y, a) from q, e', q', e'']; exact padMade.spec y a g _ _ _ r r'
    exact (P.keep fun z pz => by
      have pt := ((code_of_sized (ev_left C z)).two ((ev_left D z).two ((ev_field 0 (ev_left S z) fun _ p => p.mat).two ((ev_left G z).two
        (ev_update (rd (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 p₃) (key_i (ev_left Y z)) (ev_snd pz)))))).comp
        fun _ ⟨_, _, e, q, _, _, e', q', _, _, e'', r, _, _, e''', r', r''⟩ => by
          rw [e, show _ = code ct from q, e', q', e'', e''']; exact pointMade.spec y ct _ g _ _ _ _ r r' r'' hm
      have one := ev_opening (ev_left Y z) (ev_left T z) (rd (.comp (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .fst (.comp .fst .fst)))) 13 ⟨rfl, Small.out sd⟩) (ev_snd pz) (ev_left S z)
      have two := set_point one (code_pair (code_of_sized pt) (rd (x := o) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl)) (point_length _ _ _ _ _ hm)
      have three := set_field (M' := M) (s' := ({ s.1.write (y.token y.i) sd (a.cm, p) with
          set := update s.1.set (point X.A y.row ct g (update pads y.i p)) o, z := update s.1.z ct (modq x.1) }, s.2)) 17 two
        (ev_update (ev_field 17 (ev_left S z) fun _ p => p.z) (ev_left C z) (rd (.comp .fst (.comp .fst (.comp .snd .fst))) 7 p₅.1)) ⟨rfl, rfl⟩ fun _ _ f p => { f with z := p }
      exact set_field (s' := (closed X.A s.1 y a ct sd g t pads o e x, s.2)) 13 three (ev_update (ev_field 13 (ev_left S z) fun _ p => p.chal) (ev_left C z) ((ev_left e' z).tag (r' := maybe ball) (y := some e) 1 fun _ p => ⟨rfl, p⟩))
        ⟨rfl, rfl⟩ fun _ _ f p => { f with chal := p }).le (by simp only [Nat.size_one]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Flurry.Acted
