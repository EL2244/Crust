import Cost.Proof.Flurry.SimReveal
/-! # The simulator's Reveal -/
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
theorem ex_early {J : Port (Bytes ⊕ Own F.G) (Plain F.G)} {w : Hosting F V υ} {K : Kept F.G} {u : υ} {r' : Rep (Option β × Kept F.G × υ)} {i : Slot F.G}
    {f : Vec 6 Fq → Act (Kept F.G) (Over F.G V) β} (h : Ex lib 0 J v (sv w ((up (sample (unif (Vec 6 Fq))) >>= fun x =>
      modify (fun K => { K with off := update K.off i (K.off i + 1) }) >>= fun _ => f x).run K) u) r' c m) :
    Ex lib 0 J v (sv w ((act (putOff i) >>= f).run K) u) r' c m := by
  rw [act_run_bind, up_run, bind_map_left] at h; rw [act_run_bind, act_act_run, putOff, Functor.map_map, bind_map_left]
  simpa only [act_run_bind, modify_run, pure_bind] using h
omit hF in
theorem ev_missing {o : Option α} {r : Rep α} (h : Ev E v o (maybe r) c m) : Ev E v (o = none) (sized 2) (.ite c (.num 0) (.num 1)) (m + 3) :=
  (h.branch (p := ¬ o = none) (fun u e => by
    cases o with
    | none => simp [show u = num 0 from e]
    | some x => simpa using fun z : u = num 0 => by rw [z] at e; exact absurd (num.inj e.1) (by decide))
    (fun hp => ev_false hp) fun hp => ev_true (not_not.1 hp)).le (by simp)
omit hF in
theorem ev_off {X : Frame υ} {a b : ℕ} {M : Mem F.G} {s} {i : Slot F.G} (h : Ev E v s (Stores X a b M) c m) (h' : Ev E v i (sized k) c' m') (l : s.1.off i < 2 ^ 8) :
    Ev E v (s.1.off i) (sized 9) (ap .get (getAt 21 c) c') (m + m' + 2 * k + 50) :=
  (sized_of_code (ev_get (ev_field 21 h fun _ p => p.off.1) h') (size_nat l)).le (by omega)
/-- What Reveal leaves: the state is counted against each history in which the party has bound the request, if it has. -/
def Bound' (X : Frame υ) (n : ℕ) (M : Mem F.G) (ct : Request F.G) (i : Party F.G) : Rep (Option Seed × Kept F.G × υ) := fun r z =>
  sized 400 r.1 z.fst ∧ ∀ m', Grown M m' → (r.1.isSome → m'.Bound ct i) → Stores X (n + 1) (n + 1) m' r.2 z.snd
omit hF in
theorem ev_bound {X : Frame υ} {n a b : ℕ} {M : Mem F.G} {ct i} {r : Option Seed × Kept F.G × υ} (h : Ev E v r (res 400 (Stores X a b M)) c m) (e : a ≤ n + 1 := by first | exact le_rfl | exact Nat.le_succ _)
    (e' : b ≤ n + 1 := by first | exact le_rfl | exact Nat.le_succ _) : Ev E v r (Bound' X n M ct i) c m := h.as fun _ p => ⟨p.1, fun _ g _ => p.2.mono e e' g⟩
omit hF in
theorem ev_bind {W n : ℕ} {M : Mem F.G} {j ct} (h : Ev E v M (memory W n) c m) (h' : Ev E v j (sized 8) c' m') (h'' : Ev E v ct (sized k) c'' m'') :
    Ev E v (M.Bound ct j) (sized 2) (ap .get (.comp (nth 11) c) (.pair c' c'')) (m + m' + m'' + 2 * k + 50) :=
  (sized_of_code (ev_get (f := fun y : Party F.G × Request F.G => M.Bound y.2 y.1) (ev_nth 11 h fun _ p => p.bound) (ev_two h' h'')) (Small.out _)).le (by omega)
def settle (A : Mat) (y : Key F.G) (a : Token F.G) (ct : Request F.G) (sd : Seed) (g : Party F.G → ZMod 512) (t : Vec 6 Fq) (pads : Party F.G → Cover) (o : Out)
    (e : Fin 256 → ℤ) (h : Option Pair) : Act (Kept F.G) (Over F.G V) Seed :=
  modify (fun K => { K with dead := K.dead ∨ h = none }) >>= fun _ => need h >>= fun x => modify (fun K => closed A K y a ct sd g t pads o e x) >>= fun _ => pure sd
theorem settleMade : Made 53000 fun c => ∀ Z υ (V : Z → Type) (w : Hosting F V υ) (X : Frame υ) γ n (M : Mem F.G) s (y : Key F.G) (a : Token F.G) ct (sd : Seed) g (t : Vec 6 Fq) pads
    (o : Out) e h w₁ w₂ w₃ w₄ w₅ z B, table (sized (wd 512)) g w₁ → vec 6 t w₂ → table cov pads w₃ → ball e w₄ → maybe modded h w₅ → Stores X n n M s z → (code ct).size ≤ B →
    ct.mu.length = 64 → Ex lib 0 (JP F.G γ) (pair (pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair (pair w₂ w₃) (pair (code o) w₄))) (pair w₅ z))
      (sv w ((settle X.A y a ct sd g t pads o e h).run s.1) s.2) (Bound' X n M ct y.i) c (2 ^ 32 + 6 * B + 300) := by
  apply Exists.intro
  refine ⟨fun Z υ V w X γ n M s y a ct sd g t pads o e h w₁ w₂ w₃ w₄ w₅ z B p₁ p₂ p₃ p₄ p₅ hS hc hm => ?_, ?_⟩
  · let u := pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair (pair w₂ w₃) (pair (code o) w₄))
    have main : Ex lib 0 (JP F.G γ) (pair u (pair w₅ z)) (sv w ((settle X.A y a ct sd g t pads o e h).run s.1) s.2) (Bound' X n M ct y.i) _ _ :=
      ex_modify (S := Stores X n n M) (kill (rd (.comp .snd .snd) 3 hS) (ev_missing (rd (.comp .fst .snd) 3 p₅)) rfl) fun y₁ q₁ =>
        ex_need (rd (.comp .fst (.comp .snd .fst)) 5 p₅) (ev_bound (ev_none (ev_snd q₁))) fun x => ex_modify (S := Stores X (n + 1) (n + 1) M)
          (evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) (.pair .snd (.comp .snd .fst))) (k := 11)
            (closeMade.spec υ X n M _ y a ct sd g t pads o e x.a _ _ _ _ _ _ B p₁ p₂ p₃ p₄ x.ok q₁ hc hm) rfl)
          fun y₂ q₂ => ex_pure (ev_bound (ev_some (up3 (rd (x := sd) (r := sized 386) (.comp (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .fst .fst))) 11 ⟨rfl, Small.out sd⟩)) (ev_snd q₂)))
    exact main.mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
def closing (A : Mat) (core : Core F.G V) (M : Mem F.G) (y : Key F.G) (a : Token F.G) (ct : Request F.G) (sd : Seed) (g : Party F.G → ZMod 512) : Act (Kept F.G) (Over F.G V) Seed :=
  test (∀ j, (j, ct) ∉ M.answered) >>= fun _ => get >>= fun K => need (K.plant y.kid) >>= fun p => padsOf y ct >>= fun pads => up (sample (unif Out)) >>= fun out =>
    get >>= fun K => up (readH core.h (take 48 out) K) >>= fun o => act (core.last p.1 (ct, #y.D) (F.G.clip (sampleInBall o))) >>= fun h =>
    settle A y a ct sd g p.2 pads out (F.G.clip (sampleInBall o)) h
omit hF in
theorem takeHead : Made 100 fun c => ∀ E (o : Out) w, sized 2050 o w → Ev E w (take 48 o) (sized 386) c 20000 :=
  ⟨_, fun E o w p => have : Has _ o w := ⟨p⟩; (inferInstance : Ev E w (take 48 o) _ _ _).mono (fun _ q => ⟨q.1, q.1 ▸ by
    rw [bytes_size, take, List.length_take, List.length_ofFn]; rfl⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On ((the codes of the key, the token, the request and the opening), (the number of makers, the turns), the set of signers, the public states, the state). -/
theorem closingMade (cl : Code) : Made (cl.size + 75000) fun c => ForAll F fun Z υ V core w X => ∀ ck φ, Cored core w X ck cl φ →
    ∀ γ W n M u y a ct sd g s t w₁ w₂, memory W n M u → Stores X n n M s t → (code ct).size ≤ big W → ct.mu.length = 64 → ¬ M.Bound ct y.i → table (sized (wd 512)) g w₁ →
    table (sized 2) (fun j => j ∈ ct.S) w₂ →
    Ex lib 0 (JP F.G γ) (pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair w₂ (pair u t))) (sv w ((closing X.A core M y a ct sd g).run s.1) s.2) (Bound' X n M ct y.i) c
      (φ + (F.N + 1) * hashFee γ (2 * big W) + 2 ^ 32 + 2 ^ 28 + F.N * (4 * big W) + 14 * big W) := by
  have : Sized cl cl.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Z υ V core w X ow ck φ C γ W n M u y a ct sd g s t w₁ w₂ hM hS hc hm nb hg hs => ?_, ?_⟩
  · let v := pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair w₂ (pair u t))
    have M' : Ev lib v M (memory W n) (.comp .fst (.comp .snd .snd)) 5 := rd _ 5 hM
    have S : Ev lib v s (Stores X n n M) (.comp .snd (.comp .snd .snd)) 5 := rd _ 5 hS
    have Y : Ev lib v y asCode (.comp .fst (.comp .fst .fst)) 5 := rd _ 5 rfl
    have Q : Ev lib v ct (sized (big W)) (.comp (nth 2) (.comp .fst .fst)) 9 := rd _ 9 ⟨rfl, hc⟩
    have hD : #y.D ≤ 128 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (few (F := F)))
    have lt := (hS.fields.off.2.lt nb #y.D).trans (few (F := F))
    have f₂ := fee_mono γ (show 514 + 8 + 1 + 5 + 514 + 1 + 5 ≤ 2 * big W by simp only [big]; omega)
    have f₃ : toll γ (386 + 2) + 15000 ≤ hashFee γ (2 * big W) := by have := toll_mono γ (show 386 + 2 ≤ 2 * big W + 2 ^ 10 by omega); unfold hashFee; omega
    have ans := ev_all (E := lib) (v := v) (p := fun j => (j, ct) ∉ M.answered) (2 * big W) (m := 100) fun j => (ev_not (evMem (h := ev_nth 14 (ev_left M' _) fun _ p => p.answered)
      (h' := ev_two (ev_snd j.ok) (ev_left Q _)))).le (n := 2 * big W + 100) (by clear f₂ f₃; omega)
    have pads' (pw dl : Val) (L : table (sized 514) ct.L dl) : Ex lib 0 (JP F.G γ) (pair (pair v pw) dl)
        (each F.G.N fun j => if j ∈ ct.S ∩ F.G.C then mine' (.pad (y.token j) (ct.L j)) else pure (s.1.pads ct j)) (table cov) _ _ :=
      ex_each (r := cov) (hashFee γ (2 * big W) + 2 * big W) (m := 312000) fun j => Ex.mono (ex_if (ev_both_in (up3 (rd (.comp .fst .snd) 3 hs)) (ev_snd j.ok))
        (fun _ => (ex_own (g := γ) (z := .pad (y.token j.a) (ct.L j.a)) (ev_tag 2 (ev_two (ev_tag (y := y.token j.a) 1 (ev_two (key_kid (up3 Y)) (ev_snd j.ok)) rfl)
          (ev_get (rd (.comp .snd .fst) 3 L) (ev_snd j.ok))) rfl)).recode fun z => ev_code (x := (z.a : Cover)) (ev_id z.ok) (covLoad.spec lib _))
        fun _ => ex_pure (ev_get (f := fun y : Request F.G × Party F.G => s.1.pads y.1 y.2) (ev_field 15 (up3 S) fun _ p => p.pads) (ev_two (up3 Q) (ev_snd j.ok)))) (fun _ _ => id) (by clear f₃ ans; omega)
    have main : Ex lib 0 (JP F.G γ) v (sv w ((closing X.A core M y a ct sd g).run s.1) s.2) (Bound' X n M ct y.i) _ _ :=
      ex_test ans
        (fun _ => ex_get (ex_need (ev_get (ev_field 14 S fun _ p => p.plant) (key_kid Y)) (ev_bound (ev_none S)) fun p =>
          ex_with (ev_row (k := 514) (part (y := ct.L) (code_of_sized (ev_left Q _)) (nth 4) 9)) fun dl L => ex_looks (looks_pads ow y ct) (pads' _ dl L)
          fun pads => ex_looks (.up (.unif _)) ((bytes_fixed 256).spec lib 0 _ _ _ _) fun out => ex_get (ex_looks (.up (fixes_read C.h _ _))
            (Ex.from (n' := toll γ (386 + 2) + 15000) (((ev_snd out.ok).comp (takeHead.spec lib _)).two (up4 S)) fun _ ⟨_, _, e, p, p'⟩ => by
              have l : (code (take 48 out.a)).size = 386 := by rw [bytes_size, take, List.length_take, List.length_ofFn]; rfl
              rw [e, p.1]; exact (tableH_ex (g := γ) p'.tabled _).mono (fun _ _ => id) (by rw [l, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _))
          fun o => ex_with ((ev_snd o.ok).comp fun _ => weighed_made.spec lib F.G o.a _ rfl) fun cw cl' => ex_act
            (((C.last γ n M p.a.1 ct _ _ _ s _ (big W) (p.ok.1.1 ▸ p.ok.1.2) hc hD cl'.2.1 lt hS).after (c' := .pair (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))
              (.pair (.comp (.comp (nth 2) (.comp .fst .fst)) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))
              (.pair (.comp (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) (.comp .fst (.comp .snd .snd)))))
              (.comp (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))) (k := 77) (by rw [← p.ok.1.1]; rfl)))
          fun h => (settleMade.spec _ _ _ w X γ n M h.a.2 y a ct sd g p.a.2 pads.a out.a _ h.a.1 _ _ _ _ _ _ (big W) hg p.ok.2 pads.ok cl'.2.1.1 h.ok.1 h.ok.2 hc hm).after
            (c' := .pair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))))
              (.pair (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))) (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))
                (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) (.comp .fst (.comp .snd (.comp .snd .fst)))))) (.pair (.comp .fst .snd) (.comp .snd .snd))) (k := 65)
            (by rw [← out.ok.1]; rfl)))) (ev_bound (ev_none S))
    refine main.mono (fun _ _ => id) ?_
    clear main pads' ans f₂
    generalize toll γ (386 + 2) = x at f₃ ⊢; generalize hashFee γ (2 * big W) = H at f₃ ⊢; clear Q hc; generalize big W = B
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm F.N, sizes]; omega
  · exact Sized.out.trans (by simp only [sizes]; omega)
omit hF in
theorem ev_early {X : Frame υ} {n : ℕ} {M M₁ : Mem F.G} {ct i D} {K : Kept F.G} {r : Option Seed × Kept F.G × υ} (h : Ev E v r (res 400 (Stores X n (n + 1) M₁)) c m)
    (o : M₁.opened = M.opened) (l : Counted' M K) (nb : ¬ M.Bound ct i) (e : r.2.1.off = update K.off (ct, D) (K.off (ct, D) + 1)) (s : r.1.isSome) : Ev E v r (Bound' X n M ct i) c m :=
  h.as fun _ p => ⟨p.1, fun m' gr b => (p.2.mono (Nat.le_succ n) le_rfl (grown_refl _)).rebase (p.2.fields.count.2.trans (o ▸ gr.1.length_le)) (l.early gr.2 nb (b s) e)⟩
def opening (core : Core F.G V) (y : Key F.G) (a : Token F.G) (ct : Request F.G) (sd : Seed) (g : Party F.G → ZMod 512) : Act (Kept F.G) (Over F.G V) Seed :=
  act (core.early (ct, #y.D)) >>= fun w => modify (fun K => { K.write (y.token y.i) sd (a.cm, a.sw - full (enc y.row.b (rot (-g y.i) w))) with
    pads := update K.pads ct (update (K.pads ct) y.i (a.sw - full (enc y.row.b (rot (-g y.i) w)))), early := update K.early ct (K.early ct + w) }) >>= fun _ => pure sd
theorem openingMade : Made 20000 fun c => ForAll F fun Z υ V core w X => core.early = putOff →
    ∀ γ n M u y a ct sd g s t w₁ w₂ B, Stores X n n M s t → (code ct).size ≤ B → ¬ M.Bound ct y.i → table (sized (wd 512)) g w₁ →
    Ex lib 0 (JP F.G γ) (pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair w₂ (pair u t))) (sv w ((opening core y a ct sd g).run s.1) s.2) (Bound' X n M ct y.i) c
      (2 ^ 25 + 16 * B) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X ow C γ n M u y a ct sd g s t w₁ w₂ B hS hc nb hg => ?_, ?_⟩
  · let v := pair (pair (code (y, a, ct, sd)) (pair (num #y.D) w₁)) (pair w₂ (pair u t))
    let M₁ : Mem F.G := { M with revealed := (y.i, y.vouch [], [], ct) :: M.revealed }
    let K₁ : Kept F.G := { s.1 with off := update s.1.off (ct, #y.D) (s.1.off (ct, #y.D) + 1) }
    have S : Ev lib v s (Stores X n n M) (.comp .snd (.comp .snd .snd)) 5 := rd _ 5 hS
    have Y : Ev lib v y asCode (.comp .fst (.comp .fst .fst)) 5 := rd _ 5 rfl
    have T : Ev lib v a asCode (.comp (nth 1) (.comp .fst .fst)) 7 := rd _ 7 rfl
    have Q : Ev lib v ct (sized B) (.comp (nth 2) (.comp .fst .fst)) 9 := rd _ 9 ⟨rfl, hc⟩
    have D : Ev lib v sd (sized 386) (.comp (.comp .snd (.comp .snd .snd)) (.comp .fst .fst)) 9 := rd _ 9 ⟨rfl, Small.out sd⟩
    have hD : #y.D ≤ 128 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (few (F := F)))
    have I := ev_two Q (rd (E := lib) (v := v) (x := #y.D) (r := sized 9) (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, size_nat (k := 8) (by omega)⟩)
    have lt := (hS.fields.off.2.lt nb #y.D).trans (few (F := F))
    have one : Ev lib v (K₁, s.2) (Stores X n n M₁) _ _ := set_field 21 S (ev_update (ev_field 21 S fun _ p => p.off.1) I
      (code_of_sized ((ev_off S I (by omega)).nat .add (z := s.1.off (ct, #y.D) + 1) (d := 10) (k := 11)
        (Range.ev_num 1 1 (by decide)) fun p p' => ⟨rfl, Nat.lt_succ_of_le (Nat.size_le.2 (by omega)), by simp only [Op.run, Val.nat]; omega⟩))) ⟨rfl, rfl⟩
      fun _ _ f p => { f with off := ⟨p, f.off.2.early (List.suffix_cons _ _) nb ⟨_, _, List.mem_cons_self⟩ rfl⟩ }
    have two (x : Vec 6 Fq) (xw y₁ pw : Val) (hx : vec 6 x xw) (p₁ : Stores X n n M₁ (K₁, s.2) y₁) (pd : cov (a.sw - full (enc y.row.b (rot (-g y.i) x))) pw) :
        Ev lib (pair (pair (pair v xw) y₁) pw) ({ K₁.write (y.token y.i) sd (a.cm, a.sw - full (enc y.row.b (rot (-g y.i) x))) with
          pads := update K₁.pads ct (update (K₁.pads ct) y.i (a.sw - full (enc y.row.b (rot (-g y.i) x)))), early := update K₁.early ct (K₁.early ct + x) }, s.2)
          (Stores X n (n + 1) M₁) _ _ :=
      have S₁ := rd (E := lib) (v := pair (pair (pair v xw) y₁) pw) (.comp .snd .fst) 3 p₁
      set_field 15 (set_field (M' := M₁) (s' := ({ K₁.write (y.token y.i) sd (a.cm, a.sw - full (enc y.row.b (rot (-g y.i) x))) with early := update K₁.early ct (K₁.early ct + x) }, s.2)) 16
        (ev_opening (up3 Y) (up3 T) (up3 D) (ev_snd pd) S₁) (ev_update (ev_field 16 S₁ fun _ p => p.early) (up3 Q) ((ev_get (ev_field 16 S₁ fun _ p => p.early) (up3 Q)).via
          (rd (.comp .snd (.comp .fst .fst)) 5 hx) ((addMod q wd_q).spec lib _ _))) ⟨rfl, rfl⟩ fun _ _ f p => { f with early := p })
        (ev_update (ev_field 15 S₁ fun _ p => p.pads) (ev_two (up3 Q) (key_i (up3 Y))) (ev_snd pd)) ⟨rfl, rfl⟩
        fun _ _ f p => { f with pads := (congrArg (table _ · _) (update_two K₁.pads ct y.i _)).mpr p }
    rw [opening, C]
    have main : Ex lib 0 (JP F.G γ) v (sv w ((act (putOff (ct, #y.D)) >>= fun w => modify (fun K => { K.write (y.token y.i) sd (a.cm, a.sw - full (enc y.row.b (rot (-g y.i) w))) with
        pads := update K.pads ct (update (K.pads ct) y.i (a.sw - full (enc y.row.b (rot (-g y.i) w)))), early := update K.early ct (K.early ct + w) }) >>= fun _ => pure sd).run s.1) s.2)
        (Bound' X n M ct y.i) _ _ := ex_early (ex_looks (.up (.unif _)) (((field_made (6 * 256) le_rfl).spec _ _ _ _).recode fun z =>
        ev_code (ev_id z.ok) ((loadNums (6 * 256) 1536 le_rfl (by decide)).spec lib _)) fun x => ex_modify (S := Stores X n n M₁) (ev_left one _) fun y₁ p₁ =>
      ex_with (evAfter (c' := .pair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst .fst)))))
          (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .snd .fst)))) (k := 45)
          (padMade.spec y a g x.a _ _ hg x.ok) rfl) fun pw pd => ex_modify (S := Stores X n (n + 1) M₁) (two x.a _ y₁ pw x.ok p₁ pd) fun y₂ p₂ =>
      ex_pure (ev_early (M := M) (M₁ := M₁) (D := #y.D) (ev_some (up4 D) (rd .snd 1 p₂)) rfl hS.fields.off.2 nb (by rfl) rfl))
    refine main.mono (fun _ _ => id) ?_
    clear main one two; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_spins {g B : ℕ} {ct : Request F.G} (h : Ev lib v ct (sized B) c m) : Ex lib 0 (JP F.G g) v (byPlace ct.S <$> mine' (.g (.spin ct.kid ct.mu ct.salt ct.S ct.L)))
    (table (sized (wd 512))) (.comp (spinMade (F := F)).code c) (m + (hashFee g (B + 10) + 2300200) + 1) :=
  Ex.from h fun _ p => by rw [p.1]; exact spinMade.spec g ct B (p.1 ▸ p.2)
theorem revealMade (cl : Code) : Made (cl.size + 110000) fun c => ForAll F fun Z υ V core w X => ∀ ck φ, Cored core w X ck cl φ →
    ∀ g W n M u (τ : ℕ) y a ct s t, memory W n M u → Stores X n n M s t → (code ct).size ≤ big W → ct.mu.length = 64 →
    Ex lib 0 (JP F.G g) (pair (code (τ, y, a, ct)) (pair u t)) (sv w ((test (¬ M.Bound ct y.i) >>= fun _ => (sim X.A core).reveal M τ y a ct).run s.1) s.2) (Bound' X n M ct y.i) c
      (φ + (F.N + 2) * hashFee g (2 * big W) + 2 ^ 33 + F.N * (6 * big W) + 40 * big W) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X ow ck φ C g W n M u τ y a ct s t hM hS hc hm => ?_, ?_⟩
  · let v := pair (code (τ, y, a, ct)) (pair u t)
    have M' : Ev lib v M (memory W n) (.comp .fst .snd) 3 := rd _ 3 hM
    have Y : Ev lib v y asCode (.comp (nth 1) .fst) 5 := rd _ 5 rfl
    have Q : Ev lib v ct (sized (big W)) (.comp (.comp .snd (.comp .snd .snd)) .fst) 7 := rd _ 7 ⟨rfl, hc⟩
    have f₁ := fee_mono g (show big W + 10 ≤ 2 * big W by simp only [big]; omega)
    have e : (sim X.A core).reveal M τ y a ct = up (sample (unif Seed)) >>= fun sd => spinsOf ct >>= fun g =>
      if Final ct.S y.i (M.Bound ct) then closing X.A core M y a ct sd g else opening core y a ct sd g := rfl
    rw [e]
    let put : Code := .pair (.pair (.pair (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (.pair (.comp (nth 2) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))
      (.pair (.comp (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (.comp .snd (.comp .fst (.comp .fst .fst))))))
      (.pair (.comp .snd .fst) (.comp .snd (.comp .fst .fst)))) (.pair .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))
    have main : Ex lib 0 (JP F.G g) v (sv w ((test (¬ M.Bound ct y.i) >>= fun _ => up (sample (unif Seed)) >>= fun sd => spinsOf ct >>= fun g =>
        if Final ct.S y.i (M.Bound ct) then closing X.A core M y a ct sd g else opening core y a ct sd g).run s.1) s.2) (Bound' X n M ct y.i) _ _ :=
      ex_test (ev_not (ev_bind M' (key_i Y) Q)) (fun nb => ex_looks (.up (.unif _)) (Nilas.Core.seed_ex v) fun sd =>
      ex_looks (.map (.up (ow _)) _) (ex_spins (ev_left Q _)) fun gs => ex_with (ev_count (key_D (up2 Y))) fun dn D =>
        ex_with (ev_set (part (y := ct.S) (code_of_sized (up3 Q)) (nth 3) 7)) fun ds DS => ex_either
          (ev_final (2 * big W) (ev_snd DS) (key_i (up4 Y)) fun j => (ev_bind (up2 (up3 M')) (ev_snd j.ok) (up2 (up3 Q))).le (n := 2 * big W + 100) (by omega))
          (fun _ => ((closingMade cl).spec _ _ _ core w X ow ck φ C g W n M u y a ct sd.a gs.a s t _ _ hM hS hc hm nb gs.ok DS).after (c' := put) (k := 75) (by rw [sd.ok.1, D.1]; rfl))
          fun _ => (openingMade.spec _ _ _ core w X ow C.early g n M u y a ct sd.a gs.a s t _ ds (big W) hS hc nb gs.ok).after (c' := put) (k := 75) (by rw [sd.ok.1, D.1]; rfl))
      (ev_bound (ev_none (rd (.comp .snd .snd) 3 hS)))
    exact main.mono (fun _ _ => id) (by clear main; simp only [Nat.add_mul, Nat.mul_left_comm F.N]; omega)
  · exact Sized.out.trans (by simp only [sizes]; omega)
end Cost.Flurry.Acted
