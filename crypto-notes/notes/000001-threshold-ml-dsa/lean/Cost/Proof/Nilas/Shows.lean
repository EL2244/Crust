import Cost.Proof.Nilas.Desk
import Cost.Proof.Nilas.Open
/-! # Showing openings, and the pads of the other parties -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas.Core
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_fst ev_at ev_both ev_up image_wide enc_made)
variable {α β : Type} {P : Params} {L U ℓ k m m' n b g γ : ℕ} {E : Library} {v w t₀ : Val} {c c' : Code} {a : Rho × Mat} {d : Desk P (stock L)}

theorem sized_pair [Data α] [Data β] {x : α} {y : β} {j : ℕ} (h : Ev E v x (sized b) c m) (h' : Ev E v y (sized j) c' m') :
    Ev E v (x, y) (sized (b + j + 1)) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => by
    subst e; exact ⟨by rw [p.1, p'.1]; rfl, Nat.succ_le_succ (Nat.add_le_add p.2 p'.2)⟩
theorem ev_in {r : Rep α} {x : α} {u : Val} (c : Code) (j : ℕ) (e : run E c v = pure (u, j)) (h : r x u) : Ev E v x r c j := ⟨_, _, e, h, le_rfl⟩
theorem wide_pad [Ok P] : wd (2 ^ P.b) ≤ 25 := (wd_pad (Ok.b (P := P)).2).trans (by decide)
theorem seed_ex {Q : Type} {R : Q → Type} {J : Port Q R} (v : Val) : Ex lib 0 J v (sample (unif Seed)) (sized 386) (bytes_fixed 48).code 2100 :=
  ((bytes_fixed 48).spec lib 0 Q R J v).mono (fun _ _ => id) (by decide +kernel)
instance : Sized (bytes_fixed 48).code 470 := ⟨Sized.out.trans (by decide +kernel)⟩
/-- The rounded image of a nonce. On (the matrix, the code of the nonce). -/
theorem rounded_made (P : Params) [Ok P] : Made 6300 fun c => ∀ E (A : Mat) (y : Pair) u, mat A u → Little 24 y →
    Ev E (pair u (code y)) (ShortLived.enc P.b (image A y)) (pad P.b) c 317000000 :=
  ⟨_, fun E A y u p h => (((((ev_fst p).via (evAfter (c' := .snd) (k := 1) (loadPair.spec E 24 y h) rfl) ((image_wide 24).spec E A y)).store (N := 6 * 256)).comp
    fun _ e => e ▸ (enc_made (Ok.b (P := P)).2).spec E _).comp fun _ e => e.1 ▸ loadPad.spec E _ _).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-- On (the desk, the number of the run, the run, the image). -/
theorem showShare_made : Made 2000 fun c => ∀ (P : Params) [Ok P] L g γ U a t₀ n (d : Desk P (stock L)) ℓ r t b u₁ u₂ u₃ u₄, ℓ < U → deskAt U a t₀ n d u₁ →
    sized b ℓ u₂ → party r u₃ → vec 6 t u₄ → Ex lib 0 (LP P L g γ) (pair u₁ (pair u₂ (pair u₃ u₄))) (showShare P (stock L) ℓ r t d)
      (both (sized 386) (deskAt U a t₀ (n + 1))) c (4 * b + 2700000) :=
  ⟨_, fun P _ L g γ U a t₀ n d ℓ r t b u₁ u₂ u₃ u₄ hl p₁ p₂ p₃ p₄ => (ex_then (seed_ex _) fun z => by
    let v := pair (pair u₁ (pair u₂ (pair u₃ u₄))) z.w
    have hd := ev_in (E := lib) (v := v) (.comp .fst .fst) 3 rfl p₁
    have hi := ev_in (E := lib) (v := v) (.comp .fst (.comp .snd .fst)) 5 rfl p₂
    have hr := ev_in (E := lib) (v := v) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl p₃
    have ht := ev_in (E := lib) (v := v) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 rfl p₄
    have ho := ev_snd (E := lib) (v := pair u₁ (pair u₂ (pair u₃ u₄))) z.ok
    have x := ((ev_at (get_body hd) hi).via ht ((subMod q wd_q).spec lib _ _)).store (N := 6 * 256)
    exact ex_pure (ev_both ho (write_share (y := (r.h, r.i, z.a)) (p₃.2.2.i.2.trans_lt (by decide))
      (put_run hl hd hi (hr.via ho fun u _ p e => e.1 ▸ setOp.spec lib P L r z.a u p))
      (code_pair (code_of_sized (field_h hr)) (code_pair (code_of_sized (field_i hr)) (code_of_sized ho)))
      (code_pair (code_of_sized (field_cm hr)) x)))).mono (fun _ _ => id) (by norm_num [wd_eq, size_log]; omega), Sized.out.trans (by decide +kernel)⟩
/-- On ((the desk, the number of the run, the run), (the key id, the number of the nonce, the nonce, its rounded image)). -/
theorem showNonce_made (P : Params) [Ok P] : Made 1500 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ r kid k e t b u₁ u₂ u₃ u₄ u₅, ℓ < U →
    r.nonces k = some e → deskAt U a t₀ n d u₁ → sized b ℓ u₂ → party r u₃ → sized b k u₄ → pad P.b t u₅ →
    Ex lib 0 (LP P L g γ) (pair (pair u₁ (pair u₂ u₃)) (pair (code kid) (pair u₄ (pair (code e) u₅)))) (showNonce P (stock L) ℓ r kid k e t d)
      (both (sized 386) (deskAt U a t₀ (n + 1))) c (8 * b + 2700000) :=
  ⟨_, fun L g γ U a t₀ n d ℓ r kid k e t b u₁ u₂ u₃ u₄ u₅ hl he p₁ p₂ p₃ p₄ p₅ => (ex_then (seed_ex _) fun z => by
    let v := pair (pair (pair u₁ (pair u₂ u₃)) (pair (code kid) (pair u₄ (pair (code e) u₅)))) z.w
    have hd := ev_in (E := lib) (v := v) (.comp .fst (.comp .fst .fst)) 5 rfl p₁
    have hi := ev_in (E := lib) (v := v) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl p₂
    have hr := ev_in (E := lib) (v := v) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 rfl p₃
    have hk := ev_in (E := lib) (v := v) (r := asCode) (x := kid) (.comp .fst (.comp .snd .fst)) 5 rfl rfl
    have hn := ev_in (E := lib) (v := v) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl p₄
    have hy := ev_in (E := lib) (v := v) (r := asCode) (x := (e.y, e.op, e.cm, e.bound)) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 rfl rfl
    have ht := ev_in (E := lib) (v := v) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 rfl p₅
    have ho := ev_snd (E := lib) (v := pair (pair u₁ (pair u₂ u₃)) (pair (code kid) (pair u₄ (pair (code e) u₅)))) z.ok
    have x := ((ev_at (get_bodies hd) (sized_pair hi hn)).via ht ((subMod (2 ^ P.b) wide_pad).spec lib _ _)).store (N := 6 * 256)
    have y : Ev lib v ({ e with op := z.a } : Nonce P.b) asCode _ _ :=
      (code_pair (code_fst hy) (code_pair (code_of_sized ho) (code_snd (code_snd hy)))).as fun _ => id
    exact ex_pure (ev_both ho (write_nonce (y := (kid, r.i, z.a)) (p₃.2.2.i.2.trans_lt (by decide))
      (put_run hl hd hi (set_nonce he hr hn y)) (code_pair hk (code_pair (code_of_sized (field_i hr)) (code_of_sized ho)))
      (code_pair (code_fst (code_snd (code_snd hy))) x)))).mono (fun _ _ => id) (by norm_num [wd_eq, size_log]; omega), Sized.out.trans (by decide +kernel)⟩

/-! ## The pads of the other parties -/
theorem sum_fold {Q S : Type} {R : Q → Type} [AddCommMonoid S] (F : α × ℕ → Prog Q R S) : ∀ (l : List α) (i : ℕ) (s : S),
    ((l.zipIdx i).mapM F >>= fun x => pure (s + x.sum)) = Prod.snd <$> l.foldlM (fun (y : ℕ × S) x => (fun p => (y.1 + 1, y.2 + p)) <$> F (x, y.1)) (i, s)
  | [], i, s => by simp
  | x :: l, i, s => by
    simp only [List.zipIdx_cons, List.mapM_cons, List.foldlM_cons, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, List.sum_cons, bind_map_left]
    rw [_root_.map_bind]
    refine congrArg (F (x, i) >>= ·) (funext fun p => ?_)
    rw [← sum_fold F l (i + 1) (s + p)]; simp only [add_assoc]
abbrev ring (k : ℕ) : Rep (Vec 6 (ZMod k)) := table (sized (wd k))
theorem loadMod : Made 150 fun c => ∀ E k [NeZero k] (x : Vec 6 (ZMod k)), Ev E (code x) x (ring k) c 160000 :=
  ⟨_, fun E k _ x => ((ev_id (listed_code (r := sized (wd k)) (fun y => ⟨rfl, Small.out y⟩) x)).load fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_turn {f : Fin 128 → ZMod 512} {j : ℕ} (h : Ev E v f (table (sized (wd 512))) c m) (h' : Ev E v j (sized 9) c' m') :
    Ev E v (turn f j) (sized (wd 512)) (ap .get c (ap .low c' (.num 7))) (m + m' + 60) :=
  (ev_at h ((h'.low (ev_num 7 4)).fin (i := Fin.ofNat 128 j) rfl)).le (by omega)
def others {k : ℕ} (look : Dig × ℕ × Dig → Option (Vec 6 (ZMod k))) (ask : ℕ → Dig → Lower P L (Vec 6 (ZMod k))) (h : Dig) (S : List ℕ) (ds : List Dig)
    (f : Fin 128 → ZMod 512) (place : ℕ) : Lower P L (Vec 6 (ZMod k)) := do
  let pads ← ((S.zip ds).zipIdx).mapM fun x => if x.2 = place then pure 0 else (rot (turn f x.2) ·) <$> (look (h, x.1)).elim (ask x.1.1 x.1.2) pure
  pure pads.sum
/-- On ((the kept pads, the label), (the places, the digests), (the rotations, the place)). -/
theorem others_made (k : ℕ) [NeZero k] (hk : wd k ≤ 25) (tag : ℕ) (ht : tag < 16) : Made 2000 fun c => ∀ (P : Params) L g γ look ask h S ds f place u₁ u₂ u₃ u₄ u₅,
    (∀ i dg, let u := pair (num tag) (code (h, i, dg)); Ex lib 0 (LP P L g γ) u (ask i dg) asCode askPriv (toll g u.size + u.size + 8)) →
    table (maybe (ring k)) look u₁ → many (sized 9) 128 S u₂ → many (sized 514) 128 ds u₃ → table (sized (wd 512)) f u₄ → sized 9 place u₅ →
    Ex lib 0 (LP P L g γ) (pair (pair u₁ (code h)) (pair (pair u₂ u₃) (pair u₄ u₅))) (others look ask h S ds f place) (ring k) c
      (128 * toll g (2 ^ 11) + 720000000) := by
  have st : tag.size ≤ 4 := Nat.size_le.2 ht
  have : Sized (.num tag) 5 := ⟨Nat.succ_le_succ st⟩
  apply Exists.intro
  refine ⟨fun P L g γ look ask h S ds f place u₁ u₂ u₃ u₄ u₅ ha p₁ p₂ p₃ p₄ p₅ => ?_, ?_⟩
  · let v := pair (pair u₁ (code h)) (pair (pair u₂ u₃) (pair u₄ u₅))
    have hS := ev_in (E := lib) (v := v) (.comp .fst (.comp .fst .snd)) 5 rfl p₂
    have hD := ev_in (E := lib) (v := v) (.comp .snd (.comp .fst .snd)) 5 rfl p₃
    have hz : Ev lib v (S.zip ds) (many (both (sized 9) (sized 514)) 128) _ _ := inferInstance
    have e := sum_fold (fun x : (ℕ × Dig) × ℕ => if x.2 = place then (pure 0 : Lower P L _) else
      (rot (turn f x.2) ·) <$> (look (h, x.1)).elim (ask x.1.1 x.1.2) pure) (S.zip ds) 0 0
    simp only [zero_add] at e
    unfold others
    rw [e]
    have fold := Ex.fold (E := lib) (δ := 0) (J := LP P L g γ) (fun i (y : ℕ × Vec 6 (ZMod k)) w => (w.fst = num y.1 ∧ y.1 + i ≤ 128) ∧ ring k y.2 w.snd) hz
      (b := (0, 0)) (f := fun y x => (fun p => (y.1 + 1, y.2 + p)) <$> if y.1 = place then pure 0 else
        (rot (turn f y.1) ·) <$> (look (h, x)).elim (ask x.1 x.2) pure)
      (((ev_num 0 1).two (zeroMod k)).as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨⟨p.1, by simpa using hz.long⟩, p'⟩)
      (n'' := toll g (2 ^ 11) + 5600000) fun i _ y z => by
        let v' := pair (pair v y.w) z.w
        have s9 : sized 9 y.a.1 y.w.fst := ⟨y.ok.1.1, y.ok.1.1 ▸ size_nat (k := 8) (by have := y.ok.1.2; omega)⟩
        have hj := ev_in (E := lib) (v := v') (.comp .fst (.comp .snd .fst)) 5 rfl s9
        have hp := ev_in (E := lib) (v := v') (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl p₅
        have hf := ev_in (E := lib) (v := v') (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl p₄
        have hl := ev_in (E := lib) (v := v') (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl p₁
        have hh := ev_in (E := lib) (v := v') (r := sized 514) (x := h) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl ⟨rfl, dig_size h⟩
        have hx := sized_pair hh (sized_pair (ev_in (E := lib) (v := v') (.comp .fst .snd) 3 rfl z.ok.1) (ev_in (E := lib) (v := v') (.comp .snd .snd) 3 rfl z.ok.2))
        have asked : Ex lib 0 (LP P L g γ) v' (ask z.a.1 z.a.2) (ring k) _ _ :=
          (Ex.from (n' := toll g (2 ^ 11) + 1100) (hx.tag (r' := fun (_ : Unit) u => u = pair (num tag) (code (h, z.a.1, z.a.2)) ∧ u.size ≤ 1050) (y := ()) tag
            fun u p => ⟨by rw [p.1], by have := p.2; simp only [Val.size]; omega⟩) fun u p => by
              obtain ⟨rfl, l⟩ := p
              exact (ha z.a.1 z.a.2).mono (fun _ _ => id) (by have := toll_mono g (l.trans (show 1050 ≤ 2 ^ 11 by decide)); omega)).recode
            (r := asCode) fun x => (show x.w = code x.a from x.ok) ▸ loadMod.spec lib k x.a
        have got := ex_opt (fun o : Option (Vec 6 (ZMod k)) => o.elim (ask z.a.1 z.a.2) pure) (ev_at hl hx) (fun _ => asked) fun x _ => ex_pure (ev_snd x.ok)
        have turned := Ex.mapBy (f := fun x => rot (turn f y.a.1) x) got fun x => (ev_turn (ev_up hf) (ev_up hj)).via (ev_snd x.ok) ((rotMod k hk).spec lib _ _)
        have test : Ev lib v' (y.a.1 = place) (sized 2) _ _ := inferInstance
        exact (Ex.mapBy (f := fun p => (y.a.1 + 1, y.a.2 + p)) (ex_if test (fun _ => ex_pure (zeroMod k)) fun _ => turned) fun x => by
          have one := ev_up (u := x.w) hj
          have nx : Ev lib (pair v' x.w) (y.a.1 + 1) (sized _) _ _ := inferInstance
          exact (nx.two ((ev_in (E := lib) (v := pair v' x.w) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 rfl y.ok.2).via (ev_snd x.ok)
            ((addMod k hk).spec lib _ _))).as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨⟨p.1, by have := y.ok.1.2; omega⟩, p'⟩).mono
          (fun _ _ => id) (by omega)
    exact (Ex.mapBy (f := Prod.snd) fold fun z => ev_in (.comp .snd .snd) 3 rfl z.ok.2).mono (fun _ _ => id) (by norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas.Core
