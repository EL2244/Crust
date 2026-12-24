import Cost.Proof.Flurry.RealTools
import Cost.Proof.Control.Size
/-! # Flurry on the machine: the parties' code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Honest
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_of nums nums_zero ev_load ev_store up_num ev_get ev_code ev_same)
open Cost.Nilas (ex_if ex_then ex_pure code_pair code_some code_of_sized dig_size pair_made)
open Cost.Nilas.Core (ev_ite ev_put sized_pair loadMod seed_ex)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
variable {α β σ Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' n b : ℕ} {F : Form} [hF : Fine F]
  {lo : (x : Bytes ⊕ Own F.G) → Prog Q R (Plain F.G x)} {ask : Code} {γ W : ℕ} {named : Bool} {A : Mat} {M : Mem F.G} {s : Secrets F.G} {u w : Val}
attribute [local irreducible] hashFee

omit hF in
theorem ex_every (hn : n ≤ 128) {f : Fin n → Prog Q R α} {r : Rep α} (h : ∀ j : Held (sized (wd n) : Rep (Fin n)), Ex lib 0 J (pair v j.w) (f j.a) r c m) :
    Ex lib 0 J v (each n f) (table r) (times (.num n) (.num 0) (eachBody c)) (n * (m + 60) + 30) :=
  have s : n.size ≤ 8 := Nat.size_le.2 (by omega)
  (Ex.each (N := n) (hk := up_num le_rfl) (s := fun _ => r) (h := h)).mono (fun _ _ => id) (by
    have := Nat.mul_le_mul_left n (show m + 4 * n.size + 28 ≤ m + 60 by omega); omega)
omit hF in
theorem held_party {N : ℕ} (hn : n ≤ 128) (j : Held (sized (wd N) : Rep (Fin n))) : Ev E (pair v j.w) j.a (sized 8) .snd 1 := ⟨(ev_index hn j).out⟩
omit hF in
theorem share_of {x : Prog Q R Share} (h : Ex lib 0 J v x (sized b) c m) : Ex lib 0 J v x (vec 5) (.comp (.comp loadFive.code .snd) (.pair .id c)) (m + 160010) := by
  have := Ex.mapBy (f := id) h fun z => evAfter (c' := .snd) (loadFive.spec lib z.a) (by rw [← z.ok.1]; rfl)
  rw [id_map] at this; exact this.mono (fun _ _ => id) (by omega)
omit hF in
theorem some_state {x : Prog Q R α} [Data α] {S : Rep σ} {t : σ} (h : Ex lib 0 J v x (sized b) c m) (e : ∀ a : α, (code a).size + 3 ≤ n) (h' : Ev lib v t S c' m') :
    Ex lib 0 J v ((fun a => (some a, t)) <$> x) (res n S) (.comp (.pair (.pair (.num 1) .snd) (.comp c' .fst)) (.pair .id c)) (m + m' + 12) :=
  (Ex.mapBy h fun z => ev_both (x := some z.a) (y := t) (r := sized n) (⟨_, 4, rfl, ⟨by rw [z.ok.1]; rfl, by have := e z.a; rw [z.ok.1]; change 2 + (code z.a).size + 1 ≤ _; omega⟩, le_rfl⟩ :
    Ev lib (pair v z.w) (some z.a) (sized n) (.pair (.num 1) .snd) 4) (ev_up h')).mono (fun _ _ => id) (by omega)
omit hF in
theorem paired_run (i j) (x : Paired F.G) : ((paired M i j x).via (toLow lo)).run s = (fun a => (some a, s)) <$> pd lo (s.pair M i j) x := rfl
omit hF in
theorem rows_run {D : Finset (Party F.G)} {x : Party F.G → Act (Secrets F.G) (_root_.Flurry.Low F.G) Share} {y : Party F.G → Prog Q R Share}
    (h : ∀ j, ((x j).via (toLow lo)).run s = (fun a => (some a, s)) <$> y j) : ((each F.G.N fun j => if j ∈ D then x j else pure 0).via (toLow lo)).run s =
      (fun a => (some a, s)) <$> each F.G.N fun j => if j ∈ D then y j else pure 0 := by
  rw [(morph_via _).each]; exact each_still fun j => by split_ifs; exacts [h j, rfl]
theorem row_size [Data α] (f : Party F.G → α) (h : ∀ x : α, (code x).size ≤ b) : (code f).size ≤ 128 * (b + 1) + 1 := by
  have : Cost.Small α b := ⟨h⟩
  exact (Small.out f).trans (by have := Nat.mul_le_mul_right (b + 1) (few (F := F)); exact Nat.succ_le_succ this)
theorem grp_size {h : Bytes} (e : h.length ≤ 64) : (code h).size ≤ 514 := (bytes_size h).le.trans (by omega)

omit hF in
theorem add_big (z : ℕ) : 2 + (8 + (514 + (z + (65921 + 32002 + 1) + 1) + 1) + 1) + 1 ≤ z + 100000 := by
  rw [show 65921 + 32002 + 1 = 97924 from rfl]; omega
omit hF in
theorem ex_commit (a : Asking J lo ask γ) {st : Label F.G} {sd : Seed} (h : Ev lib v st (sized 600) c m) (h' : Ev lib v sd (sized 386) c' m') :
    Ex lib 0 J v (lo (.inr (.g (.commit st sd))) : Prog Q R (Dig × Cover)) (sized (α := Dig × Cover) (2 ^ 17)) (.comp ask (.pair (.num 1) (.pair (.num 1) (.pair (.num 0) (.pair c c')))))
      (m + m' + callFee γ 1100) :=
  (ex_g (x := .commit st sd) (B := 1000) a ⟨((sized_pair (ev_num 0 1) (sized_pair h h')).as fun _ => sized_le (by decide)).out⟩).mono (fun _ _ => id) (by
    have := toll_mono γ (show 1000 + 2 ^ 10 ≤ 1100 + 2 ^ 10 + 270 by omega); unfold callFee; omega)

/-! ## The share -/
omit hF in
theorem share_run (κ) (y : Key F.G) (r t sum) : ((share M κ y r t sum).via (toLow lo)).run s =
    (each F.G.N fun j => if j ∈ y.D then pd lo (s.pair M y.i j) (.deal y.grp j y.i (y.ds j)) else pure 0) >>= fun f =>
      (fun a => (some a, { s with F := update s.F κ (sum + ∑ j ∈ y.D, rot (t j) (f j)) })) <$>
        pd lo (s.pair M y.i y.i) (.keep y.i y.grp r y.ds (sum + ∑ j ∈ y.D, rot (t j) (f j))) := by
  rw [share, (morph_via _).bind, act_run_bind, rows_run fun j => paired_run _ _ _, bind_map_left]; rfl
variable (F) in
theorem share_made (named : Bool) (ask : Code) : Made (2 * ask.size + 6000) fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) lo γ W n A M (s : Secrets F.G) u w (κ : ℕ) (y : Key F.G) r t sum,
    Asking J lo ask γ → memory W n M u → Safe named A s w → (code κ).size ≤ W + 67 → GoodKey n y → (code r).size ≤ big W →
    Ex lib 0 J (pair (code (κ, y, r, t, sum)) (pair u w)) (((share M κ y r t sum).via (toLow lo)).run s) (res 300 (Safe named A)) c (2 ^ 30 + (F.N + 1) * hashFee γ (2 * big W)) := by
  have : Sized ask ask.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q R J lo γ W n A M s u w κ y r t sum a hM hs hκ hy hr => ?_, ?_⟩
  · rw [share_run]
    let v := pair (code (κ, y, r, t, sum)) (pair u w)
    have g := grp_size hy.1; have i := party_size y.i
    have l₁ := callFee_le (γ := γ) (W := W) (B := 1100) (by simp only [big]; omega)
    have one := Ex.from (((ev_id (E := lib) (r := fun _ z => z = v) (x := ()) rfl).two ((flags_code few (rd (x := y.D) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .snd .fst))))) 11 rfl)).two
        (ev_load (N := 128) few (rd (x := y.ds) (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .snd .fst)))))) 13 rfl)))))
      (p := each F.G.N fun j => if j ∈ y.D then pd lo (s.pair M y.i j) (.deal y.grp j y.i (y.ds j)) else pure 0) fun _ ⟨_, _, e, p, d, ds, e', p₁, p₂⟩ => by
        subst e e' p
        exact ex_every (m := hashFee γ (2 * big W) + 200000) few fun j => by
          let z := pair (pair v (pair d ds)) j.w
          have K := held_party (E := lib) (v := pair v (pair d ds)) few j
          have I : Ev lib z y.i (sized 8) _ _ := rd (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 ⟨rfl, i⟩
          have X := sized_pair (ev_num 0 1) (sized_pair (rd (E := lib) (v := z) (r := sized 514) (x := y.grp) (.comp .fst (.comp .fst (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 ⟨rfl, g⟩)
            (sized_pair K (sized_pair I ((ev_get (rd (.comp .snd (.comp .snd .fst)) 5 p₂) K).as (r' := sized 514) fun _ p => ⟨p, p ▸ dig_size _⟩))))
          exact (ex_if (ev_flag (rd (r := fun S => flags S) (.comp .fst (.comp .snd .fst)) 5 p₁) K)
            (fun _ => share_of (ex_pd (x := .deal y.grp j.a y.i (y.ds j.a)) a hM hs (rd (.comp .snd (.comp .fst .fst)) 5 rfl) (code_pair (code_of_sized I) (code_of_sized K)) (B := 1100) ⟨(X.as fun _ => sized_le (by decide)).out⟩))
            fun _ => ex_pure (rd (.num 0) 1 five_zero)).mono (fun _ _ => id) (by omega)
    have l₂ := callFee_le (γ := γ) (W := W) (B := big W + 100000) (by simp only [big]; omega)
    exact (ex_then (m' := 720000000 + hashFee γ (2 * big W)) one fun f => by
      let z := pair v f.w
      have S := ((flags_code few (rd (E := lib) (v := z) (x := y.D) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))))) 13 rfl)).two
        (ev_load (N := 128) few (rd (x := t) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 rfl))).keep (y := ∑ j with j ∈ y.D, rot (t j) (f.a j))
        fun _ ⟨d, t', e, p₁, p₂⟩ => by
          subst e
          exact ev_sumIf few (fun j => ev_flag (rd (r := fun S => flags S) (.comp .fst (.comp .snd .fst)) 5 p₁) (held_party few j)) fun j =>
            ((ev_get (rd (.comp .snd (.comp .snd .fst)) 5 p₂) (held_party few j)).as (r' := sized (wd 512)) fun _ p => ⟨p, p ▸ Small.out _⟩).via
              (ev_get (rd (.comp .snd (.comp .fst .fst)) 5 f.ok) (held_party few j)) (rotFive.spec lib _ _)
      rw [filter_mem_eq_inter, univ_inter] at S
      have T := (evAfter (v := z) (c' := .comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) (k := 11) (loadFive.spec lib sum) rfl).via S (addFive.spec lib _ _)
      exact (Ex.from (n' := 300000 + hashFee γ (2 * big W)) ((ev_id (r := fun _ t => t = z) (x := ()) rfl).two T) fun _ ⟨_, t', e, p, p'⟩ => by
        subst e p
        let z' := pair z t'
        have I : Ev lib z' y.i (sized 8) _ _ := rd (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 ⟨rfl, i⟩
        have X := sized_pair (ev_num 1 2) (sized_pair I (sized_pair (rd (E := lib) (v := z') (r := sized 514) (x := y.grp)
          (.comp .fst (.comp .fst (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 ⟨rfl, g⟩)
          (sized_pair (rd (r := sized (big W)) (x := r) (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 ⟨rfl, hr⟩)
          (sized_pair (rd (r := sized 65921) (x := y.ds) (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))))))) 17
            ⟨rfl, row_size _ dig_size⟩) (((ev_snd p').store (N := 5 * 256)).as (r' := sized 32002) fun _ p => ⟨p, p ▸ share_size _⟩)))))
        exact (some_state (ex_pd (x := .keep y.i y.grp r y.ds _) a hM hs (rd (.comp .snd (.comp .fst .fst)) 5 rfl) (code_pair (code_of_sized I) (code_of_sized I)) (B := big W + 100000) ⟨(X.as fun _ => sized_le (add_big _)).out⟩)
          (fun x => by have := key_size x; omega) (put_F (rd (.comp .snd (.comp .snd (.comp .fst .fst))) 7 hs)
            (rd (r := sized (W + 67)) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 ⟨rfl, hκ⟩) (ev_snd p'))).mono (fun _ _ => id)
          (by simp only [wd_eq, show Nat.size (5 * 256) = 11 by decide]; omega)).mono (fun _ _ => id)
        (by simp only [wd_eq, show Nat.size 128 = 8 by decide]; omega)).mono (fun _ _ => id) (by
      have := few (F := F)
      simp only [wd_eq, show Nat.size 128 = 8 by decide, Nat.add_mul, Nat.mul_add] at *; omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)

/-! ## Offers and tokens -/
omit hF in
theorem close_run (st : Label F.G) (x : Cover) : ((close M st x).via (toLow lo)).run s = sample (unif Seed) >>= fun sd => lo (.inr (.g (.commit st sd))) >>= fun o : Dig × Cover =>
    pure (some (o.1, x + o.2), { s with seed := update s.seed M.next sd }) := rfl
omit hF in
theorem offer_run (h i) : (((real A).via (toLow lo)).offer M h i).run s = sample F.G.piece >>= fun x => sample (unif Seed) >>= fun sd =>
    lo (.inr (.g (.commit (.piece h i) sd))) >>= fun o : Dig × Cover => (each F.G.N fun j => pd lo (s.pair M i j) (.deal h i j o.1)) >>= fun f =>
      pure (some ((o.1, ofPlain (image A x) + o.2), _root_.Flurry.padded F.G.T i (modq x.1) f), { s with seed := update s.seed M.next sd }) := by
  have e := morph_via (σ := Secrets F.G) (toLow lo)
  change (Act.via _ (_ >>= _)).run s = _
  rw [e.bind, act_run_bind]
  refine congrArg (Prog.draw _) (funext fun x => ?_)
  change (Act.via _ (_ >>= _)).run s = _
  rw [e.bind, act_run_bind, close_run]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun o => ?_))
  rw [e.bind, act_run_bind, e.each, each_still (g := fun j => pd lo (s.pair M i j) (.deal h i j o.1)) fun j => paired_run _ _ _, bind_map_left]; rfl
theorem next_ev (h : memory W n M u) (hn : n < 2 ^ 66) (e : Ev E v () (fun _ z => z = u) c m) : Ev E v M.next (sized 67) (.comp (nth 0) c) (m + 2) :=
  (ev_nth 0 e fun _ p => by subst p; exact ⟨h.next.1, h.next.1 ▸ Nilas.size_nat (k := 66) (h.next.2.trans_lt hn)⟩).le (by omega)
theorem rows_store {f : Party F.G → Share} (h : Ev E v f (table (vec 5)) c m) : Ev E v f (sized 4096500)
    (.comp (Range.stored F.G.N (upToBy (.num F.G.N) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp (.comp (Range.storeNums (5 * 256) 1280 le_rfl (by decide)).code (ap .get (.comp .snd .fst) .snd)) .fst)))))
      (.pair .id c)) (m + 23000000) :=
  (h.keep fun t p => (ev_store (N := 128) few (evTable (N := 128) (hn := up_num few) (s := fun _ => asCode) (f := f) (h := fun j =>
    (ev_get (ev_sf p) (held_party few j)).comp fun _ a => (Range.storeNums (5 * 256) 1280 le_rfl (by decide)).spec E _ _ a))).as fun _ e =>
      ⟨e, e ▸ (row_size f share_size).trans (by decide)⟩).le (by rw [show Nat.size 128 = 8 by decide]; omega)
omit hF in
theorem piece_made (F : Form) : Made 30000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample F.G.piece) (pairOf 24) c (2 ^ 30) :=
  pair_made [1, 7] [1, 3] (by decide) (by decide)
variable (F) in
theorem offer_made (named : Bool) (ask : Code) : Made (2 * ask.size + 48000) fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) lo γ W n A M (s : Secrets F.G) u w h i,
    Asking J lo ask γ → n < 2 ^ 66 → memory W n M u → Safe named A s w → h.length ≤ 64 →
    Ex lib 0 J (pair (code (h, i)) (pair u w)) ((((real A).via (toLow lo)).offer M h i).run s) (res (2 ^ 23) (Safe named A)) c (2 ^ 37 + (F.N + 1) * hashFee γ (2 * big W)) := by
  have : Sized ask ask.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q R J lo γ W n A M s u w h i a hn hM hs hh => ?_, ?_⟩
  · rw [offer_run]
    let v := pair (code (h, i)) (pair u w)
    have g := grp_size hh; have I := party_size i
    have l₁ := callFee_le (γ := γ) (W := W) (B := 1100) (by simp only [big]; omega)
    apply Ex.mono
    · apply ex_then ((piece_made F).spec Q R J v); intro x
      apply ex_then (seed_ex _); intro sd
      apply ex_then (ex_commit (st := .piece h i) a ⟨((sized_pair (ev_num 0 1) (rd (E := lib) (v := pair (pair v x.w) sd.w) (r := sized 523) (x := (h, i)) (.comp .fst (.comp .fst .fst)) 5
        ⟨rfl, by change (code h).size + (code i).size + 1 ≤ _; omega⟩)).as fun _ => sized_le (by decide)).out⟩ (ev_snd sd.ok))
      intro o
      apply ex_then (ex_every (f := fun j => pd lo (s.pair M i j) (.deal h i j o.a.1)) (m := hashFee γ (2 * big W) + 200000) (few (F := F)) fun j => by
        let z := pair (pair (pair (pair v x.w) sd.w) o.w) j.w
        have K := held_party (E := lib) (v := pair (pair (pair v x.w) sd.w) o.w) few j
        have I' : Ev lib z i (sized 8) _ _ := rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 ⟨rfl, I⟩
        have X := sized_pair (ev_num 0 1) (sized_pair (rd (E := lib) (v := z) (r := sized 514) (x := h) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 ⟨rfl, g⟩)
          (sized_pair I' (sized_pair K (rd (r := sized 514) (x := o.a.1) (.comp .fst (.comp .snd .fst)) 5 ⟨congrArg Val.fst o.ok.1, by rw [o.ok.1]; exact dig_size _⟩))))
        exact (share_of (ex_pd (x := .deal h i j.a o.a.1) a hM hs (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl) (code_pair (code_of_sized I') (code_of_sized K))
          (B := 1100) ⟨(X.as fun _ => sized_le (by decide)).out⟩)).mono (fun _ _ => id) (by omega))
      intro f
      exact ex_pure (by
        let z := pair (pair (pair (pair v x.w) sd.w) o.w) f.w
        have S : Ev lib z s (Safe named A) _ _ := rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 hs
        have X : Ev lib z x.a (pairOf 24) _ _ := rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 x.ok
        have im := (ev_nth 0 S fun _ p => p.mat).via X ((Short.image_wide 24).spec lib A x.a)
        have p₁ := (im.via (evAfter (v := z) (c' := .comp .fst (.comp .snd (.comp .snd .fst))) (k := 7) (loadSix.spec lib (plain o.a.2)) (by simp only [z, o.ok.1]; rfl))
          ((addMod q wd_q).spec lib _ _)).store (N := 6 * 256)
        have cv : Ev lib z (ofPlain (image A x.a) + o.a.2) (sized 76810) _ _ := (p₁.two (rd (r := asCode) (x := upper o.a.2) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 rfl
          (by simp only [z, o.ok.1]; rfl))).as fun _ ⟨_, _, e, a, b⟩ => by
            subst e a b
            have : pair (code (image A x.a + plain o.a.2)) (code (upper o.a.2)) = code (ofPlain (image A x.a) + o.a.2) :=
              congrArg₂ pair rfl (congrArg code (funext fun i => (zero_add _).symm))
            rw [this]; exact ⟨rfl, cover_size _⟩
        have pts := ((rd (E := lib) (v := z) (r := fun _ t => t = code i) (x := ()) (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl).two
          (((X.comp (r' := table (sized 24)) (e' := x.a.1) fun _ p => rd .fst 1 p.1).comp (modq5.spec 24 lib _)).two (ev_snd f.ok))).comp
          fun _ ⟨_, _, e₁, a₁, _, _, e₂, a₂, a₃⟩ => by subst e₁ e₂ a₁; exact (padded_made F.N F.T few many_T).spec lib i _ _ _ _ a₂ a₃
        have out := sized_pair (sized_pair (rd (E := lib) (v := z) (r := sized 514) (x := o.a.1) (.comp .fst (.comp .snd .fst)) 5 ⟨congrArg Val.fst o.ok.1, by rw [o.ok.1]; exact dig_size _⟩) cv)
          (rows_store pts)
        exact (ev_both (r := sized (2 ^ 23)) (out.tag 1 fun _ p => ⟨by rw [p.1]; rfl, by have := p.2; change 2 + _ + 1 ≤ _; omega⟩)
          (put_seed S (next_ev hM hn (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl)) (rd (.comp .snd (.comp .fst .fst)) 5 sd.ok.1))).le (n := 67500000000) (by decide +kernel))
    · exact fun _ _ => id
    · have := few (F := F)
      generalize hashFee γ (2 * big W) = H at *
      simp only [Nat.add_mul, Nat.mul_add]; linarith [Nat.zero_le W]
  · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem weights_small : ∀ e ∈ Rows.table, (e.y1.sum < 2 ^ 12 ∧ e.y1.length ≤ 5) ∧ e.y2.sum < 2 ^ 12 ∧ e.y2.length ≤ 5 := by decide +kernel
def nonceCode (e : Rows.Entry) : Code := if h : e ∈ Rows.table then (pair_made e.y1 e.y2 (weights_small e h).1 (weights_small e h).2).code else .num 0
def encCode (e : Rows.Entry) : Code := if h : e.b ≤ 16 then (Short.enc_made h).code else .num 0
instance : Sized (byRow nonceCode) 271100 := ⟨size_byRow (s := 30000) fun e h => by rw [nonceCode, dif_pos h]; exact Sized.out⟩
instance : Sized (byRow encCode) 5600 := ⟨size_byRow (s := 500) fun e h => by rw [encCode]; split_ifs; exacts [Sized.out, by decide]⟩
theorem card_le (D : Finset (Party F.G)) : #D ≤ 128 := (card_le_univ D).trans ((Fintype.card_fin _).le.trans few)
/-- The number of parties in a set. -/
theorem ev_count {D : Finset (Party F.G)} (h : Ev E v D asCode c m) : Ev E v #D (sized 9)
    (.comp (upToBy (.num F.G.N) (.num 0) (ap .add .snd (.comp (ap .get .fst .snd) .fst))) (Range.loaded F.G.N c)) (m + 25000) :=
  ((flags_code few h).comp (m' := 14900) fun t p => by
    have := evSumNat (E := E) (v := t) (N := 128) (hn := up_num (few (F := F))) (f := fun j : Party F.G => if j ∈ D then 1 else 0) (b := 2) (h := fun j =>
      (ev_flag (ev_fst (r := fun S => flags S) p) (held_party few j)).as fun _ u => ⟨u.1.trans (congrArg num (if_congr Iff.rfl rfl rfl)), u.2⟩)
    exact (this.as fun _ u => by
      have e : #D = ∑ j : Party F.G, if j ∈ D then 1 else 0 := by simp
      exact ⟨e ▸ u.1, by rw [u.1, ← e]; exact Nilas.size_nat (k := 8) ((card_le D).trans_lt (by decide))⟩).le (by decide +kernel)).le (by omega)
omit hF in
theorem commit_run (y : Key F.G) : (((real A).via (toLow lo)).commit M y).run s = sample (ShortLived.Draw.pair (Rows.entry #y.D).y1 (Rows.entry #y.D).y2) >>= fun x => sample (unif Seed) >>= fun sd =>
    lo (.inr (.g (.commit (.token y.kid y.i) sd))) >>= fun o : Dig × Cover => pure (some (o.1, full (ShortLived.enc (Rows.entry #y.D).b (image A x)) + o.2),
      { ({ s with y := update s.y M.next (modq x.1) } : Secrets F.G) with seed := update s.seed M.next sd }) := rfl
omit hF in
theorem upper_full {b : ℕ} (hb : b ≤ 16) (x : Pad b) : code (upper (full x)) = code x := by
  rw [code_listed, code_listed]; congr 2; funext i
  exact congrArg num (ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
omit hF in
theorem encRow_made : Made 6000 fun c => ∀ D (x : Vec 6 Fq), D ≤ 128 →
    Ev lib (pair (num D) (code x)) (upper (full (ShortLived.enc (Rows.entry D).b x))) (table (sized (wd (2 ^ 23)))) c 5600000 :=
  ⟨_, fun D x h => by
    have hb : (Rows.entry D).b ≤ 16 := (entry_small _ (entry_mem D)).2.1.trans (by decide)
    exact ((ev_byRow (f := encCode) h (by rw [encCode, dif_pos hb]; exact (Short.enc_made hb).spec lib x)).comp
      fun _ p => by rw [p.1, ← upper_full hb]; exact loadMod.spec lib _ _).le (by decide), Sized.out.trans (by decide +kernel)⟩
variable (F) in
theorem commit_made (named : Bool) (ask : Code) : Made (ask.size + 290000) fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) lo γ W n A M (s : Secrets F.G) u w (y : Key F.G),
    Asking J lo ask γ → n < 2 ^ 66 → memory W n M u → Safe named A s w →
    Ex lib 0 J (pair (code y) (pair u w)) ((((real A).via (toLow lo)).commit M y).run s) (res (2 ^ 17) (Safe named A)) c (2 ^ 31 + hashFee γ (2 * big W)) := by
  have : Sized ask ask.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q R J lo γ W n A M s u w y a hn hM hs => ?_, ?_⟩
  · rw [commit_run]
    let v := pair (code y) (pair u w)
    have I := party_size y.i; have e := entry_mem #y.D
    have l₁ := callFee_le (γ := γ) (W := W) (B := 1100) (by simp only [big]; omega)
    have one : Ex lib 0 J v (sample (ShortLived.Draw.pair (Rows.entry #y.D).y1 (Rows.entry #y.D).y2)) (pairOf 24) _ _ := Ex.from ((ev_count (rd (x := y.D) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl)).two (ev_nil)) fun _ ⟨_, t, e', p, _⟩ => by
      rw [e', p.1]; exact ex_byRow (f := nonceCode) (card_le _) (by rw [nonceCode, dif_pos e]; exact (pair_made _ _ (weights_small _ e).1 (weights_small _ e).2).spec Q R J t)
    apply Ex.mono
    · apply ex_then one; intro x
      apply ex_then (seed_ex _); intro sd
      apply ex_then (ex_commit (st := .token y.kid y.i) a ⟨((sized_pair (ev_num 1 2) (sized_pair
        (rd (E := lib) (v := pair (pair v x.w) sd.w) (r := sized 514) (x := y.kid) (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 ⟨rfl, dig_size _⟩)
        (rd (r := sized 8) (x := y.i) (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 ⟨rfl, I⟩))).as fun _ => sized_le (by decide)).out⟩ (ev_snd sd.ok))
      intro o
      exact ex_pure (by
        let z := pair (pair (pair v x.w) sd.w) o.w
        have S : Ev lib z s (Safe named A) _ _ := rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 hs
        have X : Ev lib z x.a (pairOf 24) _ _ := rd (.comp .snd (.comp .fst .fst)) 5 x.ok
        have im := ((ev_nth 0 S fun _ p => p.mat).via X ((Short.image_wide 24).spec lib A x.a)).store (N := 6 * 256)
        have en := ((ev_count (rd (E := lib) (v := z) (x := y.D) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl)).two im).comp
          fun _ ⟨_, _, e', p, p'⟩ => by rw [e', p.1, p']; exact encRow_made.spec _ _ (card_le _)
        have p₁ := (en.via (evAfter (v := z) (c' := .comp .snd (.comp .snd .snd)) (k := 5) (loadMod.spec lib _ (upper o.a.2)) (by simp only [z, o.ok.1]; rfl))
          ((addMod (2 ^ 23) (by decide +kernel)).spec lib _ _)).store (N := 6 * 256)
        have cv : Ev lib z (full (ShortLived.enc (Rows.entry #y.D).b (image A x.a)) + o.a.2) (sized 76810) _ _ :=
          ((rd (r := asCode) (x := plain o.a.2) (.comp .fst (.comp .snd .snd)) 5 rfl (by simp only [z, o.ok.1]; rfl)).two p₁).as fun _ ⟨_, _, e, a, b⟩ => by
            subst e a b
            have : pair (code (plain o.a.2)) (code (upper (full (ShortLived.enc (Rows.entry #y.D).b (image A x.a))) + upper o.a.2)) = code (full (ShortLived.enc (Rows.entry #y.D).b (image A x.a)) + o.a.2) :=
              congrArg₂ pair (congrArg code (funext fun i => (zero_add _).symm)) rfl
            exact ⟨this, this ▸ cover_size _⟩
        have out := sized_pair (rd (E := lib) (v := z) (r := sized 514) (x := o.a.1) (.comp .fst .snd) 3 ⟨congrArg Val.fst o.ok.1, by rw [o.ok.1]; exact dig_size _⟩) cv
        have N := next_ev (E := lib) (v := z) hM hn (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 rfl)
        exact (ev_both (r := sized (2 ^ 17)) (out.tag 1 fun _ p => ⟨by rw [p.1]; rfl, by have := p.2; change 2 + _ + 1 ≤ _; omega⟩)
          (put_seed (put_y S N ((X.comp (r' := table (sized 24)) (e' := x.a.1) fun _ p => rd .fst 1 p.1).comp (modq5.spec 24 lib _))) N (rd (.comp .snd .fst) 3 sd.ok.1))).le (n := 330000000) (by decide +kernel))
    · exact fun _ _ => id
    · linarith [Nat.zero_le W]
  · exact Sized.out.trans (by simp only [wd_eq, sizes, Nat.size_one, Nat.size_zero]; linarith)

/-! ## Answers -/
omit hF in
theorem answer_run (t) (y : Key F.G) (a ct g e β) : (((real A).via (toLow lo)).answer M t y a ct g e β).run s =
    (fun f => (some (rot (g y.i) (s.y t) + scale e (_root_.Flurry.weight ct.S y.i • s.F a.key) + _root_.Flurry.signed ct.S y.i f), s)) <$>
      each F.G.N fun j => if j ∈ ct.S.erase y.i then pd lo (s.pair M y.i j) (.mask y.kid β (min y.i j) (max y.i j)) else pure 0 := by
  change (Act.via _ (_ >>= _)).run s = _
  rw [(morph_via _).bind, act_run_bind, rows_run fun j => paired_run _ _ _, bind_map_left, ← bind_pure_comp]; rfl
omit hF in
theorem filter_in (S : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] : S.filter p = univ.filter fun j => j ∈ S ∧ p j := by ext; simp
omit hF in
theorem ev_and {p p' : Prop} {j : ℕ} (h : Ev E v p (sized b) c m) (h' : Ev E v p' (sized j) c' m') : Ev E v (p ∧ p') (sized 2) (.ite c c' (.num 0)) (m + m' + 2) :=
  (inferInstance : Ev E v (p ∧ p') (sized 2) _ _).le (by omega)
/-- On (the set, i, the masks): the signed sum. -/
theorem signed_made : Made 1200 fun c => ∀ E (S : Finset (Party F.G)) d (i : Party F.G) (f : Party F.G → Share) t, flags S d → table (vec 5) f t →
    Ev E (pair d (pair (code i) t)) (_root_.Flurry.signed S i f) (vec 5) c 302000000 := by
  have (up : Bool) : Sized (if up then .ite (ap .sub .snd (.comp .fst (.comp .snd .fst))) (.num 1) (.num 0)
    else .ite (ap .sub (.comp .fst (.comp .snd .fst)) .snd) (.num 1) (.num 0)) 20 := by cases up <;> exact ⟨by decide⟩
  apply Exists.intro
  refine ⟨fun E S d i f t p p' => ?_, ?_⟩
  · let v := pair d (pair (code i) t)
    have half (up : Bool) : Ev E v (∑ j with j ∈ S ∧ if up then i < j else j < i, f j) _ _ _ := ev_sumIf few (fun j => by
        have a := ev_flag (rd (E := E) (v := pair v j.w) (r := fun S => flags S) (.comp .fst .fst) 3 p) (held_party few j)
        have I : Ev E (pair v j.w) i.val (sized 8) _ _ := rd (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, party_size i⟩
        have K := ev_index (E := E) (v := v) few j
        have b : Ev E (pair v j.w) (if up then i < j.a else j.a < i) (sized 2) (if up then .ite (ap .sub .snd (.comp .fst (.comp .snd .fst))) (.num 1) (.num 0)
            else .ite (ap .sub (.comp .fst (.comp .snd .fst)) .snd) (.num 1) (.num 0)) 40 := by
          cases up
          · exact ((inferInstance : Ev E (pair v j.w) (j.a.val < i.val) (sized 2) _ _).test Iff.rfl).le (by decide)
          · exact ((inferInstance : Ev E (pair v j.w) (i.val < j.a.val) (sized 2) _ _).test Iff.rfl).le (by decide)
        exact ev_and a b)
      fun j => ev_get (rd (.comp .snd (.comp .snd .fst)) 5 p') (held_party few j)
    rw [_root_.Flurry.signed, filter_in, filter_in S]
    exact (((half true).via (half false) (subFive.spec E _ _)).as fun _ u => by convert u using 3 <;> simp).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem answer_made (named : Bool) (ask : Code) : Made (ask.size + 30000) fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) lo γ W n A M (s : Secrets F.G) u w (t : ℕ) (y : Key F.G)
    (a : Token F.G) (ct : Request F.G) g e ve β, Asking J lo ask γ → memory W n M u → Safe named A s w → (code t).size ≤ W → (code a).size ≤ big W → ternary e ve →
    Ex lib 0 J (pair (pair (code (t, y, a, ct, g, β)) ve) (pair u w)) ((((real A).via (toLow lo)).answer M t y a ct g e β).run s) (res (2 ^ 16) (Safe named A)) c
      (2 ^ 30 + (F.N + 1) * hashFee γ (2 * big W)) := by
  have : Sized ask ask.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q R J lo γ W n A M s u w t y a ct g e ve β as hM hs ht ha he => ?_, ?_⟩
  · rw [answer_run]
    let v := pair (pair (code (t, y, a, ct, g, β)) ve) (pair u w)
    have i := party_size y.i
    have l₁ := callFee_le (γ := γ) (W := W) (B := 1100) (by simp only [big]; omega)
    have hk : (code a.key).size ≤ big W := by change (code a.key).size + _ + 1 ≤ _ at ha; omega
    apply Ex.mono
    · apply Ex.from ((ev_id (E := lib) (r := fun _ z => z = v) (x := ()) rfl).two (flags_code few (rd (x := ct.S)
        (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))))))) 19 rfl)))
      rintro _ ⟨_, d, rfl, rfl, p₁⟩
      apply Ex.mapBy
      · exact ex_every (m := hashFee γ (2 * big W) + 200000) (few (F := F)) fun j => by
          let z := pair (pair v d) j.w
          have K := held_party (E := lib) (v := pair v d) few j
          have I : Ev lib z y.i (sized 8) _ _ := rd (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 ⟨rfl, i⟩
          have I' : Ev lib z y.i.val (sized 8) _ _ := ⟨I.out⟩
          have K' : Ev lib z j.a.val (sized 8) _ _ := ⟨K.out⟩
          have mm : Ev lib z (min y.i j.a, max y.i j.a) (sized 17) _ _ := Ev.branch (p := y.i.val ≤ j.a.val) (Range.ev_le I' K') (fun _ => test_zero)
            (fun l => by rw [min_eq_left (a := y.i) l, max_eq_right (a := y.i) l]; exact sized_pair I K)
            fun l => by rw [min_eq_right (a := y.i) (not_le.1 l).le, max_eq_left (a := y.i) (not_le.1 l).le]; exact sized_pair K I
          have X := sized_pair (ev_num 2 3) (sized_pair (rd (E := lib) (v := z) (r := sized 514) (x := y.kid)
            (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 ⟨rfl, dig_size _⟩)
            (sized_pair (rd (r := sized 514) (x := β) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 ⟨rfl, dig_size _⟩) mm))
          have m₁ := ev_flag (rd (E := lib) (v := z) (r := fun S => flags S) (.comp .snd .fst) 3 p₁) K
          have m₂ := Nilas.Core.ev_eq K' I'
          have m₃ : Ev lib z (¬ j.a.val = y.i.val) (sized 2) _ _ := inferInstance
          exact (ex_if ((ev_and m₁ m₃).test (show _ ↔ j.a ∈ ct.S.erase y.i from
            ⟨fun h => Finset.mem_erase.2 ⟨fun e => h.2 (congrArg Fin.val e), h.1⟩, fun h => ⟨(Finset.mem_erase.1 h).2, fun e => (Finset.mem_erase.1 h).1 (Fin.ext e)⟩⟩))
            (fun _ => share_of (ex_pd (x := .mask y.kid β (min y.i j.a) (max y.i j.a)) as hM hs (rd (.comp .snd (.comp .fst .fst)) 5 rfl) (code_pair (code_of_sized I) (code_of_sized K))
              (B := 1100) ⟨(X.as fun _ => sized_le (by decide)).out⟩)) fun _ => ex_pure (rd (.num 0) 1 five_zero)).mono (fun _ _ => id) (by omega)
      intro f
      let z := pair (pair v d) f.w
      have S : Ev lib z s (Safe named A) _ _ := rd (.comp .snd (.comp .snd (.comp .fst .fst))) 7 hs
      have I : Ev lib z y.i (sized 8) _ _ := rd (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 ⟨rfl, i⟩
      have x₁ := ((ev_get (ev_load (N := 128) few (rd (x := g) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 rfl)) I).as
        (r' := sized (wd 512)) fun _ p => ⟨p, p ▸ Small.out _⟩).via (ev_get (ev_nth 3 S fun _ p => p.y) (rd (r := sized W) (x := t) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 ⟨rfl, ht⟩))
        (rotFive.spec lib _ _)
      have x₂ := (ev_code (code_pair (rd (E := lib) (v := z) (x := ct.S) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .snd
        (.comp .fst (.comp .fst (.comp .fst .fst))))))))))) 23 rfl) (code_of_sized I)) ((weight_made F.N few).spec lib _ _)).via (ev_get (ev_nth 4 S fun _ p => p.F)
          (rd (r := sized (big W)) (x := a.key) (.comp .fst (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 ⟨rfl, hk⟩)) (smul_made.spec lib _ _)
      have x₃ := (rd (E := lib) (v := z) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 he.1).via x₂ (Steps.Fast.scaleFive.spec lib _ _)
      have x₄ := ((rd (E := lib) (v := z) (r := fun S => flags S) (.comp .snd .fst) 3 p₁).two (I.two (ev_snd f.ok))).comp fun _ ⟨_, _, e₁, a₁, _, _, e₂, a₂, a₃⟩ => by
        rw [e₁, e₂, a₂.1]; exact signed_made.spec lib _ _ _ _ _ a₁ a₃
      have out := ((x₁.via x₃ (addFive.spec lib _ _)).via x₄ (addFive.spec lib _ _)).store (N := 5 * 256)
      exact (ev_both (r := sized (2 ^ 16)) (out.tag 1 fun _ p => ⟨by rw [p]; rfl, by
        rw [p]; exact (Nat.succ_le_succ (Nat.add_le_add_left (share_size _) 2)).trans (by decide)⟩) S).le (n := 410000000 + 2 * W + 2 * big W) (by
          simp only [wd_eq, show Nat.size (5 * 256) = 11 by decide, show Nat.size 128 = 8 by decide, Nat.size_one]; generalize big W = z; norm_num; omega)
    · exact fun _ _ => id
    · have := few (F := F); have : 2 * W + 2 * big W ≤ hashFee γ (2 * big W) := by simp only [hashFee, big]; omega
      generalize hashFee γ (2 * big W) = H at *
      simp only [Nat.add_mul, Nat.mul_add]; linarith [Nat.zero_le W]
  · exact Sized.out.trans (by norm_num [size_log]; omega)
end Cost.Flurry.Honest
