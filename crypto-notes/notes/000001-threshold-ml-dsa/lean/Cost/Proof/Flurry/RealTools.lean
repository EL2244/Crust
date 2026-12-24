import Cost.Proof.Flurry.Shares
import Cost.Proof.Flurry.Queries
/-! # Flurry on the machine: the parties' secrets, their pair keys and their calls -/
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
open Cost.Range (rd up_of nums nums_zero ev_load ev_store up_num ev_get ev_code)
open Cost.Nilas (ex_if ex_then ex_pure code_pair code_some code_of_sized rot_eq dig_size)
open Cost.Nilas.Core (ev_ite ev_put)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
variable {α β σ Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' n b : ℕ} {G : Setting} {F : Form}

theorem sizes : Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧ Nat.size 7 = 3 ∧ Nat.size (5 * 256) = 11 ∧ Nat.size (6 * 256) = 11 ∧
    Nat.size 128 = 8 := by decide +kernel
theorem each_still {f : Fin n → Act σ R α} {g : Fin n → Prog Q R α} {s : σ} (h : ∀ j, (f j).run s = (fun a => (some a, s)) <$> g j) :
    (each n f).run s = (fun u => (some u, s)) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [each_succ_run, act_run_bind, h, bind_map_left]
    change _ = _ <$> (g 0 >>= fun a => each n (fun i => g i.succ) >>= fun v => pure (Fin.cons a v : Fin (n + 1) → α))
    simp only [act_run_bind, ih fun j => h j.succ, bind_map_left, _root_.map_bind, map_pure, act_run_pure]
theorem rotFive : Made 700 fun c => ∀ E (g : ZMod 512) (x : Vec 5 Fq) u w, sized (wd 512) g u → vec 5 x w → Ev E (pair u w) (rot g x) (vec 5) c 4000000 :=
  ⟨_, fun E g x u w p p' => by
    have : Has _ g u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    rw [rot_eq]
    exact Ev.mono (r := table (sized _)) (by unfold Nilas.moved; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem share_size (x : Share) : (code x).size ≤ 32002 := (Small.out x).trans (by decide +kernel)
theorem key_size (x : Fin 32 → Fin 256) : (code x).size ≤ 258 := Small.out x
theorem five_zero : vec 5 0 (num 0) := nums_zero _
/-- The sum of those of n vectors whose places pass a test. -/
theorem ev_sumIf (hn : n ≤ 128) {p : Fin n → Prop} {_ : DecidablePred p} {f : Fin n → Share} (h : ∀ j : Held (sized (wd 128) : Rep (Fin n)), Ev E (pair v j.w) (p j.a) (sized b) c m)
    (h' : ∀ j : Held (sized (wd 128) : Rep (Fin n)), Ev E (pair v j.w) (f j.a) (vec 5) c' m') :
    Ev E v (∑ j with p j, f j) (vec 5) (upToBy (.num n) (.num 0) (.comp (.comp addFive.code (.pair .fst .snd)) (.pair .snd (.comp (.ite c c' (.num 0)) .fst))))
      (128 * (m + m' + 1170100)) := by
  rw [sum_filter]
  exact (Ev.sum (vec 5) (hn := up_of hn E v) (rd (.num 0) 1 five_zero) (fun j => ev_ite (h j) (fun _ => h' j) fun _ => rd (.num 0) 1 five_zero)
    fun z => evAfter (c' := .pair .fst .snd) (k := 3) (addFive.spec E _ _ _ _ z.ok.1 z.ok.2) rfl).le (by rw [wd_128, show Nat.size 128 = 8 by decide]; omega)
theorem ev_setAt {r : Rep α} {r' : Rep β} {s : Rep σ} {x : α} {y : β} {z : σ} (k : ℕ) (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    (e : ∀ u w, r x u → r' y w → s z (setVal k u w)) : Ev E v z s (.comp (setAt k) (.pair c c')) (m + m' + 10 * k + 7) :=
  ((h.two h').comp fun _ ⟨u, w, e', p, p'⟩ => by subst e'; exact ⟨_, _, run_setAt E w k u, e u w p p', le_rfl⟩).le (by omega)

/-! ## The secrets -/
def source (named : Bool) (s : Secrets G) (u : Val) : Prop := if named then s.pair = Mem.named else ∃ p, s.pair = (pairKey · p) ∧ table (table asCode) p u
structure Safe (named : Bool) (A : Mat) (s : Secrets G) (w : Val) : Prop where
  (mat : mat A (at' 0 w)) (src : source named s (at' 1 w)) (seed : table zeroOr s.seed (at' 2 w)) (y : table (vec 5) s.y (at' 3 w)) (F : table (vec 5) s.F (at' 4 w))
variable {named : Bool} {A : Mat} {s : Secrets G} {κ : ℕ}
theorem put_seed {x : Seed} (h : Ev E v s (Safe named A) c m) (h' : Ev E v κ (sized b) c' m') (h'' : Ev E v x asCode c'' m'') :
    Ev E v { s with seed := update s.seed κ x } (Safe named A) (.comp (setAt 2) (.pair c (ap .put (.comp (nth 2) c) (.pair c' c'')))) (2 * m + m' + m'' + 2 * b + 40) :=
  (ev_setAt 2 h (ev_put (ev_nth 2 h fun _ u => u.seed) h' (h''.as fun _ u => .inr u)) fun _ _ p p' => ⟨p.mat, p.src, p', p.y, p.F⟩).le (by omega)
theorem put_y {x : Share} (h : Ev E v s (Safe named A) c m) (h' : Ev E v κ (sized b) c' m') (h'' : Ev E v x (vec 5) c'' m'') :
    Ev E v { s with y := update s.y κ x } (Safe named A) (.comp (setAt 3) (.pair c (ap .put (.comp (nth 3) c) (.pair c' c'')))) (2 * m + m' + m'' + 2 * b + 50) :=
  (ev_setAt 3 h (ev_put (ev_nth 3 h fun _ u => u.y) h' h'') fun _ _ p p' => ⟨p.mat, p.src, p.seed, p', p.F⟩).le (by omega)
theorem put_F {x : Share} (h : Ev E v s (Safe named A) c m) (h' : Ev E v κ (sized b) c' m') (h'' : Ev E v x (vec 5) c'' m'') :
    Ev E v { s with F := update s.F κ x } (Safe named A) (.comp (setAt 4) (.pair c (ap .put (.comp (nth 4) c) (.pair c' c'')))) (2 * m + m' + m'' + 2 * b + 60) :=
  (ev_setAt 4 h (ev_put (ev_nth 4 h fun _ u => u.F) h' h'') fun _ _ p p' => ⟨p.mat, p.src, p.seed, p.y, p'⟩).le (by omega)
/-- A value that is held by `zeroOr`, as its code. -/
theorem ev_zeroOr [Data α] [Zero α] {x : α} (h : Ev E v x zeroOr c m) (z : (code (0 : α)).size ≤ b) (e : ∀ y : α, code y ≠ num 0) :
    Ev E v x asCode (.comp (.ite .id .id (quote (code (0 : α)))) c) (m + b + 4) :=
  (h.comp (m' := b + 3) fun w u => by
    rcases u with ⟨rfl, rfl⟩ | rfl
    · exact ⟨_, _, run_else rfl (run_quote E _ _), rfl, by omega⟩
    · exact ⟨_, _, run_then rfl (e x) rfl, rfl, by omega⟩).le (by omega)
theorem octets_ne (y : Fin n → Fin 256) : code y ≠ num 0 := fun e => by
  have : Nat.ofDigits 256 ((List.ofFn y).map Fin.val ++ [1]) = 0 := num.inj e
  rw [Nat.ofDigits_append] at this; simp at this
theorem row_ne [Data α] (h : 0 < n) (f : Fin n → α) : code f ≠ num 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [code_listed, List.ofFn_succ]; nofun
theorem ev_flag {S : Finset (Fin n)} {j : Fin n} (h : Ev E v S (fun S => flags S) c m) (h' : Ev E v j (sized b) c' m') :
    Ev E v (j ∈ S) (sized 2) (ap .get c c') (m + m' + 2 * b + 2) := ev_get (f := fun j => j ∈ S) ⟨h.out⟩ h'
variable [hF : Fine F]
theorem few : F.N ≤ 128 := hF.out.2.2.1
theorem many_T : F.T ≤ 128 := hF.out.2.1.trans few
theorem one_le : 0 < F.N := by have := hF.out; unfold Form.Ok at this; omega
instance (priority := 1100) : Sized (.num F.G.N) 9 := wd_128 ▸ Range.sized_num few
instance (priority := 1100) : Sized (.num F.N) 9 := wd_128 ▸ Range.sized_num few
theorem party_size (i : Party F.G) : (code i).size ≤ 8 := size_member few i
/-- On (the table of named rows, i, j): the named key. -/
theorem named_made : Made 400 fun c => ∀ E (f : Party F.G → Party F.G → PairKey) u (i j : Party F.G), table zeroOr f u →
    Ev E (pair u (code (i, j))) (f i j) asCode c 10500 := by
  have s : (code (0 : PairKey)).size ≤ 258 := key_size _
  have : Sized (quote (code (0 : PairKey))) 258 := ⟨(size_quote _).trans_le s⟩
  apply Exists.intro
  refine ⟨fun E f u i j h => ?_, ?_⟩
  · exact ((ev_get (ev_fst h) (rd (r := sized 8) (x := i) (.comp .fst .snd) 3 ⟨rfl, party_size i⟩)).keep fun t p =>
      Ev.branch (e := f i j) (r := asCode) (p := t ≠ num 0) (ev_snd (r := fun _ y => y = t) (x := ()) rfl) (fun _ e => by simp [e])
        (fun e => ev_get (ev_load (N := 128) few (ev_snd (p.resolve_left fun x => e x.1))) (rd (r := sized 8) (x := j) (.comp .snd (.comp .snd .fst)) 5 ⟨rfl, party_size j⟩))
        fun e => (⟨_, _, run_quote E _ (code (0 : PairKey)), p.elim (fun x => by rw [x.2]; rfl) fun x => absurd (x.symm.trans (not_not.1 e)) (row_ne one_le _), s⟩ :
            Ev E _ (f i j) asCode _ 258)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
/-- On ((the public states, the secrets), i, j): the key that i holds for j. -/
theorem keyOf_made (named : Bool) : Made 1200 fun c => ∀ E W n m u A (s : Secrets F.G) w (i j : Party F.G), memory W n m u → Safe named A s w →
    Ev E (pair (pair u w) (code (i, j))) (s.pair m i j) asCode c 22000 := by
  have one {E W n m u w} {i j : Party F.G} (h : memory W n m u) : Ev E (pair (pair u w) (code (i, j))) (m.named i j) asCode
      (.comp (named_made (F := F)).code (.pair (.comp (nth 4) (.comp .fst .fst)) .snd)) 10520 :=
    (((ev_nth 4 (rd (E := E) (v := pair (pair u w) (code (i, j))) (.comp .fst .fst) 3 h) fun _ p => p.named).two (ev_snd (r := fun _ y => y = code (i, j)) (x := ()) rfl)).comp
      fun _ ⟨_, _, e, a, b⟩ => by subst e b; exact named_made.spec E _ _ i j a).le (by omega)
  cases named
  · apply Exists.intro
    refine ⟨fun E W n m u A s w i j h h' => ?_, ?_⟩
    · obtain ⟨p, e, hp⟩ : ∃ p, s.pair = (pairKey · p) ∧ table (table asCode) p (at' 1 w) := h'.src
      let v := pair (pair u w) (code (i, j))
      have I : Ev E v i (sized 8) _ _ := rd (.comp .fst .snd) 3 ⟨rfl, party_size i⟩
      have K : Ev E v j (sized 8) _ _ := rd (.comp .snd .snd) 3 ⟨rfl, party_size j⟩
      have I' : Ev E v i.val (sized 8) _ _ := ⟨I.out⟩
      have K' : Ev E v j.val (sized 8) _ _ := ⟨K.out⟩
      have P : Ev E v p (table (table asCode)) _ _ := rd (.comp (.comp .fst .snd) (.comp .snd .fst)) 7 hp
      rw [e]
      exact (ev_ite (ev_flag ((fixedSet_made F.N few F.C).spec E v) K) (fun _ => one h) fun _ =>
        Ev.branch (p := i.val ≤ j.val) (Range.ev_le I' K') (fun _ => test_zero) (fun l => by rw [min_eq_left (a := i) l, max_eq_right (a := i) l]; exact ev_get (ev_get P I) K)
          fun l => by rw [min_eq_right (a := i) (not_le.1 l).le, max_eq_left (a := i) (not_le.1 l).le]; exact ev_get (ev_get P K) I).le (by decide)
    · exact Sized.out.trans (by decide +kernel)
  · exact ⟨_, fun E W n m u A s w i j h h' => by rw [show s.pair = Mem.named from h'.src]; exact (one h).le (by decide), Sized.out.trans (by decide +kernel)⟩
variable {lo : (x : Bytes ⊕ Own F.G) → Prog Q R (Plain F.G x)} {ask : Code} {γ B : ℕ}
omit hF in
/-- A call of `G` on an input of at most B bits. -/
theorem ex_g (a : Asking J lo ask γ) {x : GIn F.G} (h : Ev lib v x (sized B) c m) :
    Ex lib 0 J v (lo (.inr (.g x))) (sized (α := x.Ans) (2 ^ 17)) (.comp ask (.pair (.num 1) (.pair (.num 1) c))) (m + toll γ (B + 2 ^ 10) + 70 * γ + B + 30) :=
  (Ex.from ((h.tag 1 (r' := fun _ w => w = code (.g x : Own F.G) ∧ w.size ≤ B + 3) (y := ()) fun _ u => by
      rw [u.1]; exact ⟨rfl, by have := u.2; rw [u.1] at this; change 2 + _ + 1 ≤ _; omega⟩).tag 1 (r' := fun _ w => w = code (.inr (.g x) : Bytes ⊕ Own F.G) ∧ w.size ≤ B + 6)
      (y := ()) fun _ u => ⟨by rw [u.1]; rfl, by have := u.2; change 2 + _ + 1 ≤ _; omega⟩) fun w u => by
    obtain ⟨rfl, l⟩ := u
    exact (a (.inr (.g x))).mono (fun _ _ => id) (show _ ≤ toll γ (B + 2 ^ 10) + 70 * γ + B + 16 by
      have := toll_mono γ (show (code (.inr (.g x) : Bytes ⊕ Own F.G)).size + 3 ≤ B + 2 ^ 10 by omega)
      have := long_le (g := γ) (code (.inr (.g x) : Bytes ⊕ Own F.G)); omega)).mono (fun _ _ => id) (by simp; omega)
abbrev pd (lo : (x : Bytes ⊕ Own F.G) → Prog Q R (Plain F.G x)) (k : PairKey) (x : Paired F.G) : Prog Q R x.Ans := lo (.inr (.g (.pair k x)))
abbrev pairedCode (F : Form) [Fine F] (named : Bool) (ask st ij x : Code) : Code :=
  .comp ask (.pair (.num 1) (.pair (.num 1) (.pair (.num 5) (.pair x (.comp (keyOf_made F named).code (.pair st ij))))))
/-- The price of a call on a pair key. -/
@[irreducible] def callFee (γ B : ℕ) : ℕ := toll γ (B + 2 ^ 10 + 270) + 70 * γ + B + 22400
theorem ex_pd (a : Asking J lo ask γ) {W k} {M : Mem F.G} {s : Secrets F.G} {u w} {i j : Party F.G} {x : Paired F.G} (hM : memory W k M u) (hs : Safe named A s w)
    (h : Ev lib v () (fun _ z => z = pair u w) c m) (h' : Ev lib v (i, j) asCode c' m') (h'' : Ev lib v x (sized B) c'' m'') :
    Ex lib 0 J v (pd lo (s.pair M i j) x) (sized (α := x.Ans) (2 ^ 17)) (pairedCode F named ask c c' c'') (m + m' + m'' + callFee γ B) := by
  have k := (h.two h').comp fun _ ⟨_, _, e, p, p'⟩ => by subst e p; rw [show _ = code (i, j) from p']; exact (keyOf_made F named).spec lib W k M u A s w i j hM hs
  exact (ex_g (x := .pair (s.pair M i j) x) (B := B + 270) a ((h''.two k).tag 5 fun _ ⟨_, _, e, p, p'⟩ => by
    subst e; rw [p.1, show _ = code _ from p']
    exact ⟨rfl, by have l : (code x).size ≤ B := p.1 ▸ p.2; have := key_size (s.pair M i j); change Nat.size 5 + 1 + ((code x).size + (code (s.pair M i j)).size + 1) + 1 ≤ _; rw [show Nat.size 5 = 3 by decide]; omega⟩)).mono
      (fun _ _ => id) (by rw [callFee, show B + 270 + 2 ^ 10 = B + 2 ^ 10 + 270 by omega, show Nat.size 5 = 3 by decide]; omega)
omit hF in
theorem callFee_le {W : ℕ} (h : B + 270 ≤ 2 * big W) : callFee γ B + 40000 + 100 * W ≤ hashFee γ (2 * big W) := by
  have := toll_mono γ (show B + 2 ^ 10 + 270 ≤ 2 * big W + 2 ^ 10 by omega); simp only [callFee, hashFee, big] at *; omega
end Cost.Flurry.Honest
