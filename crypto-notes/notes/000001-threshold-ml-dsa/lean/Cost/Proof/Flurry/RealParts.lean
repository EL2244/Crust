import Cost.Proof.Flurry.Real
/-! # Flurry on the machine: the parts of the parties' code, and the guards -/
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
open Cost.Range (rd up_num ev_load ev_get ev_same)
open Cost.Nilas (ex_if ex_then ex_pure code_pair code_some code_of_sized dig_size)
open Cost.Nilas.Core (ev_ite sized_pair)
open Cost.Short (ev_fst ev_up ev_both ev_ff ev_sf)
variable {α β σ Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {m m' n b : ℕ} {F : Form} [hF : Fine F]
  {lo : (x : Bytes ⊕ Own F.G) → Prog Q R (Plain F.G x)} {ask : Code} {γ W : ℕ} {named : Bool} {A : Mat} {M : Mem F.G} {s : Secrets F.G} {u w : Val}
attribute [local irreducible] hashFee

/-- On ((a number, anything), the public states, the secrets): the opening that the number holds. -/
theorem seed_made : Made 500 fun c => ∀ {G : Setting} named A (s : Secrets G) (o : ℕ) x u w W, Safe named A s w → (code o).size ≤ W →
    Ev lib (pair (pair (code o) x) (pair u w)) (some (s.seed o), s) (res 400 (Safe named A)) c (2 * W + 500) := by
  have z : (code (0 : Seed)).size ≤ 386 := Small.out _
  have : Sized (quote (code (0 : Seed))) 386 := ⟨(size_quote _).trans_le z⟩
  exact ⟨_, fun named A s o x u w W h l => (ev_both (r := sized 400) ((ev_zeroOr (ev_get (ev_nth 2 (rd (.comp .snd .snd) 3 h) fun _ p => p.seed)
    (rd (r := sized W) (.comp .fst .fst) 3 ⟨rfl, l⟩)) z octets_ne).tag 1 fun _ p => ⟨by rw [p]; rfl, by
      rw [p]; exact (Nat.succ_le_succ (Nat.add_le_add_left (Small.out (α := Seed) _) 2)).trans (by decide)⟩) (rd (.comp .snd .snd) 3 h)).le (by rw [Nat.size_one]; omega),
    Sized.out.trans (by decide +kernel)⟩
omit hF in
theorem enter_run (κ) (y : Key F.G) (r t sum x) : (((real A).via (toLow lo)).enter M κ y r t sum x).run s = ((share M κ y r t sum).via (toLow lo)).run s >>= fun z =>
    if z.1 = some x then (fun d => (some d, z.2)) <$> sample (unif Dig) else pure (none, z.2) := by
  have e := morph_via (σ := Secrets F.G) (toLow lo)
  change (Act.via _ (_ >>= _)).run s = _
  rw [e.bind, act_run_bind]
  refine congrArg _ (funext fun ⟨o, s'⟩ => ?_)
  cases o with
  | none => exact (if_neg nofun).symm
  | some a =>
    dsimp only
    rw [e.bind, e.test, act_run_bind, test_run, LawfulMonad.pure_bind]
    by_cases h : a = x
    · rw [if_pos h, if_pos (congrArg some h)]; rfl
    · rw [if_neg h, if_neg fun e => h (Option.some.inj e)]
/-- The tag on a note, from the parties that the two codes give. -/
theorem tag_ex (a : Asking J lo ask γ) (hM : memory W n M u) (hs : Safe named A s w) {y : Key F.G} {i j i' j' : Party F.G} {x : Note} {t : Val} {ci cj ci' cj' cx : Code}
    (h : Ev lib (pair (pair (code y) t) (pair u w)) i (sized 8) ci 10) (h' : Ev lib (pair (pair (code y) t) (pair u w)) j (sized 8) cj 10)
    (g : Ev lib (pair (pair (code y) t) (pair u w)) i' (sized 8) ci' 10) (g' : Ev lib (pair (pair (code y) t) (pair u w)) j' (sized 8) cj' 10)
    (hx : Ev lib (pair (pair (code y) t) (pair u w)) x (sized (2 ^ 17)) cx 10) : Ex lib 0 J (pair (pair (code y) t) (pair u w)) (pd lo (s.pair M i j) (.tag y.kid i' j' x)) (sized (α := Tag) (2 ^ 17))
      (pairedCode F named ask .snd (.pair ci cj) (.pair (.num 3) (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) (.pair ci' (.pair cj' cx))))) (hashFee γ (2 * big W) - 30000) :=
  have l := callFee_le (γ := γ) (W := W) (B := 2 ^ 17 + 600) (by simp only [big]; omega)
  (ex_pd (x := .tag y.kid i' j' x) (B := 2 ^ 17 + 600) a hM hs (rd .snd 1 rfl) (code_pair (code_of_sized h) (code_of_sized h')) ⟨((sized_pair (ev_num 3 3) (sized_pair
    (rd (r := sized 514) (x := y.kid) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 ⟨rfl, dig_size _⟩) (sized_pair g (sized_pair g' hx)))).as
      fun _ => sized_le (by decide)).out⟩).mono (fun _ _ => id) (by omega)
theorem fee_ge (γ W : ℕ) : 2 ^ 16 + 100 * W ≤ hashFee γ (2 * big W) := by unfold hashFee; simp only [big]; omega
end Cost.Flurry.Honest
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function Honest
open Cost.Nilas (lib world ex_if ex_then ex_pure code_pair code_some code_of_sized dig_size)
open Cost.Nilas.Core (nth ev_ite sized_pair)
open Cost.Range (toll toll_mono rd up_num ev_load ev_get ev_same)
open Cost.Short (ev_fst ev_up ev_both ev_ff ev_sf)
open Data (code)
variable (F : Form) [hF : Fine F]
attribute [local irreducible] hashFee
theorem realCode (named : Bool) : RealCode F named := fun ask => by
  have : Sized ask ask.size := ⟨le_rfl⟩
  let ki : Code := .comp .fst (.comp .snd (.comp .fst .fst)); let kj : Code := .comp .fst (.comp .snd .fst)
  let tag (a b x : Code) := pairedCode F named ask .snd (.pair ki kj) (.pair (.num 3) (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) (.pair a (.pair b x))))
  let k : Codes := ⟨.comp ask (.pair (.num 1) (.pair (.num 1) .fst)), .comp ask (.pair (.num 0) .fst), .snd, (offer_made F named ask).code, seed_made.code, (share_made F named ask).code,
    .comp (.ite (ap .eq (.comp .fst .snd) (.pair (.num 1) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))))))
        (.comp (.pair (.pair (.num 1) .snd) (.comp (.comp .snd .snd) .fst)) (.pair .id (bytes_fixed 64).code)) (.pair (.num 0) (.comp .snd .snd)))
      (.pair .id (.comp (share_made F named ask).code (.pair (.pair (.comp (nth 0) .fst) (.pair (.comp (nth 1) .fst) (.pair (.comp (nth 2) .fst) (.pair (.comp (nth 3) .fst) (.comp (nth 4) .fst))))) .snd))),
    (commit_made F named ask).code, seed_made.code, (answer_made F named ask).code,
    .comp (.pair (.pair (.num 1) .snd) (.comp (.comp .snd .snd) .fst)) (.pair .id (tag ki kj (.comp .snd (.comp .snd .fst)))),
    .comp (.pair (.pair (.num 1) (ap .eq .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) (.comp .snd (.comp .snd .fst)))
      (.pair .id (tag kj ki (.comp .fst (.comp .snd (.comp .snd .fst)))))⟩
  have hN := few (F := F)
  refine ⟨k, .pair (.comp .snd .fst) (.pair (.comp (upToBy (.num F.G.N) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp (Range.loaded F.G.N (ap .get (.comp .snd .fst) .snd)) .fst))))
    (.pair .id (Range.loaded F.G.N .snd))) (.num 0)), Safe named, ?_, ?_, Sized.out.trans (by decide +kernel), fun a u p h => ?_, fun Q R J lo γ A W a => ?_⟩
  · simp only [Codes.light, k, tag, ki, kj]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out) Sized.out).trans (by norm_num [size_log]; omega)
  · have : Sized (bytes_fixed 64).code 600 := ⟨Sized.out.trans (by decide +kernel)⟩
    simp only [Codes.heavy, k]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out) Sized.out) Sized.out) Sized.out).trans
      (by norm_num [size_log]; omega)
  · have t := (ev_load (N := 128) hN (ev_snd (E := lib) (v := u) (r := asCode) (x := p) rfl)).keep fun z q => evTable (N := 128) (hn := up_num hN) (s := fun _ => table asCode) (f := p)
      (h := fun j => ev_load (N := 128) hN (ev_get (ev_sf q) (held_party hN j)))
    refine ((((rd (E := lib) (v := pair u (code p)) (.comp .snd .fst) 3 h.2).two (t.two (rd (r := fun _ z => z = num 0) (x := ()) (.num 0) 1 rfl))).as
      fun _ ⟨_, _, e, a, _, _, e', b, d⟩ => ?_).le (n := 2 ^ 22) (by decide +kernel) :)
    subst e e' d
    refine ⟨a, ?_, fun _ => .inl ⟨get_zero _, rfl⟩, fun _ => (get_zero _).symm ▸ five_zero, fun _ => (get_zero _).symm ▸ five_zero⟩
    cases named
    exacts [⟨p, rfl, b⟩, rfl]
  have ge := fee_ge γ W
  have up {n : ℕ} (l : n ≤ 2 ^ 37 + hashFee γ (2 * big W)) : n ≤ 2 ^ 37 + (F.N + 1) * hashFee γ (2 * big W) := l.trans (by rw [Nat.add_mul]; omega)
  have ki' {y : Key F.G} {t u w} : Ev lib (pair (pair (code y) t) (pair u w)) y.i (sized 8) ki 10 := (rd ki 7 ⟨rfl, Honest.party_size _⟩).le (by decide)
  have kj' {y : Key F.G} {j : Party F.G} {t u w} : Ev lib (pair (pair (code y) (pair (code j) t)) (pair u w)) j (sized 8) kj 10 := (rd kj 5 ⟨rfl, Honest.party_size _⟩).le (by decide)
  refine ⟨fun x y l => ?_, fun _ _ _ _ _ _ h _ _ => h, fun n m x s w h => ?_, fun n m y s w h => ?_, fun n m x d s w h => (ev_snd h).le (by unfold hashFee; omega),
    fun n m u grp i s w l hM h hg _ => (offer_made F named ask).spec Q R J lo γ W n A m s u w grp i a l hM h hg,
    fun n m u o y s w _ _ h l _ _ _ => (ex_pure (seed_made.spec named A s o _ u w W h l)).mono (fun _ _ p => ⟨p.1, fun _ _ _ => p.2⟩) (up (by omega)),
    fun n m u κ y r t sum s w _ hM h l _ hy hr => ((share_made F named ask).spec Q R J lo γ W n A m s u w κ y r t sum a hM h l hy hr).mono (fun _ _ => id) (by omega),
    fun n m u κ y r t sum x s w _ hM h l _ hy hr => ?_,
    fun n m u y s w l hM h _ _ => ((commit_made F named ask).spec Q R J lo γ W n A m s u w y a l hM h).mono (fun _ _ => id) (up (by omega)),
    fun n m u o y _ _ s w _ _ h l _ _ _ _ _ _ _ => (ex_pure (seed_made.spec named A s o _ u w W h l)).mono (fun _ _ p => ⟨p.1, fun _ _ _ => p.2⟩) (up (by omega)),
    fun n m u t y b ct t' e v β s w _ hM h l _ _ hb _ he => ((answer_made F named ask).spec Q R J lo γ W n A m s u w t y b ct t' e v β a hM h l hb he).mono (fun _ _ => id) (by omega),
    fun n m u y j x s w _ hM h _ _ l => ?_, fun n m u y j x t s w _ hM h _ _ l => ?_⟩
  · have := toll_mono γ (show x + 2 ^ 10 ≤ y + 2 ^ 10 by omega); unfold hashFee; omega
  · rw [show ((real A).via (toLow lo)).g x s = lo (.inr (.g x)) from Common.via_call ..]
    exact (ex_g a (rd (r := sized (code x).size) .fst 1 ⟨rfl, le_rfl⟩)).mono (fun _ _ => id) (by unfold hashFee; omega)
  · rw [show ((real A).via (toLow lo)).h y s = lo (.inl y) from Common.via_call ..]
    have := long_le (g := γ) (code (.inl y : Bytes ⊕ Own F.G))
    have e : (code (.inl y : Bytes ⊕ Own F.G)).size = 1 + (code y).size + 1 := rfl
    have := toll_mono γ (show (code (.inl y : Bytes ⊕ Own F.G)).size + 3 ≤ (code y).size + 2 ^ 10 by omega)
    exact ((a (.inl y)).after (k := 3) rfl).mono (fun r _ p => ⟨p.1, p.1 ▸ (out_size r).le⟩) (by unfold hashFee; omega)
  · rw [enter_run]
    refine (ex_then (((share_made F named ask).spec Q R J lo γ W n A m s u w κ y r t sum a hM h l hy hr).after (k := 41) rfl) fun z => ex_if
      ((ev_same (p := z.a.1 = some x) (rd (r := sized 300) (x := z.a.1) (.comp .fst .snd) 3 z.ok.1) (sized_pair (ev_num 1 2) (rd (r := sized 258) (x := x)
        (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) 13 ⟨rfl, key_size x⟩)) ⟨fun e => code_inj (α := Option Tag) e, fun e => e ▸ rfl⟩))
      (fun _ => some_state ((bytes_fixed 64).spec lib 0 Q R J _) (fun d => by have := dig_size d; omega) (rd (.comp .snd .snd) 3 z.ok.2))
      fun _ => ex_pure (ev_both (r := sized 600) (rd (x := none) (.num 0) 1 ⟨rfl, by decide⟩) (rd (.comp .snd .snd) 3 z.ok.2))).mono (fun _ _ => id) ?_
    rw [show wd 64 = 8 by decide +kernel]; omega
  · exact (some_state (tag_ex a hM h ki' kj' ki' kj' ((rd (.comp .snd (.comp .snd .fst)) 5 ⟨rfl, l⟩).le (by decide))) (fun d => by have := key_size d; omega)
      (rd (.comp .snd .snd) 3 h)).mono (fun _ _ => id) (by omega)
  · change Ex _ _ _ _ ((fun d : Tag => (some (d = t), s)) <$> pd lo (s.pair m y.i j) (.tag y.kid j y.i x)) _ _ _
    exact (Ex.mapBy (f := fun d : Tag => (some (d = t), s)) (tag_ex (y := y) (t := code (j, x, t)) a hM h ki' kj' kj' ki' ((rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, l⟩).le (by decide))) fun d =>
      ev_both (x := some (d.a = t)) (r := sized 10) ((ev_same (p := d.a = t) (ev_snd (r := sized 258) ⟨d.ok.1, d.ok.1 ▸ key_size _⟩) (rd (r := sized 258) (x := t)
        (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 ⟨rfl, key_size t⟩) ⟨code_inj, fun e => congrArg code e⟩).tag 1 fun _ p => ⟨by rw [p.1]; rfl, by
          have := p.2; change 2 + _ + 1 ≤ _; omega⟩) (rd (.comp .snd (.comp .snd .fst)) 5 h)).mono (fun _ _ => id) (by rw [Nat.size_one]; omega)
end Cost.Flurry
