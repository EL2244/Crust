import Cost.Proof.Flurry.RealTools
import Cost.Proof.Control.Size
import Cost.Proof.Flurry.Looks
/-! # Flurry on the machine: the guards -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd ev_get ev_same)
open Cost.Nilas (ex_if ex_then code_pair code_of_sized dig_size)
open Cost.Nilas.Core (ev_ite sized_pair)
open Cost.Short (ev_both)
open Honest
variable {G : Setting} {Q σ α : Type} {R : Q → Type}

theorem test_then (p : Prop) (x : Act σ R α) (s : σ) : (test p >>= fun _ => x).run s = if p then x.run s else pure (none, s) := by
  rw [act_run_bind, test_run, LawfulMonad.pure_bind]; split_ifs <;> rfl
theorem fresh_iff (m : Mem G) (k : Key G) : (∀ e ∈ m.opened, e.2.1 = k.kid → e.2.2 = k.toOpening ∧ e.1 ≠ k.i) ↔
    (seen m k.kid = none ∨ seen m k.kid = some (some k.toOpening)) ∧ ¬ m.Opened k.kid k.i := by
  unfold seen Mem.Opened
  cases h : m.opened.find? (·.2.1 = k.kid) with
  | none =>
    have n : ∀ e ∈ m.opened, e.2.1 ≠ k.kid := by simpa using List.find?_eq_none.1 h
    exact ⟨fun _ => ⟨.inl rfl, fun ⟨o, u⟩ => n _ u rfl⟩, fun _ e u v => absurd v (n e u)⟩
  | some x =>
    have a := List.mem_of_find?_eq_some h; have b : x.2.1 = k.kid := by simpa using List.find?_some h
    simp only [Option.map_some, reduceCtorEq, false_or, Option.some.injEq]
    refine ⟨fun u => ⟨by rw [if_pos fun e v w => (u e v w).1.trans (u x a b).1.symm, (u x a b).1], fun ⟨o, v⟩ => (u _ v rfl).2 rfl⟩, fun ⟨u, v⟩ e w z => ?_⟩
    split_ifs at u with c
    exact ⟨(c e w z).trans (Option.some.inj u), fun i => v ⟨e.2.2, by rw [← i, ← z]; exact w⟩⟩
variable (F : Form) [hF : Fine F]
theorem guardCode : GuardCode F := fun k => by
  let stop : Code := .pair (.num 0) (.comp .snd .snd)
  let mem (j : ℕ) : Code := .comp (nth j) (.comp .fst .snd)
  let key : Code := .comp .fst (.comp .snd .fst)
  let ki (c : Code) : Code := .comp (.comp .fst .snd) c; let kid (c : Code) : Code := .comp (.comp .fst (.comp .snd .snd)) c
  let t₁ : Code := .ite (.ite (.ite (ap .get (mem 7) (kid (.comp .snd .fst))) (.num 0) (.num 1)) (.num 1) (ap .eq (ap .get (mem 7) (kid (.comp .snd .fst)))
    (.pair (.num 1) (.pair (.num 1) (.comp .fst (.comp .snd .fst)))))) (.ite (ap .get (mem 6) (.pair (ki (.comp .snd .fst)) (kid (.comp .snd .fst)))) (.num 0) (.num 1)) (.num 0)
  let t₂ : Code := ap .get (mem 8) (.pair (ki key) (.pair (.comp (.comp .fst .fst) key) (.pair (.comp (nth 2) .fst) (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) key))))
  let t₃ : Code := .ite (ap .get (mem 11) (.pair (ki key) (.comp .snd (.comp .snd (.comp .snd .fst))))) (.num 0) (.num 1)
  let t₄ : Code := .ite (ap .get (fixedSet_made F.N few F.C).code (.comp (nth 1) .fst)) (.num 1)
    (ap .get (mem 16) (.pair (kid (.comp .fst .fst)) (.pair (.comp (nth 1) .fst) (.pair (ki (.comp .fst .fst)) (.comp (nth 2) .fst)))))
  refine ⟨{ k with
      «open» := .ite t₁ k.open stop
      enter := .ite t₂ (.comp (.ite (.comp .fst .snd) (.ite (ap .get (.comp (mem 15) .fst) (.comp .snd (.comp .fst .snd))) stop .snd) .snd) (.pair .id k.enter)) stop
      reveal := .ite t₃ k.reveal stop
      take := .comp (.ite (.comp .fst .snd) (.pair (.pair (.num 1) (.ite (.comp .snd (.comp .fst .snd)) (.comp t₄ .fst) (.num 0))) (.comp .snd .snd)) .snd) (.pair .id k.take) },
    ?_, ?_, fun Q σ R J d S W η φ φ' P => ?_⟩
  · have : (fixedSet_made F.N few F.C).code.size ≤ 500 := Sized.out
    simp only [Codes.light, t₄, mem, ki, kid, nth, Code.size, Nat.size_one, Nat.size_zero]; omega
  · simp only [Codes.heavy, t₁, t₂, t₃, stop, mem, key, ki, kid, nth, Code.size, Nat.size_one, Nat.size_zero]; omega
  have wide : 2 ^ 19 ≤ big W := Nat.le_add_left ..
  have halt {β : Type} [Data β] {v u w : Val} {s : σ} {T : Rep σ} {b : ℕ} (h : T s w) (l : 1 ≤ b) : Ex lib 0 J (pair v (pair u w)) (pure ((none : Option β), s)) (res b T) stop 5 :=
    Nilas.ex_pure (ev_both (r := sized b) (rd (x := (none : Option β)) (.num 0) 1 ⟨rfl, l⟩) (rd (.comp .snd .snd) 3 h))
  have mm {n u} {m : Mem F.G} (h : memory W n m u) (v w : Val) : Ev lib (pair v (pair u w)) m (memory W n) (.comp .fst .snd) 3 := rd _ 3 h
  refine { P with
    offer := fun n m u grp i s w a b c e f => (P.offer n m u grp i s w a b c e f).mono (fun _ _ => id) (by omega)
    keep := fun n m u κ y r t sum s w a b c e f g h => (P.keep n m u κ y r t sum s w a b c e f g h).mono (fun _ _ => id) (by omega)
    commit := fun n m u y s w a b c e f => (P.commit n m u y s w a b c e f).mono (fun _ _ => id) (by omega)
    answer := fun n m u t y a ct t' e v β s w b c f g h i j l o => (P.answer n m u t y a ct t' e v β s w b c f g h i j l o).mono (fun _ _ => id) (by omega)
    give := fun n m u y j x s w a b c e f g => (P.give n m u y j x s w a b c e f g).mono (fun _ _ => id) (by omega)
    «open» := fun n m u o y s w a b c e f g h => ?_, enter := fun n m u κ y r t sum x s w a b c e f g h => ?_
    reveal := fun n m u t y z ct s w a b c e f g h i j l o => ?_, take := fun n m u y j x tag s w a b c e f g => ?_ }
  · let v := pair (code (o, y)) (pair u w)
    have K : Ev lib v y.kid (sized 514) (kid (.comp .snd .fst)) 9 := rd _ 9 ⟨rfl, dig_size _⟩
    have I : Ev lib v y.i (sized 8) (ki (.comp .snd .fst)) 7 := rd _ 7 ⟨rfl, Honest.party_size _⟩
    have o₁ : (code y.toOpening).size ≤ big W := by change (code y.toOpening).size + _ + 1 ≤ _ at f; omega
    have x := ev_get (ev_nth 7 (mm b _ _) fun _ p => p.seen) K
    have x₁ : Ev lib v (seen m y.kid = none) (sized 2) _ _ := inferInstance
    have x₂ := ev_same (p := seen m y.kid = some (some y.toOpening)) x (rd (r := sized (big W + 6)) (x := some (some y.toOpening)) (.pair (.num 1) (.pair (.num 1) (.comp .fst (.comp .snd .fst)))) 11
      ⟨rfl, by change 2 + (2 + (code y.toOpening).size + 1) + 1 ≤ _; omega⟩) ⟨code_inj, fun e => e ▸ rfl⟩
    have x₃ := (ev_get (ev_nth 6 (mm b _ _) fun _ p => p.opened) (sized_pair I K)).as (r' := sized 2) fun _ p => ⟨p, p ▸ Small.out _⟩
    have x₄ : Ev lib v (¬ m.Opened y.kid y.i) (sized 2) _ _ := inferInstance
    have x₅ : Ev lib v (seen m y.kid = none ∨ seen m y.kid = some (some y.toOpening)) (sized 2) _ _ := inferInstance
    change Ex _ _ _ _ ((test _ >>= fun _ => d.open m o y).run s) _ _ _
    rw [test_then]
    exact (ex_if ((inferInstance : Ev lib v ((seen m y.kid = none ∨ seen m y.kid = some (some y.toOpening)) ∧ ¬ m.Opened y.kid y.i) (sized 2) _ _).test (fresh_iff m y).symm)
      (fun _ => P.open n m u o y s w a b c e f g h) fun _ => (halt c (by decide)).mono (fun _ _ p => ⟨p.1, fun m' gr _ => P.mono _ _ _ _ _ _ p.2 (by omega) gr⟩) le_rfl).mono
      (fun _ _ => id) (by omega)
  · let v := pair (code (κ, y, r, t, sum, x)) (pair u w)
    have ds : (code y.ds).size ≤ big W := by
      change (code y.grp).size + ((code y.D).size + ((code y.ds).size + _ + 1) + 1) + 1 + _ + 1 ≤ _ at f; omega
    have gr : (code y.grp).size ≤ 514 := (bytes_size _).le.trans (by have := g.1; omega)
    have T := evMem (h := ev_nth 8 (mm b (code (κ, y, r, t, sum, x)) w) fun _ p => p.finished) (h' := sized_pair (rd (r := sized 8) (x := y.i) (ki key) 9 ⟨rfl, Honest.party_size _⟩)
      (sized_pair (rd (r := sized 514) (x := y.grp) (.comp (.comp .fst .fst) key) 9 ⟨rfl, gr⟩) (sized_pair (rd (r := sized (big W)) (x := r) (.comp (nth 2) .fst) 7 ⟨rfl, h⟩)
        (rd (r := sized (big W)) (x := y.ds) (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) key) 13 ⟨rfl, ds⟩))))
    change Ex _ _ _ _ ((test _ >>= fun _ => d.enter m κ y r t sum x >>= fun nu => test (nu ∉ m.invited) >>= fun _ => pure nu).run s) _ _ _
    rw [test_then, act_run_bind]
    refine (ex_if T (fun _ => ex_then (m' := 1200) (P.enter n m u κ y r t sum x s w a b c e f g h) fun z => ?_) fun _ => halt c (by decide)).mono (fun _ _ => id) (by omega)
    obtain ⟨⟨_ | nu, s'⟩, z, ⟨p, l⟩, p'⟩ := z
    · exact Ex.mono (Front.ex_zero' (k := 3) z.fst p (Nilas.ex_pure (ev_snd (r := res 600 (S n m)) ⟨⟨p, l⟩, p'⟩))) (fun _ _ => id) (by omega)
    · dsimp only; rw [test_then]
      have N := evMem (E := lib) (v := pair v z) (h := Short.ev_up (rd (mem 15) 35 b.invited (by simp only [mem, run, run_nth]; rfl)))
        (h' := rd (r := sized 514) (x := nu) (.comp .snd (.comp .fst .snd)) 5 ⟨congrArg Val.snd p, by rw [show z.fst.snd = code nu from congrArg Val.snd p]; exact dig_size _⟩)
      rw [show ∀ (a b : Prog Q R (Option Dig × σ)) i, @ite _ (nu ∉ m.invited) i a b = if nu ∈ m.invited then b else a from fun _ _ _ => by
        by_cases e : nu ∈ m.invited <;> simp [e]]
      exact (ex_pos (w := z.fst) (k := 3) rfl (by rw [p]; nofun) (ex_if N (fun _ => Nilas.ex_pure (ev_both (r := sized 600) (rd (x := none) (.num 0) 1 ⟨rfl, by decide⟩) (rd (.comp .snd .snd) 3 p')))
        fun _ => Nilas.ex_pure (ev_snd (r := res 600 (S n m)) ⟨⟨p, l⟩, p'⟩))).mono (fun _ _ => id) (by omega)
  · have T := (ev_get (ev_nth 11 (mm b (code (t, y, z, ct)) w) fun _ p => p.bound) (sized_pair (rd (r := sized 8) (x := y.i) (ki key) 9 ⟨rfl, Honest.party_size _⟩)
      (rd (r := sized (big W)) (x := ct) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, i⟩))).as (r' := sized 2) fun _ p => ⟨p, p ▸ Small.out _⟩
    change Ex _ _ _ _ ((test _ >>= fun _ => d.reveal m t y z ct).run s) _ _ _
    rw [test_then]
    exact (ex_if (inferInstance : Ev lib (pair (code (t, y, z, ct)) (pair u w)) (¬ m.Bound ct y.i) (sized 2) _ _) (fun _ => P.reveal n m u t y z ct s w a b c e f g h i j l o)
      fun _ => (halt c (by decide)).mono (fun _ _ p => ⟨p.1, fun m' gr _ => P.mono _ _ _ _ _ _ p.2 (by omega) gr⟩) le_rfl).mono (fun _ _ => id) (by omega)
  · let v := pair (code (y, j, x, tag)) (pair u w)
    have K : Ev lib v j (sized 8) (.comp (nth 1) .fst) 5 := rd _ 5 ⟨rfl, Honest.party_size _⟩
    have T : Ev lib v (j ∉ F.G.C → (y.kid, j, y.i, x) ∈ m.given) (sized 2) t₄ 300000 :=
      (Ev.branch (p := j ∈ F.C) (ev_flag ((fixedSet_made F.N few F.C).spec lib v) K) (fun _ => test_zero) (fun e => ev_true fun n => absurd e n) fun e =>
        (evMem (h := ev_nth 16 (mm b (code (y, j, x, tag)) w) fun _ p => p.given) (h' := sized_pair (rd (r := sized 514) (x := y.kid) (kid (.comp .fst .fst)) 9 ⟨rfl, dig_size _⟩)
          (sized_pair K (sized_pair (rd (r := sized 8) (x := y.i) (ki (.comp .fst .fst)) 7 ⟨rfl, Honest.party_size _⟩)
            (rd (r := sized (2 ^ 17)) (x := x) (.comp (nth 2) .fst) 7 ⟨rfl, g⟩))))).test ⟨fun h _ => h, fun h => h e⟩).le (by decide)
    change Ex _ _ _ _ ((d.take m y j x tag >>= fun o => pure (o ∧ (j ∉ F.G.C → (y.kid, j, y.i, x) ∈ m.given))).run s) _ _ _
    rw [act_run_bind]
    refine (ex_then (m' := 300100) (P.take n m u y j x tag s w a b c e f g) fun z => ?_).mono (fun _ _ => id) (by omega)
    obtain ⟨⟨_ | o, s'⟩, z, ⟨p, l⟩, p'⟩ := z
    · exact Ex.mono (Front.ex_zero' (k := 3) z.fst p (Nilas.ex_pure (x := ((none : Option Prop), s')) (ev_snd (r := res 10 (S n m)) ⟨⟨p, l⟩, p'⟩))) (fun _ _ => id) (by omega)
    · have O : Ev lib (pair v z) o (sized 2) (.comp .snd (.comp .fst .snd)) 5 := rd _ 5 ⟨congrArg Val.snd p, by rw [show z.fst.snd = code o from congrArg Val.snd p]; exact Small.out _⟩
      have T' := Short.ev_up (u := z) T
      exact (ex_pos (w := z.fst) (k := 3) rfl (by rw [p]; nofun) (Nilas.ex_pure (ev_both (r := sized 10)
        ((inferInstance : Ev lib (pair v z) (o ∧ (j ∉ F.G.C → (y.kid, j, y.i, x) ∈ m.given)) (sized 2) _ _).tag 1 fun _ e => ⟨by rw [e.1]; rfl, by have := e.2; change 2 + _ + 1 ≤ _; omega⟩)
        (rd (.comp .snd .snd) 3 p')))).mono (fun _ _ => id) (by rw [Nat.size_one]; omega)
end Cost.Flurry
