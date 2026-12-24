import MoulinHelped.Counted.Proof.Programs.LateGate
import MoulinHelped.Counted.Proof.Programs.WireLong
import MoulinHelped.Counted.Proof.Programs.WirePut
import MoulinHelped.Proof.LinkKeepReply
open Cost Shared.Gauss Moulin MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' : Code} {a m m' β π : ℕ} {l : Link G}

theorem evUnit : Ev E v () any (.num 0) 1 := ⟨_, _, rfl, trivial, le_rfl⟩
theorem evFlag (b : Bool) : Ev E v b (sized 2) (.num b.toNat) 2 := ⟨Val.num b.toNat, _, rfl, by cases b <;> exact ⟨rfl, by decide⟩, by cases b <;> decide⟩
theorem evHalf (b : Bool) {x : Vals} {n N : ℕ} {d j} (hn : Ev E v n (upto N) d j) (hN : N ≤ 16384) (h : Ev E v x vals c m) :
    Ev E v (pack [(b, n)] x) (sized 720898) (.comp Byte.packBy_made.code (.pair (.pair (.pair (.num b.toNat) d) (.num 0))
      (fill d (.comp (.pair .fst .snd) (ap .get (.comp c .fst) .snd))))) (2 * j + N * (m + 200) + 2 ^ 31) :=
  (evPackOne (y := x) (m := m + 70) (evFlag b) hn hN (fun i _ => (evRead (f := x) (r := twin) (h.inRound.as fun _ u => u.1.1)
    (ev_snd (r := sized 24) (sized_le (by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by omega))) (upto_sized i.ok)))).le (by omega))
    fun _ _ => by cases b <;> rfl).le (by nlinarith)
def tryBytes (ts : List ℕ) (x : Vals) (τ : ℕ) (y : Chal) : Bytes := le 1 τ ++ pickBytes y ++
  pack [(false, 128)] (ofP fun n => (nth (Shared.Gauss.times y (conj y)) n : ℤ)) ++ pack [(true, 1536)] (skip (0, 1536 * ts.idxOf τ) x)
theorem try_length (ts x τ y) : (tryBytes ts x τ y).length = 5377 := by
  simp only [tryBytes, List.length_append, Byte.pack_length _ _, Byte.le_length, pick_length]; rfl
theorem try_made : Made (2 ^ 16) fun g => ∀ E (z : _root_.Cost.Held (_root_.Cost.both (_root_.Cost.both (many (sized (α := ℕ) 9) (2 ^ 13)) vals) (_root_.Cost.both (upto 32) chal))),
    Ev E z.w (tryBytes z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (sized 43018) g (9 * 2 ^ 29) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have T := ((evBoth ((inferInstance : Ev E z.w z.a.2.2 chal _ _).as (r' := table (sized 5)) fun _ u => u.1)
      evUnit).comp (Late.square_made.spec E _)).comp (Late.lifted_made.spec E _)
    apply Ev.le
    · apply T.keep; intro u hu
      have I : Ev E (pair z.w u) (z.a.1.1.idxOf z.a.2.1) (upto (2 ^ 13)) _ _ :=
        Ev.wantCode.upto (List.idxOf_le_length.trans z.ok.1.1.1)
      apply I.keep; intro o ho; have : Has _ _ o := ⟨ho⟩
      have A := evPackOne (E := E) (v := pair (pair z.w u) o) (N := 128) (x := ofP fun n => (nth (Shared.Gauss.times z.a.2.2 (conj z.a.2.2)) n : ℤ))
        (y := ofP (nth fun j => (Shared.Gauss.times z.a.2.2 (conj z.a.2.2) j : Fp))) (evFlag false) (ev_upto (by decide)) (by decide) (fun i _ =>
          ev_pair (evRead (r := fp) (⟨_, _, rfl, hu, le_rfl⟩ : Ev E (pair (pair (pair z.w u) o) i.w) _ (table fp) (.comp .snd (.comp .fst .fst)) 5)
            (ev_snd (r := sized 9) (sized_le (by decide +kernel) (upto_sized i.ok)))) Ev.blank) fun i q => by
          simp only [ofP, nth, dif_pos (show i < 256 by omega), Bool.false_eq_true, if_false]
      have B := evPackOne (E := E) (v := pair (pair z.w u) o) (N := 1536) (x := skip (0, 1536 * z.a.1.1.idxOf z.a.2.1) z.a.1.2)
        (y := fun i => z.a.1.2 (1536 * z.a.1.1.idxOf z.a.2.1 + i)) (evFlag true) (ev_upto (by decide)) (by decide) (fun i _ =>
          evRead (f := z.a.1.2) (r := twin) ((inferInstance : Ev E _ z.a.1.2 vals _ _).as fun _ u => u.1.1) Ev.wantCode) fun _ _ => rfl
      exact evShort (y := tryBytes ..) (by unfold tryBytes; exact Ev.wantCode) (by rw [try_length])
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def triesBytes (ts : List ℕ) (x : Vals) (y : ℕ → Option Chal) : Bytes := (List.range 32).flatMap fun τ => (y τ).elim [] fun z => tryBytes ts x τ z
theorem tries_made : Made (2 ^ 16 + 2 ^ 12) fun g => ∀ E (z : _root_.Cost.Held (_root_.Cost.both (_root_.Cost.both (many (sized (α := ℕ) 9) (2 ^ 13)) vals) (table (maybe chal)))),
    Ev E z.w (triesBytes z.a.1.1 z.a.1.2 z.a.2) (sized (2 ^ 21)) g (2 ^ 37 + 2 ^ 35) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have := fun (i : _root_.Cost.Held (upto 32)) (x : _root_.Cost.Held chal) => call2 (f := fun (p : _ × _) (q : _ × _) => tryBytes p.1 p.2 q.1 q.2) (try_made.spec E)
      (⟨_, _, rfl, z.ok.1, le_rfl⟩ : Ev E (pair (pair z.w i.w) x.w) z.a.1 (_root_.Cost.both (many (sized 9) (2 ^ 13)) vals) (.comp .fst (.comp .fst .fst)) 5)
      (evBoth (⟨_, _, rfl, i.ok, le_rfl⟩ : Ev E (pair (pair z.w i.w) x.w) i.a (upto 32) (.comp .snd .fst) 3) (ev_snd x.ok))
    apply Ev.le
    · unfold triesBytes; exact Ev.within Ev.wantCode (by decide +kernel)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem facts_eq (d : Vals) (ts : Bytes) (x : Vals) (y : Step) : factsOf d ts x y = (gvOf y).elim [] fun y =>
    triesBytes (ts.map (·.val)) x y ++ maskBytes d := by cases y <;> rfl
abbrev noted' : _root_.Cost.Rep Bytes := sized (2 ^ 21 + 2)
theorem factsOf_made : Made (2 ^ 17) fun g => ∀ E (z : _root_.Cost.Held (_root_.Cost.both (_root_.Cost.both masking picking) (_root_.Cost.both vals step))),
    Ev E z.w (factsOf z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) noted' g (2 ^ 38) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · apply Ev.le
    · apply evShort (a := 2 ^ 22) (e := by have := Linking.Keep.facts_short z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2; omega)
      rw [facts_eq]
      apply evElim' inferInstance (Ev.within inferInstance (by decide)); intro y
      have T : Ev E (pair z.w y.w) (z.a.1.2.map (·.val)) (many (sized 9) (2 ^ 13)) _ _ :=
        ((inferInstance : Ev E (pair z.w y.w) z.a.1.2 picking _ _).comp fun u g => cells_made.spec E _ _ u (by decide) g).as
          fun _ g => g.1.le (by have := (sized_pack.1 z.ok.1.2).2; rw [List.length_map]; omega)
      have A := call2 (f := fun (p : _ × _) q => triesBytes p.1 p.2 q) (tries_made.spec E)
        (evBoth T (inferInstance : Ev E (pair z.w y.w) z.a.2.1 vals _ _)) (ev_snd y.ok)
      have B : Ev E (pair z.w y.w) (maskBytes z.a.1.1) (sized (2 ^ 17)) _ _ := inferInstance
      exact Ev.within Ev.wantCode (by decide +kernel)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def cellRow (r : Row) (x : Fp) : Bytes := ((List.range 120).map fun j => [Fin.ofNat 256 (if Admitted r x j then 1 else 0)]).flatten
theorem cells_eq (t : Task G) (p y : Bytes) : cellsOf t p y =
    (List.range (p.length / 256)).flatMap fun i => cellRow t.row (unpack [(false, p.length / 256)] y i).1 := by
  refine congrArg (List.flatMap · _) (funext fun i => ?_)
  rw [cellRow, ← List.flatMap_def, ← List.map_eq_flatMap]; exact List.map_congr_left fun j _ => by split_ifs <;> rfl
theorem cellRow_length (r x) : (cellRow r x).length = 120 := by rw [cellRow, ← List.flatMap_def, ← List.map_eq_flatMap]; simp
theorem cellRow_made : Made (2 ^ 15) fun g => ∀ E (z : _root_.Cost.Held (_root_.Cost.both row fp)), Ev E z.w (cellRow z.a.1 z.a.2) (sized 962) g (2 ^ 25) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have := fun j : _root_.Cost.Held (upto 120) => (evBoth (⟨_, _, rfl, z.ok.1, le_rfl⟩ : Ev E (pair z.w j.w) z.a.1 row (.comp .fst .fst) 3)
      (evBoth (⟨_, _, rfl, z.ok.2, le_rfl⟩ : Ev E (pair z.w j.w) z.a.2 fp (.comp .snd .fst) 3) (evBoth (ev_snd (r := sized 8)
        (sized_le (by decide +kernel) (upto_sized j.ok))) evUnit))).comp (Late.admitted_made.spec E z.a.1 z.a.2 j.a)
    apply Ev.le
    · exact evShort (y := cellRow ..) (by unfold cellRow; exact Ev.wantCode) (by rw [cellRow_length])
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def cellRows (r : Row) (n : ℕ) (x : Vals) : Bytes := (List.range n).flatMap fun i => cellRow r (x i).1
theorem cellRows_made : Made (2 ^ 16) fun g => ∀ E (z : _root_.Cost.Held (_root_.Cost.both (_root_.Cost.both row (upto 32)) vals)),
    Ev E z.w (cellRows z.a.1.1 z.a.1.2 z.a.2) (sized (2 ^ 15)) g (2 ^ 31) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have := fun i : _root_.Cost.Held (upto 32) => call2 (f := cellRow) (cellRow_made.spec E) (Ev.want (E := E) (v := pair z.w i.w) (e := z.a.1.1) (r := row))
      (Ev.want (e := (z.a.2 i.a).1) (r := fp))
    apply Ev.le
    · unfold cellRows; exact Ev.within Ev.wantCode (by decide +kernel)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def thirdOf (r : Row) (n : ℕ) (x u : Vals) : Bytes := pack [(false, n)] x ++ cellRows r n u ++ pack [(true, 8 * n)] x
theorem thirdOf_made : Made (2 ^ 16 + 2 ^ 14) fun g => ∀ E (z : _root_.Cost.Held (_root_.Cost.both (_root_.Cost.both row (upto 32)) (_root_.Cost.both vals vals))),
    Ev E z.w (thirdOf z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) noted' g (2 ^ 33) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have n32 : z.a.1.2 ≤ 32 := z.ok.1.2.2
    have A := evHalf (E := E) (v := z.w) false (x := z.a.2.1) (n := z.a.1.2) (N := 32) inferInstance (by decide) inferInstance
    have B := evHalf (E := E) (v := z.w) true (x := z.a.2.1) (n := 8 * z.a.1.2) (N := 256) (Ev.wantCode.upto (by omega)) (by decide) inferInstance
    have R := call2 (f := fun (p : Row × ℕ) x => cellRows p.1 p.2 x) (cellRows_made.spec E) (inferInstance : Ev E z.w z.a.1 (_root_.Cost.both row (upto 32)) _ _)
      (inferInstance : Ev E z.w z.a.2.2 vals _ _)
    apply Ev.le
    · unfold thirdOf; exact Ev.within Ev.wantCode (by decide +kernel)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem later_eq (x : Vals) (y : Bytes) : l.later x y = if l.n = l.start + 1 then
    thirdOf l.task.row (l.picks.length / 256) x (unpack [(false, l.picks.length / 256)] y) else pack [(false, 4 * min l.live 32)] x := by
  simp only [Link.later, cells_eq, thirdOf, cellRows]
theorem evOneForm {n : ℕ} (h : Ev E v n (upto 32) c m) : Ev E v [(false, n)] (hefty 1) (.pair (.pair (.num 0) c) (.num 0)) (2 + m + 1 + 1 + 1) :=
  (((evFlag false).two h).two evEnd).as (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, p, q⟩, rfl⟩
    have : n ≤ 32 := q.2
    refine ⟨⟨many.cons (k := 5) ⟨p, q.1, q.2.trans (by decide)⟩ (many_nil.2 rfl), by simp, by simp; unfold long; omega⟩, ?_⟩
    have := Byte.lots_spec n; rw [Byte.heft_one]; dsimp only at *; omega)
variable (k)
theorem later_makes : Makes k (2 ^ 17) (fun β => _root_.Cost.both (wl (G := G) β) (_root_.Cost.both vals (sized (α := Bytes) β))) (fun x => x.1.later x.2.1 x.2.2)
    (fun _ _ => noted') ⟨2 ^ 34, 2 ^ 8, 0, 4, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have n32 : x.1.picks.length / 256 ≤ 32 := by
      have : 8 * x.1.picks.length + 2 ≤ 2 ^ 16 + 2 := (sized_pack.1 h.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2
      omega
    have N := (Ev.wantCode (E := E) (v := w) (e := x.1.picks.length / 256)).upto n32
    have F := evOneForm N
    have U : Ev E w (unpack [(false, x.1.picks.length / 256)] x.2.2) vals _ _ := inferInstance
    have A := call2 (f := fun (p : Row × ℕ) (y : Vals × Vals) => thirdOf p.1 p.2 y.1 y.2) (thirdOf_made.spec E)
      (evBoth (inferInstance : Ev E w x.1.task.row row _ _) N) (evBoth (inferInstance : Ev E w x.2.1 vals _ _) U)
    have B := (evHalf (E := E) (v := w) false (x := x.2.1) (n := 4 * min x.1.live 32) (N := 128)
      (Ev.wantCode.upto (by omega)) (by decide) Ev.want).within (b := 2 ^ 21 + 2) (by decide)
    apply Ev.le
    · exact (Ev.wantCode (e := x.1.n = x.1.start + 1)).branch (fun _ => test_zero) (fun e => evEq ((later_eq ..).trans (if_pos e)) A)
        fun e => evEq ((later_eq ..).trans (if_neg e)) B
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem decoded_makes : Makes k (2 ^ 15) (fun β => such (_root_.Cost.both (task (G := G)) (sparse (G := G) 0 vals)) fun x => Brief x.2)
    (fun x => decoded x.1 x.2) (fun _ _ => masking) ⟨9 * 2 ^ 38, 0, 0, 260, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have ok := h.1.1.2.1
    have T : ∀ u, Ev E (pair w u) x.2 (table (short 91181)) (.comp .snd (.comp .snd .fst)) 5 := fun u =>
      let ⟨_, _, _, p, _⟩ := h.1.2; ⟨_, _, rfl, fun j => ⟨(p j).1, h.2 j⟩, le_rfl⟩
    have := fun z : _root_.Cost.Held (seat (G := G)) => evRead (x := z.a) (T z.w) (ev_snd z.ok)
    have F := ev_fitShort (E := E) (v := w) (k := 256) (N := 91181) (f := x.1.f) (y := x.2) (.sort x.1.parties) (((Fair.ok (G := G)).2 _).1.injOn.mono (coe_subset.2 ok.1))
      (fun a _ => point_le a) (by have := task_f ok; omega) (by decide) ev_into
    have f63 : x.1.f ≤ 63 := (inferInstance : Ev E w x.1.f (upto 63) _ _).most
    apply Ev.le
    · beta_reduce
      have e : decoded x.1 x.2 = (fit G.point x.1.parties x.1.f x.2).elim 0 fun y n => y (n % (x.1.f + 1)) (n / (x.1.f + 1)) := by
        unfold decoded; cases fit G.point x.1.parties x.1.f x.2 <;> rfl
      rw [e]; apply evElim' F evNoMask; intro z
      apply (inferInstance : Ev E (pair w z.w) x.1.f (upto 63) _ _).keep; intro u hu
      refine' (ev_lower (N := 2816) (f := fun n => (z.a (n % (x.1.f + 1)) (n / (x.1.f + 1))).1) (r := fp) (ev_upto (by decide)) fun i _ => ?_).comp (mask_made.spec E _)
      have : Ev E (pair (pair (pair w z.w) u) i.w) x.1.f (sized (wd 63)) (.comp .snd .fst) 3 := ⟨_, _, rfl, upto_sized hu, le_rfl⟩
      have A : Ev E (pair (pair (pair w z.w) u) i.w) (i.a % (x.1.f + 1)) (sized 14) _ _ := Ev.within Ev.wantCode (by decide +kernel)
      have B : Ev E (pair (pair (pair w z.w) u) i.w) (i.a / (x.1.f + 1)) (sized 14) _ _ := Ev.within Ev.wantCode (by decide +kernel)
      have C := (⟨_, _, rfl, z.ok, le_rfl⟩ : Ev E (pair (pair (pair w z.w) u) i.w) z.a (lower (x.1.f + 1) (short 91181)) (.comp .snd (.comp .fst .fst)) 5).op .get
        (z := z.a (i.a % (x.1.f + 1))) (r'' := table twin) (k := 28) A fun _ _ p q =>
          ⟨q.1 ▸ (p _ (Nat.mod_lt _ (Nat.succ_pos _))).1.1, Nat.mul_le_mul_left 2 q.2⟩
      exact (evRead C B).comp (c' := .fst) (m' := 1) fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
