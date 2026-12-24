import MoulinMajority.Counted.Proof.Coordinator.EndFold
import MoulinMajority.Counted.Proof.Coordinator.EndSeed
import MoulinMajority.Counted.Proof.Programs.FillDraw
import MoulinMajority.Counted.Proof.Programs.SafeArc
open Cost Moulin MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe (exLe exMap exMapM exAs exSeq exPure evLooks looks lookup_zip uses_made evPair size_lit)
variable {G : Setup} (k : Kit G) {E : Library} {v : Val} {c : Code} {m : ℕ}

abbrev column : _root_.Cost.Rep (Fin (2 ^ 21) → Twin) := fits (2 ^ 29) (table twin)
theorem twinOf_eq (s s' : Stream) : twinOf s s' = fun n => ((draws s false n : Fp), (draws s' true n : Fq)) := by
  funext n; simp only [twinOf, draws, modulus, if_true, Bool.false_eq_true, if_false]
theorem evCast {x y : Drawn} {c' m'} (h : Ev E v x Programs.drawn c m) (h' : Ev E v y Programs.drawn c' m') :
    Ev E v (fun n => ((x n : Fp), (y n : Fq))) column (.comp Safe.cast_made.code (.pair c c')) (m + m' + 1 + 7140000000 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, p, q⟩ => e ▸ Safe.cast_made.spec E x y u w p q
def oneOn (x : Bytes × StreamId) : Acts G Stream := x.2.input.elim (pure 0) fun y => gLow y.1 (x.1 :: y.2)
def drawOn (x : Bytes × StreamId) : Acts G Drawn := x.2.input.elim (pure 0) fun y => (draws · x.2.2.1) <$> gLow y.1 (x.1 :: y.2)
theorem draw_on (x : Bytes × StreamId) : (draws · x.2.2.1) <$> oneOn (G := G) x = drawOn x := by
  unfold oneOn drawOn; cases x.2.input
  exacts [congrArg Prog.ret (draws_zero _), rfl]
def reads (u : Use) (b : Bool) : ℕ := (StreamId.input (u, b, 0, 0)).isSome.toNat
def perDraw (φ : Fees) : ℕ := 9430000100 + 2 ^ 24 + 2 ^ 14 + φ.sec
theorem reads_sum : (uses.map fun u => reads u false + reads u true).sum = 42 := by
  rw [uses, Finset.sum_map_toList]; decide +kernel
theorem reads_some {x : StreamId} {y} (e : x.input = some y) : reads x.1 x.2.1 = 1 := by
  obtain ⟨_ | _ | _ | _ | _, _ | _, _⟩ := x <;> first | rfl | cases e
theorem drawOn_made : Made (2 ^ 12 + 2 ^ 11) fun g => ∀ (G : Setup) E δ β φ (x : Bytes × StreamId) w, _root_.Cost.both short (sized 52) x w →
    _root_.Cost.Ex E δ (wiredPort (G := G) β φ) w (drawOn x) Programs.drawn g (2 ^ 14 + reads x.2.1 x.2.2.1 * perDraw φ) := by
  apply Exists.intro; refine ⟨fun G E δ β φ x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have A := (Ev.want (E := E) (v := w) (e := x.2.input) (r := maybe (_root_.Cost.both named (many (sized 98) 4)))).as
      (r' := maybe fun y u => _root_.Cost.both named (many (sized 98) 4) y u ∧ x.2.input = some y) (e' := x.2.input) fun u g => by
        cases e : x.2.input <;> rw [e] at g
        exacts [g, ⟨g.1, g.2, rfl⟩]
    apply exLe
    · exact Ex.elim (f := fun _ => Programs.drawn) (e := ⟨rfl⟩) (r₁ := Programs.drawn) (h := A)
        (h' := exPure ⟨num 0, 1, (rfl : run E (.num 0) _ = _), ⟨fun i => by rw [get_zero]; exact ⟨rfl, by decide⟩, by decide⟩, le_rfl⟩)
        (n'' := reads x.2.1 x.2.2.1 * perDraw φ) (h'' := fun y =>
          have : Has (_root_.Cost.both named (many (sized 98) 4)) y.a y.w := ⟨y.ok.1⟩
          exLe (exMap (exG Ev.want inferInstance (by norm_num)) fun z => ev_drawn (ev_snd z.ok) (Ev.wantCode (e := x.2.2.1)))
            (by rw [reads_some y.ok.2, perDraw]; norm_num [wd_eq, size_lit]; omega))
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
def arcOn (x : Bytes × Fin (2 ^ 16) × Fin (2 ^ 16)) : Acts G PairStreams := (fun v u => v.getD (uses.idxOf u) 0) <$> uses.mapM fun u =>
  twinOf <$> oneOn (x.1, u, false, x.2) <*> oneOn (x.1, u, true, x.2)
theorem twin_on (y : Bytes) (u z) : twinOf <$> oneOn (G := G) (y, u, false, z) <*> oneOn (y, u, true, z) =
    (fun a b n => ((a n : Fp), (b n : Fq))) <$> drawOn (y, u, false, z) <*> drawOn (y, u, true, z) := by
  simp only [← draw_on, seq_eq_bind_map, bind_map_left, Functor.map_map, ← twinOf_eq]
theorem evArc {y : List (Fin (2 ^ 21) → Twin)} (h : Ev E v (uses.zip y) (looks (38 * (4 * 11 + 2 ^ 29) + 1) column) c m) :
    Ev E v (fun u => y.getD (uses.idxOf u) 0) arc c m := h.as fun w p => ⟨fun u => by
  have := p.2 u
  rw [lookup_zip y (by simp [uses])] at this
  simp only [List.getD_eq_getElem?_getD]
  rcases e : y[uses.idxOf u]? with _ | z <;> rw [e] at this
  · rw [show w.get _ = _ from this]; exact Blank.out (x := 0)
  · exact this.1, p.1.trans (by decide +kernel)⟩
theorem arcOn_runs : Runs k (2 ^ 14) (fun _ => _root_.Cost.both short (sized 40)) (arcOn (G := G)) (fun _ _ => arc)
    ⟨623 * 2 ^ 30, 0, 0, 0, 0, 42, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have one (u : Use) (b : Bool) {v c m c' m' c'' m''} (h : Ev E v x (_root_.Cost.both short (sized 40)) c m) (h' : Ev E v u (sized 11) c' m')
        (h'' : Ev E v b (sized 2) c'' m'') := Ex.from (Safe.evBoth Ev.want ((evPair h' (evPair h'' (Ev.want (r := sized 40)))).as
          fun _ g => ⟨g.1, g.1 ▸ Small.out (α := StreamId) _⟩)) (drawOn_made.spec G E δ β φ (x.1, u, b, x.2))
    unfold arcOn
    simp only [twin_on]
    apply exLe
    · apply exMap (exMapBy (n := 7140040000) (fun u => (reads u false + reads u true) * perDraw φ) (uses_made.spec E w) fun u =>
        exLe (exSeq (one u.a false Ev.want Ev.want Ev.want) (fun _ => one u.a true Ev.want Ev.want Ev.want)
          fun s s' => evCast Ev.want Ev.want) (by simp only [Nat.add_mul]; omega))
      intro y
      have := uses_made.spec E (pair w y.w)
      exact evArc (evLooks Ev.want)
    · rw [List.sum_map_mul_right, reads_sum]; norm_num [Poly.at, Poly.pure, perDraw, wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Ending
