import MoulinHelped.Counted.Proof.Programs.GameKey
import MoulinHelped.Counted.Proof.Programs.GameServCase
open Common Cost Moulin MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β π f : ℕ} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

def stamped (s : State G) (w : Val) : Prop := tagged s.tags w.fst ∧ keyedBy Fine dkey sideCell (sideAt s.fast) w.snd
theorem mem_firsts {α γ : Type} {_ : BEq α} [LawfulBEq α] {l : List (α × γ)} {x : α} : x ∈ l.map (·.1) ↔ (l.lookup x).isSome := by
  simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem signed_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] (s : State G) d wt wd, stamped s wt →
    digest β d wd → Ev E (pair wt wd) (s.Signed d) (sized 2) g (163 * 2 ^ 38 + 738 * π) :=
  ⟨_, fun E β π L s d wt wd ht hd => by
    have : Has (digest β) d wd := ⟨hd⟩
    have f₁ := ev_tagsAt (E := E) (v := pair wt wd) ⟨_, _, rfl, ht.1, le_rfl⟩ (ev_snd hd) (c := .comp .fst .fst) (m := 3)
    have f₀ := keyedBy.get (E := E) (v := pair wt wd) ⟨_, _, rfl, ht.2, le_rfl⟩ (ev_dkey (ev_snd hd)) (digest.fine hd) (c := .comp .snd .fst) (m := 3)
    have f₂ := (ev_pair f₁ f₀).keep fun u p => (show Ev E (pair (pair wt wd) u) (s.Signed d) (sized 2) _ _ from by
      have g : Ev E (pair (pair wt wd) u) (tagParts s.tags d).1 (table (sized 2)) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, p.1.1, le_rfl⟩
      have g₀ : Ev E (pair (pair wt wd) u) (sideAt s.fast d).2.1 (table (maybe vals)) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 :=
        ⟨_, _, rfl, p.2.2.1, le_rfl⟩
      have g' (z : Held seat) : Ev E (pair (pair (pair wt wd) u) z.w) ((tagParts s.tags d).1 z.a) (sized 2) _ _ := table.get g.inRound (ev_snd z.ok)
      have g₁ (z : Held seat) : Ev E (pair (pair (pair wt wd) u) z.w) ((sideAt s.fast d).2.1 z.a) (maybe vals) _ _ := table.get g₀.inRound (ev_snd z.ok)
      exact Ev.test (p := ∀ j ∈ (d.task.signers \ G.corrupt).sort (· ≤ ·), (tagParts s.tags d).1 j ∨ ((sideAt s.fast d).2.1 j).isSome) inferInstance
        (by simp only [State.Signed, tagParts, mem_sort, sideAt, mem_firsts]))
    have := L.large.2.1
    exact f₂.le (by simp only [keyBits, show Nat.size 256 = 9 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
def Fresh (b : Bool) (s : State G) (of : ℕ) (m mu : Bytes) (y : ℕ × Transcript G × Bytes × Bytes) : Prop :=
  y.1 = of → s.Signed y.2.1 → if b then y.2.2.2 ≠ mu else y.2.2.1 ≠ m
abbrev signedAs (β : ℕ) : _root_.Cost.Rep (Bytes × Bytes) := _root_.Cost.both (sized β) (sized 520)
theorem differ_made : ∀ b : Bool, Made 64 fun g => ∀ E β (z : Held (_root_.Cost.both (signedAs β) (signedAs β))),
    Ev E z.w (if b then z.a.2.2 ≠ z.a.1.2 else z.a.2.1 ≠ z.a.1.1) (sized 2) g (1100 + 2 * β)
  | true => ⟨_, fun E β z => by
    have e : Ev E z.w (¬ z.a.2.2 = z.a.1.2) (sized 2) _ _ := inferInstance
    exact e.mono (fun _ p => by simpa using p) (by omega), Sized.out.trans (by decide +kernel)⟩
  | false => ⟨_, fun E β z => by
    have e : Ev E z.w (¬ z.a.2.1 = z.a.1.1) (sized 2) _ _ := inferInstance
    exact e.mono (fun _ p => by simpa using p) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem fresh_made (k : Kit G) (b : Bool) : Made (2 ^ 13 + 2 ^ 10) fun g => ∀ E β π [Lends E G k β π] (s : State G) (x : ℕ × Bytes × Bytes) u
    (z : Held (spent β)), stamped s u.fst → _root_.Cost.both cnt (signedAs β) x u.snd →
    Ev E (pair u z.w) (Fresh b s x.1 x.2.1 x.2.2 z.a) (sized 2) g (163 * 2 ^ 38 + 2 ^ 21 + 740 * π) :=
  ⟨_, fun E β π L s x u z ht hx => by
    have f₁ : Ev E (pair u z.w) x _ (.comp .snd .fst) 3 := ⟨_, _, rfl, hx, le_rfl⟩
    have f₂ : Ev E (pair u z.w) z.a.2 _ _ _ := inferInstance
    have f₃ := use2 (⟨_, _, rfl, ht, le_rfl⟩ : Ev E (pair u z.w) s stamped (.comp .fst .fst) 3) (ev z.a.2.1) fun _ _ =>
      (signed_made k).spec E β π s _ _ _
    have g₄ : Ev E (pair u z.w) (x.2, z.a.2.2) (_root_.Cost.both (signedAs β) (signedAs β)) _ _ := inferInstance
    have f₄ := g₄.once (f := fun z => if b then z.2.2 ≠ z.1.2 else z.2.1 ≠ z.1.1) ((differ_made b).spec E β)
    have f₅ : Ev E (pair u z.w) (z.a.1 = x.1) (sized 2) _ _ := inferInstance
    have f₆ := f₅.branch (e := Fresh b s x.1 x.2.1 x.2.2 z.a) (fun _ => test_zero) (fun e => f₃.branch (fun _ => test_zero)
      (fun e' => f₄.test (by simp [Fresh, e, e'])) fun e' => ev_true fun _ g => (e' g).elim) fun e => ev_true fun g => (e g).elim
    have := L.large.2.1
    exact f₆.le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem allFresh_made (k : Kit G) (b : Bool) : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] n (s : State G) (x : ℕ × Bytes × Bytes) ws wx,
    n < 2 ^ 299 → state β n s ws → _root_.Cost.both cnt (_root_.Cost.both (sized β) (sized 520)) x wx →
    Ev E (pair ws wx) (∀ y ∈ s.sessions, Fresh b s x.1 x.2.1 x.2.2 y) (sized 2) g (64 + n * (164 * 2 ^ 38 + 740 * π)) :=
  ⟨_, fun E β π L n s x ws wx hn hs hx => by
    have : Has (state β n) s ws := ⟨hs⟩
    have g (z : Held (spent β)) : Ev E (pair (pair ws wx) z.w) (Fresh b s x.1 x.2.1 x.2.2 z.a) (sized 2) _ _ :=
      use2 (x := ()) (r := same (pair (pair (place 1 ws) (place 1 (place 6 ws))) wx))
        (c := .comp (.pair (.comp (.pair (placeCode 1) (.comp (placeCode 1) (placeCode 6))) .fst) .snd) .fst) (m := 27)
        ⟨_, _, rfl, rfl, le_rfl⟩ (ev_snd z.ok) fun u w p p' =>
          (fresh_made k b).spec E β π s x u ⟨z.a, w, p'⟩ (by rw [show u = _ from p]; exact ⟨hs.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩) (by rw [show u = _ from p]; exact hx)
    have e : Ev E (pair ws wx) (∀ y ∈ s.sessions, Fresh b s x.1 x.2.1 x.2.2 y) (sized 2) _ _ := inferInstance
    have := Nat.size_le.2 hn; have := L.large
    refine e.le (le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left n (?_ : _ ≤ 164 * 2 ^ 38 + 740 * π)) _) _) ?_) <;> omega, Sized.out.trans (by decide +kernel)⟩

theorem forged_made (k : Kit G) (b : Bool) : Made (2 ^ 18 + 2 ^ 16) fun c => ∀ E β π [Lends E G k β π] δ f n (s : State G) (key : KeyInfo) y σ ws wk wy wσ,
    n < 2 ^ 299 → state β n s ws → record key wk → sized β y wy → sized β σ wσ → _root_.Cost.Ex E δ (oraPort β f) (pair (pair ws wk) (pair wy wσ)) (do
      let pk := key.pk (← call (Ora.a key.rho)); let ok ← verify hash pk y σ; let mu ← Common.digest hash pk y
      pure (decide (ok ∧ ∀ x ∈ s.sessions, Fresh b s key.keyNo y mu x))) (sized 2) c
      (2 ^ 37 + 2 ^ 10 * π + 8 * f + n * (164 * 2 ^ 38 + 740 * π)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f n s key y σ ws wk wy wσ hn hs hk hy hσ => ?_, ?_⟩
  · have : Has (state β n) s ws := ⟨hs⟩; have : Has record key wk := ⟨hk⟩; have : Has (sized β) y wy := ⟨hy⟩
    have : Has (sized β) σ wσ := ⟨hσ⟩; have := L.large
    apply Ex.mono (hr := fun _ _ => id)
    · apply Chain.Ex.next (ex_matrix' (ev_recRho (ev key (r := record)))); intro A u hA
      apply Chain.Ex.gain (use2 (ev key (r := record)) (ev_snd (matrix_mat hA)) (pk_made.spec E _ A)); intro u' hp
      have : Has pkey (key.pk A) u' := ⟨hp⟩
      apply Chain.Ex.next (Box.exVerify (H := via_ora (β + 2 ^ 14) (by unfold big; omega)) (h := ev_snd hp) (s := ⟨fun _ _ => id⟩)
        (h' := ev y (r := sized β)) (h'' := ev σ (r := sized β)) (l := ⟨by omega⟩)); intro ok u₁ h₁
      have : Has (sized 2) ok u₁ := ⟨h₁⟩
      apply Chain.Ex.next (ex_digest (ev (key.pk A) (r := pkey)) (ev y)); intro mu u₂ h₂
      refine Chain.Ex.done (ev_decide (Ev.andThen (ev _ (r := sized _)) fun _ => use2 (ev s (r := state β n))
        (ev_pair (ev_recOf (ev key)) (ev_pair (ev y (r := sized β)) (ev_snd (sized_le (b := 520) (by omega) h₂)))) fun _ _ =>
          (allFresh_made k b).spec E β π n s (_, y, mu) _ _ hn))
    · omega
  · exact Sized.out.trans (by decide +kernel)
theorem found_made : Made (2 ^ 14) fun c => ∀ E β δ f (key : KeyInfo) (y : Pair) wk wy, record key wk → sized β y wy →
    _root_.Cost.Ex E δ (oraPort β f) (pair wk wy) ((fun A => decide (Box.Finds A key.t y)) <$> call (Ora.a key.rho)) (sized 2) c
                  (2 ^ 35 + 2 ^ 18 * β + f) := by
  apply Exists.intro; refine ⟨fun E β δ f key y wk wy hk hy => ?_, ?_⟩
  · have : Has record key wk := ⟨hk⟩; have : Has (sized β) y wy := ⟨hy⟩
    have g₁ := ev_pair (E := E) (v := pair wk wy) (loaded (ev y.1 (r := sized β)) fun z => ev_id z.ok) (loaded (ev y.2 (r := sized β)) fun z => ev_id z.ok)
    apply Ex.mono (hr := fun _ _ => id)
    · apply exMap' (ex_matrix' (ev_recRho (ev key (r := record)))); intro A
      exact ev_decide ((ev_pair (ev_snd (matrix_mat A.ok)) (ev_pair ((ev key (r := record)).comp (recT_made.spec E _)) g₁.inRound)).comp
        (Box.finds_made.spec E β (A.a, key.t, y)))
    · simp only [wd_eq, show Nat.size (5 * 256) = 11 from rfl, show Nat.size (6 * 256) = 11 from rfl]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem modP_made : Made (2 ^ 10) fun g => ∀ E b (x : Both Fp) (y : Vals) u w, sized b x u → vals y w →
    Ev E (pair u w) (x = both fun k => (y k).1) (sized 2) g (2 ^ 22) := by
  apply Exists.intro; refine ⟨fun E b x y u w hx hy => ?_, ?_⟩
  · have : Has (sized b) x u := ⟨hx⟩
    have g₁ := ev_pair (E := E) (v := pair u w) (ev_pair (loaded (ev x.1 (r := sized b)) fun z => ev_fp (ev_id z.ok))
      (loaded (ev x.2 (r := sized b)) fun z => ev_fp (ev_id z.ok))) (ev_snd (r := cellsT) hy.1.1)
    have g₂ (z : Held (_root_.Cost.both (_root_.Cost.both (table fp : _root_.Cost.Rep (Vec 5 Fp)) (table fp : _root_.Cost.Rep (Vec 6 Fp))) cellsT)) :
        Ev E z.w ((∀ k, z.a.1.1 k = (z.a.2 k.val).1) ∧ ∀ k, z.a.1.2 k = (z.a.2 (1280 + k.val)).1) (sized 2) _ _ := inferInstance
    exact ((g₁.once (f := fun z => (∀ k, z.1.1 k = (z.2 k.val).1) ∧ ∀ k, z.1.2 k = (z.2 (1280 + k.val)).1) g₂).test
      (by simp only [both, Prod.ext_iff, funext_iff])).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem modQ_made : Made (2 ^ 10) fun g => ∀ E b (x : Vec 5 Fq) (y : Vals) u w, sized b x u → vals y w →
    Ev E (pair u w) (∀ k, x k = (y k).2) (sized 2) g (2 ^ 22) := by
  apply Exists.intro; refine ⟨fun E b x y u w hx hy => ?_, ?_⟩
  · have : Has (sized b) x u := ⟨hx⟩
    have g₁ := ev_pair (E := E) (v := pair u w) (loaded (ev x (r := sized b)) fun z => ev_fq (ev_id z.ok)) (ev_snd (r := cellsT) hy.1.1)
    have g₂ (z : Held (_root_.Cost.both (table fq : _root_.Cost.Rep (Vec 5 Fq)) cellsT)) : Ev E z.w (∀ k, z.a.1 k = (z.a.2 k.val).2) (sized 2) _ _ := inferInstance
    exact (g₁.once (f := fun z => ∀ k, z.1 k = (z.2 k.val).2) g₂).le (n := 2 ^ 22) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs
