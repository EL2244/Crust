import Cost.Proof.StepPick
import Rime.Counted.Proof.Kem.Base
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 100000
namespace Rime.Counted.Kem
open Classical Common Cost.Val Rime Rime.Keygen
open Common (Prog call sample unif)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking)
open Rime.Counted.Library.Programs.Safe
open scoped ENNReal
variable (x : Caps)

abbrev Kept := (B 1568 × B 1568 × Key) × List (Fin x.W.qRun × B 1568) × List (Fin x.W.qRun) × Bool
abbrev Parts := (B 1568 × B 1568 × Key) × ℕ × List (Fin x.W.qRun × B 1568) × List (Fin x.W.qRun) × Bool
abbrev partsRep : Cost.Rep (Parts x) := both (sized 25352) (both (upto 25) (both asSet (both asSet (sized 2))))
def kept : Cost.Rep (Kept x) := fun s => partsRep x (s.1, s.2.1.length, s.2)
abbrev pairLow (φ : Fees) := asking (gamePort Decaps (2 ^ 14) φ) (seedPort x φ)
variable {x} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {v : Val} {c : Code} {m : ℕ}
theorem seed_at {n : Fin x.W.qRun} (h : Ev E v n (sized 257) c m) :
    Cost.Ex E δ (pairLow x φ) v (call (Sum.inr n)) (sized (α := Dig) 514) (.comp .ask (.pair (.num 1) c)) (m + 257 + φ.cell + 7) :=
  (beside h fun _ u => ⟨congrArg Sum.inl u.1, u.2, le_rfl⟩).mono (fun _ _ => small_of) le_rfl
variable (x) [F : Fair x] (j : ℕ) (i : Fin x.W.qRun)
theorem pair_key : Made (2 ^ 10) fun c => ∀ (E : Library) φ [Lends E x φ] δ n s w t, sized 257 n w → kept x s t →
    Cost.Ex E δ (pairLow x φ) (pair w t) ((toPair' x j i).host (.key n) s) (both (exact (α := B 1568)) (kept x)) c (2 ^ 11 + φ.μ + φ.cell) := by
  apply Exists.intro; refine ⟨fun E φ _ δ n s w t hw ht => ?_, ?_⟩
  · obtain ⟨y, l, u, b⟩ := s
    have : Has (sized 257) n w := ⟨hw⟩
    obtain ⟨z, hz⟩ : ∃ z : Parts x, z = (y, l.length, l, u, b) := ⟨_, rfl⟩
    have : Has (partsRep x) z t := ⟨hz ▸ ht⟩
    have I : ∀ v, Ev E v i (sized 257) (.num i) 257 := fun v => (ev_fixed (b := 256) i.val (i.isLt.trans F.few)).as fun _ => id
    dsimp only [toPair']
    apply exLe
    · apply exIte inferInstance
      · exact fun _ => exPure (evAs (z.1.1, z) fun _ u => ⟨by subst hz; exact exact_of u.1, by subst hz; exact u.2⟩)
      · intro _
        apply onAsk (seed_at Ev.want)
        exact fun d => exRet (evAs ((x.k.gen d.a).1, z) fun _ u => ⟨exact_of u.1, by subst hz; exact u.2⟩)
    · norm_num [wd_eq, size_lit]; omega
  · have := size_fixed (b := 256) i.val (i.isLt.trans F.few)
    exact Sized.out.trans (by decide +kernel)
theorem pair_dec : Made (2 ^ 10) fun c => ∀ (E : Library) φ [Lends E x φ] δ n ct s w w' t, sized 257 n w → sized 12546 ct w' → kept x s t →
    Cost.Ex E δ (pairLow x φ) (pair (pair w w') t) ((toPair' x j i).host (.dec n ct) s) (both (exact (α := Option Key)) (kept x)) c
           (40000 + 2 * φ.μ + φ.cell + φ.req) := by
  apply Exists.intro; refine ⟨fun E φ _ δ n ct s w w' t hw hw' ht => ?_, ?_⟩
  · obtain ⟨y, l, u, b⟩ := s
    have : Has (sized 257) n w := ⟨hw⟩
    have : Has (sized 12546) ct w' := ⟨hw'⟩
    obtain ⟨z, hz⟩ : ∃ z : Parts x, z = (y, l.length, l, u, b) := ⟨_, rfl⟩
    have : Has (partsRep x) z t := ⟨hz ▸ ht⟩
    have I : ∀ v, Ev E v i (sized 257) (.num i) 257 := fun v => (ev_fixed (b := 256) i.val (i.isLt.trans F.few)).as fun _ => id
    have K : ∀ w, partsRep x (z.1, z.2.1, z.2.2.1, n :: z.2.2.2.1, z.2.2.2.2) w → kept x (y, l, n :: u, b) w := fun _ u => by subst hz; exact u
    have S : ∀ v c m, Var v z (partsRep x) c m → ∀ c' m', Var v n (sized 257) c' m' →
        Ev E v (z.1, z.2.1, z.2.2.1, n :: z.2.2.2.1, z.2.2.2.2) (partsRep x) _ _ := fun _ _ _ _ _ _ _ => Ev.want
    dsimp only [toPair']
    apply exLe
    · apply exIte (Ev.test (p := (n, ct) ∈ z.2.2.1) inferInstance (by rw [hz]))
      · exact fun _ => exPure (evPair (evNone (α := Unit) (r := never)) (S _ _ _ inferInstance _ _ inferInstance) (fun _ => id) K)
      · intro _
        apply exIte inferInstance
        · intro _
          apply onAsk (below (U := gamePort Decaps (2 ^ 14) φ) (s := 12546) (f := φ.req) (y := ct) (r := sized 12546) Ev.want
            fun _ u => ⟨⟨congrArg Sum.inl u.1, (Small.out ct).trans (by norm_num)⟩, u.2, le_rfl⟩)
          exact fun r => exRet (evPair (ev_snd r.ok) (S _ _ _ inferInstance _ _ inferInstance) (fun _ => id) K)
        · intro _
          apply onAsk (seed_at Ev.want)
          exact fun d => exRet (evPair Ev.wantCode (S _ _ _ inferInstance _ _ inferInstance) (fun _ => exact_of) K)
    · norm_num [wd_eq, size_lit]; omega
  · have := size_fixed (b := 256) i.val (i.isLt.trans F.few)
    exact Sized.out.trans (by decide +kernel)
theorem pair_enc (hj : j < x.ρ.n ^ 2) : Made (2 ^ 11) fun c => ∀ (E : Library) φ [Lends E x φ] δ n s w t, sized 257 n w → kept x s t →
    Cost.Ex E δ (pairLow x φ) (pair w t) ((toPair' x j i).host (.enc n) s) (both (exact (α := Option (B 1568 × Key))) (kept x)) c
           (40000 + 2 * φ.μ + φ.cell) := by
  have n5 : x.ρ.n ^ 2 ≤ 25 := Nat.pow_le_pow_left parties_le 2
  apply Exists.intro; refine ⟨fun E φ _ δ n s w t hw ht => ?_, ?_⟩
  · obtain ⟨y, l, u, b⟩ := s
    have : Has (sized 257) n w := ⟨hw⟩
    obtain ⟨z, hz⟩ : ∃ z : Parts x, z = (y, l.length, l, u, b) := ⟨_, rfl⟩
    have : Has (partsRep x) z t := ⟨hz ▸ ht⟩
    have I : ∀ v, Ev E v i (sized 257) (.num i) 257 := fun v => (ev_fixed (b := 256) i.val (i.isLt.trans F.few)).as fun _ => id
    have J : ∀ v, Ev E v j (sized 6) (.num j) 6 := fun v => ev_fixed (b := 5) j (by omega)
    have N : ∀ v, Ev E v (x.ρ.n ^ 2) (sized 6) (.num (x.ρ.n ^ 2)) 6 := fun v => ev_fixed (b := 5) _ (by omega)
    have K (e : l.length < x.ρ.n ^ 2) : ∀ (ct : B 1568) b w, both (sized 25352) (both (upto (25 + 1)) (both asSet (both asSet (sized 2))))
        (z.1, z.2.1 + 1, (n, ct) :: z.2.2.1, z.2.2.2.1, b) w → kept x (y, (n, ct) :: l, u, b) w :=
      fun _ _ _ g => by subst hz; exact ⟨g.1, ⟨g.2.1.1, e.trans_le n5⟩, g.2.2⟩
    dsimp only [toPair']
    apply exLe
    · apply exIte (Ev.test (p := z.2.1 < x.ρ.n ^ 2 ∧ n ∉ z.2.2.2.1) inferInstance (by rw [hz]))
      · intro e
        apply exIte (Ev.test (p := z.2.1 = j ∧ n = i) inferInstance (by rw [hz]))
        · intro _
          have ct : Ev E (pair w t) z.1.2.1 (sized 12546) _ _ := Ev.wantCode.as fun _ u => small_of u.1
          exact exPure (evPair (Ev.wantCode (e := some z.1.2)) Ev.want (fun _ p => by subst hz; exact p.1)
            fun _ p => by have := K e.1 z.1.2.1 true _ p; subst hz; exact this)
        · intro _
          apply onAsk (seed_at Ev.want)
          intro d
          apply exBind (p := sample (unif (Key × Key))) (r := both (sized 258) (sized 258)) inferInstance
          intro m
          apply exRet
          apply Ev.keep (x := x.k.enc (if n = i then z.1.1 else (x.k.gen d.a).1) m.a.1) Ev.wantCode
          intro u' hu'
          generalize he : x.k.enc (if n = i then z.1.1 else (x.k.gen d.a).1) m.a.1 = q at hu'
          have : Has (both (sized 12546) (sized 258)) q u' := ⟨hu'.1 ▸ ⟨small_of rfl, small_of rfl⟩⟩
          exact evPair (Ev.wantCode (e := some (q.1, if z.2.1 < j then m.a.2 else q.2))) Ev.want (fun _ p => by subst hz he; exact p.1)
            fun _ p => by have := K e.1 q.1 z.2.2.2.2 _ p; subst hz he; exact this
      · exact fun _ => exPure (evPair (evNone (α := Unit) (r := never)) (Ev.want (e := z) (r := partsRep x)) (fun _ => id) fun _ p => by subst hz; exact p)
    · norm_num [wd_eq, size_lit]; omega
  · have := size_fixed (b := 256) i.val (i.isLt.trans F.few)
    have := size_fixed (b := 5) j (by omega); have := size_fixed (b := 5) (x.ρ.n ^ 2) (by omega)
    exact Sized.out.trans (by decide +kernel)
omit F in
theorem pair_cert : PairCert x (4300 + 4) { a := 40100, μ := 2, cell := 1, req := 1 } := fun j hj i => each_of fun F => by
  refine ⟨⟨.pair (.num 0) (.pair .id (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.num 0))))), .num 0,
    Cost.pick (.comp .fst .fst) [.num 0, .comp (pair_key x j i).code (.pair (.comp .snd .fst) .snd),
      .comp (pair_enc x j i hj).code (.pair (.comp .snd .fst) .snd), .comp (pair_dec x j i).code (.pair (.comp .snd .fst) .snd)] 0,
    .ite .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) (.num 0)⟩, ?_, fun E φ _ δ _ N u _ => ⟨fun _ _ => kept x, ?_⟩⟩
  · simp only [Reduction.size]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  rw [add_comm u]
  refine certTo (L := toPair' x j i) (fun _ => kept x) (fun y w h => ?_) (fun _ _ _ _ _ _ e => by cases e) ?_ fun _ _ a w s t h hs => ?_
  · exact exPure ⟨_, _, rfl, ⟨trivial, small_of h, ⟨rfl, Nat.zero_le _⟩, asSet_zero (by simp), asSet_zero (by simp), rfl, one_le_two⟩, by decide⟩
  · rintro - - (n | n | ⟨n, ct⟩) v s t - ⟨_, ⟨⟩, rfl, -⟩ hs
    · exact exLe (Ex.pick (k := 1) rfl rfl (((pair_key x j i).spec E φ δ n s _ t ⟨rfl, inst_size n⟩ hs).after rfl))
        (by norm_num [Price.at, pairPort, port, size_lit]; omega)
    · exact exLe (Ex.pick (k := 2) rfl rfl (((pair_enc x j i hj).spec E φ δ n s _ t ⟨rfl, inst_size n⟩ hs).after rfl))
        (by norm_num [Price.at, pairPort, port, size_lit]; omega)
    · exact exLe (Ex.pick (k := 3) rfl rfl (((pair_dec x j i).spec E φ δ n ct s _ _ t ⟨rfl, inst_size n⟩ (small_of rfl) hs).after rfl))
        (by norm_num [Price.at, pairPort, port, size_lit]; omega)
  · have : Has (sized 2) a w := ⟨h⟩
    have B : Ev E (pair w t) s.2.2.2 (sized 2) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) 9 := ⟨_, _, rfl, hs.2.2.2.2, le_rfl⟩
    have A : Ev E (pair w t) a (sized 2) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    exact exPure ((A.branch (p := a = true) (fun _ => test_bool) (fun e => B.as fun _ g => by simpa [e] using g)
      fun e => (ev_num 0 1).as fun _ g => by rw [g.1, eq_false_of_ne_true e]; exact ⟨rfl, one_le_two⟩).le (by decide))
end Rime.Counted.Kem
