import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRingCalls
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRingLast
/-! # The certificate of the solver's ML-KEM -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open Counted.Kem (Asked)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open MoulinMajority.Adaptive.Code (table.put table.get)
open MoulinMajority.Counted.Forgery (Tolls)
variable {G : Setup} (k : Kit G) (p : Party G × Party G)

theorem ex_chunk {E : Library} {g Z V e n cell} [Flips E] [Tolls E g] (H : CelledAt (Z := Z) (V := V) 21 e n cell) (ℓ : ℕ) (c : UniformCell) (i : Fin (2 ^ 14))
    (h : (code c).size ≤ ℓ + 1000) : Cost.Ex E 0 (Port.low E Asked (2 ^ 14) e n) (pair (code c) (code i)) (cell (c, .chunk i)) (sized (α := Counted.Chunk) 16386)
      (.comp Query.fetch (.pair (.pair (.num 21) (.pair .fst (ap .add .snd (.num 1)))) (.num 16384))) (2 * ℓ + 84300 + (17 * g + g * (ℓ / 1088))) := by
  obtain ⟨z, f, he, hf, hc⟩ := H (c, .chunk i)
  have : i.val.size ≤ 14 := Nat.size_le.2 i.isLt
  have : (i.val + 1).size ≤ 15 := Nat.size_le.2 (by omega)
  rw [hc]
  refine ((Query.ex_fetch (n := 2048) he hf ℓ ?_).after rfl).mono (fun _ _ => id) ?_
  · change 6 + ((code c).size + ((i.val + 1).size + 1) + 1) + 1 + 15 + 2 ≤ _; omega
  · simp +ground only [Val.fst, Val.snd, Val.nat, code, MoulinMajority.Counted.Forgery.Ans.byLength]; omega
theorem peek_made : Made 2000 fun a => ∀ G E [Flips E] N, Peeks (G := G) E N keys a := by
  apply Exists.intro; refine ⟨fun G E _ N g _ Z V e n cell H j _ c s t key y i h => ?_, ?_⟩
  · intro z
    have l : (code key).size + (code y).size ≤ (code z).size := by
      change _ ≤ (pair (num 13) (pair (code key) (pair _ (pair (code y) _)))).size; simp only [Val.size]; omega
    have T : Ev E (pair (code z) t) s (keys j c) _ _ := ev_snd h
    have K : Ev E (pair (code z) t) key (sized (code key).size) _ _ := ev_arg 1 ⟨rfl, le_rfl⟩
    have Y : Ev E (pair (code z) t) y (sized (code y).size) _ _ := ev_arg 3 ⟨rfl, le_rfl⟩
    have I : Ev E (pair (code z) t) i (sized 15) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) .fst) 9 :=
      ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 i.isLt)⟩, le_rfl⟩
    have O : Ev E (pair (code z) t) (Counted.chunk i 0) (sized 16386) _ _ := ((ev_num 1 2).shl (ev_num 16384 16) le_rfl).as fun _ q => ⟨q.1.trans (by
      rw [show Counted.chunk i 0 = fun _ => 0 from funext fun _ => by simp [Counted.chunk, Moulin.Engine.nth]]
      refine congrArg num (Eq.symm ((pack_eq _).trans ?_))
      rw [List.ofFn_const, List.length_replicate, Cost.body, List.map_replicate, Fin.val_zero, Nat.ofDigits_replicate_zero, zero_add, one_mul]), q.2⟩
    have A : Cost.Ex E 0 (Port.low E Asked (2 ^ 14) e n) (pair (code z) t) (peek cell key y i s) (Cost.both (sized 16386) (keys (j + 1) (c + final))) _ _ :=
      exIte (have := ev_stop T; Ev.want (r := sized 2))
        (fun _ => exPure (evBoth O (T.as fun _ q => q.mono (Nat.le_succ j) (Nat.le_add_right ..)))) fun d => ex_keep (ev_ends Y) fun u q =>
        ex_keep (ev_point T.inRound K.inRound (ev_snd q)) fun u' q' => exMap (Adaptive.Code.exUse2
          (ev_cell (x := s.1.point true key y) (ev_snd q') Y.inRound.inRound) I.inRound.inRound fun _ _ o o' =>
            o.1 ▸ o'.1 ▸ ex_chunk H (code z).size _ i ((o.1 ▸ o.2).trans (by omega)))
          fun r => evBoth (ev_snd r.ok) ((((T.inRound.inRound.two (ev_snd q')).two (Ev.soFar q)).comp fun _ ⟨_, _, e₀, ⟨_, _, e₁, a, a'⟩, a''⟩ =>
            e₀ ▸ e₁ ▸ log_made.spec E G _ j c s (s.1.point true key y) s.1.tried _ _ _ a (Bool.eq_false_iff.2 d) a' a'').inRound)
    refine A.out.mono fun _ _ _ ⟨a, b⟩ => ⟨sized_le (by decide) a.1, _, a.2, ?_⟩
    have : g * (17 + 2 * ((code z).size / 1088)) = 17 * g + 2 * (g * ((code z).size / 1088)) := by ring
    unfold logSteps final
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem halts_made : Made 700 fun g => ∀ E [Fair G] β i (x : RingCall G) v t, ringCall β (i, x) v →
    Ev E (pair v t) (x = .fall p.1 ∨ x = .fall p.2) (sized 2) g 2000 := by
  apply Exists.intro; refine ⟨fun E _ β i x v t h => ?_, ?_⟩
  · have no {k} (e : ¬ (x = .fall p.1 ∨ x = .fall p.2)) (c) (u : v.fst = num k) (l : k < 5 := by decide) := (Ev.pick (E := E) (v := pair v t)
      (tag := .comp .fst .fst) (cs := [.num 0, .num 0, .num 0, .num 0, .num 0, c]) (k := k) (m := 3) (c := .num 0) (by rw [← u]; rfl)
        (by interval_cases k <;> rfl) (ev_false e)).le (n := 2000) (by interval_cases k <;> decide)
    rcases x with ⟨key, y⟩ | ⟨g, o, _⟩ | ⟨n, y⟩ | ⟨o, ct, y⟩ | o
    rotate_right
    · obtain ⟨rfl, -⟩ := h
      have O : Ev E (pair (tuple [num 5, code o]) t) o seat _ _ := ev_arg 1 ⟨rfl, Adaptive.Code.seat_size o⟩
      have P₁ := (seat_made p.1).spec E (pair (tuple [num 5, code o]) t)
      have P₂ := (seat_made p.2).spec E (pair (tuple [num 5, code o]) t)
      exact (Ev.pick (tag := .comp .fst .fst) (cs := [.num 0, .num 0, .num 0, .num 0, .num 0, _]) (k := 5) (m := 3) rfl rfl
        ((Ev.want (e := o = p.1 ∨ o = p.2) (r := sized 2)).test (by simp))).le (by decide)
    exacts [no (by simp) _ (congrArg Val.fst h.1), no (by simp) _ (congrArg Val.fst h.1), let ⟨_, _, e, _⟩ := h; no (by simp) _ (congrArg Val.fst e),
      let ⟨_, _, e, _⟩ := h; no (by simp) _ (congrArg Val.fst e)]
  · exact Sized.out.trans (by decide +kernel)
theorem host_made : Made (2 ^ 15) fun g => ∀ E β π [Lends E G k β π] δ f f' f'' j q i x (s : Keys G) v t, ringCall β (i, x) v → keys j q s t → j < 2 ^ 290 →
    ∃ n n', Cost.Ex E δ (low β f f' f'') (pair v t) ((ringM k p).host (i, x) s) (Cost.both (ringReply (i, x)) (keys (j + 1) n')) g n ∧
      n + n' ≤ (if i then 2 ^ 30 + f' else 2 ^ 33 + 2 ^ 8 * π + f + f'') + q := by
  refine ⟨.ite (.ite (.comp (placeCode 5) .snd) (.num 1) (halts_made p).code) (.pair (.comp ringIdles.code .fst) (.comp (Adaptive.Code.six (placeCode 0)
    (placeCode 1) (placeCode 2) (placeCode 3) (placeCode 4) (.num 1)) .snd)) (Cost.pick (.comp .fst .fst) [.num 0, (ask_made k p).code, (enc_made k p).code,
      (mine_made k p).code, (theirs_made k p).code, (falls_made k p).code] 0), fun E β π L δ f f' f'' j q i x s v t h h' l => ?_,
    have : Sized ringIdles.code (2 ^ 12) := ⟨ringIdles.choose_spec.2⟩; Sized.out.trans (by decide +kernel)⟩
  have := ev_stop (ev_snd (E := E) (v := v) h')
  have := (halts_made p).spec E β i x v t h
  have test : Ev E (pair v t) (s.2.2.2 = true ∨ x = .fall p.1 ∨ x = .fall p.2) (sized 2) _ _ := inferInstance
  by_cases d : s.2.2.2 = true ∨ x = .fall p.1 ∨ x = .fall p.2
  · refine ⟨_, q, exAs (ite _ (pure (x.idle, s.1, s.2.1, s.2.2.1, true)) (pure (x.idle, s))) ?_ (exIte (m' := 0) test (fun _ => exPure (evBoth
      (ringIdles.spec G E β (i, x) v h).inRound (evAfter (k := 1) (n := 40) ⟨_, _, rfl, ?_, by decide⟩ rfl))) fun e => (e d).elim), by
        split_ifs <;> omega⟩
    · dsimp only [toKem]; rw [if_pos d, if_pos d]; rfl
    · exact ⟨⟨⟨h'.1.1.few.trans (Nat.le_succ j), h'.1.1.shown, h'.1.1.down⟩, h'.1.2⟩, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1,
        h'.2.2.2.2.2.1.le (h'.2.2.2.2.2.1.1.trans (Nat.le_succ j)), rfl, Small.out true⟩
  obtain ⟨P, c, a, C, o, u, b, e⟩ : ∃ P c a, Plays k p P c ∧ P x ∧ v.fst = num a ∧ a < 6 ∧ [.num 0, (ask_made k p).code, (enc_made k p).code,
      (mine_made k p).code, (theirs_made k p).code, (falls_made k p).code][a]? = some c := by
    rcases x with ⟨key, y⟩ | ⟨g, o, _⟩ | ⟨n, y⟩ | ⟨o, ct, y⟩ | o
    exacts [⟨_, _, 1, (ask_made k p).spec, rfl, congrArg Val.fst h.1, by decide, rfl⟩, ⟨_, _, 2, (enc_made k p).spec, rfl, congrArg Val.fst h.1, by decide, rfl⟩,
      let ⟨_, _, e, _⟩ := h; ⟨_, _, 3, (mine_made k p).spec, rfl, congrArg Val.fst e, by decide, rfl⟩,
      let ⟨_, _, e, _⟩ := h; ⟨_, _, 4, (theirs_made k p).spec, rfl, congrArg Val.fst e, by decide, rfl⟩,
      ⟨_, _, 5, (falls_made k p).spec, rfl, congrArg Val.fst h.1, by decide, rfl⟩]
  obtain ⟨n, n', X, g⟩ := C E β π δ f f' f'' j q i x s v t o h h' (Bool.eq_false_iff.2 fun e => d (.inl e)) (fun e => d (.inr e)) l
  have : (a + 1) * (3 + 3 * a.size + 6) ≤ 200 := by interval_cases a <;> decide
  exact ⟨_, n', exAs _ (ite_self _).symm (exIte (m := 0) (d := propDecidable _) test (fun e => (d e).elim)
    fun _ => Ex.pick (tag := .comp .fst .fst) (m := 3) (by rw [← u]; rfl) e X), by omega⟩
theorem ringCert : RingCert k p := by
  refine ⟨peek_made.code, Sized.out.trans (by decide), ⟨(first_made k p).code, .num 0, (host_made k p).code, (last_made p).code⟩, ?_,
    fun E β π L δ _ φ N u hN => ⟨keys, ⟨fun y w h => ?_, fun _ _ _ _ _ _ _ => nofun, ?_, fun j hj a w s t c _ h => ?_⟩, peek_made.spec G E N⟩⟩
  · exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · exact ((first_made k p).spec E β π δ _ _ _ y w h).out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, by simpa [Adaptive.Code.Price.at] using g.2⟩
  · rintro j hj ⟨i, x⟩ v s t c - ⟨_, ⟨⟩, h, -⟩ h'
    obtain ⟨n, n', X, g⟩ := (host_made k p).spec E β π δ φ.move φ.sec φ.ora j c i x s v t h h' (by omega)
    refine X.out.mono fun _ _ _ o => ⟨o.1.1, n', o.1.2, ?_⟩
    have := o.2
    cases i <;> simp only [ringPort, port, ringPrices, Adaptive.Code.Prices4.at, Adaptive.Code.Price.at, Bool.false_eq_true, if_false, if_true] at g ⊢ <;> omega
  · exact (exPure ((last_made p).spec E j c s t w (by omega) h)).out.mono fun _ _ _ o => ⟨o.1, by have := o.2; omega⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver
