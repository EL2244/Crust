import MoulinHelped.Counted.Proof.Coordinator.GateLongParse
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 2100
namespace MoulinHelped.Counted.Cheaters.Gate
open Classical Shared.Games MoulinHelped Cost.Val MoulinHelped.Counted.Programs MoulinHelped.Counted.Programs.Wire
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' : Code} {a m m' n p : ℕ} {d : Bytes}

def Met (d : Bytes) (p n : ℕ) : Prop := ∃ j < n, 0 < j ∧ window d j % 2 ^ 8 = p
theorem met_iff (e : p < 256) : Met d p d.length ↔ Fin.ofNat 256 p ∈ d.tail := by
  have b (j : ℕ) : window d j % 2 ^ 8 = (d.getD j 0).val := by
    have := window_byte (d := d) (p := j) (k := 0) (by omega)
    simpa using this
  simp only [Met, b, List.mem_iff_getElem, List.getElem_tail, List.length_tail]
  refine ⟨fun ⟨j, h, g, q⟩ => ⟨j - 1, by omega, Fin.ext ?_⟩, fun ⟨j, h, q⟩ => ⟨j + 1, by omega, by omega, ?_⟩⟩
  · rw [List.getD_eq_getElem _ _ h] at q
    simp only [show j - 1 + 1 = j by omega, q, Fin.val_ofNat, Nat.mod_eq_of_lt e]
  · rw [List.getD_eq_getElem _ _ (by omega), q, Fin.val_ofNat, Nat.mod_eq_of_lt e]
theorem met_succ : Met d p (n + 1) ↔ Met d p n ∨ 0 < n ∧ window d n % 2 ^ 8 = p :=
  ⟨fun ⟨j, h, g⟩ => (Nat.lt_succ_iff_lt_or_eq.1 h).imp (fun e => ⟨j, e, g⟩) fun (e : j = n) => e ▸ g,
    fun h => h.elim (fun ⟨j, h, g⟩ => ⟨j, by omega, g⟩) fun g => ⟨n, by omega, g⟩⟩
theorem byte_made : Made 400 fun g => ∀ E (d : Bytes) j t, j < 2 ^ 299 → table (sized 513) (cellOf (Cost.body d) 512) t →
    Ev E (pair t (num j)) (window d j % 2 ^ 8) (sized 1027) g 12000 := by
  apply Exists.intro; refine ⟨fun E d p t hp ht => ?_, ?_⟩
  · have P : Ev E (pair t (num p)) p _ _ _ := ev_snd (num_sized (by omega))
    have T : Ev E (pair t (num p)) _ _ .fst 1 := ⟨_, _, rfl, ht, le_rfl⟩
    have Q := P.shr (ev_num 6 4)
    have O := ev_num (E := E) (v := pair t (num p)) 1 2
    have A := evGet T Q
    have B := (evGet T (inferInstance : Ev E _ (p / 2 ^ 6 + 1) _ _ _)).shl (ev_num 512 11) le_rfl
    have W : Ev E (pair t (num p)) (window d p) (sized _) _ _ := (inferInstance : Ev E _
      (cellOf (Cost.body d) 512 (p / 2 ^ 6) + cellOf (Cost.body d) 512 (p / 2 ^ 6 + 1) * 2 ^ 512) _ _ _).shr
      ((P.low (ev_num 6 4)).shl (ev_num 3 3) le_rfl)
    exact ((W.low (ev_num 8 5)).as fun _ => sized_le (by decide)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem among_made : Made 1000 fun g => ∀ E a (d : Bytes) (p : ℕ) w u, a < 2 ^ 258 → sized a d w → upto 128 p u →
    Ev E (pair w u) (Fin.ofNat 256 p ∈ d.tail) (sized 2) g (2 ^ 23 + 8200 * a) := by
  apply Exists.intro; refine ⟨fun E a d p w u e h hp => ?_, ?_⟩
  · have := wd_short e; have := (sized_pack.1 h).2
    have : Has _ d w := ⟨h⟩
    have s := Nat.size_le.2 (show d.length < 2 ^ 258 by omega)
    have := Nat.mul_le_mul_left d.length (show 14000 + 2 * d.length.size + 17 ≤ 14600 by omega)
    have D : Ev E (pair w u) d (sized a) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have step (t : Val) (ht : table (sized 513) (cellOf (Cost.body d) 512) t) (i : Cost.Held (upto d.length)) (hi : i.a < d.length) (s : Val)
        (q : sized 2 (Met d p i.a) s) :=
      have S := ev_snd (E := E) (v := pair (pair (pair w u) t) i.w) q
      have I : Ev E (pair (pair (pair (pair w u) t) i.w) s) i.a (sized 301) (.comp .snd .fst) 3 :=
        ⟨_, _, rfl, i.ok.1 ▸ num_sized (by omega), le_rfl⟩
      have P : Ev E (pair (pair (pair (pair w u) t) i.w) s) p (sized 301) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 :=
        ⟨_, _, rfl, hp.1 ▸ num_sized (hp.2.trans_lt (by decide)), le_rfl⟩
      have T : Ev E (pair (pair (pair (pair w u) t) i.w) s) () (fun _ x => x = t) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
      have B := evCall T I fun _ _ x y => by rw [x, y.1]; exact byte_made.spec E d i.a t (by omega) ht
      have C := (inferInstance : Ev E (pair (pair (pair (pair w u) t) i.w) s) (Met d p i.a ∨ 0 < i.a ∧ window d i.a % 2 ^ 8 = p) (sized 2) _ _)
      Ev.le (n := 14000) (C.test met_succ.symm) (by decide +kernel)
    exact ((D.comp (cells_made.spec E a d · e)).keep fun t ht =>
      have L : Ev E (pair (pair w u) t) d.length (sized (wd a)) _ _ := inferInstance
      (ev_loop (N := d.length) (f := Met d p) (sized 2) (L.as fun _ q => ⟨q.1, le_rfl⟩) (ev_false (by simp [Met]))
        (step t ht)).test (met_iff (hp.2.trans_lt (by decide)))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem evAmong (h : Ev E v d (sized a) c m) (h' : Ev E v p (upto 128) c' m') (e : a < 2 ^ 258) :
    Ev E v (Fin.ofNat 256 p ∈ d.tail) (sized 2) (.comp among_made.code (.pair c c')) (m + m' + 1 + (2 ^ 23 + 8200 * a) + 1) :=
  evCall h h' fun u u' q q' => among_made.spec E a d p u u' e q q'
end MoulinHelped.Counted.Cheaters.Gate
