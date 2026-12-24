import Cost.Proof.DesignCharges
import Cost.Proof.Range.Plain
import Cost.Proof.Below
/-! # Witnesses for the controls on run clauses

The controls bound a wait or a constant in programs of a given form. They say something only if a program of this form meets the clause.
These witnesses take the three clauses with the fewest units: 3 (the ladder and the leak machine), 12 (a programmed table) and 16 (the forgers of range keys). -/
noncomputable section
namespace Cost.Budgets.Witness
open Classical Common Val Circuit Shape Cost.Ladder
open Data (code)

/-- At `g = 2^13`, programs with a wait in the first step, and with either form of the routine for queries at a constant of up to 14,338 bits, meet the run
clauses of the ladder with `H` alone and of the leak machine around an adversary that only gives its output. -/
def BareMet : Prop := ∀ k m, (m + 1).size ≤ 14338 → ∀ c ∈ [Code.comp (.num (256 ^ 256)) (wait 0), .ite (.num (m + 1)) (.num (256 ^ 256)) .id],
  (∀ y : Bytes × Sig, (only (2 ^ 13)).Runs Instance Unit ⟨.comp (.pair .id (.num 0)) (wait k), c, .id, .num 0⟩ (fun _ : Instance => .ret y)
    (2 ^ 18 + 2 * k + (code y).size + 7)) ∧
  Leak.Runs (only (2 ^ 13)) ⟨.comp (.pair (.pair (.comp .snd .fst) .snd) (.num 0)) (wait k), c, .id, .num 0⟩ (fun _ => .ret True) (2 ^ 18 + 2 * k + 13)
/-- With one written point, a routine meets the clause on a programmed table with a constant of 19,000 bits, or a wait of 50, on its branch for `H`. -/
def TableMet : Prop := ∃ f f' : Code, ∀ (O : Oracles) m (x : Bytes) (o : Out), (m + 1).size ≤ 19000 → x.length = 832 →
  ∀ c ∈ [Code.ite (.num (m + 1)) f .id, .comp f (wait 50)],
    O.Programs (answering (.ite inner f' c)) 1 (pair ((num 0).put (code x).path (pair (num 1) (code o))) (num 0))
/-- While the table is empty, a routine that passes each query on meets this clause too, at each price: with a constant of 32,000 bits or a wait of 110 on its branch
for `H`, or with a wait of 2 at its head. -/
def BlindMet : Prop := let pass : Code := .comp .ask (.comp .snd .fst); ∀ (O : Oracles) m, (m + 1).size ≤ 32000 →
  ∀ c ∈ [Code.ite inner pass (.ite (.num (m + 1)) pass .id), .ite inner pass (.comp pass (wait 110)), .comp pass (wait 2)], O.Programs (answering c) 0 (pair (num 0) (num 0))
/-- A routine passes the queries of range keys on within 16 units and steps, with a constant of 6 bits or a wait of 2 on its branch for `H`. -/
def PassMet : Prop := ∃ f f' : Code, ∀ g E s, ∀ c ∈ [Code.ite (.num 63) f .id, .comp f (wait 2)],
  Range.Passes g E (answering (.ite outer f' c)) (node (known (num 0))) s

theorem bareMet : BareMet := fun k m hm c hc => by
  have t : (only (2 ^ 13)).toll 0 = 16384 := by decide
  have a := forwarding 0 m
  have ok (s) : (only (2 ^ 13)).Forwards (answering c) s ∧ Leak.Passes (only (2 ^ 13)) (answering c) s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨((a s).1 _).1.2 ⟨rfl, by decide⟩, ((a s).2 _).1.2 ⟨rfl, by omega⟩⟩
    · exact ⟨((a s).1 _).2.2 (by omega), ((a s).2 _).2.2 (by omega)⟩
  have plain : Cost.Plain anyCall c 1 ∧ c.simple := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨⟨fun _ _ => trivial⟩, rfl⟩, ⟨⟨fun E v => run_tests E m _ v ▸ trivial⟩, rfl⟩]
  refine ⟨fun y => ⟨fun i hi => ?_, ?_⟩, fun i hi => ?_, Reduction.pointwise_below _ Sum.isLeft plain.1 plain.2⟩
  · rw [Pays, run_after]
    refine ⟨show 2 * k + 1 + 3 + 1 + (code i).size ≤ _ by omega, ⟨⟨i, rfl⟩, hi.trans (Nat.le_add_right ..)⟩, ok _ |>.1, ?_⟩
    exact ⟨show 1 + (code y).size ≤ _ - (2 * k + 1 + 3 + 1 + (code i).size) by omega, ⟨(), rfl⟩,
      show 1 ≤ _ - (2 * k + 1 + 3 + 1 + (code i).size) - (1 + (code y).size) by omega⟩
  · exact Reduction.pointwise_below _ _ plain.1 plain.2
  · rw [Pays, run_after]
    have e : (code i).size = (code i.1.1).size + (code i.1.2).size + 1 + (code i.2).size + 1 := rfl
    refine ⟨show 2 * k + 1 + 7 + 1 + (code i).size ≤ _ by omega, ⟨⟨(i.1.2, i.2), rfl⟩,
      show (code i.1.2).size + (code i.2).size + 1 ≤ _ by omega⟩, ok _ |>.2, ?_⟩
    have one : (code True).size = 2 := by simp [code, Val.size, Nat.size_one]
    exact ⟨show 1 + (code True).size ≤ _ - (2 * k + 1 + 7 + 1 + (code i).size) by omega, ⟨False, by simp [code]⟩,
      show 1 ≤ _ - (2 * k + 1 + 7 + 1 + (code i).size) - (1 + (code True).size) by omega⟩
section
variable {L : Lent} {a g : ℕ} {t u : Shape} {n : ℕ} {N K} {f : Code}
theorem lays_wait (k : ℕ) (h : Lays L a g f t u n N K) : Lays L a g (.comp f (wait k)) t u (2 * k + 1 + n + 1) N fun _ => .all :=
  let ⟨b, e, z⟩ := lay_wait L a g t k
  lays_free (K := fun _ => .all) ⟨_, e, rfl, le_rfl, fun d => ⟨(z d).le, Need.sub_all _⟩⟩ h
end
theorem tableMet : TableMet := by
  refine ⟨.comp overlayCode (.pair (.comp .snd (.comp .snd .fst)) (.comp .fst .snd)), .comp .ask (.comp .snd .fst), fun O m x₀ o hm hx₀ c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have h := Tbl.blank.put hx₀ o (Classical.arbitrary Sig)
  change O.Programs _ 1 (pair (written (num 0) x₀ o) (num 0))
  generalize written (num 0) x₀ o = tbl, [(x₀, o, Classical.arbitrary Sig)] = T at *
  refine ⟨?_, fun a ℓ => ?_, fun L a t x hx => ?_, kept_form h fun w x => ?_, ⟨1 * cellBits, by decide, h.2.2.2, trivial⟩, fun x _ =>
    ⟨0, show 0 < cellBits by decide, ⟨∅, fun _ _ _ => rfl, by simp [Val.fst, Val.snd, apart_self]⟩, trivial⟩⟩
  · rintro ((x | y) | y) hy
    · have e : run O.library (.pair (.comp .snd (.comp .snd .fst)) (.comp .fst .snd)) (pair (code (.inl (.inl x) : O.Call)) (pair tbl (num 0))) =
        pure (pair (code x) tbl, 9) := rfl
      have p := (overlay_toll (O := O) h x).after e
      have z : (code (.inl (.inl x) : O.Call)).size = (code x).size + 4 := show 1 + (1 + (code x).size + 1) + 1 = _ by omega
      have := O.toll_mono (show (code x).size + 2 ≤ (code x).size + 4 by omega)
      have q : Ex O.library 0 O.port (pair (code (.inl (.inl x) : O.Call)) (pair tbl (num 0))) (O.overlay T x) Mldsa.out256 c
          (3 * (code x).size + O.toll ((code x).size + 2) + 32500) := by
        rcases hc with rfl | rfl
        · exact (ex_pos (w := num (m + 1)) (k := (m + 1).size + 1) rfl nofun p).mono (fun _ _ => id) (by omega)
        · exact (p.after (run_wait _ _ 50)).mono (fun _ _ => id) (by omega)
      exact ((ex_zero (k := 5) (t := .comp .ask (.comp .snd .fst)) (c := inner) rfl q).out.ends (grounded O) _).mono fun r k ⟨a, g, ⟨p, l⟩, l'⟩ =>
        ⟨by clear * - l l' z this; beta_reduce; rw [z] at *; omega, ⟨a, p.1.symm⟩, p.2.trans O.hash_fits⟩
    · have z : (code (.inl (.inr y) : O.Call)).size = (code (.inr y : O.Q)).size + 2 := show 1 + (code (.inr y : O.Q)).size + 1 = _ by omega
      have := O.toll_mono (show (code (.inr y : O.Q)).size ≤ (code (.inr y : O.Q)).size + 2 by omega)
      exact ((ex_pos (w := num 1) (k := 5) (e := c) (c := inner) (v := pair (code (.inl (.inr y) : O.Call)) (pair tbl (num 0))) rfl nofun
        ((ask_ex (.inr y)).after (c' := .comp .snd .fst) (k := 3) rfl)).out.ends (grounded O) _).mono fun r k ⟨a, g, ⟨p, l⟩, l'⟩ =>
        ⟨by clear * - l l' z this; beta_reduce; rw [z] at *; omega, ⟨a, p.symm⟩, by rw [show r.1 = code (α := O.V y) a from p]; exact O.fits y a⟩
    · cases hy
  · have first := (lays_num (L := hashLent) (a := a) (g := O.g) (k := 0)).pair (lays_fst (x := reg (ℓ + 1)) (y := Shape.table tbl slot))
    have both := (first.pair (cell_lays tbl)).comp (M := fun _ => .all)
      (N := fun d => (min ℓ 6656 + d.cut 2050 + 2 * a + 11) * a + (ℓ - 6656) + d.cut 2050 + 6) pick_lays fun d e h => ⟨by
        have := (h.parts.2.parts.2.cut (k := 2050)).trans (cut_trim d)
        have := Nat.mul_le_mul_right a (show min ℓ 6656 + e.snd.snd.cut 2050 + 2 * a + 10 ≤ min ℓ 6656 + d.cut 2050 + 2 * a + 11 by omega)
        omega, Need.sub_all _⟩
    have call := lays_free (L := hashLent) (a := a) (g := O.g) (lays_fst (x := hashQuery ℓ) (y := node (Shape.table tbl slot) (known (num 0)))) lays_snd
    have read := lays_free ((lays_free call lays_snd).pair (lays_free lays_snd lays_fst)) both
    have kind := lays_free call (lays_fst (L := hashLent) (a := a) (g := O.g))
    have mul (d : Need) := Nat.mul_le_mul_right a (show min ℓ 6656 + d.cut 2050 + 2 * a + 11 ≤ min ℓ 6656 + d.cut 2050 + 2 * a + 12 by omega)
    rcases hc with rfl | rfl
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (kind.zero (Lays.nonzero lays_num read)) fun d => by have := mul d; unfold lookUnits; omega
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (kind.zero (lays_wait 50 read)) fun d => by have := mul d; unfold lookUnits; omega
  · have call := lays_free (L := L) (a := a) (g := O.g) (lays_fst (x := otherQuery t) (y := node (Shape.table tbl slot) (known (num 0)))) lays_snd
    exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (Lays.nonzero (i := 0) (lays_free call lays_fst) (lays_free call (Nilas.lays_called hx))) fun d => by omega
  · rw [answering, value_ite (u := num 0) rfl, if_pos rfl]
    rcases hc with rfl | rfl
    · rw [value_ite (u := num (m + 1)) rfl, if_neg nofun, value_comp (u := pair (code x) tbl) rfl]
    · rw [value_comp (run_wait _ _ 50), value_comp (u := pair (code x) tbl) rfl]
theorem blindMet : BlindMet := fun O m hm c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have h : Tbl 0 [] (num 0) := Tbl.blank
  have call (L a t) := lays_free (L := L) (a := a) (g := O.g) (lays_fst (x := node (known (num 0)) t) (y := node (Shape.table (num 0) slot) (known (num 0)))) lays_snd
  refine ⟨?_, fun a ℓ => ?_, fun L a t x hx => ?_, kept_form h fun w x => ?_, ⟨0, by decide, ⟨∅, fun _ _ _ => rfl, by simp [apart, Val.fst]⟩, trivial⟩, fun x _ =>
    ⟨0, show 0 < cellBits by decide, ⟨∅, fun _ _ _ => rfl, by simp [Val.fst, Val.snd, apart]⟩, trivial⟩⟩
  · rintro (y | y) hy
    swap; · cases hy
    have z : (code (.inl y : O.Call)).size = (code y).size + 2 := show 1 + (code y).size + 1 = _ by omega
    have := O.toll_mono (show (code y).size ≤ (code y).size + 2 by omega)
    have p := (ask_ex y).after (c' := .comp .snd .fst) (k := 3) (v := pair (code (.inl y : O.Call)) (pair (num 0) (num 0))) rfl
    have q : Ex O.library 0 O.port (pair (code (.inl y : O.Call)) (pair (num 0) (num 0))) (Common.call (R := O.R) y) (fun r w => w = code r) c
        ((code y).size + O.toll (code y).size + 32020) := by
      rcases hc with rfl | rfl | rfl
      · rcases y with y | y
        · exact (ex_zero (k := 5) rfl (ex_pos (w := num (m + 1)) (k := (m + 1).size + 1) rfl nofun p)).mono (fun _ _ => id) (by omega)
        · exact (ex_pos (w := num 1) (k := 5) rfl nofun p).mono (fun _ _ => id) (by omega)
      · rcases y with y | y
        · exact (ex_zero (k := 5) rfl (p.after (run_wait _ _ 110))).mono (fun _ _ => id) (by omega)
        · exact (ex_pos (w := num 1) (k := 5) rfl nofun p).mono (fun _ _ => id) (by omega)
      · exact (p.after (run_wait _ _ 2)).mono (fun _ _ => id) (by omega)
    exact (q.out.ends (grounded O) _).mono fun r k ⟨a, g, ⟨p, l⟩, l'⟩ =>
      ⟨by clear * - l l' z this; beta_reduce; rw [z] at *; omega, ⟨a, p.symm⟩, by rw [show r.1 = code a from p]; exact O.reply_fits y a⟩
  · have pass := lays_free (call hashLent a (node (known (num 0)) (reg (ℓ + 1)))) (lays_ask (u := bits 2049) rfl)
    have kind := lays_free (call hashLent a (node (known (num 0)) (reg (ℓ + 1)))) lays_fst
    have fit (d : Need) : let t := node (known (num 0)) (reg (ℓ + 1))
        233 + (t.whole + hashLent.fee none t (bits 2049) d + O.g * ((t.size - 1) / 1088 + max 1 (hashLent.squeeze none t (bits 2049) d))) ≤
          lookUnits a O.g ℓ (d.cut 2050) := by
      have e : (max (ℓ + 1 + 1) (1 + 1 + 1) + 1) / 1088 = (ℓ + 3) / 1088 := by omega
      simp only [lookUnits, perms, hashLent, Shape.whole, Shape.reads, Shape.text, Shape.size, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero, Nat.zero_add,
        Nat.add_sub_cancel, Nat.add_comm 1, e]
      omega
    rcases hc with rfl | rfl | rfl
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (kind.zero (Lays.nonzero lays_num pass)) fun d => le_trans (by omega) (fit d)
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (kind.zero (lays_wait 110 pass)) fun d => le_trans (by omega) (fit d)
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (lays_wait 2 pass) fun d => le_trans (by omega) (fit d)
  · have pass := lays_free (call L a (node (known (num 1)) t)) (Nilas.lays_called hx)
    have kind := lays_free (call L a (node (known (num 1)) t)) lays_fst
    rcases hc with rfl | rfl | rfl
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (Lays.nonzero (i := 0) kind pass) fun d => by omega
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (Lays.nonzero (i := 0) kind pass) fun d => by omega
    · exact Nilas.wired_of ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (lays_wait 2 pass) fun d => by omega
  · obtain ⟨u, k, e, hu, -⟩ := (cell_ev O.library h x).out
    obtain rfl : u = num 0 := hu
    have e' : run O.library (.pair (.pair (.num 0) .fst) cellCode) (pair (code x) (num 0)) = pure (pair (pair (num 0) (code x)) (num 0), 3 + k + 1) := by
      rw [run, e]; rfl
    have pass : value O.library w (.comp .ask (.comp .snd .fst)) (pair (code (.inl (.inl x) : O.Call)) (pair (num 0) (num 0))) = w (pair (num 0) (code x)) := by
      rw [value_comp (u := pair (num 0) (code x)) rfl, value_ask]
    rw [overlayCode, value_comp e', value_pick, if_pos rfl, answering]
    rcases hc with rfl | rfl | rfl
    · rw [value_ite (u := num 0) rfl, if_pos rfl, value_ite (u := num (m + 1)) rfl, if_neg nofun, pass]
    · rw [value_ite (u := num 0) rfl, if_pos rfl, value_comp (run_wait _ _ 110), pass]
    · rw [value_comp (run_wait _ _ 2), pass]
theorem passMet : PassMet := by
  refine ⟨.comp .ask (.pair (.num 0) .fst), .comp .ask (.pair (.num 0) (.pair (.num 1) .fst)), fun g E s c hc j hj => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have six : (63 : ℕ).size = 6 := by decide
  have ask (v s : Val) := Nilas.run_asks (E := E) (c := .pair (.num 0) .fst) (v := pair v s) (w := pair (num 0) v) (m := 3) rfl
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have pass (Λ a t x) (hx : x ∈ called Λ g none (node (known (num 0)) (node (known (num 0)) t))) :=
      lays_free ((((lays_num (k := 0)).pair (lays_fst (x := node (known (num 0)) t) (y := known s))).mono le_rfl (n' := fun _ => 0) (fun _ => le_rfl)
        fun _ => Need.sub_all _)) (Nilas.lays_called (a := a) (t := node (known (num 0)) (node (known (num 0)) t)) hx)
    rcases hc with rfl | rfl
    · refine ⟨fun v => ⟨pair (num 0) (pair (num 0) v), 3 + ((63 : ℕ).size + 1 + (3 + (pair (num 0) (pair (num 0) v)).size + 1) + 1) + 1, ⟨rfl, rfl, rfl⟩, by omega, ?_⟩,
        fun Λ a t x hx => Nilas.wired_of rfl rfl ((lays_free lays_fst lays_fst).zero (Lays.nonzero (i := 62) lays_num (pass Λ a t x hx))) fun d => by omega⟩
      rw [answering, run_zero (j := 3) rfl, run_one (m := 62) rfl, ask]; rfl
    · refine ⟨fun v => ⟨pair (num 0) (pair (num 0) v), 3 + (2 * 2 + 1 + (3 + (pair (num 0) (pair (num 0) v)).size + 1) + 1) + 1, ⟨rfl, rfl, rfl⟩, by omega, ?_⟩,
        fun Λ a t x hx => Nilas.wired_of rfl rfl ((lays_free lays_fst lays_fst).zero (lays_wait 2 (pass Λ a t x hx))) fun d => by omega⟩
      rw [answering, run_zero (j := 3) rfl, run_after, ask]; rfl
  · refine ⟨fun v => ⟨pair (num 0) (pair (num 1) (pair (num 1) v)), 3 + (6 + (pair (num 0) (pair (num 1) (pair (num 1) v))).size + 1) + 1,
      ⟨rfl, rfl, rfl, rfl⟩, by omega, ?_⟩, fun Λ a t x hx => ?_⟩
    · rw [answering, run_one (m := 0) (j := 3) rfl, Nilas.run_asks (w := pair (num 0) (pair (num 1) (pair (num 1) v))) (m := 6) rfl]; rfl
    have pass := lays_free ((((lays_num (k := 0)).pair ((lays_num (k := 1)).pair (lays_fst (x := node (known (num 1)) t) (y := known s)))).mono le_rfl (n' := fun _ => 0)
      (fun _ => le_rfl) fun _ => Need.sub_all _)) (Nilas.lays_called (a := a) (t := node (known (num 0)) (node (known (num 1)) (node (known (num 1)) t))) hx)
    exact Nilas.wired_of rfl rfl (Lays.nonzero (i := 0) (lays_free lays_fst lays_fst) pass) fun d => by omega
theorem met : BareMet ∧ TableMet ∧ BlindMet ∧ PassMet := ⟨bareMet, tableMet, blindMet, passMet⟩
end Cost.Budgets.Witness
