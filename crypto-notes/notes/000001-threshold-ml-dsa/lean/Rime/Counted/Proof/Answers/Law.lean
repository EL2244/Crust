import Rime.Counted.Proof.Answers.FlatVal
import Rime.Counted.Proof.Answers.OutWide
open Cost Rime.Counted.Strings
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 7000
set_option maxRecDepth 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Function Common Rime.Keygen
open Rime
open Common (Bytes Out Prog)
open Rime.Counted.Library.Programs (Returns Twin)
variable {x : Caps} {Q' : Type} {R' : Q' → Type} {up sis : Bool} {s : Seen x} {y : Bytes} {below : Bytes → Low x R' Out}

theorem play_pure {Q : Type} {R : Q → Type} {hash : ℕ → Prog Q R ℕ} {kw hv av tv} : ∀ (l : List Line) D σ, ProgOk kw D l →
    (∀ u f e, .dig u f e ∈ l → f.val (sig hv av tv D l σ) av tv = 0) → play hash av tv D l σ = pure (sig hv av tv D l σ)
  | [], _, _, _, _ => rfl
  | .set e :: l, D, σ, o, h => play_pure l _ _ o.2 fun u f e m => h u f e (List.mem_cons_of_mem _ m)
  | .dig u f e :: l, D, σ, o, h => by
    have z : f.val σ av tv = 0 := (f.val_congr (fun i hi => (sig_below (.dig u f e :: l) D σ i hi).symm) o.1.1).trans (h u f e List.mem_cons_self)
    have := play_pure (hash := hash) l (D + 1) (update σ D (Line.val hv av tv σ (.dig u f e))) o.2 fun u f e m => h u f e (List.mem_cons_of_mem _ m)
    rw [play, sig, ← this, Line.play, Line.val, if_neg (by simp [z]), if_neg (by simp [z])]; rfl
theorem dig_gate {n P u f e} (h : .dig u f e ∈ prog n up sis P) : f = .var 2 := by
  simp only [prog, when_set, padLine, dealLine, digLine, List.mem_cons, reduceCtorEq, false_or, Line.dig.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> exact h.2.1
theorem thin_below (r : x.ρ ∈ Rime.rows) (e : x.C.sort y = .f y) (h : s.set y = none) :
    thinOf true true s below y = .ask (.inr (.str y)) fun o => (fun a => ahead (B.bytes a) o) <$> below y := by
  refine congrArg _ (funext fun o => ?_)
  have ok := prog_ok (up := true) (sis := true) (pars_ok r)
  have O := sig_obeys (hv := fun _ => 0) (av := partsOf true s y o) (tv := tabled s.d s.set) (σ := fun _ => 0) ok
  have n := fips_facts r O e
  change (play digP (partsOf true s y o) _ 0 _ _).bind _ = _
  rw [play_pure (hv := fun _ => 0) _ 0 _ ok fun u f e m => dig_gate m ▸ n.2.1]
  generalize sig _ _ _ 0 _ _ = σ at *
  have n35 : σ 35 = 0 := not_not.1 fun c => ((f35 r O).1 c).2.2 (by rw [setOf, if_pos e, h]; rfl)
  have y36 := (e36 O).2 ⟨rfl, if_neg fun c => (typed_sort r y).1 c.2 e, n35⟩
  have n38 : σ 38 = 0 := not_not.1 fun c => ((e38 O).1 c).elim (· n.2.2.1) (· n35)
  have alt : altOn true s (pb <$> below y) σ = pb <$> below y := by
    refine (if_neg fun c => c.1 n.2.2.2.2.2.2.2.1).trans ((if_neg (not_not.2 n38)).trans ((if_neg (not_not.2 n.2.2.2.2.2.2.1)).trans (if_pos y36)))
  change bytesAt x.L <$> mainP _ σ (altOn true s _ σ) (pb o) = _
  rw [alt, mainP]
  refine (bind_bind ..).trans ((bind_bind ..).trans (congrArg _ (funext fun a => congrArg Prog.ret ?_)))
  rw [fips_cut r O e ((e37 O).2 (.inr y36))]
  exact splice_bytes _ o (Encoding.bytes_length a) (pb_mod (n := 256) a)
theorem twin_sha (r : x.ρ ∈ Rime.rows) (f : Bound.Fit (G := x.G) x.U x.dl) (I : s.Inv up) (hs : sis → up)
    (hb : up → ¬ sis → ∀ y, below y = own (oraWay x false (.f y))) (y : Bytes) : Twin (fatOf up s below y) (thinOf up sis s below y) := by
  have same (u) (e : x.C.sort y = .f u) : u = y := by have := Laws.code_sort x y; rwa [e] at this
  by_cases c : sis ∧ x.C.sort y = .f y ∧ s.set y = none
  · obtain ⟨rfl, e, h⟩ := c; obtain rfl := hs rfl
    exact .inl ((fat_below e h I.table).trans (thin_below r e h).symm)
  refine .inr fun F => ?_
  have O := sig_obeys (hv := hashOf F) (av := partsOf sis s y (F (.str y))) (tv := tabled s.d s.set) (σ := fun _ => 0) (prog_ok (up := up) (sis := sis) (pars_ok r))
  have D := sig_digs (hv := hashOf F) (av := partsOf sis s y (F (.str y))) (tv := tabled s.d s.set) (up := up) (sis := sis) (pars_ok r) fun _ => 0
  have fin {a} (h : levels F up sis s y (F (.str y)) 36 = 0) (u : Fills F up s below y a) (v : outV F up s (levels F up sis s y (F (.str y))) (F (.str y)) = a) :
      ∃ a, Returns (fun _ _ => False) F (fatOf up s below y) a ∧ Returns (fun _ _ => False) F (thinOf up sis s below y) a := ⟨a, u, v ▸ thin_value h⟩
  have typed' {z} (e : x.C.sort y = z) (n : ∀ u, z ≠ .f u := by nofun) := (no_set r O (e ▸ n) rfl).2.1
  by_cases c1 : ∃ pid c, x.C.sort y = .h (.coin pid x.W.h c) ∧ s.d.toss.map (·.1) = some c
  · obtain ⟨pid, c, e, h⟩ := c1; exact fin (typed' e) (fills_coin r e h) (out_coin r O rfl e h)
  by_cases c2 : ∃ V c, x.C.sort y = .h (.rho V c) ∧ s.d.toss.map (·.1) = some (c x.W.h)
  · obtain ⟨V, c, e, h⟩ := c2
    obtain ⟨⟨k, V', cs, ds⟩, t, a⟩ := Option.map_eq_some_iff.1 h
    by_cases v : up ∧ V = V'
    · obtain ⟨rfl, rfl⟩ := v
      by_cases m : Agree c cs (coinDigs F s c) ds
      · exact fin (typed' e) (fills_hit r e t a.symm m) (out_kept r O rfl D f.honest rfl e t a.symm m)
      · exact fin (typed' e) (fills_toss r e t a.symm m) (out_toss r O rfl D f.honest rfl e t a.symm m)
    · exact fin (typed' e) (fills_rho r e t a.symm v) (out_rho r O rfl e t a.symm v)
  by_cases c3 : ∃ pid j l m, Dealt (x := x) y pid j l ∧ (l[slot (G := x.G) x.U x.dl j]?).bind (Keygen.named (s.d.box x.T)) = some m
  · obtain ⟨pid, j, l, m, e, h⟩ := c3; exact fin (typed' e.1) (fills_dealt r e.1 h e.2.1 e.2.2) (out_deal r O rfl e h)
  by_cases c4 : ∃ a sid m, x.C.sort y = .h (.pieceKey a sid x.U) ∧ Keygen.named (s.d.box x.T) a = some m
  · obtain ⟨a, sid, m, e, h⟩ := c4; exact fin (typed' e) (fills_piece r e h) (out_key r O rfl e h)
  by_cases c5 : ∃ V u z, x.C.sort y = .h (.image V x.dl u) ∧ s.d.image = some z ∧ s.d.si = some u
  · obtain ⟨V, u, z, e, h, k⟩ := c5
    refine fin (typed' e) (fills_image r e h k) ?_
    split_ifs with v
    exacts [by subst v; exact out_open r O rfl e h k, out_image r O rfl e h k v]
  have miss {V j u} (e : x.C.sort y = .h (.image V j u)) : ¬ (j = x.dl ∧ s.d.image ≠ none ∧ s.d.si = some u) := by
    rintro ⟨rfl, a, b⟩; obtain ⟨z, q⟩ := Option.ne_none_iff_exists'.1 a; exact c5 ⟨V, u, z, e, q, b⟩
  by_cases c6 : up ∧ ∃ V j u, x.C.sort y = .h (.image V j u)
  · obtain ⟨rfl, V, j, u, e⟩ := c6; exact fin (typed' e) (fills_pad r e (miss e)) (out_pad r O rfl rfl e (miss e))
  by_cases c7 : up ∧ ∃ g i u, x.C.sort y = .s (.commit g i u)
  · obtain ⟨rfl, g, i, u, e⟩ := c7
    refine fin (typed' e) (fills_cm r e) ?_
    cases q : s.cells ((g, i), u) with
    | none => exact out_cm r O rfl rfl e q
    | some a => exact out_cell r O rfl rfl e q (I.cells g i u (by simp [q]))
  by_cases c8 : up ∧ x.C.sort y = .f y ∧ s.set y ≠ none
  · obtain ⟨rfl, e, h⟩ := c8
    obtain ⟨a, q⟩ := Option.ne_none_iff_exists'.1 h
    exact fin (out_set (F := F) r O rfl e (I.set y h) q).1 (fills_set e q) (out_set r O rfl e (I.set y h) q).2
  have n35 := mt (f35 r O).1 fun ⟨u, _, h⟩ => h (by
    unfold setOf; split_ifs with e; exacts [by rw [not_not.1 fun q => c8 ⟨u, e, q⟩]; rfl, rfl])
  have n36 := mt (e36 O).1 fun ⟨u, h, _⟩ => by
    have e : x.C.sort y = .f y := not_not.1 fun q => by rw [partsOf, parted, if_pos ⟨u, (typed_sort r y).2 q⟩] at h; cases h
    exact c ⟨u, e, not_not.1 fun q => c8 ⟨hs u, e, q⟩⟩
  refine fin (not_not.1 n36) (fills_usual r ⟨fun pid c e h => c1 ⟨pid, c, e, h⟩, fun V c e h => c2 ⟨V, c, e, h⟩,
    fun pid j l e a b => Option.eq_none_iff_forall_ne_some.2 fun m h => c3 ⟨pid, j, l, m, ⟨e, a, b⟩, h⟩,
    fun k sid e => Option.eq_none_iff_forall_ne_some.2 fun m h => c4 ⟨k, sid, m, e, h⟩, fun V j u e => ⟨fun v => c6 ⟨v, V, j, u, e⟩, miss e⟩,
    fun v g i u e => c7 ⟨v, g, i, u, e⟩, fun v u e => ?_⟩)
    (out_plain r O (not_not.1 fun q => ((e37 O).1 q).elim n35 n36) (not_not.1 (mt (f1 r O).1 c2)) (not_not.1 (mt (f10 r O).1 c1)) (not_not.1 (mt (f21 r O).1 c3))
      (not_not.1 (mt (f22 r O).1 c4)) (not_not.1 (mt (f25 r O).1 c7)) (not_not.1 (mt (f31 r O).1 c5))
      fun j => not_not.1 (mt (f26 r O j).1 fun ⟨v, V, u, e⟩ => c6 ⟨v, V, j, u, e⟩))
  obtain rfl := same u e
  have h := not_not.1 fun q => c8 ⟨v, e, q⟩
  exact ⟨I.table, h, hb v (fun q => c ⟨q, e, h⟩) _⟩
end Rime.Counted.Answers
