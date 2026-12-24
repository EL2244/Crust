import Cost.Proof.Flurry.Played
import Cost.Proof.Range.Lasts
/-! # Flurry on the machine: the results of the forger, the distinguisher and the solver of MSIS -/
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
open Cost.Range (rd ev_get ev_same solution solution_made fallback)
open Cost.Nilas.Core (sized_pair)
open _root_.Flurry.Strong (Many)
variable {F : Form} {κ : Type} {V : Rep κ} {W : ℕ}

/-- What the endings ask of a code. -/
def Ends' (F : Form) {α : Type} [Data α] (fin : ∀ {κ}, Ending F κ α) (c : Code) : Prop := ∀ (κ : Type) (V : Rep κ) W w n B, n < 2 ^ 66 → ∀ (e : Env F κ) (o : Output F.G (stock F.L) w) (p : Prop) d y m s vp vd vy z,
  (code o).size ≤ B → sized 2 p vp → Laid B n e.ek e.own d vd → both (table (sized 2)) (table seenRead) y vy → standing (fun _ _ _ => True) V W e n (m, s) z →
    Ev lib (pair (code o) (pair vp (pair vd (pair vy z)))) (fin e o p d y m) (sized (2 * big B + 2 ^ 17)) c (finFee w n (code o).size B)
def forged (p : Party F.G) : Ending F κ (Bytes × Sig) := fun _ _ _ d _ _ =>
  ((d.passed.find? fun x => x.1 = p ∧ (p, x.2.1) ∉ d.signed).map (·.2)).getD (default : Bytes × (stock F.L).Sig)
def verdict {w} (a : Rho × Mat) (f : Many F.G w) (ok : Fin f.m → Prop) : Prop := (∀ i, ok i) ∧ Injective f.sig ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = a.1 → f.pk.A = a.2)
def beyond : Ending F κ Prop := fun e o _ _ y m => Strong.Beyond o.f (verdict e.a o.f y.1) m
def candidates {w} (f : Many F.G w) : List (Vec 5 Fq) := fallback :: 0 :: (List.ofFn f.sig).map (·.z)
def solved : Ending F κ (Vec 5 Fq × Vec 6 Fq) := fun e o _ _ _ _ => solution e.a.2 (candidates o.f)
theorem complete_finite {G : Setting} (m : Mem G) (r msg) : (complete m r msg).Finite :=
  (m.revealed.map (·.2.2.2)).finite_toSet.subset fun ct ⟨_, ⟨i, hi⟩, h⟩ => List.mem_map.2 ⟨_, h i hi, rfl⟩
theorem complete_le {G : Setting} (m : Mem G) (r msg) : (complete m r msg).ncard ≤ m.revealed.length :=
  (Set.ncard_le_ncard (t := (m.revealed.map (·.2.2.2)).toFinset) (fun ct (u : ct ∈ complete m r msg) => List.mem_toFinset.2 (let ⟨_, ⟨i, hi⟩, h⟩ := u; List.mem_map.2 ⟨_, h i hi, rfl⟩))).trans
    ((Set.ncard_coe_finset _).le.trans ((List.toFinset_card_le _).trans (List.length_map _).le))
theorem pieces {w} (o : Output F.G (stock F.L) w) : (code o.f.r).size + (code o.f.pk).size + (code o.f.msg).size + (code (List.ofFn o.f.sig)).size ≤ (code o).size := by
  change _ ≤ (code o.f.r).size + ((code o.f.pk).size + ((code o.f.msg).size + ((code (List.ofFn o.f.sig)).size + _ + 1) + 1) + 1) + 1; omega
theorem sig_list {w} (o : Output F.G (stock F.L) w) (t : Val) {k : ℕ} (hk : o.f.m ≤ k) : Ev lib (pair (code o) t) (List.ofFn o.f.sig) (many (sized (code o).size) k) (.comp (nth 3) .fst) 9 :=
  rd _ 9 ((many_code fun x hx => ⟨rfl, (part_le hx).trans (by have := pieces o; omega)⟩).le (by rw [List.length_ofFn]; exact hk))
theorem ev_find {α : Type} {r : Rep α} {l : List α} {p : α → Bool} {E v k c m c' m' b} (h : Ev E v l (many r k) c m) (h' : ∀ z : Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m') :
    Ev E v (l.find? p) (maybe r) (walk c (.num 0) (.ite (.comp .snd .fst) (.comp .snd .fst) (.ite (atCell c') (.pair (.num 1) .snd) (.num 0))))
      (m + 1 + k * (3 + max 3 (5 + m' + 1 + max 4 1 + 1) + 1 + k.size + 23) + 16) := inferInstance
variable [hF : Fine F]
theorem forged_made (p : Party F.G) : Made 40000 (Ends' F (forged p)) := by
  have s : (code (default : Bytes × (stock F.L).Sig)).size ≤ 39000 := by
    have := share_size 0; have : (code (fun _ => false : Vec 6 Bool)).size ≤ 4610 := (Small.out _).trans (by decide +kernel)
    have e : (code ([] : Bytes)).size = 2 := bytes_size _
    have e' : (code (default : Bytes × (stock F.L).Sig)).size = (code ([] : Bytes)).size + ((code ([] : Bytes)).size + ((code (0 : Share)).size + (code (fun _ => false : Vec 6 Bool)).size + 1) + 1) + 1 := rfl
    omega
  have : Sized (quote (code (default : Bytes × (stock F.L).Sig))) 39000 := ⟨(size_quote _).trans_le s⟩
  have sp := Honest.party_size p
  have : Sized (.num p.val) 8 := ⟨sp⟩
  apply Exists.intro
  refine ⟨fun κ V W w n B hn e o ok d y m s' vp vd vy z ho _ h _ _ => ?_, ?_⟩
  · let v := pair (code o) (pair vp (pair vd (pair vy z)))
    have D : Ev lib v d (Laid B n e.ek e.own) _ _ := rd (.comp .fst (.comp .snd .snd)) 5 h
    have l := ev_nth 6 D fun _ u => u.passed
    have t (x : Held (sized (2 * big B) : Rep (Party F.G × Bytes × Sig))) := by
      have P : Ev lib (pair v x.w) p (sized 8) (.num p.val) 8 := ⟨_, _, rfl, ⟨rfl, sp⟩, sp⟩
      have l₁ : (code x.a.2.1).size ≤ 2 * big B := by have := x.ok.2; rw [x.ok.1] at this; change x.a.1.val.size + 1 + ((code x.a.2.1).size + (code x.a.2.2).size + 1) + 1 ≤ _ at this; omega
      have a := ev_same (p := x.a.1 = p) (rd (E := lib) (v := pair v x.w) (r := sized 8) (x := x.a.1) (.comp .fst .snd) 3 ⟨congrArg Val.fst x.ok.1, by rw [x.ok.1]; exact Honest.party_size _⟩) P
        ⟨code_inj, fun e => congrArg code e⟩
      have b := evMem (h := Short.ev_up (u := x.w) (ev_nth 4 D fun _ u => u.signed)) (h' := sized_pair P (rd (r := sized (2 * big B)) (x := x.a.2.1) (.comp .fst (.comp .snd .snd)) 5
        ⟨rfl, l₁⟩ (by rw [x.ok.1]; rfl)))
      have b' : Ev lib (pair v x.w) (¬ (p, x.a.2.1) ∈ d.signed) (sized 2) _ _ := inferInstance
      exact ((ev_and a b').bool (x := decide (x.a.1 = p ∧ (p, x.a.2.1) ∉ d.signed)) (by simp)).le (n := 4 * big B + 120) (by omega)
    have f : Ev lib v (d.passed.find? fun x => decide (x.1 = p ∧ (p, x.2.1) ∉ d.signed)) (maybe (sized (2 * big B))) _ _ := ev_find l t
    have sz : (n * 128).size ≤ 73 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_left (n * 128) (show 3 + max 3 (5 + (4 * big B + 120) + 1 + max 4 1 + 1) + 1 + (n * 128).size + 23 ≤ 4 * big B + 300 by omega)
    exact (Ev.caseOption (r' := sized (2 * big B + 2 ^ 17)) (fun x : Option (Party F.G × Bytes × Sig) => (x.map (·.2)).getD (default : Bytes × (stock F.L).Sig)) f
      (⟨_, _, run_quote lib v _, ⟨rfl, s.trans (by omega)⟩, s⟩ : Ev lib v _ _ _ 39000) fun x => rd (.comp .snd .snd) 3 ⟨congrArg Val.snd x.ok.1, by
        have := x.ok.2; rw [x.ok.1] at this ⊢; change _ + (code x.a.2).size + 1 ≤ _ at this; change (code x.a.2).size ≤ _; omega⟩).le (n := finFee w n (code o).size B) (by unfold finFee; omega)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem beyond_made : Made 6000 (Ends' F beyond) := by
  apply Exists.intro
  refine ⟨fun κ V W w n B hn e o ok d y m s' vp vd vy z ho hp _ hy ⟨t, u, mv, r, e', _, hu, hm, _⟩ => ?_, ?_⟩
  · subst e'
    let O := (code o).size; let v := pair (code o) (pair vp (pair vd (pair vy (pair t (pair u (pair mv r))))))
    have pc := pieces o; have sw : w.size ≤ w := Nat.size_le.2 w.lt_two_pow_self
    have M : Ev lib v m (memory W n) _ _ := rd (nth 6) 13 hm
    have r₁ : Ev lib v o.f.r (sized O) _ _ := rd (.comp .fst .fst) 3 ⟨rfl, by change (code o.f.r).size ≤ _; omega⟩
    have x₁ := (ev_get (ev_nth 10 M fun _ p => p.backs) r₁).as (r' := sized 2) fun _ p => ⟨p, p ▸ Small.out _⟩
    have l := sig_list o (pair vp (pair vd (pair vy (pair t (pair u (pair mv r)))))) o.f.few
    have len : Ev lib v o.f.m (upto w) _ _ := (inferInstance : Ev lib v (List.ofFn o.f.sig).length (upto w) _ _).as fun _ p => by rwa [List.length_ofFn] at p
    have x₂ := evAll (E := lib) (v := v) (f := y.1) (hn := ⟨len⟩) (h := fun i => ev_get (rd (.comp .fst (.comp (nth 3) .fst)) 11 hy.1) (ev_snd i.ok))
    have x₃ : Ev lib v (Injective o.f.sig) (sized 2) _ _ := l.nodup.test List.nodup_ofFn
    have x₄ := ev_same (p := o.f.r.pk = o.f.pk.encode) (rd (E := lib) (v := v) (r := sized O) (x := o.f.r.pk) (.comp (nth 2) (.comp .fst .fst)) 9 ⟨rfl, by
      change (code o.f.r.D).size + ((code o.f.r.kid).size + ((code o.f.r.pk).size + _ + 1) + 1) + 1 + _ + _ + _ ≤ _ at pc; change (code o.f.r.pk).size ≤ _; omega⟩)
      ((evAfter (c' := .comp (nth 1) .fst) (k := 5) (Front.pk_made.spec o.f.pk) rfl).comp (pkEncode_made.spec lib _)) ⟨code_inj, fun e => congrArg code e⟩
    have sA (A : Mat) : (code A).size ≤ 2 ^ 18 := by have := size_seed (0, A); change _ + (code A).size + 1 ≤ _ at this; omega
    have x₅ := ev_same (p := o.f.pk.rho = e.a.1) (rd (E := lib) (v := v) (r := sized 258) (x := o.f.pk.rho) (.comp .fst (.comp (nth 1) .fst)) 7 ⟨rfl, key_size _⟩)
      (rd (r := sized 258) (x := e.a.1) (.comp .fst (.comp .fst (nth 5))) 15 ⟨congrArg Val.fst hu.1, by rw [show u.fst = _ from hu.1]; exact key_size _⟩) ⟨code_inj, fun e => congrArg code e⟩
    have x₆ := ev_same (p := o.f.pk.A = e.a.2) (rd (E := lib) (v := v) (r := sized (2 ^ 18)) (x := o.f.pk.A) (.comp (nth 1) (.comp (nth 1) .fst)) 9 ⟨rfl, sA _⟩)
      (rd (r := sized (2 ^ 18)) (x := e.a.2) (.comp .snd (.comp .fst (nth 5))) 15 ⟨congrArg Val.snd hu.1, by rw [show u.fst = _ from hu.1]; exact sA _⟩) ⟨code_inj, fun e => congrArg code e⟩
    have x₇ : Ev lib v (o.f.pk.rho = e.a.1 → o.f.pk.A = e.a.2) (sized 2) _ _ := Ev.branch x₅ (fun _ => test_zero) (fun a => x₆.test ⟨fun h _ => h, fun h => h a⟩) fun a => ev_true fun h => absurd h a
    have c₁ := (ev_get (ev_nth 13 M fun _ p => p.complete) (sized_pair r₁ (rd (r := sized O) (x := o.f.msg) (.comp (nth 2) .fst) 7 ⟨rfl, by change (code o.f.msg).size ≤ _; omega⟩))).as
      (r' := sized 67) fun _ p => ⟨p, p ▸ Nilas.size_nat (k := 66) (((complete_le m _ _).trans hm.revealed.2).trans_lt hn)⟩
    have x₈ := (Range.ev_le (ev_succ c₁) (len.as fun _ => upto_sized)).test (p' := (complete m o.f.r o.f.msg).encard < o.f.m) (by
      rw [← (complete_finite m _ _).cast_ncard_eq, Nat.cast_lt]; rfl)
    apply Ev.mono (ev_and x₁ (ev_and (ev_and x₂ (ev_and x₃ (ev_and x₄ x₇))) x₈)) (fun _ => sized_le (by omega))
    have a₁ := Nat.mul_le_mul_left w (show 1 + max (1 + (11 + 1 + 2 * wd w + 2) + 1) 1 + 1 + 2 * w.size + 17 ≤ 40 + 4 * w by rw [wd_eq]; omega)
    have a₂ := Nat.mul_le_mul_left w (show w.size + 9 + w.size + 23 ≤ 32 + 2 * w by omega)
    have a₃ := Nat.mul_le_mul_left w (show 4 * (code o).size + 26 + w.size + 23 ≤ 4 * O + 49 + w by omega)
    have a₄ : wd w ≤ w + 1 := by rw [wd_eq]; omega
    have a₅ : (w + 1) ^ 2 * (2 ^ 32 + 2 ^ 8 * O) = 2 ^ 32 * (w * w) + 2 ^ 33 * w + 2 ^ 32 + 2 ^ 8 * (w * w * O) + 2 ^ 9 * (w * O) + 2 ^ 8 * O := by ring
    rw [show w * (40 + 4 * w) = 40 * w + 4 * (w * w) by ring] at a₁; rw [show w * (32 + 2 * w) = 32 * w + 2 * (w * w) by ring] at a₂
    rw [show w * (4 * O + 49 + w) = 4 * (w * O) + 49 * w + w * w by ring] at a₃
    rw [finFee, a₅]; omega
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem solved_made : Made 53000 (Ends' F solved) := by
  have s : (code fallback).size ≤ 32002 := share_size _
  have : Sized (quote (code fallback)) 32002 := ⟨(size_quote _).trans_le s⟩
  apply Exists.intro
  refine ⟨fun κ V W w n B hn e o ok d y m s' vp vd vy z ho hp _ hy ⟨t, u, mv, r, e', _, hu, hm, _⟩ => ?_, ?_⟩
  · subst e'
    let v := pair (code o) (pair vp (pair vd (pair vy (pair t (pair u (pair mv r))))))
    let k := o.f.m
    have sw : k.size ≤ k := Nat.size_le.2 k.lt_two_pow_self
    have sg := sig_list o (pair vp (pair vd (pair vy (pair t (pair u (pair mv r)))))) (le_refl k)
    have one (z : Held (sized (code o).size : Rep Sig)) : Ev lib (pair v z.w) z.a.z (vec 5) _ _ :=
      evAfter (c' := .comp .fst (.comp .snd .snd)) (k := 5) (loadFive.spec lib z.a.z) (by rw [show z.w = _ from z.ok.1]; rfl)
    have zs : Ev lib v ((List.ofFn o.f.sig).map (·.z)) (many (vec 5) k) _ _ := inferInstance
    have x₀ : Ev lib v fallback (vec 5) _ _ := (⟨_, _, run_quote lib v (code fallback), rfl, s⟩ : Ev lib v fallback asCode _ 32002).comp fun _ e => e ▸ loadFive.spec lib _
    have l : Ev lib v (candidates o.f) (many (vec 5) (k + 1 + 1)) _ _ := (x₀.two ((rd (.num 0) 1 five_zero).two zs)).as fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => e ▸ e' ▸ many.cons p (many.cons p' p'')
    apply Ev.mono ((rd (x := e.a.2) (r := mat) (.comp .snd (nth 5)) 13 hu.2).via l (solution_made.spec lib _ _ _)) (fun _ => sized_le (by omega))
    have kw : k ≤ w := o.f.few; have ko : k ≤ (code o).size := out_parts o
    have a₁ := Nat.mul_le_mul kw (show 5 + (160000 + 5 + 1) + 1 + 3 + 1 + k.size + 23 ≤ 160100 + (code o).size by omega)
    have a₂ := Nat.mul_le_mul kw (show 5 + k.size + 23 ≤ 30 + (code o).size by omega)
    have a₃ := Nat.mul_le_mul (Nat.pow_le_pow_left (show k + 1 + 1 + 1 ≤ 3 * (w + 1) by omega) 2) (show 313000200 + 2 * (k + 1 + 1) ≤ 313000204 + 2 * (code o).size by omega)
    generalize (code o).size = O at *
    have a₅ : (w + 1) ^ 2 * (2 ^ 32 + 2 ^ 8 * O) = 2 ^ 32 * (w * w) + 2 ^ 33 * w + 2 ^ 32 + 2 ^ 8 * (w * w * O) + 2 ^ 9 * (w * O) + 2 ^ 8 * O := by ring
    rw [show (3 * (w + 1)) ^ 2 * (313000204 + 2 * O) = 2817001836 * (w * w) + 5634003672 * w + 2817001836 + 18 * (w * w * O) + 36 * (w * O) + 18 * O by ring] at a₃
    rw [Nat.mul_add w, Nat.mul_comm w 160100] at a₁; rw [Nat.mul_add w, Nat.mul_comm w 30] at a₂
    rw [finFee, a₅]; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Flurry.Honest
