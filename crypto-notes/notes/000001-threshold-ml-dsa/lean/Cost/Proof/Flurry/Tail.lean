import Cost.Proof.Flurry.Join
import Cost.Proof.Flurry.Lattice
/-! # The last steps of the two lattice solvers as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
namespace Front
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (onH bare rd ev_get ev_and ev_not ev_same ev_left ev_le ev_load ev_store)
open Cost.Nilas (ex_then ex_pure code_pair code_some size_nat code_of_sized)
variable {F : Form} {Q α β : Type} {R : Q → Type} {v w : Val} {c c' : Code} {n m b k : ℕ}

theorem checks_via (look : Bytes → Prog Q R Out) (γ : ℕ) (f : Strong.Many F.G m) : checks look f = onH look (checks (bare γ).hash f) := by
  simp only [checks, onH, verify, recompute, Common.digest, Common.via_bind, Common.via_each, Common.via_pure, Oracles.hash, Common.via_call]
theorem many_listed {r : Rep α} : ∀ {k : ℕ} {f : Fin k → α} {w}, listed r f w → many r k (List.ofFn f) w
  | 0, _, _, ⟨_, e, _⟩ => by rw [e, List.ofFn_zero, List.ofFn_zero]; exact many_nil.2 rfl
  | k + 1, f, _, ⟨g, e, h⟩ => by
    rw [e, List.ofFn_succ, List.ofFn_succ]
    exact many.cons (h 0) (many_listed ⟨_, rfl, fun i => h i.succ⟩)
theorem ev_tab {f : Fin k → α} {r : Rep α} {cn : Code} {j : ℕ} (hk : Ev lib v k (upto k) cn j) (h : ∀ i : Fin k, Ev lib (pair v (code i)) (f i) r c m) :
    Ev lib v f (table r) (upToBy cn (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))) (k * (m + 4 * k.size + 28) + j + 10) :=
  (evTable (s := fun _ => r) (hn := ⟨hk⟩) (h := fun i => i.ok.1 ▸ h i.a)).le (by rw [show m + 2 * k.size + 11 + 2 * k.size + 17 = m + 4 * k.size + 28 by omega]; omega)
theorem ev_every {p : Fin k → Prop} {cn : Code} {j : ℕ} (hk : Ev lib v k (upto k) cn j) (h : ∀ i : Fin k, Ev lib (pair v (code i)) (p i) (sized b) c m) :
    Ev lib v (∀ i, p i) (sized 2) (upToBy cn (.num 1) (.ite .snd (.comp c .fst) (.num 0))) (k * (m + 2 * k.size + 21) + j + 11) :=
  (evAll (hn := ⟨hk⟩) (h := fun i => i.ok.1 ▸ h i.a)).le (by
    rw [show 1 + max (1 + m + 1) 1 + 1 + 2 * k.size + 17 = m + 2 * k.size + 21 by omega]; omega)
theorem place_ev {i : Fin k} : Ev lib (pair v (code i)) i (sized (k.size + 1)) .snd 1 := rd .snd 1 ⟨rfl, Nat.succ_le_succ (Nat.size_le_size i.isLt.le)⟩
theorem sig_long (s : Sig) : 8 ≤ (code s).size := by
  have := (many_of_code (List.ofFn s.z) le_rfl).2
  rw [List.length_ofFn] at this
  change 8 ≤ (code s.ct).size + ((code (List.ofFn s.z)).size + (code s.h).size + 1) + 1; omega
theorem sigs_long : ∀ l : List Sig, 8 * l.length ≤ (code l).size
  | [] => Nat.zero_le _
  | s :: l => by have := sig_long s; have := sigs_long l; change 8 * (l.length + 1) ≤ (code s).size + (code l).size + 1; omega
variable {w' : ℕ} (o : Output F.G (stock F.L) w')
theorem out_parts : (code o).size = (code o.f.r).size + ((code o.f.pk).size + ((code o.f.msg).size + ((code (List.ofFn o.f.sig)).size +
    (code (o.V, (o.vouches : _ → Sig))).size + 1) + 1) + 1) + 1 ∧ 8 * o.f.m ≤ (code (List.ofFn o.f.sig)).size :=
  ⟨rfl, by simpa using sigs_long (List.ofFn o.f.sig)⟩
variable (F) in
/-- The number of signatures in an output. -/
theorem count_made : Made 60 fun c => ∀ (w' : ℕ) (o : Output F.G (stock F.L) w'), Ev lib (code o) o.f.m (upto o.f.m) c (o.f.m * (2 * o.f.m.size + 32) + 24) := by
  apply Exists.intro
  refine ⟨fun w' o => ?_, ?_⟩
  · have ls := rd (E := lib) (v := code o) (r := many any o.f.m) (x := List.ofFn o.f.sig) (nth 3) 7 ((many_code fun _ _ => trivial).le (by simp))
    exact ((inferInstance : Ev lib (code o) (List.ofFn o.f.sig).length (upto o.f.m) _ _).as fun _ u => by simpa using u).le (by
      rw [show o.f.m.size + 9 + o.f.m.size + 23 = 2 * o.f.m.size + 32 by omega]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
/-- On (the output, the readings, the table of `H`). -/
theorem found_made : Made 6000 fun c => ∀ (w' : ℕ) (o : Output F.G (stock F.L) w') x K n u v, table seenRead x u → Tabled n K v →
    Ev lib (pair (code o) (pair u v)) (found o.f x K) (sized 50000) c (o.f.m * (4000000 + 30 * o.f.m.size) + 1000000) := by
  apply Exists.intro
  refine ⟨fun w' o x K n u v hx hK => ?_, ?_⟩
  · obtain ⟨tbl, t₀, t₁, rest, T, rfl, h1, h2, -⟩ := hK
    let y := pair (code o) (pair u (pair (pair tbl t₀) (pair t₁ rest)))
    let B := (code o).size
    have sg (i) : (code (o.f.sig i)).size ≤ B := (part_le (l := List.ofFn o.f.sig) (List.mem_ofFn.2 ⟨i, rfl⟩)).trans (by have := (out_parts o).1; omega)
    let g (i : Fin o.f.m) : Read × Vec 5 Fq := (x i, (o.f.sig i).z)
    let P (a : Read × Vec 5 Fq) : Bool := decide (K.set (a.1.1 ++ w1Encode a.1.2.1) = none)
    have one : Ev lib y (found o.f x K) (sized 50000) _ _ := (evAfter ((count_made F).spec w' o) (c' := .fst) rfl).keep fun j pj =>
      have cnt {z c k} (e : run lib c z = pure (j, k)) : Ev lib z o.f.m (upto o.f.m) c k := ⟨_, _, e, pj, le_rfl⟩
      ((rd (E := lib) (v := pair y j) (.comp (nth 3) (.comp .fst .fst)) 11 (r := listed fun s w => w = code s ∧ (code s).size ≤ B) (x := o.f.sig)
        ⟨_, code_listed _, fun i => ⟨rfl, sg i⟩⟩).load (hn := ⟨cnt (c := .snd) rfl⟩) fun z => z.ok.1 ▸ sig_made.spec z.a B z.ok.2).keep fun s ps =>
      have l : Ev lib (pair (pair y j) s) (List.ofFn g) (many (both seenRead (vec 5)) o.f.m) _ _ := ((ev_tab (cnt (c := .comp .snd .fst) rfl) fun i =>
        Short.ev_both (ev_get (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 hx) place_ev)
          ((ev_get (rd (.comp .snd .fst) 3 ps) place_ev).comp (r' := vec 5) (e' := (o.f.sig i).z) fun _ q => rd (.comp .fst .snd) 3 q.2.1)).unload
          (hn := ⟨cnt (c := .comp .snd .fst) rfl⟩)).as fun _ => many_listed
      have t (z : Held (both seenRead (vec 5))) : Ev lib (pair (pair (pair y j) s) z.w) (P z.a) (sized 2) _ _ :=
        have a := rd (E := lib) (v := pair (pair (pair y j) s) z.w) (.comp .fst (.comp .fst .snd)) 5 z.ok.1.1
        have a' := evAfter (v := pair (pair (pair y j) s) z.w) (c' := .comp .fst (.comp .snd (.comp .fst .snd))) (w1Encode_made.spec lib _ _ z.ok.1.2.1) rfl
        have key : Ev lib (pair (pair (pair y j) s) z.w) (z.a.1.1 ++ w1Encode z.a.1.2.1) (sized _) _ _ := inferInstance
        ((ev_get (f := fun y => (T.lookup y).map Prod.fst) (rd (r := table (maybe out256)) (w := tbl) (.comp .fst (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 h1.1) key).branch
          (p := ¬ K.set (z.a.1.1 ++ w1Encode z.a.1.2.1) = none) (e := P z.a) (r := sized 2)
          (fun _ q => by rw [h2]; generalize (T.lookup _).map _ = e at *; cases e; exacts [⟨fun _ => not_not.2 rfl, fun _ => q⟩, ⟨fun e => absurd e (pos_of q.1), fun e => absurd nofun e⟩])
          (fun e => rd (w := num 0) (.num 0) 1 ⟨by simp [P, e, code], by decide⟩) fun e => rd (w := num 1) (.num 1) 2 ⟨by simp [P, not_not.1 e, code], le_rfl⟩)
      (ev_case (fun e : Option (Read × Vec 5 Fq) => (e.map fun a => ((a.1.1, a.1.2.1, a.2) : World.Target)).getD ([], 0, 0))
        (inferInstance : Ev lib _ ((List.ofFn g).find? P) (maybe _) _ _) ((Short.blank_made.spec lib _).as fun _ q => q.1) fun z =>
          evAfter (solution_made.spec lib z.a.1 z.a.2 _ _ z.ok.2 z.ok.1) (c' := .pair (.comp .snd .snd) (.comp .fst .snd)) rfl).as fun _ q => by
        rwa [found, show (List.ofFn fun i => ((x i).1, (x i).2.1, (o.f.sig i).z)) = (List.ofFn g).map fun a => (a.1.1, a.1.2.1, a.2) by rw [List.map_ofFn]; rfl, List.find?_map]
    refine one.le ?_
    clear one sg; generalize o.f.m.size = s; generalize o.f.m = k
    norm_num [wd_eq, size_log]; nlinarith [Nat.zero_le (k * s), Nat.zero_le k]
  · exact Sized.out.trans (by decide +kernel)
def good (a : Rho × Mat) (f : Strong.Many F.G w') (y : (Fin f.m → Prop) × (Fin f.m → Read)) : Prop :=
  (∀ i, y.1 i) ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = a.1 → f.pk.A = a.2 ∧ Injective fun i => (y.2 i).2.1)
def handed' (a : Rho × Mat) (f : Strong.Many F.G w') (y : (Fin f.m → Prop) × (Fin f.m → Read)) : Strong.Many F.G 1 :=
  ⟨f.r, f.pk, f.msg, 1, le_rfl, fun _ => ⟨.replicate (if good a f y then f.m else 0) 0, 0, fun _ => false⟩⟩
theorem count_eq (a : Rho × Mat) (f : Strong.Many F.G w') (y : (Fin f.m → Prop) × (Fin f.m → Read)) :
    (if (∀ i, y.1 i) ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = a.1 → f.pk.A = a.2 ∧ Injective fun i => (y.2 i).2.1) then f.m else 0) = if good a f y then f.m else 0 := by unfold good; congr
def handedOut (a : Rho × Mat) (y : (Fin o.f.m → Prop) × (Fin o.f.m → Read)) : Output F.G (stock F.L) 1 := ⟨handed' a o.f y, o.V, o.vouches⟩
variable (F) in
/-- On (the output, the world, the tests): the number of bytes that is handed in, and the code of what is handed in. -/
theorem handed_made : Made 9000 fun c => ∀ (w' : ℕ) (o : Output F.G (stock F.L) w') a y u z, world a u → both (table (sized 2)) (table seenRead) y z →
    Ev lib (pair (code o) (pair u z)) (if good a o.f y then o.f.m else 0, handedOut o a y) (both (upto o.f.m) fun x t => t = code x ∧ t.size ≤ (code o).size + 40000) c
      (o.f.m * (o.f.m * (30000 + 10 * o.f.m.size) + 300000 + 20 * o.f.m.size) + 2 * (code o).size + 10000000) := by
  apply Exists.intro
  refine ⟨fun w' o a y u z hu hz => ?_, ?_⟩
  · let v := pair (code o) (pair u z)
    have e := out_parts o
    have one : Ev lib v (if good a o.f y then o.f.m else 0, handedOut o a y) (both (upto o.f.m) fun x t => t = code x ∧ t.size ≤ (code o).size + 40000) _ _ :=
      (evAfter ((count_made F).spec w' o) (c' := .fst) rfl).keep fun j pj =>
      have cnt {z c k} (e : run lib c z = pure (j, k)) : Ev lib z o.f.m (upto o.f.m) c k := ⟨_, _, e, pj, le_rfl⟩
      (ev_tab (f := fun i => (y.2 i).2.1) (r := sized 10753) (cnt (z := pair v j) (c := .snd) rfl) fun i =>
        ((ev_get (rd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 hz.2) place_ev).comp (r' := table (sized (wd 16))) (e' := (y.2 i).2.1)
          fun _ q => rd (.comp .fst .snd) 3 q.2.1).comp fun _ q => ((ev_id q).store (N := 6 * 256)).as fun _ x => ⟨x, x ▸ (Cost.Small.out _).trans (by decide +kernel)⟩).keep fun hs ph =>
      let v' := pair (pair v j) hs
      have g₁ : Ev lib v' (∀ i, y.1 i) (sized 2) _ _ := ev_every (cnt (c := .comp .snd .fst) rfl) fun i =>
        ev_get (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 hz.1) place_ev
      have g₂ : Ev lib v' (o.f.r.pk = o.f.pk.encode) (sized 2) _ _ := ev_same (rd (r := sized (code o).size) (x := o.f.r.pk) (.comp (nth 2) (.comp .fst (.comp .fst (.comp .fst .fst)))) 13
          ⟨rfl, by have : (code o.f.r).size = (code o.f.r.D).size + ((code o.f.r.kid).size + ((code o.f.r.pk).size + (code o.f.r.terms).size + 1) + 1) + 1 := rfl
                   change (code o.f.r.pk).size ≤ _; omega⟩)
        ((evAfter (pk_made.spec o.f.pk) (c' := .comp (nth 1) (.comp .fst (.comp .fst .fst))) rfl).comp (pkEncode_made.spec lib _)) ⟨code_inj, congrArg _⟩
      have g₃ : Ev lib v' (o.f.pk.rho = a.1) (sized 2) _ _ := ev_same (rd (r := sized 258) (x := o.f.pk.rho) (.comp .fst (.comp (nth 1) (.comp .fst (.comp .fst .fst)))) 11 ⟨rfl, Cost.Small.out _⟩)
        (rd (r := sized 258) (x := a.1) (w := u.fst.fst) (.comp .fst (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst))))) 11 (by rw [hu.1]; exact ⟨rfl, Cost.Small.out a.1⟩)) ⟨code_inj, congrArg _⟩
      have g₄ : Ev lib v' (o.f.pk.A = a.2) (sized 2) _ _ := ev_same (rd (r := sized 200000) (x := o.f.pk.A) (.comp (nth 1) (.comp (nth 1) (.comp .fst (.comp .fst .fst)))) 13
          ⟨rfl, (Cost.Small.out o.f.pk.A).trans (by decide +kernel)⟩)
        (rd (r := sized 200000) (x := a.2) (w := u.fst.snd) (.comp .snd (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst))))) 11
          (by rw [hu.1]; exact ⟨rfl, (Cost.Small.out a.2).trans (by decide +kernel)⟩)) ⟨code_inj, congrArg _⟩
      have g₅ : Ev lib v' (Injective fun i => (y.2 i).2.1) (sized 2) _ _ := (ev_every (cnt (c := .comp .snd .fst) rfl) fun i => ev_every (cnt (c := .comp .snd (.comp .fst .fst)) rfl) fun i' =>
        ev_imp (ev_same (ev_get (rd (.comp .snd (.comp .fst .fst)) 5 ph) (ev_left place_ev _)) (ev_get (rd (.comp .snd (.comp .fst .fst)) 5 ph) place_ev) ⟨code_inj, congrArg _⟩) fun _ =>
          ev_same (ev_left place_ev _) place_ev (p := i = i') ⟨code_inj, congrArg _⟩).test ⟨fun x i i' => x i i', fun x i i' b => x b⟩
      (ev_ite (r := upto o.f.m) (ev_and g₁ (ev_and g₂ (ev_imp g₃ fun _ => ev_and g₄ g₅)) : Ev lib v' (good a o.f y) _ _ _) (fun _ => cnt (c := .comp .snd .fst) rfl)
        fun _ => rd (.num 0) 1 ⟨rfl, Nat.zero_le _⟩).keep fun kk pk =>
      have k₀ : Ev lib (pair v' kk) (if good a o.f y then o.f.m else 0) (upto o.f.m) .snd 1 := ev_snd pk
      have bytes : Ev lib (pair v' kk) (List.replicate (if good a o.f y then o.f.m else 0) 0 : Bytes) (sized (8 * o.f.m + 2)) _ _ := inferInstance
      have zs : Ev lib (pair v' kk) (0 : Vec 5 Fq) asCode _ _ := (rd (r := table (sized 1)) (w := num 0) (.num 0) 1 fun _ => by rw [get_zero]; exact ⟨rfl, le_rfl⟩).store (N := 5 * 256)
      have hs' : Ev lib (pair v' kk) (fun _ => false : Vec 6 Bool) asCode _ _ :=
        (rd (r := table (sized 1)) (w := num 0) (.num 0) 1 fun _ => by rw [get_zero]; exact ⟨rfl, le_rfl⟩).store (N := 6 * 256)
      Short.ev_both k₀ (((rd (r := fun (_ : Unit) t => t = code o) (x := ()) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl).two (bytes.two (zs.two hs'))).comp
        fun _ ⟨_, _, x, x₁, p, _, x₂, x₃, _, _, x₄, x₅, x₆⟩ => by
          subst x x₁ x₂ x₄ x₅ x₆
          refine rd (.pair (.comp (nth 0) .fst) (.pair (.comp (nth 1) .fst) (.pair (.comp (nth 2) .fst) (.pair (.pair .snd (.num 0)) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))) 31
            (w := pair (code o.f.r) (pair (code o.f.pk) (pair (code o.f.msg) (pair (pair (pair p (pair (code (0 : Vec 5 Fq)) (code (fun _ => false : Vec 6 Bool)))) (num 0))
              (code (o.V, (o.vouches : _ → Sig))))))) ⟨by rw [x₃.1]; rfl, ?_⟩
          have a : (code (0 : Vec 5 Fq)).size ≤ 32001 := (Cost.Small.out _).trans (by decide +kernel)
          have b : (code (fun _ => false : Vec 6 Bool)).size ≤ 5000 := (Cost.Small.out _).trans (by decide +kernel)
          have := x₃.2
          simp only [Val.size, Nat.size_zero]; omega)
    refine one.le ?_
    have few : 8 * o.f.m ≤ (code o).size := by omega
    have s₀ : o.f.m.size ≤ o.f.m := Nat.size_le.2 o.f.m.lt_two_pow_self
    clear one e; simp only [wd_eq o.f.m]; generalize o.f.m.size = s at *; generalize (code o).size = B at *; generalize o.f.m = k at *
    conv_lhs => norm_num [wd_eq, size_log]
    ring_nf; omega
  · exact Sized.out.trans (by decide +kernel)
theorem complete_count {G : Setting} (m : Mem G) (r msg) : (complete m r msg).Finite ∧ (complete m r msg).ncard ≤ m.revealed.length := by
  have s : complete m r msg ⊆ ↑(m.revealed.map (·.2.2.2)).toFinset := fun ct ⟨_, ⟨i, hi⟩, h⟩ => by simpa using ⟨i, r, msg, h i hi⟩
  exact ⟨(Finset.finite_toSet _).subset s, (Set.ncard_le_ncard s).trans (by rw [Set.ncard_coe_finset]; exact (List.toFinset_card_le _).trans (by simp))⟩
theorem read_le (g B j : ℕ) (h : j ≤ 40000) : readFee (toll (148 * g + 2 ^ 17)) (B + j) ≤ 2 ^ 31 + 2 ^ 28 + 2000 * B + 2700 * toll g (B + 2 ^ 16) ∧
    readFee (toll (price g)) B ≤ 2 ^ 31 + 2 ^ 27 + 2000 * B + 64 * toll g (B + 2 ^ 16) := by
  have a := Range.toll_times 148 (2 ^ 17) g (B + j + 2 ^ 15); have b := Range.toll_times 4 (2 ^ 17) g (B + 2 ^ 15)
  have c : 8 * toll g (B + j + 2 ^ 15) ≤ 9 * toll g (B + 2 ^ 16) := by
    unfold toll; rw [Nat.mul_left_comm, Nat.mul_left_comm 9]; exact Nat.mul_le_mul_left _ (by omega)
  have d := toll_mono g (show B + 2 ^ 15 ≤ B + 2 ^ 16 by omega)
  unfold readFee price
  generalize toll (148 * g + 2 ^ 17) (B + j + 2 ^ 15) = x at *; generalize toll (4 * g + 2 ^ 17) (B + 2 ^ 15) = x' at *
  generalize toll g (B + j + 2 ^ 15) = y at *; generalize toll g (B + 2 ^ 15) = y' at *; generalize toll g (B + 2 ^ 16) = z at *
  omega
theorem tailCode (F : Form) [hF : Fine F] : TailCode F := fun k good plant τ hτ => by
  obtain ⟨ch, hch, sch⟩ := checksCode F k
  have : Sized ch _ := ⟨sch⟩; have : Sized good good.size := ⟨le_rfl⟩; have : Sized plant plant.size := ⟨le_rfl⟩
  have : Sized (plainChecks F).code (2 ^ 16) := ⟨(plainChecks F).choose_spec.2⟩
  have τ' : τ < 2 ^ 64 := hτ.trans_le hF.out.2.2.2.1
  have : Sized (.num τ) 65 := Range.sized_num' τ'
  refine ⟨.comp (.comp (found_made F).code (.pair (.comp .fst .fst) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd)))) (.pair .id (.comp ch (.pair .fst (.comp .fst .snd)))),
    .comp (.comp (.comp (.ite (.ite (.comp good (.comp .snd .snd)) (.ite (ap .get (.comp (nth 10) (.comp (nth 3) (.comp .fst (.comp .fst .fst)))) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))
        (.ite (.ite (ap .sub (.comp .fst (.comp .snd .fst)) (ap .get (.comp (nth 13) (.comp (nth 3) (.comp .fst (.comp .fst .fst))))
          (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.comp (nth 2) (.comp .fst (.comp .fst (.comp .fst .fst))))))) (.num 0) (.num 1)) (.num 0) (.num 1)) (.num 0)) (.num 0))
        (ap .eq (.comp plant (.pair (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (.comp .snd .snd))) (.pair (.num 1) (.num τ))) (.num 0))
      (.pair .id (.comp ch (.pair (.comp .snd .snd) (.comp (nth 1) (.comp .fst .fst))))))
      (.pair .id (.comp (handed_made F).code (.pair (.comp .fst .fst) (.pair (.comp (nth 2) .fst) .snd)))))
      (.pair .id (.comp (overLook (plainChecks F).code tableH) (.pair .fst (.comp .fst .snd)))),
    Sized.out.trans (by norm_num [wd_eq, size_log]; omega), Sized.out.trans (by norm_num [wd_eq, size_log]; omega),
    fun σ d kept S g W φ φ' P hh hS B w n a r o s z hn ⟨v, u, mv, rv, e, h₁, h₂, h₃, _⟩ => ?_⟩
  subst e
  have few := o.f.few; have parts := out_parts o
  have ms : o.f.m.size ≤ (code o).size := (Nat.size_le.2 o.f.m.lt_two_pow_self).trans (by omega)
  obtain ⟨r₀, r₁⟩ := read_le g (code o).size 0 (by decide); obtain ⟨r₂, -⟩ := read_le g (code o).size 40000 le_rfl
  have sq : o.f.m + 1 ≤ (w + 1) ^ 2 ∧ o.f.m * o.f.m ≤ (w + 1) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨(Ex.mapBy ((hch _ _ _ _ d S W _ φ φ' P _ (hash_over g) n s.1 s.2 v w o h₁).after (k := 5) rfl) fun y =>
    evAfter ((found_made F).spec w o y.a.1.2 (kept y.a.2) n _ _ y.ok.1.2 (hS _ _ _ _ y.ok.2).1) (k := 13) rfl).mono (fun _ _ => id) ?_, ?_⟩
  · rw [Nat.add_zero] at r₀
    have a₁ := Nat.mul_le_mul sq.1 r₀
    have a₂ := Nat.mul_le_mul ((Nat.le_succ _).trans sq.1) (show 4000000 + 30 * o.f.m.size ≤ 4000000 + 30 * (code o).size by omega)
    have a₃ : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    clear r₀ r₁ r₂ sq ms parts
    generalize readFee (toll (148 * g + 2 ^ 17)) (code o).size = f at *; generalize toll g ((code o).size + 2 ^ 16) = t at *
    generalize (code o).size = B at *; generalize (w + 1) ^ 2 = Y at *; generalize (o.f.m + 1) * f = A₁ at *; generalize o.f.m * (4000000 + 30 * o.f.m.size) = A₂ at *
    rw [show 2 ^ 33 - 2 ^ 22 = 8585740288 by norm_num]
    nlinarith [Nat.zero_le (Y * B), Nat.zero_le (Y * t)]
  let x := pair (code o) (pair v (pair u (pair mv rv)))
  have look : Ex lib 0 (wire (Plain F.G) g (long g)) x (checks (d.h · s.2) o.f) (both (table (sized 2)) (table seenRead)) _ _ := (checks_via (d.h · s.2) (price g) o.f).symm ▸
    (ex_look (by unfold price; omega) (fun y => (hh y s.2).symm ▸ (table_look (hS _ _ _ _ h₁).1 y).mono (fun _ _ => id) (by omega)) ((plainChecks F).spec (price g) w o)).after
      (c' := .pair .fst (.comp .fst .snd)) (k := 5) rfl
  have all : Ex lib 0 (wire (Plain F.G) g (long g)) x (checks (d.h · s.2) o.f >>= fun y => (fun r => ((kept r.2).Good ∧ s.1.Backs o.f.r ∧ (complete s.1 o.f.r o.f.msg).ncard <
      (if Front.good a o.f y then o.f.m else 0)) ∧ ((kept r.2).plant o.f.r.kid).map (·.1) = some τ) <$> checks d.callH (handed' a o.f y) s.2) (sized 2) _ _ := ex_then look fun y => Ex.once (fun q : ℕ × Output F.G (stock F.L) 1 => (fun r => ((kept r.2).Good ∧ s.1.Backs o.f.r ∧ (complete s.1 o.f.r o.f.msg).ncard < q.1) ∧
        ((kept r.2).plant o.f.r.kid).map (·.1) = some τ) <$> checks d.callH (handed' a o.f y.a) s.2)
      ((evAfter ((handed_made F).spec w o a y.a u y.w h₂ y.ok) (v := pair x y.w) (c' := .pair (.comp .fst .fst) (.pair (.comp (nth 2) .fst) .snd)) (k := 13) rfl).as
        (r' := fun q t => upto o.f.m q.1 t.fst ∧ t.snd = code (handedOut o a y.a) ∧ t.snd.size ≤ (code o).size + 40000) fun _ q => ⟨q.1, q.2⟩) fun q =>
    Ex.mapBy (((hch _ _ _ _ d S W _ φ φ' P _ (hash_over g) n s.1 s.2 v 1 (handedOut o a y.a) h₁).mono (n' := 2 * readFee (toll (148 * g + 2 ^ 17)) ((code o).size + 40000) + 1) (fun _ _ => id) (by
        have l : (code (handedOut o a y.a)).size ≤ (code o).size + 40000 := q.ok.2.1 ▸ q.ok.2.2
        have := toll_mono (148 * g + 2 ^ 17) (Nat.add_le_add_right l (2 ^ 15))
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _) (Nat.mul_le_mul_left _ l))) 1)).after
      (v := pair (pair x y.w) q.w) (c' := .pair (.comp .snd .snd) (.comp (nth 1) (.comp .fst .fst))) (k := 11) (congrArg (fun a => (pure (pair a v, 11) : Cost.Run _)) q.ok.2.1 :)) fun t =>
      let x' := pair (pair (pair x y.w) q.w) t.w
      have r' : Ev lib x' o.f.r (sized (code o).size) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 := rd _ 9 ⟨rfl, by change (code o.f.r).size ≤ _; omega⟩
      have mem : Ev lib x' s.1 (memory B n) (.comp (nth 3) (.comp .fst (.comp .fst .fst))) 13 := rd _ 13 h₃
      ev_and (ev_and (evAfter (hS _ _ _ _ t.ok.2).2.1 (c' := .comp .snd .snd) rfl) (ev_and (b := 2) ((ev_get (ev_nth 10 mem fun _ h => h.backs) r').as fun _ e => ⟨e, e ▸ Cost.Small.out _⟩)
        ((ev_not (ev_le ((rd (.comp .fst (.comp .snd .fst)) 5 q.ok.1).as (r' := sized ((code o).size + 1)) fun _ e => ⟨e.1, e.1 ▸ Nat.succ_le_succ ((Nat.size_le_size e.2).trans ms)⟩)
          ((ev_get (ev_nth 13 mem fun _ h => h.complete) ((code_pair (code_of_sized r') (rd (r := asCode) (x := o.f.msg) (.comp (nth 2) (.comp .fst (.comp .fst (.comp .fst .fst)))) 13 rfl)).as
            (r' := sized (code o).size) fun _ e => ⟨e, by rw [show _ = _ from e]; change (code o.f.r).size + (code o.f.msg).size + 1 ≤ _; omega⟩)).as (r' := sized 67) fun _ e =>
            ⟨e, e ▸ size_nat (k := 66) (((complete_count s.1 _ _).2.trans (h₃.revealed.2.trans hn)).trans_lt (by decide))⟩))).test not_le)))
        (ev_same (evAfter ((hS _ _ _ _ t.ok.2).2.2 o.f.r.kid) (c' := .pair (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (.comp .snd .snd)) rfl)
          ((Range.ev_num τ 64 τ').tag 1 (y := some τ) (r' := sized 68) fun _ e => ⟨congrArg _ e.1, size_tag le_rfl e.2⟩) ⟨code_inj, congrArg _⟩)
  have e : keyTail d kept τ a o s = checks (d.h · s.2) o.f >>= fun y => (fun r => ((kept r.2).Good ∧ s.1.Backs o.f.r ∧ (complete s.1 o.f.r o.f.msg).ncard <
      (if Front.good a o.f y then o.f.m else 0)) ∧ ((kept r.2).plant o.f.r.kid).map (·.1) = some τ) <$> checks d.callH (handed' a o.f y) s.2 := by
    refine congrArg _ (funext fun y => ?_)
    simp only [handed, handed', count_eq]
    congr 1
    · funext r
      rw [← (complete_count s.1 _ _).1.cast_ncard_eq, Nat.cast_lt]
      exact congrArg (fun j => (_ ∧ _ ∧ _ < j) ∧ _) List.length_replicate
    · rw [count_eq]
  rw [e]
  refine all.mono (fun _ _ => sized_le (by decide)) ?_
  have a₁ := Nat.mul_le_mul sq.1 r₁
  have a₂ : o.f.m * (o.f.m * (30000 + 10 * o.f.m.size) + 300000 + 20 * o.f.m.size) ≤ (w + 1) ^ 2 * (330000 + 30 * (code o).size) := by
    have := Nat.mul_le_mul sq.2 (show 30000 + 10 * o.f.m.size ≤ 30000 + 10 * (code o).size by omega)
    have := Nat.mul_le_mul ((Nat.le_succ _).trans sq.1) (show 300000 + 20 * o.f.m.size ≤ 300000 + 20 * (code o).size by omega)
    nlinarith
  have a₃ : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  clear all look e r₀ r₁ sq ms parts
  generalize readFee (toll (148 * g + 2 ^ 17)) ((code o).size + 40000) = f' at *; generalize readFee (toll (price g)) (code o).size = f at *
  generalize toll g ((code o).size + 2 ^ 16) = t at *; generalize (code o).size = B at *; generalize (w + 1) ^ 2 = Y at *; generalize (o.f.m + 1) * f = A₁ at *
  generalize o.f.m * (o.f.m * (30000 + 10 * o.f.m.size) + 300000 + 20 * o.f.m.size) = A₂ at *
  rw [Nat.size_one, show 2 ^ 33 - 2 ^ 22 = 8585740288 by norm_num]
  nlinarith [Nat.mul_le_mul_right B a₃, Nat.mul_le_mul_right t a₃]
end Front
export Front (tailCode)
end Cost.Flurry
