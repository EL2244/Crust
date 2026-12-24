import Cost.Proof.Range.FullHost
import Cost.Proof.StepPick
/-! # Requests in a session of the game with seeds -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Cost.Nilas (code_pair code_some code_of_sized sized_of_code ex_bind' ex_if ex_then ex_opt ex_pure size_fn)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open Seeds (ev_coded ev_tabled ev_loaded ev_store_nums ev_lot ev_party parties Row3 row3 weigh nums_size)
variable {F : Form} {V : View F} {E : Library} {v : Val} {γ α δ β k W m m' : ℕ} {c c' : Code} {A : Type} [Roomy F]

omit [Roomy F] in
theorem ex_cast {Q : Type} {R : Q → Type} {J : Port Q R} {p p' : Prog Q R A} {r : Rep A} (e : p = p') (h : Ex lib 0 J v p' r c m) : Ex lib 0 J v p r c m := e ▸ h
omit [Roomy F] in
theorem ite_dec {A : Type 1} {p : Prop} (d d' : Decidable p) (a b : A) : @ite _ p d a b = @ite _ p d' a b := by congr
@[irreducible] def forSeeds (n β : ℕ) : ℕ := n * (β + 83200)
@[irreducible] def forCoins (n δ β : ℕ) : ℕ := n * (δ + 2 * β + 2 ^ 30 + 9 + 1 + 100)
/-- The input of a request with the tag `j` and the field `t`. -/
abbrev given (κ : Fin F.U) (j : ℕ) (t u w : Val) : Val := pair (pair (code κ) (pair (num j) t)) (pair u w)
abbrev held : Code := .comp .snd .snd
abbrev left (V : View F) (W : ℕ) [Data A] : Rep (A × Full.State V.G) := both (sized (wide F)) (fullState W)
theorem refuse [Data A] {s : Full.State V.G} (hs : Ev E v s (fullState W) c m) : Ev E v ((none : Option A), s) (left V W) (.pair (.num 0) c) (m + 2) :=
  (ev_both (rd (r := sized (wide F)) (.num 0) 1 ⟨rfl, le_trans (show 1 ≤ _ by decide) wide_min⟩) hs).le (by omega)
theorem accept [Data A] {x : A} {s : Full.State V.G} (hx : Ev E v x asCode c m) (hs : Ev E v s (fullState W) c' m') (e : (code x).size + 3 ≤ wide F) :
    Ev E v (some x, s) (left V W) (.pair (.pair (.num 1) c) c') (m + m' + 4) :=
  (ev_both (sized_of_code (code_some hx) (show 2 + (code x).size + 1 ≤ _ by omega)) hs).le (by omega)
theorem ev_dealt' {s : Full.State V.G} {κ : Fin F.U} {i : Fin F.N} (h : Ev E v s (fullState W) c m) (h' : Ev E v (κ, i) asCode c' m') :
    Ev E v (s.1.dealt κ i) (sized 2) (ap .get (.comp (.comp .fst .fst) c) c') (m + m' + 1060) :=
  (sized_of_code (ev_get (f := fun e : Fin F.U × Fin F.N => s.1.dealt e.1 e.2) (h.comp fun _ u => rd (.comp .fst .fst) 3 u.1.1) (sized_of_code h' (Seeds.size_pair _))) (Small.out _)).le (by omega)
theorem fits {n : ℕ} {f : Fin F.N → A} [Data A] (h : ∀ i, (code (f i)).size ≤ F.Λ * 1000 + 1000) : (code f).size + 3 ≤ wide F := by
  have := size_fn h
  have e : F.N * (F.Λ * 1000 + 1000 + 1) = F.N * F.Λ * 1000 + F.N * 1001 := by ring
  have e' : wide F = F.N * F.Λ * 2 ^ 18 + F.N * 2 ^ 19 + F.Λ * 2 ^ 18 + 2 ^ 19 := by unfold wide; ring
  omega
abbrev named : Code := .pair (.comp .fst .fst) (.comp .snd (.comp .snd .fst))
variable (F)
theorem pointsMove_made (k : ℕ) (hk : k ≤ 16) : Made 5500 fun c => ∀ (V : View F) sk W γ α δ β a u s w κ (i : Fin F.N), ctx V a u → fullState W s w →
    Ex lib 0 (J V k γ α δ β) (given κ 1 (code i) u w) (Full.host a sk (.points κ i) s) (left V W (A := Option (Party V.G → (Lot V.G → Fin 17 → Fq) × (Fin k → Fq)))) c
      (F.Λ * (β + 2 ^ 29) + β + 2 ^ 29) := by
  have hk' : k ≤ 17 := by omega
  apply Exists.intro
  refine ⟨fun V sk W γ α δ β a u s w κ i hu hs => ?_, ?_⟩
  · let v := given κ 1 (code i) u w
    have S : Ev lib v s (fullState W) held 3 := rd _ _ hs
    let n₁ := forSeeds F.Λ β; have e₁ : F.Λ * (β + 83200) = n₁ := by unfold n₁ forSeeds; rfl
    have sd := ((seeds_made F).spec V k γ α δ β κ i).mono (fun _ _ => id) (Nat.add_le_add_right e₁.le 40)
    have yes := ex_bind' (k := fun σ => Full.read (X := dealing V.G F.r k) (.mask κ i) >>= fun x => pure (some (pointsOf (k := k) V σ x), s)) (sd.after (v := v) (c' := named) (k := 9) rfl) fun σ => ex_bind' (α := Line F k) (r := line F k) (k := fun x => pure (some (pointsOf V σ.a x), s))
      (((mask_made F k hk').spec V γ α δ β κ i).after (c' := .comp named .fst) (k := 11) rfl) fun x => ex_pure (accept
        (evAfter (c' := .pair (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst))))) (.pair (.comp .snd .fst) .snd)) (k := 17)
          ((points_made F k hk').spec V σ.a x.a _ _ _ hu.2.1 σ.ok x.ok) rfl) (ev_left (ev_left S _) _) (fits (n := 0) fun j => by
            have a₁ : _ ≤ F.Λ * (426 + 1) + 1 := size_fn (f := (pointsOf (k := k) V σ.a x.a j).1) fun b => Seeds.op_size _
            have a₂ : _ ≤ k * 25 + 1 := nums_size (k := k) (pointsOf (k := k) V σ.a x.a j).2
            exact (Nat.succ_le_succ (Nat.add_le_add a₁ a₂)).trans (by omega)))
    have all {d : Decidable (s.1.dealt κ i)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ (ev_dealt' S (rd (x := (κ, i)) named 9 rfl)) (fun _ => yes) fun _ => ex_pure (refuse S)
    have a₁ : n₁ + F.Λ * 290000000 ≤ F.Λ * (β + 2 ^ 29) := (Nat.add_le_add_right e₁.ge _).trans ((Nat.mul_add ..).ge.trans (Nat.mul_le_mul_left _ (by clear e₁; omega)))
    refine ex_cast ?_ (Ex.mono (all (d := Classical.propDecidable _)) (fun _ _ => id) (le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right a₁ β) (2 ^ 29))))
    · rw [Full.host]; unfold pointsOf; congr!
    · clear e₁ a₁; omega
  · exact Sized.out.trans (by decide +kernel)
theorem scoresMove_made (k : ℕ) (hk : k ≤ 16) : Made 50000 fun c => ∀ (V : View F) sk W γ α δ β a u s w κ (i : Fin F.N) φ, ctx V a u → fullState W s w →
    Ex lib 0 (J V k γ α δ β) (given κ 3 (pair (code i) (code (Seeds.rowsOf φ))) u w) (Full.host a sk (.scores κ i φ) s) (left V W (A := Option (Party V.G → Fin k → Fq))) c
      (F.Λ * (δ + 3 * β + 2 ^ 32) + β + 2 ^ 29) := by
  have hk' : k ≤ 17 := by omega
  have N := (Seeds.ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun V sk W γ α δ β a u s w κ i φ hu hs => ?_, ?_⟩
  · let v := given κ 3 (pair (code i) (code (Seeds.rowsOf φ))) u w
    let nm : Code := .pair (.comp .fst .fst) (.comp .fst (.comp .snd (.comp .snd .fst)))
    have S : Ev lib v s (fullState W) held 3 := rd _ _ hs
    have K : Ev lib v (κ, i) asCode nm 11 := rd _ _ rfl
    have K' := sized_of_code K (Seeds.size_pair _)
    have set : Ev lib v s.2 asSet (.comp .snd held) 5 := rd _ _ hs.2
    have new : Ev lib v (s.1, insert (κ, i) s.2) (fullState W) _ _ := ((rd (r := state W) (x := s.1) (.comp .fst held) 5 hs.1).two
      (set.insert (s' := insert (κ, i) s.2) K' fun _ => Set.mem_insert_iff)).as fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩
    have coins := ex_tabled (v := code (κ, i)) (J := J V k γ α δ β) Seeds.lots fun b => ((coins_made F).spec V k γ α δ β (κ, i, b)).after
      (c' := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (k := 9) rfl
    have out (σ x y z₂ z₃ z₄) (p₂ : table (line F 17) σ z₂) (p₃ : table coin x z₃) (p₄ : line F k y z₄) : Ev lib (pair (pair (pair v z₂) z₃) z₄)
        (fun l : Fin F.N => Full.poly (G := V.G) (scored φ σ x y) l) asCode _ (F.Λ * 2523000000 + 310000000) :=
      have rows := (ev_loaded (E := lib) (v := pair (pair (pair v z₂) z₃) z₄) (n := F.Λ) (f := Seeds.rowsOf φ) Seeds.lots
        (rd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl)).comp fun z hz => ev_tabled (n := F.Λ) (f := Seeds.rowsOf φ) Seeds.lots fun b =>
          ev_code (ev_get (ev_fst hz) (ev_lot (ev_snd rfl))) ((Seeds.row3_made k hk).spec lib _)
      have sc := (((rows.two ((rd (.comp .snd (.comp .fst .fst)) 5 p₂).two (ev_sf p₃))).two (ev_snd p₄)).comp fun _ ⟨_, _, e₁, ⟨z₁, _, e₂, q₁, _, _, e₃, q₂, q₃⟩, q₄⟩ => by
        subst e₁ e₂ e₃; exact (scored_made F k hk).spec V φ σ x y z₁ _ _ _ q₁ q₂ q₃ q₄)
      (sc.comp fun z hz => ev_coded (n := F.N) parties fun l => ev_poly (V := V) hk' (evAfter (c' := .snd) (k := 1) ((party_made F).spec lib l) rfl) (ev_fst hz)).le (by
        have := Nat.mul_le_mul_right (101000 + 1 + 1 + 1 + 2230000 + 240) N
        omega)
    let n₁ := forSeeds F.Λ β; have e₁ : F.Λ * (β + 83200) = n₁ := by unfold n₁ forSeeds; rfl
    let n₂ := forCoins F.Λ δ β; have e₂ : F.Λ * (δ + 2 * β + 2 ^ 30 + 9 + 1 + 100) = n₂ := by unfold n₂ forCoins; rfl
    have sd := ((seeds_made F).spec V k γ α δ β κ i).mono (fun _ _ => id) (Nat.add_le_add_right e₁.le 40)
    replace coins := coins.mono (fun _ _ => id) (Nat.add_le_add_right e₂.le 40)
    have yes := ex_bind' (k := fun σ => (each F.Λ fun b => Full.route (.coins (κ, i, b))) >>= fun x => Full.read (.mask κ i) >>= fun y =>
      pure (some fun l : Fin F.N => Full.poly (G := V.G) (scored φ σ x y) l, s.1, insert (κ, i) s.2)) (sd.after (v := v) (c' := nm) (k := 11) rfl) fun σ =>
      ex_bind' (k := fun x => Full.read (.mask κ i) >>= fun y => pure (some fun l : Fin F.N => Full.poly (G := V.G) (scored φ σ.a x y) l, s.1, insert (κ, i) s.2)) (coins.after (c' := .comp nm .fst) (k := 13) rfl) fun x =>
      ex_bind' (k := fun y => pure (some fun l : Fin F.N => Full.poly (G := V.G) (scored φ σ.a x.a y) l, s.1, insert (κ, i) s.2))
        (((mask_made F k hk').spec V γ α δ β κ i).after (c' := .comp nm (.comp .fst .fst)) (k := 15) rfl) fun y => ex_pure (accept (out _ _ _ _ _ _ σ.ok x.ok y.ok)
          (ev_left (ev_left (ev_left new _) _) _) (fits (n := 0) fun j => (nums_size _).trans (by omega)))
    have all {d : Decidable (s.1.dealt κ i ∧ (κ, i) ∉ s.2)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ (ev_and (ev_dealt' S K) (ev_not (evMem (h := set) (h' := K')))) (fun _ => yes)
      fun _ => ex_pure (refuse S)
    have a₁ : n₁ + n₂ + F.Λ * 2523000000 ≤ F.Λ * (δ + 3 * β + 2 ^ 32) := (Nat.add_le_add_right (Nat.add_le_add e₁.ge e₂.ge) _).trans
      ((Nat.add_le_add_right (Nat.mul_add ..).ge _).trans ((Nat.mul_add ..).ge.trans (Nat.mul_le_mul_left _ (by clear e₁ e₂; omega))))
    refine ex_cast ?_ (Ex.mono (all (d := Classical.propDecidable _)) (fun _ _ => id) (le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right a₁ β) (2 ^ 29))))
    · rw [Full.host]
      refine (ite_dec _ (Classical.propDecidable _) _ _).trans (congrArg (fun p => @ite _ _ (Classical.propDecidable _) p _) ?_)
      refine congrArg _ (funext fun σ => congrArg _ (funext fun x => congrArg _ (funext fun y => ?_)))
      exact congrArg (fun f => pure (some f, s.1, insert (κ, i) s.2)) (funext fun l => (scored_eq φ σ x y l).symm)
    · clear e₁ e₂ a₁; omega
  · exact Sized.out.trans (by decide +kernel)
theorem seedsMove_made : Made 14000 fun c => ∀ (V : View F) k sk W γ α δ β a u s w κ (l : Fin F.N), ctx V a u → fullState W s w →
    Ex lib 0 (J V k γ α δ β) (given κ 2 (code l) u w) (Full.host a sk (.seeds κ l) s) (left V W (A := Option (Party V.G → Lot V.G → Fin 17 → Fq))) c
      (F.N * F.Λ * (β + 2 ^ 22) + 2 ^ 39 + 2 ^ 30) := by
  have N := (Seeds.ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun V k sk W γ α δ β a u s w κ l hu hs => ?_, ?_⟩
  · let v := given κ 2 (code l) u w
    let st := pair w.fst.fst (pair w.fst.snd.fst (pair u.snd w.fst.snd.snd.snd))
    let sc : Code := .pair (.comp .fst (.comp .fst held)) (.pair (.comp .fst (.comp .snd (.comp .fst held))) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd (.comp .snd (.comp .snd (.comp .fst held))))))
    have fl : full V W s.1 st := full_of hs.1 hu.2
    have S : Ev lib v s (fullState W) held 3 := rd _ _ hs
    have S' : Ev lib v s.1 (full V W) sc 35 := rd _ _ fl
    have K : Ev lib v (κ, l) (sized 523) named 9 := rd _ _ ⟨rfl, (Seeds.size_pair _).trans (by decide)⟩
    let g (d : Deal V.G) (i : Fin F.N) (b : Fin F.Λ) : Full.Code V.G (dealing V.G F.r k) (Fin 17 → Fq) :=
      if i ∉ V.C ∧ d.Spare i b then (Full.poly · l) <$> Full.read (.seed (κ, i, b)) else pure 0
    let y (p : Val) := pair (pair (code κ) p) (pair (num 0) (pair (num 0) (pair (num 0) (pair (pair u.snd.fst (num 0)) (num 0)))))
    have lot (p : Val) (hp : table (sized (wd q)) (powers F l) p) (d : Deal V.G) (i : Fin F.N) (t : Val) (ht : asSet (List.ofFn fun n : Fin F.ny => d.kept i n) t) (b : Fin F.Λ) :
        Ex lib 0 (J V k γ α δ β) (pair (pair (pair (pair (pair (y p) (num 0)) (code d)) (code i)) t) (code b)) (g d i b) asCode _ (β + 2330000) :=
      (ex_if ((spare_step F).spec lib d (pair (y p) (num 0)) i t b hu.2.1 ht) (fun _ => Ex.mapBy (((seed_made F).spec V k γ α δ β (κ, i, b)).after
        (c' := .pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) (.pair (.comp .snd (.comp .fst .fst)) .snd)) (k := 21) rfl) fun x =>
          ev_poly (V := V) le_rfl (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))) 15 hp) (ev_snd x.ok))
        fun _ => ex_pure (ev_store_nums le_rfl (by decide) (rd (.num 0) 1 (nums_zero 17)))).mono (fun _ _ => id) (by omega)
    have row (p hp) (d : Deal V.G) (i : Fin F.N) : Ex lib 0 (J V k γ α δ β) (pair (pair (pair (y p) (num 0)) (code d)) (code i)) (each F.Λ (g d i)) asCode _ (F.Λ * (β + 2330300) + 3000000) :=
      (Ex.from ((ev_id (r := fun _ z => z = pair (pair (pair (y p) (num 0)) (code d)) (code i)) (x := ()) rfl).two (ev_keptList (evAfter (c' := .pair (.comp .snd .fst) .snd)
        ((keptTable_made F).spec lib d i) rfl)).members) fun _ ⟨_, t, e, e', ht⟩ => e ▸ e' ▸ ex_after (ex_tabled Seeds.lots (lot p hp d i t ht)) fun _ _ z =>
          ev_store (N := F.Λ) le_rfl (ev_id z)).mono (fun _ _ => id) (by
            have s : F.Λ.size ≤ 14 := Nat.size_le.2 (by have := Seeds.lots (F := F); omega)
            have := Nat.mul_le_mul_left F.Λ (show 7 * F.Λ.size + 47 ≤ 200 by omega)
            simp only [Nat.mul_add, show Nat.size 8192 = 14 by norm_num [size_log]] at *; omega)
    have all (d : Deal V.G) : Ex lib 0 (J V k γ α δ β) (pair v (code d)) (each F.N fun i => each F.Λ (g d i)) asCode _ (F.N * F.Λ * (β + 2 ^ 22) + 500000000) :=
      (Ex.from ((evAfter (v := pair v (code d)) (c' := .comp .snd (.comp .snd (.comp .fst .fst))) (k := 7) ((party_made F).spec lib l) rfl).keep (y := ())
        (r' := fun _ z => ∃ p, table (sized (wd q)) (powers F l) p ∧ z = pair (pair (y p) (num 0)) (code d)) fun p hp => ⟨_, _, (rfl : run lib (.pair (.pair (.pair
          (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) .snd) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.pair
            (.comp .fst (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst))))) (.num 0)) (.num 0)))))) (.num 0)) (.comp .snd .fst)) _ = _), ⟨p, hp, rfl⟩, (by decide : _ ≤ 60)⟩)
        fun _ ⟨p, hp, e⟩ => e ▸ ex_after (ex_tabled parties (row p hp d)) fun _ _ z => ev_store N (ev_id z)).mono (fun _ _ => id) (by
          have := Nat.mul_le_mul_left (F.N * F.Λ) (show β + 2330300 ≤ β + 2 ^ 22 by omega)
          simp only [Nat.mul_add F.N, ← Nat.mul_assoc F.N, show Nat.size 128 = 8 by decide]; omega)
    have inner (d : Deal V.G) (t : Tidy d) {e : Decidable (l ∉ V.C ∧ s.1.HoldsDeal κ l d)} : Ex lib 0 (J V k γ α δ β) (pair v (code d))
        (if l ∉ V.C ∧ s.1.HoldsDeal κ l d then (some ·, s) <$> each F.N fun i => each F.Λ (g d i) else pure (none, s)) (left V W) _ (F.N * F.Λ * (β + 2 ^ 22) + 2 ^ 39 + 510000000) :=
      (ex_if (ev_and (ev_not (evMem (h := rd (.comp .fst (.comp .snd (.comp .fst (.comp .snd .fst)))) 9 hu.2.1) (h' := ev_party (rd (.comp .snd (.comp .snd (.comp .fst .fst))) 7 rfl))))
        (evAfter (c' := .pair (.comp named .fst) (.pair .snd (.comp sc .fst))) (k := 51) ((holdsDeal_made F).spec lib W s.1 st κ l d fl t) rfl))
        (fun _ => Ex.mapBy (all d) fun z => accept (ev_snd z.ok) (ev_left (ev_left S _) _) (fits (n := 0) fun i => (size_fn fun b => Seeds.op_size _).trans (by omega)))
        fun _ => ex_pure (refuse (ev_left S _))).mono (fun _ _ => id) (by omega)
    let f (o : Option (Deal V.G)) : Full.Code V.G (dealing V.G F.r k) (Option (Party V.G → Lot V.G → Fin 17 → Fq) × Full.State V.G) := o.elim (pure (none, s)) fun d =>
      if l ∉ V.C ∧ s.1.HoldsDeal κ l d then (some ·, s) <$> each F.N fun i => each F.Λ (g d i) else pure (none, s)
    rw [show Full.host a sk (.seeds κ l) s = f (s.1.proc κ l).deal by rw [Full.host]; cases (s.1.proc κ l).deal <;> rfl]
    exact (ex_opt f ((ev_deal (ev_proc S' K)).as fun _ e => e.1 ▸ maybe_code e.2) (fun _ => ex_pure (refuse S)) fun ⟨d, z, ok⟩ _ => ok.1 ▸ inner d ok.2).mono
      (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem askMove_made : Made (2 ^ 18) fun c => ∀ (V : View F) [Data V.Γ.Sig] k sk W γ α δ β a u s w κ (l : Fin F.N) (x : Ask V.G), Range.Neat (.ask κ l x) → (code x).size ≤ W →
    ctx V a u → fullState W s w → Ex lib 0 (J V k γ α δ β) (given κ 0 (code (l, x)) u w) (Full.host a sk (.base (.ask κ l x)) s) (left V W (A := Option x.Value)) c
      (actFee F W (realFees F W (γ + 2 ^ 11) (α + 2 ^ 11) (δ + 2 * β + 2 ^ 31) 0) x) := by
  have hA := actCode F (earlyCode F) (lateCode F)
  have hR := routeCode F
  have : Sized hA.code (2 ^ 17 + 2 ^ 8) := ⟨(Exists.choose_spec hA).2⟩
  have : Sized hR.code (2 ^ 16) := ⟨(Exists.choose_spec hR).2⟩
  apply Exists.intro
  refine ⟨fun V _ k sk W γ α δ β a u s w κ l x neat hW hu hs => ?_, ?_⟩
  · let v := given κ 0 (code (l, x)) u w
    have S : Ev lib v s (fullState W) held 3 := rd _ _ hs
    have one := Ex.via (ct := .num 0) (H := ⟨_, 1, rfl, le_rfl, hR.spec V k γ α δ β (num 0)⟩) (h := Ex.via (ct := .comp .fst .snd)
      (H := ⟨_, 3, rfl, le_rfl, real_needs (W := W) (γ := γ + 2 ^ 11) (α := α + 2 ^ 11) (β := δ + 2 * β + 2 ^ 31) (σ := 0) hu⟩) (h := hA.spec W _ a u s.1 w.fst κ l x neat hW hu hs.1))
    have go := Ex.mapBy (f := fun y => (y.1, y.2, s.2)) (r' := left V W (A := Option x.Value)) (one.after (v := v)
      (c' := .pair (.pair (.comp .fst .fst) (.comp .snd (.comp .snd .fst))) (.pair (.comp .fst .snd) (.comp .fst held))) (k := 19) rfl) fun z =>
        (rd (w := pair z.w.fst (pair z.w.snd w.snd)) (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.comp .snd (.comp held .fst)))) 15 ⟨z.ok.1, z.ok.2, hs.2⟩)
    have e : Full.host (X := dealing V.G F.r k) a sk (.base (.ask κ l x)) s = if l ∈ V.C then pure (none, s) else (fun y => (y.1, y.2, s.2)) <$> ((act s.1 κ l a x).via (real a.2)).via Full.route := by
      rw [Full.host, host]; split_ifs
      · rfl
      · rw [Common.via_via (p := act s.1 κ l a x)]; exact congrArg (fun f => _ <$> ((act s.1 κ l a x).via f).via Full.route) (funext fun y => Common.via_call ..)
    have big : 2 ^ 41 ≤ actFee F W (realFees F W (γ + 2 ^ 11) (α + 2 ^ 11) (δ + 2 * β + 2 ^ 31) 0) x := by unfold actFee; omega
    rw [e]
    generalize actFee F W _ x = n at *
    exact (ex_if (m' := 5) (m'' := n - 2 ^ 18) (evMem (h := rd (.comp .fst (.comp .snd (.comp .fst .snd))) 7 hu.2.1) (h' := ev_party (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 rfl)))
      (fun _ => (ex_pure (refuse S)).mono (fun _ _ => id) (by omega)) fun _ => go.mono (fun _ _ => id) (by omega)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ask_fits {G : Setting} (x : Ask G) (W γ α δ β : ℕ) : actFee F W (realFees F W (γ + 2 ^ 11) (α + 2 ^ 11) (δ + 2 * β + 2 ^ 31) 0) x + 100 ≤
    (Range.lots F x + 2 ^ 8) * (α + δ + 2 * β + 2 ^ 32) + dealt' F x * (α + δ + 2 * β + 2 ^ 32 + 2 ^ 36) + 4 * toll (γ + 2 ^ 13) (W + 2 ^ 15) + 2 ^ 42 + 2 ^ 12 * W := by
  have N := (Seeds.ranges (F := F)).2.1
  have a₁ := Nat.mul_le_mul_left (Range.lots F x + 2 ^ 6) (show α + 2 ^ 11 + (δ + 2 * β + 2 ^ 31) + 2 ^ 29 ≤ α + δ + 2 * β + 2 ^ 32 by omega)
  have a₂ := Nat.mul_le_mul_left (dealt' F x) (show δ + 2 * β + 2 ^ 31 + F.N * 2 ^ 28 + 2 ^ 20 ≤ α + δ + 2 * β + 2 ^ 32 + 2 ^ 36 by omega)
  have a₃ : toll (γ + 2 ^ 11 + 2 ^ 11) (W + 2 ^ 15) ≤ toll (γ + 2 ^ 13) (W + 2 ^ 15) := Nat.mul_le_mul_right _ (by omega)
  change (Range.lots F x + 2 ^ 6) * (α + 2 ^ 11 + (δ + 2 * β + 2 ^ 31) + 2 ^ 29) + dealt' F x * (δ + 2 * β + 2 ^ 31 + F.N * 2 ^ 28 + 2 ^ 20) + (86 * (δ + 2 * β + 2 ^ 31) + 2 ^ 34) +
    4 * toll (γ + 2 ^ 11 + 2 ^ 11) (W + 2 ^ 15) + 2 ^ 41 + 2 ^ 12 * W + 100 ≤ _
  have a₄ : (Range.lots F x + 2 ^ 8) * (α + δ + 2 * β + 2 ^ 32) = (Range.lots F x + 2 ^ 6) * (α + δ + 2 * β + 2 ^ 32) + 192 * (α + δ + 2 * β + 2 ^ 32) := by ring
  rw [a₄]; clear a₄
  exact (show ∀ p p' r r' t t' : ℕ, p ≤ p' → r ≤ r' → t ≤ t' → p + r + (86 * (δ + 2 * β + 2 ^ 31) + 2 ^ 34) + 4 * t + 2 ^ 41 + 2 ^ 12 * W + 100 ≤
    p' + 192 * (α + δ + 2 * β + 2 ^ 32) + r' + 4 * t' + 2 ^ 42 + 2 ^ 12 * W from fun _ _ _ _ _ _ _ _ _ => by omega) _ _ _ _ _ _ a₁ a₂ a₃
omit [Roomy F] in
theorem other_fits (n W α δ β : ℕ) : n * (β + 2 ^ 29) + β + 2 ^ 29 + 100 ≤ n * (α + δ + 2 * β + 2 ^ 32 + (β + 2 ^ 33)) + β + 2 ^ 30 + 2 ^ 6 * W ∧
    n * (β + 2 ^ 22) + 2 ^ 39 + 2 ^ 30 + 100 ≤ n * (β + 2 ^ 23) + 2 ^ 40 ∧
    n * (δ + 3 * β + 2 ^ 32) + β + 2 ^ 29 + 100 ≤ n * (α + δ + 2 * β + 2 ^ 32 + (β + 2 ^ 33)) + β + 2 ^ 30 + 2 ^ 6 * W := by
  have := Nat.mul_le_mul_left n (show β + 2 ^ 29 ≤ α + δ + 2 * β + 2 ^ 32 + (β + 2 ^ 33) by omega)
  have := Nat.mul_le_mul_left n (show β + 2 ^ 22 ≤ β + 2 ^ 23 by omega)
  have := Nat.mul_le_mul_left n (show δ + 3 * β + 2 ^ 32 ≤ α + δ + 2 * β + 2 ^ 32 + (β + 2 ^ 33) by omega)
  omega
theorem fullCode : FullCode F := fun k hk => by
  let cs : List Code := [(askMove_made F).code, (pointsMove_made F k hk).code, (seedsMove_made F).code, (scoresMove_made F k hk).code]
  refine ⟨pick (.comp .fst (.comp .snd .fst)) cs 0, fun V _ sk W γ α δ β a u s w κ t neat hW hu hs => ?_, Sized.out.trans (by decide +kernel)⟩
  have fin (j : ℕ) {f c n} (e : code t = pair (num j) f) (hj : j ≤ 3) (hc : cs[j]? = some c) (H : Ex lib 0 (J V k γ α δ β) (given κ j f u w) (Full.host a sk (t.move κ) s)
      (both (sized (wide F)) (fullState W)) c n) (l : n + 100 ≤ turnFee F W γ (α + δ + 2 * β + 2 ^ 32) β t) : Ex lib 0 (J V k γ α δ β) (pair (code (κ, t)) (pair u w))
      (Full.host a sk (t.move κ) s) (both (sized (wide F)) (fullState W)) (pick (.comp .fst (.comp .snd .fst)) cs 0) (turnFee F W γ (α + δ + 2 * β + 2 ^ 32) β t) := by
    have := Nat.size_le.2 (show j < 2 ^ 2 by omega)
    have := Nat.mul_le_mul (show j + 1 ≤ 4 by omega) (show 5 + 3 * j.size + 6 ≤ 17 by omega)
    rw [show pair (code (κ, t)) (pair u w) = given κ j f u w from congrArg (fun y => pair (pair (code κ) y) (pair u w)) e]
    exact (Ex.pick (m := 5) rfl hc H).mono (fun _ _ => id) (by omega)
  rcases t with ⟨l, x⟩ | i | l | ⟨i, φ⟩
  · exact fin 0 rfl (by decide) rfl ((askMove_made F).spec V k sk W γ α δ β a u s w κ l x neat (le_trans (by change _ ≤ 1 + ((code l).size + (code x).size + 1) + 1; omega) hW) hu hs)
      (ask_fits F x W γ α δ β)
  · exact fin 1 rfl (by decide) rfl ((pointsMove_made F k hk).spec V sk W γ α δ β a u s w κ i hu hs) (other_fits F.Λ W α δ β).1
  · exact fin 2 rfl (by decide) rfl ((seedsMove_made F).spec V k sk W γ α δ β a u s w κ l hu hs) (other_fits (F.N * F.Λ) W α δ β).2.1
  · exact fin 3 rfl (by decide) rfl ((scoresMove_made F k hk).spec V sk W γ α δ β a u s w κ i φ hu hs) (other_fits F.Λ W α δ β).2.2
end Cost.Range.Lists
