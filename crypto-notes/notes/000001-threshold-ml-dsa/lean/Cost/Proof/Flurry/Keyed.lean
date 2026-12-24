import Cost.Proof.Flurry.Queries
import Cost.Proof.Flurry.Looks
/-! # The lasting keys: drawing them, and the steps that use them -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (onH bare onH_hash signCode signFee)
open Cost.Nilas (ex_then)
variable {F : Form} {Q : Type} {R : Q → Type} {J : Port Q R} {γ t W : ℕ} {w : Val}

abbrev Ring (F : Form) := (Party F.G → (stock F.L).PK × (stock F.L).SK) × (Party F.G → Bytes × Bytes)
def kemPair : Rep (Bytes × Bytes) := fun y w => w = code y ∧ Small y.1 ∧ Small y.2
abbrev ring : Rep (Ring F) := both (table keyPair) (table kemPair)
def Ring.use (k : Ring F) : (x : Ext F.G F.kit.kem) → P (x.Ans (stock F.L)) := keyed (fun i => (k.1 i).2) fun i => (k.2 i).2
/-- On (the code of a step, a state from which `rc` reads the keys and on which `lc` reads `H`). -/
def useCode (F : Form) (sign rc lc : Code) : Code :=
  .ite (.comp .fst .fst) (.ite (ap .sub (.comp .fst .fst) (.num 1))
      (.comp (overLook F.kit.dec lc) (.pair (.pair (.comp .snd (ap .get (.comp .snd (.comp rc .snd)) (.comp .fst (.comp .snd .fst)))) (.comp .snd (.comp .snd .fst))) .snd))
      (.comp (overLook F.kit.enc lc) (.pair (.comp .snd (.comp .snd (.comp .snd .fst))) .snd)))
    (.comp (overLook sign lc) (.pair (.pair (.comp .snd (ap .get (.comp .fst (.comp rc .snd)) (.comp .fst (.comp .snd .fst)))) (.comp .snd (.comp .snd .fst))) .snd))
theorem size_useCode (sign rc lc : Code) : (useCode F sign rc lc).size ≤ sign.size + F.kit.enc.size + F.kit.dec.size + 3 * lc.size + 2 * rc.size + 150 := by
  simp only [useCode, Code.size, Nat.size_one]; omega
/-- On (the code of a step, a state): the step by `use`, and for the KEM the call of `G` by `gc`, which runs on (its input, the state). -/
def hashedCode (use gc : Code) : Code :=
  let ask (s : Code) : Code := .comp gc (.pair (.pair (.num 5) (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) s)) (.comp .snd .fst))
  .comp (.ite (.comp .fst (.comp .fst .fst)) (.ite (ap .sub (.comp .fst (.comp .fst .fst)) (.num 1)) (ask .snd)
      (.comp (.pair (.comp .fst (.comp .snd .fst)) .snd) (.pair .id (ask (.comp .snd .snd))))) .snd)
    (.pair .id (.comp use (.ite (.comp .fst .fst) (.pair (.comp .snd (.comp .snd .fst)) .snd) .id)))
theorem size_hashedCode (use gc : Code) : (hashedCode use gc).size ≤ use.size + 2 * gc.size + 120 := by
  simp only [hashedCode, Code.size, Nat.size_one, show Nat.size 5 = 3 by decide]; omega
theorem hashed_via {Q' : Type} {R' : Q' → Type} (ρ : (x : Q) → Prog Q' R' (R x)) (g : PairKey → Bytes → Party F.G → Party F.G → Prog Q R PairKey) :
    ∀ (x : Ext F.G F.kit.kem) (r : x.Ans (stock F.L)), (x.hashed g r).via ρ = x.hashed (fun s h i j => (g s h i j).via ρ) r
  | .sign .., _ => rfl | .encaps .., _ => Common.via_map .. | .decaps .., _ => rfl
theorem hashed_sign {use gc : Code} {n : ℕ} {i : Party F.G} {m : Bytes} {p : Prog Q R (Option Sig)} {r} (g) (h : Ex lib 0 J (pair (code (.sign i m : Ext F.G F.kit.kem)) w) p r use n) :
    Ex lib 0 J (pair (code (.sign i m : Ext F.G F.kit.kem)) w) (p >>= (Ext.sign (K := F.kit.kem) i m).hashed (I := stock F.L) g) r (hashedCode use gc) (n + 20) :=
  (ex_then (h.after (k := 3 + 1 + 1) (run_else rfl rfl)) fun z => ex_zero (k := 5) rfl (Nilas.ex_pure (ev_snd z.ok))).mono (fun _ _ => id) (by omega)
section
variable [hF : Fine F] {use gc : Code} {n m : ℕ} {g : (x : GIn F.G) → Prog Q R x.Ans} (hg : ∀ y : GIn F.G, (code y).size ≤ 1000 → Ex lib 0 J (pair (code y) w) (g y) (sized (2 ^ 17)) gc m)
  {h : Bytes} (l : h.length ≤ 64) (i j : Party F.G)
include hg l
theorem key_ex (s : PairKey) : Ex lib 0 J (pair (pair (num 5) (pair (code (5, h, i, j)) (code s))) w) (g (keyAt s h i j)) (asCode (α := PairKey)) gc m :=
  (hg (keyAt s h i j) (by
    have a : (code i).size ≤ 8 := Front.size_place hF.out.2.2.1 i
    have b : (code j).size ≤ 8 := Front.size_place hF.out.2.2.1 j
    have c : (code s).size ≤ 258 := (Cost.Small.out s).trans (by decide +kernel)
    have d : (code h).size ≤ 514 := (sized_pack (a := 514).2 ⟨rfl, by omega⟩).2
    change Nat.size 5 + 1 + (Nat.size 5 + 1 + ((code h).size + ((code i).size + (code j).size + 1) + 1) + 1 + (code s).size + 1) + 1 ≤ _
    rw [show Nat.size 5 = 3 by decide]; omega)).mono (fun _ _ u => u.1) le_rfl
theorem hashed_encaps {e : Bytes} {p : Prog Q R (Bytes × PairKey)} (u : Ex lib 0 J (pair (encIn i j e) w) p (fun r z => z = code r ∧ Small r.1) use n) :
    Ex lib 0 J (pair (code (.encaps h i j e : Ext F.G F.kit.kem)) w) (p >>= (Ext.encaps (K := F.kit.kem) h i j e).hashed (I := stock F.L) fun s h i j => g (keyAt s h i j))
      (fun r z => z = code (α := Bytes × PairKey) r ∧ Small r.1) (hashedCode use gc) (n + m + 90) :=
  (ex_then (u.after (k := 3 + 7 + 1) (run_then (x := num 1) rfl nofun rfl)) fun z => ex_pos (w := num 1) (k := 5) rfl nofun
    (ex_zero (k := 5 + (Nat.size 1 + 1) + 1 + (Nat.size 1 + Nat.size 1 + 1) + 1) rfl (Ex.mapBy (m' := 7)
      ((key_ex hg l i j z.a.2).after (k := Nat.size 5 + 1 + (7 + 3 + 1) + 1 + 3 + 1) (by rw [z.ok.1]; rfl)) fun y =>
        Range.rd (w := pair z.w.fst y.w) _ 7 ⟨by rw [z.ok.1, show y.w = _ from y.ok]; rfl, z.ok.2⟩))).mono (fun _ _ => id) (by
    rw [Nat.size_one, show Nat.size 5 = 3 by decide]; omega)
theorem hashed_decaps {c : Bytes} {p : Prog Q R PairKey} (u : Ex lib 0 J (pair (decIn j c) w) p asCode use n) :
    Ex lib 0 J (pair (code (.decaps h i j c : Ext F.G F.kit.kem)) w) (p >>= (Ext.decaps (K := F.kit.kem) h i j c).hashed (I := stock F.L) fun s h i j => g (keyAt s h i j))
      (asCode (α := PairKey)) (hashedCode use gc) (n + m + 90) :=
  (ex_then (u.after (k := 3 + 7 + 1) (run_then (x := num 2) rfl nofun rfl)) fun z => ex_pos (w := num 2) (k := 5) rfl nofun
    (ex_pos (w := num 1) (k := 5 + (Nat.size 1 + 1) + 1 + (Nat.size 2 + Nat.size 1 + 1) + 1) rfl nofun
      ((key_ex hg l i j z.a).after (k := Nat.size 5 + 1 + (7 + 1 + 1) + 1 + 3 + 1) (by rw [show z.w = _ from z.ok]; rfl)))).mono (fun _ _ => id) (by
    rw [Nat.size_one, show Nat.size 2 = 2 by decide, show Nat.size 5 = 3 by decide]; omega)
end
variable [hF : Fine F] {look : Bytes → Prog Q R Out} {lc rc : Code} {k : Ring F} {u : Val} {j : ℕ} (hγ : 16 ≤ γ)
  (hl : ∀ y, Ex lib 0 J (pair (code y) w) (look y) (sized 2050) lc (toll γ ((code y).size + 2) - 16)) (hr : run lib rc w = pure (u, j)) (hj : j ≤ 20) (hk : ring k u)
theorem party_size (i : Party F.G) : (code i).size ≤ 8 := Front.size_place hF.out.2.2.1 i
include hγ hl hr hj hk
theorem pick_run (p : Code) (a : Val) (e : run lib p u = pure (a, 1)) (tag : ℕ) (i x : Val) :
    run lib (.pair (.pair (.comp .snd (ap .get (.comp p (.comp rc .snd)) (.comp .fst (.comp .snd .fst)))) (.comp .snd (.comp .snd .fst))) .snd)
      (pair (pair (num tag) (pair i x)) w) = pure (pair (pair (a.get i.path).snd x) w, 1 + j + 1 + 1 + 1 + 5 + 1 + 2 * i.size + 1 + 1 + 1 + 5 + 1 + 1 + 1) := by
  have : run lib (.comp p (.comp rc .snd)) (pair (pair (num tag) (pair i x)) w) = pure (a, 1 + j + 1 + 1 + 1) := by
    rw [run, run]; change Prog.bind (Prog.bind (run lib rc w) _) _ = _; rw [hr]; change Prog.bind (run lib p u) _ = _; rw [e]; rfl
  change Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run lib (.comp p (.comp rc .snd)) _) _) _) _) _) _ = _
  rw [this]; rfl
theorem sign_ex (i : Party F.G) (m : Bytes) (hm : (code m).size ≤ W) : Ex lib 0 J (pair (code (.sign i m : Ext F.G F.kit.kem)) w) ((k.use (.sign i m)).via look)
    (sized (α := Option Sig) (2 ^ 16)) (useCode F (signCode F.L hF.out.2.2.2.2).code rc lc) (signFee γ F.L W + 80) := by
  have a := ex_look hγ hl ((signCode F.L hF.out.2.2.2.2).spec γ W (k.1 i).2 m (hk.1 i).2 hm)
  have e : onH look (Stock.sign (bare γ).hash 55 F.L (k.1 i).2.1 (k.1 i).2.2 m) = (k.use (.sign i m)).via look :=
    ((Common.via_sign' ..).trans (congrArg (Stock.sign · 55 F.L _ _ m) (funext fun y => Common.via_call ..))).trans
      ((Common.via_sign' look _ 55 F.L _ _ m).trans (congrArg (Stock.sign · 55 F.L _ _ m) (funext fun y => Common.via_call ..))).symm
  have := party_size i
  rw [e] at a
  have e' : (u.fst.get (code i).path).snd = code (α := (Rho × Mat) × Pair) (k.1 i).2 := by rw [(hk.1 i).1]; rfl
  rw [← e'] at a
  exact (ex_zero (k := 3) rfl (a.after (pick_run hγ hl hr hj hk .fst u.fst rfl 0 (code i) (code m)))).mono (fun _ _ => id) (by omega)
variable (kit : KitCode F) (ht : F.kit.Within γ t)
include kit ht
omit hr hj hk in
theorem encaps_ex (sign : Code) (h : Bytes) (i i' : Party F.G) (e : Bytes) (he : Small e) : Ex lib 0 J (pair (encIn i i' e) w) ((k.use (.encaps h i i' e)).via look)
    (fun r z => z = code (α := Bytes × PairKey) r ∧ Small r.1) (useCode F sign rc lc) (t + 100) := by
  have a := ex_look hγ hl ((kit γ t ht).2.1 e he)
  rw [onH_hash] at a
  exact (ex_pos (w := num 1) (k := 3) rfl (by simp) (ex_zero (k := 3 + (Nat.size 1 + 1) + 1 + (Nat.size 1 + Nat.size 1 + 1) + 1) rfl (a.after (k := 9) rfl))).mono (fun _ _ => id) (by rw [Nat.size_one]; omega)
theorem decaps_ex (sign : Code) (h : Bytes) (i' i : Party F.G) (c : Bytes) (hc : Small c) : Ex lib 0 J (pair (decIn i c) w) ((k.use (.decaps h i' i c)).via look)
    (asCode (α := PairKey)) (useCode F sign rc lc) (t + 100) := by
  have a := ex_look hγ hl ((kit γ t ht).2.2 (k.2 i).2 c (hk.2 i).2.2 hc)
  have := party_size i
  rw [onH_hash, show code ((k.2 i).2, c) = pair (u.snd.get (code i).path).snd (code c) by rw [(hk.2 i).1]; rfl] at a
  exact (ex_pos (w := num 2) (k := 3) rfl (by simp) (ex_pos (w := num 1) (k := 3 + (Nat.size 1 + 1) + 1 + (Nat.size 2 + Nat.size 1 + 1) + 1) rfl (by simp)
    (a.after (pick_run hγ hl hr hj hk .snd u.snd rfl 2 (code i) (code c))))).mono (fun _ _ => id) (by rw [show Nat.size 2 = 2 by decide, Nat.size_one]; omega)
omit hγ hl hr hj hk ht in
/-- All lasting keys, on the state that `lc` reads. -/
theorem ring_drawn (lc : Code) : ∃ c : Code, c.size ≤ F.kit.gen.size + lc.size + 9400 ∧ ∀ (Q : Type) (R : Q → Type) (J : Port Q R) γ t w (look : Bytes → Prog Q R Out),
    16 ≤ γ → F.kit.Within γ t → (∀ y, Ex lib 0 J (pair (code y) w) (look y) (sized 2050) lc (toll γ ((code y).size + 2) - 16)) →
    Ex lib 0 J w (do let id ← each F.N fun _ => (stock F.L).keygen.via look; let kem ← each F.N fun _ => F.kit.kem.keygen.via look; pure (id, kem)) ring c
      (F.N * (2 ^ 29 + t + 400) + 200) := by
  have hN := hF.out.2.2.1
  have hN' : F.N < 2 ^ 32 := by omega
  have s : F.N.size ≤ 8 := Nat.size_le.2 (by omega)
  have : Sized (.num F.N) 9 := ⟨Nat.succ_le_succ s⟩
  have : Sized F.kit.gen F.kit.gen.size := ⟨le_rfl⟩; have : Sized lc lc.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨?_, fun Q R J γ t w look hγ ht hl => ?_⟩
  swap
  · have one (z : Val) (i : Val) : Ex lib 0 J (pair (pair w z) i) (F.kit.kem.keygen.via look) kemPair _ _ :=
      (onH_hash look γ _ ▸ ex_look hγ hl (kit γ t ht).1).after (c' := .pair (.num 0) (.comp .fst .fst)) (k := 5) rfl
    refine (ex_then ((Nilas.drawn_made F.N hN').spec F.L _ _ J look w) fun z => ex_then (f := fun kem => pure (z.a, kem)) (Ex.each (N := F.N)
      (hk := ⟨⟨_, _, (rfl : run lib (.num F.N) _ = _), ⟨rfl, le_rfl⟩, le_rfl⟩⟩) (s := fun _ => kemPair) (h := fun i => one z.w i.w)) fun y =>
        Nilas.ex_pure (⟨pair z.w y.w, 5, rfl, ⟨z.ok, y.ok⟩, le_rfl⟩ : Ev lib _ (z.a, y.a) ring (.pair (.comp .snd .fst) .snd) 5)).mono (fun _ _ => id) ?_
    have := Nat.mul_le_mul_left F.N (show t + 3 + 5 + 1 + 4 * F.N.size + 28 ≤ t + 200 by omega)
    rw [show F.N * (2 ^ 29 + t + 400) = F.N * (2 ^ 29 + 200) + F.N * (t + 200) by ring]; omega
  · exact Sized.out.trans (by norm_num [size_log]; omega)
end Cost.Flurry
