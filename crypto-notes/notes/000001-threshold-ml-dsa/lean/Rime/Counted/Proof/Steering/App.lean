import Rime.Counted.Proof.Steering.Ntt
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}
open Rime.Wide (Poly ntt intt)
open Common.Slots (elt)

theorem loadPoly (w : _root_.Rime.Wide.Poly) : Ev E (code w) w residues (loadVec_made 256).code 19737 :=
  ((loadVec_made 256).spec Fq _ E w fun _ => fq_sized _).le (by decide +kernel)
theorem storePoly_made : Made 70 fun c => ∀ E (z : _root_.Cost.Held residues), Ev E z.w z.a (sized 6401) c 28184 :=
  ⟨_, fun E z => ((ev_id z.ok).store.as fun _ g => ⟨g, g ▸ (Small.out z.a).trans (by decide +kernel)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem Ev.forth {w : _root_.Rime.Wide.Poly} (h : Ev E v roots residues c m) (h' : Ev E v w residues c' m') :
    Ev E v (ntt w) residues (.comp forth_made.code (.pair c c')) (m + m' + 1 + 2818200 + 1) :=
  forth_eq w ▸ Ev.twice (fun Z w => In.forth Z w 8) h h' (forth_made.spec E)
theorem Ev.back {w : _root_.Rime.Wide.Poly} (h : Ev E v inverses residues c m) (h' : Ev E v w residues c' m') :
    Ev E v (intt w) residues (.comp scaled_made.code (.comp back_made.code (.pair c c'))) (m + m' + 1 + 2812000 + 1 + 478800 + 1) :=
  back_eq w ▸ (Ev.twice (fun Z w => In.back Z w 8) h h' (back_made.spec E)).once (f := fun x k => x k * 8347681) (scaled_made.spec E)
theorem intt_fast : Made 7320 fun c => ∀ E (w : _root_.Rime.Wide.Poly), Ev E (code w) (intt w) (sized 6401) c 3365000 :=
  ⟨_, fun E w => ((Ev.back ((constant_made inverses).spec E _) (loadPoly w)).once (f := id) (storePoly_made.spec E)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def hatted : _root_.Cost.Rep Mat := fun A w => table (table residues) (fun r j => ntt (A r j)) w
theorem wd_q : wd q = 24 := by decide +kernel
theorem hats_made : Made 7190 fun c => ∀ E (z : _root_.Cost.Held (table (table residues) : _root_.Cost.Rep Mat)), Ev E z.w z.a hatted c 84575000 :=
  ⟨_, fun E z => by
    have h := Ev.keep ((constant_made roots).spec E z.w) (y := fun r j => ntt (z.a r j)) (r' := table (table residues)) fun u g =>
      Ev.tabulate fun r => Ev.tabulate fun j =>
        Ev.forth (w := z.a r.a j.a) (⟨_, _, rfl, g, le_rfl⟩ : Ev E _ _ _ (.comp .snd (.comp .fst .fst)) 5) Ev.want
    exact (h.as fun _ g => by unfold hatted; exact g).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem hat_made : Made 7395 fun c => ∀ E (A : Mat), Ev E (code A) A hatted c 85170000 :=
  ⟨_, fun E A => ((loadMat_made.spec E A).comp fun w p => hats_made.spec E ⟨A, w, fun r j k => wd_q ▸ p r j k⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def products (X : Fin 6 → Fin 5 → _root_.Rime.Wide.Poly) (Y : Fin 5 → _root_.Rime.Wide.Poly) (r : Fin 6) (i : Fin 256) : Fq := ((∑ j, (X r j i).val * (Y j i).val : ℕ) : Fq)
theorem returned_made : Made 7390 fun c => ∀ E (z : _root_.Cost.Held (both (table (table residues)) (table residues))),
    Ev E z.w (fun r => intt (products z.a.1 z.a.2 r)) (table residues) c 28108000 :=
  ⟨_, fun E z => (Ev.keep ((constant_made inverses).spec E z.w) fun u g => Ev.tabulate fun r =>
    Ev.back (⟨_, _, rfl, g, le_rfl⟩ : Ev E _ _ _ (.comp .snd .fst) 3)
      (Ev.tabulate fun i => Ev.tight (by unfold products; infer_instance) (fq_sized _).2)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem values5_made : Made 7200 fun c => ∀ E (z : _root_.Cost.Held (table (sized 24) : _root_.Cost.Rep (Vec 5 Fq))),
    Ev E z.w (fun j => ntt (elt z.a j)) (table residues) c 14311000 :=
  ⟨_, fun E z => (Ev.keep ((constant_made roots).spec E z.w) fun u g => Ev.tabulate fun j =>
    Ev.forth (⟨_, _, rfl, g, le_rfl⟩ : Ev E _ _ _ (.comp .snd .fst) 3)
      (Ev.tabulate fun i => by unfold elt; infer_instance)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem rows_made : Made 14670 fun c => ∀ E (A : Mat) (x : Vec 5 Fq) u, hatted A u →
    Ev E (pair u (code x)) (fun r k => A.app x (finProdFinEquiv (r, k))) (table residues) c 42528000 :=
  ⟨_, fun E A x u p => by
    have Y := (Ev.onCode (ev_snd (v := u) rfl) ((loadVec_made _).spec Fq _ E x fun _ => fq_sized _)).once
      (f := fun x j => ntt (elt x j)) (values5_made.spec E)
    have h := Ev.twice (fun X Y r => intt (products X Y r)) (ev_fst' (r := table (table residues)) p) Y (returned_made.spec E)
    rw [funext (app_eq A x)]; exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem appHat_made : Made 14765 fun c => ∀ E (A : Mat) (x : Vec 5 Fq) u, hatted A u → Ev E (pair u (code x)) (A.app x) (sized 38401) c 42813000 :=
  ⟨_, fun E A x u p => by
    have h := (rows_made.spec E A x u p).once (f := fun R (p : Fin (6 * 256)) => R p.divNat p.modNat) (r' := listed (sized 24))
      fun z => Ev.listBy fun p => inferInstance
    simp only [pair_div_mod] at h
    exact (Ev.ofCells (k := 6 * 256) (b := 24) (h.as fun _ g => many_spine g le_rfl)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem app_fast : Made 22165 fun c => ∀ E (A : Mat) (x : Vec 5 Fq), Ev E (code (A, x)) (A.app x) (sized 38401) c 127990000 :=
  ⟨_, fun E A x => (((Ev.onCode codeFst (hat_made.spec E A)).two codeSnd).comp fun _ ⟨u, _, e, g, g'⟩ =>
    e ▸ g' ▸ appHat_made.spec E A x u g).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem imageHat_made : Made 15285 fun c => ∀ E (A : Mat) (s : Pair) u, hatted A u → (∀ i, (code (s.1 i)).size ≤ 44 ∧ |s.1 i| < 2 ^ 40) →
    (∀ i, (code (s.2 i)).size ≤ 44 ∧ |s.2 i| < 2 ^ 40) → Ev E (pair u (code s)) (Common.image A s) (sized 38401) c 46980000 :=
  ⟨_, fun E A s u p l l' => by
    have y := Ev.onCode (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair u (code s)) s.1 own (.comp .fst .snd) 3) ((modq_fast 5).spec E _ l)
    have e := Ev.onCode (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair u (code s)) s.2 own (.comp .snd .snd) 3) ((modq_fast 6).spec E _ l')
    have e' := Ev.onCode (e.as fun _ g => g.1) ((loadVec_made _).spec Fq _ E (modq s.2) fun _ => fq_sized _)
    have R := ((ev_fst' p).two y).comp fun _ ⟨t, _, e, g, g'⟩ => e ▸ g'.1 ▸ rows_made.spec E A (modq s.1) t g
    have h := Ev.twice (s := listed (sized 24)) (fun (R : Fin 6 → _root_.Rime.Wide.Poly) (e : Vec 6 Fq) p => R p.divNat p.modNat + e p) R e'
      fun z => Ev.listBy fun p => inferInstance
    simp only [pair_div_mod] at h
    exact (Ev.ofCells (k := 6 * 256) (b := 24) (h.as fun _ g => many_spine g le_rfl)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem image_fast : Made 22685 fun c => ∀ E (A : Mat) (s : Pair), (∀ i, (code (s.1 i)).size ≤ 44 ∧ |s.1 i| < 2 ^ 40) →
    (∀ i, (code (s.2 i)).size ≤ 44 ∧ |s.2 i| < 2 ^ 40) → Ev E (code (A, s)) (Common.image A s) (sized 38401) c 132160000 :=
  ⟨_, fun E A s l l' => (((Ev.onCode codeFst (hat_made.spec E A)).two codeSnd).comp fun _ ⟨u, _, e, g, g'⟩ =>
    e ▸ g' ▸ imageHat_made.spec E A s u g l l').le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
