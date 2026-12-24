import Rime.Counted.Kept.Proof.Chain.Join
import Rime.Counted.Proof.Chain.End
open Cost Rime.Counted.Kept
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted.Blocks
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Lin
open Cost.Kept (Truly)
open Rime.Counted.Kept (Bill Priced text takes ends)
variable {x : Caps} {D : Val → PMF ℤ} {c c' : ℕ → ℕ} {A : Marking} {B : Turning} {K : Boxing} {p r sa s' sb wk cm : ℕ} {P : ℕ → Bill}
variable (H : Hyps x D) (hA : A.Holds x) (hB : B.Holds x (RelabelCert x)) (h₁ : SendCert x K.s₁ K.p₁ K.e₁)
  (h₂ : UpperCert x K.s₂ K.p₂ K.e₂) (law : Laws x) (hp : perms x 1 .all ≤ p) (hr : r < x.W.qG) (room : Room c P sa s' sb)
include H hA hB h₁ h₂ law hp hr room
theorem kem_solved {G : Gaming} {j : ℕ} (m : Fin x.W.qRun) (h₃ : KemCert x K.s₃ K.p₃ K.e₃) (h₄ : PairCert x G.s G.p) (w₃ : BoxWay x false K.sw K.w K.c)
    (w₄ : PairWay x G.sw G.w G.c) (ans : Kept.KemAns x sa s' c' P) (hj : j < x.ρ.n ^ 2) (cov : KemCovers c c' A B K G p sb) :
    Kept.Solved x D 1 c (Rime.B 1568 × Rime.B 1568 × Key) Decaps Bool (fun _ => false) (fun P => heldKem x ((lift x.C x.S).run P) r j m)
      fun _ => 1 / 2 ^ 1001 := by
  have caps := H.caps
  obtain ⟨M, small, U⟩ := kem_up (m := m) h₁ h₂ h₃ h₄ w₃ w₄ hr hj H.row (by omega)
  refine flat_solved (δ := 0) (held := fun P => heldKem x P r j m) (v := .num 0) (l := .num 0) (b := 2) (rP := any) (seen := fun _ => num 0)
    (Φ := fun _ => 0) H hA hB (ans r j m) (fun P hP => (law H.row H.fit P hP r).1 j m) small (fun y => ?_) (fun _ _ => ⟨1, le_rfl, rfl⟩)
    (by decide) (still_kem r j m) (fun _ => nofun) streams_le cov.1 room
  obtain ⟨a, b, d⟩ := G.facts (x := x) K y p (2 ^ 14) 25848
  obtain ⟨S, U⟩ := U _ 0 _ _ _ _ _ (K.boxes H hp _) (Lins.lends H 1 _) a b d
  refine ⟨_, S, _, _, _, _, 1, U, fun θ => lands_game (.inl rfl) (tollL_req p).ge, fun z => ⟨rfl, lay_none⟩, kem_sees U cov.2.1 cov.2.2, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, at_add, at_plus, at_scale, Price.on_at]; omega
theorem prf_solved {G : Gaming} (j : HiddenKey x.G) (h₃ : PrfCert x K.s₃ K.p₃ K.e₃) (h₄ : RandCert x G.s G.p G.e) (w₃ : BoxWay x false K.sw K.w K.c)
    (w₄ : KeyWay x G.sw G.w G.c) (ans : Kept.PrfAns x sa s' c' P) (hw : work x.G (Share.work x.ρ) ≤ wk) (cov : PrfCovers c c' A B K G p sb wk) :
    Kept.Solved x D 2 c Unit Use.Ans Bool (fun _ => false) (fun P => heldPrf x ((lift x.C x.S).run P) r j) fun _ => 1 / 2 ^ 1001 := by
  have caps := H.caps
  have sv := size_prfC
  obtain ⟨M, small, U⟩ := prf_up (j := j) h₁ h₂ h₃ h₄ w₃ w₄ hr H.row (by omega)
  refine flat_solved (δ := 0) (held := fun P => heldPrf x P r j) (v := prfC) (l := .num 0) (b := 2) (rP := any) (seen := prfSeen)
    (Φ := fun t => copied 1297 (shownOf (dataOf t)) + 5) H hA hB (ans r j) (fun P hP => (law H.row H.fit P hP r).2.1 j) small (fun y => ?_)
    (fun _ => run_prfC) (by decide) (still_prf r j) (fun _ => nofun) streams_le (cov.1.mono (by
      simp only [Code.size, Nat.size_zero, Gaming.size]; omega)) room
  obtain ⟨a, b, d⟩ := G.facts (x := x) K y p (2 ^ 10) 678
  obtain ⟨S, U, U₁, U₂⟩ := U _ 0 _ _ _ _ _ (K.boxes H hp _) (Lins.lends H 2 _) a b d
  refine ⟨_, S, _, _, _, _, 1, U, fun θ => lands_game (.inr rfl) (tollL_req p).ge, fun z => ⟨trivial, lay_none⟩,
    prf_sees (X := merged x (prfChain x r j)) (data := fun s => s.1.2.2.data) hw cov.2.1 cov.2.2.1 cov.2.2.2 U₁ U₂, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, at_add, at_plus, at_scale, Price.on_at]; omega
variable {T : Latting} (h₃ : BottomCert x K.s₃ K.p₃ K.e₃) (h₄ : SumsCert x T.s₄ T.p₄ T.e₄) (h₅ : IdealCert x T.s₅ T.p₅ T.e₅)
  (w₃ : BoxWay x true K.sw K.w K.c) (w₄ : SideWay x T.sw T.w T.c) (hd : PatchCert x T.sp T.draw) (hw : work x.G (Share.work x.ρ) ≤ wk)
  (hc : cmBits x ≤ cm)
include h₃ h₄ h₅ w₃ w₄ hd hw hc
theorem key_solved {s : ℕ} {w : Rates} {q : Price} (h₆ : KeyCert x T.s₆ T.p₆ T.e₆ T.a) (w₆ : FipsWay x s w q) (ans : Kept.KeyAns x sa s' c' P)
    (cov : LatCovers c c' A B K T p sb wk cm s 8 (wayL w q (tollL p))) :
    Kept.Solved x D 3 c (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) (fun P => heldKey x ((lift x.C x.S).run P) r) fun n => 2 * x.ε * n := by
  have caps := H.caps
  have sv := size_latC (x := x)
  have sd := hd.choose_spec.2
  obtain ⟨M, small, U⟩ := key_up h₁ h₂ h₃ h₄ h₅ w₃ w₄ hr H.row (by omega) h₆ w₆
  refine flat_solved (δ := x.ε) (held := fun P => heldKey x P r) (v := latC x) (l := .comp hd.code .fst) (b := 2) (rP := exact) (seen := latSeen x)
    (Φ := latHeld x) H hA hB (ans r) (fun P hP => (law H.row H.fit P hP r).2.2.1) small (fun y => ?_) (fun _ => run_latC)
    ((lat_text H.row).trans (by omega)) (still_key r) (fun _ => nofun) (twice_eps H) (cov.1.mono (by simp only [Code.size, Made.code]; omega)) room
  obtain ⟨S, U, U₁, U₂⟩ := U _ x.ε _ ((wayL w q (tollL p)).at x y) _ _ _ _ _ (K.boxes H hp _) (T.lats K H y 3 p _) (Lins.lends H 3 _)
    (Lins.gauss H 3 _) (by rw [← wayL_at]; exact ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩) (T.last y _)
  refine ⟨_, S, _, _, _, _, _, U, fun θ => lands_nothing, fun z => ⟨rfl, lay_patch hd (Lins.lends H 3 (tollL p)) z⟩,
    lat_sees (L := keyL x) (m := idM) (core := (·.2)) H.row hw hc cov.2.1 cov.2.2.1 cov.2.2.2.1 cov.2.2.2.2 U₁ U₂, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, Latting.ends, at_add, at_plus, at_scale, Price.on_at]; omega
theorem sis_solved (h₆ : SisCert x T.s₆ T.p₆ T.e₆ T.a) (ans : Kept.SisAns x sa s' c' P) (cov : LatCovers c c' A B K T p sb wk cm 0 2 hashL) :
    Kept.Solved x D 4 c (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution (fun _ => true) (fun P => heldSis x ((lift x.C x.S).run P) r)
      fun n => 2 * x.ε * n := by
  have caps := H.caps
  have sv := size_latC (x := x)
  have sd := hd.choose_spec.2
  obtain ⟨M, small, U⟩ := sis_up h₁ h₂ h₃ h₄ h₅ w₃ w₄ hr H.row (by omega) h₆
  refine flat_solved (δ := x.ε) (held := fun P => heldSis x P r) (v := latC x) (l := .comp hd.code .fst) (b := 2 ^ 17) (rP := exact)
    (seen := latSeen x) (Φ := latHeld x) H hA hB (ans r) (fun P hP => (law H.row H.fit P hP r).2.2.2) small (fun y => ?_) (fun _ => run_latC)
    ((lat_text H.row).trans (by omega)) (still_sis r) (fun _ _ => rfl) (twice_eps H) (cov.1.mono (by simp only [Code.size, Made.code]; omega)) room
  have last := T.last (x := x) y hashL
  obtain ⟨S, U, U₁, U₂⟩ := U _ x.ε _ (hashL.at x y) _ _ _ _ _ (K.boxes H hp _) (T.lats K H y 4 p _) (Lins.lends H 4 _) (Lins.gauss H 4 _)
    ⟨last.β, le_trans (by omega) last.call, le_trans (by omega) last.big, last.cell, last.bit, le_trans (by omega) last.op,
      le_trans (by omega) last.req⟩
  refine ⟨_, S, _, _, _, _, _, U, fun θ => lands_fips (at_one (j := 7) (by omega)).ge (by simp only [hashL, Lins.at, afford]; omega),
    fun z => ⟨rfl, lay_patch hd (Lins.lends H 4 (tollL p)) z⟩,
    lat_sees (L := sisL x) (m := noM) (core := (·.2)) H.row hw hc cov.2.1 cov.2.2.1 cov.2.2.2.1 cov.2.2.2.2 U₁ U₂, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, Latting.ends, at_add, at_plus, at_scale, Price.on_at]; omega
end Rime.Counted.Blocks
