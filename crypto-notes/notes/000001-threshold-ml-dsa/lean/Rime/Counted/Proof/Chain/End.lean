import Rime.Counted.Proof.Chain.Join
import Rime.Counted.Proof.Chain.View
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Lin
variable {x : Caps} {D : Val → PMF ℤ} {c c' : ℕ → ℕ} {A : Marking} {B : Turning} {K : Boxing} {p r sa wk cm : ℕ}

structure Gaming where (s sw : ℕ) (p e c : Price) (w : Rates)
def Gaming.low (G : Gaming) (p b : ℕ) : Lins := (wayL G.w G.c (tollL p)).sup { req := (tollL p).req.add (b + 91) }
def Gaming.up (G : Gaming) (p b n : ℕ) : Lins := { op := (G.p.on (G.low p b)).add n }
def Gaming.size (G : Gaming) (K : Boxing) : ℕ := K.s₁ + K.s₂ + K.s₃ + G.s + 4 * (K.sw + G.sw) + 2000
theorem Gaming.facts (G : Gaming) (K : Boxing) (y : Prices) (p b n : ℕ) : Raised 0 (way G.w G.c ((tollL p).at x y)) ((G.low p b).at x y) ∧
    ((tollL p).at x y).req + b + 91 ≤ ((G.low p b).at x y).req ∧ G.p.at ((G.low p b).at x y) + n ≤ ((K.l₃ p (G.up p b n)).at x y).op :=
  ⟨by rw [← wayL_at]; exact Lins.left .., le_trans (by rw [Nat.add_assoc]; exact at_add.ge) right_le, by
    rw [← Price.on_at, ← at_add]; exact right_le⟩
variable (H : Hyps x D) (hA : A.Holds x) (hB : B.Holds x (RelabelCert x)) (h₁ : SendCert x K.s₁ K.p₁ K.e₁)
  (h₂ : UpperCert x K.s₂ K.p₂ K.e₂) (law : Laws x) (hp : perms x 1 .all ≤ p) (hr : r < x.W.qG)
include H hA hB h₁ h₂ law hp hr

def KemCovers (c c' : ℕ → ℕ) (A : Marking) (B : Turning) (K : Boxing) (G : Gaming) (p sa : ℕ) : Prop := let low := G.up p (2 ^ 14) 25848
  Joined c c' A B (5 * G.size K + 1 + 4 * 1 + 5 * sa) 1 (K.move p low) ((K.ends p 2 low).add 1500) (one 0 0) ∧ 2 ≤ c 4 ∧ 2 ≤ c 6
instance {c c' A B K G p sa} : Decidable (KemCovers c c' A B K G p sa) := by unfold KemCovers; infer_instance
theorem kem_solved {G : Gaming} {j : ℕ} (m : Fin x.W.qRun) (h₃ : KemCert x K.s₃ K.p₃ K.e₃) (h₄ : PairCert x G.s G.p) (w₃ : BoxWay x false K.sw K.w K.c)
    (w₄ : PairWay x G.sw G.w G.c) (ans : KemAns x sa c') (hj : j < x.ρ.n ^ 2) (cov : KemCovers c c' A B K G p sa) :
    Solved x D 1 c (Rime.B 1568 × Rime.B 1568 × Key) Decaps Bool (fun _ => false) (fun P => heldKem x ((lift x.C x.S).run P) r j m)
      fun _ => 1 / 2 ^ 1001 := by
  have caps := H.caps
  obtain ⟨M, small, U⟩ := kem_up (m := m) h₁ h₂ h₃ h₄ w₃ w₄ hr hj H.row (by omega)
  refine flat_solved (δ := 0) (held := fun P => heldKem x P r j m) (v := .num 0) (l := .num 0) (b := 2) (rP := any) (seen := fun _ => num 0)
    (Φ := fun _ => 0) H hA hB (ans r j m) (fun P hP => (law H.row H.fit P hP r).1 j m) small (fun y => ?_) (fun _ _ => ⟨1, le_rfl, rfl⟩)
    (by decide) (still_kem r j m) (fun _ => nofun) streams_le cov.1
  obtain ⟨a, b, d⟩ := G.facts (x := x) K y p (2 ^ 14) 25848
  obtain ⟨S, U⟩ := U _ 0 _ _ _ _ _ (K.boxes H hp _) (Lins.lends H 1 _) a b d
  refine ⟨_, S, _, _, _, _, 1, U, fun θ => lands_game (.inl rfl) (tollL_req p).ge, fun z => ⟨rfl, lay_none⟩, kem_sees U cov.2.1 cov.2.2, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, at_add, at_plus, at_scale, Price.on_at]; omega

def PrfCovers (c c' : ℕ → ℕ) (A : Marking) (B : Turning) (K : Boxing) (G : Gaming) (p sa wk : ℕ) : Prop := let low := G.up p (2 ^ 10) 678
  Joined c c' A B (5 * G.size K + 1 + 4 * 41 + 5 * sa) 41 (K.move p low) (((K.ends p 2 low).plus (G.e.on (G.low p (2 ^ 10)))).add 1500) (one 0 0) ∧
    7 ≤ c 4 ∧ 2 * wk * 1297 ≤ c 5 ∧ 7 ≤ c 6
instance {c c' A B K G p sa wk} : Decidable (PrfCovers c c' A B K G p sa wk) := by unfold PrfCovers; infer_instance
omit H hA hB h₁ h₂ law hp hr in
theorem Joined.mono {s s' n f e a} (h : Joined c c' A B s n f e a) (l : s' ≤ s) : Joined c c' A B s' n f e a :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, le_trans (by omega) h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem prf_solved {G : Gaming} (j : HiddenKey x.G) (h₃ : PrfCert x K.s₃ K.p₃ K.e₃) (h₄ : RandCert x G.s G.p G.e) (w₃ : BoxWay x false K.sw K.w K.c)
    (w₄ : KeyWay x G.sw G.w G.c) (ans : PrfAns x sa c') (hw : work x.G (Share.work x.ρ) ≤ wk) (cov : PrfCovers c c' A B K G p sa wk) :
    Solved x D 2 c Unit Use.Ans Bool (fun _ => false) (fun P => heldPrf x ((lift x.C x.S).run P) r j) fun _ => 1 / 2 ^ 1001 := by
  have caps := H.caps
  have sv := size_prfC
  obtain ⟨M, small, U⟩ := prf_up (j := j) h₁ h₂ h₃ h₄ w₃ w₄ hr H.row (by omega)
  refine flat_solved (δ := 0) (held := fun P => heldPrf x P r j) (v := prfC) (l := .num 0) (b := 2) (rP := any) (seen := prfSeen)
    (Φ := fun t => copied 1297 (shownOf (dataOf t)) + 5) H hA hB (ans r j) (fun P hP => (law H.row H.fit P hP r).2.1 j) small (fun y => ?_)
    (fun _ => run_prfC) (by decide) (still_prf r j) (fun _ => nofun) streams_le (cov.1.mono (by
      simp only [Code.size, Nat.size_zero, Gaming.size]; omega))
  obtain ⟨a, b, d⟩ := G.facts (x := x) K y p (2 ^ 10) 678
  obtain ⟨S, U, U₁, U₂⟩ := U _ 0 _ _ _ _ _ (K.boxes H hp _) (Lins.lends H 2 _) a b d
  refine ⟨_, S, _, _, _, _, 1, U, fun θ => lands_game (.inr rfl) (tollL_req p).ge, fun z => ⟨trivial, lay_none⟩,
    prf_sees (X := merged x (prfChain x r j)) (data := fun s => s.1.2.2.data) hw cov.2.1 cov.2.2.1 cov.2.2.2 U₁ U₂, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, at_add, at_plus, at_scale, Price.on_at]; omega

omit H hA hB h₁ h₂ law hp hr
structure Latting where (s₄ s₅ s₆ sw sp : ℕ) (e₄ e₅ e₆ a c draw : Price) (p₄ p₅ p₆ w : Rates)
def Latting.l₅ (T : Latting) (low : Lins) : Lins := (T.p₆.on low).up 339
def Latting.l₄ (T : Latting) (p : ℕ) (low : Lins) : Lins :=
  (wayL T.w T.c (tollL p)).sup (((T.p₅.on (T.l₅ low)).up 331).again (2 ^ 23 + 99) (2 ^ 23 + 99))
def Latting.l₃ (T : Latting) (p : ℕ) (low : Lins) : Lins := ((T.p₄.on (T.l₄ p low)).up 362).again (2 ^ 23 + 99) (2 ^ 10 + 91)
def Latting.ends (T : Latting) (K : Boxing) (p : ℕ) (low : Lins) : Lin := (((((K.ends p 1 (T.l₃ p low)).plus (Lin.scale 2 (T.e₄.on (T.l₄ p low)))).plus
  (T.e₅.on (T.l₅ low))).plus (Lin.scale 2 (T.e₆.on low))).plus (T.draw.on (tollL p))).add (2 ^ 17 + 2200)
def LatCovers (c c' : ℕ → ℕ) (A : Marking) (B : Turning) (K : Boxing) (T : Latting) (p sa wk cm s j : ℕ) (low : Lins) : Prop :=
  Joined c c' A B (5 * (K.s₁ + K.s₂ + K.s₃ + T.s₄ + T.s₅ + T.s₆ + 4 * (K.sw + T.sw + s) + 3000) + T.sp + 2 + 4 * 105 + 5 * sa) 105
    (K.move p (T.l₃ p low)) (T.ends K p low) (T.a.on low) ∧ 13 ≤ c 4 ∧ 2 * wk * 1297 + 2 * (1608 + cm) ≤ c 5 ∧ 13 ≤ c 6 ∧ j * 34826 ≤ c 7
instance {c c' A B K T p sa wk cm s j low} : Decidable (LatCovers c c' A B K T p sa wk cm s j low) := by unfold LatCovers; infer_instance
theorem Latting.lats (T : Latting) (K : Boxing) (H : Hyps x D) (y : Prices) (i p : ℕ) (low : Lins) : Lats x (library x D y i) x.ε T.p₄ T.p₅ T.w T.c
    ((tollL p).at x y) ((T.l₅ low).at x y) ((T.l₄ p low).at x y) ((K.l₃ p (T.l₃ p low)).at x y) :=
  ⟨Lins.lends H i _, Lins.lends H i _, Lins.gauss H i _, Lins.gauss H i _, by rw [← wayL_at]; exact Lins.left ..,
    by rw [Lins.β_at]; unfold wide; omega, by
    rw [← Rates.on_at, ← Lins.up_at, Lins.β_at, Nat.add_assoc (x.B + wide)]; exact Lins.resent (by norm_num) (by norm_num) .., by
    rw [← Rates.on_at, ← Lins.up_at, Lins.β_at, Nat.add_assoc (x.B + wide), Nat.add_assoc (x.B + wide)]
    exact Lins.resent (by norm_num) (by norm_num) ..⟩
theorem Latting.last (T : Latting) (y : Prices) (low : Lins) : Raised 339 (T.p₆.at (low.at x y)) ((T.l₅ low).at x y) := by
  rw [Latting.l₅, Lins.up_at, Rates.on_at]; exact raised_lifted ..
theorem lay_patch {s : ℕ} {q : Price} (h : PatchCert x s q) {E φ δ} (l : Lends E x φ) {Q : Type} {R : Q → Type} {J : Port Q R} (z : Mat × Vec 6 Fq) :
    _root_.Cost.Ex E δ J (code z) (sample (patch z.1)) exact (.comp h.code .fst) (q.at φ + 2) :=
  ⟨(Made.spec h E φ δ Q R J z.1).out.right _ fun _ _ _ ⟨a, b⟩ => ⟨a, by dsimp only; omega⟩⟩
variable {T : Latting} (h₃ : BottomCert x K.s₃ K.p₃ K.e₃) (h₄ : SumsCert x T.s₄ T.p₄ T.e₄) (h₅ : IdealCert x T.s₅ T.p₅ T.e₅)
  (w₃ : BoxWay x true K.sw K.w K.c) (w₄ : SideWay x T.sw T.w T.c) (hd : PatchCert x T.sp T.draw) (hw : work x.G (Share.work x.ρ) ≤ wk)
  (hc : cmBits x ≤ cm)
include H hA hB h₁ h₂ law hp hr h₃ h₄ h₅ w₃ w₄ hd hw hc
theorem key_solved {s : ℕ} {w : Rates} {q : Price} (h₆ : KeyCert x T.s₆ T.p₆ T.e₆ T.a) (w₆ : FipsWay x s w q) (ans : KeyAns x sa c')
    (cov : LatCovers c c' A B K T p sa wk cm s 8 (wayL w q (tollL p))) :
    Solved x D 3 c (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) (fun P => heldKey x ((lift x.C x.S).run P) r) fun n => 2 * x.ε * n := by
  have caps := H.caps
  have sv := size_latC (x := x)
  have sd := hd.choose_spec.2
  obtain ⟨M, small, U⟩ := key_up h₁ h₂ h₃ h₄ h₅ w₃ w₄ hr H.row (by omega) h₆ w₆
  refine flat_solved (δ := x.ε) (held := fun P => heldKey x P r) (v := latC x) (l := .comp hd.code .fst) (b := 2) (rP := exact) (seen := latSeen x)
    (Φ := latHeld x) H hA hB (ans r) (fun P hP => (law H.row H.fit P hP r).2.2.1) small (fun y => ?_) (fun _ => run_latC)
    ((lat_text H.row).trans (by omega)) (still_key r) (fun _ => nofun) (twice_eps H) (cov.1.mono (by simp only [Code.size, Made.code]; omega))
  obtain ⟨S, U, U₁, U₂⟩ := U _ x.ε _ ((wayL w q (tollL p)).at x y) _ _ _ _ _ (K.boxes H hp _) (T.lats K H y 3 p _) (Lins.lends H 3 _)
    (Lins.gauss H 3 _) (by rw [← wayL_at]; exact ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩) (T.last y _)
  refine ⟨_, S, _, _, _, _, _, U, fun θ => lands_nothing, fun z => ⟨rfl, lay_patch hd (Lins.lends H 3 (tollL p)) z⟩,
    lat_sees (L := keyL x) (m := idM) (core := (·.2)) H.row hw hc cov.2.1 cov.2.2.1 cov.2.2.2.1 cov.2.2.2.2 U₁ U₂, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, Latting.ends, at_add, at_plus, at_scale, Price.on_at]; omega
def hashL : Lins := { call := one 7 3, b₁ := 1 }
theorem sis_solved (h₆ : SisCert x T.s₆ T.p₆ T.e₆ T.a) (ans : SisAns x sa c') (cov : LatCovers c c' A B K T p sa wk cm 0 2 hashL) :
    Solved x D 4 c (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution (fun _ => true) (fun P => heldSis x ((lift x.C x.S).run P) r)
      fun n => 2 * x.ε * n := by
  have caps := H.caps
  have sv := size_latC (x := x)
  have sd := hd.choose_spec.2
  obtain ⟨M, small, U⟩ := sis_up h₁ h₂ h₃ h₄ h₅ w₃ w₄ hr H.row (by omega) h₆
  refine flat_solved (δ := x.ε) (held := fun P => heldSis x P r) (v := latC x) (l := .comp hd.code .fst) (b := 2 ^ 17) (rP := exact)
    (seen := latSeen x) (Φ := latHeld x) H hA hB (ans r) (fun P hP => (law H.row H.fit P hP r).2.2.2) small (fun y => ?_) (fun _ => run_latC)
    ((lat_text H.row).trans (by omega)) (still_sis r) (fun _ _ => rfl) (twice_eps H) (cov.1.mono (by simp only [Code.size, Made.code]; omega))
  have last := T.last (x := x) y hashL
  obtain ⟨S, U, U₁, U₂⟩ := U _ x.ε _ (hashL.at x y) _ _ _ _ _ (K.boxes H hp _) (T.lats K H y 4 p _) (Lins.lends H 4 _) (Lins.gauss H 4 _)
    ⟨last.β, le_trans (by omega) last.call, le_trans (by omega) last.big, last.cell, last.bit, le_trans (by omega) last.op,
      le_trans (by omega) last.req⟩
  refine ⟨_, S, _, _, _, _, _, U, fun θ => lands_fips (at_one (j := 7) (by omega)).ge (by simp only [hashL, Lins.at, afford]; omega),
    fun z => ⟨rfl, lay_patch hd (Lins.lends H 4 (tollL p)) z⟩,
    lat_sees (L := sisL x) (m := noM) (core := (·.2)) H.row hw hc cov.2.1 cov.2.2.1 cov.2.2.2.1 cov.2.2.2.2 U₁ U₂, ?_, ?_⟩
  all_goals simp only [Boxing.move, Boxing.ends, Latting.ends, at_add, at_plus, at_scale, Price.on_at]; omega
end Rime.Counted
