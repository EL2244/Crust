import Gyre.Engine.Proof.Batch
import Gyre.Engine.Proof.CarryDefs
/-! # The bijection of one used batch, on coins -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) {N : ℕ}

abbrev Draws (p : Setup) {Γ : Suite} (G : Γ.Good) (N : ℕ) := Coins p × KeyDraw × (Fin N → G.Draw)
/-- What the bijection of the batch `b` gives, from `x` to `x'`. -/
def Fact (π : Record p) (b : Used p) (x x' : Draws p G N) : Prop := ∀ D h V, b.view = .dealt D h :: V →
  (∀ i m, b.Deals i m → ∀ k ∈ h i, header (rowsOf b.sid) (x'.1.of m) k.gamma = header (rowsOf b.sid) (x.1.of m) k.gamma) ∧
  ∀ s1, (clear Γ H E x'.1 b.sid D h s1).True V → (∀ s2, (clear Γ H E x.1 b.sid D h s2).True V) ∧
    (b.sid.1 = .keygen → ∀ m, materialOf x'.1 b = some m → m = x.2.1.material) ∧
    ∀ name w B, b.sid.1 = .sign name w B → ∀ (j : Fin N) a, π.calls[j.val]? = some (b.sid, a) →
      ∀ r ∈ (readyOf E x'.1 b)[a]?, r = G.ready (E name.rho) (Γ.pub r) (x.2.2 j)
def coord : ℕ ⊕ Unit ⊕ Fin N → Draws p G N → Rows p (Poly p) ⊕ KeyDraw ⊕ G.Draw
  | .inl m, x => .inl (x.1.of m) | .inr (.inl _), x => .inr (.inl x.2.1) | .inr (.inr j), x => .inr (.inr (x.2.2 j))
def touches (π : Record p) (b : Used p) : ℕ ⊕ Unit ⊕ Fin N → Prop
  | .inl m => ∃ i, b.Deals i m | .inr (.inl _) => b.sid.1 = .keygen | .inr (.inr j) => ∃ a, π.calls[j.val]? = some (b.sid, a)
def SameAtPadded (x x' : Draws p G N) : Prop := ∀ m t, ∀ c ∈ p.padded, (x'.1.of m t).at c = (x.1.of m t).at c

theorem tapeClear_congr {ω ω' : Coins p} {M : Members p} {D : Finset (Party p)} {h : Party p → Option (Header p)}
    (hc : ∀ i ∈ D, i ∈ p.C → ∃ k ∈ h i, k.points.isSome) (hh : ∀ i ∈ D, i ∉ p.C → ∃ m ∈ M i, ω.of m = ω'.of m) :
    tapeClear ω M D h = tapeClear ω' M D h := by
  funext x
  simp only [tapeClear, tapePoly]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  congr 2; funext t
  by_cases hiC : i ∈ p.C
  · obtain ⟨k, hk, hk'⟩ := hc i hi hiC
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk'
    simp only [rowPoly, Option.mem_def.1 hk, hv]
  · obtain ⟨m, hm, he⟩ := hh i hi hiC
    simp only [rowPoly, Option.mem_def.1 hm, Option.getD_some, he]

include G in
theorem clear_locksAt {sid : Sid p} {D h} {V : View p} (h1 : (skeleton Γ H E sid (.dealt D h :: V)).2 = true)
    (h2 : (skeleton Γ H E sid (List.dropLast (.dealt D h :: V))).2 = false) (ω s1) : (clear Γ H E ω sid D h s1).LocksAt V := by
  rw [skeleton_clear G H E ω sid D h s1] at h1
  cases V with
  | nil => simp [Plan.run_nil] at h1
  | cons e V =>
    rw [List.dropLast_cons_cons, skeleton_clear G H E ω sid D h s1] at h2
    exact ⟨h1, h2⟩

/-- A bijection on the extracted values of a batch, lifted to all coins and draws. -/
theorem lift_batch (hp : p.Ok) {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {D h V}
    (hV : b.view = .dealt D h :: V)
    (Θ : (Fin (size b.sid D) → Fq) × KeyDraw × (Fin N → G.Draw) ≃ (Fin (size b.sid D) → Fq) × KeyDraw × (Fin N → G.Draw)) :
    ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      ((fun y => tapeClear (Λ x).1 b.sid.2 D h y.val), (Λ x).2) = Θ (fun y => tapeClear x.1 b.sid.2 D h y.val, x.2) ∧
      (∀ m, (¬ ∃ i, b.Deals i m) → (Λ x).1.of m = x.1.of m) ∧ SameAtPadded G x (Λ x) ∧
      ∀ i m, b.Deals i m → ∀ k ∈ h i, header (rowsOf b.sid) ((Λ x).1.of m) k.gamma = header (rowsOf b.sid) (x.1.of m) k.gamma := by
  obtain ⟨D', h', V', hV', hT, -, -, hh, hc⟩ := hπ.head b hb
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  obtain ⟨Λ, hΛ⟩ := lift_strong hp (KeyDraw × (Fin N → G.Draw)) b.sid.2 D' h'
    (fun i hi hiC => by
      obtain ⟨⟨k, hk, hk', -⟩, hm⟩ := hh i hi hiC
      exact ⟨by simp [Option.mem_def.1 hk, hk'], hm⟩) hc
    (fun i hi j hj hiC hjC e => by
      obtain ⟨-, m, hm, -⟩ := hh i hi hiC
      exact (hπ.apart b hb b hb i j m ⟨_, _, _, hV, hi, hiC, hm⟩ ⟨_, _, _, hV, hj, hjC, e ▸ hm⟩).2)
    (rowsOf b.sid) (min_le_left _ _) (fun i hi hiC => by
      obtain ⟨⟨k, hk, -, hk'⟩, -⟩ := hh i hi hiC
      exact ⟨k, hk, hk'⟩) (fun i => (h' i).elim 0 (·.gamma)) Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x.1 x.2
  refine ⟨h1, fun m hm => ?_, fun m t c hc => ?_, fun i m hd k hk => ?_⟩
  · unfold Coins.of nth
    split
    · exact h2 _ fun i hi hiC e => hm ⟨i, _, _, _, hV, hi, hiC, e⟩
    · rfl
  · obtain ⟨a, ha⟩ := h3 m t
    rw [show (Λ x).1 = (Λ (x.1, x.2)).1 from rfl, ha, Poly.at_add, Poly.at_smul, offCoef_padded hp c hc, mul_zero, add_zero]
  · obtain ⟨D'', h'', V'', hV'', hi, hiC, hm⟩ := hd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D'' = D' ∧ h'' = h') ∧ V'' = V' := by simpa [hV] using hV''.symm
    have := h4 i hi hiC m hm
    simpa only [Option.mem_def.1 hk, Option.elim_some] using this

theorem nth_tape {n : ℕ} (τ : ℕ → Fq) (y : ℕ) (hy : y < n) : nth (fun x : Fin n => τ x.val) y = τ y := nth_lt _ _ hy

theorem one_key (hp : p.Ok) {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches)
    (hk : b.sid.1 = .keygen) : ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      (∀ c, ¬ touches π b c → coord G c (Λ x) = coord G c x) ∧ Fact G H E π b x (Λ x) ∧ SameAtPadded G x (Λ x) := by
  obtain ⟨D, h, V, hV, -, l1, l2, -, -⟩ := hπ.head b hb
  rw [hV] at l1 l2
  have locks := clear_locksAt G H E l1 l2
  have hn : 2944 + 11544 ≤ size b.sid D := by
    by_contra hn
    have := (locks 0 0).1
    simp [clear, hk, programIn, hn, Plan.stop_run] at this
  have hclear (ω s1) : clear Γ H E ω b.sid D h s1 = batch (tapeClear ω b.sid.2 D h)
      (keyPrepare fun i => nth (fun y : Fin (size b.sid D) => tapeClear ω b.sid.2 D h y.val) (2944 + i)) (keyRest E) := by
    simp only [clear, hk, programIn, hn, if_true, keygen_eq]
    congr 2; funext i; rw [nth_tape _ _ (by have := i.isLt; omega)]
  obtain ⟨Θ, hΘ⟩ := redraw_key (Δ := Fin N → G.Draw) hn V
  obtain ⟨Λ, hΛ⟩ := lift_batch G H E hp hπ hb hV Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x
  obtain ⟨g1, g2⟩ := hΘ (fun y => tapeClear x.1 b.sid.2 D h y.val) x.2.1 x.2.2
  rw [show (x.2.1, x.2.2) = x.2 from rfl, ← h1] at g1 g2
  refine ⟨?_, fun D' h' V' hV' => ?_, h3⟩
  · rintro (m | _ | j) hc
    · exact congrArg Sum.inl (h2 m hc)
    · exact (hc hk).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (congrFun g1 j)
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  refine ⟨h4, fun s1 ht => ?_⟩
  have hp1 : (clear Γ H E (Λ x).1 b.sid D' h' s1).Pass V' := ⟨locks _ _, ht⟩
  rw [hclear] at hp1
  obtain ⟨g3, g4⟩ := g2 (keyRest E) (keyRest E) (pass_congr (fun y hy => nth_tape _ _ (by omega)) hp1)
  refine ⟨fun s2 => ?_, fun _ m hm => g4 m ?_, fun name w B e => by simp [hk] at e⟩
  · rw [hclear]; exact (pass_congr (fun y hy => (nth_tape _ _ (by omega)).symm) g3).2
  · rw [← hm, materialOf, hV]
    congr 3; funext i; exact nth_tape (n := size b.sid D') (tapeClear (Λ x).1 b.sid.2 D' h') (2944 + i.val) (by have := i.isLt; omega)

theorem one_sign (hp : p.Ok) {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {name w B₀}
    (hk : b.sid.1 = .sign name w B₀) : ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      (∀ c, ¬ touches π b c → coord G c (Λ x) = coord G c x) ∧ Fact G H E π b x (Λ x) ∧ SameAtPadded G x (Λ x) := by
  obtain ⟨D, h, V, hV, -, l1, l2, -, -⟩ := hπ.head b hb
  rw [hV] at l1 l2
  have locks := clear_locksAt G H E l1 l2
  have hn : 2944 ≤ size b.sid D := by
    by_contra hn
    have := (locks 0 0).1
    simp [clear, hk, programIn, hn, Plan.stop_run] at this
  obtain ⟨B, hB⟩ : ∃ B, B = min B₀ ((size b.sid D - 2944) / Γ.len) := ⟨_, rfl⟩
  have hBn : 2944 + Γ.len * B ≤ size b.sid D := by
    have := (Nat.mul_le_mul_left Γ.len (hB ▸ min_le_right _ _ : B ≤ (size b.sid D - 2944) / Γ.len)).trans (Nat.mul_div_le _ _)
    omega
  have hprep (τ : ℕ → Fq) : prepareAll Γ (E name.rho) B τ =
      prepareAll Γ (E name.rho) B (nth fun y : Fin (size b.sid D) => τ y.val) := by
    unfold prepareAll; congr 1
    refine List.map_congr_left fun a ha => ?_
    congr 1; funext i
    have := Nat.mul_le_mul_left Γ.len (Nat.succ_le_of_lt (List.mem_range.1 ha))
    have := i.isLt
    rw [nth_tape _ _ (by rw [Nat.mul_succ] at *; omega)]
  have hclear (ω s1) : ∃ k, clear Γ H E ω b.sid D h s1 = batch (tapeClear ω b.sid.2 D h)
      (prepareAll Γ (E name.rho) B (nth fun y : Fin (size b.sid D) => tapeClear ω b.sid.2 D h y.val)) k := by
    simp only [clear, hk, programIn, hn, if_true, sign_eq, ← hB, ← hprep]
    exact ⟨_, rfl⟩
  let S := slots Γ (E name.rho) B V
  have hS : S.Nodup := List.nodup_range.filter _
  let L : List (Fin N) := (List.finRange N).filter fun j => ∃ a, π.calls[j.val]? = some (b.sid, a) ∧ a < S.length
  let σ (j : Fin N) : ℕ := S.getD ((π.calls[j.val]?).elim 0 (·.2)) 0
  have hL (j) : j ∈ L ↔ ∃ a, π.calls[j.val]? = some (b.sid, a) ∧ a < S.length := by simp [L]
  have hσ (j : Fin N) (a) (ha : π.calls[j.val]? = some (b.sid, a)) (ha' : a < S.length) : σ j = S[a] := by
    simp only [σ, ha, Option.elim_some, List.getD_eq_getElem _ _ ha']
  obtain ⟨Θ, hΘ⟩ := redraw_sign G (K := KeyDraw) (E name.rho) hBn V L ((List.nodup_finRange N).filter _) σ
    (fun j hj => by
      obtain ⟨a, ha, ha'⟩ := (hL j).1 hj
      rw [hσ j a ha ha']
      exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem ha')).1)
    (fun j hj j' hj' e => by
      obtain ⟨a, ha, ha'⟩ := (hL j).1 hj
      obtain ⟨a', hb, hb'⟩ := (hL j').1 hj'
      rw [hσ j a ha ha', hσ j' a' hb hb', hS.getElem_inj_iff] at e
      subst e
      exact Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 ha).1 hπ.calls.1).1 (ha.trans hb.symm)))
  obtain ⟨Λ, hΛ⟩ := lift_batch G H E hp hπ hb hV Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x
  obtain ⟨g0, g1, g2⟩ := hΘ (fun y => tapeClear x.1 b.sid.2 D h y.val) x.2.1 x.2.2
  rw [show (x.2.1, x.2.2) = x.2 from rfl, ← h1] at g0 g1 g2
  refine ⟨?_, fun D' h' V' hV' => ?_, h3⟩
  · rintro (m | _ | j) hc
    · exact congrArg Sum.inl (h2 m hc)
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) g0
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (g1 j fun hj => hc (((hL j).1 hj).imp fun _ h => h.1))
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  refine ⟨h4, fun s1 ht => ?_⟩
  have hp1 : (clear Γ H E (Λ x).1 b.sid D' h' s1).Pass V' := ⟨locks _ _, ht⟩
  obtain ⟨k1, hk1⟩ := hclear (Λ x).1 s1
  rw [hk1] at hp1
  obtain ⟨g3, g4⟩ := g2 k1 k1 (pass_congr (fun y hy => nth_tape _ _ (by omega)) hp1)
  refine ⟨fun s2 => ?_, fun e => by simp [hk] at e, fun name' w' B' e j a hj r hr => ?_⟩
  · obtain ⟨k2, hk2⟩ := hclear x.1 s2
    rw [hk2]; exact (pass_congr (fun y hy => (nth_tape _ _ (by omega)).symm) g3).2
  · obtain ⟨rfl, rfl, rfl⟩ : name = name' ∧ w = w' ∧ B₀ = B' := by simpa [hk] using e
    have hw := walk_of_pass hp1
    have hr' : readyOf E (Λ x).1 b = readyIn (prepareAll Γ (E name.rho) B
        (nth fun y : Fin (size b.sid D') => tapeClear (Λ x).1 b.sid.2 D' h' y.val)).run.2 := by
      rw [← hprep] at hw ⊢
      unfold prepareAll at hw ⊢
      simp only [readyOf, hk, hV, ← hB, hw, Option.getD_some, readyIn]
      congr 1; funext c; cases c <;> rfl
    rw [Option.mem_def, hr'] at hr
    obtain ⟨sl, hs1, hs2⟩ := slot_of_ready G _ _ _ V' hw a r hr
    obtain ⟨ha', hs3⟩ := List.getElem?_eq_some_iff.1 hs1
    refine g4 j ((hL j).2 ⟨a, hj, ha'⟩) r ?_
    rw [hσ j a hj ha', ← hs2, ← hs3]

theorem thetaExists : ThetaExists := by
  intro p Γ G H E N π hp hπ
  have hkey : ∀ b ∈ π.batches, b.sid.1 = .keygen → b = π.key := fun b hb e => by
    rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · obtain ⟨_, _, _, e'⟩ := hπ.uses b hb
      simp [e] at e'
  obtain ⟨Θ, hΘ⟩ := exists_compose (T := fun _ => Rows p (Poly p) ⊕ KeyDraw ⊕ G.Draw) (coord G) (touches π) (Fact G H E π)
    (SameAtPadded G) (fun _ _ _ _ _ => rfl) (fun x y z h h' m t c hc => (h' m t c hc).trans (h m t c hc)) π.batches
    (List.Nodup.of_map _ hπ.nodup)
    (by
      rintro b hb b' hb' (m | _ | j) h h'
      · obtain ⟨i, h⟩ := h; obtain ⟨i', h'⟩ := h'
        exact (hπ.apart b hb b' hb' i i' m h h').1
      · exact (hkey b hb h).trans (hkey b' hb' h').symm
      · obtain ⟨a, h⟩ := h; obtain ⟨a', h'⟩ := h'
        exact List.inj_on_of_nodup_map hπ.nodup hb hb' (congrArg Prod.fst (Option.some.inj (h.symm.trans h'))))
    (fun b hb x x' y y' e e' hf D h V hV => by
      obtain ⟨D', h', V', hV', -, -, -, hh, hc⟩ := hπ.head b hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
      have ht {x y : Draws p G N} (e : ∀ c, touches π b c → coord G c x = coord G c y) :
          tapeClear x.1 b.sid.2 D' h' = tapeClear y.1 b.sid.2 D' h' := tapeClear_congr hc fun i hi hiC => by
        obtain ⟨-, m, hm, -⟩ := hh i hi hiC
        exact ⟨m, hm, Sum.inl.inj (e (.inl m) ⟨i, _, _, _, hV, hi, hiC, hm⟩)⟩
      obtain ⟨f1, f2⟩ := hf D' h' V' hV
      refine ⟨fun i m hd k hk => ?_, fun s1 h1 => ?_⟩
      · rw [← Sum.inl.inj (e (.inl m) ⟨i, hd⟩), ← Sum.inl.inj (e' (.inl m) ⟨i, hd⟩)]; exact f1 i m hd k hk
      have hm : materialOf y'.1 b = materialOf x'.1 b := by simp only [materialOf, hV, ht e']
      have hr : readyOf (Γ := Γ) E y'.1 b = readyOf E x'.1 b := by
        unfold readyOf; rw [hV]; cases b.sid.1 <;> simp only [ht e']
      obtain ⟨f3, f4, f5⟩ := f2 s1 (by rw [clear, ht e']; exact h1)
      refine ⟨fun s2 => by rw [clear, ← ht e]; exact f3 s2, fun hk m hm' => ?_, fun name w B hk j a hj r hr' => ?_⟩
      · rw [← Sum.inl.inj (Sum.inr.inj (e (.inr (.inl ())) hk))]; exact f4 hk m (hm ▸ hm')
      · rw [← Sum.inr.inj (Sum.inr.inj (e (.inr (.inr j)) ⟨a, hj⟩))]; exact f5 name w B hk j a hj r (hr ▸ hr'))
    (fun b hb => by
      cases hk : b.sid.1 with
      | keygen => exact one_key G H E hp hπ hb hk
      | sign name w B => exact one_sign G H E hp hπ hb hk)
  refine ⟨Θ, fun x => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΘ x
  refine ⟨fun m hm => Sum.inl.inj (h1 (.inl m) fun b hb ⟨i, hi⟩ => hm b hb i hi), h3,
    fun b hb D h V hV => (h2 b hb D h V hV).1, fun b hb D h V s1 hV ht => ((h2 b hb D h V hV).2 s1 ht).1, fun ht hs => ?_,
    fun b hb ht name w B hk => ?_⟩
  · obtain ⟨D, h, V, hV, -⟩ := hπ.head _ (.head _)
    rw [hV] at ht
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    rw [hm, ((h2 _ (.head _) D h V hV).2 _ ht).2.1 hπ.key m hm]
  · obtain ⟨D, h, V, hV, -⟩ := hπ.head b (.tail _ hb)
    rw [hV] at ht
    exact ((h2 b (.tail _ hb) D h V hV).2 _ ht).2.2 name w B hk
end Gyre.Engine
