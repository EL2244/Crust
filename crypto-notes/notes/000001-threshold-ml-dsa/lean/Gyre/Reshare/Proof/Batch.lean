import Gyre.Reshare.Proof.Lift
import Gyre.Reshare.Proof.Padded
import Gyre.Reshare.Proof.CarryDefs
import Gyre.Engine.Proof.Batch
/-! # The bijection of one key generation or signing batch, on coins -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
open Gyre.Engine (nth_lt keygen_eq sign_eq redraw_key redraw_sign pass_congr walk_of_pass slots slot_of_ready)
variable {p : Setup} {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) {N : ℕ}

abbrev Draws (p : Setup) {Γ : Suite} (G : Γ.Good) (N : ℕ) := Coins p × KeyDraw × (Fin N → G.Draw)
/-- What the bijection of the batch `b` gives, from `x` to `x'`. -/
def Fact (π : Record p) (b : Used p) (x x' : Draws p G N) : Prop := ∀ D h V, b.view = .dealt D h :: V →
  (∀ i m, b.Deals i m → ∀ k ∈ h i, header (rowsOf b.sid) (dealt x'.1 b.sid.1.com m) k.gamma = header (rowsOf b.sid) (dealt x.1 b.sid.1.com m) k.gamma) ∧
  (∀ i m, b.Deals i m → ∀ t, ∀ c ∈ b.sid.1.com.padded,
    b.sid.1.com.at (dealt x'.1 b.sid.1.com m t) c = b.sid.1.com.at (dealt x.1 b.sid.1.com m t) c) ∧
  ∀ s1, (clear Γ H E x'.1 b.sid D h s1).True V → (∀ s2, (clear Γ H E x.1 b.sid D h s2).True V) ∧
    (b.sid.1.name = none → ∀ m, materialOf x'.1 b = some m → m = x.2.1.material) ∧
    ∀ name w B, b.sid.1.kind = .sign name w B → ∀ (j : Fin N) a, π.calls[j.val]? = some (b.sid, a) →
      ∀ r ∈ (readyOf E x'.1 b)[a]?, r = G.ready (E name.key.1) (Γ.pub r) (x.2.2 j)
def coord : ℕ ⊕ Unit ⊕ Fin N → Draws p G N → Rows p (Poly p) ⊕ KeyDraw ⊕ G.Draw
  | .inl m, x => .inl (x.1.of m) | .inr (.inl _), x => .inr (.inl x.2.1) | .inr (.inr j), x => .inr (.inr (x.2.2 j))
def touches (π : Record p) (b : Used p) : ℕ ⊕ Unit ⊕ Fin N → Prop
  | .inl m => ∃ i, b.Deals i m | .inr (.inl _) => b.sid.1.name = none | .inr (.inr j) => ∃ a, π.calls[j.val]? = some (b.sid, a)

theorem tapePoly_congr {ω ω' : Coins p} {sid : Sid p} {D : Finset (Party p)} {h : Party p → Option (Header p)}
    (hc : ∀ i ∈ D, i ∈ p.C → ∃ k ∈ h i, k.points.isSome) (hh : ∀ i ∈ D, i ∉ p.C → ∃ m ∈ sid.2 i, ω.of m = ω'.of m) :
    tapePoly ω sid D h = tapePoly ω' sid D h := by
  funext x
  simp only [tapePoly]
  refine sum_congr rfl fun i hi => ?_
  congr 2; funext t
  by_cases hiC : i ∈ p.C
  · obtain ⟨k, hk, hk'⟩ := hc i hi hiC
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk'
    simp only [rowPoly, Option.mem_def.1 hk, hv, Option.bind_some, Option.map_some]
  · obtain ⟨m, hm, he⟩ := hh i hi hiC
    have : dealt ω sid.1.com m = dealt ω' sid.1.com m := by funext t; simp only [dealt, he]
    simp only [rowPoly, Option.mem_def.1 hm, Option.getD_some, this]
theorem tapeClear_congr {ω ω' : Coins p} {sid : Sid p} {D : Finset (Party p)} {h : Party p → Option (Header p)}
    (hc : ∀ i ∈ D, i ∈ p.C → ∃ k ∈ h i, k.points.isSome) (hh : ∀ i ∈ D, i ∉ p.C → ∃ m ∈ sid.2 i, ω.of m = ω'.of m) :
    tapeClear ω sid D h = tapeClear ω' sid D h := by
  funext x; simp only [tapeClear, tapePoly_congr hc hh]

include G in
theorem clear_locksAt {sid : Sid p} {D h} {V : View p} (h1 : (skeleton Γ H E sid (.dealt D h :: V)).2 = true)
    (h2 : (skeleton Γ H E sid (List.dropLast (.dealt D h :: V))).2 = false) (ω s1) : (clear Γ H E ω sid D h s1).LocksAt V := by
  rw [skeleton_clear G H E ω sid D h s1] at h1
  cases V with
  | nil => simp [Plan.run_nil] at h1
  | cons e V =>
    rw [List.dropLast_cons_cons, skeleton_clear G H E ω sid D h s1] at h2
    exact ⟨h1, h2⟩

/-- The shifts of a batch of the record, on coins. -/
theorem batch_section {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {D h V}
    (hV : b.view = .dealt D h :: V) : ∃ sh : (Fin (size b.sid D) → Fq) →+ Coins p, ∀ e (ω : Coins p),
      (fun x : Fin (size b.sid D) => tapeClear (ω + sh e) b.sid D h x.val) =
        (fun x : Fin (size b.sid D) => tapeClear ω b.sid D h x.val) + e ∧
      (∀ m, (¬ ∃ i, b.Deals i m) → (ω + sh e).of m = ω.of m) ∧
      (∀ i m, b.Deals i m → ∀ k ∈ h i,
        header (rowsOf b.sid) (dealt (ω + sh e) b.sid.1.com m) k.gamma = header (rowsOf b.sid) (dealt ω b.sid.1.com m) k.gamma) ∧
      ∀ m t, ∀ c ∈ b.sid.1.com.padded,
        b.sid.1.com.at (dealt (ω + sh e) b.sid.1.com m t) c = b.sid.1.com.at (dealt ω b.sid.1.com m t) c := by
  obtain ⟨D', h', V', hV', hT, hD, -, -, hh, hc⟩ := hπ.head b hb
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  obtain ⟨hok, hfit, -⟩ := hπ.fit b hb
  obtain ⟨sh, hsh⟩ := exists_section b.sid hok.1 hfit.com D' h' hD
    (fun i hi hiC => by
      obtain ⟨⟨k, hk, hk'⟩, hm⟩ := hh i hi hiC
      exact ⟨by simp [Option.mem_def.1 hk, hk'], hm⟩) hc
    (fun i hi j hj hiC hjC e => by
      obtain ⟨-, m, hm, -⟩ := hh i hi hiC
      exact (hπ.apart b hb b hb i j m ⟨_, _, _, hV, hi, hiC, hm⟩ ⟨_, _, _, hV, hj, hjC, e ▸ hm⟩).2)
    (fun i => (h' i).elim 0 (·.gamma))
  refine ⟨sh, fun e ω => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsh e
  refine ⟨h1 ω, fun m hm => ?_, fun i m hd k hk => ?_, fun m t c hc => ?_⟩
  · rw [Engine.Coins.of_add, h2 m fun i hi hiC e => hm ⟨i, _, _, _, hV, hi, hiC, e⟩, add_zero]
  · obtain ⟨D'', h'', V'', hV'', hi, hiC, hm⟩ := hd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D'' = D' ∧ h'' = h') ∧ V'' = V' := by simpa [hV] using hV''.symm
    have := h4 ω i hi hiC m hm
    simpa only [Option.mem_def.1 hk, Option.elim_some] using this
  · obtain ⟨a, ha⟩ := h3 m t
    rw [dealt_shift hok.1 hfit.com (ω := ω) (a := a) (by rw [Engine.Coins.of_add, Pi.add_apply, ha]), Committee.at_add,
      Committee.at_smul, Committee.offCoef_at hok.1 hfit.com, Committee.offPoly_padded hok.1 hfit.com hc, mul_zero, add_zero]
/-- A bijection on the extracted values of a batch, lifted to all coins and draws. -/
theorem lift_batch {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {D h V}
    (hV : b.view = .dealt D h :: V)
    (Θ : (Fin (size b.sid D) → Fq) × KeyDraw × (Fin N → G.Draw) ≃ (Fin (size b.sid D) → Fq) × KeyDraw × (Fin N → G.Draw)) :
    ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      ((fun y => tapeClear (Λ x).1 b.sid D h y.val), (Λ x).2) = Θ (fun y => tapeClear x.1 b.sid D h y.val, x.2) ∧
      (∀ m, (¬ ∃ i, b.Deals i m) → (Λ x).1.of m = x.1.of m) ∧
      (∀ i m, b.Deals i m → ∀ t, ∀ c ∈ b.sid.1.com.padded,
        b.sid.1.com.at (dealt (Λ x).1 b.sid.1.com m t) c = b.sid.1.com.at (dealt x.1 b.sid.1.com m t) c) ∧
      ∀ i m, b.Deals i m → ∀ k ∈ h i,
        header (rowsOf b.sid) (dealt (Λ x).1 b.sid.1.com m) k.gamma = header (rowsOf b.sid) (dealt x.1 b.sid.1.com m) k.gamma := by
  obtain ⟨sh, hsh⟩ := batch_section H E hπ hb hV
  obtain ⟨Λ, hΛ⟩ := Engine.exists_lift (fun (ω : Coins p) (x : Fin (size b.sid D)) => tapeClear ω b.sid D h x.val) sh
    (fun ω e => (hsh e ω).1) Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, e, he⟩ := hΛ x.1 x.2
  have he' : (Λ x).1 = x.1 + sh e := he
  obtain ⟨-, g2, g3, g4⟩ := hsh e x.1
  exact ⟨h1, he' ▸ g2, fun i m _ => he' ▸ g4 m, he' ▸ g3⟩

theorem nth_tape {n : ℕ} (τ : ℕ → Fq) (y : ℕ) (hy : y < n) : nth (fun x : Fin n => τ x.val) y = τ y := nth_lt _ _ hy

theorem one_key {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches)
    {c₀} (hk : b.sid.1.kind = .keygen c₀) : ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      (∀ c, ¬ touches π b c → coord G c (Λ x) = coord G c x) ∧ Fact G H E π b x (Λ x) ∧ True := by
  obtain ⟨D, h, V, hV, -, -, l1, l2, -, -⟩ := hπ.head b hb
  rw [hV] at l1 l2
  have locks := clear_locksAt G H E l1 l2
  have hn : 2944 + 11544 ≤ size b.sid D := by
    by_contra hn
    have := (locks 0 0).1
    simp [clear, hk, program, hn, Plan.stop_run] at this
  have hclear (ω s1) : clear Γ H E ω b.sid D h s1 = batch (tapeClear ω b.sid D h)
      (keyPrepare fun i => nth (fun y : Fin (size b.sid D) => tapeClear ω b.sid D h y.val) (2944 + i)) (keyRest E) := by
    simp only [clear, hk, program, hn, if_true, keygen_eq]
    congr 2; funext i; rw [nth_tape _ _ (by have := i.isLt; omega)]
  obtain ⟨Θ, hΘ⟩ := redraw_key (Δ := Fin N → G.Draw) hn V
  obtain ⟨Λ, hΛ⟩ := lift_batch G H E hπ hb hV Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x
  obtain ⟨g1, g2⟩ := hΘ (fun y => tapeClear x.1 b.sid D h y.val) x.2.1 x.2.2
  rw [show (x.2.1, x.2.2) = x.2 from rfl, ← h1] at g1 g2
  refine ⟨?_, fun D' h' V' hV' => ?_, trivial⟩
  · rintro (m | _ | j) hc
    · exact congrArg Sum.inl (h2 m hc)
    · exact (hc (by simp only [touches, Task.name, hk])).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (congrFun g1 j)
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  refine ⟨h4, h3, fun s1 ht => ?_⟩
  have hp1 : (clear Γ H E (Λ x).1 b.sid D' h' s1).Pass V' := ⟨locks _ _, ht⟩
  rw [hclear] at hp1
  obtain ⟨g3, g4⟩ := g2 (keyRest E) (keyRest E) (pass_congr (fun y hy => nth_tape _ _ (by omega)) hp1)
  refine ⟨fun s2 => ?_, fun _ m hm => g4 m ?_, fun name w B e => by simp [hk] at e⟩
  · rw [hclear]; exact (pass_congr (fun y hy => (nth_tape _ _ (by omega)).symm) g3).2
  · rw [← hm, materialOf, hV]
    congr 3; funext i; exact nth_tape (n := size b.sid D') (tapeClear (Λ x).1 b.sid D' h') (2944 + i.val) (by have := i.isLt; omega)

theorem one_sign {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {name w B₀}
    (hk : b.sid.1.kind = .sign name w B₀) : ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      (∀ c, ¬ touches π b c → coord G c (Λ x) = coord G c x) ∧ Fact G H E π b x (Λ x) ∧ True := by
  obtain ⟨D, h, V, hV, -, -, l1, l2, -, -⟩ := hπ.head b hb
  rw [hV] at l1 l2
  have locks := clear_locksAt G H E l1 l2
  have hn : 2944 ≤ size b.sid D := by
    by_contra hn
    have := (locks 0 0).1
    simp [clear, hk, program, hn, Plan.stop_run] at this
  obtain ⟨B, hB⟩ : ∃ B, B = min B₀ ((size b.sid D - 2944) / Γ.len) := ⟨_, rfl⟩
  have hBn : 2944 + Γ.len * B ≤ size b.sid D := by
    have := (Nat.mul_le_mul_left Γ.len (hB ▸ min_le_right _ _ : B ≤ (size b.sid D - 2944) / Γ.len)).trans (Nat.mul_div_le _ _)
    omega
  have hprep (τ : ℕ → Fq) : prepareAll Γ (E name.key.1) B τ =
      prepareAll Γ (E name.key.1) B (nth fun y : Fin (size b.sid D) => τ y.val) := by
    unfold prepareAll; congr 1
    refine List.map_congr_left fun a ha => ?_
    congr 1; funext i
    have := Nat.mul_le_mul_left Γ.len (Nat.succ_le_of_lt (List.mem_range.1 ha))
    have := i.isLt
    rw [nth_tape _ _ (by rw [Nat.mul_succ] at *; omega)]
  have hclear (ω s1) : ∃ k, clear Γ H E ω b.sid D h s1 = batch (tapeClear ω b.sid D h)
      (prepareAll Γ (E name.key.1) B (nth fun y : Fin (size b.sid D) => tapeClear ω b.sid D h y.val)) k := by
    simp only [clear, hk, program, hn, if_true, sign_eq, ← hB, ← hprep]
    exact ⟨_, rfl⟩
  let S := slots Γ (E name.key.1) B V
  have hS : S.Nodup := List.nodup_range.filter _
  let L : List (Fin N) := (List.finRange N).filter fun j => ∃ a, π.calls[j.val]? = some (b.sid, a) ∧ a < S.length
  let σ (j : Fin N) : ℕ := S.getD ((π.calls[j.val]?).elim 0 (·.2)) 0
  have hL (j) : j ∈ L ↔ ∃ a, π.calls[j.val]? = some (b.sid, a) ∧ a < S.length := by simp [L]
  have hσ (j : Fin N) (a) (ha : π.calls[j.val]? = some (b.sid, a)) (ha' : a < S.length) : σ j = S[a] := by
    simp only [σ, ha, Option.elim_some, List.getD_eq_getElem _ _ ha']
  obtain ⟨Θ, hΘ⟩ := redraw_sign G (K := KeyDraw) (E name.key.1) hBn V L ((List.nodup_finRange N).filter _) σ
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
  obtain ⟨Λ, hΛ⟩ := lift_batch G H E hπ hb hV Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x
  obtain ⟨g0, g1, g2⟩ := hΘ (fun y => tapeClear x.1 b.sid D h y.val) x.2.1 x.2.2
  rw [show (x.2.1, x.2.2) = x.2 from rfl, ← h1] at g0 g1 g2
  refine ⟨?_, fun D' h' V' hV' => ?_, trivial⟩
  · rintro (m | _ | j) hc
    · exact congrArg Sum.inl (h2 m hc)
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) g0
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (g1 j fun hj => hc (((hL j).1 hj).imp fun _ h => h.1))
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  refine ⟨h4, h3, fun s1 ht => ?_⟩
  have hp1 : (clear Γ H E (Λ x).1 b.sid D' h' s1).Pass V' := ⟨locks _ _, ht⟩
  obtain ⟨k1, hk1⟩ := hclear (Λ x).1 s1
  rw [hk1] at hp1
  obtain ⟨g3, g4⟩ := g2 k1 k1 (pass_congr (fun y hy => nth_tape _ _ (by omega)) hp1)
  refine ⟨fun s2 => ?_, fun e => by simp [Task.name, hk] at e, fun name' w' B' e j a hj r hr => ?_⟩
  · obtain ⟨k2, hk2⟩ := hclear x.1 s2
    rw [hk2]; exact (pass_congr (fun y hy => (nth_tape _ _ (by omega)).symm) g3).2
  · obtain ⟨rfl, rfl, rfl⟩ : name = name' ∧ w = w' ∧ B₀ = B' := by simpa [hk] using e
    have hw := walk_of_pass hp1
    have hr' : readyOf E (Λ x).1 b = readyIn (prepareAll Γ (E name.key.1) B
        (nth fun y : Fin (size b.sid D') => tapeClear (Λ x).1 b.sid D' h' y.val)).run.2 := by
      rw [← hprep] at hw ⊢
      unfold prepareAll at hw ⊢
      simp only [readyOf, hk, hV, ← hB, hw, Option.getD_some, readyIn]
      congr 1; funext c; cases c <;> rfl
    rw [Option.mem_def, hr'] at hr
    obtain ⟨sl, hs1, hs2⟩ := slot_of_ready G _ _ _ V' hw a r hr
    obtain ⟨ha', hs3⟩ := List.getElem?_eq_some_iff.1 hs1
    refine g4 j ((hL j).2 ⟨a, hj, ha'⟩) r ?_
    rw [hσ j a hj ha', ← hs2, ← hs3]

theorem readyOf_eq (ω : Coins p) {b : Used p} {name : Name p} {w B : ℕ} (hk : b.sid.1.kind = .sign name w B) {D h} {V₀ : View p}
    (hV : b.view = .dealt D h :: V₀) : readyOf (Γ := Γ) E ω b = readyIn ((walk (prepareAll Γ (E name.key.1)
      (min B ((size b.sid D - 2944) / Γ.len)) (tapeClear ω b.sid D h)) V₀).getD []) := by
  unfold readyOf readyIn prepareAll
  simp only [hk, hV]
  congr 1; funext c; cases c <;> rfl
end Gyre.Reshare
