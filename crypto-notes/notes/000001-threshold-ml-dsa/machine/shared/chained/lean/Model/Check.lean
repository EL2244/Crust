import Model.Moves
import Model.Fields
set_option linter.unusedSectionVars false
namespace MM
open Lean.Grind

namespace Dealt
variable {F E ι Val Ω V : Type} [Field F] [Field E] [DecidableEq ι] (A : Dealt F ι Val Ω V)

open Classical in
noncomputable def coinAmt (X : Ext F E) (coin : Nat → Val) (δ : E) (n : Val) : F :=
  lsum (List.range X.dim) fun k => if coin k = n then X.coord δ k else 0

noncomputable def coinAct (X : Ext F E) (coin : Nat → Val) (δ : E) : Ω → Ω := A.shift (A.mv (coinAmt X coin δ))

theorem coinAmt_other (X : Ext F E) (coin : Nat → Val) (δ : E) {n : Val} (hn : ¬ ∃ k, k < X.dim ∧ coin k = n) :
    coinAmt X coin δ n = 0 :=
  lsum_eq_zero fun k hk => if_neg fun e => hn ⟨k, List.mem_range.1 hk, e⟩

theorem coinAmt_coin (X : Ext F E) {coin : Nat → Val}
    (hc : ∀ k k', k < X.dim → k' < X.dim → coin k = coin k' → k = k') (δ : E) {k : Nat} (hk : k < X.dim) :
    coinAmt X coin δ (coin k) = X.coord δ k := by
  unfold coinAmt
  rw [lsum_single List.nodup_range (List.mem_range.2 hk), if_pos rfl]
  intro k' hk' hne
  exact if_neg fun e => hne (hc k' k (List.mem_range.1 hk') hk e)

theorem coinAct_inj (X : Ext F E) (coin : Nat → Val) (δ : E) (a b : Ω)
    (h : A.coinAct X coin δ a = A.coinAct X coin δ b) : a = b := A.shift_inj _ a b h

theorem Blind.coinAct {A : Dealt F ι Val Ω V} {α : Type} {g : Ω → α} {X : Ext F E} {coin : Nat → Val}
    (h : A.Blind (fun n => ∃ k, k < X.dim ∧ coin k = n) g) (δ : E) (ω : Ω) : g (A.coinAct X coin δ ω) = g ω :=
  h _ (A.adm_mv _) (A.mv_supp fun _ hn => coinAmt_other X coin δ hn) ω

theorem Moves.coinAct {A : Dealt F ι Val Ω V} {sh : Ω → Val → ι → F} {X : Ext F E} {coin : Nat → Val}
    (h : A.Moves (fun n => ∃ k, k < X.dim ∧ coin k = n) sh) (δ : E) (ω : Ω) (n : Val) :
    ∀ j ∈ A.good n, sh (A.coinAct X coin δ ω) n j = sh ω n j + A.mv (coinAmt X coin δ) n (A.pt j) :=
  h _ (A.adm_mv _) (A.mv_supp fun _ hn => coinAmt_other X coin δ hn) ω n

theorem Moves.secret_other {A : Dealt F ι Val Ω V} {sh : Ω → Val → ι → F} {X : Ext F E} {coin : Nat → Val}
    (h : A.Moves (fun n => ∃ k, k < X.dim ∧ coin k = n) sh) (δ : E) (ω : Ω) {n : Val}
    (hn : ¬ ∃ k, k < X.dim ∧ coin k = n) : A.secretOf (sh (A.coinAct X coin δ ω)) n = A.secretOf (sh ω) n := by
  rw [A.secretOf_move (A.adm_mv _) (h.coinAct δ ω n), A.mv_zero, coinAmt_other X coin δ hn]; grind

theorem Moves.cons_coinAct {A : Dealt F ι Val Ω V} {sh : Ω → Val → ι → F} {X : Ext F E} {coin : Nat → Val}
    (h : A.Moves (fun n => ∃ k, k < X.dim ∧ coin k = n) sh) (δ : E) (ω : Ω) (n : Val) :
    A.ConsOf (sh (A.coinAct X coin δ ω)) n ↔ A.ConsOf (sh ω) n := A.consOf_move (A.adm_mv _) (h.coinAct δ ω n)

def coinVal (X : Ext F E) (coin : Nat → Val) (s : Val → ι → F) : E := X.ofCoords fun k => A.secretOf s (coin k)

theorem Moves.coinVal {A : Dealt F ι Val Ω V} {sh : Ω → Val → ι → F} {X : Ext F E} {coin : Nat → Val}
    (h : A.Moves (fun n => ∃ k, k < X.dim ∧ coin k = n) sh)
    (hc : ∀ k k', k < X.dim → k' < X.dim → coin k = coin k' → k = k') (δ : E) (ω : Ω) :
    A.coinVal X coin (sh (A.coinAct X coin δ ω)) = A.coinVal X coin (sh ω) + δ := by
  unfold Dealt.coinVal
  rw [X.ofCoords_congr (c' := fun k => A.secretOf (sh ω) (coin k) + X.coord δ k) fun k hk => by
    rw [A.secretOf_move (A.adm_mv _) (h.coinAct δ ω _), A.mv_zero, coinAmt_coin X hc δ hk],
    X.ofCoords_add, X.ofCoords_coord]

theorem opens_coin (X : Ext F E) {coin : Nat → Val} {d : Nat} {D H : List ι} (hH : H ⊆ D) (s : Val → ι → F)
    (hc : ∀ k, k < X.dim → A.good (coin k) = H ∧ A.deg (coin k) = d) {γ : E}
    (h : Opens (fun i => X.emb (A.pt i)) d D H (fun i => X.ofCoords fun k => s (coin k) i) γ) :
    γ = A.coinVal X coin s ∧ ∀ k, k < X.dim → A.ConsOf s (coin k) := by
  have h1 := (X.fit_iff A.pt d H _ γ).1 (h.fit hH)
  have h2 : ∀ k, k < X.dim → Fit A.pt (A.deg (coin k)) (A.good (coin k)) (s (coin k)) (X.coord γ k) := fun k hk => by
    rw [(hc k hk).1, (hc k hk).2]
    exact (h1 k hk).congr fun i _ => (X.coord_ofCoords (fun k => s (coin k) i) k hk).symm
  refine ⟨?_, fun k hk => (h2 k hk).cons⟩
  unfold Dealt.coinVal
  rw [X.ofCoords_congr fun k hk => (A.fit_eq_secretOf (h2 k hk)).symm, X.ofCoords_coord]

end Dealt

section Comb
variable {F E ι Val Ω V : Type} [Field F] [Field E] [DecidableEq ι]

theorem syn_add (pt : ι → E) (H0 : List ι) (u v : ι → E) (j : ι) :
    syn pt H0 (fun i => u i + v i) j = syn pt H0 u j + syn pt H0 v j := by
  unfold syn; rw [interp_add]; grind

theorem syn_smul (pt : ι → E) (H0 : List ι) (c : E) (u : ι → E) (j : ι) :
    syn pt H0 (fun i => c * u i) j = c * syn pt H0 u j := by
  unfold syn; rw [interp_smul]; grind

theorem syn_lsum {κ : Type} (pt : ι → E) (H0 : List ι) (l : List κ) (u : κ → ι → E) (j : ι) :
    syn pt H0 (fun i => lsum l fun k => u k i) j = lsum l fun k => syn pt H0 (u k) j := by
  unfold syn; rw [interp_lsum, lsum_sub]

theorem syn_comb (X : Ext F E) (blind : Nat → Val) (n : Nat) (vals : Nat → Val) (γ : E) (pt : ι → F) (H0 : List ι)
    (sh : Val → ι → F) (j : ι) :
    syn (fun i => X.emb (pt i)) H0 (fun i => comb X blind n vals γ fun m => sh m i) j
      = comb X blind n vals γ fun m => syn pt H0 (sh m) j := by
  unfold comb Ext.ofCoords
  rw [syn_add, syn_lsum, syn_lsum]
  congr 1
  · apply lsum_congr; intro k _
    rw [X.hom.syn, CommSemiring.mul_comm, ← syn_smul]
    congr 1; funext i; grind
  · apply lsum_congr; intro t _
    rw [syn_smul, X.hom.syn]

theorem comb_count [FinT E] (X : Ext F E) (blind : Nat → Val) (n : Nat) (vals : Nat → Val) {pt : ι → F} {d : Nat}
    {H : List ι} (hH : Distinct pt H) (hl : d + 1 ≤ H.length) (σ : Val → ι → F) (sh : E → Val → ι → F)
    (hσ : ∀ γ m, ((∃ t, t < n ∧ vals t = m) ∨ ∃ k, k < X.dim ∧ blind k = m) →
      ∀ j ∈ H, syn pt (H.take (d + 1)) (sh γ m) j = σ m j)
    (hbad : (∃ t, t < n ∧ ∃ j ∈ H, σ (vals t) j ≠ 0) ∨ ∃ k, k < X.dim ∧ ∃ j ∈ H, σ (blind k) j ≠ 0) :
    cnt (fun γ => Cons (fun i => X.emb (pt i)) d H fun i => comb X blind n vals γ fun m => sh γ m i) ≤ n := by
  have hlen : (H.take (d + 1)).length = d + 1 := by rw [List.length_take]; omega
  have key : ∀ γ, (Cons (fun i => X.emb (pt i)) d H fun i => comb X blind n vals γ fun m => sh γ m i) →
      ∀ j ∈ H, X.ofCoords (fun k => σ (blind k) j) +
        lsum (List.range n) (fun t => γ ^ (t + 1) * X.emb (σ (vals t) j)) = 0 := by
    intro γ h j hj
    have h1 := (cons_iff_syn (X.hom.distinct (hH.take (d + 1))) hlen (List.take_subset _ _) _).1 h j hj
    rw [syn_comb] at h1
    unfold comb at h1
    rw [X.ofCoords_congr (c' := fun k => σ (blind k) j) fun k hk => hσ γ _ (Or.inr ⟨k, hk, rfl⟩) j hj,
      lsum_congr (g := fun t => γ ^ (t + 1) * X.emb (σ (vals t) j)) fun t ht => by
        dsimp only; rw [hσ γ _ (Or.inl ⟨t, List.mem_range.1 ht, rfl⟩) j hj]] at h1
    exact h1
  by_cases hv : ∃ t, t < n ∧ ∃ j ∈ H, σ (vals t) j ≠ 0
  · obtain ⟨t, ht, j, hj, hne⟩ := hv
    exact Nat.le_trans (cnt_mono fun γ h => key γ h j hj)
      (cnt_comb_le n _ (fun t => X.emb (σ (vals t) j)) ⟨t, ht, X.hom.ne_zero hne⟩)
  · obtain ⟨k, hk, j, hj, hne⟩ := hbad.resolve_left hv
    rw [cnt_eq_zero]
    · exact Nat.zero_le _
    · intro γ h
      have h1 := key γ h j hj
      rw [lsum_eq_zero fun t ht => by
        have : σ (vals t) j = 0 := Classical.byContradiction fun e => hv ⟨t, List.mem_range.1 ht, j, hj, e⟩
        rw [this, X.hom.zero]; grind] at h1
      apply hne
      apply X.indep (fun k => σ (blind k) j) _ k hk
      unfold Ext.ofCoords at h1
      grind

theorem comb_sound [FinT Ω] [FinT E] (A : Dealt F ι Val Ω V) (X : Ext F E) {coin : Nat → Val}
    (hc : ∀ k k', k < X.dim → k' < X.dim → coin k = coin k' → k = k')
    {sh : Ω → Val → ι → F} (hsh : A.Moves (fun n => ∃ k, k < X.dim ∧ coin k = n) sh)
    (blind : Nat → Val) (n : Nat) (vals : Nat → Val) {d : Nat} {H : List ι}
    (hH : Distinct A.pt H) (hl : d + 1 ≤ H.length)
    (hv : ∀ t, t < n → A.good (vals t) = H ∧ A.deg (vals t) = d)
    (hb : ∀ k, k < X.dim → A.good (blind k) = H ∧ A.deg (blind k) = d)
    (Ev : Ω → Prop) (hEv : ∀ δ ω, Ev (A.coinAct X coin δ ω) ↔ Ev ω)
    (hbad : ∀ ω, Ev ω → (∃ t, t < n ∧ ¬ A.ConsOf (sh ω) (vals t)) ∨ ∃ k, k < X.dim ∧ ¬ A.ConsOf (sh ω) (blind k)) :
    cnt (fun ω => Ev ω ∧ Cons (fun i => X.emb (A.pt i)) d H
      fun i => comb X blind n vals (A.coinVal X coin (sh ω)) fun m => sh ω m i) * card E ≤ n * cnt Ev := by
  apply averaging_on _ Ev (A.coinAct X coin) (A.coinAct_inj X coin) hEv
  intro ω hω
  have hlen : (H.take (d + 1)).length = d + 1 := by rw [List.length_take]; omega
  have hgd : ∀ m, ((∃ t, t < n ∧ vals t = m) ∨ ∃ k, k < X.dim ∧ blind k = m) → A.good m = H ∧ A.deg m = d := by
    rintro m (⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact hv t ht
    · exact hb k hk
  have hsyn : ∀ m, A.good m = H ∧ A.deg m = d → ¬ A.ConsOf (sh ω) m →
      ∃ j ∈ H, syn A.pt (H.take (d + 1)) (sh ω m) j ≠ 0 := by
    intro m hm hn
    apply Classical.byContradiction
    intro h
    apply hn
    unfold Dealt.ConsOf
    rw [hm.1, hm.2, cons_iff_syn (hH.take (d + 1)) hlen (List.take_subset _ _)]
    intro j hj
    exact Classical.byContradiction fun e => h ⟨j, hj, e⟩
  simp only [hsh.coinVal hc]
  have := comb_count X blind n vals hH hl (fun m j => syn A.pt (H.take (d + 1)) (sh ω m) j)
    (fun γ m i => sh (A.coinAct X coin (γ - A.coinVal X coin (sh ω)) ω) m i) ?_ ?_
  · rw [← cnt_shift _ (A.coinVal X coin (sh ω))] at this
    refine Nat.le_trans (cnt_mono fun δ h => ?_) this
    have e : A.coinVal X coin (sh ω) + δ - A.coinVal X coin (sh ω) = δ := by grind
    simp only [e]
    exact h
  · intro γ m hm j hj
    obtain ⟨h1, h2⟩ := hgd m hm
    have hadm := A.adm_mv (Dealt.coinAmt X coin (γ - A.coinVal X coin (sh ω)))
    have hs : ∀ i ∈ H, sh (A.coinAct X coin (γ - A.coinVal X coin (sh ω)) ω) m i = sh ω m i + _ :=
      fun i hi => hsh.coinAct _ ω m i (h1 ▸ hi)
    unfold syn
    dsimp only
    rw [interp_congr fun i hi => hs i (List.take_subset _ _ hi), hs j hj, interp_add,
      interp_poly (hH.take (d + 1)) (hadm m).1 (by omega)]
    grind
  · rcases hbad ω hω with ⟨t, ht, hn⟩ | ⟨k, hk, hn⟩
    · exact Or.inl ⟨t, ht, hsyn _ (hv t ht) hn⟩
    · exact Or.inr ⟨k, hk, hsyn _ (hb k hk) hn⟩

end Comb

theorem lsum_range_add {R : Type} [CommRing R] (a b : Nat) (g : Nat → R) :
    lsum (List.range (a + b)) g = lsum (List.range a) g + lsum (List.range b) fun k => g (a + k) := by
  induction b with
  | zero => simp only [Nat.add_zero, List.range_zero, lsum_nil]; grind
  | succ b ih => rw [← Nat.add_assoc, lsum_range_succ, ih, lsum_range_succ]; grind

theorem lsum_range_mul {R : Type} [CommRing R] (a b : Nat) (g : Nat → R) :
    lsum (List.range (a * b)) g = lsum (List.range a) fun j => lsum (List.range b) fun k => g (j * b + k) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih => rw [Nat.succ_mul, lsum_range_add, ih, lsum_range_succ]

theorem lsum_getD_mul {R α : Type} [CommRing R] (l : List α) (a b : α → R) (N : Nat) (hN : l.length ≤ N) :
    lsum (List.range N) (fun t => (l.map a).getD t 0 * (l.map b).getD t 0) = lsum l fun p => a p * b p := by
  induction l generalizing N with
  | nil => exact lsum_eq_zero fun t _ => by simp only [List.map_nil, List.getD_nil]; grind
  | cons p l ih =>
    cases N with
    | zero => simp at hN
    | succ N =>
      rw [lsum_range_succ', lsum_cons, ← ih N (by simpa using hN)]
      simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ]

namespace Layout
variable {F E Val : Type} [Field F] [Field E] (L : Layout F E Val)

def ip0 (lg : Log Val F) (γ : E) (s : Val → F) : E :=
  lsum (List.range (L.M1 * L.M2)) fun t => L.xv lg γ s t * L.yv lg s t

def G1 (lg : Log Val F) (γ : E) (s : Val → F) (ε : E) : E :=
  lsum (List.range L.M2) fun k => L.fold1 (L.xv lg γ s) k ε * L.fold1 (L.yv lg s) k ε

theorem weigh (lg : Log Val F) (hM : (rows lg).length ≤ L.M1 * L.M2) (γ : E) (s : Val → F) :
    L.ip0 lg γ s - L.z0 lg γ s
      = lsum (List.range lg.R) fun t => γ ^ (t + 1) * L.X.emb ((lg.rel t).eval s - lg.zp t) := by
  unfold ip0 xv yv z0
  rw [lsum_getD_mul _ _ _ _ hM, rows, lsum_flatMap, ← lsum_sub]
  apply lsum_congr
  intro t _
  rw [lsum_map]
  dsimp only
  rw [lsum_congr (g := fun p => γ ^ (t + 1) * L.X.emb (p.1.eval s * p.2.eval s)) fun p _ => by
    rw [L.X.hom.mul]; grind, lsum_mul_left, ← L.X.hom.lsum]
  unfold Rel.eval
  rw [L.X.hom.sub, L.X.hom.sub, L.X.hom.add]
  grind

variable {L}

theorem Ok.q1_all (h : L.Ok) : Distinct L.q1 (List.range (2 * L.M1 - 1)) :=
  Distinct.of_inj List.nodup_range fun a ha b hb e =>
    h.zeta a b (by have := List.mem_range.1 ha; omega) (by have := List.mem_range.1 hb; omega) (L.X.hom.inj e)

theorem Ok.q1_even (h : L.Ok) : Distinct (fun j => L.q1 (2 * j)) (List.range L.M1) :=
  Distinct.of_inj List.nodup_range fun a ha b hb e => by
    have := h.zeta (2 * a) (2 * b) (by have := List.mem_range.1 ha; omega) (by have := List.mem_range.1 hb; omega)
      (L.X.hom.inj e)
    omega

theorem Ok.q2_range (h : L.Ok) {n : Nat} (hn : n ≤ 2 * L.M2 + 1) : Distinct L.q2 (List.range n) :=
  Distinct.of_inj List.nodup_range fun a ha b hb e =>
    h.p2_inj a b (by have := List.mem_range.1 ha; omega) (by have := List.mem_range.1 hb; omega) (L.X.hom.inj e)

theorem fold1_isPoly (v : Nat → E) (k : Nat) : IsPoly L.M1 (L.fold1 v k) := by
  have := interp_isPoly (pt := fun j => L.q1 (2 * j)) (S := List.range L.M1) List.nodup_range fun j => v (j * L.M2 + k)
  rwa [List.length_range] at this

theorem fold1_pt (h : L.Ok) (v : Nat → E) (k : Nat) {j : Nat} (hj : j < L.M1) :
    L.fold1 v k (L.q1 (2 * j)) = v (j * L.M2 + k) :=
  interp_pt h.q1_even (fun j => v (j * L.M2 + k)) (List.mem_range.2 hj)

theorem G1_isPoly (h : L.Ok) (lg : Log Val F) (γ : E) (s : Val → F) : IsPoly (2 * L.M1 - 2 + 1) (L.G1 lg γ s) := by
  have hp := h.M1_pos
  obtain ⟨n, hn⟩ : ∃ n, L.M1 = n + 1 := ⟨L.M1 - 1, by omega⟩
  apply IsPoly.lsum (g := fun k ε => L.fold1 (L.xv lg γ s) k ε * L.fold1 (L.yv lg s) k ε)
  intro k _
  have h1 := fold1_isPoly (L := L) (L.xv lg γ s) k
  have h2 := fold1_isPoly (L := L) (L.yv lg s) k
  rw [hn] at h1 h2
  exact (h1.mul h2).mono (by omega)

theorem sum_G1 (h : L.Ok) (lg : Log Val F) (γ : E) (s : Val → F) :
    lsum (List.range L.M1) (fun j => L.G1 lg γ s (L.q1 (2 * j))) = L.ip0 lg γ s := by
  unfold ip0 G1
  rw [lsum_range_mul]
  apply lsum_congr; intro j hj
  apply lsum_congr; intro k _
  rw [fold1_pt h _ k (List.mem_range.1 hj), fold1_pt h _ k (List.mem_range.1 hj)]

theorem sum_H1 (h : L.Ok) (lg : Log Val F) (γ : E) (s2 : Nat → E) (s : Val → F) :
    lsum (List.range L.M1) (fun j => L.H1 lg γ s2 s (2 * j)) = L.z0 lg γ s := by
  have hp := h.M1_pos
  obtain ⟨n, hn⟩ : ∃ n, L.M1 = n + 1 := ⟨L.M1 - 1, by omega⟩
  rw [hn, lsum_range_succ', lsum_congr (g := fun j => L.elt (L.m1 (2 * (j + 1))) s + s2 (2 * (j + 1))) fun j _ => by
    unfold H1; rw [if_neg (by omega)]]
  unfold H1
  rw [if_pos rfl, hn, Nat.add_sub_cancel]
  grind

theorem z1_isPoly (lg : Log Val F) (γ : E) (s2 : Nat → E) (s : Val → F) :
    IsPoly (2 * L.M1 - 1) fun ε => L.z1 lg γ s2 ε s := by
  have := interp_isPoly (pt := L.q1) (S := List.range (2 * L.M1 - 1)) List.nodup_range (L.H1 lg γ s2 s)
  rwa [List.length_range] at this

theorem fold1_count [FinT E] (h : L.Ok) (lg : Log Val F) (γ : E) (s2 : Nat → E) (s : Val → F)
    (hne : L.ip0 lg γ s ≠ L.z0 lg γ s) :
    cnt (fun γ' => L.G1 lg γ s γ' = L.z1 lg γ s2 γ' s) ≤ 2 * L.M1 - 2 := by
  have hp := h.M1_pos
  have h1 := (G1_isPoly h lg γ s).sub ((z1_isPoly (L := L) lg γ s2 s).mono (by omega))
  refine Nat.le_trans (cnt_mono fun γ' e => by grind) (h1.cnt_roots_le ?_)
  apply Classical.byContradiction
  intro hn
  apply hne
  rw [← sum_G1 h, ← sum_H1 h lg γ s2 s]
  apply lsum_congr
  intro j hj
  have hj' := List.mem_range.1 hj
  have e : L.G1 lg γ s (L.q1 (2 * j)) - L.z1 lg γ s2 (L.q1 (2 * j)) s = 0 :=
    Classical.byContradiction fun e => hn ⟨_, e⟩
  have e2 : L.z1 lg γ s2 (L.q1 (2 * j)) s = L.H1 lg γ s2 s (2 * j) :=
    interp_pt h.q1_all _ (List.mem_range.2 (by omega))
  grind

theorem fold2_isPoly (v : Nat → E) (γ' r : E) : IsPoly (L.M2 + 1) (L.fold2 v γ' r) := by
  have := interp_isPoly (pt := L.q2) (S := List.range (L.M2 + 1)) List.nodup_range
    fun j => if j = 0 then r else L.fold1 v (j - 1) γ'
  rwa [List.length_range] at this

theorem fold2_succ (h : L.Ok) (v : Nat → E) (γ' r : E) {k : Nat} (hk : k < L.M2) :
    L.fold2 v γ' r (L.q2 (k + 1)) = L.fold1 v k γ' :=
  (interp_pt (h.q2_range (by omega)) (fun j => if j = 0 then r else L.fold1 v (j - 1) γ')
    (List.mem_range.2 (by omega : k + 1 < L.M2 + 1))).trans (by simp)

theorem sum_G2 (h : L.Ok) (lg : Log Val F) (γ γ' : E) (s : Val → F) :
    lsum (List.range L.M2) (fun k => L.X2 lg γ γ' s (L.q2 (k + 1)) * L.Y2 lg γ' s (L.q2 (k + 1))) = L.G1 lg γ s γ' := by
  unfold G1 X2 Y2
  apply lsum_congr; intro k hk
  rw [fold2_succ h _ _ _ (List.mem_range.1 hk), fold2_succ h _ _ _ (List.mem_range.1 hk)]

theorem sum_H2 (h : L.Ok) (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) (s4 : Nat → E) (s : Val → F) :
    lsum (List.range L.M2) (fun k => L.H2 lg γ s2 γ' s4 s (k + 1)) = L.z1 lg γ s2 γ' s := by
  have hp := h.M2_pos
  obtain ⟨n, hn⟩ : ∃ n, L.M2 = n + 1 := ⟨L.M2 - 1, by omega⟩
  rw [hn, lsum_range_succ', lsum_congr (g := fun j => L.elt (L.m2 (j + 2)) s + s4 (j + 2)) fun j _ => by
    unfold H2; rw [if_neg (by omega)]]
  unfold H2
  rw [if_pos rfl, hn, Nat.add_sub_cancel]
  grind

theorem z2_isPoly (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) (s4 : Nat → E) (s : Val → F) :
    IsPoly (2 * L.M2 + 1) fun ε => L.z2 lg γ s2 γ' s4 ε s := by
  have := interp_isPoly (pt := L.q2) (S := List.range (2 * L.M2 + 1)) List.nodup_range (L.H2 lg γ s2 γ' s4 s)
  rwa [List.length_range] at this

theorem G2_isPoly (lg : Log Val F) (γ γ' : E) (s : Val → F) :
    IsPoly (2 * L.M2 + 1) fun ε => L.X2 lg γ γ' s ε * L.Y2 lg γ' s ε :=
  ((fold2_isPoly _ γ' _).mul (fold2_isPoly _ γ' _)).mono (by omega)

theorem fold2_count [FinT E] (h : L.Ok) (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) (s4 : Nat → E) (s : Val → F)
    (hne : L.G1 lg γ s γ' ≠ L.z1 lg γ s2 γ' s) :
    cnt (fun γ'' => L.X2 lg γ γ' s γ'' * L.Y2 lg γ' s γ'' = L.z2 lg γ s2 γ' s4 γ'' s) ≤ 2 * L.M2 := by
  have h1 := (G2_isPoly (L := L) lg γ γ' s).sub (z2_isPoly (L := L) lg γ s2 γ' s4 s)
  refine Nat.le_trans (cnt_mono fun γ' e => by grind) (h1.cnt_roots_le ?_)
  apply Classical.byContradiction
  intro hn
  apply hne
  rw [← sum_G2 h, ← sum_H2 h lg γ s2 γ' s4 s]
  apply lsum_congr
  intro j hj
  have hj' := List.mem_range.1 hj
  have e : L.X2 lg γ γ' s (L.q2 (j + 1)) * L.Y2 lg γ' s (L.q2 (j + 1)) - L.z2 lg γ s2 γ' s4 (L.q2 (j + 1)) s = 0 :=
    Classical.byContradiction fun e => hn ⟨_, e⟩
  have e2 : L.z2 lg γ s2 γ' s4 (L.q2 (j + 1)) s = L.H2 lg γ s2 γ' s4 s (j + 1) :=
    interp_pt (h.q2_range (Nat.le_refl _)) _ (List.mem_range.2 (by omega))
  grind

theorem weigh_count [FinT E] (lg : Log Val F) (hM : (rows lg).length ≤ L.M1 * L.M2) (s : Val → F)
    (hne : ∃ t, t < lg.R ∧ (lg.rel t).eval s ≠ lg.zp t) : cnt (fun γ => L.ip0 lg γ s = L.z0 lg γ s) ≤ lg.R := by
  obtain ⟨t, ht, hne⟩ := hne
  refine Nat.le_trans (cnt_mono fun γ e => ?_)
    (cnt_comb_le lg.R 0 (fun t => L.X.emb ((lg.rel t).eval s - lg.zp t)) ⟨t, ht, L.X.hom.ne_zero (by grind)⟩)
  rw [← L.weigh lg hM γ s, e]; grind

theorem complete_val (h : L.Ok) (lg : Log Val F) (hM : (rows lg).length ≤ L.M1 * L.M2) (s : Val → F)
    (hrel : ∀ t, t < lg.R → (lg.rel t).eval s = lg.zp t) (γ γ' γ'' : E) (s2 s4 : Nat → E)
    (h2 : ∀ e, 0 < e → e < 2 * L.M1 - 1 → s2 e = L.term1 lg γ e s)
    (h4 : ∀ ε, ε ≠ 1 → ε ≤ 2 * L.M2 → s4 ε = L.term2 lg γ γ' ε s) :
    L.X2 lg γ γ' s γ'' * L.Y2 lg γ' s γ'' = L.z2 lg γ s2 γ' s4 γ'' s := by
  have hp1 := h.M1_pos
  have hp2 := h.M2_pos
  have e0 : L.ip0 lg γ s = L.z0 lg γ s := by
    have := L.weigh lg hM γ s
    rw [lsum_eq_zero fun t ht => by
      rw [hrel t (List.mem_range.1 ht), show lg.zp t - lg.zp t = 0 by grind, L.X.hom.zero]; grind] at this
    grind
  have a1 : ∀ e, 0 < e → e < 2 * L.M1 - 1 → L.H1 lg γ s2 s e = L.G1 lg γ s (L.q1 e) := by
    intro e he he'
    unfold H1 G1
    rw [if_neg (by omega), h2 e he he']
    unfold term1; grind
  have a2 : ∀ e ∈ List.range (2 * L.M1 - 1), L.H1 lg γ s2 s e = L.G1 lg γ s (L.q1 e) := by
    intro e he
    by_cases e0' : e = 0
    · subst e0'
      have s1 := sum_G1 h lg γ s
      have s2' := sum_H1 h lg γ s2 s
      obtain ⟨n, hn⟩ : ∃ n, L.M1 = n + 1 := ⟨L.M1 - 1, by omega⟩
      rw [hn, lsum_range_succ'] at s1 s2'
      rw [lsum_congr (g := fun k => L.G1 lg γ s (L.q1 (2 * (k + 1)))) fun k hk =>
        a1 _ (by omega) (by have := List.mem_range.1 hk; omega)] at s2'
      simp only [Nat.mul_zero] at s1 s2'
      grind
    · exact a1 e (by omega) (List.mem_range.1 he)
  have e1 : L.z1 lg γ s2 γ' s = L.G1 lg γ s γ' := by
    unfold z1
    rw [interp_congr a2, interp_poly h.q1_all (G1_isPoly h lg γ s) (by rw [List.length_range]; omega)]
  have b1 : ∀ ε, ε ≠ 1 → ε ≤ 2 * L.M2 →
      L.H2 lg γ s2 γ' s4 s ε = L.X2 lg γ γ' s (L.q2 ε) * L.Y2 lg γ' s (L.q2 ε) := by
    intro ε he he'
    unfold H2
    rw [if_neg he, h4 ε he he']
    unfold term2; grind
  have b2 : ∀ ε ∈ List.range (2 * L.M2 + 1),
      L.H2 lg γ s2 γ' s4 s ε = L.X2 lg γ γ' s (L.q2 ε) * L.Y2 lg γ' s (L.q2 ε) := by
    intro ε he
    by_cases e1' : ε = 1
    · subst e1'
      have s1 := sum_G2 h lg γ γ' s
      have s2' := sum_H2 h lg γ s2 γ' s4 s
      obtain ⟨n, hn⟩ : ∃ n, L.M2 = n + 1 := ⟨L.M2 - 1, by omega⟩
      rw [hn, lsum_range_succ'] at s1 s2'
      rw [lsum_congr (g := fun k => L.X2 lg γ γ' s (L.q2 (k + 1 + 1)) * L.Y2 lg γ' s (L.q2 (k + 1 + 1))) fun k hk =>
        b1 _ (by omega) (by have := List.mem_range.1 hk; omega)] at s2'
      simp only [Nat.zero_add] at s1 s2'
      grind
    · exact b1 ε e1' (by have := List.mem_range.1 he; omega)
  unfold z2
  rw [interp_congr b2, interp_poly (h.q2_range (Nat.le_refl _)) (G2_isPoly lg γ γ' s) (by rw [List.length_range]; omega)]

end Layout

theorem getD_map_congr {R α : Type} (l : List α) {a b : α → R} (d : R) (h : ∀ p ∈ l, a p = b p) (t : Nat) :
    (l.map a).getD t d = (l.map b).getD t d := by rw [List.map_congr_left h]

namespace Layout
variable {F E ι Val : Type} [Field F] [Field E] {L : Layout F E Val}

theorem mem_rows {lg : Log Val F} {p : Nat × Aff Val F × Aff Val F} (h : p ∈ rows lg) :
    ∃ t, t < lg.R ∧ p.2 ∈ (lg.rel t).prods := by
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  exact ⟨t, List.mem_range.1 ht, hr⟩

structure Agree (L : Layout F E Val) (lg : Log Val F) (s s' : Val → F) : Prop where
  rel : ∀ t, t < lg.R → ∀ n, (lg.rel t).Reads n → s n = s' n
  el : ∀ e, 3 ≤ e → L.elt e s = L.elt e s'

namespace Agree
variable {lg : Log Val F} {s s' : Val → F} (h : Agree L lg s s')
include h

theorem xv (γ : E) : L.xv lg γ s = L.xv lg γ s' := by
  funext t
  apply getD_map_congr
  intro p hp
  obtain ⟨t, ht, hp'⟩ := mem_rows hp
  rw [p.2.1.eval_congr fun n hn => h.rel t ht n (Or.inl ⟨p.2, hp', Or.inl hn⟩)]

theorem yv : L.yv lg s = L.yv lg s' := by
  funext t
  apply getD_map_congr
  intro p hp
  obtain ⟨t, ht, hp'⟩ := mem_rows hp
  rw [p.2.2.eval_congr fun n hn => h.rel t ht n (Or.inl ⟨p.2, hp', Or.inr hn⟩)]

theorem z0 (γ : E) : L.z0 lg γ s = L.z0 lg γ s' :=
  lsum_congr fun t ht => by
    rw [(lg.rel t).lin.eval_congr fun n hn => h.rel t (List.mem_range.1 ht) n (Or.inr hn)]

theorem ip0 (γ : E) : L.ip0 lg γ s = L.ip0 lg γ s' := by unfold Layout.ip0; rw [h.xv, h.yv]
theorem G1 (γ : E) : L.G1 lg γ s = L.G1 lg γ s' := by unfold Layout.G1; rw [h.xv, h.yv]

theorem m1 (e : Nat) : L.elt (L.m1 e) s = L.elt (L.m1 e) s' := h.el _ (by unfold Layout.m1; split <;> omega)
theorem m2 (e : Nat) : L.elt (L.m2 e) s = L.elt (L.m2 e) s' := h.el _ (by unfold Layout.m2; omega)

theorem H1 (γ : E) (s2 : Nat → E) : L.H1 lg γ s2 s = L.H1 lg γ s2 s' := by
  funext e; unfold Layout.H1; simp only [h.z0, h.m1]

theorem z1 (γ : E) (s2 : Nat → E) (γ' : E) : L.z1 lg γ s2 γ' s = L.z1 lg γ s2 γ' s' := by
  unfold Layout.z1; rw [h.H1]

theorem X2 (hk : L.Ok) (γ γ' : E) : L.X2 lg γ γ' s = L.X2 lg γ γ' s' := by
  funext ε; unfold Layout.X2
  rw [h.xv, h.el _ (by have := hk.M1_pos; unfold ex0; omega)]

theorem Y2 (hk : L.Ok) (γ' : E) : L.Y2 lg γ' s = L.Y2 lg γ' s' := by
  funext ε; unfold Layout.Y2
  rw [h.yv, h.el _ (by have := hk.M1_pos; unfold ey0; omega)]

theorem z2 (γ : E) (s2 : Nat → E) (γ' : E) (s4 : Nat → E) (γ'' : E) :
    L.z2 lg γ s2 γ' s4 γ'' s = L.z2 lg γ s2 γ' s4 γ'' s' := by
  unfold Layout.z2
  congr 1
  funext e; unfold Layout.H2; simp only [h.z1, h.m2]

theorem term1 (γ : E) (e : Nat) : L.term1 lg γ e s = L.term1 lg γ e s' := by
  unfold Layout.term1; rw [h.xv, h.yv, h.m1]

theorem term2 (hk : L.Ok) (γ γ' : E) (ε : Nat) : L.term2 lg γ γ' ε s = L.term2 lg γ γ' ε s' := by
  unfold Layout.term2; rw [h.X2 hk, h.Y2 hk, h.m2]

end Agree

section Local
variable {pt : ι → F} {d : Nat} {H : List ι} {sh : Val → ι → F} {val : Val → F}

theorem fit_interp {κ : Type} [DecidableEq κ] {ptE : ι → E} (qq : κ → E) (l : List κ) {g : κ → ι → E} {v : κ → E}
    (h : ∀ j ∈ l, Fit ptE d H (g j) (v j)) (ε : E) :
    Fit ptE d H (fun i => interp qq l (fun j => g j i) ε) (interp qq l v ε) :=
  Fit.lsum (sh := fun j i => lag qq l j ε * g j i) fun j hj => (h j hj).smul _

theorem fit_getD {α : Type} {ptE : ι → E} (l : List α) {a : ι → α → E} {b : α → E}
    (h : ∀ p ∈ l, Fit ptE d H (fun i => a i p) (b p)) (t : Nat) :
    Fit ptE d H (fun i => (l.map (a i)).getD t 0) ((l.map b).getD t 0) := by
  induction l generalizing t with
  | nil => exact Fit.const _ _ _ 0
  | cons p l ih =>
    cases t with
    | zero => exact h p List.mem_cons_self
    | succ t => exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) t

variable (h : ∀ n, Fit pt d H (sh n) (val n))
include h

theorem fit_elt (e : Nat) : Fit (fun i => L.X.emb (pt i)) d H (fun i => L.elt e fun n => sh n i) (L.elt e val) :=
  L.X.fit_ofCoords (sh := fun k i => sh (L.el e k) i) fun _ _ => h _

theorem fit_xv (lg : Log Val F) (γ : E) (t : Nat) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.xv lg γ (fun n => sh n i) t) (L.xv lg γ val t) :=
  fit_getD _ (fun p _ => (L.X.hom.fit (p.2.1.fit fun n _ => h n)).smul _) t

theorem fit_yv (lg : Log Val F) (t : Nat) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.yv lg (fun n => sh n i) t) (L.yv lg val t) :=
  fit_getD _ (fun p _ => L.X.hom.fit (p.2.2.fit fun n _ => h n)) t

theorem fit_z0 (lg : Log Val F) (γ : E) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.z0 lg γ fun n => sh n i) (L.z0 lg γ val) :=
  Fit.lsum (sh := fun t i => γ ^ (t + 1) * L.X.emb (lg.zp t - (lg.rel t).lin.eval fun n => sh n i)) fun t _ =>
    (L.X.hom.fit ((Fit.const pt d H (lg.zp t)).sub ((lg.rel t).lin.fit fun n _ => h n))).smul _

omit h in
theorem fit_fold1 {ptE : ι → E} {g : ι → Nat → E} {v : Nat → E} (hg : ∀ t, Fit ptE d H (fun i => g i t) (v t))
    (k : Nat) (ε : E) : Fit ptE d H (fun i => L.fold1 (g i) k ε) (L.fold1 v k ε) :=
  fit_interp _ _ (fun _ _ => hg _) ε

theorem fit_H1 (lg : Log Val F) (γ : E) (s2 : Nat → E) (e : Nat) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.H1 lg γ s2 (fun n => sh n i) e) (L.H1 lg γ s2 val e) := by
  unfold H1
  split
  · exact (fit_z0 h lg γ).sub (Fit.lsum (sh := fun j i => (L.elt (L.m1 (2 * (j + 1))) fun n => sh n i) + s2 (2 * (j + 1)))
      fun j _ => (fit_elt h _).add (Fit.const _ _ _ _))
  · exact (fit_elt h _).add (Fit.const _ _ _ _)

theorem fit_z1 (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.z1 lg γ s2 γ' fun n => sh n i) (L.z1 lg γ s2 γ' val) :=
  fit_interp _ _ (fun e _ => fit_H1 h lg γ s2 e) γ'

omit h in
theorem fit_fold2 {ptE : ι → E} {g : ι → Nat → E} {v : Nat → E} (hg : ∀ t, Fit ptE d H (fun i => g i t) (v t))
    {r : ι → E} {r0 : E} (hr : Fit ptE d H r r0) (γ' ε : E) :
    Fit ptE d H (fun i => L.fold2 (g i) γ' (r i) ε) (L.fold2 v γ' r0 ε) := by
  apply fit_interp (g := fun j i => if j = 0 then r i else L.fold1 (g i) (j - 1) γ')
  intro j _
  split
  · exact hr
  · exact fit_fold1 hg _ _

theorem fit_X2 (lg : Log Val F) (γ γ' ε : E) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.X2 lg γ γ' (fun n => sh n i) ε) (L.X2 lg γ γ' val ε) :=
  fit_fold2 (fit_xv h lg γ) (fit_elt h _) γ' ε

theorem fit_Y2 (lg : Log Val F) (γ' ε : E) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.Y2 lg γ' (fun n => sh n i) ε) (L.Y2 lg γ' val ε) :=
  fit_fold2 (fit_yv h lg) (fit_elt h _) γ' ε

theorem fit_z2 (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) (s4 : Nat → E) (γ'' : E) :
    Fit (fun i => L.X.emb (pt i)) d H (fun i => L.z2 lg γ s2 γ' s4 γ'' fun n => sh n i) (L.z2 lg γ s2 γ' s4 γ'' val) := by
  apply fit_interp (g := fun ε i => L.H2 lg γ s2 γ' s4 (fun n => sh n i) ε)
  intro ε _
  unfold H2
  split
  · exact (fit_z1 h lg γ s2 γ').sub (Fit.lsum (sh := fun j i => (L.elt (L.m2 (j + 2)) fun n => sh n i) + s4 (j + 2))
      fun j _ => (fit_elt h _).add (Fit.const _ _ _ _))
  · exact (fit_elt h _).add (Fit.const _ _ _ _)

theorem fit_term1 (lg : Log Val F) (γ : E) (e : Nat) :
    Fit (fun i => L.X.emb (pt i)) (d + d) H (fun i => L.term1 lg γ e fun n => sh n i) (L.term1 lg γ e val) :=
  (Fit.lsum (sh := fun k i => L.fold1 (L.xv lg γ fun n => sh n i) k (L.q1 e) * L.fold1 (L.yv lg fun n => sh n i) k (L.q1 e))
    fun k _ => (fit_fold1 (fit_xv h lg γ) k _).mul (fit_fold1 (fit_yv h lg) k _)).sub
    ((fit_elt h _).mono (Nat.le_add_right d d))

theorem fit_term2 (lg : Log Val F) (γ γ' : E) (ε : Nat) :
    Fit (fun i => L.X.emb (pt i)) (d + d) H (fun i => L.term2 lg γ γ' ε fun n => sh n i) (L.term2 lg γ γ' ε val) :=
  ((fit_X2 h lg γ γ' _).mul (fit_Y2 h lg γ' _)).sub ((fit_elt h _).mono (Nat.le_add_right d d))

end Local
end Layout

theorem fit_comb {F E ι Val : Type} [Field F] [Field E] (X : Ext F E) (blind : Nat → Val) (n : Nat) (vals : Nat → Val)
    (γ : E) {pt : ι → F} {d : Nat} {H : List ι} {sh : Val → ι → F} {val : Val → F}
    (hb : ∀ k, k < X.dim → Fit pt d H (sh (blind k)) (val (blind k)))
    (hv : ∀ t, t < n → Fit pt d H (sh (vals t)) (val (vals t))) :
    Fit (fun i => X.emb (pt i)) d H (fun i => comb X blind n vals γ fun m => sh m i) (comb X blind n vals γ val) :=
  (X.fit_ofCoords (sh := fun k i => sh (blind k) i) hb).add
    (Fit.lsum (sh := fun t i => γ ^ (t + 1) * X.emb (sh (vals t) i)) fun t ht =>
      (X.hom.fit (hv t (List.mem_range.1 ht))).smul _)

/-- The fixed data of a check modulo P. D lists the dealers and HD the honest ones, S all parties and HS the honest ones. -/
structure CheckS (F E ι Val Ω V : Type) [Field F] [Field E] where
  A : Dealt F ι Val Ω V
  L : Layout F E Val
  ok : L.Ok
  f : Nat
  D : List ι
  S : List ι
  HD : List ι
  HS : List ι
  HD_D : HD ⊆ D
  HS_S : HS ⊆ S
  HD_HS : HD ⊆ HS
  HD_dist : Distinct A.pt HD
  HS_dist : Distinct A.pt HS
  HD_len : f + 1 ≤ HD.length
  /-- the working values but the blind, in order -/
  nw : Nat
  work : Nat → Val
  /-- the output values but the blind, in order, and the coefficients of that blind -/
  no : Nat
  out : Nat → Val
  oblind : Nat → Val
  deg_eq : ∀ n, A.deg n = f
  good_work : ∀ t, t < nw → A.good (work t) = HD
  good_el : ∀ e k, k < L.X.dim → A.good (L.el e k) = HD
  good_out : ∀ t, t < no → A.good (out t) = HS
  good_oblind : ∀ k, k < L.X.dim → A.good (oblind k) = HS
  cover : ∀ n, (∃ t, t < nw ∧ work t = n) ∨ (∃ k, k < L.X.dim ∧ L.el L.eblind k = n) ∨
    (∃ t, t < no ∧ out t = n) ∨ ∃ k, k < L.X.dim ∧ oblind k = n
  coin_sep : ∀ c, c ≤ 2 → ∀ e k k', k < L.X.dim → k' < L.X.dim → L.el e k = L.el c k' → e = c ∧ k = k'
  /-- a bound on the number of relations -/
  Rmax : Nat

/-- The log fits the layout, and no relation reads a coin. -/
structure CheckS.LogOk {F E ι Val Ω V : Type} [Field F] [Field E] (K : CheckS F E ι Val Ω V) (lg : Log Val F) : Prop where
  R_le : lg.R ≤ K.Rmax
  M_le : (Layout.rows lg).length ≤ K.L.M1 * K.L.M2
  no_coin : ∀ t, t < lg.R → ∀ n, (lg.rel t).Reads n → ∀ c, c ≤ 2 → ¬ K.L.IsCoord c n

structure CheckP (F E ι Val Ω V : Type) [Field F] [Field E] extends CheckS F E ι Val Ω V where
  sh : Ω → Val → ι → F
  sh_moves : ∀ c, c ≤ 2 → A.Moves (L.IsCoord c) sh
  lg : Ω → Log Val F
  s2 : Ω → Nat → E
  s4 : Ω → Nat → E
  lg_ok : ∀ ω, toCheckS.LogOk (lg ω)
  lg_blind : ∀ c, c ≤ 2 → A.Blind (L.IsCoord c) lg
  s2_blind : ∀ c, c = 1 ∨ c = 2 → A.Blind (L.IsCoord c) s2
  s4_blind : A.Blind (L.IsCoord 2) s4

namespace CheckS
variable {F E ι Val Ω V : Type} [Field F] [Field E] [DecidableEq ι] (K : CheckS F E ι Val Ω V)

def ptE (i : ι) : E := K.L.X.emb (K.A.pt i)

structure PassesAt (s : Val → ι → F) (lg : Log Val F) (s2 s4 : Nat → E) (γ γ' γ'' x y z cw co : E) : Prop where
  c1 : Opens K.ptE K.f K.D K.HD (fun i => K.L.elt 0 fun n => s n i) γ
  c2 : Opens K.ptE K.f K.D K.HD (fun i => K.L.elt 1 fun n => s n i) γ'
  c3 : Opens K.ptE K.f K.D K.HD (fun i => K.L.elt 2 fun n => s n i) γ''
  notin : ∀ j, 1 ≤ j → j ≤ K.L.M2 → γ'' ≠ K.L.q2 j
  ox : Opens K.ptE K.f K.D K.HD (fun i => K.L.X2 lg γ γ' (fun n => s n i) γ'') x
  oy : Opens K.ptE K.f K.D K.HD (fun i => K.L.Y2 lg γ' (fun n => s n i) γ'') y
  oz : Opens K.ptE K.f K.D K.HD (fun i => K.L.z2 lg γ s2 γ' s4 γ'' fun n => s n i) z
  ow : Opens K.ptE K.f K.D K.HD (fun i => comb K.L.X (K.L.el K.L.eblind) K.nw K.work γ fun n => s n i) cw
  oo : Opens K.ptE K.f K.S K.HS (fun i => comb K.L.X K.oblind K.no K.out γ fun n => s n i) co
  prod : x * y = z

def PassAt (s : Val → ι → F) (lg : Log Val F) (s2 s4 : Nat → E) : Prop :=
  ∃ γ γ' γ'' x y z cw co, K.PassesAt s lg s2 s4 γ γ' γ'' x y z cw co

/-- A logged relation is false or the dealt shares of honest parties are inconsistent -/
def BadAt (s : Val → ι → F) (lg : Log Val F) : Prop :=
  (∃ n, ¬ K.A.ConsOf s n) ∨ ∃ t, t < lg.R ∧ (lg.rel t).eval (K.A.secretOf s) ≠ lg.zp t

end CheckS

namespace CheckP
variable {F E ι Val Ω V : Type} [Field F] [Field E] [DecidableEq ι] (K : CheckP F E ι Val Ω V)

def sec (ω : Ω) : Val → F := K.A.secretOf (K.sh ω)
def Con (ω : Ω) (n : Val) : Prop := K.A.ConsOf (K.sh ω) n

abbrev Passes (ω : Ω) := K.PassesAt (K.sh ω) (K.lg ω) (K.s2 ω) (K.s4 ω)
def Pass (ω : Ω) : Prop := K.PassAt (K.sh ω) (K.lg ω) (K.s2 ω) (K.s4 ω)
def Bad (ω : Ω) : Prop := K.BadAt (K.sh ω) (K.lg ω)

def BadW (ω : Ω) : Prop := (∃ t, t < K.nw ∧ ¬ K.Con ω (K.work t)) ∨
  ∃ k, k < K.L.X.dim ∧ ¬ K.Con ω (K.L.el K.L.eblind k)
def BadO (ω : Ω) : Prop := (∃ t, t < K.no ∧ ¬ K.Con ω (K.out t)) ∨
  ∃ k, k < K.L.X.dim ∧ ¬ K.Con ω (K.oblind k)
def BadR (ω : Ω) : Prop := (∀ n, K.Con ω n) ∧
  ∃ t, t < (K.lg ω).R ∧ ((K.lg ω).rel t).eval (K.sec ω) ≠ (K.lg ω).zp t

def coin (c : Nat) (ω : Ω) : E := K.A.coinVal K.L.X (K.L.el c) (K.sh ω)
noncomputable def act (c : Nat) (δ : E) : Ω → Ω := K.A.coinAct K.L.X (K.L.el c) δ

theorem el_inj {c : Nat} (hc : c ≤ 2) (k k' : Nat) (hk : k < K.L.X.dim) (hk' : k' < K.L.X.dim)
    (e : K.L.el c k = K.L.el c k') : k = k' := (K.coin_sep c hc c k k' hk hk' e).2

theorem coin_act_self {c : Nat} (hc : c ≤ 2) (δ : E) (ω : Ω) : K.coin c (K.act c δ ω) = K.coin c ω + δ :=
  (K.sh_moves c hc).coinVal (K.el_inj hc) δ ω

theorem elt_act {c e : Nat} (hc : c ≤ 2) (he : e ≠ c) (δ : E) (ω : Ω) :
    K.L.elt e (K.sec (K.act c δ ω)) = K.L.elt e (K.sec ω) :=
  K.L.X.ofCoords_congr fun k hk => (K.sh_moves c hc).secret_other δ ω fun ⟨k', hk', e'⟩ =>
    he (K.coin_sep c hc e k k' hk hk' e'.symm).1

theorem coin_act_other {c e : Nat} (hc : c ≤ 2) (he : e ≠ c) (δ : E) (ω : Ω) :
    K.coin e (K.act c δ ω) = K.coin e ω := K.elt_act hc he δ ω

theorem lg_act {c : Nat} (hc : c ≤ 2) (δ : E) (ω : Ω) : K.lg (K.act c δ ω) = K.lg ω := (K.lg_blind c hc).coinAct δ ω

theorem agree_act {c : Nat} (hc : c ≤ 2) (δ : E) (ω : Ω) :
    Layout.Agree K.L (K.lg ω) (K.sec (K.act c δ ω)) (K.sec ω) :=
  ⟨fun t ht n hn => (K.sh_moves c hc).secret_other δ ω ((K.lg_ok ω).no_coin t ht n hn c hc),
   fun _ he => K.elt_act hc (by omega) δ ω⟩

theorem cons_act {c : Nat} (hc : c ≤ 2) (δ : E) (ω : Ω) (n : Val) : K.Con (K.act c δ ω) n ↔ K.Con ω n :=
  (K.sh_moves c hc).cons_coinAct δ ω n

theorem badR_act {c : Nat} (hc : c ≤ 2) (δ : E) (ω : Ω) : K.BadR (K.act c δ ω) ↔ K.BadR ω := by
  unfold BadR
  rw [K.lg_act hc]
  simp only [K.cons_act hc]
  apply and_congr_right; intro _
  apply exists_congr; intro t
  apply and_congr_right; intro ht
  rw [Rel.eval_congr _ ((K.agree_act hc δ ω).rel t ht)]

theorem HD_good (n : Val) : K.HD ⊆ K.A.good n := by
  rcases K.cover n with ⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [K.good_work t ht]; exact List.Subset.refl _
  · rw [K.good_el _ k hk]; exact List.Subset.refl _
  · rw [K.good_out t ht]; exact K.HD_HS
  · rw [K.good_oblind k hk]; exact K.HD_HS

theorem passes_coins {K : CheckP F E ι Val Ω V} {ω : Ω} {γ γ' γ'' x y z cw co : E}
    (h : K.Passes ω γ γ' γ'' x y z cw co) : γ = K.coin 0 ω ∧ γ' = K.coin 1 ω ∧ γ'' = K.coin 2 ω :=
  ⟨(K.A.opens_coin K.L.X K.HD_D (K.sh ω) (fun k hk => ⟨K.good_el 0 k hk, K.deg_eq _⟩) h.c1).1,
   (K.A.opens_coin K.L.X K.HD_D (K.sh ω) (fun k hk => ⟨K.good_el 1 k hk, K.deg_eq _⟩) h.c2).1,
   (K.A.opens_coin K.L.X K.HD_D (K.sh ω) (fun k hk => ⟨K.good_el 2 k hk, K.deg_eq _⟩) h.c3).1⟩

theorem Pass.val_eq {K : CheckP F E ι Val Ω V} {ω : Ω} (h : K.Pass ω) (hc : ∀ n, K.Con ω n) :
    K.L.X2 (K.lg ω) (K.coin 0 ω) (K.coin 1 ω) (K.sec ω) (K.coin 2 ω) *
      K.L.Y2 (K.lg ω) (K.coin 1 ω) (K.sec ω) (K.coin 2 ω)
      = K.L.z2 (K.lg ω) (K.coin 0 ω) (K.s2 ω) (K.coin 1 ω) (K.s4 ω) (K.coin 2 ω) (K.sec ω) := by
  obtain ⟨γ, γ', γ'', x, y, z, cw, co, h⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := passes_coins h
  have hf : ∀ n, Fit K.A.pt K.f K.HD (K.sh ω n) (K.sec ω n) := fun n =>
    K.deg_eq n ▸ Fit.subset (Dealt.ConsOf.fit (hc n)) (K.HD_good n)
  have hd := K.L.X.hom.distinct K.HD_dist
  rw [← Fit.unique hd K.HD_len (h.ox.fit K.HD_D) (Layout.fit_X2 hf _ _ _ _),
    ← Fit.unique hd K.HD_len (h.oy.fit K.HD_D) (Layout.fit_Y2 hf _ _ _),
    ← Fit.unique hd K.HD_len (h.oz.fit K.HD_D) (Layout.fit_z2 hf _ _ _ _ _ _)]
  exact h.prod

variable [FinT Ω] [FinT E]

theorem sound_W (Ev : Ω → Prop) (hEv : ∀ δ ω, Ev (K.act 0 δ ω) ↔ Ev ω) (hb : ∀ ω, Ev ω → K.BadW ω) :
    cnt (fun ω => Ev ω ∧ K.Pass ω) * card E ≤ K.nw * cnt Ev := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cnt_mono fun ω h => ⟨h.1, ?_⟩))
    (comb_sound K.A K.L.X (K.el_inj (Nat.zero_le 2)) (K.sh_moves 0 (Nat.zero_le 2)) (K.L.el K.L.eblind) K.nw K.work K.HD_dist K.HD_len
      (fun t ht => ⟨K.good_work t ht, K.deg_eq _⟩) (fun k hk => ⟨K.good_el _ k hk, K.deg_eq _⟩) Ev hEv hb)
  obtain ⟨γ, γ', γ'', x, y, z, cw, co, hp⟩ := h.2
  obtain ⟨rfl, -, -⟩ := passes_coins hp
  exact (hp.ow.fit K.HD_D).cons

theorem sound_O (Ev : Ω → Prop) (hEv : ∀ δ ω, Ev (K.act 0 δ ω) ↔ Ev ω) (hb : ∀ ω, Ev ω → K.BadO ω) :
    cnt (fun ω => Ev ω ∧ K.Pass ω) * card E ≤ K.no * cnt Ev := by
  have hl : K.f + 1 ≤ K.HS.length := Nat.le_trans K.HD_len (K.HD_dist.nodup.length_le_of_subset K.HD_HS)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cnt_mono fun ω h => ⟨h.1, ?_⟩))
    (comb_sound K.A K.L.X (K.el_inj (Nat.zero_le 2)) (K.sh_moves 0 (Nat.zero_le 2)) K.oblind K.no K.out K.HS_dist hl
      (fun t ht => ⟨K.good_out t ht, K.deg_eq _⟩) (fun k hk => ⟨K.good_oblind k hk, K.deg_eq _⟩) Ev hEv hb)
  obtain ⟨γ, γ', γ'', x, y, z, cw, co, hp⟩ := h.2
  obtain ⟨rfl, -, -⟩ := passes_coins hp
  exact (hp.oo.fit K.HS_S).cons

theorem sound_R : cnt (fun ω => K.BadR ω ∧ K.Pass ω) * card E
    ≤ (K.Rmax + (2 * K.L.M1 - 2) + 2 * K.L.M2) * cnt K.BadR := by
  let B1 := fun ω => K.L.ip0 (K.lg ω) (K.coin 0 ω) (K.sec ω) = K.L.z0 (K.lg ω) (K.coin 0 ω) (K.sec ω)
  let T2 := fun ω => K.L.G1 (K.lg ω) (K.coin 0 ω) (K.sec ω) (K.coin 1 ω)
    = K.L.z1 (K.lg ω) (K.coin 0 ω) (K.s2 ω) (K.coin 1 ω) (K.sec ω)
  let T3 := fun ω => K.L.X2 (K.lg ω) (K.coin 0 ω) (K.coin 1 ω) (K.sec ω) (K.coin 2 ω) *
      K.L.Y2 (K.lg ω) (K.coin 1 ω) (K.sec ω) (K.coin 2 ω)
      = K.L.z2 (K.lg ω) (K.coin 0 ω) (K.s2 ω) (K.coin 1 ω) (K.s4 ω) (K.coin 2 ω) (K.sec ω)
  have h1 : cnt (fun ω => K.BadR ω ∧ B1 ω) * card E ≤ K.Rmax * cnt K.BadR := by
    apply averaging_on B1 K.BadR (K.act 0) (K.A.coinAct_inj _ _) (K.badR_act (by omega))
    intro ω hω
    have ag := fun δ => K.agree_act (c := 0) (by omega) δ ω
    simp only [B1, K.lg_act (c := 0) (by omega), K.coin_act_self (c := 0) (by omega), (ag _).ip0, (ag _).z0]
    rw [cnt_shift fun γ => K.L.ip0 (K.lg ω) γ (K.sec ω) = K.L.z0 (K.lg ω) γ (K.sec ω)]
    exact Nat.le_trans (Layout.weigh_count _ (K.lg_ok ω).M_le _ hω.2) (K.lg_ok ω).R_le
  have h2 : cnt (fun ω => K.BadR ω ∧ (¬ B1 ω ∧ T2 ω)) * card E ≤ (2 * K.L.M1 - 2) * cnt K.BadR := by
    apply averaging_on (fun ω => ¬ B1 ω ∧ T2 ω) K.BadR (K.act 1) (K.A.coinAct_inj _ _) (K.badR_act (by omega))
    intro ω _
    have ag := fun δ => K.agree_act (c := 1) (by omega) δ ω
    have e2 : ∀ δ, K.s2 (K.act 1 δ ω) = K.s2 ω := fun δ => (K.s2_blind 1 (Or.inl rfl)).coinAct δ ω
    simp only [B1, T2, K.lg_act (c := 1) (by omega), K.coin_act_self (c := 1) (by omega),
      K.coin_act_other (c := 1) (e := 0) (by omega) (by omega), (ag _).ip0, (ag _).z0, (ag _).G1, (ag _).z1, e2]
    by_cases hb : K.L.ip0 (K.lg ω) (K.coin 0 ω) (K.sec ω) = K.L.z0 (K.lg ω) (K.coin 0 ω) (K.sec ω)
    · rw [cnt_eq_zero fun _ h => h.1 hb]; exact Nat.zero_le _
    · refine Nat.le_trans (cnt_mono fun δ h => h.2) ?_
      rw [cnt_shift fun γ' => K.L.G1 (K.lg ω) (K.coin 0 ω) (K.sec ω) γ'
        = K.L.z1 (K.lg ω) (K.coin 0 ω) (K.s2 ω) γ' (K.sec ω)]
      exact Layout.fold1_count K.ok _ _ _ _ hb
  have h3 : cnt (fun ω => K.BadR ω ∧ (¬ T2 ω ∧ T3 ω)) * card E ≤ (2 * K.L.M2) * cnt K.BadR := by
    apply averaging_on (fun ω => ¬ T2 ω ∧ T3 ω) K.BadR (K.act 2) (K.A.coinAct_inj _ _) (K.badR_act (by omega))
    intro ω _
    have ag := fun δ => K.agree_act (c := 2) (by omega) δ ω
    have e2 : ∀ δ, K.s2 (K.act 2 δ ω) = K.s2 ω := fun δ => (K.s2_blind 2 (Or.inr rfl)).coinAct δ ω
    have e4 : ∀ δ, K.s4 (K.act 2 δ ω) = K.s4 ω := fun δ => K.s4_blind.coinAct δ ω
    simp only [T2, T3, K.lg_act (c := 2) (by omega), K.coin_act_self (c := 2) (by omega),
      K.coin_act_other (c := 2) (e := 0) (by omega) (by omega), K.coin_act_other (c := 2) (e := 1) (by omega) (by omega),
      (ag _).G1, (ag _).z1, (ag _).X2 K.ok, (ag _).Y2 K.ok, (ag _).z2, e2, e4]
    by_cases hb : K.L.G1 (K.lg ω) (K.coin 0 ω) (K.sec ω) (K.coin 1 ω)
        = K.L.z1 (K.lg ω) (K.coin 0 ω) (K.s2 ω) (K.coin 1 ω) (K.sec ω)
    · rw [cnt_eq_zero fun _ h => h.1 hb]; exact Nat.zero_le _
    · refine Nat.le_trans (cnt_mono fun δ h => h.2) ?_
      rw [cnt_shift fun γ'' => K.L.X2 (K.lg ω) (K.coin 0 ω) (K.coin 1 ω) (K.sec ω) γ'' *
        K.L.Y2 (K.lg ω) (K.coin 1 ω) (K.sec ω) γ''
        = K.L.z2 (K.lg ω) (K.coin 0 ω) (K.s2 ω) (K.coin 1 ω) (K.s4 ω) γ'' (K.sec ω)]
      exact Layout.fold2_count K.ok _ _ _ _ _ _ hb
  have h4 : cnt (fun ω => K.BadR ω ∧ K.Pass ω) ≤ cnt (fun ω => K.BadR ω ∧ B1 ω) +
      cnt (fun ω => K.BadR ω ∧ (¬ B1 ω ∧ T2 ω)) + cnt (fun ω => K.BadR ω ∧ (¬ T2 ω ∧ T3 ω)) := by
    refine Nat.le_trans (cnt_mono fun ω h => ?_)
      (Nat.le_trans (cnt_or_le _ _) (Nat.add_le_add_right (cnt_or_le _ _) _))
    have t3 : T3 ω := h.2.val_eq h.1.1
    by_cases b1 : B1 ω
    · exact Or.inl (Or.inl ⟨h.1, b1⟩)
    · by_cases t2 : T2 ω
      · exact Or.inl (Or.inr ⟨h.1, b1, t2⟩)
      · exact Or.inr ⟨h.1, t2, t3⟩
  have := Nat.mul_le_mul_right (card E) h4
  simp only [Nat.add_mul] at this ⊢
  omega

def count : Nat := max (max K.nw K.no) (K.Rmax + (2 * K.L.M1 - 2) + 2 * K.L.M2)

theorem sound_cond : cnt (fun ω => K.Bad ω ∧ K.Pass ω) * card E ≤ K.count * cnt K.Bad := by
  let E1 := K.BadW
  let E2 := fun ω => ¬ K.BadW ω ∧ K.BadO ω
  have i1 : ∀ δ ω, E1 (K.act 0 δ ω) ↔ E1 ω := fun δ ω => by simp only [E1, BadW, K.cons_act (Nat.zero_le 2)]
  have i2 : ∀ δ ω, E2 (K.act 0 δ ω) ↔ E2 ω := fun δ ω => by simp only [E2, BadW, BadO, K.cons_act (Nat.zero_le 2)]
  have h1 := K.sound_W E1 i1 fun _ h => h
  have h2 := K.sound_O E2 i2 fun _ h => h.2
  have h3 := K.sound_R
  have split : ∀ ω, K.Bad ω ↔ (E1 ω ∨ E2 ω) ∨ K.BadR ω := by
    intro ω
    have c : (∃ n, ¬ K.Con ω n) ↔ K.BadW ω ∨ K.BadO ω := by
      constructor
      · rintro ⟨n, hn⟩
        rcases K.cover n with ⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩
        · exact Or.inl (Or.inl ⟨t, ht, hn⟩)
        · exact Or.inl (Or.inr ⟨k, hk, hn⟩)
        · exact Or.inr (Or.inl ⟨t, ht, hn⟩)
        · exact Or.inr (Or.inr ⟨k, hk, hn⟩)
      · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩)) <;> exact ⟨_, h⟩
    unfold Bad CheckS.BadAt BadR
    show ((∃ n, ¬ K.Con ω n) ∨ _) ↔ _
    by_cases hc : ∃ n, ¬ K.Con ω n
    · have := c.1 hc
      constructor
      · intro _
        by_cases w : K.BadW ω
        · exact Or.inl (Or.inl w)
        · exact Or.inl (Or.inr ⟨w, this.resolve_left w⟩)
      · exact fun _ => Or.inl hc
    · constructor
      · rintro (h | h)
        · exact absurd h hc
        · exact Or.inr ⟨fun n => Classical.byContradiction fun h => hc ⟨n, h⟩, h⟩
      · rintro ((h | h) | h)
        · exact absurd (c.2 (Or.inl h)) hc
        · exact absurd (c.2 (Or.inr h.2)) hc
        · exact Or.inr h.2
  have notR : ∀ ω, K.BadR ω → ¬ K.BadW ω ∧ ¬ K.BadO ω := fun ω h =>
    ⟨fun w => by rcases w with ⟨_, _, w⟩ | ⟨_, _, w⟩ <;> exact w (h.1 _),
     fun w => by rcases w with ⟨_, _, w⟩ | ⟨_, _, w⟩ <;> exact w (h.1 _)⟩
  have c1 : cnt (fun ω => K.Bad ω ∧ K.Pass ω) ≤ cnt (fun ω => E1 ω ∧ K.Pass ω) +
      cnt (fun ω => E2 ω ∧ K.Pass ω) + cnt (fun ω => K.BadR ω ∧ K.Pass ω) := by
    refine Nat.le_trans (cnt_mono fun ω h => ?_)
      (Nat.le_trans (cnt_or_le _ _) (Nat.add_le_add_right (cnt_or_le _ _) _))
    rcases (split ω).1 h.1 with (e | e) | e
    · exact Or.inl (Or.inl ⟨e, h.2⟩)
    · exact Or.inl (Or.inr ⟨e, h.2⟩)
    · exact Or.inr ⟨e, h.2⟩
  have c2 : cnt E1 + cnt E2 + cnt K.BadR ≤ cnt K.Bad := by
    have a1 := cnt_split K.Bad E1
    have a2 := cnt_split (fun ω => K.Bad ω ∧ ¬ E1 ω) E2
    have a3 : cnt E1 ≤ cnt (fun ω => K.Bad ω ∧ E1 ω) := cnt_mono fun ω h => ⟨(split ω).2 (Or.inl (Or.inl h)), h⟩
    have a4 : cnt E2 ≤ cnt (fun ω => (K.Bad ω ∧ ¬ E1 ω) ∧ E2 ω) :=
      cnt_mono fun ω h => ⟨⟨(split ω).2 (Or.inl (Or.inr h)), h.1⟩, h⟩
    have a5 : cnt K.BadR ≤ cnt (fun ω => (K.Bad ω ∧ ¬ E1 ω) ∧ ¬ E2 ω) :=
      cnt_mono fun ω h => ⟨⟨(split ω).2 (Or.inr h), (notR ω h).1⟩, fun e => (notR ω h).2 e.2⟩
    omega
  have m1 : K.nw * cnt E1 ≤ K.count * cnt E1 := Nat.mul_le_mul_right _ (by unfold count; omega)
  have m2 : K.no * cnt E2 ≤ K.count * cnt E2 := Nat.mul_le_mul_right _ (by unfold count; omega)
  have m3 : (K.Rmax + (2 * K.L.M1 - 2) + 2 * K.L.M2) * cnt K.BadR ≤ K.count * cnt K.BadR :=
    Nat.mul_le_mul_right _ (by unfold count; omega)
  have m4 := Nat.mul_le_mul_left K.count c2
  have m5 := Nat.mul_le_mul_right (card E) c1
  simp only [Nat.add_mul, Nat.mul_add] at m4 m5
  omega

theorem sound : PrLe (fun ω => K.Bad ω ∧ K.Pass ω) K.count (card E) :=
  Nat.le_trans K.sound_cond (Nat.mul_le_mul_left _ (cnt_le_card _))

end CheckP

/-- The part of a run modulo q: the coin γ_q (the working values modulo q, which enter no Comb, specs/moulin-majority-bytes.md,
section 4.4) and the output values with their blind. -/
structure CheckQ (F E ι Val Ω V : Type) [Field F] [Field E] where
  A : Dealt F ι Val Ω V
  X : Ext F E
  f : Nat
  D : List ι
  S : List ι
  HD : List ι
  HS : List ι
  HD_D : HD ⊆ D
  HS_S : HS ⊆ S
  HS_dist : Distinct A.pt HS
  HS_len : f + 1 ≤ HS.length
  coin : Nat → Val
  no : Nat
  out : Nat → Val
  oblind : Nat → Val
  deg_eq : ∀ n, A.deg n = f
  good_coin : ∀ k, k < X.dim → A.good (coin k) = HD
  good_out : ∀ t, t < no → A.good (out t) = HS
  good_oblind : ∀ k, k < X.dim → A.good (oblind k) = HS
  cover : ∀ n, (∃ k, k < X.dim ∧ coin k = n) ∨ (∃ t, t < no ∧ out t = n) ∨ ∃ k, k < X.dim ∧ oblind k = n
  coin_inj : ∀ k k', k < X.dim → k' < X.dim → coin k = coin k' → k = k'
  sh : Ω → Val → ι → F
  sh_moves : A.Moves (fun n => ∃ k, k < X.dim ∧ coin k = n) sh

namespace CheckQ
variable {F E ι Val Ω V : Type} [Field F] [Field E] [DecidableEq ι] (K : CheckQ F E ι Val Ω V)

def Pass (ω : Ω) : Prop := ∃ γ co,
  Opens (fun i => K.X.emb (K.A.pt i)) K.f K.D K.HD (fun i => K.X.ofCoords fun k => K.sh ω (K.coin k) i) γ ∧
  Opens (fun i => K.X.emb (K.A.pt i)) K.f K.S K.HS (fun i => comb K.X K.oblind K.no K.out γ fun m => K.sh ω m i) co

def Bad (ω : Ω) : Prop := ∃ n, ¬ K.A.ConsOf (K.sh ω) n

theorem sound_cond [FinT Ω] [FinT E] : cnt (fun ω => K.Bad ω ∧ K.Pass ω) * card E ≤ K.no * cnt K.Bad := by
  let Ev := fun ω => (∃ t, t < K.no ∧ ¬ K.A.ConsOf (K.sh ω) (K.out t)) ∨
    ∃ k, k < K.X.dim ∧ ¬ K.A.ConsOf (K.sh ω) (K.oblind k)
  have h := comb_sound K.A K.X K.coin_inj K.sh_moves K.oblind K.no K.out K.HS_dist K.HS_len
    (fun t ht => ⟨K.good_out t ht, K.deg_eq _⟩) (fun k hk => ⟨K.good_oblind k hk, K.deg_eq _⟩) Ev
    (fun δ ω => by simp only [Ev, K.sh_moves.cons_coinAct]) fun _ h => h
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cnt_mono fun ω hω => ?_))
    (Nat.le_trans h (Nat.mul_le_mul_left _ (cnt_mono fun ω hω => ?_)))
  · obtain ⟨⟨n, hn⟩, γ, co, h1, h2⟩ := hω
    obtain ⟨rfl, hc⟩ := K.A.opens_coin K.X K.HD_D (K.sh ω) (fun k hk => ⟨K.good_coin k hk, K.deg_eq _⟩) h1
    refine ⟨?_, (h2.fit K.HS_S).cons⟩
    rcases K.cover n with ⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩
    · exact absurd (hc k hk) hn
    · exact Or.inl ⟨t, ht, hn⟩
    · exact Or.inr ⟨k, hk, hn⟩
  · rcases hω with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact ⟨_, h⟩

theorem sound [FinT Ω] [FinT E] : PrLe (fun ω => K.Bad ω ∧ K.Pass ω) K.no (card E) :=
  Nat.le_trans K.sound_cond (Nat.mul_le_mul_left _ (cnt_le_card _))

end CheckQ

open Fields in
theorem check_249 {ι ValP ValQ Ω VP VQ : Type} [DecidableEq ι] [FinT Ω]
    (KP : CheckP FP EP ι ValP Ω VP) (KQ : CheckQ Fq EQ ι ValQ Ω VQ)
    (h1 : KP.nw ≤ 2 ^ 22) (h2 : KP.no ≤ 2 ^ 22) (h3 : KP.Rmax ≤ 2 ^ 22) (h4 : 2 * KP.L.M1 + 2 * KP.L.M2 ≤ 2 ^ 19)
    (h5 : KQ.no ≤ 2 ^ 22) :
    PrLe (fun ω => (KP.Bad ω ∨ KQ.Bad ω) ∧ KP.Pass ω ∧ KQ.Pass ω) 1 (2 ^ 249) := by
  have cP : card EP = P ^ 8 := spec_fields.1.2.2
  have cQ : card EQ = q ^ 16 := spec_fields.2.1.2.2
  have hc : KP.count ≤ 2 ^ 22 + 2 ^ 19 := by unfold CheckP.count; omega
  have a := KP.sound.weaken (a' := 2047) (b' := 2 ^ 260) (by rw [cP]; decide +kernel) (by
    rw [cP]; exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (by decide +kernel))
  have b := KQ.sound.weaken (a' := 1) (b' := 2 ^ 260) (by rw [cQ]; decide +kernel) (by
    rw [cQ]; exact Nat.le_trans (Nat.mul_le_mul_right _ h5) (by decide +kernel))
  refine ((a.or b).weaken (by decide +kernel) (by decide +kernel)).mono fun ω h => ?_
  rcases h.1 with e | e
  · exact Or.inl ⟨e, h.2.1⟩
  · exact Or.inr ⟨e, h.2.2⟩

section Complete
variable {F E ι Val : Type} [Field F] [Field E] [DecidableEq ι]

theorem sum_true {pt : ι → F} {D : List ι} (hD : Distinct pt D) {d : Nat} (hl : d + 1 ≤ D.length) {T : ι → F} {v : F}
    (h : Fit pt d D T v) (ord : ι → Nat) (p : ι → ι → F) :
    lsum D (fun i => lag pt D i 0 * T i + pad ord D p i) = v := by
  rw [lsum_add, pad_sum, h.eq_interp hD hl]
  unfold interp; grind

end Complete

end MM
