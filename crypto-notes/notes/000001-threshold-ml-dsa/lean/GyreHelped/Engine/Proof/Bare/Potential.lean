import GyreHelped.Engine.Proof.Bare.KernelInv
import Common.Tools.Calls
/-! # An honest seed seldom meets the reduction's own table

In the joint run, `toLayer` above the signing layer, the two tables of `G` meet (`Bad`) only when an honest signer's fresh seed
of round 3 falls on a point of `toLayer`'s own table. A point can be met only until that signer has answered round 3 of that
nonce (`pending`), and each call of `G` adds at most one point. So the potential `Psi`, the bad event plus `1/|F|` for each
pending point, rises in the mean only at a call of `G`, by at most `1/|F|`. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField KeyShare highOfPacked NonceRec W putAt putAt_self putAt_ne)
open scoped BigOperators ENNReal

variable {ν : Type}

section States
variable {L : LockField} {N T : ℕ} {u u' : Joint ν L N} {name : ν} {n : ℕ}

/-- The bad event, read through the numbers of names. -/
theorem bad_iff : Bad u ↔ ∃ (k : D3 ν × Fin N × L.F) (m : ℕ), u.1.table k ≠ none ∧ u.1.idx k.1.1 = some m ∧
    u.2.table ((m, k.1.2), k.2.1, k.2.2) ≠ none := by
  constructor
  · rintro ⟨k, f, h1, h2, h3⟩
    cases hi : u.1.idx k.1.1 with
    | none => rw [Late.find_none hi] at h2; cases h2
    | some m =>
      obtain ⟨hd, hh, -⟩ := Late.idx_spec hi
      rw [Late.find_some hi hh] at h2
      cases h2
      exact ⟨k, m, h1, hi, h3⟩
  · rintro ⟨k, m, h1, hi, h3⟩
    obtain ⟨hd, hh, -⟩ := Late.idx_spec hi
    exact ⟨k, (m, hd), h1, Late.find_some hi hh, h3⟩

/-- The potential does not rise if the bad event does not appear and no point becomes pending. -/
theorem psi_le (hb : Bad u' → Bad u) (hp : pending u' ⊆ pending u) : Psi u' ≤ Psi u := by
  unfold Psi
  gcongr
  exact ind_mono hb

/-- A change of one name's record that keeps its answers of round 3 keeps every drawn seed. -/
theorem drawn_update {f' : ℕ × NonceRec L N} (h : u'.at = update u.at name (some f'))
    (hv : ∀ f, u.at name = some f → ∀ j, f.2.v3 j ≠ none → f'.2.v3 j ≠ none) {name' : ν} {j : Fin N}
    (hd : Drawn u name' j) : Drawn u' name' j := by
  obtain ⟨f, hf, hj⟩ := hd
  by_cases e : name' = name
  · subst e; exact ⟨f', by rw [h, update_self], hv f hf j hj⟩
  · exact ⟨f, by rw [h, update_of_ne e, hf], hj⟩

theorem pending_subset (ht : u'.1.table = u.1.table) (hd : ∀ name j, Drawn u name j → Drawn u' name j) :
    pending u' ⊆ pending u := fun _ hk => ⟨ht ▸ hk.1, fun h => hk.2 (hd _ _ h)⟩

theorem bad_same (hi : u'.1.idx = u.1.idx) (ht : u'.1.table = u.1.table) (hl : u'.2.table = u.2.table) (hb : Bad u') :
    Bad u := by
  rw [bad_iff] at hb ⊢
  rwa [hi, ht, hl] at hb

/-- A value written into the signing layer's table makes the state bad only if `toLayer`'s table holds that point. -/
theorem bad_put {b : Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq} {j : Fin N} {g : L.F} {w : Fin 640 → Fq}
    (hn : u.1.idx name = some n) (hi : u'.1.idx = u.1.idx) (ht : u'.1.table = u.1.table)
    (hl : u'.2.table = putAt u.2.table ((n, b), j, g) w) (hb : Bad u') :
    Bad u ∨ u.1.table ((name, b), j, g) ≠ none := by
  rw [bad_iff] at hb
  obtain ⟨⟨⟨name', b'⟩, j', g'⟩, m, h1, h2, h3⟩ := hb
  rw [ht] at h1; rw [hi] at h2; rw [hl] at h3
  rcases putAt_ne_none h3 with e | h3
  · simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
    obtain rfl : name' = name := Late.idx_inj hn h2
    exact .inr h1
  · exact .inl (bad_iff.2 ⟨_, m, h1, h2, h3⟩)

/-- A step that changes one record and keeps its answers of round 3, the numbers and both tables. -/
theorem psi_set {r r' : NonceRec L N} (hn : u.1.idx name = some n) (hr : u.2.nonces[n]? = some r)
    (hi : u'.1.idx = u.1.idx) (e : u'.2.nonces = u.2.nonces.set n r') (hv : ∀ j, r.v3 j ≠ none → r'.v3 j ≠ none)
    (ht : u'.1.table = u.1.table) (hl : u'.2.table = u.2.table) : Psi u' ≤ Psi u := by
  have ha := Joint.at_some.2 ⟨hn, hr⟩
  refine psi_le (bad_same hi ht hl) (pending_subset ht fun _ _ => drawn_update (Joint.at_set ha hi e) fun f hf => ?_)
  rw [ha] at hf; cases hf; exact hv

/-- A new nonce: its number has no values of `G` in the signing layer's table. -/
theorem psi_append (hu : Inv T u) {hd : Handed ν N} {r : NonceRec L N} (hn : u.1.idx hd.name = none)
    (e1 : u'.1.handed = u.1.handed ++ [hd]) (e2 : u'.2.nonces = u.2.nonces ++ [r]) (ht : u'.1.table = u.1.table)
    (hl : u'.2.table = u.2.table) : Psi u' ≤ Psi u := by
  have hi := Late.idx_append hn e1
  refine psi_le (fun hb => ?_) (pending_subset ht fun _ _ => drawn_update (Joint.at_append hu.len hi e2) fun f hf => ?_)
  · rw [bad_iff] at hb ⊢
    obtain ⟨k, m, h1, h2, h3⟩ := hb
    rw [ht] at h1; rw [hl] at h3; rw [hi] at h2
    by_cases e : k.1.1 = hd.name
    · rw [e, update_self] at h2
      cases h2
      exact absurd (hu.table _ h3) (by rw [hu.len]; exact lt_irrefl _)
    · rw [update_of_ne e] at h2
      exact ⟨k, m, h1, h2, h3⟩
  · rw [Joint.at_eq, hn] at hf; cases hf

/-- A value drawn into `toLayer`'s table at a name with no number adds at most one pending point. -/
theorem psi_new {k : D3 ν × Fin N × L.F} {v : Fin 640 → Fq} (hn : u.1.idx k.1.1 = none) (hi : u'.1.idx = u.1.idx)
    (ht : u'.1.table = putAt u.1.table k v) (e : u'.2 = u.2) :
    Psi u' ≤ Psi u + (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  have hb : Bad u' → Bad u := fun hb => by
    rw [bad_iff] at hb ⊢
    obtain ⟨k', m, h1, h2, h3⟩ := hb
    rw [ht] at h1; rw [e] at h3; rw [hi] at h2
    rcases putAt_ne_none h1 with e' | h1
    · rw [e', hn] at h2; cases h2
    · exact ⟨k', m, h1, h2, h3⟩
  have hp : pending u' ⊆ insert k (pending u) := fun k' hk => by
    have h1 := hk.1
    rw [ht] at h1
    rcases putAt_ne_none h1 with e' | h1
    · exact .inl e'
    · refine .inr ⟨h1, fun h => hk.2 ?_⟩
      unfold Drawn at h ⊢
      rwa [Joint.at_congr hi (by rw [e])]
  have hc : ((pending u').encard : ℝ≥0∞) ≤ (pending u).encard + 1 := by
    have := ENat.toENNReal_le.2 ((Set.encard_le_encard hp).trans (Set.encard_insert_le _ _))
    simpa using this
  unfold Psi
  calc _ ≤ ind (Bad u) + (((pending u).encard : ℝ≥0∞) + 1) * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
        gcongr; exact ind_mono hb
    _ = _ := by rw [add_mul, one_mul, add_assoc]

/-- **Round 3.** Let each seed `g` lead to states in which the nonce's record has `j`'s answer and the signing layer's table
may have a new value at `g`'s point. Then the potential does not rise in the mean over a uniform seed. -/
theorem psi_seed {r : NonceRec L N} {j : Fin N} {b : Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq}
    {z : Vec 5 Fq × Vec 6 Fq} (hn : u.1.idx name = some n) (hr : u.2.nonces[n]? = some r) (hv : r.v3 j = none)
    {Φ : L.F → ℝ≥0∞} (hΦ : ∀ g, ∃ u' : Joint ν L N, Φ g ≤ Psi u' ∧ u'.1 = u.1 ∧
      u'.2.nonces = u.2.nonces.set n { r with v3 := update r.v3 j (some z) } ∧
      ∃ w, u'.2.table = putAt u.2.table ((n, b), j, g) w) :
    mean (unif L.F) Φ ≤ Psi u := by
  have ha := Joint.at_some.2 ⟨hn, hr⟩
  let S : Set L.F := {g | u.1.table ((name, b), j, g) ≠ none}
  let R : Set (D3 ν × Fin N × L.F) := (fun g => ((name, b), j, g)) '' S
  have hR : R ⊆ pending u := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨hg, ?_⟩
    rintro ⟨f, hf, h⟩
    rw [ha] at hf; cases hf
    exact h hv
  have hstep : ∀ g, Φ g ≤ ind (Bad u) + ind (g ∈ S) + (pending u \ R).encard * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
    intro g
    obtain ⟨u', h0, h1, h2, w, h3⟩ := hΦ g
    have hi : u'.1.idx = u.1.idx := by rw [h1]
    have ht : u'.1.table = u.1.table := by rw [h1]
    have hat := Joint.at_set ha hi h2
    have hp : pending u' ⊆ pending u \ R := by
      intro k hk
      refine ⟨pending_subset ht (fun _ _ => drawn_update hat fun f hf j' h => ?_) hk, ?_⟩
      · rw [ha] at hf; cases hf
        by_cases e : j' = j
        · subst e; simp
        · simpa [update_of_ne e] using h
      · rintro ⟨g', -, rfl⟩
        exact hk.2 ⟨_, by rw [hat, update_self], by simp⟩
    refine h0.trans ?_
    unfold Psi
    gcongr
    exact (ind_mono (bad_put hn hi ht h3)).trans (ind_or_le _ _)
  have hS : mean (unif L.F) (fun g => ind (g ∈ S)) ≤ R.encard * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
    have e1 : R.encard = S.encard := Function.Injective.encard_image (fun _ _ h => by simpa using h) S
    have e2 : S.encard = (S.ncard : ℕ∞) := (Set.toFinite S).cast_ncard_eq.symm
    have := mean_unif_set S S.ncard e2.le
    rw [e1, e2, ENat.toENNReal_coe, ← div_eq_mul_inv]
    exact this
  calc mean (unif L.F) Φ ≤ mean (unif L.F) fun g =>
        ind (Bad u) + ind (g ∈ S) + (pending u \ R).encard * (Fintype.card L.F : ℝ≥0∞)⁻¹ := mean_mono _ fun g _ => hstep g
    _ = ind (Bad u) + mean (unif L.F) (fun g => ind (g ∈ S)) + (pending u \ R).encard * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
        rw [mean_add_const, mean_add, mean_const]
    _ ≤ ind (Bad u) + R.encard * (Fintype.card L.F : ℝ≥0∞)⁻¹ + (pending u \ R).encard * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
        gcongr
    _ = Psi u := by
        rw [Psi, add_assoc, ← add_mul, add_comm (R.encard : ℝ≥0∞), ← ENat.toENNReal_add,
          Set.encard_sdiff_add_encard_of_subset hR]
end States

section Run
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
  (own : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq))

/-- **One step.** The potential rises in the mean only at a call of `G`, by at most `1/|F|`, whatever table round 3 reads
first. -/
theorem joint_potential {u : Joint ν L N} (hu : Inv T u) (x : (W H expandA).Q ⊕ Ask ν L N) :
    mean (jointHost H expandA L T a s C K key own x u) (fun r => Psi r.2) ≤
      Psi u + ((Sum.elim (fun _ => false) Ask.isOracle x : Bool).toNat : ℝ≥0∞) * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  rcases x with x | x
  · exact x.elim
  cases x with
  | keys named => rw [joint_keys, mean_pure]; exact le_self_add
  | handoff name d S named coord =>
    refine le_trans ?_ le_self_add
    by_cases hS : S.card = T
    · cases hi : u.1.idx name with
      | some n => rw [joint_handoff_used (hi := hi), mean_pure]
      | none =>
        refine mean_le _ fun y hy => ?_
        rw [joint_handoff (hi := hi) (hS := hS)] at hy
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
        obtain ⟨xi, -, w, -, e, -, share, -, rfl⟩ := hy
        exact psi_append hu (hd := ⟨name, d, S, fun _ => none, fun _ => none⟩) hi rfl rfl rfl rfl
    · rw [joint_handoff_refused H expandA L T a s C K key own d S named coord hS, mean_pure]
  | round1 name j msg =>
    refine le_trans ?_ le_self_add
    cases hi : u.1.idx name with
    | none => rw [joint_round1_none (hi := hi), mean_pure]
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      by_cases g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none
      · rw [joint_round1 (hi := hi) (hh := hh) (hr := hr) (g := g), mean_map]
        exact mean_le _ fun p _ => psi_set hi hr
          (Late.idx_set (hd' := { hd with msg1 := update hd.msg1 j (some msg) }) hh rfl rfl) rfl (fun _ h => h) rfl rfl
      · rw [joint_round1_refused (hi := hi) (hh := hh) (hr := hr) (g := g), mean_pure]
  | round2 name j e =>
    refine le_trans ?_ le_self_add
    cases hi : u.1.idx name with
    | none => rw [joint_round2_none (hi := hi), mean_pure]
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      obtain ⟨-, -, h3, -, -⟩ := hu.same n hd r hh hr
      by_cases g : r.msg1 j = none ∨ r.e2 j ≠ none
      · rw [joint_round2_refused (hi := hi) (hh := hh) (hr := hr) (g := g), mean_pure]
      · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
        rw [joint_round2 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (hm := hm) (g := not_not.1 (not_or.1 g).2),
          mean_map]
        exact mean_le _ fun p _ => psi_set hi hr
          (Late.idx_set (hd' := { hd with e2 := update hd.e2 j (some e) }) hh rfl rfl) rfl (fun _ h => h) rfl rfl
  | round3 name j psi psi' =>
    refine le_trans ?_ le_self_add
    cases hi : u.1.idx name with
    | none => rw [joint_round3_none (hi := hi), mean_pure]
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      obtain ⟨-, -, h3, h4, -⟩ := hu.same n hd r hh hr
      by_cases g : r.msg1 j = none ∨ r.e2 j = none ∨ r.v3 j ≠ none
      · rw [joint_round3_refused (hi := hi) (hh := hh) (hr := hr) (g := g), mean_pure]
      · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (not_or.1 (not_or.1 g).2).1
        have hv := not_not.1 (not_or.1 (not_or.1 g).2).2
        by_cases hp : Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')
        · rw [joint_round3 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (he' := h4 ▸ he) (hm := hm) (he := he)
            (hv := hv) (hp := hp), mean_bind]
          refine psi_seed (b := (msg, e, psi, psi')) (z := (psi, psi')) hi hr hv fun g => ?_
          refine ⟨(u.1, { u.2 with
            nonces := u.2.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')) },
            table := putAt u.2.table ((n, msg, e, psi, psi'), j, g) 0 }), ?_, rfl, rfl, 0, rfl⟩
          refine mean_le _ fun y hy => ?_
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
          obtain ⟨v, -, p, -, rfl⟩ := hy
          refine psi_le (fun hb => ?_) fun k hk => hk
          rw [bad_iff] at hb ⊢
          obtain ⟨k, m, h1, h2, h3⟩ := hb
          refine ⟨k, m, h1, h2, ?_⟩
          rcases putAt_ne_none h3 with e' | h3
          · show putAt _ _ _ _ ≠ none
            rw [e', putAt_self]; exact Option.some_ne_none _
          · show putAt _ _ _ _ ≠ none
            by_cases e' : ((m, k.1.2), k.2.1, k.2.2) = ((n, msg, e, psi, psi'), j, g)
            · rw [e', putAt_self]; exact Option.some_ne_none _
            · rwa [putAt_ne _ e']
        · rw [joint_round3_fail (hi := hi) (hh := hh) (hr := hr) (hm := hm) (he := he) (hv := hv) (hp := hp), mean_pure]
          refine psi_set hi hr rfl rfl (fun j' h => ?_) rfl rfl
          by_cases e' : j' = j
          · subst e'; simp
          · simpa [update_of_ne e'] using h
  | oracle d j g =>
    obtain ⟨name, b⟩ := d
    cases h : u.1.table ((name, b), j, g) with
    | some v => rw [joint_oracle_own (h := h), mean_pure]; exact le_self_add
    | none =>
      cases hi : u.1.idx name with
      | none =>
        rw [joint_oracle_new (h := h) (hi := hi), mean_map]
        refine mean_le _ fun v _ => (psi_new (k := ((name, b), j, g)) (v := v)
          (u' := ({ u.1 with table := putAt u.1.table ((name, b), j, g) v }, u.2)) hi rfl rfl rfl).trans (le_of_eq ?_)
        simp [Ask.isOracle]
      | some n =>
        rw [joint_oracle_num (h := h) (hi := hi), mean_map]
        refine le_trans (mean_le _ fun v _ => psi_le (fun hb => ?_) fun k hk => hk) le_self_add
        exact (bad_put hi (by rfl) (by rfl) (by rfl) hb).resolve_right (not_not.2 h)

/-- The same for `toLayer` above the signing layer. -/
theorem comp_potential {u : Joint ν L N} (hu : Inv T u) (x : (W H expandA).Q ⊕ Ask ν L N) :
    mean (compHost H expandA L T a s C K key x u) (fun r => Psi r.2) ≤
      Psi u + ((Sum.elim (fun _ => false) Ask.isOracle x : Bool).toNat : ℝ≥0∞) * (Fintype.card L.F : ℝ≥0∞)⁻¹ :=
  joint_potential H expandA L T a s C K key _ hu x

/-- At the start nothing is bad and every point of `toLayer`'s table is pending. -/
theorem psi_start (tab : Table ν L N) : Psi ((⟨[], tab⟩, Layer.State.empty) : Joint ν L N) =
    {k | tab k ≠ none}.encard * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  have hb : ¬ Bad ((⟨[], tab⟩, Layer.State.empty) : Joint ν L N) := fun ⟨_, _, _, _, h⟩ => h rfl
  have hp : pending ((⟨[], tab⟩, Layer.State.empty) : Joint ν L N) = {k | tab k ≠ none} :=
    Set.ext fun k => and_iff_left fun ⟨_, h, _⟩ => nomatch h
  rw [Psi, ind_neg hb, zero_add, hp]

/-- **The chance that an honest seed meets the reduction's own table**, for any table that round 3 reads first: at most the
points of that table at the start and the calls of `G` after it, over `|F|`. -/
theorem joint_bad_le {α : Type} {p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α} {m : ℕ}
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isOracle) m) (tab : Table ν L N) :
    mean (lawWith (jointHost H expandA L T a s C K key own) p (⟨[], tab⟩, Layer.State.empty)) (fun r => ind (Bad r.2)) ≤
      ({k | tab k ≠ none}.encard + m) * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  have e := mean_lawWith_le_calls (h := jointHost H expandA L T a s C K key own) (Ψ := Psi)
    (δ := (Fintype.card L.F : ℝ≥0∞)⁻¹) (Inv := fun _ u => Inv T u) (c := fun _ => false)
    (fun x u _ _ hu => inv_joint H expandA L T a s C K key own x hu)
    (fun x u _ _ hu => joint_potential H expandA L T a s C K key own hu x) hp.law (Prog.Calls.none p 0).law
    (inv_start L T tab)
  rw [psi_start, ← add_mul] at e
  exact (mean_mono _ fun r _ => le_self_add).trans e

/-- The same for `toLayer` above the signing layer. -/
theorem comp_bad_le {α : Type} {p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α} {m : ℕ}
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isOracle) m) (tab : Table ν L N) :
    mean (lawWith (compHost H expandA L T a s C K key) p (⟨[], tab⟩, Layer.State.empty)) (fun r => ind (Bad r.2)) ≤
      ({k | tab k ≠ none}.encard + m) * (Fintype.card L.F : ℝ≥0∞)⁻¹ :=
  joint_bad_le H expandA L T a s C K key _ hp tab
end Run
end GyreHelped.Engine.Bare
