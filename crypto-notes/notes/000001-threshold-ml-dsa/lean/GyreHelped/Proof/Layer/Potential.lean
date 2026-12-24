import GyreHelped.Proof.Layer.Abs
import GyreHelped.Proof.Layer.UntilBad
import GyreHelped.Proof.Layer.Lin
/-! # The chance that a call of `G` reaches a shut seed

The middle host without keys never reads the honest holders' keys, so they may be drawn after the run. At the end of the
run, a call has reached a shut seed if some point `(d₃, i, g)` of the table of `G` has `g = v + l - ⟨Kᵢ, Δ⟩` for the sum `v`, the
corrupt part `l` and the gap `Δ ≠ 0` of a shut lock with digest `d₃`. A nonce closes round 3 at most once, so each point has
at most one such seed, and it is the seed with chance `1/|F|` over the uniform key `Kᵢ` of an honest holder. The points of
the table at digests of no open lock are points that the adversary called, at most `Q` of them. So the chance is at most
`Q/|F|`. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped ENNReal

/-! ## A nonce closes round 3 once -/

section Took
variable {L : LockField} {N : ℕ} (C : Finset (Fin N))
/-- Every honest signer of nonce `n` has taken round 3. -/
def Took3 (l : List (SimNonce L N)) (n : ℕ) : Prop := ∃ r, l[n]? = some r ∧ ∀ i ∈ r.S \ C, r.v3 i ≠ none

/-- The closed rounds of a state: one for each nonce at most, each of a nonce whose honest signers have all taken round 3,
with honest signers outside `C` and, for a shut lock, a gap other than zero. -/
def Records (u : MidSt L N) : Prop :=
  (u.2.map fun f => f.d3.1).Nodup ∧
    ∀ f ∈ u.2, (f.shut = true → f.gap ≠ 0) ∧ (∀ i ∈ f.honest, i ∉ C) ∧ Took3 C u.1.1.nonces f.d3.1

variable {C}
theorem Took3.set {l : List (SimNonce L N)} {n m : ℕ} (h : Took3 C l n) {r r' : SimNonce L N} (e : l[m]? = some r)
    (hS : r'.S = r.S) (hv : ∀ i, r.v3 i ≠ none → r'.v3 i ≠ none) : Took3 C (l.set m r') n := by
  obtain ⟨r₀, e₀, h₀⟩ := h
  by_cases hm : m = n
  · subst hm
    rw [e] at e₀
    obtain rfl := Option.some.inj e₀
    refine ⟨r', ?_, fun i hi => hv i (h₀ i (hS ▸ hi))⟩
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1]
  · exact ⟨r₀, by rw [List.getElem?_set_ne hm]; exact e₀, h₀⟩
theorem Took3.concat {l : List (SimNonce L N)} {n : ℕ} (h : Took3 C l n) (r : SimNonce L N) : Took3 C (l ++ [r]) n := by
  obtain ⟨r₀, e₀, h₀⟩ := h
  exact ⟨r₀, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e₀).1]; exact e₀, h₀⟩
theorem records_empty : Records C (MidSt.empty L : MidSt L N) := ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
end Took

section Keep
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)
  (mode : Option (Fin N → Fin L.ℓ → L.F))

/-- The simulator's hand-off and rounds 1 and 2 keep each nonce's signers and what they took in round 3. -/
theorem simulator_took (x : (W H expandA).Q ⊕ Ask L N)
    (hx : ∀ n j psi psi', x ≠ .inr (.round3 n j psi psi')) (hx' : ∀ d j g, x ≠ .inr (.oracle d j g)) (st : Sim L N) :
    Leaves (fun r => ∀ m, Took3 C st.nonces m → Took3 C r.2.nonces m)
      (simulator H expandA L T (a, image a.2 s) C K held x st) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | handoff d S named coord =>
    simp only [simulator]
    split
    · exact leaves_pure fun _ h => h
    · exact leaves_bind _ fun _ => leaves_pure fun _ h => h.concat _
  | round1 n j msg =>
    simp only [simulator]
    split
    · rename_i r e
      split
      · split <;> exact leaves_bind _ fun _ => leaves_bind _ fun _ => fun _ h => h.set e rfl fun _ hi => hi
      · exact fun _ h => h
    · exact fun _ h => h
  | round2 n j e =>
    simp only [simulator]
    split
    · rename_i r e
      split
      · split
        · split
          · exact leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => fun _ h => h.set e rfl fun _ hi => hi
          · exact leaves_bind _ fun _ => leaves_bind _ fun _ => fun _ h => h.set e rfl fun _ hi => hi
        · exact fun _ h => h
      · exact fun _ h => h
    · exact fun _ h => h
  | round3 n j psi psi' => exact absurd rfl (hx n j psi psi')
  | oracle d j g => exact absurd rfl (hx' d j g)

/-- The message that closes round 3 keeps one closed round, with the nonce's honest signers and, if shut, a gap other than
zero. Its table holds new values only at the digest of an open lock. -/
theorem close3_record (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N)
    (z : Draws3 L N) (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (c : Fin 256 → ℤ) :
    ∃ f, (close3 L a s C K held gfun n j psi psi' u z r msg e c).2.2 = some f ∧ f.d3 = (n, msg, e, psi, psi') ∧
      f.honest = r.S \ C ∧ (f.shut = true → f.gap ≠ 0) ∧
      ∀ k, (close3 L a s C K held gfun n j psi psi' u z r msg e c).2.1 k ≠ none →
        u.1.1.table k ≠ none ∨ (f.shut = false ∧ f.d3 = k.1) := by
  unfold close3
  dsimp only
  split
  · refine ⟨_, rfl, rfl, rfl, fun h => absurd h Bool.false_ne_true, fun k hk => ?_⟩
    dsimp only at hk
    split at hk
    · rename_i hc
      exact Or.inr ⟨rfl, hc.1.symm⟩
    · exact Or.inl hk
  · rename_i h
    exact ⟨_, rfl, rfl, rfl, fun _ => sub_ne_zero.2 (Ne.symm h), fun k hk => Or.inl hk⟩

/-- A round-3 message keeps no closed round and the table, or closes the round. -/
theorem send3_record (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N)
    (z : Draws3 L N) (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (c : Fin 256 → ℤ) :
    ((send3 L a s C K held gfun n j psi psi' u z r msg e c).2.2 = none ∧
      (send3 L a s C K held gfun n j psi psi' u z r msg e c).2.1 = u.1.1.table) ∨
    ((∀ i ∈ (r.S \ C).erase j, r.v3 i ≠ none) ∧
      ∃ f, (send3 L a s C K held gfun n j psi psi' u z r msg e c).2.2 = some f ∧ f.d3 = (n, msg, e, psi, psi') ∧
        f.honest = r.S \ C ∧ (f.shut = true → f.gap ≠ 0) ∧
        ∀ k, (send3 L a s C K held gfun n j psi psi' u z r msg e c).2.1 k ≠ none →
          u.1.1.table k ≠ none ∨ (f.shut = false ∧ f.d3 = k.1)) := by
  unfold send3
  split
  · rename_i hc
    exact Or.inr ⟨fun i hi => by rw [(hc i hi).2.2]; exact Option.some_ne_none _,
      close3_record L a s C K held gfun n j psi psi' u z r msg e c⟩
  · exact Or.inl ⟨rfl, rfl⟩
end Keep

/-- The points of the table of `G` at digests of no open lock. Only the adversary's calls put values there. -/
def called {L : LockField} {N : ℕ} (u : MidSt L N) : Set (D3 × Fin N × L.F) :=
  {k | u.1.1.table k ≠ none ∧ ∀ f ∈ u.2, f.shut = false → f.d3 ≠ k.1}

section Steps
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)
  (mode : Option (Fin N → Fin L.ℓ → L.F))

/-- Round 3 keeps the closed rounds as they should be, and adds no called point. -/
theorem finish3_records (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (z : Draws3 L N) :
    (HonestSent C u → Records C u → Records C (finish3 H L a s C K held mode n j psi psi' u z).2) ∧
      called (finish3 H L a s C K held mode n j psi psi' u z).2 ⊆ called u := by
  unfold finish3 finish3With
  split
  · rename_i r er
    split
    · rename_i msg e hmsg he
      split
      · rename_i hv
        have keep : ∀ (s3 : Fin N → Third L N) (m : ℕ), Took3 C u.1.1.nonces m →
            Took3 C (u.1.1.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')), sent3 := s3 }) m := fun _ m h =>
          h.set er rfl fun i hi => by
            dsimp only
            by_cases hij : i = j
            · subst hij; simp
            · rwa [update_of_ne hij]
        unfold step3
        dsimp only
        split
        · rcases send3_record L a s C K held (shutG L mode u.1.1.table z) n j psi psi' u z
            { r with v3 := update r.v3 j (some (psi, psi')) } msg e
            (Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked r.d e)) with
            ⟨h1, h2⟩ | ⟨hc, f, h1, hd, hh, hg, ht⟩
          · refine ⟨fun _ h => ?_, fun k hk => ?_⟩
            · unfold Records
              simp only [h1, Option.toList_none, List.append_nil]
              exact ⟨h.1, fun f hf => ⟨(h.2 f hf).1, (h.2 f hf).2.1, keep _ _ (h.2 f hf).2.2⟩⟩
            · simp only [called, Set.mem_ofPred_eq, h1, h2, Option.toList_none, List.append_nil] at hk
              exact hk
          · refine ⟨fun hs h => ?_, fun k hk => ?_⟩
            · have hj : j ∈ r.S \ C := SentBy.get hs er j (by rw [hmsg]; exact Option.some_ne_none _)
              have hn : n ∉ u.2.map fun f => f.d3.1 := fun hm => by
                obtain ⟨f', hf', e'⟩ := List.mem_map.1 hm
                obtain ⟨r₀, e₀, h₀⟩ := (h.2 f' hf').2.2
                rw [e', er] at e₀
                obtain rfl := Option.some.inj e₀
                exact h₀ j hj hv
              unfold Records
              simp only [h1, Option.toList_some]
              refine ⟨?_, fun f' hf' => ?_⟩
              · rw [List.map_append, List.map_singleton, hd]
                exact List.Nodup.append h.1 (List.nodup_singleton _) fun x hx hx' =>
                  hn ((show x = n from List.mem_singleton.1 hx') ▸ hx)
              · rcases List.mem_append.1 hf' with hf' | hf'
                · exact ⟨(h.2 f' hf').1, (h.2 f' hf').2.1, keep _ _ (h.2 f' hf').2.2⟩
                · obtain rfl := List.mem_singleton.1 hf'
                  refine ⟨hg, fun i hi => (mem_sdiff.1 (hh ▸ hi)).2, ?_⟩
                  rw [hd]
                  refine ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 er).1, fun i hi => ?_⟩
                  by_cases hij : i = j
                  · subst hij; simp
                  · exact hc i (mem_erase.2 ⟨hij, hi⟩)
            · simp only [called, Set.mem_ofPred_eq, h1, Option.toList_some] at hk
              refine ⟨(ht k hk.1).resolve_right fun hf => ?_, fun f' hf' => hk.2 f' (List.mem_append_left _ hf')⟩
              exact hk.2 f (List.mem_append_right _ (List.mem_singleton_self _)) hf.1 hf.2
        · exact ⟨fun _ h => ⟨h.1, fun f hf => ⟨(h.2 f hf).1, (h.2 f hf).2.1, keep _ _ (h.2 f hf).2.2⟩⟩,
            fun _ hk => hk⟩
      · exact ⟨fun _ h => h, fun _ hk => hk⟩
    · exact ⟨fun _ h => h, fun _ hk => hk⟩
  · exact ⟨fun _ h => h, fun _ hk => hk⟩

/-- A call of `G` keeps the closed rounds, and adds at most its own point. -/
theorem finishO_records (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N) (v : Fin 640 → Fq) :
    (Records C u → Records C (finishO L mode d j g u v).2) ∧
      called (finishO L mode d j g u v).2 ⊆ insert (d, j, g) (called u) := by
  have up (w : Fin 640 → Fq) : called ((({ u.1.1 with table := update u.1.1.table (d, j, g) (some w) }, u.1.2), u.2) :
      MidSt L N) ⊆ insert (d, j, g) (called u) := fun k hk => by
    by_cases e : k = (d, j, g)
    · exact Or.inl e
    · refine Or.inr ⟨?_, hk.2⟩
      have := hk.1
      dsimp only at this
      rwa [update_of_ne e] at this
  unfold finishO
  split
  · exact ⟨fun h => h, up _⟩
  · split
    · exact ⟨fun h => h, Set.subset_insert _ _⟩
    · exact ⟨fun h => h, up _⟩

/-- **Each step of the middle host keeps the closed rounds as they should be**, in either mode. -/
theorem midParties_records (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) (hs : HonestSent C u) (h : Records C u) :
    ∀ r ∈ (law (midParties H expandA L T a s C K held mode x u)).support, Records C r.2 := by
  have via : ∀ x, (∀ n j psi psi', x ≠ .inr (.round3 n j psi psi')) → (∀ d j g, x ≠ .inr (.oracle d j g)) →
      ∀ r ∈ (law (viaSim H expandA L T a s C K held x u)).support, Records C r.2 := fun x hx hx' =>
    leaves_law (leaves_map_of (leaves_serve (simulator_took H expandA L T a s C K held x hx hx' u.1.1) _ _)
      fun _ hr => ⟨h.1, fun f hf => ⟨(h.2 f hf).1, (h.2 f hf).2.1, hr _ (h.2 f hf).2.2⟩⟩)
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 n j psi psi' =>
    intro r hr
    rw [midParties, law_midRound3, PMF.mem_support_map_iff] at hr
    obtain ⟨z, -, rfl⟩ := hr
    exact (finish3_records H L a s C K held mode n j psi psi' u z).1 hs h
  | oracle d j g =>
    intro r hr
    rw [midParties, law_midOracle, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    exact (finishO_records L C mode d j g u v).1 h
  | _ => exact via _ (fun _ _ _ _ => by simp) (fun _ _ _ => by simp)

/-- Each step adds at most one called point, and only a call of `G` adds one. -/
theorem midParties_called (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) :
    ∀ r ∈ (law (midParties H expandA L T a s C K held mode x u)).support,
      (called r.2).encard ≤ (called u).encard + (1 * (Sum.elim (fun _ => false) Ask.isOracle x).toNat : ℕ) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 n j psi psi' =>
    intro r hr
    rw [midParties, law_midRound3, PMF.mem_support_map_iff] at hr
    obtain ⟨z, -, rfl⟩ := hr
    exact (Set.encard_le_encard (finish3_records H L a s C K held mode n j psi psi' u z).2).trans le_self_add
  | oracle d j g =>
    intro r hr
    rw [midParties, law_midOracle, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    exact (Set.encard_le_encard (finishO_records L C mode d j g u v).2).trans (Set.encard_insert_le _ _)
  | _ =>
    intro r hr
    obtain ⟨h1, h2⟩ := viaSim_keeps H expandA L T a s C K held _ (fun _ _ _ _ => by simp) (fun _ _ _ => by simp) u r hr
    have e : called r.2 = called u := by unfold called; rw [h1, h2]
    rw [e]; exact le_self_add
end Steps

/-! ## The chance over the keys -/

section Bound
variable {L : LockField} {N : ℕ} {C : Finset (Fin N)} (named : Fin N → Fin L.ℓ → L.F)

/-- The keys of all holders: those that the adversary named for `C`, and `K₀` for the others. -/
abbrev keysOf (C : Finset (Fin N)) (named K₀ : Fin N → Fin L.ℓ → L.F) : Fin N → Fin L.ℓ → L.F :=
  fun i => if i ∈ C then named i else K₀ i

/-- A point is the seed of an honest holder behind a shut lock with chance at most `1/|F|` over the honest keys. -/
theorem mean_seed_at {u : MidSt L N} (h : Records C u) (k : D3 × Fin N × L.F) :
    mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ => ind (∃ f ∈ u.2, f.shut = true ∧ k.2.1 ∈ f.honest ∧
      k = (f.d3, k.2.1, f.seed (keysOf C named K₀) k.2.1))) ≤ (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  by_cases hf : ∃ f ∈ u.2, f.shut = true ∧ k.2.1 ∈ f.honest ∧ f.d3 = k.1
  · obtain ⟨f, hf, hs, hi, hd⟩ := hf
    obtain ⟨hg, hC, -⟩ := h.2 f hf
    rw [← mean_dot_eq L k.2.1 (hg hs) (f.v k.2.1 + f.lc k.2.1 - k.2.2)]
    refine mean_ind_mono _ fun K₀ _ ⟨f', hf', _, _, e⟩ => ?_
    have e1 : f'.d3 = k.1 := (congrArg Prod.fst e).symm
    obtain rfl : f' = f := List.inj_on_of_nodup_map h.1 hf' hf (by rw [e1, hd])
    have e2 : k.2.2 = f'.seed (keysOf C named K₀) k.2.1 := congrArg (fun p => p.2.2) e
    rw [Closed.seed, if_pos hs, keysOf, if_neg (hC _ hi)] at e2
    rw [e2]; abel
  · refine (mean_le _ fun K₀ _ => (ind_neg fun ⟨f, hf', hs, hi, e⟩ => hf ⟨f, hf', hs, hi, ?_⟩).le).trans zero_le
    exact (congrArg Prod.fst e).symm

/-- A state with at most `Q` called points is bad with chance at most `Q/|F|` over the honest keys. -/
theorem mean_bad_state {u : MidSt L N} (h : Records C u) {Q : ℕ} (hQ : (called u).encard ≤ Q) :
    mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ => ind (Bad (keysOf C named K₀) u)) ≤
      Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  have hf : (called u).Finite := Set.finite_of_encard_le_coe hQ
  have hc : #hf.toFinset ≤ Q := by
    rw [hf.encard_eq_coe_toFinset_card] at hQ; exact_mod_cast hQ
  calc _ ≤ mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ => ind (∃ k ∈ hf.toFinset, ∃ f ∈ u.2, f.shut = true ∧
          k.2.1 ∈ f.honest ∧ k = (f.d3, k.2.1, f.seed (keysOf C named K₀) k.2.1))) := by
        refine mean_ind_mono _ fun K₀ _ ⟨f, hf', hs, i, hi, ht⟩ => ⟨(f.d3, i, f.seed (keysOf C named K₀) i),
          hf.mem_toFinset.2 ⟨ht, fun f' hf'' ho hd => ?_⟩, f, hf', hs, hi, rfl⟩
        obtain rfl : f' = f := List.inj_on_of_nodup_map h.1 hf'' hf' (by rw [hd])
        rw [hs] at ho; exact Bool.noConfusion ho
    _ ≤ ∑ k ∈ hf.toFinset, _ := mean_ind_exists_le ..
    _ ≤ ∑ _k ∈ hf.toFinset, (Fintype.card L.F : ℝ≥0∞)⁻¹ := sum_le_sum fun k _ => mean_seed_at named h k
    _ ≤ Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by rw [sum_const, nsmul_eq_mul]; gcongr
end Bound

/-- **The chance of reaching a shut seed.** Let the middle host run in a mode that does not depend on the honest keys `K₀`,
such as the mode without keys, against a program that makes at most `Q` calls of `G`. Then the chance, over uniform honest
keys, that some call has reached the seed of an honest holder behind a shut lock is at most `Q/|F|`. -/
theorem mean_bad_le (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
    (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)
    (mode : Option (Fin N → Fin L.ℓ → L.F)) (named : Fin N → Fin L.ℓ → L.F) {α : Type}
    {p : Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) α} {Q : ℕ}
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isOracle) Q) :
    mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ =>
      mean (lawWith (fun x u => law (midParties H expandA L T a s C K held mode x u)) p (MidSt.empty L))
        fun r => ind (Bad (fun i => if i ∈ C then named i else K₀ i) r.2)) ≤ Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  rw [mean_comm]
  refine mean_le _ fun r hr => mean_bad_state named ?_ ?_
  · exact (lawWith_inv (Inv := fun u => HonestSent C u ∧ Records C u) (fun x u hu r hr =>
      ⟨midParties_keeps H expandA L T a s C K held mode x u hu.1 r hr,
        midParties_records H expandA L T a s C K held mode x u hu.1 hu.2 r hr⟩) p ⟨honestSent_empty, records_empty⟩ r hr).2
  · have e := lawWith_grows (μ := fun u => (called u).encard) (k := 1)
      (fun x u => midParties_called H expandA L T a s C K held mode x u) hp.law (MidSt.empty L) r hr
    have e0 : called (MidSt.empty L : MidSt L N) = ∅ := Set.eq_empty_of_forall_notMem fun k hk => hk.1 rfl
    rwa [e0, Set.encard_empty, zero_add, one_mul] at e

end GyreHelped.Layer
