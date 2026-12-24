import Nilas.Witness.NetworkSteps
import Common.Tools.Calls
/-! # The network's key generation and session go through the host -/
noncomputable section
namespace Nilas.Network
open Common ShortLived ShortLived.Witness Classical Function FitsProof
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α : Type} {j : Job}
variable (O : Oracles I.PK P.b) (a : Rho × Mat) (keys : List (I.PK × I.SK)) {d : Draws}

/-- Each identity key can sign each string, so that its verifier takes the signature. -/
def Vouches : Prop := ∀ k ∈ keys, ∀ m, ∃ σ, some σ ∈ (fixed (hashOf O) (I.sign k.2 m)).support ∧ Passes O (I.verify k.1 m σ)
/-- The vouch for the key `k`. -/
def vouchOf (L : Committee I.PK) (k : KeyState) : Vouch := ⟨O (.list L), k.S, PK.of a k.t, k.terms⟩
variable (j d) in
/-- What key generation leaves: the coordinator's key and certificate, and the signers' runs. -/
structure Made (L : Committee I.PK) (k : KeyState) (c : Certificate I.Sig) (r : ℕ → Run I.PK P.b) : Prop where
  S : k.S = j.S
  terms : k.terms = j.terms
  ledger : k.ledger = 0
  kid : k.kid = O (.key (O (.list L)) j.S (j.S.map fun i => (O (.share (O (.list L)) i (d.op i))).1) d.salt j.terms)
  key : k.t = turned (O (.turn k.kid)) (k.S.map fun i => image a.2 (d.s i))
  shape : c = ⟨k.S, a.1, a.2, high k.t, k.terms, c.vouches⟩
  count : c.vouches.length = k.S.length
  pass : ∀ x ∈ k.S.zip c.vouches, ∃ key ∈ L.key x.1, Passes O (I.verify key (k.vouchString O a L) x.2)
  runs : ∀ i ∈ j.S, Holds O k i (d.s i) (r i) ∧ (r i).made = 0 ∧ (r i).count = 0 ∧ (r i).answered = 0 ∧ (r i).ledger = 0 ∧
    (r i).p = i - 1 ∧ (r i).vouch a = some (vouchOf O a L k) ∧ (r i).op = d.op i ∧ ∃ o ∈ (r i).opened, o.salt = d.salt
variable {O a keys}
theorem map_zipIdx {β : Type} (S : List ℕ) (f : ℕ → β) : S.zipIdx.map (fun x => f x.1) = S.map f := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 S, List.map_map]
  rfl
theorem certificate_eq {T : Oracles I.PK P.b} {L : Committee I.PK} {k : KeyState} {ivf : I.PK → Bytes → I.Sig → Prop}
    {vs : List I.Sig} (hl : vs.length = k.S.length)
    (h : ∀ x ∈ k.S.zip vs, ∃ key ∈ L.key x.1, ivf key (k.vouchString T a L) x.2) :
    k.certificate P T a L ivf vs = .ok ⟨k.S, a.1, a.2, high k.t, k.terms, vs⟩ := by
  simp only [KeyState.certificate]
  rw [if_neg (not_not.2 hl), firstBad_none.2 fun n p σ hp hσ => ?_]
  obtain ⟨key, hk, hk'⟩ := h (p, σ) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hp, hσ⟩))
  exact ⟨key, by rw [hp]; exact hk, hk'⟩
theorem Job.Ok.list (ok : j.Ok P.T keys.length) : let L := j.list P.T (keys.map (·.1))
    L.Ok ∧ Rising L j.S ∧ j.terms.Fit L ∧ ∀ i ∈ j.S, ∃ k ∈ keys, keys[i - 1]? = some k ∧ L.key i = some k.1 := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨-, h₅, h₆⟩, ⟨h₇, h₈, h₉⟩, -⟩ := ok
  refine ⟨⟨h₁, by simpa [Job.list] using h₂, by simpa [Job.list] using h₃, h₄, rfl⟩, ⟨h₅, by simpa [Job.list] using h₆⟩,
    ⟨h₇.trans h₈, h₉⟩, fun i hi => ?_⟩
  have := h₆ i hi
  have l : i - 1 < keys.length := by omega
  exact ⟨keys[i - 1], List.getElem_mem l, List.getElem?_eq_getElem l, by
    simp [Job.list, Committee.key, show i ≠ 0 by omega, List.getElem?_eq_getElem l]⟩

set_option maxRecDepth 10000 in
theorem makeKey_may (ok : j.Ok P.T keys.length) (hv : Vouches O keys) (hs : ∀ i ∈ j.S, d.s i ∈ P.share.support) :
    May O a keys (makeKey j a (j.list P.T (keys.map (·.1)))) ⟨keys, [], fun _ => none, 0, []⟩ fun x g => ∃ k c r,
      x = some (k, c) ∧ Made j O a d (j.list P.T (keys.map (·.1))) k c r ∧ At keys j.S r (fun _ => []) g := by
  obtain ⟨hL, hR, hT, hk⟩ := ok.list
  have ht : (j.list P.T (keys.map (·.1))).t = P.T := rfl
  generalize j.list P.T (keys.map (·.1)) = L at *
  let X (i : ℕ) : Dig × Vec 6 Fq := O (.share (O (.list L)) i (d.op i))
  let r₀ (i : ℕ) : Run I.PK P.b :=
    ⟨i - 1, L, O (.list L), i, d.s i, d.op i, (X i).1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
  let offers (i : ℕ) : Dig × Vec 6 Fq := ((X i).1, image a.2 (d.s i) + (X i).2)
  have h₀ : ∀ i ∈ j.S, Gives O (offer P a (i - 1) L i (d.s i) (d.op i)) (r₀ i, offers i) := fun _ _ => rfl
  obtain ⟨o, ds, sum, k, r₁, r₂, h1, h2, h3, h4, hS, hτ, hl, hkt, -⟩ :=
    honestKey _ P O a L j.S (· - 1) d.s d.op d.salt j.terms r₀ offers ok.2.1.1 hR hT h₀
  have ho : o.S = j.S ∧ o.kid = O (.key (O (.list L)) j.S ((j.S.map offers).map (·.1)) d.salt j.terms) := by
    simp only [Opening.new] at h1
    split_ifs at h1
    cases h1
    exact ⟨rfl, rfl⟩
  have hkid : k.kid = o.kid := by
    simp only [Opening.finish] at h3
    split_ifs at h3
    split at h3 <;> cases h3
    rfl
  have k₁ (i) (hi : i ∈ j.S) := gives_of (open_keeps j.S ds d.salt sum j.terms) (h2 i hi)
  have k₂ (i) (hi : i ∈ j.S) := gives_of (finish_keeps (j.S.map d.op)) (h4 i hi).1
  have sig : ∀ i ∈ j.S, ∃ σ, ∃ k' ∈ keys[i - 1]?, L.key i = some k'.1 ∧
      some σ ∈ (fixed (hashOf O) (I.sign k'.2 (k.vouchString O a L))).support ∧ Passes O (I.verify k'.1 (k.vouchString O a L) σ) :=
    fun i hi => by
      obtain ⟨k', m, e, e'⟩ := hk i hi
      obtain ⟨σ, h⟩ := hv k' m (k.vouchString O a L)
      exact ⟨σ, k', e, e', h⟩
  have : Nonempty I.Sig := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := j.S) (by have := ok.1.1; have := ok.2.1.1; omega)
    exact ⟨(sig i hi).choose⟩
  choose! σ hσ using sig
  have pass : ∀ x ∈ k.S.zip (j.S.map σ), ∃ key ∈ L.key x.1, Passes O (I.verify key (k.vouchString O a L) x.2) := fun x hx => by
    rw [hS, zip_map_self] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k', -, e, -, p⟩ := hσ i hi
    exact ⟨_, e, p⟩
  unfold makeKey
  refine .bind (.round j.S _ (fun x => offers x.1) (fun n g => g.keys = keys ∧ g.corrupt = [] ∧ g.next = n ∧
    ∀ x ∈ j.S.zipIdx, x.2 < n → g.runs x.2 = some (r₀ x.1)) (fun x hx g ⟨e₁, e₂, e₃, e₄⟩ => ?_) ⟨rfl, rfl, rfl, by simp⟩
    fun g₁ ⟨e₁, e₂, _, e₄⟩ => ?_)
  · have m := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨k', -, e, e'⟩ := hk _ m
    refine (may_offer (e₁ ▸ e) e₂ hL ht e' (hs _ m) (h₀ _ m)).mono fun y g' ⟨f₁, f₂⟩ => ⟨f₁, ?_⟩
    subst f₂
    refine ⟨e₁, e₂, congrArg (· + 1) e₃, fun y hy l => ?_⟩
    by_cases d : y.2 = x.2
    · obtain rfl := zipIdx_inj hy hx d
      simp [e₃]
    · simp only [e₃, update_of_ne d]; exact e₄ y hy (by omega)
  have a₀ : At keys j.S r₀ (fun _ => []) g₁ :=
    ⟨e₁, e₂, fun x hx => ⟨e₄ x hx (by simpa using (List.mem_zipIdx hx).2.1), List.nil_subset _⟩⟩
  rw [map_zipIdx]
  refine .bind (.draw d.salt (mem_unif _) (.bind (.learn _ _ fun T₁ t₁ => ?_)))
  have u₁ := t₁ (.list L) (.inl (by simp))
  rw [u₁]
  refine .bind (.learn _ _ fun T₂ t₂ => ?_)
  have v₁ := t₂ _ (.inr u₁)
  have v₂ := t₂ _ (.inl List.mem_cons_self)
  rw [v₁, v₂]
  refine .bind (.learn _ _ fun T₃ t₃ => ?_)
  have w₁ := t₃ _ (.inr v₁)
  have w₃ := t₃ _ (.inl List.mem_cons_self)
  rw [new_congr w₁ (t₃ _ (.inr v₂)) w₃, h1]
  refine .bind (.onRuns (fun x => d.op x.1) r₁ (fun _ => []) a₀
    (fun x hx g c e => may_open c e (h2 _ (List.fst_mem_of_mem_zipIdx hx))) fun g₂ a₁ => ?_)
  rw [map_zipIdx, w₁]
  refine .bind (.learn _ _ fun T₄ t₄ => ?_)
  rw [finish_congr (t₄ _ (.inr w₁)) (by rw [ho.2]; exact t₄ _ (.inr w₃))
    (fun x hx => t₄ _ (.inl (List.mem_map.2 ⟨x, by rwa [ho.1] at hx, rfl⟩))), h3]
  refine .bind (.onRuns (fun x => σ x.1) r₂ (fun _ => []) a₁ (fun x hx g c e => ?_) fun g₃ a₂ => ?_)
  · have m := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨k', e₁, -, e₂, -⟩ := hσ _ m
    exact may_finish c e (h4 _ m).1 (by rw [(k₁ _ m).1]; exact e₁) e₂
  rw [map_zipIdx]
  dsimp only
  rw [certificate_eq (by simp [hS]) fun x hx => let ⟨key, e, _⟩ := pass x hx; ⟨key, e, trivial⟩]
  refine .ret ⟨k, _, r₂, rfl, ⟨hS, hτ, hl, by rw [hkid, ho.2, List.map_map]; rfl, by rw [hS]; exact hkt, rfl, by simp [hS], pass, fun i hi => ?_⟩, a₂⟩
  obtain ⟨-, hh, e₁, e₂, e₃, e₄⟩ := h4 i hi
  obtain ⟨o', ho', hτ', hs'⟩ := (k₁ i hi).2.2.2 rfl
  have ho' : (r₂ i).opened = some o' := (k₂ i hi).2.2.2.trans ho'
  refine ⟨hh, e₁, e₂, e₃, e₄, (k₂ i hi).1.trans (k₁ i hi).1, ?_, (k₂ i hi).2.2.1.trans (k₁ i hi).2.2.1, o', ho', hs'⟩
  obtain ⟨-, -, key, o'', ho'', hS', -⟩ := hh
  obtain rfl : o' = o'' := Option.some.inj (ho'.symm.trans ho'')
  have hh : (r₂ i).h = O (.list L) := (k₂ i hi).2.1.trans (k₁ i hi).2.1
  simp only [Run.vouch, ho', key, vouchOf, hh, hS', hτ', hτ]

theorem Made.secret {L k c r} (m : Made j O a d L k c r) : k.t = image a.2 (secret (O (.turn k.kid)) j.S d.s) := by
  rw [← image_secret, ← m.S]; exact m.key
/-- What a run shows of its draws at the end. -/
def Shows (d : Draws) (i : ℕ) (r : Run I.PK P.b) : Prop := r.p = i - 1 ∧ r.s = d.s i ∧ r.op = d.op i ∧
  (∃ o ∈ r.opened, o.salt = d.salt) ∧ ∃ e ∈ r.spent, e.y = d.y i ∧ e.op = d.op' i ∧ ∃ β ∈ e.bound, β.salt = d.salt'

set_option maxRecDepth 10000 in
theorem session_may {n L} {k : KeyState} {c r e g} (ok : j.Ok P.T n) (hP : 0 < P.cap ∧ 2402 ≤ P.B)
    (hy : ∀ i ∈ j.S, d.y i ∈ P.nonce.support) (calm : Quiet j a P.R d (values j a O P.R L d))
    (m : Made j O a d L k c r) (a₀ : At keys j.S r e g) :
    May O a keys (session j a k) g fun x g' => ∃ σ r' e', x = some σ ∧ (values j a O P.R L d).pk = PK.of a k.t ∧
      σ.z = (values j a O P.R L d).z ∧ Passes O (accepts call 55 (PK.of a k.t) (formatted j.ctx j.M) σ) ∧ At keys j.S r' e' g' ∧
      ∀ i ∈ j.S, Shows d i (r' i) ∧ (i - 1, vouchOf O a L k, formatted j.ctx j.M) ∈ e' i := by
  obtain ⟨-, ⟨hT, hR, -⟩, -, hc⟩ := ok
  obtain ⟨cm, e, ds, sum, q, r₁, r₂, r₃, h5, h6, h7, h8, h9, hop, hκ, hw⟩ :=
    honestSession _ P O a k d.s d.y d.op' d.salt' j.ctx j.M r (m.S ▸ hT) (m.S ▸ hR.imp ne_of_lt) hc fun i hi => by
      obtain ⟨hh, e1, e2, e3, -⟩ := m.runs i (m.S ▸ hi)
      exact ⟨hh, e1 ▸ hP.1, e2 ▸ hP.1, by omega⟩
  have hcm : (k.S.map cm).map (·.1) = k.S.map fun i => (O (.nonce k.kid i (d.op' i))).1 := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨⟨hi', -, -, o, ho, -, hk, -⟩, e1, -⟩ := m.runs i (m.S ▸ hi)
    have := pure_inj ((commit_passes P O a (d.y i) (d.op' i) ho (e1 ▸ hP.1)).symm.trans (h5 i hi))
    rw [hk, hi'] at this
    exact (congrArg Prod.fst (Except.ok.inj (congrArg Prod.fst this))).symm
  have he : e.mu = take 64 (hashOf O (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted j.ctx j.M)) ∧
      e.g = O (.spin k.kid e.mu d.salt' (k.S.map fun i => (O (.nonce k.kid i (d.op' i))).1)) := by
    simp only [KeyState.reveal] at h6
    split_ifs at h6
    cases h6
    rw [hcm]
    exact ⟨Eq.refl _, Eq.refl _⟩
  have hq : q.g = e.g ∧ q.ct = take 48 (hashOf O (e.mu ++ w1Encode q.w1)) ∧ q.c = sampleInBall (hashOf O q.ct) := by
    simp only [Session.answer] at h8
    split_ifs at h8
    split at h8
    · cases h8
    · cases h8; dsimp only; exact ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩
  have hch : ∀ ζ, charge q.c ζ ≤ P.B * 2 ^ 32 := fun ζ =>
    (hq.2.2 ▸ (chargeBounds _ ζ).2).trans (Nat.mul_le_mul_right _ hP.2)
  have hv : values j a O P.R L d = ⟨O (.turn k.kid), q.g, PK.of a k.t, ShortLived.dec (turned q.g q.opened), q.c,
      modq ((responses q.g (O (.turn k.kid)) q.c k.S d.s d.y).sum + unit q.kappa)⟩ := by
    unfold values
    dsimp only
    rw [← m.kid, ← m.secret, ← he.1, ← m.S, ← he.2, ← hq.1, ← hop, ← hw, ← hκ, ← hq.2.1, ← hq.2.2]
  rw [hv] at calm ⊢
  unfold Quiet at calm
  dsimp only at calm ⊢
  rw [← m.S, ← hw, ← hκ] at calm
  obtain ⟨σ, hσ, hp⟩ := sessionSigns _ P O a j.Bd k _ _ j.ctx j.M e _ _ _ q d.s d.y k.ledger h6 h8 m.key hκ hw
    (fun ζ => by rw [m.ledger]; simpa using hch ζ) calm.1 calm.2.1 calm.2.2
  have hz : σ.z = modq ((responses q.g (O (.turn k.kid)) q.c k.S d.s d.y).sum + unit q.kappa) := by
    simp only [KeyState.combine] at hσ
    split_ifs at hσ
    · cases hσ; rfl
    · split at hσ <;> cases hσ
  rw [m.S] at h5 h6 h7 h8 h9
  have k₁ (i) (hi : i ∈ j.S) := gives_of (commit_keeps (d.y i) (d.op' i)) (h5 i hi)
  have k₂ (i) (hi : i ∈ j.S) := gives_of (reveal_keeps _ d.salt' ds sum j.ctx j.M) (h7 i hi)
  have h9' : ∀ x ∈ j.S.zipIdx, Gives O (answer P a 0 (j.S.map d.op') (r₂ x.1))
      (.ok (response q.g (O (.turn k.kid)) q.c (d.y x.1) (d.s x.1) x.2), r₃ x.1) := fun x hx => by
    obtain ⟨-, e1, e2, e3, e4, -⟩ := m.runs _ (List.fst_mem_of_mem_zipIdx hx)
    have := (h9 x hx).1
    rwa [e1, if_pos fun ζ => by rw [e2, e3, e4]; simpa using hch ζ] at this
  unfold session
  refine .bind (.onRuns (fun x => cm x.1) r₁ (fun _ => []) a₀ (fun x hx g c e => may_commit c e
    (hy _ (List.fst_mem_of_mem_zipIdx hx)) (h5 _ (List.fst_mem_of_mem_zipIdx hx))) fun g₁ a₁ => ?_)
  rw [map_zipIdx]
  refine .bind (.draw d.salt' (mem_unif _) (.bind (.learn _ _ fun T₁ t₁ => ?_)))
  have u₁ : hashOf T₁ _ = hashOf O _ := t₁ _ (.inl List.mem_cons_self)
  dsimp only
  rw [u₁]
  refine .bind (.learn _ _ fun T₂ t₂ => ?_)
  have v₂ : hashOf T₂ _ = hashOf O _ := t₂ _ (.inl List.mem_cons_self)
  rw [v₂]
  refine .bind (.learn _ _ fun T₃ t₃ => ?_)
  rw [reveal_congr (t₃ _ (.inr (t₂ _ (.inr u₁)))) (t₃ _ (.inr v₂)) (t₃ _ (.inl List.mem_cons_self)), h6]
  refine .bind (.onRuns (fun x => d.op' x.1) r₂ (fun i => [(i - 1, vouchOf O a L k, formatted j.ctx j.M)]) a₁
    (fun x hx g c e => ?_) fun g₂ a₂ => ?_)
  · have hi := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨-, e1, -, -, -, e2, e3, -⟩ := m.runs _ hi
    rw [← e2, ← (k₁ _ hi).1.1]
    exact may_reveal c e (e1 ▸ h7 _ hi) (((k₁ _ hi).1.trans (k₂ _ hi).1).2.2.2.trans e3)
  rw [map_zipIdx]
  refine .bind (.learn _ _ fun T₄ t₄ => ?_)
  have w (x) (hx : x ∈ k.S.zip (j.S.map d.op')) := t₄ _ (.inl (List.mem_map.2 ⟨x, by rwa [m.S] at hx, rfl⟩))
  obtain ⟨q', e₁, e₂⟩ := (answer_congr h8 w).1
  rw [e₁]
  dsimp only
  rw [e₂]
  refine .bind (.learn _ _ fun T₅ t₅ => ?_)
  have x₁ : hashOf T₅ _ = hashOf O _ := t₅ _ (.inl List.mem_cons_self)
  rw [x₁]
  refine .bind (.learn _ _ fun T₆ t₆ => ?_)
  rw [(answer_congr h8 fun x hx => t₆ _ (.inr (t₅ _ (.inr (w x hx))))).2 (t₆ _ (.inr x₁)) (t₆ _ (.inl List.mem_cons_self))]
  refine .bind (.onRuns (fun x => response q.g (O (.turn k.kid)) q.c (d.y x.1) (d.s x.1) x.2) r₃ (fun _ => []) a₂
    (fun x hx g c e => may_answer c e (h9' x hx)) fun g₃ a₃ => ?_)
  have hσ' : (k.combine P a j.Bd q (j.S.zipIdx.map fun x => response q.g (O (.turn k.kid)) q.c (d.y x.1) (d.s x.1) x.2)).2 =
      .ok (some σ) := by rw [← m.S]; exact hσ
  dsimp only
  rw [hσ']
  refine .ret ⟨σ, r₃, _, rfl, rfl, hz, hp, a₃, fun i hi => ⟨?_, by simp⟩⟩
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
  have hx : (i, n) ∈ j.S.zipIdx := List.mem_zipIdx_iff_getElem?.2 hn
  obtain ⟨-, e1, -, -, -, e2, -, e3, e4⟩ := m.runs i hi
  have k₃ := gives_of (answer_keeps ..) (h9' _ hx)
  have same := ((k₁ i hi).1.trans (k₂ i hi).1).trans k₃.1
  obtain ⟨x, hx'⟩ := (k₁ i hi).2 rfl
  obtain ⟨β, hβ, hβ'⟩ := (k₂ i hi).2 rfl _ hx'
  exact ⟨same.1.trans e2, (h9 _ hx).2.2.1, same.2.1.trans e3, same.2.2.1 ▸ e4, _, k₃.2 rfl _ (e1 ▸ hβ'), rfl, rfl, β, rfl, hβ⟩
end Nilas.Network
