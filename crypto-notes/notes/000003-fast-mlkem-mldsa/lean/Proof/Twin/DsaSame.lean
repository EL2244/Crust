import Mathlib.Data.List.Forall2
import Proof.Twin.DsaValues
import Proof.Twin.Transfer
/-! # The contracts of ML-DSA are equivalent to those over the forms on lists -/
namespace PQ.Twin.Dsa
open Standards.Fips204 Agree.MlDsa

/-- The strings after the first `n` have the listed lengths, where these are not 0. -/
def After (n : Nat) (l : List Nat) (i : List Bytes) : Prop := ∀ j s, l[j]? = some (s + 1) → i[n + j]!.length = s + 1

theorem after {g g' : Sig} (h : Like g g') {i : List Bytes} (e : i.map (·.length) = g'.inSizes) : After 0 g.inSizes i := by
  have key : ∀ (l r : List Param), r.length = l.length → (∀ x ∈ l.zip r, if isFree x.1 then ∃ n, x.2 = .input n else x.2 = x.1) →
      List.Forall₂ (fun a b => a = 0 ∨ b = a) (Sig.inSizes { g with params := l }) (Sig.inSizes { g' with params := r }) := by
    intro l; induction l with
    | nil => rintro (_ | _) e _; exact .nil; cases e
    | cons a l ih =>
      rintro (_ | ⟨b, r⟩) e k
      · cases e
      have t := ih r (by simpa using e) fun x hx => k x (List.mem_cons_of_mem _ hx)
      have := k (a, b) (List.mem_cons_self ..)
      simp only [Sig.inSizes, List.flatMap_cons] at t ⊢
      refine List.rel_append ?_ t
      split at this
      · obtain ⟨n, rfl⟩ := this
        cases Top.free_eq ‹_›
        refine List.Forall₂.cons ?_ .nil; exact Or.inl rfl
      · cases this; exact List.forall₂_same.2 fun _ _ => .inr rfl
  intro j s hj
  have := key _ _ h.2.1 h.2.2
  rw [show Sig.inSizes { g' with params := g'.params } = _ from e.symm] at this
  obtain ⟨lt, x⟩ := List.getElem?_eq_some_iff.1 hj
  have l := this.length_eq
  have := (this.get lt (l ▸ lt)).resolve_left (by simp [x])
  have k : j < i.length := by rw [List.length_map] at l; exact l ▸ lt
  simpa [k, x] using this

theorem After.skip {a l i} (h : After 0 (a ++ l) i) {n} (e : a.length = n) : After n l i := fun j s hj => by
  simpa using h (n + j) s (by rw [← e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj])

theorem sig_pos {P : ParameterSet} : 0 < MlDsa.sigBytes P := by have := P.range; simp only [MlDsa.sigBytes]; omega

theorem After.at {n l i} (h : After n l i) (j s) (e : l[j]? = some s)
    (p : 0 < s := by first | decide | exact sig_pos | (simp only [MlDsa.pkBytes, MlDsa.skBytes]; omega)) : i[n + j]!.length = s := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p); exact h j s e

/-- The layouts and the relations are the same. -/
structure Keyed (P : ParameterSet) (K : PQ.Dsa.Keys) (K' : MlDsa.Keys) : Prop where
  signer : K.signer (params P) = K'.signer P
  verifier : K.verifier (params P) = K'.verifier P
  Signer : ∀ [Perm], K.Signer (params P) = K'.Signer P
  Verifier : ∀ [Perm], K.Verifier (params P) = K'.Verifier P

variable [Perm] {P : ParameterSet} {K : PQ.Dsa.Keys} {K' : MlDsa.Keys}

theorem Keyed.signs (h : Keyed P K K') : K.Signs (params P) = K'.Signs P := by
  funext sk i; rw [PQ.Dsa.Keys.Signs, h.Signer]; rfl
theorem Keyed.verifies (h : Keyed P K K') : K.Verifies (params P) = K'.Verifies P := by
  funext sk i; rw [PQ.Dsa.Keys.Verifies, h.Verifier]; rfl
theorem Keyed.source (h : Keyed P K K') : PQ.Dsa.source (params P) K = MlDsa.source P K' := by
  funext i; rw [PQ.Dsa.source, h.signs]; rfl

theorem signs {sk i} (h : K'.Signs P sk i) : sk.length = MlDsa.skBytes P := (K'.sized ..).1 h
theorem verifies {pk i} (h : K'.Verifies P pk i) : pk.length = MlDsa.pkBytes P := (K'.sized ..).2 h
theorem source {i} (h : ∃ sk, K'.Signs P sk i) : (MlDsa.source P K' i).length = MlDsa.skBytes P := signs (Classical.epsilon_spec h)

theorem hashes : (fun s : List Bytes => some (MlDsa.matrixHashes P s[0]!)) = fun s => some (PQ.Dsa.matrixHashes (params P) s[0]!) := by
  rw [matrixHashes_eq]

theorem keygen : (PQ.Dsa.keygen (params P)).Equiv (MlDsa.keygen P) := ⟨rfl, hashes, fun _ l i e => by
  have a : i[0]!.length = _ := (after l e).at 0 32 rfl
  simp only [PQ.Dsa.keygen, MlDsa.keygen, generating_eq, fallsShort_eq, keyGen_eq a, true_and, implies_true, and_self]
  exact fun _ _ _ => .rfl⟩

theorem signMuC : (PQ.Dsa.signMuC (params P)).Equiv (MlDsa.signMuC P) := ⟨rfl, by simp only [PQ.Dsa.signMuC, matrixHashes_eq]; rfl, fun _ l i e => by
  have s : i[0]!.length = _ := (after l e).at 0 (MlDsa.skBytes P) rfl; have μ : i[1]!.length = _ := (after l e).at 1 64 rfl; have r : i[2]!.length = _ := (after l e).at 2 32 rfl
  simp only [PQ.Dsa.signMuC, MlDsa.signMuC, opening_eq s, attempts_eq s μ r, refuses_iff s μ, inRange_iff s, signMu_same s μ r,
    true_and, implies_true, and_self]⟩

theorem signC : (PQ.Dsa.signC (params P)).Equiv (MlDsa.signC P) := ⟨rfl, by simp only [PQ.Dsa.signC, matrixHashes_eq]; rfl, fun _ l i e => by
  have s : i[0]!.length = _ := (after l e).at 0 (MlDsa.skBytes P) rfl; have r : i[5]!.length = _ := (after l e).at 5 32 rfl
  simp only [PQ.Dsa.signC, MlDsa.signC, opening_eq s, attemptsOn_eq s r, mu_eq, refuses_iff s (length_mu ..), inRange_iff s, true_and]
  exact ⟨.rfl, fun _ => ⟨.rfl, fun _ _ => and_congr_right fun c => by rw [sign_same s r c]⟩⟩⟩

theorem verifyMuC : (PQ.Dsa.verifyMuC (params P)).Equiv (MlDsa.verifyMuC P) := ⟨rfl, rfl, fun _ l i e => by
  have p : i[0]!.length = _ := (after l e).at 0 (MlDsa.pkBytes P) rfl; have σ : i[1]!.length = _ := (after l e).at 1 (MlDsa.sigBytes P) rfl; have μ : i[2]!.length = _ := (after l e).at 2 64 rfl
  simp only [PQ.Dsa.verifyMuC, MlDsa.verifyMuC, returns_eq, verifyMu_same p σ μ, true_and, implies_true, and_self]⟩

theorem verifyMessage : (PQ.Dsa.verifyMessage (params P)).Equiv (MlDsa.verifyMessage P) := ⟨rfl, rfl, fun _ l i e => by
  have p : i[0]!.length = _ := (after l e).at 0 (MlDsa.pkBytes P) rfl; have σ : i[1]!.length = _ := (after l e).at 1 (MlDsa.sigBytes P) rfl
  simp only [PQ.Dsa.verifyMessage, MlDsa.verifyMessage, returns_eq, true_and]
  exact ⟨.rfl, fun _ _ _ => iff_of_eq (ite_congr rfl (fun c => by rw [verify_same p σ c]) fun _ => rfl)⟩⟩

theorem muC : PQ.Dsa.muC.Equiv MlDsa.muC := ⟨rfl, rfl, fun _ _ i _ => by
  simp only [PQ.Dsa.muC, MlDsa.muC, MlDsa.mu, H_eq, integerToBytes_eq, true_and, implies_true, and_true]; rfl⟩

variable (h : Keyed P K K')
include h

theorem prepareSk : (PQ.Dsa.prepareSk (params P) K).Equiv (MlDsa.prepareSk P K') :=
  ⟨by simp only [PQ.Dsa.prepareSk, h.signer]; rfl, hashes, fun _ l i e => by
    have s : i[0]!.length = _ := (after l e).at 0 (MlDsa.skBytes P) rfl
    simp only [PQ.Dsa.prepareSk, MlDsa.prepareSk, opening_eq s, inRange_iff s, fullA_eq, h.signs, true_and]
    exact fun _ _ _ => .rfl⟩

theorem preparePk : (PQ.Dsa.preparePk (params P) K).Equiv (MlDsa.preparePk P K') :=
  ⟨by simp only [PQ.Dsa.preparePk, h.verifier]; rfl, rfl, fun _ _ i _ => by
    simp only [PQ.Dsa.preparePk, MlDsa.preparePk, fullA_eq, h.verifies, true_and]
    exact fun _ _ _ => .rfl⟩

theorem keygenPrepared : (PQ.Dsa.keygenPrepared (params P) K).Equiv (MlDsa.keygenPrepared P K') :=
  ⟨by simp only [PQ.Dsa.keygenPrepared, h.signer]; rfl, hashes, fun _ l i e => by
    have a : i[0]!.length = _ := (after l e).at 0 32 rfl
    simp only [PQ.Dsa.keygenPrepared, MlDsa.keygenPrepared, generating_eq, fallsShort_eq, keyGen_eq a, h.signs, true_and, implies_true, and_self]⟩

omit h [Perm] in
theorem counts : PQ.Dsa.signerCount (params P) = MlDsa.signerCount P ∧ PQ.Dsa.verifierCount (params P) = MlDsa.verifierCount P := ⟨rfl, rfl⟩

omit h [Perm] in
theorem kept {n c spans} {pre rest : List Param} {g i} (l : Like (PQ.Dsa.fn (pre ++ PQ.Dsa.kept n spans :: rest)) g) (e : i.map (·.length) = g.inSizes)
    (p : (PQ.Dsa.fn pre).inSizes = []) (hc : spans.length = c) : After c (PQ.Dsa.fn rest).inSizes i := by
  have := after l e
  simp only [Sig.inSizes, PQ.Dsa.fn] at p this
  simp only [List.flatMap_append, p, List.nil_append, List.flatMap_cons] at this
  exact this.skip (by simp [PQ.Dsa.kept, hc])

theorem signPreparedMu : (PQ.Dsa.signPreparedMu (params P) K).Equiv (MlDsa.signPreparedMu P K') :=
  ⟨by simp only [PQ.Dsa.signPreparedMu, h.signer]; rfl, rfl, fun _ l i e => by
    have a := kept (pre := [_]) l e rfl (K.count _).1
    have μ : i[MlDsa.signerCount P]!.length = _ := a.at 0 64 rfl; have r : i[MlDsa.signerCount P + 1]!.length = _ := a.at 1 32 rfl
    simp only [PQ.Dsa.signPreparedMu, MlDsa.signPreparedMu, h.signs, h.source, counts.1, true_and]
    exact fun x => ⟨attempts_eq (source x) μ r, forall₂_congr fun _ k => refuses_iff (signs k) μ, fun _ _ => forall₂_congr fun _ k => by
      rw [inRange_iff (signs k), signMu_same (signs k) μ r]⟩⟩

theorem signPrepared : (PQ.Dsa.signPrepared (params P) K).Equiv (MlDsa.signPrepared P K') :=
  ⟨by simp only [PQ.Dsa.signPrepared, h.signer]; rfl, rfl, fun _ l i e => by
    have r : i[MlDsa.signerCount P + 4]!.length = _ := (kept (pre := [_]) l e rfl (K.count _).1).at 4 32 rfl
    simp only [PQ.Dsa.signPrepared, MlDsa.signPrepared, h.signs, h.source, counts.1, mu_eq]
    exact ⟨.rfl, fun x => ⟨congrArg _ (attemptsOn_eq (source x.1) r), forall₂_congr fun _ k => or_congr_right (refuses_iff (signs k) (length_mu ..)),
      fun _ _ => forall₂_congr fun _ k => and_congr_right fun c => by rw [inRange_iff (signs k), sign_same (signs k) r c]⟩⟩⟩

theorem verifyPreparedMu : (PQ.Dsa.verifyPreparedMu (params P) K).Equiv (MlDsa.verifyPreparedMu P K') :=
  ⟨by simp only [PQ.Dsa.verifyPreparedMu, h.verifier]; rfl, rfl, fun _ l i e => by
    have a := kept (pre := []) l e rfl (K.count _).2
    have σ : i[MlDsa.verifierCount P]!.length = _ := a.at 0 (MlDsa.sigBytes P) rfl; have μ : i[MlDsa.verifierCount P + 1]!.length = _ := a.at 1 64 rfl
    simp only [PQ.Dsa.verifyPreparedMu, MlDsa.verifyPreparedMu, h.verifies, counts.2, returns_eq, true_and]
    exact fun _ _ _ => forall₂_congr fun _ k => by rw [verifyMu_same (verifies k) σ μ]⟩

theorem verifyPrepared : (PQ.Dsa.verifyPrepared (params P) K).Equiv (MlDsa.verifyPrepared P K') :=
  ⟨by simp only [PQ.Dsa.verifyPrepared, h.verifier]; rfl, rfl, fun _ l i e => by
    have σ : i[MlDsa.verifierCount P]!.length = _ := (kept (pre := []) l e rfl (K.count _).2).at 0 (MlDsa.sigBytes P) rfl
    simp only [PQ.Dsa.verifyPrepared, MlDsa.verifyPrepared, h.verifies, counts.2, returns_eq, true_and]
    exact ⟨.rfl, fun _ _ _ => forall₂_congr fun _ k => iff_of_eq (ite_congr rfl (fun c => by rw [verify_same (verifies k) σ c]) fun _ => rfl)⟩⟩

theorem functions : List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2.Equiv b.2) (PQ.Dsa.functions (params P) K) (MlDsa.functions P K') :=
  .cons ⟨rfl, keygen⟩ <| .cons ⟨rfl, signC⟩ <| .cons ⟨rfl, signMuC⟩ <| .cons ⟨rfl, verifyMessage⟩ <| .cons ⟨rfl, verifyMuC⟩ <|
  .cons ⟨rfl, prepareSk h⟩ <| .cons ⟨rfl, keygenPrepared h⟩ <| .cons ⟨rfl, signPrepared h⟩ <| .cons ⟨rfl, signPreparedMu h⟩ <|
  .cons ⟨rfl, preparePk h⟩ <| .cons ⟨rfl, verifyPrepared h⟩ <| .cons ⟨rfl, verifyPreparedMu h⟩ .nil

omit h [Perm]

theorem both {α β} {r : α → β → Prop} {a b} (h : List.Forall₂ r a b) : (∀ x ∈ a, ∃ y ∈ b, r x y) ∧ ∀ y ∈ b, ∃ x ∈ a, r x y := by
  induction h with
  | nil => exact ⟨nofun, nofun⟩
  | cons h _ ih =>
    simp only [List.forall_mem_cons]
    exact ⟨⟨⟨_, .head _, h⟩, fun x hx => (ih.1 x hx).imp fun _ k => ⟨.tail _ k.1, k.2⟩⟩,
      ⟨_, .head _, h⟩, fun x hx => (ih.2 x hx).imp fun _ k => ⟨.tail _ k.1, k.2⟩⟩

/-- Each list of contracts follows from the other. -/
theorem matching (h : ∀ P, Keyed P K K') (t : String) : Matches (fun _ => PQ.Dsa.api K t) (fun _ => MlDsa.api K' t) ∧
    Matches (fun _ => MlDsa.api K' t) fun _ => PQ.Dsa.api K t := by
  have sets : List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 = params b.2) [("44", Spec.Dsa.mldsa44), ("65", Spec.Dsa.mldsa65), ("87", Spec.Dsa.mldsa87)]
      [("44", ML_DSA_44), ("65", ML_DSA_65), ("87", ML_DSA_87)] := .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil))
  constructor
  · rintro π f ν (⟨rfl, rfl⟩ | ⟨s, hs, e, he, rfl, rfl⟩)
    · exact ⟨_, .inl ⟨rfl, rfl⟩, muC.covers⟩
    obtain ⟨⟨_, _⟩, hs', rfl, rfl⟩ := (both sets).2 s hs
    obtain ⟨e', he', x, y⟩ := (both (functions (h s.2))).2 e he
    exact ⟨_, .inr ⟨_, hs', e', he', by rw [x], rfl⟩, y.covers⟩
  · rintro π f ν (⟨rfl, rfl⟩ | ⟨⟨_, _⟩, hs, e, he, rfl, rfl⟩)
    · exact ⟨_, .inl ⟨rfl, rfl⟩, muC.symm.covers⟩
    obtain ⟨s, hs', rfl, rfl⟩ := (both sets).1 _ hs
    obtain ⟨e', he', x, y⟩ := (both (functions (h s.2))).1 e he
    exact ⟨_, .inr ⟨_, hs', e', he', by rw [x], rfl⟩, y.symm.covers⟩

theorem keys_up (s : K.Sized) : ∃ K', ∀ P, Keyed P K K' :=
  ⟨⟨fun P => K.signer (params P), fun P => K.verifier (params P), fun P => K.Signer (params P), fun P => K.Verifier (params P),
    fun P => K.count (params P), fun P => s (params P), fun P => K.free (params P)⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem params_inj {P Q : ParameterSet} (h : params P = params Q) : P = Q := by
  cases P; cases Q; cases h; rfl

open Classical in
theorem keys_down (K' : MlDsa.Keys) : ∃ K, ∀ P, Keyed P K K' := by
  have pick (P) (h : ∃ Q, params Q = params P) : h.choose = P := params_inj h.choose_spec
  refine ⟨⟨fun P => if h : ∃ Q, params Q = P then K'.signer h.choose else .replicate (PQ.Dsa.signerCount P) (32, 32),
    fun P => if h : ∃ Q, params Q = P then K'.verifier h.choose else .replicate (PQ.Dsa.verifierCount P) (32, 32),
    fun P a b => ∃ Q, params Q = P ∧ K'.Signer Q a b, fun P a b => ∃ Q, params Q = P ∧ K'.Verifier Q a b, fun P => ?_, fun P s hs => ?_⟩,
    fun P => ⟨by simp only [dif_pos (⟨P, rfl⟩ : ∃ Q, params Q = params P), pick], by simp only [dif_pos (⟨P, rfl⟩ : ∃ Q, params Q = params P), pick],
      funext fun _ => funext fun _ => propext ⟨fun ⟨_, e, k⟩ => params_inj e ▸ k, fun k => ⟨P, rfl, k⟩⟩,
      funext fun _ => funext fun _ => propext ⟨fun ⟨_, e, k⟩ => params_inj e ▸ k, fun k => ⟨P, rfl, k⟩⟩⟩⟩ <;> by_cases h : ∃ Q, params Q = P
  · obtain ⟨Q, rfl⟩ := id h
    simp only [dif_pos h, pick]; exact K'.count Q
  · simp [dif_neg h]
  · simp only [dif_pos h] at hs; exact K'.free _ s hs
  · simp only [dif_neg h, List.mem_append, List.mem_replicate] at hs
    rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

/-- From the claim over the forms on lists to the claim. -/
theorem holds {B : Build} {t} : (∃ K, K.Sized ∧ B.Holds fun _ : Perm => PQ.Dsa.api K t) → ∃ K, B.Holds fun _ : Perm => MlDsa.api K t :=
  fun ⟨_, s, b⟩ => let ⟨K', h⟩ := keys_up s; ⟨K', b.matches (matching h t).1⟩

theorem proved {B t} : (∃ K, K.Sized ∧ Port.Proved B fun _ : Perm => PQ.Dsa.api K t) → ∃ K, Port.Proved B fun _ : Perm => MlDsa.api K t :=
  fun ⟨_, s, b⟩ => let ⟨K', h⟩ := keys_up s; ⟨K', b.matches (matching h t).1⟩

/-- And back, so that what the controls refute for the forms on lists is refuted for the claims. -/
theorem holds_back {B : Build} {t} : (∃ K, B.Holds fun _ : Perm => MlDsa.api K t) → ∃ K, B.Holds fun _ : Perm => PQ.Dsa.api K t :=
  fun ⟨K', b⟩ => let ⟨K, h⟩ := keys_down K'; ⟨K, b.matches (matching h t).2⟩

theorem proved_back {B t} : (∃ K, Port.Proved B fun _ : Perm => MlDsa.api K t) → ∃ K, Port.Proved B fun _ : Perm => PQ.Dsa.api K t :=
  fun ⟨K', b⟩ => let ⟨K, h⟩ := keys_down K'; ⟨K, b.matches (matching h t).2⟩

end PQ.Twin.Dsa
