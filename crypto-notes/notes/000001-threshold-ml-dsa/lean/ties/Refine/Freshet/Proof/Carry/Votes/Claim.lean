import Refine.Freshet.Proof.Carry.Votes.Ballots
/-! # Views, keys, notarizations and challenges -/
noncomputable section
namespace Refine.Freshet.Whole.Votes
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
variable [Lock] {Y : Setting}
open Dealt

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {sid own : Bytes} {τ : Table} {M : Bytes} {p : ℕ}
omit [Lock] in
theorem named {τ : Terms} (h : τ.viewOf M >>= τ.place = .ok p) : (M[8]!.val = τ.note.length ∧ cut M 9 τ.note.length = τ.note) ∧
    τ.first + p = numberAt M 0 8 ∧ p < τ.views ∧ τ.viewOf M = .ok (numberAt M 0 8) := by
  unfold Terms.viewOf at h ⊢
  split at h
  · cases h
  next c =>
  simp only [Bind.bind, Except.bind, Terms.place] at h
  split at h <;> cases h
  rw [not_or, not_or, not_not, not_not] at c
  exact ⟨c.2, by omega, by omega, if_neg (by simp only [c.1, c.2.1, c.2.2, ne_eq, not_true, or_self, not_false_eq_true])⟩
omit [Lock] in
theorem place_of (e : τ.placeOf M = .ok p) : τ.terms.viewOf M >>= τ.terms.place = .ok p ∧ (τ.entry p).nonce ≠ noNonce := by
  unfold Table.placeOf Table.place at e
  rcases c : τ.terms.viewOf M with _ | w <;> rw [c] at e
  · cases e
  simp only [Bind.bind, Except.bind] at e ⊢
  rcases c' : τ.terms.place w with _ | p' <;> rw [c'] at e
  · cases e
  dsimp only at e
  split at e <;> cases e
  next d => exact ⟨rfl, d⟩
theorem shape_views (ok : Y.Ok) (κ) : (shapeOf (Y.sh κ)).views = Y.G.V ∧ (shapeOf (Y.sh κ)).span = Y.row.L :=
  ⟨congrArg Shape.views (ok.shapes κ).2.1, congrArg Shape.span (ok.shapes κ).2.1⟩
/-- A message with a place in a table of a session names this place. -/
theorem view_eq (ok : Y.Ok) {keys} (ht : τ.terms = (shapeOf (Y.sh κ)).terms keys) (e : τ.placeOf M = .ok p) :
    Y.view M = p ∧ p < Y.G.V ∧ Noted Y M := by
  have h : ((shapeOf (Y.sh κ)).terms []).viewOf M >>= ((shapeOf (Y.sh κ)).terms []).place = .ok p := by
    have := (place_of e).1
    rwa [ht] at this
  have c : ∃ e : Fin Y.U × ℕ, let τ := (shapeOf (Y.sh e.1)).terms []; τ.viewOf M >>= τ.place = .ok e.2 := ⟨(κ, p), h⟩
  obtain ⟨⟨κ', p'⟩, c, ev⟩ : ∃ e : Fin Y.U × ℕ, (let τ := (shapeOf (Y.sh e.1)).terms []; τ.viewOf M >>= τ.place = .ok e.2) ∧
    Y.view M = e.2 := ⟨c.choose, c.choose_spec, dif_pos c⟩
  obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := named h
  obtain ⟨⟨c1, c2⟩, c3, -⟩ := named c
  refine ⟨?_, (shape_views ok κ).1 ▸ n4, κ, _, n5⟩
  have := (ok.shapes κ).2.2 κ' (c2.symm.trans ((congrArg (cut M 9) (c1.symm.trans n1)).trans n2))
  simp only [Shape.terms] at n3 c3 ev
  omega
theorem entry_eq (e : τ.placeOf M = .ok p) (hp : p < Y.G.V) : ∃ n, entriesOf τ ⟨p, hp⟩ = some (n, (τ.entry p).w1) :=
  ⟨_, if_neg (place_of e).2⟩
theorem keyFor_eq (ok : Y.Ok) {keys : Fin Y.K → Vec 6 Fq}
    (ht : τ.terms = (shapeOf (Y.sh κ)).terms (List.ofFn fun c => (PK.of a (keys c)).encode).flatten) (v : Fin Y.G.V) :
    τ.terms.keyFor v = (PK.of a (keys (Dealing.keyOf v))).encode := by
  have l (k : PK) : k.encode.length = 1952 := by
    rw [PK.encode_form, List.length_append, bitPack, List.length_ofFn, List.length_ofFn]
  have e : (List.ofFn fun c => (PK.of a (keys c)).encode).flatten =
      (List.range Y.K).flatMap fun c => if h : c < Y.K then (PK.of a (keys ⟨c, h⟩)).encode else [] := by
    rw [List.flatMap_def]
    exact congrArg _ (List.ext_getElem (by simp) fun c h _ => by simp [show c < Y.K by simpa using h])
  have hv : v.val / Y.row.L < Y.K := (Dealing.keyOf v).isLt
  rw [ht, Terms.keyFor, keyAt]
  simp only [Shape.terms, (shape_views ok κ).2]
  rw [e, cut_flat _ (fun c hc => by rw [dif_pos hc, l]) hv, dif_pos hv]
  rfl

/-- The test of a notarization whose polynomial and signers can be read. -/
theorem checkClaim_read (ok : Y.Ok) (l : Members) (M : Bytes) {b : Bytes} {φ who}
    (h1 : readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1) = .ok φ) (h2 : signers Y.s Y.s.t (b.drop Y.s.claimLen) = some who)
    {d : Dig} (hd : d = T (.g (.digest (b.take 64 ++ M)))) {ψ : Fin (Y.s.f + 1) → F} (hψ : (fun e => φ[e.val]!) = ψ)
    {chk : Party Y → Fin 32 → Fin 256} (hc : ∀ j, chk j = T (.g (.check d j (Locks.evalRow ψ (Y.G.x j))))) {σ : Core.Salt}
    (hσ : σ = T (.g (.salt d ψ))) : checkClaim (voting a T κ sid own) Y.s l M b =
      if ∀ j : Party Y, j.val + 1 ∈ who → l.Signed Y.O (j + 1) (statement (b.take 64) (.ofFn (chk j)) M)
        (signature Y.s (b.drop Y.s.claimLen) (who.idxOf (j.val + 1)))
      then .ok ⟨b.take 64, .ofFn d, .ofFn σ, M⟩ else .error .Signature := by
  subst hψ
  obtain ⟨⟨rise, inside⟩, -, -, len⟩ := signers_some h2
  have long : Y.s.claimLen ≤ b.length := by
    rw [List.length_drop, Spec.Setting.listLen] at len; omega
  have hφ : φ.length = Y.s.f + 1 := (readElems_ok.1 h1).1
  have eφ : List.ofFn (fun e : Fin (Y.s.f + 1) => φ[e.val]!) = φ := List.ext_getElem (by rw [List.length_ofFn, hφ]) fun e _ c => by
    rw [List.getElem_ofFn, getElem!_pos φ e c]
  have t64 : (b.take Y.s.claimLen).take 64 = b.take 64 := by
    rw [List.take_take, min_eq_left (by unfold Spec.Setting.claimLen; omega)]
  have body (j : Party Y) : Spec.check (voting a T κ sid own) (.ofFn d) 0 (j + 1) (valueAt φ (j + 1)) = .ofFn (chk j) := by
    rw [check_eq ok, hc, valueAt, hφ, Finset.sum_range, x_eq]; rfl
  have nd : who.Nodup := rise.imp ne_of_lt
  have salted : Spec.salt (voting a T κ sid own) (.ofFn d) φ = .ofFn σ :=
    (congrArg (Spec.salt _ _) eφ.symm).trans ((salt_eq ok d _).trans (congrArg _ hσ.symm))
  rw [checkClaim, if_neg (not_lt.2 long), readClaim, if_neg (by rw [List.length_take, min_eq_left long]; exact fun c => c rfl), h1]
  simp only [Bind.bind, Except.bind, pure, Except.pure, h2, t64, digest_eq ok, ← hd, Claim.accept, salted]
  refine if_congr ⟨fun c j hj => ?_, fun c j hj => ?_⟩ rfl rfl
  · have q := List.idxOf_lt_length_of_mem hj
    have := c _ q
    rw [getElem!_pos who _ q, List.getElem_idxOf q, Claim.body, body] at this
    exact this
  · have := inside _ (List.getElem_mem hj)
    obtain ⟨u, hu⟩ : ∃ u : Party Y, who[j] = u.val + 1 := ⟨⟨who[j] - 1, by omega⟩, by show _ = _ - 1 + 1; omega⟩
    have v := c u (hu ▸ List.getElem_mem hj)
    have at_j : who.idxOf (u.val + 1) = j := by rw [← hu, nd.idxOf_getElem]
    rw [at_j] at v
    rw [getElem!_pos who _ hj, hu, Claim.body, body]
    exact v
theorem checkClaim_bad (O : Oracles) (s : Spec.Setting) (l : Members) (M : Bytes) {b : Bytes}
    (h : ¬ ∃ φ who, readElems (b.take s.claimLen) 64 (s.f + 1) = .ok φ ∧ signers s s.t (b.drop s.claimLen) = some who) :
    checkClaim O s l M b = .error .Malformed := by
  rw [checkClaim]
  split
  · rfl
  next c =>
  rw [readClaim, if_neg (by rw [List.length_take, min_eq_left (not_lt.1 c)]; exact fun c => c rfl)]
  rcases e : readElems (b.take s.claimLen) 64 (s.f + 1) with k | φ
  · unfold readElems at e; split at e <;> cases e; rfl
  · rcases e' : signers s s.t (b.drop s.claimLen) with _ | who
    · simp only [Bind.bind, Except.bind, pure, Except.pure, e']
    · exact (h ⟨φ, who, e, e'⟩).elim
omit [Lock] in
/-- The signers of a list, as parties. -/
theorem listed_card {s : Spec.Setting} {who : List ℕ} {c : ℕ} (h : s.Rising who) (hc : who.length = c) :
    (Finset.univ.filter fun j : Fin s.n => j.val + 1 ∈ who).card = c := by
  rw [← hc, ← List.toFinset_card_of_nodup (h.1.imp ne_of_lt)]
  refine Finset.card_bij (fun j _ => j.val + 1) (fun j hj => List.mem_toFinset.2 (Finset.mem_filter.1 hj).2)
    (fun _ _ _ _ e => Fin.ext (Nat.succ_injective e)) fun u hu => ?_
  have := h.2 u (List.mem_toFinset.1 hu)
  have e : u - 1 + 1 = u := by omega
  exact ⟨⟨u - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm ▸ List.mem_toFinset.1 hu⟩, e⟩

section Challenge
omit [Lock]
variable {O O' : Oracles} {o o' : Spec.Opened} {ch ch' : Challenge}
theorem challenge_ok (h : o.challenge O τ = .ok ch) : o.tab = τ.tab ∧ τ.placeOf o.message = .ok ch.place ∧
    ch.mu = take 64 (O.h (take 64 (O.h (τ.terms.keyFor ch.place)) ++ Nilas.formatted [] (o.salt ++ o.message))) ∧
    ch.c = sampleInBall (O.h (take 48 (O.h (ch.mu ++ w1Encode (τ.entry ch.place).w1)))) := by
  unfold Opened.challenge at h
  split at h
  · cases h
  next c =>
  rcases e : τ.placeOf o.message with _ | p <;> simp only [e, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h
  subst h
  simp only [not_not.1 c, and_self]
/-- The challenge reads H at four points. -/
theorem challenge_congr (h : ∀ p, τ.placeOf o.message = .ok p → let pk := τ.terms.keyFor p
      let x := take 64 (O.h pk) ++ Nilas.formatted [] (o.salt ++ o.message); let y := take 64 (O.h x) ++ w1Encode (τ.entry p).w1
      O'.h pk = O.h pk ∧ O'.h x = O.h x ∧ O'.h y = O.h y ∧ O'.h (take 48 (O.h y)) = O.h (take 48 (O.h y))) :
    o.challenge O' τ = o.challenge O τ := by
  unfold Opened.challenge
  split
  · rfl
  rcases e : τ.placeOf o.message with _ | p
  · rfl
  obtain ⟨h1, h2, h3, h4⟩ := h p e
  simp only [Bind.bind, Except.bind, h1, h2, h3, h4]
end Challenge
theorem finalize_refused {O : Oracles} {y : Holding} {o : Spec.Opened} {e} (tab : y.tab = τ.tab) (h : o.challenge O τ = .error e) :
    y.finalize O τ o.message o = .error e := by
  have ht : y.on τ = .ok () := if_pos tab
  simp only [Holding.finalize, ht, h, Bind.bind, Except.bind, ne_eq, not_true, if_false]
theorem notarize_refused {O : Oracles} {y : Holding} {e} (tab : y.tab = τ.tab) (h : τ.placeOf M = .error e) :
    y.notarize O τ M = .error e := by
  have ht : y.on τ = .ok () := if_pos tab
  simp only [Holding.notarize, ht, h, Bind.bind, Except.bind]
omit [Lock] in
theorem mark_free {n : ℕ} (hp : p < n) (v : Bytes) : mark (.replicate n (zeros 64)) p v = .ok ((List.replicate n (zeros 64)).set p v) :=
  if_neg fun c => c.1 (by simp [hp])
omit [Lock] in
theorem mark_length {marks l : List Bytes} {v : Bytes} (h : mark marks p v = .ok l) : l.length = marks.length := by
  unfold mark at h
  split at h <;> cases h
  exact List.length_set

end Refine.Freshet.Whole.Votes
