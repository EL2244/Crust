import Refine.Freshet.Proof.Game.Rel
import Refine.Freshet.Proof.Members
/-! # The model's two votes, on bytes -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

omit [Lock] in
/-- Programs that each give one value. -/
theorem fixed_all {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) {n : ℕ} {p : Fin n → Prog Q R α} {v : Fin n → α}
    (h : ∀ j, Common.fixed f (p j) = PMF.pure (v j)) : Common.fixed f (each n p) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fixed_then, h, PMF.pure_bind, fixed_then, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
omit [Lock] in
theorem fix_front {n : ℕ} (f : Fin n → Fin 256) (y : Bytes) : fix n (List.ofFn f ++ y) = f := funext fun e => by
  rw [fix, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact e.isLt), List.getD_eq_getElem _ _ (by
    rw [List.length_ofFn]; exact e.isLt), List.getElem_ofFn]

variable {g : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Views.State Y.St} {i : Party Y} {T : Table}
theorem fixed_G (z : Views.GIn Y.St) : Common.fixed g (Views.hashG z) = PMF.pure (g (.g z)) := rfl
theorem fixed_tags {d b} {y : Party Y → F} : Common.fixed g (each Y.s.n fun j => Views.hashG (.tag d b i j (y j))) =
    PMF.pure fun j => g (.g (.tag d b i j (y j))) := fixed_all g fun _ => fixed_G _
theorem fix_first (O : Oracles) (Φ o p) (d : Dig) : fix 32 (firstVote O g Φ o p i d) =
    g (.g (.check d i (Views.firstLock (St := Y.St) Φ (g (.g (.mult d))) 0 (Y.St.x i)))) := by
  simp only [firstVote, ballotBytes, List.append_assoc]
  exact fix_front ..
theorem take_first (O : Oracles) (Φ o p) (d : Dig) :
    (firstVote O g Φ o p i d).take 32 = .ofFn (fix 32 (firstVote O g Φ o p i d)) :=
  (Refine.Nilas.ofFn_fix_le _ _ (by simp only [firstVote, ballotBytes, List.length_append, List.length_ofFn]; omega)).symm

/-- The first notarize vote of a party in a view. -/
theorem serve_first (O : Oracles) (o : Offsets Y) (h : Laid a m T) (hi : i ∉ Y.C)
    (tabs : ∀ κ < Y.count, m.tabs i κ = some (fix 64 T.tab, Y.entries T.bytes κ)) {M : Bytes} {p : ℕ} (e : T.placeOf M = .ok p)
    {Φ} (hΦ : m.locks p = some Φ) (h1 : m.v1 i p = none) {d : Dig} (hd : d = g (.g (.digest (T.tab ++ M)))) :
    Common.fixed g ((Option.map (fun w => ballotBytes O i false d (.ofFn w.chk) (w.row + Views.firstLock (St := Y.St)
        (fun k _ => Locks.evalRow (o.row p k)) (g (.g (.mult d))) 0) w.tags) <$> ask (.notarize i p M)).serve (under a k) m) =
      PMF.pure (some (firstVote O g Φ o p i d),
        { m with v1 := update m.v1 i (update (m.v1 i) p (some (M, d, fix 32 (firstVote O g Φ o p i d)))) }) := by
  obtain ⟨hv, -, hp, n, hn⟩ := h.place e
  rw [serve_map, serve_ask, fixed_over, Views.step]
  simp only [hΦ, tabs _ hp]
  rw [if_pos ⟨hi, hv, h1, by rw [hn]; rfl⟩, ofFn_fix _ _ h.tab, fixed_then, fixed_G, PMF.pure_bind, ← hd, fixed_then, fixed_G,
    PMF.pure_bind, fixed_then, fixed_tags, PMF.pure_bind, fixed_then, fixed_G, PMF.pure_bind, fixed_now,
    PMF.pure_map, fix_first]
  rfl

/-- The first finalize vote of a party in a view, on a notarization that passes. -/
theorem serve_second (O : Oracles) (o : Offsets Y) (h : Laid a m T) (hi : i ∉ Y.C)
    (tabs : ∀ κ < Y.count, m.tabs i κ = some (fix 64 T.tab, Y.entries T.bytes κ)) {M : Bytes} {p : ℕ} (e : T.placeOf M = .ok p)
    {Φ} (hΦ : m.locks p = some Φ) (h3 : m.v3 i p = none) {d : Dig} (hd : d = g (.g (.digest (T.tab ++ M))))
    {key} (hk : m.keys (p / Y.S.cap) = some key) {φ : Fin (Y.s.f + 1) → F} {listed : Finset (Party Y)}
    (card : listed.card = Y.s.t) (voted : ∀ j ∈ listed, j ∉ Y.C →
      m.v1 j p = some (M, d, g (.g (.check d j (Locks.evalRow φ (Y.St.x j)))))) {c : Fin 256 → ℤ}
    (hc : c = sampleInBall (g (.h (take 48 (g (.h (take 64 (g (.h (take 64 (g (.h (PK.of a key.t).encode)) ++
      Core.formatted (g (.g (.salt d φ))) M))) ++ w1Encode (T.entry p).w1))))))) :
    Common.fixed g ((Option.map (fun w => ballotBytes O i true d (.ofFn w.check) (w.row + Locks.evalRow (o.row p 3)) w.tags ++
        pack (.ofFn (w.ct + o.nonce p + scale c (o.key (p / Y.S.cap))))) <$>
      ask (.finalize i p M φ listed fun j => g (.g (.check d j (Locks.evalRow φ (Y.St.x j)))))).serve (under a k) m) =
      PMF.pure (some (secondVote O g m T o Φ i p d c), { m with v3 := update m.v3 i (update (m.v3 i) p (some M)) }) := by
  obtain ⟨hv, -, hp, n, hn⟩ := h.place e
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.shaped.nonces _ (h.ready.1 _ hp).2 n n.isLt)
  rw [serve_map, serve_ask, fixed_over, Views.step]
  simp only [hΦ, tabs _ hp, hk, hn, hy]
  rw [if_pos ⟨hi, hv, h3⟩, ofFn_fix _ _ h.tab, fixed_then, fixed_G, PMF.pure_bind, ← hd, fixed_then, Views.passes, fixed_then,
    fixed_all g (v := fun _ => True) fun j => by rw [fixed_then, fixed_G, PMF.pure_bind, fixed_now, eq_self],
    PMF.pure_bind, fixed_now, PMF.pure_bind, if_pos ⟨card, fun _ _ => trivial, voted⟩]
  rw [fixed_then, fixed_G, PMF.pure_bind, fixed_then, show Common.fixed g (Common.digest Views.hashH _ _) = PMF.pure _ from rfl,
    PMF.pure_bind, fixed_then, show Common.fixed g (Common.challengeOf Views.hashH _ _) = PMF.pure _ from rfl, PMF.pure_bind]
  dsimp only
  rw [fixed_then, fixed_tags, PMF.pure_bind, fixed_then, fixed_G, PMF.pure_bind, fixed_then, fixed_G,
    PMF.pure_bind, fixed_now, PMF.pure_map, ← hc]
  refine congrArg (fun v => PMF.pure (some v, _)) ?_
  simp only [secondVote, nonceShare, keyShare, hn, hy, hk, Option.bind_some, Option.map_some, Option.getD_some, scale_add]
  refine congrArg (fun z : Share Y => _ ++ pack (.ofFn z)) ?_
  abel

/-! ## Marks -/
omit [Lock] in
theorem mark_again {marks l : List Bytes} {p : ℕ} {v : Bytes} (h : mark marks p v = .ok l)
    (hz : marks[p]! = zeros 64 → v = zeros 64) : l = marks := by
  unfold mark at h
  split at h
  · cases h
  next c =>
  cases h
  have e : marks[p]! = v := by
    by_cases z : marks[p]! = zeros 64
    · rw [z, hz z]
    · exact not_not.1 fun e => c ⟨z, e⟩
  by_cases hp : p < marks.length
  · rw [← e, getElem!_pos marks p hp, List.set_getElem_self]
  · exact List.set_eq_of_length_le (not_lt.1 hp)
omit [Lock] in
theorem mark_set {marks l : List Bytes} {p : ℕ} {v : Bytes} (h : mark marks p v = .ok l) :
    (l[p]! = zeros 64 → v = zeros 64) ∧ ∀ u ≠ p, l[u]! = marks[u]! := by
  unfold mark at h
  split at h <;> cases h
  refine ⟨fun e => ?_, fun u hu => by simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hu.symm]⟩
  by_cases hp : p < marks.length
  · rwa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hp] at e
  · rw [getElem!_neg _ _ (by rwa [List.length_set])] at e; cases e

/-! ## The hashes of the code on the tables -/
section Hashes
variable {O : Oracles} (ht : ∀ z, Encodable z → ans Y O z = g z)
include ht
theorem digest_eq (tab M : Bytes) : Spec.digest O tab M = .ofFn (g (.g (.digest (tab ++ M)))) := by
  rw [← ht (.g (.digest _)) trivial]; exact (ofFn_fix _ _ (Refine.Nilas.first_length ..)).symm
theorem check_eq (d : Dig) (j : Party Y) (y : F) : Spec.check O (.ofFn d) 0 (j + 1) y = .ofFn (g (.g (.check d j y))) := by
  rw [← ht (.g (.check ..)) trivial]; exact (ofFn_fix _ _ (Refine.Nilas.first_length ..)).symm
theorem salt_eq (d : Dig) (φ : Fin (Y.s.f + 1) → F) : Spec.salt O (.ofFn d) (.ofFn φ) = .ofFn (g (.g (.salt d φ))) := by
  rw [← ht (.g (.salt ..)) trivial]; exact (ofFn_fix _ _ (Refine.Nilas.first_length ..)).symm
/-- The test of a notarization whose polynomial and signers can be read. -/
theorem checkClaim_read {l : Members} (hl : l.keys.length = 1952 * Y.s.n) (M : Bytes) {b : Bytes} {φ who}
    (h1 : readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1) = .ok φ) (h2 : signers Y.s Y.s.t (b.drop Y.s.claimLen) = some who)
    {d : Dig} (hd : d = g (.g (.digest (b.take 64 ++ M)))) : checkClaim O Y.s l M b =
      if ∀ j : Party Y, j.val + 1 ∈ who → O.verify 65 (keyAt l.keys j) (stringOf l j (statement (b.take 64)
        (.ofFn (g (.g (.check d j (Locks.evalRow (fun e : Fin (Y.s.f + 1) => φ[e.val]!) (Y.St.x j)))))) M))
        (signature Y.s (b.drop Y.s.claimLen) (who.idxOf (j.val + 1))) = true
      then .ok ⟨b.take 64, .ofFn d, .ofFn (g (.g (.salt d fun e => φ[e.val]!))), M⟩ else .error .Signature := by
  obtain ⟨⟨rise, inside⟩, -, -, len⟩ := signers_some h2
  have long : Y.s.claimLen ≤ b.length := by
    rw [List.length_drop, Spec.Setting.listLen] at len; omega
  have hφ : φ.length = Y.s.f + 1 := (readElems_ok.1 h1).1
  have eφ : List.ofFn (fun e : Fin (Y.s.f + 1) => φ[e.val]!) = φ := List.ext_getElem (by rw [List.length_ofFn, hφ]) fun e _ c => by
    rw [List.getElem_ofFn, getElem!_pos φ e c]
  have t64 : (b.take Y.s.claimLen).take 64 = b.take 64 := by
    rw [List.take_take, min_eq_left (by unfold Spec.Setting.claimLen; omega)]
  have body (j : Party Y) : Spec.check O (.ofFn d) 0 (j + 1) (valueAt φ (j + 1)) =
      .ofFn (g (.g (.check d j (Locks.evalRow (fun e : Fin (Y.s.f + 1) => φ[e.val]!) (Y.St.x j))))) := by
    rw [check_eq ht, valueAt, hφ, Finset.sum_range]; rfl
  have nd : who.Nodup := rise.imp ne_of_lt
  rw [checkClaim, if_neg (not_lt.2 long), readClaim, if_neg (by rw [List.length_take, min_eq_left long]; exact fun c => c rfl), h1]
  simp only [Bind.bind, Except.bind, pure, Except.pure, h2, t64, digest_eq ht, ← hd, Claim.accept, ← salt_eq ht, eφ]
  refine if_congr ⟨fun c j hj => ?_, fun c j hj => ?_⟩ rfl rfl
  · have q := List.idxOf_lt_length_of_mem hj
    have := (c _ q).2.2
    rw [getElem!_pos who _ q, List.getElem_idxOf q, Claim.body, body] at this
    exact this
  · have := inside _ (List.getElem_mem hj)
    obtain ⟨u, hu⟩ : ∃ u : Party Y, who[j] = u.val + 1 := ⟨⟨who[j] - 1, by omega⟩, by show _ = _ - 1 + 1; omega⟩
    have v := c u (hu ▸ List.getElem_mem hj)
    have at_j : who.idxOf (u.val + 1) = j := by rw [← hu, nd.idxOf_getElem]
    rw [at_j] at v
    rw [getElem!_pos who _ hj, hu, Claim.body, body]
    exact ⟨by omega, by rw [hl, Nat.mul_div_cancel_left _ (by omega)]; omega, v⟩
end Hashes
theorem checkClaim_bad (O : Oracles) (l : Members) (M : Bytes) {b : Bytes}
    (h : ∀ φ who, readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1) = .ok φ → signers Y.s Y.s.t (b.drop Y.s.claimLen) = some who → False) :
    checkClaim O Y.s l M b = .error .Malformed := by
  rw [checkClaim]
  split
  · rfl
  next c =>
  rw [readClaim, if_neg (by rw [List.length_take, min_eq_left (not_lt.1 c)]; exact fun c => c rfl)]
  rcases e : readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1) with k | φ
  · unfold readElems at e; split at e <;> cases e; rfl
  · rcases e' : signers Y.s Y.s.t (b.drop Y.s.claimLen) with _ | who
    · simp only [Bind.bind, Except.bind, pure, Except.pure, e']
    · exact (h φ who e e').elim
/-- The spice of the code is that of the base. -/
theorem ballot_base (C : Calls Y) : ballotBytes (Y := Y) (C.O g a) = ballotBytes C.base := by
  funext i final d chk row tags
  simp only [ballotBytes, spice, bytesG, C.apart g a "freshet/spice" (by simp)]
theorem first_base (C : Calls Y) : firstVote (Y := Y) (C.O g a) = firstVote C.base := by
  funext g Φ o p i d; simp only [firstVote, ballot_base]
theorem second_base (C : Calls Y) : secondVote (Y := Y) (C.O g a) = secondVote C.base := by
  funext g m T o Φ i p d c; simp only [secondVote, ballot_base]
omit [Lock] in
/-- A signed string fixes its body. -/
theorem body_of_string {l : Members} {j : Party Y} {x y : Bytes} (h : stringOf l j x = stringOf l j y) : x = y := by
  simpa only [stringOf, Nilas.formatted, Members.message, List.cons_append, List.cons.injEq, List.append_cancel_left_eq,
    true_and] using h

end Refine.Freshet.Code
