import Refine.Nunatak.Proof.Keygen.Bind.Top
import Refine.Nunatak.Witness.Keygen
/-! # The public calls of key generation can be played, and checked refuses another digest

At the constant hashes of Witness/Keygen the premises of Drives hold together, and three parties reach shares on the public
calls, in key generation and in an import. All digests are equal there, so the control changes the digest in a head by hand. -/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness.Binding
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Honest Drive

/-- The premises of Drives hold together, and the parties reach three shares. -/
def Driven : Prop := Words64 → ∀ E : nunatak.Ext, ∃ (X : nunatak.Ext) (H : Hashes) (own : Party → Bytes) (fresh : Party → Str32)
  (keys : Std.Array (alloc.vec.Vec U8) 3#usize), @Runs X H ∧ Distinct (identityKeys keys) ∧
  (∀ p, (identityKeys keys p).length < 2 ^ 30) ∧ KemAgrees H own ∧
  (∃ roles ρ, ∃ x : Party → nunatak.keygen.Keygen, IsRoles roles ρ ∧ (∀ p, Holds H (own p) (x p) (.init p ρ (fresh p))) ∧
    ∃ y : Party → nunatak.keygen.Share, @inPublic X (.Generate roles) 8 keys (.ofFn x) = ok (some (.ofFn y))) ∧
  ∃ (K : Dealing) (x : Party → nunatak.keygen.Keygen), tOf (expandA K.rho) (∑ p, K.piece p) = K.t ∧
    (∀ p, HoldsImport H (own p) K (x p) (.init p (.refl _) (fresh p))) ∧
    ∃ y : Party → nunatak.keygen.Share, @inPublic X .Import 3 keys (.ofFn x) = ok (some (.ofFn y))
/-- For each party, checked takes two replies whose heads hold its digest, and refuses (Order) when the head of either holds
another digest and all else is equal. -/
def Refused : Prop := Words64 → ∀ (E : nunatak.Ext) (p : Party), ∃ (X : nunatak.Ext) (H : Hashes) (own : Bytes) (st : State H)
  (y : nunatak.keygen.Bound) (c c' : Bytes), @Runs X H ∧ Holds H own y.state st ∧ st.me = p ∧
  c.length = (lower p).val * 1568 ∧ c'.length = (higher p).val * 1568 ∧ let d := bytes y.digest.val
  ∀ (first second : Slice U8) (e e' : Bytes), e.length = 64 → e'.length = 64 → bytes first.val = headOf (lower p) e ++ c →
    bytes second.val = headOf (higher p) e' ++ c' → ∃ r, @nunatak.keygen.Bound.checked X y first second = ok r ∧
      if e = d ∧ e' = d then ∃ z, r = .Ok z else r = .Err .Order

def single (n : U8) : alloc.vec.Vec U8 := .from [n] (by simp; scalar_tac)
def numbered : Std.Array (alloc.vec.Vec U8) 3#usize := Array.make 3#usize [single 0#u8, single 1#u8, single 2#u8]
theorem numbered_keys (p : Party) : identityKeys numbered p = [.ofNat 256 p] := by
  fin_cases p <;> simp [identityKeys, numbered, single, bytes, Array.make] <;> rfl
theorem numbered_distinct : Distinct (identityKeys numbered) :=
  ⟨fun p => by simp [numbered_keys], fun p p' e => by
    rw [numbered_keys, numbered_keys] at e
    revert p p'; decide⟩
def inOrder : nunatak.Roles := ⟨0#usize, 1#usize, 2#usize⟩
theorem inOrder_roles : IsRoles inOrder (.refl _) := ⟨rfl, rfl, rfl⟩
theorem roles_one {r : nunatak.Roles} {ρ ρ' : Roles} (a : IsRoles r ρ) (b : IsRoles r ρ') : ρ = ρ' :=
  Equiv.ext fun i => Fin.ext (by
    fin_cases i
    exacts [a.1.symm.trans b.1, a.2.1.symm.trans b.2.1, a.2.2.symm.trans b.2.2])
theorem party_val (p : Party) : (⟨BitVec.ofNat _ p⟩ : Usize).val = p := usize_mk_val p (by have := usize_big; omega)
theorem moved {H : Hashes} {own K K' x} {st : State H} (h : HoldsImport H own K' x st) (e : K'.bytesFor st.me = K.bytesFor st.me) :
    HoldsImport H own K x st := by
  have a := dealing_parts K st.me
  have a' := dealing_parts K' st.me
  have pk : (PK.of K'.key.1 K'.t).encode = (PK.of K.key.1 K.t).encode := by rw [← a.2.1, ← a'.2.1, e]
  have t0 : modq (low K'.t) = modq (low K.t) := Option.some.inj (by rw [← a.2.2.1, ← a'.2.2.1, e])
  have rho : K'.rho = K.rho := by rw [← (whole_dealing K).1, ← (whole_dealing K').1, pk]
  have t : K'.t = K.t := by rw [← (whole_dealing K).2, ← (whole_dealing K').2, pk, t0]
  have piece (j) (d : j ≠ st.me) : K'.piece j = K.piece j := by
    rw [Dealing.bytesFor, Dealing.bytesFor, pk, t0, List.append_cancel_left_eq, others_eq, List.flatMap_cons, List.flatMap_singleton,
      List.flatMap_cons, List.flatMap_singleton] at e
    obtain ⟨u, v⟩ := List.append_inj e (by simp)
    have one {s s' : ModPair} (w : packQ (pairVals s) = packQ (pairVals s')) : s = s' := by
      rw [← valsPair_pairVals s, packQ_injective (by decide) w, valsPair_pairVals]
    rcases (by decide : ∀ p j : Party, j ≠ p → j = (if p = 0 then 1 else 0) ∨ j = if p = 2 then 1 else 2) _ _ d with rfl | rfl
    exacts [one u, one v]
  obtain ⟨n₁, n₂, -⟩ := Session.near st.me
  exact { h with
    pieces := fun j d => piece j d ▸ h.pieces j d
    key := by rw [← rho, ← pk, ← t0]; exact h.key
    t := by rw [← rho, ← t, ← piece _ n₁, ← piece _ n₂]; exact h.t }
section
variable [nunatak.Ext] {H : Hashes} (R : Runs H)
include R
def ownAt (_ : Hashes) : Bytes := bytes (zA 32#usize).val
theorem started (p : Party) : ∃ x, Holds H (ownAt H) x (.init p (.refl _) (freshOf H (ownAt H) 0)) := by
  obtain ⟨r, -, g⟩ := spec_imp_exists ((calls R).new ⟨BitVec.ofNat _ p⟩ inOrder (zA _) 0#u64)
  cases r with
  | none => exact absurd ⟨by rw [party_val]; exact p.2, _, inOrder_roles⟩ g
  | some x =>
    obtain ⟨p', ρ, e, hr, h⟩ := g
    obtain rfl : p = p' := Fin.ext ((party_val p).symm.trans e)
    obtain rfl := roles_one inOrder_roles hr
    exact ⟨x, h⟩
theorem taken_on (mine : Std.Array U8 32#usize) (K : Dealing) (p : Party) :
    ∃ x, HoldsImport H (bytes mine.val) K x (.init p (.refl _) (freshOf H (bytes mine.val) 0)) := by
  obtain ⟨s, es⟩ := exists_slice (K.handed H p) (by rw [handed_length R]; omega)
  obtain ⟨r, -, g⟩ := spec_imp_exists ((imports R).start ⟨BitVec.ofNat _ p⟩ s mine 0#u64)
  cases r with
  | Err a => exact absurd ⟨p, K, party_val p, es⟩ g.2
  | Ok x =>
    obtain ⟨p', K', e, b, h⟩ := g
    obtain rfl : p = p' := Fin.ext ((party_val p).symm.trans e)
    exact ⟨x, moved h (List.append_inj_left (b.symm.trans es) ((bytesFor_length ..).trans (bytesFor_length ..).symm))⟩
theorem taken (K : Dealing) (p : Party) : ∃ x, HoldsImport H (ownAt H) K x (.init p (.refl _) (freshOf H (ownAt H) 0)) :=
  taken_on R _ K p
end
theorem driven_of (B : Bound) : Driven := by
  intro w E
  letI := XX E
  have R := runs E
  obtain ⟨-, -, -, D⟩ := B w HH R
  have short (p) : (identityKeys numbered p).length < 2 ^ 30 := by simp [numbered_keys]
  choose x hx using started R
  let K : Dealing := ⟨0, tOf (expandA 0) (∑ _p : Party, 0), fun _ => 0⟩
  choose x' hx' using taken R K
  refine ⟨XX E, HH, fun _ => ownAt HH, fun _ => freshOf HH (ownAt HH) 0, numbered, R, numbered_distinct, short, kem_ok _,
    ⟨inOrder, .refl _, x, inOrder_roles, hx, ?_⟩, K, x', rfl, hx', ?_⟩
  · obtain ⟨r, e, y, -, -, rfl, -⟩ := spec_imp_exists ((generates w HH R).2.2.2.1 _ x _ _ _ inOrder_roles hx (kem_ok _))
    exact ⟨y, ((D _ x _ _ numbered_distinct short (kem_ok _)).1 _ _ inOrder_roles hx).trans e⟩
  · obtain ⟨r, e, y, -, rfl, -⟩ := spec_imp_exists ((imported w HH R).2.1 _ x' K _ rfl hx' (kem_ok _))
    exact ⟨y, ((D _ x' _ _ numbered_distinct short (kem_ok _)).2 K rfl hx').trans e⟩
theorem named_head (p : Party) {c d e : Bytes} (hc : c.length = p.val * 1568) (hd : d.length = 64) (he : e.length = 64) :
    named p (p.val * 1568) d (headOf p e ++ c) = if e = d then .ok () else .error .Order := by
  have l : (headOf p e).length = 85 := by simp [headOf, ascii, he]
  rw [named, if_neg (by simp [l, hc]), List.take_left' l]
  exact if_congr (by simp [headOf]) rfl rfl
theorem refused_of (B : Bound) : Refused := by
  intro w E p
  letI := XX E
  have R := runs E
  obtain ⟨G, -⟩ := B w HH R
  have P := plan_generate (fun _ => []) R (kem_ok fun _ => ownAt HH) (fun _ => freshOf HH (ownAt HH) 0) inOrder_roles G
  generalize inputOf _ = input at P
  generalize replyOf _ = reply at P
  choose x hx using started R
  obtain ⟨y₀, -, n₁, b₀⟩ := P.one (x := x) (z := fun _ => alloc.vec.Vec.deref (alloc.vec.Vec.new U8)) (by omega : 0 < 9)
    (fun p => ⟨_, hx p, rfl⟩) fun p => by rw [P.zero]; rfl
  obtain ⟨i₁, c₁, -⟩ := P.hand (v := fun p => (y₀ p).2) (by omega) b₀
  obtain ⟨y₁, -, n₂, -⟩ := P.one (z := fun p => alloc.vec.Vec.deref (i₁ p)) (by omega) n₁ fun p => by rw [deref_val', c₁]
  obtain ⟨st, a, i⟩ := n₂ p
  obtain ⟨s, me⟩ := P.stage _ (by omega) p st i
  obtain ⟨o, eo, -⟩ := P.step 2 (by omega) p (y₁ p).1 st i
  have dl : (bytes (zA 64#usize).val).length = 64 := by simp
  refine ⟨XX E, HH, _, st, ⟨(y₁ p).1, zA _⟩, reply 1 (lower p), reply 1 (higher p), R, a, me, (P.two _).1, (P.two _).1,
    fun first second e e' le le' hf hs => ?_⟩
  obtain ⟨r, er, g⟩ := spec_imp_exists ((P.calls p).checked ⟨(y₁ p).1, zA _⟩ st first second a s)
  have l (q : Party) {u : Bytes} (h : u.length = 64) : (headOf q u).length = 85 := by simp [headOf, ascii, h]
  rw [me, hf, hs, unbound, named_head _ (P.two _).1 dl le, named_head _ (P.two _).1 dl le', List.drop_left' (l _ le),
    List.drop_left' (l _ le'), ← (P.two p).2] at g
  refine ⟨r, er, ?_⟩
  by_cases u : e = bytes (zA 64#usize).val
  · by_cases v : e' = bytes (zA 64#usize).val
    · rw [if_pos u, if_pos v] at g
      rw [if_pos ⟨u, v⟩]
      change Gives r (next HH (ownAt HH) st (early HH (y₁ p).1 st) (input 2 p)) _ at g
      obtain ⟨z, hz, -⟩ := Gives.ok (eo ▸ g)
      exact ⟨z, hz⟩
    · rw [if_pos u, if_neg v] at g
      rw [if_neg fun h => v h.2]
      cases r
      exacts [g.elim, congrArg _ g]
  · rw [if_neg u] at g
    rw [if_neg fun h => u h.1]
    cases r
    exacts [g.elim, congrArg _ g]
theorem driven : Driven := driven_of bound
theorem refused : Refused := refused_of bound

end Refine.Nunatak.Keygen.Witness.Binding
