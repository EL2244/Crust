import Refine.Stateless.Statement.Sets
import Refine.Stateless.Proof.Rounds
import Refine.Stateless.Proof.Verdict
import Common.Tools.Encoding
/-! # Equal views give equal key tags -/
noncomputable section
namespace Refine.Stateless.Sets
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open nunatak_stateless

theorem flat_inj {α : Type} (l : List α) (f g : α → Bytes) (n : ℕ) (hf : ∀ a, (f a).length = n) (hg : ∀ a, (g a).length = n)
    (h : l.flatMap f = l.flatMap g) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hf, hg])
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [h1, ih h2 b hb]

theorem tagBytes_inj : Injective Nunatak.tagBytes := fun τ τ' h => by
  have hq : q ≤ 2 ^ 24 := by decide
  have := bitPack_inj (b := 24) (by norm_num) (fun i => (ZMod.val_lt (τ i)).trans_le hq)
    (fun i => (ZMod.val_lt (τ' i)).trans_le hq) h
  exact funext fun i => ZMod.val_injective _ (congrFun this i)

theorem row_len (f : Fin 256 → Tag) : ((List.finRange 256).flatMap fun c => Nunatak.tagBytes (f c)).length = 27 * 256 := by
  have := Refine.Stateless.tags_length ((List.finRange 256).map f)
  rw [List.flatMap_map, List.length_map, List.length_finRange] at this
  exact this

theorem setBytes_inj : Injective setBytes := fun U U' h => by
  funext p c
  have h1 := flat_inj _ _ _ (27 * 256) (fun p => row_len (U p)) (fun p => row_len (U' p)) h p
    (by cases p <;> simp [highs, lows])
  have h2 := flat_inj _ _ _ 27 (fun c => by simp [Nunatak.tagBytes, bitPack_length])
    (fun c => by simp [Nunatak.tagBytes, bitPack_length]) h1 c (by simp)
  exact tagBytes_inj h2

variable {T : Streams} {O : Oracles}
theorem own_slot {k : keys.Keys} {r : party.Run} {x : Carried} {ps} (hr : r.role ≠ .Dealer) (h : opens T O.mac k r x = .ok ps) :
    x.2[slotAt (placeOf r.role) 0]! = (r.sent.val[0]!).map fun y => slotOf T (bytes k.kd.val) (bytes y.val) := by
  have p0 : ¬ 0 = placeOf r.role := by cases hc : r.role <;> simp_all [placeOf]
  unfold opens at h
  simp only at h
  split at h
  · cases h
  rw [show List.range 3 = [0, 1, 2] from rfl, List.mapM_cons, if_neg p0] at h
  by_contra c
  rw [if_pos (Or.inl c)] at h
  cases h

theorem xor_inj (f : ℕ → Fin 256) {a b : Bytes} (h : xor a f = xor b f) : a = b := by
  have l : a.length = b.length := by simpa [xor] using congrArg List.length h
  refine List.ext_getElem l fun i h1 h2 => ?_
  have := congrArg (·[i]?) h
  simp [xor, h1, h2] at this
  have lt (x y : Fin 256) : x.val ^^^ y.val < 256 := Nat.xor_lt_two_pow (n := 8) x.isLt y.isLt
  have t := congrArg Fin.val this
  have a1 := lt a[i] (f i)
  have a2 := lt b[i] (f i)
  have t' : a[i].val ^^^ (f i).val = b[i].val ^^^ (f i).val := by
    have u : (a[i].val ^^^ (f i).val) % 256 = (b[i].val ^^^ (f i).val) % 256 := by simpa using t
    rwa [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at u
  exact Fin.ext (Nat.xor_left_injective t')

theorem sealed_inj {mac k n n' v i l m m'} (hn : n ≠ List.replicate 64 0) (hn' : n' ≠ List.replicate 64 0) (ln : n.length = 64)
    (ln' : n'.length = 64) (k' : Bytes) (key : n = n' → k = k') (h : sealedAs T mac k n v i l m = sealedAs T mac k' n' v i l m') :
    m = m' := by
  simp only [sealedAs, if_neg hn, if_neg hn', sealed] at h
  obtain ⟨e, h⟩ := List.append_inj h (by rw [ln, ln'])
  obtain rfl := key e
  exact xor_inj _ (List.append_inj' h (by simp)).1

theorem slots_inj : ∀ (a b : List (Option Bytes)), a.length = b.length → (∀ s ∈ a, ∀ y ∈ s, y.length = 64) →
    (∀ s ∈ b, ∀ y ∈ s, y.length = 64) → (a.flatMap fun s => s.elim [0] (1 :: ·)) = (b.flatMap fun s => s.elim [0] (1 :: ·)) → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, l, _, _, _ => by simp at l
  | _ :: _, [], l, _, _, _ => by simp at l
  | s :: a, t :: b, l, ha, hb, h => by
    have ih := slots_inj a b (by simpa using l) (fun s hs => ha s (by simp [hs])) (fun s hs => hb s (by simp [hs]))
    simp only [List.flatMap_cons] at h
    cases s <;> cases t
    · simp at h; rw [ih h]
    · simp at h
    · simp at h
    · rename_i y z
      simp only [Option.elim, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨e, h⟩ := List.append_inj h (by rw [ha (some y) (by simp) y rfl, hb (some z) (by simp) z rfl])
      rw [e, ih h]

variable [nunatak_stateless.Ext]
/-- What reply E + 1 leaves as sent to the dealer. -/
theorem sent {K e k r r' x} (R : Rounds T O K e k) (h : Proving T O K e k r r' x) : r'.role = r.role ∧ ∃ m,
    (r'.sent.val[0]!).map (bytes ·.val) = some (sealedAs T O.mac (bytes (k.pair.val[(listing r.session).D]!).val)
      (bytes (k.names.val[(listing r.session).D]!).val) (bytes r'.view.val) e (listing r.session).D m) ∧
    .ofFn (T.view (ascii "held-set") (bytes r'.view.val ++ setBytes (provesWith O K e r))) <:+ m := by
  obtain ⟨d, x, p, v, o, r₁, y, car, ho, nv, hr, hs, ey⟩ := h.sends
  obtain ⟨att, g, begun⟩ := h.begun
  obtain ⟨x1, x6, rd, live, rep⟩ := h.round
  have hb : Begun (listing r.session) (setting O K (listing r.session) e g 0 0) { r with view := v } :=
    ⟨begun.1, begun.2, begun.3, begun.4⟩
  obtain ⟨due, suf⟩ := R.binds { r with view := v } p r.view o r₁ g 0 0 hb h.keys.2.2.1 att h.keys.2.2.2
    (by show r.exchanges.val ≠ 0; omega) rd hr
  have er : r.round.val = r.exchanges.val := by rw [rd]
  obtain ⟨ea, -⟩ := (R.early { r with view := v } p r.view (.Ok o) r₁).2 (by show r.round.val ≤ r.exchanges.val + 2; omega) hr
  have role : r.role ≠ .Dealer := by rcases begun.role with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a]
  have e1 : r₁.me = r.me := by rw [ea]
  have e2 : r₁.parties = r.parties := by rw [ea]
  have e3 : r₁.round = r.round := by rw [ea]
  have e4 : r₁.report = r.report := by rw [ea]
  have e5 : r₁.view = v := by rw [ea]
  have e6 : r₁.role = r.role := by rw [ea]
  have hv := begun.session.2.1
  have ep : r.parties = r.session.roles := begun.session.2.2.1
  have st := R.step r d x p v (.Ok o) r₁ [] live car ho nv (by rw [if_neg role]; exact hr) (by
    rintro _ ⟨⟩
    refine ⟨by rw [e1]; exact begun.session.2.2.2.1, ?_, by rw [e3, er]; omega, by rw [e4, rep]; exact .nil, by simp, hs⟩
    intro j hj
    rw [e2, ep]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    exacts [hv.1, hv.2.1, hv.2.2.1])
  obtain ⟨⟨z, r₂⟩, ez, hz⟩ := spec_imp_exists st
  obtain rfl : r' = r₂ := by rw [ey] at ez; simp at ez; exact ez.2
  cases z with
  | Err a => exact absurd hz (by simp)
  | Ok reply =>
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := hz
    have ev : r'.view = v := by rw [a7]; exact e5
    refine ⟨by rw [a7]; exact e6, _, ?_, ev ▸ suf⟩
    have l3 : r'.sent.val.length = 3 := r'.sent.property
    have := congrArg (·[0]!) a2
    rw [a1] at this
    simp only [e2, ep, e5] at this
    have l2 : o.2.val.length = 3 := o.2.property
    have due' : o.2.val[0] = true := by simpa [l2] using due
    simp [l3, due'] at this
    simpa [listing, l3, ev] using this
omit [nunatak_stateless.Ext] in
theorem fixes : Fixes := by
  intro W _ O T hR hD K K' e k k' r r' r₂ r₂' x₂ x₂' h h' same views D
  by_contra no
  simp only [not_or, Collide, not_and, not_exists] at no
  obtain ⟨n0, key, cV, cS, cH⟩ := no
  obtain ⟨qr, m, hm, sm⟩ := sent (rounds W hR hD h.keys.2.1 h.keys.1) h
  obtain ⟨qr', m', hm', sm'⟩ := sent (rounds W hR hD h'.keys.2.1 h'.keys.1) h'
  obtain ⟨-, g, begun⟩ := h.begun
  obtain ⟨-, g', begun'⟩ := h'.begun
  obtain ⟨⟨d₂, c⟩, ps, o⟩ := h.opens
  obtain ⟨⟨d₂', c'⟩, ps', o'⟩ := h'.opens
  have hv := begun.session.2.1
  have rr : r.role = r'.role := by
    have a := begun.role; have b := begun'.role
    rw [← same] at b
    have ne := hv.2.2.2.2.2.1
    rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩
    · rw [a, b]
    · exact absurd (a'.trans b'.symm) ne
    · exact absurd (b'.trans a'.symm) ne
    · rw [a, b]
  have role : r.role ≠ .Dealer := by rcases begun.role with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a]
  have e1 : viewInput r₂ x₂ = viewInput r₂' x₂' := by_contra fun ne => cV ne (List.ofFn_injective views)
  obtain ⟨ev, es⟩ := List.append_inj e1 (by simp)
  have shape {d : link.Delivery} {x : Carried} (c : IsCarried d x) : x.2.length = 6 ∧ ∀ s ∈ x.2, ∀ y ∈ s, y.length = 64 := by
    rw [← c.2]
    refine ⟨by simp, ?_⟩
    intro s hs y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
    obtain ⟨b, -, rfl⟩ := Option.mem_map.1 hy
    simp
  have ex := slots_inj _ _ ((shape c).1.trans (shape c').1.symm) (shape c).2 (shape c').2 es
  have o1 := own_slot (qr ▸ role) o
  have o2 := own_slot (qr' ▸ rr ▸ role) o'
  rw [qr, ex, rr, ← qr', o2] at o1
  obtain ⟨z, hz, bz⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨z', hz', bz'⟩ := Option.map_eq_some_iff.1 hm'
  rw [hz, hz'] at o1
  have e2 : bytes k.kd.val ++ str8 (bytes z.val) = bytes k'.kd.val ++ str8 (bytes z'.val) :=
    by_contra fun ne => cS z hz z' hz' ne (List.ofFn_injective (Option.some.inj o1)).symm
  have e3 : bytes z.val = bytes z'.val := (List.append_inj (List.append_inj e2 (by simp)).2 (by simp)).2
  rw [bz, bz', ← same, ← ev] at e3
  have n := (h.keys.1.marks ⟨_, hv.1⟩).2
  have n' := (h'.keys.1.marks ⟨_, hv.1⟩).2
  have hn' := h'.keys.2.2.2
  rw [← same] at hn'
  have em := sealed_inj (n ▸ h.keys.2.2.2) (n' ▸ hn') (by simp) (by simp) _ (fun a => by
    rw [by_contra fun ne => key (Std.Array.ext _ _ (bytes_inj.1 (List.append_inj e2 (by simp)).1))
      (Std.Array.ext _ _ (bytes_inj.1 a)) ne]) e3
  subst em
  have eh := (List.suffix_of_suffix_length_le sm sm' (by simp)).eq_of_length (by simp)
  have e4 := by_contra fun ne => cH ne (List.ofFn_injective eh)
  exact n0 (setBytes_inj (List.append_inj e4 (by simp)).2)

end Refine.Stateless.Sets
