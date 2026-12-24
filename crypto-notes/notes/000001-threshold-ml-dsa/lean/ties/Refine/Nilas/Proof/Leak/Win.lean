import Refine.Nilas.Proof.Leak.Link
import Refine.Nilas.Proof.Game.Win
/-! # A win on the code is a win in the model's game with leaks -/
noncomputable section
namespace Refine.Nilas.Leaky
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few forger mainTerms Cached
variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party)

/-- The vouch that the model reads in the forgery. -/
def vouchOf (o : Nilas.Output Y.I) : Nilas.Vouch := ⟨g (.list o.L), o.c.S, o.c.pk a, o.c.terms⟩
theorem verdict_vouch (o : Output) (hsh : Short o.cert) {S st} (w : @verdict (C.X (C.O g a)) o = some (some (S, st)))
    (wset : (listOf (bytes o.list.val)).2 = Y.set) (wT : (listOf (bytes o.list.val)).1.t = Y.T) :
    st = (vouchOf g a (o.read (C.mat a))).bytes ∧ (vouchOf g a (o.read (C.mat a))).Fit := by
  let _ : nilas.Ext := C.X (C.O g a)
  have hX := (C.runs g a).1
  have big := usize_big
  have hshort : o.cert.val.length + 256 ≤ Usize.max := by unfold Short at hsh; omega
  obtain ⟨rd, ed, hrd⟩ := spec_imp_exists (holds_of_decode hX o.list)
  simp only [verdict, value_ok ed, Option.bind_some] at w
  rcases rd with v | e
  swap; · cases w
  obtain ⟨wf, hL⟩ := hrd
  obtain ⟨rc, ec, hrc⟩ := spec_imp_exists (check_spec hX v o.cert hL hshort _ rfl)
  simp only [value_ok ec, Option.bind_some] at w
  rcases rc with k | e
  swap; · cases w
  by_cases nd : (listOf (bytes o.list.val)).1.keys.Nodup
  swap; · rw [if_neg nd] at hrc; cases hrc
  rw [if_pos nd, CheckPost] at hrc
  split_ifs at hrc with c1 c2
  obtain ⟨S', pk', τ', eS, epk, eτ, hrc⟩ := hrc
  rw [CheckTail] at hrc
  split_ifs at hrc with c3 c4 c5 c6
  obtain ⟨k', ek, hk1, hk2, hk3, hk4⟩ := hrc
  cases ek
  set x := bytes o.list.val with hx
  set c := bytes o.cert.val with hc
  set L := (listOf x).1 with hL'
  set T := L.t with hT
  have hcl : c.length = o.cert.val.length := bytes_length _
  have lS' : S'.length = T := by
    have := congrArg List.length eS; rw [bytes_length, List.length_take, List.length_drop] at this; omega
  have lpk' : pk'.length = 1952 := by
    have := congrArg List.length epk; rw [bytes_length, List.length_take, List.length_drop] at this; omega
  have lsig : k.signers.val.length = T := by rw [← nats_length, hk2, nats_length, lS']
  have lpk : k.pk.val.length = 1952 := by rw [← bytes_length, hk3, bytes_length, lpk']
  have lnote : k.terms.note.val.length ≤ 255 := by
    have := congrArg (fun τ => τ.free.length) hk4; simp only [terms, bytes_length] at this; rw [this]; exact c5.2.2
  have hT' : T ≤ 128 := hL.1.2.1.trans hL.1.2.2.1
  obtain ⟨st', est, hst⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    simp only [deref_val, lsig, lpk]; omega))
  obtain ⟨bs, -, w⟩ := Option.bind_eq_some_iff.1 w
  simp only [value_ok est, Option.map_some] at w
  split_ifs at w
  swap; · cases w
  obtain rfl : bytes st'.val = st := by cases w; rfl
  have eSk : k.signers.val = S' := nats_inj (hk2.trans rfl)
  have hE : termsEnd c (1 + T + 1952) ≤ c.length := by rw [hcl]; omega
  have hpkb : (c.drop (1 + Y.T)).take 1952 = bytes pk' := by rw [← wT]; exact epk
  have lpkb : (bytes pk').length = 1952 := by rw [bytes_length, lpk']
  have hSr : ((c.drop 1).take Y.T).map Fin.val = nats S' := by rw [← wT, eS, vals_bytes]
  have hτr : (termsOf (c.drop (1 + Y.T + 1952))).getD (⟨0, 0, []⟩, 0) =
      (terms τ', termsEnd c (1 + T + 1952) - (1 + T + 1952)) := by
    rw [← wT, termsOf_drop c _ hE, Option.getD_some, eτ]
  have hv : vouchOf g a (o.read (C.mat a)) = ⟨g (.list L), nats S', keyOf (C.mat a) (bytes pk'), terms τ'⟩ := by
    unfold vouchOf
    rw [read_pk C a ((c.drop (1 + Y.T)).take 1952) _ rfl rfl rfl]
    unfold Output.read
    dsimp only
    rw [← hc, hpkb, hSr, hτr]
  have hkeys : ∀ k ∈ L.keys, k.length = if Y.set = 65 then 1952 else 2592 := by rw [← wset]; exact hL.2.2.2.2.1
  have hgL : List.ofFn (g (.list L)) = bytes v.hash.val := by
    rw [← C.tables g a (.list L) ⟨hL.1, hkeys⟩]
    show List.ofFn (fix 64 (first ((C.O g a).g (label "nilas/list") (encodeList Y.set L)) 64)) = _
    rw [ofFn_fix 64 _ (by simp [first]), ← wset, ← hL.2.2.2.2.2.2.2.2, ofFn_fixed 64 v.hash.val (by simp)]
  rw [hv]
  refine ⟨?_, by rw [nats_length, lS']; omega, fun j hj => ?_, τ'.not_before.hBounds, τ'.not_after.hBounds⟩
  · simp only [Nilas.Vouch.bytes]
    rw [hgL, nats_length, lS', show (nats S').map (Fin.ofNat 256) = byteList (nats S') from rfl, byteList_nats,
      encode_keyOf _ lpkb (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0))), hst, deref_val, deref_val, lsig,
      eSk, hk3, hk4]
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hj; exact y.hBounds

theorem wins_less [nilas.Ext] {o : Output} {s : Code.State} {c c' : List ℕ} (w : wins Y o { s with corrupt := c })
    (h : Short o.cert → ∀ S st, verdict o = some (some (S, st)) → (listOf (bytes o.list.val)).2 = Y.set →
      (listOf (bytes o.list.val)).1.t = Y.T → ∀ p ∈ c', p ∈ c) : wins Y o { s with corrupt := c' } := by
  refine w.imp_right fun ⟨sh, w⟩ => ⟨sh, ?_⟩
  rcases e : verdict o with _ | _ | ⟨S, st⟩ <;> rw [e] at w
  · trivial
  · exact w
  · exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.imp_right (Or.imp_right fun ⟨j, hj, p, x, e1, n, k⟩ =>
      ⟨j, hj, p, x, e1, fun d => n (h sh S st e w.1 w.2.1 p d), k⟩)⟩
theorem both {O s t} {m : Nilas.State Y.P Y.I} (r : Rel O ps s t m) (ℓ : ℕ) : (s.runs ℓ = none ∧ m.runs ℓ = none) ∨
    ∃ x y z, s.runs ℓ = some x ∧ t.runs ℓ = some y ∧ m.runs ℓ = some z ∧ RunRel (Y := Y) O ps x y z := by
  have h := r.runs ℓ
  rcases e1 : s.runs ℓ with _ | x <;> rcases e2 : t.runs ℓ with _ | y <;> rcases e3 : m.runs ℓ with _ | z <;>
    rw [e1, e2, e3] at h <;> first | exact h.elim | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨x, y, z, rfl, rfl, rfl, h⟩
theorem finished_iff {t} {m : Nilas.State Y.P Y.I} (gone : Gone t m) (fit : AllFit m) {ℓ x y z} (e2 : t.runs ℓ = some y)
    (e3 : m.runs ℓ = some z) (h : RunRel (Y := Y) (C.O g a) ps x y z) (o : Nilas.Output Y.I) (f : (vouchOf g a o).Fit) :
    Finished x (vouchOf g a o).bytes ↔ Nilas.Run.vouch a z = some (vouchOf g a o) := by
  obtain ⟨-, -, hg, -, -, hs, -⟩ := h
  constructor
  · rintro ⟨⟨w, e⟩, k⟩
    rw [e] at hs
    obtain ⟨-, ⟨u, key, o1, o2, sh, -⟩, v, hv, hb⟩ := hs
    rw [C.matrix] at hv
    simp only [Nilas.Run.vouch, o1, o2, Option.mem_def, Option.some.injEq] at hv ⊢
    subst hv
    have ss := sh.2.2.2.2.1
    have n : z.L.n ≤ 128 := hg.1.2.2.1
    have le : u.S.length ≤ 128 := by
      have := hg.1.2.1; have := hg.2.2.2.2.2.2.2.2.2.1; have := ss.1; omega
    obtain ⟨b1, b2, b3, b4, b5⟩ := Nilas.Vouch.bytes_inj (v := ⟨z.h, u.S, PK.of a key, u.terms⟩)
      ⟨by dsimp only; omega, fun j hj => by have := (ss.2.2.1 j hj).2; omega, fit ℓ z e3 u o1⟩ f (hb.trans k)
    dsimp only [vouchOf] at b1 b2 b3 b4 b5 ⊢
    rw [b1, b2, b5]
    congr 1
    have : o.c.rho = a.1 := b3.symm
    simp only [Nilas.Certificate.pk, if_pos this] at b4 ⊢
    rw [← b4, this]; rfl
  · intro k
    have key : z.key ≠ none := fun c => by simp [Nilas.Run.vouch, c] at k
    have st := gone ℓ y e2 ⟨z, e3, key⟩
    rcases e : x.stage with w | w | w | _ <;> rw [e] at hs
    · have := hs.1; omega
    · have := hs.1; omega
    · obtain ⟨-, -, v, hv, hb⟩ := hs
      rw [C.matrix, Option.mem_def, k] at hv
      cases hv; exact ⟨⟨w, e⟩, hb.symm⟩
    · have : y.stage = 3 := hs; omega

theorem win_with (good : Good C g a ps) {o s t} {m : Nilas.State Y.P Y.I} (r : Rel (C.O g a) ps s t m) (c : List ℕ)
    (w : @wins Y (C.X (C.O g a)) o { s with corrupt := c }) :
    Common.fixed g (Nilas.wins Y.P Y.I a (o.read (C.mat a)) { m with corrupt := c }) = PMF.pure True :=
  winCarries C g a ps good o { s with corrupt := c } { t with corrupt := c } { m with corrupt := c }
    ⟨r.sound, r.keys, rfl, rfl, r.next, r.counted, r.log, r.runs, r.parties, r.coins⟩ w
theorem win_whole (good : Good C g a ps) {o s b T u} (r : RelL ps (C.O g a) s b T u)
    (w : @wins Y (C.X (C.O g a)) o (@tested (C.X (C.O g a)) true o s)) :
    Common.fixed g (Nilas.wins Y.P Y.I a (o.read (C.mat a)) (Nilas.Leak.touched u)) = PMF.pure True := by
  obtain ⟨t, r, -, -, -, -, e, -⟩ := r
  refine win_with C g a ps good r _ (@wins_less Y (C.X (C.O g a)) o s.1 _ _ w fun _ _ _ _ _ _ p hp => ?_)
  rcases List.mem_append.1 hp with c | c
  · obtain ⟨ℓ, l, k⟩ := List.mem_filterMap.1 c
    refine List.mem_append_left _ (List.mem_filterMap.2 ⟨ℓ, e ▸ l, ?_⟩)
    rcases both ps r ℓ with ⟨-, n⟩ | ⟨x, y, z, e1, -, e3, h⟩
    · rw [n] at k; cases k
    · rw [e3] at k; rw [e1]; exact (congrArg some h.2.1.symm).trans k
  · exact List.mem_append_right _ (r.corrupt ▸ c)
theorem win_exposed (good : Good C g a ps) {o s b T u} (r : RelL ps (C.O g a) s b T u)
    (w : @wins Y (C.X (C.O g a)) o (@tested (C.X (C.O g a)) false o s)) :
    Common.fixed g (Nilas.wins Y.P Y.I a (o.read (C.mat a)) (Nilas.Leak.exposed a u (vouchOf g a (o.read (C.mat a))))) =
      PMF.pure True := by
  obtain ⟨t, r, -, -, -, -, e, -, gone, fit⟩ := r
  refine win_with C g a ps good r _ (@wins_less Y (C.X (C.O g a)) o s.1 (@tested (C.X (C.O g a)) false o s).corrupt _ (by
    revert w; unfold tested; rw [if_neg Bool.false_ne_true]; split <;> exact id) fun sh S st ev w1 w2 p hp => ?_)
  obtain ⟨rfl, f⟩ := verdict_vouch C g a o sh ev w1 w2
  simp only [tested, ev, Bool.false_eq_true, if_false]
  rcases List.mem_append.1 hp with c | c
  swap; · exact List.mem_append_right _ (r.corrupt ▸ c)
  obtain ⟨ℓ, l, k⟩ := List.mem_filterMap.1 c
  refine List.mem_append_left _ (List.mem_filterMap.2 ⟨ℓ, e ▸ l, ?_⟩)
  obtain ⟨z', k', rfl⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨k1, k2⟩ := Option.filter_eq_some_iff.1 k'
  obtain ⟨k2, k3⟩ := of_decide_eq_true k2
  rcases both ps r ℓ with ⟨-, n⟩ | ⟨x, y, z, e1, e2, e3, h⟩
  · cases n.symm.trans k1
  cases e3.symm.trans k1
  refine Option.map_eq_some_iff.2 ⟨x, Option.filter_eq_some_iff.2 ⟨e1, decide_eq_true
    ⟨(finished_iff C g a ps gone fit e2 e3 h _ f).2 k2, fun j x' d1 d2 d3 => ?_⟩⟩, h.2.1.symm⟩
  rcases both ps r j with ⟨n, -⟩ | ⟨x₁, y₁, z₁, f1, f2, f3, h₁⟩
  · cases n.symm.trans d1
  cases f1.symm.trans d1
  exact e ▸ k3 j z₁ f3 (h₁.2.1.trans (d2.trans h.2.1.symm)) ((finished_iff C g a ps gone fit f2 f3 h₁ _ f).1 d3)
end Refine.Nilas.Leaky
