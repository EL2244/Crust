import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeTakeNonce
/-! # Parts of a take -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s s' : Rec c} {T : Tab c} {B B' : Back c} {t t' : Trace c}
  {τ : Bool} {w : Where c} {i : Fin c.N} {r : Run c.p} {z z' : Holder c} {st st' : State c}
variable {q : GyreHelped.Request}
theorem take_stored {P : Setting} {O me x} {u : Attempt P × GyreHelped.Stage} (h : IsAttempt O me x u) : stored x = (u.1.id, u.1.S.map (·.val)) := by
  obtain ⟨h1, h2, h3⟩ := h.share.id
  refine Prod.ext (Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) h.share.S
  · show fix 64 (bytes _) = _; rw [h1]; exact List.ofFn_injective (ofFn_fix _ _ (by simp))
  · show _ % _ = _; rw [h2, Nat.mod_eq_of_lt u.1.id.2.1.2]
  · show _ % _ = _; rw [h3, Nat.mod_eq_of_lt u.1.id.2.2.2]
/-- How an attempt of the specification stands to the book's. -/
abbrev Paired (D : Lot c) (k : Notes c) (s : Rec c) (T : Tab c) (i : Fin c.N) (r : Run c.p) {pk} (u : Attempt (c.setting r pk) × GyreHelped.Stage)
    (h : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage) : Prop := u.1.id = h.1 ∧ u.1.S = h.2.1 ∧ u.2 = h.2.2 ∧ ∀ a d, HeldOk D k s i r h a d →
  u.1.d = d ∧ u.1.share.flat h.2.1 = Share.flat h.2.1 (shareAt T a i (namedAt D.O D.zero i r h.2.1 h.1.1))
/-- The crate's take gives the book's reply, and the code stays with the book. -/
theorem take_close [Wide] (m : Mirror D ω k t B) (h : Coded D ω k st B) (hz : k.signers i r = some z) {b : Common.Bytes} (hb : Small b)
    (sm : Small z.held) (sb : Stable k k') (ex : Extends B.s s') (e : s' = { B.s with nonces := s'.nonces, takes := s'.takes }) {live more v}
    (k0 : k'.procs = k.procs ∧ k'.helpers = k.helpers ∧ k'.nonces = k.nonces)
    (k1 : ∀ i' r', (i', r') ≠ (i, r) → k'.signers i' r' = k.signers i' r') (k2 : k'.signers i r = some ⟨live, z.issued, z.held ++ more⟩)
    (tk : ∀ j a nm d, s'.took a j = some nm → a.pub = some (false, d) → a.2.1 ∈ a.1.req.groups → B.s.took a j = some nm ∨
      ∃ u ∈ more, NameOf D k' a u.1 u.2.1 ∧ a.1.rid.run = r)
    (spec : ∀ pk (y : HolderKey (c.setting r pk)), y.me = i → (y.helper = fun a => ofFn (D.key r (.inr i) (.inl a))) → ∃ res,
      accept D.O y z.live b = (res, live) ∧ v = res.map (le 8 ·.length) ∧
        List.Forall₂ (Paired D k' s' B.T i r) ((res.toOption.getD []).reverse.map (·, .held)) more) {hq y}
    (he : host D.key D.g ω (.inl ⟨.take i r b, hq⟩) st = pure y) : y.1 = v ∧ Coded D ω k' y.2 ⟨s', B.T, B.C⟩ := by
  obtain rfl := take_pure_inj he
  clear he
  obtain ⟨share, pk, ⟨pub, y⟩, hk, hy, o⟩ := take_party m h hz
  obtain ⟨hp, sp, hs, ks, e1, e2, hh⟩ := o _ (.refl _)
  obtain ⟨hi, -, -, hd, -⟩ := (m.good _ (.refl _)).signers.ok i r z hz
  obtain ⟨res, e3, rfl, tied⟩ := spec pk sp.key ks.1 ks.2.2.2.2
  obtain ⟨u, h1, rfl, h3⟩ := slice?_small hb
  obtain ⟨⟨x, y'⟩, run, g1, g2⟩ := WP.spec_imp_exists ((((@signs _ D.O.ext D.O _ pub (plays_ext D.O) hp).2 y sp hs).2.2.2 u h3).1
    (by rw [GyreHelped.Small, hh.length_eq]; exact sm))
  rw [Signer.take, e1, e3] at g1 g2
  replace g2 : IsSigner D.O y' { sp with nonces := live, held := sp.held ++ (res.toOption.getD []).reverse.map (·, .held) } := by
    rcases res with a | a
    · simpa [Except.toOption] using g2
    · exact g2
  have all : List.Forall₂ (Paired D k' s' B.T i r) (sp.held ++ (res.toOption.getD []).reverse.map (·, .held)) (z.held ++ more) :=
    List.rel_append (forall₂_imp_mem hh fun u b hb ⟨f1, f2, f3, f4⟩ => ⟨f1, f2, f3, fun a d H => by
      obtain ⟨a₀, d₀, H₀⟩ := hd b hb
      obtain ⟨rfl, rfl⟩ := H₀.unique H sb
      exact f4 _ _ H₀⟩) tied
  rw [hy, ofParty, if_neg (not_not.2 hb), if_pos (by rw [GyreHelped.Small, hs.held.length_eq, hh.length_eq]; exact sm),
    take_perform (v' := some (sent (le 8 ·.val) x)) (x := st.code.withSigner i r (pub, y')) (by
      simp only [act, hy]; rw [h1]; simp only [need, bind_tc_ok]
      rw [show @sign.Signer.take D.O.ext y pub u = _ from run]; simp only [bind_tc_ok, Std.uncurry]; rfl)]
  refine ⟨?_, take_coded m h sb ex (by rw [e]) (by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩) h.live rfl
    ⟨k0.2.1 ▸ h.counts.1, k0.2.2 ▸ h.counts.2⟩ ⟨fun j a nm d f1 f2 f3 => ?_, fun a j msg f => ?_⟩ k0.1 rfl
    (fun _ _ ne => ⟨k1 _ _ ne, Code.withSigner_off _ _ ne⟩) k2 fun C le share' pk' hk' => ⟨_, Code.withSigner_at, ?_⟩⟩
  · rcases x with x | x <;> rcases res with a | a <;> simp only [Gives] at g1 <;> simp [sent, Except.map, g1]
  · rcases tk j a nm d f1 f2 f3 with old | ⟨n, hn, f4, f5⟩
    · obtain ⟨n, S, f4, f5⟩ := h.logs.taken j a nm d old f2 f3
      exact ⟨n, S, f4.mono sb, List.mem_append_left _ f5⟩
    · refine ⟨_, _, f4, List.mem_append_right _ ?_⟩
      obtain ⟨p, hp', rfl⟩ := List.getElem_of_mem (List.mem_append_right z.held hn)
      have l1 := all.length_eq
      have l2 := g2.held.length_eq
      have a1 := (List.forall₂_iff_get.1 all).2 p (l1 ▸ hp') hp'
      have a2 := take_stored ((List.forall₂_iff_get.1 g2.held).2 p (l2 ▸ l1 ▸ hp') (l1 ▸ hp'))
      rw [Code.withSigner_at]
      refine List.mem_map.2 ⟨_, List.getElem_mem (l2 ▸ l1 ▸ hp'), ?_⟩
      rw [f5]
      exact congrArg (r, ·) (a2.trans (Prod.ext a1.1 (congrArg (List.map Fin.val) a1.2.1)))
  · obtain ⟨n, S, f4, f5⟩ := h.logs.answered a j msg (by rw [e] at f; exact f)
    exact ⟨n, S, f4.mono sb, f5⟩
  · have := Links.holderKey_stable (m.good C le).reach.core ex (hk C)
    cases this.symm.trans hk'
    exact ⟨hp, _, g2, ⟨ks.1, ks.2.1, (ks.2.2.1.trans (tableOf_key ..)).trans (tableOf_key ..).symm, ks.2.2.2⟩, rfl, e2, all⟩

/-! ## MACs and masks -/
theorem num4 {n : ℕ} (h : n < 2 ^ 32) : number (le 4 n) = n := by rw [number_le, Nat.mod_eq_of_lt (by omega)]
theorem pair_hand {l} (hl : l = label "hand-off" ∨ l = label "mac") (x) (a : Fin c.M) (rest) :
    pairOf c (l, x :: le 4 a :: le 4 i :: rest) = some (.inl a, .inr i) := by
  simp only [pairOf, List.getD_cons_succ, List.getD_cons_zero, num4 (helper_lt a), num4 (holder_lt i), a.2, i.2, dif_pos]
  rw [if_neg (by rcases hl with rfl | rfl <;> decide), if_neg (by rcases hl with rfl | rfl <;> decide),
    if_neg (by rcases hl with rfl | rfl <;> decide), if_pos hl]
  rfl
/-- The MAC that the reduction reads is the crate's. -/
theorem take_mac (S : D.Sound) (hi : i ∉ c.Cs) (a : Fin c.M) (l : Dig) : let z := macAt (ofFn (D.zero r (.inr i) (.inl a))) a i l
    (a ∈ c.Ch → ofFn (D.g z : Fin 32 → Fin 256) = GyreHelped.mac D.O (ofFn (D.key r (.inr i) (.inl a))) a i l) ∧
    (a ∉ c.Ch → ofFn (D.u (.hid r z) : Fin 32 → Fin 256) = GyreHelped.mac D.O (ofFn (D.key r (.inr i) (.inl a))) a i l) := by
  refine ⟨fun bad => ?_, fun good => ?_⟩
  · rw [S.bad r (.inr i) (.inl a) (.inr bad)]; rfl
  · rw [S.symm r (.inr i) (.inl a) hi good]
    exact congrArg ofFn (eq_of_heq (S.hid r (macAt _ a i l) (.inl a) (.inr i) (pair_hand (.inr rfl) _ _ _) good hi))
theorem zero_good {x y : Role c.p} (hx : ¬ x.Bad) (hy : ¬ y.Bad) : ofFn (D.zero r x y) = zeroKey := by
  rw [Lot.zero, keysOf, if_neg (not_or.2 ⟨hx, hy⟩)]; rfl
theorem xor_move {A : List (Fin c.M)} {a₀} (mem : a₀ ∈ A) {f : Fin c.M → Common.Bytes} (lf : ∀ a, (f a).length = 32) :
    xorAll (xorAll (A.map f) :: (A.erase a₀).map f) = f a₀ := by
  have val (l : List Common.Bytes) (hl : ∀ y ∈ l, y.length = 32) (u) (hu : u.length = 32) (p : ℕ) (hp : p < 32) :
      ((l.foldl Hand.xor2 u).getD p 0).val = l.foldl (fun n y => n ^^^ (y.getD p 0).val) (u.getD p 0).val := by
    induction l generalizing u with
    | nil => rfl
    | cons y l ih =>
      have hy := hl y List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ (take_xor_len hu hy)]
      congr 1
      rw [List.getD_eq_getElem _ _ (by rw [take_xor_len hu hy]; exact hp), List.getD_eq_getElem _ _ (hu ▸ hp), List.getD_eq_getElem _ _ (hy ▸ hp)]
      simp only [Hand.xor2, List.getElem_zipWith, Hand.xor_val]
  have all (l : List (Fin c.M)) : ∀ y ∈ l.map f, y.length = 32 := fun y hy => let ⟨a, _, e⟩ := List.mem_map.1 hy; e ▸ lf a
  have z : (List.replicate 32 (0 : Fin 256)).length = 32 := by simp
  have len : (xorAll (A.map f)).length = 32 := by rw [Hand.xorAll_eq]; exact take_fold_len _ z (all A)
  have both : ∀ y ∈ xorAll (A.map f) :: (A.erase a₀).map f, y.length = 32 := fun y hy => (List.mem_cons.1 hy).elim (· ▸ len) (all _ y)
  have out (l : List ℕ) (n : ℕ) : l.foldl (· ^^^ ·) n = n ^^^ l.foldl (· ^^^ ·) 0 := by
    induction l generalizing n with
    | nil => simp
    | cons y l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 ^^^ y), Nat.zero_xor, Nat.xor_assoc]
  refine List.ext_getElem (by rw [Hand.xorAll_eq, take_fold_len _ z both, lf]) fun p h1 h2 => Fin.ext ?_
  have hp : p < 32 := lf a₀ ▸ h2
  have one (l : List (Fin c.M)) (n) : (l.map f).foldl (fun n y => n ^^^ (y.getD p 0).val) n =
      n ^^^ (l.map fun a => ((f a).getD p 0).val).foldl (· ^^^ ·) 0 := by rw [← out, List.foldl_map, List.foldl_map]
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, Hand.xorAll_eq, val _ both _ z p hp, List.foldl_cons, one, Hand.xorAll_eq,
    val _ (all A) _ z p hp, one]
  have : (A.map fun a => ((f a).getD p 0).val).foldl (· ^^^ ·) 0 =
      ((f a₀).getD p 0).val ^^^ ((A.erase a₀).map fun a => ((f a).getD p 0).val).foldl (· ^^^ ·) 0 := by
    rw [((List.perm_cons_erase mem).map _).foldl_eq' (fun x _ y _ z => by rw [Nat.xor_assoc, Nat.xor_comm x, ← Nat.xor_assoc]), List.map_cons,
      List.foldl_cons, out, Nat.zero_xor]
  rw [this, List.getD_replicate _ hp]
  simp [Nat.xor_assoc]
theorem go_macs {f : Fin c.M → Point × Bool} {g : Fin c.M → Common.Bytes} (hf : ∀ a t v t', Go D.u τ (macOf r (f a)) t v t' → v = g a) :
    ∀ {l : List (Fin c.M)} {t v t'}, Go D.u τ (l.mapM fun a => macOf r (f a)) t v t' → v = l.map g
  | [], _, _, _, h => (go_pure.1 h).1.symm
  | a :: l, _, _, _, h => by
    rw [List.mapM_cons (m := StateT (Trace c) (Reads c))] at h
    obtain ⟨x, _, h1, h⟩ := go_bind.1 h
    obtain ⟨y, _, h2, h⟩ := go_bind.1 h
    rw [← (go_pure.1 h).1, hf _ _ _ _ h1, go_macs hf h2]; rfl
/-- The crate's share of a lane is the model's. -/
theorem take_share' (mk : MasksOk D k T) (l : Labels D k s T t) {y : Spoken c} {S} (fm : Formed D k y S) (full : Full k y) (run : y.2.rid.run = r)
    (hi : i ∉ c.Cs) (mem : i ∈ S) {n : Fq} (hn : n.val ∈ y.2.req.groups) (ln : Fin c.k) :
    (Share.of S fun x => ∑ a ∈ y.2.req.senders, helperWeight y.2.req.senders a (lanePt ln) *
      GyreHelped.masks D.O (ofFn (D.key r (.inr i) (.inl a))) a i (labelAt D y) n x).flat S =
    Share.flat S (shareAt T (y.2, n.val, ln) i (namedAt D.O D.zero i r S (labelAt D y))) ∨ ¬ D.Sound := by
  refine or_iff_not_imp_right.2 fun so => ?_
  replace so := not_not.1 so
  obtain ⟨f1, nd, f3, -⟩ := fm.signers
  rw [Share.flat_of nd]
  refine List.ext_getElem (by simp [Share.flat_length]) fun x h1 h2 => ?_
  have lt : x < 3764 + 11 * S.length := by simpa using h1
  rw [Hand.getElem_getD h2, ← Hand.flatAt_apply, shareAt, Deal.handoffHeld, map_sum, List.getElem_map, List.getElem_range]
  refine sum_congr rfl fun a ha => ?_
  rw [map_smul, smul_eq_mul, if_pos ha, Hand.flatAt_apply]
  refine congrArg (HMul.hMul (helperWeight y.2.req.senders a (lanePt ln))) ?_
  split_ifs with bad
  · rw [namedAt, Share.flat_of nd, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, ZMod.natCast_zmod_val,
      so.bad r (.inr i) (.inl a) (.inr bad)]
  · have sp := full.2 a ha bad
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((l.spoken a y sp).2.2 _ hn i (f1 ▸ List.mem_toFinset.2 mem) hi)
    obtain ⟨y', S', g1, g2, -, g4, g5⟩ := mk _ _ _ _ _ hv
    obtain rfl := l.once a y y' sp g1 g2.symm
    obtain rfl := fm.unique g4
    rw [hv, Option.getD_some, g5 x (by rw [f3] at lt; exact lt), run, so.symm r (.inr i) (.inl a) hi bad, ZMod.natCast_zmod_val]
end Refine.GyreHelpedBatch.Play.Hashed
