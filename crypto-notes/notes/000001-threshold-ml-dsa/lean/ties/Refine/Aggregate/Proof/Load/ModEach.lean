import Refine.Aggregate.Proof.Load.Each
import Refine.Aggregate.Proof.Load.Listed
import Refine.Aggregate.Proof.Load.ModAbsKind
import Refine.Aggregate.Proof.Load.ModMathHead
import Refine.Aggregate.Proof.Load.ModMathKind
import Refine.Aggregate.Proof.Load.ModPin
import Refine.Aggregate.Proof.Load.ModSpec
open Aggregate.Reader Refine.Aggregate.Packed.Mod aggregate_verify aggregate_verify.pins aggregate_verify.pins.fields aggregate_verify.systems

namespace Refine.Aggregate.Load.Mod.Sys
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Iop.Fidelity aggregate_verify Refine.Aggregate.Load Refine.Aggregate.Load.Sys Refine.Aggregate.Packed
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Fields (K E2 E4)

variable [X : aggregate_verify.Ext]

structure Keeps (F : Fixed Nw) (p : SystemPin) (t : There) : Prop where
  gives : ∃ kind, t.2.val.head? = some (some kind) ∧ SysOk F (byte p.class) t.1 kind.val
  list : Chk.printed t.1.terms = dec (u8s (X.files p.pin.files).2.1.val)
  good : Good t.1.terms
  lists : Lists (sysOf F (byte p.class) []) t.1.terms
  parts : Parts (sysOf F (byte p.class) []) (colsOf p) t.1

omit X in
theorem label_spec (p : SystemPin) : systems.label_with_class p ⦃ _ => True ⦄ := by
  unfold systems.label_with_class
  refine spec_bind (label_of_spec _) fun i _ => ?_
  simp only [lift, bind_tc_ok]
  step*

theorem list_of_spec (C : Sys.Calls) (w : Option (system.System 4#usize)) :
    systems.list_of w ⦃ r => r = w.map (·.terms) ⦄ := by
  unfold systems.list_of
  rcases w with _ | s
  · simp
  · exact spec_bind (C.clone _) fun t ht => (spec_ok _).2 (by rw [ht]; rfl)

theorem decoded_each_spec (C : Sys.Calls) (F : Fixed Nw) (file : ℕ → List UInt8) (p : SystemPin) (hp : Pinned F file p)
    (hM : ∀ L, Tie.read (file p.class.val) = some L → F.Ms (byte p.class) = Tie.mats L)
    (w : Option (system.System 4#usize))
    (hl : ∀ s ∈ w, Chk.printed s.terms = dec (u8s (X.files p.pin.files).2.1.val) ∧ Good s.terms)
    (hw : ∀ s ∈ w, ∀ t, Chk.printed t = dec (u8s (X.files p.pin.files).2.1.val) → Lists (sysOf F (byte p.class) []) t →
      Parts (sysOf F (byte p.class) []) (colsOf p) s) :
    decoded p w ⦃ r => ∀ t ∈ r, Keeps F p t ⦄ := by
  obtain ⟨⟨x, hx, x1, -, -, x4, -⟩, hp⟩ := hp
  obtain ⟨hpre, L, hL, hdec⟩ := packedTest_iff.1 hp
  have hb : u8s (X.files p.pin.files).1.val = (bytes (X.files p.pin.files).1.val).map toU8 := by simp [u8s, bytes, toU8]
  obtain ⟨n, hn, hh⟩ := headIs_of_test (hb ▸ hpre)
  obtain ⟨mem, n1, n2, ⟨y, hy, n3⟩, kd, hkd, n4⟩ := pinned_at F (byte p.class) hn
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := pinned_fits _ mem
  have xy : y = x.2 := by
    have := table_lookup x hx
    rw [← x1] at this
    exact Option.some.inj (hy.symm.trans this)
  have ln : p.pin.ln.val = n.ln := by rw [x4, n3, xy]
  have ln8 : 8 ≤ p.pin.ln.val := by
    have : ∀ x ∈ table, 8 ≤ x.2.2.1 := by decide
    exact x4 ▸ this x hx
  have cols : colsOf p = cz (byte p.class) := by rw [colsOf, ln, ← n2]; exact f7.symm
  unfold decoded
  simp only [Pin.«prefix», Pin.ln, bind_tc_ok]
  refine spec_bind (C.words _) ?_
  rintro (pre | er) hw'
  swap
  · simp
  have e := hw' pre rfl
  have len := words_len e
  rw [← e, show (wds pre.val).map Fin.val = pre.val.map (·.val) by simp [wds]] at hh
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := hh
  simp only [getD_val] at h3 h4 h5 h6 h7 h8
  simp only [opt_ok, branch_some, bind_tc_ok]
  refine spec_bind (label_spec p) fun label _ => ?_
  refine spec_bind (list_of_spec C w) ?_
  rintro list rfl
  refine spec_bind (listed_spec (fun t => Chk.printed t = dec (u8s (X.files p.pin.files).2.1.val) ∧ Good t) p.pin _ label _
    (by rw [deref_val]; exact h6) (C.key _ _ (spec_mono (C.words _) fun r hr v hv => ?_))
    (fun t ht => by obtain ⟨s, hs, rfl⟩ := Option.mem_map.1 ht; exact hl s hs) (C.dec _)) ?_
  · have := words_len (hr v hv)
    have : (alloc.vec.Vec.deref pre).length = pre.val.length := congrArg List.length (deref_val pre)
    scalar_tac
  rintro (_ | ⟨kp, ks, t⟩) hx'
  · simp
  obtain ⟨pi, ⟨t1, t2⟩, ⟨g1, g2, g3, g4⟩, hks⟩ := hx' _ rfl
  rw [deref_val] at pi
  dsimp only at pi t1 t2 g1 g2 g3 g4 hks
  obtain ⟨a, en, k1, k2, k3, k4⟩ := pi.kinds
  have st := Prod.mk.inj n1
  have hS : Lists (sysOf F (byte p.class) []) t := lists_of hL (hM L hL) (t1.trans hdec)
    (by rw [← g1, pi.mu, h3, n1]) (by rw [← g2, pi.m, h4, n1]) (by rw [← g3, pi.lty, h5, n1])
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Key.kind_words_spec _ _ a en (by rw [deref_val, k1]) (by omega) (by rw [deref_val]; exact k4)) ?_
  rintro kw ⟨v, v1, v2⟩
  have vk : v.val.map (·.val) = paramWords n.kind := by
    rw [v2, deref_val, ← h7, List.slice, k2, k3, Nat.add_sub_cancel_left, List.map_take, List.map_drop]
  have fits : FitsAt v.val := by
    unfold FitsAt
    simp only [← getD_val, vk]
    exact f1
  refine spec_bind (params_accumulator_spec _ _ v (by rw [deref_val, v1]) t w p.pin.ln (colsOf p) rfl t2 hS fits
    fun s hs => hw s hs t t1 hS) ?_
  rintro (s | er) hs
  swap
  · simp
  obtain ⟨s1, s2, ⟨k, s3, s4⟩, s5⟩ := hs s rfl
  rw [vk, kindOfWords_pinned _ mem] at s4
  have fm := t2.stacked.1
  simp only [opt_ok, branch_some, bind_tc_ok]
  refine spec_bind (C.list _ _ (s1 ▸ fm) ?_) ?_
  · have a1 : t.mu_max.val ≤ 29 := fm.2.1
    have a2 : t.m_max.val ≤ 30 := fm.2.2.2.1
    have a3 : t.lty.val ≤ 16 := fm.2.2.2.2.1
    omega
  rintro (_ | z) -
  · simp
  simp only [branch_some, bind_tc_ok]
  obtain ⟨⟨o, o1, o2⟩, ap, p1, p2⟩ := id s5
  refine spec_bind (C.each (sysOf F (byte p.class) []) (colsOf p) p s ln8 rfl rfl
    (s1 ▸ ⟨fm, hS.mu, hS.m, hS.lty⟩) ?_ (fun o' h => by rw [o1] at h; cases h; exact o2)
    fun a' h => by rw [p1] at h; cases h; exact p2) ?_
  · intro k' hk'
    obtain rfl : k' = k := by simpa [s3] using hk'
    have a1 : k'.lay.mu.val = n.kind.mu := congrArg Params.mu s4
    have a2 : k'.lay.sl.val = n.kind.sl := congrArg Params.sl s4
    have a3 : k'.lay.cut.val = n.kind.cut := congrArg Params.cut s4
    rw [a1, a2, a3]
    dsimp only at f3 f4 f5
    omega
  rintro (_ | z) -
  · simp
  simp only [branch_some, bind_tc_ok]
  refine spec_ok _ |>.2 ?_
  rintro _ ⟨⟩
  obtain ⟨c, c1, c2⟩ := pi.code
  obtain ⟨z, z1, z2⟩ := hks c c1 (by rw [c2, h8])
  exact ⟨⟨z, z1, s2, ⟨k, by simp [s3, z2], kindOk_of_abs hkd (s4.trans n4)⟩, ⟨o, o1, o2⟩, ap, p1, cols ▸ p2⟩,
    s1 ▸ t1, s1 ▸ t2, s1 ▸ hS, s5⟩

theorem decoded_spec (C : Sys.Calls) (F : Fixed Nw) (file : ℕ → List UInt8) (p : SystemPin) (hp : Pinned F file p)
    (hM : ∀ L, Tie.read (file p.class.val) = some L → F.Ms (byte p.class) = Tie.mats L)
    (w : Option (system.System 4#usize))
    (hw : ∀ s ∈ w, ∃ q u, Keeps F q u ∧ Siblings p q ∧ u.1 = s) :
    decoded p w ⦃ r => ∀ t ∈ r, Keeps F p t ⦄ := by
  refine decoded_each_spec C F file p hp hM w (fun s hs => ?_) fun s hs t ht hL => ?_
  · obtain ⟨q, u, hk, ⟨e1, -⟩, rfl⟩ := hw s hs
    exact ⟨e1 ▸ hk.list, hk.good⟩
  · obtain ⟨q, u, hk, ⟨e1, e2⟩, rfl⟩ := hw s hs
    have := hk.parts.same hk.lists hL (by rw [ht, hk.list, e1])
    rwa [colsOf, e2] at this

omit X in
theorem first_of_calls (C : ∀ [aggregate_verify.Ext], Sys.Calls) : FirstStmt := by
  intro X F file hF
  have C := @C X
  have hM : ∀ (p : SystemPin) L, Tie.read (file p.class.val) = some L → F.Ms (byte p.class) = Tie.mats L :=
    fun p L h => hF (byte p.class) L h
  have keeps : ∀ p t, Made (Pinned F file) p t → Keeps F p t := by
    intro p t h
    induction h with
    | alone hp e =>
      obtain ⟨r, e', hr⟩ := spec_imp_exists (decoded_spec C F file _ hp (hM _) none (by simp))
      rw [systems.decode, e'] at e
      exact hr _ (by simpa using e)
    | shared hp _ hs e ih =>
      obtain ⟨r, e', hr⟩ := spec_imp_exists (decoded_spec C F file _ hp (hM _) (some _) (by
        rintro _ ⟨⟩; exact ⟨_, _, ih, hs, rfl⟩))
      rw [systems.decode_sharing, e'] at e
      exact hr _ (by simpa using e)
  refine ⟨fun p t h => (keeps p t h).gives, fun p hp => ⟨?_, fun q w h hs => ?_⟩⟩
  · obtain ⟨r, e, -⟩ := spec_imp_exists (decoded_spec C F file _ hp (hM _) none (by simp))
    exact ⟨r, e⟩
  · obtain ⟨r, e, -⟩ := spec_imp_exists (decoded_spec C F file _ hp (hM _) (some w.1) (by
      rintro _ ⟨⟩; exact ⟨_, _, keeps q w h, hs, rfl⟩))
    exact ⟨r, e⟩

end Refine.Aggregate.Load.Mod.Sys
