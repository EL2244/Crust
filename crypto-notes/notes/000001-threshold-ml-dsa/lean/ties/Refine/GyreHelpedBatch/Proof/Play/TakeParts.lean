import Refine.GyreHelpedBatch.Proof.Play.TakeNonce
import Refine.GyreHelped.Proof.HandsOff
/-! # Parts of a take: the model's answer, spoiled MACs, and shares -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {O : Oracles} {key : Keys c} {ω : Table c.p lock} {T : Tab c} {k k' : Book c} {s s' : Rec c} {x x' : Code c}

variable {i : Fin c.N} {r : Run c.p} {q : GyreHelped.Request} {g : F11}
/-- The model's answer to a take on a live nonce. -/
theorem take_accept {lab : Label c.p} {named v m} (hi : i ∉ c.Cs) (rules : lab.req.Rules) (mem : i ∈ lab.req.signers)
    (hm : (lab.req.nonces i).val = m) (live : s.nonces[m]? = some (i, true)) (D : Did g ω T (move (.accept i lab named)) s v s') :
    (v = false ∧ s' = { s with nonces := s.nonces.set m (i, false) }) ∨ (v = true ∧ (∀ a ∈ lab.req.senders, a ∉ c.Ch → (a, .label lab) ∈ s.said) ∧
      s' = { s with nonces := s.nonces.set m (i, false), takes := s.takes ++ [(i, lab, named)] }) := by
  rw [did_move] at D
  simp only [answerAt, answer, answerWith, hm, live, under_pure] at D
  rw [if_pos ⟨hi, trivial, rules, mem⟩] at D
  split_ifs at D with t <;> cases D
  · exact .inr ⟨rfl, t.1, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
/-- The rules give an honest sender. -/
theorem take_honest {rq : Engine.Request c.p} (h : rq.Rules) : ∃ a ∈ rq.senders, a ∉ c.Ch := by
  by_contra no
  have := card_le_card (s := rq.senders) (t := c.Ch) fun a ha => not_not.1 fun t => no ⟨a, ha, t⟩
  have h1 : c.M + c.h < 2 * #rq.senders := h.2.2.2.2.2
  have h2 := c.few.1
  obtain ⟨-, ⟨_, _, _, _⟩, -⟩ := c.valid
  omega

theorem take_xor_len {u v : Bytes} (hu : u.length = 32) (hv : v.length = 32) : (Hand.xor2 u v).length = 32 := by simp [Hand.xor2, hu, hv]
theorem take_xor_cancel {u v u' v' : Bytes} (hu : u.length = 32) (hv : v.length = 32) (hu' : u'.length = 32) (hv' : v'.length = 32)
    (e : Hand.xor2 u v = Hand.xor2 u' v') : u = u' ↔ v = v' := by
  have cell (i : ℕ) (h : i < 32) : (u[i]'(hu ▸ h)).val ^^^ (v[i]'(hv ▸ h)).val = (u'[i]'(hu' ▸ h)).val ^^^ (v'[i]'(hv' ▸ h)).val := by
    have := congrArg Fin.val (List.getElem_of_eq e (i := i) (by rw [take_xor_len hu hv]; exact h))
    simpa only [Hand.xor2, List.getElem_zipWith, Hand.xor_val] using this
  have cancel {a b d : ℕ} (t : a ^^^ b = a ^^^ d) : b = d := by
    have := congrArg (a ^^^ ·) t
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
  constructor <;> rintro rfl
  · exact List.ext_getElem (hv.trans hv'.symm) fun i h _ => Fin.ext (cancel (cell i (hv ▸ h)))
  · exact List.ext_getElem (hu.trans hu'.symm) fun i h _ => Fin.ext (cancel (by
      have := cell i (hu ▸ h); rwa [Nat.xor_comm, Nat.xor_comm (u'[i]'_).val] at this))
theorem take_fold_len : ∀ (l : List Bytes) {u : Bytes}, u.length = 32 → (∀ y ∈ l, y.length = 32) → (l.foldl Hand.xor2 u).length = 32
  | [], _, h, _ => h
  | y :: l, _, h, t => take_fold_len l (take_xor_len h (t y List.mem_cons_self)) fun z hz => t z (List.mem_cons_of_mem _ hz)
theorem take_fold_inj : ∀ (l : List Bytes) {u v : Bytes}, u.length = 32 → v.length = 32 → (∀ y ∈ l, y.length = 32) →
    l.foldl Hand.xor2 u = l.foldl Hand.xor2 v → u = v
  | [], _, _, _, _, _, e => e
  | y :: l, _, _, hu, hv, t, e =>
    have hy := t y List.mem_cons_self
    (take_xor_cancel hu hy hv hy (take_fold_inj l (take_xor_len hu hy) (take_xor_len hv hy) (fun z hz => t z (List.mem_cons_of_mem _ hz)) e)).2 rfl
/-- Two sums that differ in one term alone differ. -/
theorem take_xor_one {A : List (Fin c.M)} (nd : A.Nodup) {a₀} (mem : a₀ ∈ A) {f f' : Fin c.M → Bytes} (lf : ∀ a, (f a).length = 32)
    (lf' : ∀ a, (f' a).length = 32) (off : ∀ a, a ≠ a₀ → f a = f' a) (ne : f a₀ ≠ f' a₀) : xorAll (A.map f) ≠ xorAll (A.map f') := by
  obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem mem
  have n1 : a₀ ∉ A₁ := fun h => (List.nodup_append.1 nd).2.2 _ h _ List.mem_cons_self rfl
  have n2 : a₀ ∉ A₂ := (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1
  have all (l : List (Fin c.M)) : ∀ y ∈ l.map f, y.length = 32 := fun y hy => let ⟨a, _, e⟩ := List.mem_map.1 hy; e ▸ lf a
  have same (l : List (Fin c.M)) (h : a₀ ∉ l) : l.map f' = l.map f := List.map_congr_left fun a ha => (off a fun e => h (e ▸ ha)).symm
  intro e
  simp only [Hand.xorAll_eq, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons, same _ n1, same _ n2] at e
  have u := take_fold_len (A₁.map f) (u := List.replicate 32 0) (by simp) (all _)
  exact ne ((take_xor_cancel u (lf _) u (lf' _) (take_fold_inj _ (take_xor_len u (lf _)) (take_xor_len u (lf' _)) (all _) e)).1 rfl)
/-- With the MAC of one sender changed, the sum differs from the true one. -/
theorem take_spoiled {A : List (Fin c.M)} (nd : A.Nodup) {a₀} (mem : a₀ ∈ A) (O' : Oracles) (hs : O'.short = O.short)
    (f : Fin c.M → Bytes) (j l) : xorAll (A.map fun a => GyreHelped.mac O (f a) a j l) ≠ xorAll (A.map fun a => GyreHelped.mac
      (setMac c O' ((label "mac", [f a₀, le 4 a₀, le 4 j, ofFn l]), GyreHelped.mac O (f a₀) a₀ j l)) (f a) a j l) := by
  have len (O : Oracles) (a : Fin c.M) : (GyreHelped.mac O (f a) a j l).length = 32 := by simp [GyreHelped.mac]
  refine take_xor_one nd mem (len O) (len _) (fun a ne => ?_) ?_
  · have num (b : Fin c.M) : number (le 4 b.val) = b := by rw [number_le, Nat.mod_eq_of_lt (by have := helper_lt b; omega)]
    simp only [GyreHelped.mac, setMac, hs]
    rw [if_neg]
    intro t
    simp only [Prod.mk.injEq, List.cons.injEq] at t
    exact ne (Fin.ext (by rw [← num a, t.2.2.1, num]))
  · obtain ⟨h1, h2⟩ := c.alt_ne _ (len O a₀)
    intro t
    refine h2 (t.trans ?_).symm
    simp only [GyreHelped.mac, setMac, if_true]
    exact ofFn_fix _ _ h1

/-- The crate's share of a lane is the model's. -/
theorem take_share {S : List (Fin c.N)} (nd : S.Nodup) {l : ℕ} {e : Spoken c} (req : e.2.req = requestOf r q) {n : Fq} (hn : n ∈ q.groups)
    (ln : Fin c.k) {O'} (hO : O' = masked O T l e S (q.groups.flatMap fun g => ((q.A (c.setting r 0)).filter (· ∉ c.Ch)).map fun a =>
      (ofFn (key r (.inr i) (.inl a)), g, a, i))) :
    (Share.of S fun t => ∑ a ∈ (requestOf r q).senders, helperWeight (requestOf r q).senders a (lanePt ln) *
      GyreHelped.masks O' (ofFn (key r (.inr i) (.inl a))) a i (dig l) n t).flat S =
    Share.flat S (shareAt T (e.2, n.val, ln) i (namedAt O key i r S (dig l))) := by
  subst hO
  rw [Share.flat_of nd]
  refine List.ext_getElem (by simp [Share.flat_length]) fun t h1 h2 => ?_
  have lt : t < 3764 + 11 * S.length := by simpa using h1
  rw [Hand.getElem_getD h2, ← Hand.flatAt_apply, shareAt, Deal.handoffHeld, map_sum, List.getElem_map, List.getElem_range]
  dsimp only
  rw [req]
  refine sum_congr rfl fun a ha => ?_
  rw [map_smul, smul_eq_mul, if_pos ha, Hand.flatAt_apply]
  refine congrArg (HMul.hMul (helperWeight (requestOf r q).senders a (lanePt ln))) ?_
  split_ifs with bad
  · rw [masked_miss O fun y hy t => ?_, namedAt, Share.flat_of nd, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map,
      List.getElem_range, ZMod.natCast_zmod_val]
    obtain ⟨_, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact of_decide_eq_true (List.mem_filter.1 hb).2 ((show b = a from t.1) ▸ bad)
  · rw [masked_hit O (List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨a, List.mem_filter.2 ⟨mem_senders.1 ha, decide_eq_true bad⟩, rfl⟩⟩)]
    rfl

/-- The call of `take`, from the step of the specification. -/
theorem take_call [Wide] {z z' : Holder c} {share pk O' h} {b : Bytes} {v : Except Abort Bytes} (hb : GyreHelped.Small b)
    (sm : GyreHelped.Small z.held)
    (cg : ∀ p, O'.digest (label "attempt") p = O.digest (label "attempt") p ∧ O'.digest (label "reply") p = O.digest (label "reply") p)
    (code : ∀ y ∈ x.signers i r, SignerOk O key ω T k s i r z share pk y)
    (good : ∀ x' : Code c, x'.procs = x.procs → (∀ i' r', (i', r') ≠ (i, r) → x'.signers i' r' = x.signers i' r') →
      (∀ y ∈ x'.signers i r, SignerOk O key ω T k' s' i r z' share pk y) → Good O key ω T k' s' x')
    (spec : ∀ sp : Signer (c.setting r pk), sp.key.me = i → (sp.key.helper = fun a => ofFn (key r (.inr i) (.inl a))) → sp.nonces = z.live →
      List.Forall₂ (Tied O key T k s i r) sp.held z.held → ∃ res live new, accept O' sp.key z.live b = (res, live) ∧ live = z'.live ∧
        z'.issued = z.issued ∧ v = res.map (le 8 ·.length) ∧ res.toOption.getD [] = new ∧
        List.Forall₂ (Tied O key T k' s' i r) (sp.held ++ new.reverse.map (·, .held)) z'.held) :
    ∃ v' x', @act c key (calls O') ω s' h (.take i r b) x = ok (v', x') ∧ (∀ u ∈ v', u = v) ∧ Good O key ω T k' s' x' := by
  simp only [act]
  rcases hx : x.signers i r with _ | ⟨pub, y⟩
  · exact ⟨none, x, rfl, by simp, good x rfl (fun _ _ _ => rfl) (by simp [hx])⟩
  obtain ⟨hp, sp, hs, ks, e1, e2, hh⟩ := code _ hx
  obtain ⟨res, live, new, e, rfl, e3, rfl, rfl, tied⟩ := spec sp ks.1 ks.2.2.2.2 e1 hh
  obtain ⟨u, h1, rfl, h3⟩ := slice?_small hb
  obtain ⟨⟨w, y'⟩, run, g1, g2⟩ := WP.spec_imp_exists ((((@signs _ O'.ext O' _ pub (plays_ext O') hp).2 y sp (take_congr cg hs)).2.2.2 u h3).1
    (by rw [GyreHelped.Small, hh.length_eq]; exact sm))
  rw [Signer.take, e1, e] at g1 g2
  refine ⟨some (sent (le 8 ·.val) w), x.withSigner i r (pub, y'), ?_, ?_, good _ rfl Code.withSigner_off fun t ht => ?_⟩
  · dsimp only; rw [h1]; simp only [need, bind_tc_ok]
    rw [show @sign.Signer.take O'.ext y pub u = _ from run]; simp only [bind_tc_ok, Std.uncurry]; rfl
  · rcases w with w | w <;> rcases res with a | a <;> simp only [Gives] at g1 <;> simp [sent, Except.map, g1]
  · obtain rfl := Option.some.inj (Code.withSigner_at.symm.trans ht)
    have g2 := take_congr (fun p => ⟨(cg p).1.symm, (cg p).2.symm⟩) g2
    rcases res with a | a
    · exact ⟨hp, _, g2, ks, rfl, e2.trans e3.symm, (List.append_nil sp.held ▸ tied :)⟩
    · exact ⟨hp, _, g2, ks, rfl, e2.trans e3.symm, tied⟩
end Refine.GyreHelpedBatch.Play
