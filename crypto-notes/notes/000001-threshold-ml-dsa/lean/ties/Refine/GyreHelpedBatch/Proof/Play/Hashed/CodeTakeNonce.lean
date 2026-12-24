import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeTakeBase
/-! # A signer is made, and draws a nonce -/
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

theorem strings_length {n} {x : List (Std.Array U8 n)} {l} (h : Strings x l) : x.length = l.length := by
  have := congrArg List.length (show x.map (fun a => bytes a.val) = l from h); simpa using this
theorem take_hid (S : D.Sound) {i : Fin c.N} (hi : i ∉ c.Cs) (a b : Common.Bytes) :
    (D.u (.hid r (.dig (label "signer-nonce", [ofFn (D.zero r (.inr i) (.inr i)), le 4 i, a, b]))) : Dig) =
      D.O.digest (label "signer-nonce") [ofFn (D.key r (.inr i) (.inr i)), le 4 i, a, b] := by
  have num : number (le 4 i.val) = i := by rw [number_le, Nat.mod_eq_of_lt (by have := holder_lt i; omega)]
  refine eq_of_heq (S.hid r (.dig (label "signer-nonce", [_, le 4 i, a, b])) (.inr i) (.inr i) ?_ hi hi)
  simp only [pairOf, Point.inp, List.getD_cons_succ, List.getD_cons_zero, num, i.2, dif_pos]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
  rfl

theorem take_nonce [Wide] (D : Lot c) (i : Fin c.N) (r : Run c.p) (hq) : Step D (.inl ⟨.nonce i r, hq⟩) := by
  intro τ ω k B t v k' B' t' m g nb
  have cm := take_common m g nb
  have gr := take_grows g
  obtain ⟨t₁, t₂, -, g2, -⟩ := go_step g
  change Go _ _ (serveT (serve ω _) (toParty k (k.signers i r) True _ _) B) _ _ _ at g2
  unfold toParty at g2
  rcases hz : k.signers i r with _ | z <;> rw [hz] at g2 <;> dsimp only at g2
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g2; cases e
    refine ⟨take_idle m cm gr, fun _ _ _ st y h e => .inr ?_⟩
    obtain rfl := take_pure_inj e
    rw [(h.parties _ (.refl _)).noSigner i r hz]
    exact ⟨rfl, h⟩
  rw [if_neg (by simp)] at g2
  split_ifs at g2 with cap
  swap
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g2; cases e
    refine ⟨take_idle m cm gr, fun _ _ _ st y h e => .inr ?_⟩
    obtain rfl := take_pure_inj e
    obtain ⟨share, pk, y, -, hy, o⟩ := take_party m h hz
    obtain ⟨-, sp, hs, -, e1, e2, -⟩ := o _ (.refl _)
    rw [hy, ofParty, if_neg (by simp), if_neg fun f => cap ⟨by
      rw [← e1, GyreHelped.Small, ← strings_length hs.nonces]; exact f.1, by rw [← e2, ← hs.issued]; exact f.2.1, h.counts.2 ▸ f.2.2⟩]
    exact ⟨rfl, h⟩
  obtain ⟨u, B₁, t₃, g3, g4⟩ := serves_bind.1 g2
  obtain ⟨hi, has, ⟨nd, lv⟩, hd, nh⟩ := (m.good _ (.refl _)).signers.ok i r z hz
  have room : B.s.nonces.length < c.p.procs := m.counts.2 ▸ cap.2.2.trans (Nat.pow_lt_pow_right (by decide) (by decide))
  obtain ⟨-, rfl, -, rc⟩ := take_pure (mv := .nonce i) rfl rfl (out := (some B.s.nonces.length, { B.s with nonces := B.s.nonces ++ [(i, true)] }))
    (fun C => by simp only [answer, answerWith]; rw [if_pos ⟨hi, room⟩]) m (go_play.1 g3)
  obtain ⟨ν, B₂, t₄, g5, g6⟩ := serves_bind.1 g4
  obtain ⟨hν, rfl, -⟩ := go_keep g5
  obtain ⟨e, rfl, -⟩ := serves_pure.1 g6
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  clear g g2 g3 g4 g5 g6
  change Dig at ν
  have keep {n : ℕ} {x} (hm : B.s.nonces[n]? = some x) : (B.s.nonces ++ [(i, true)])[n]? = some x := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1, hm]
  have sb := cm.stable
  have new : ofFn ν ∉ z.live := fun mem => by
    obtain ⟨n, h1, h2⟩ := lv _ mem
    have := given_string cm.numbered (sb.lists.2.2.2.2.subset h1) (List.mem_append_right _ (List.mem_singleton_self _))
    have lt := (List.getElem?_eq_some_iff.1 h2).1
    rw [← m.counts.2] at lt; omega
  refine ⟨take_mirror m cm gr rc List.prefix_rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ fun C le => ?_, fun _ S _ st y h e => .inr ?_⟩
  · have G := m.good C le
    refine take_signers G.signers G.reach (rc C le).2 sb (fun _ _ => put_off) put_self rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ _ _ _ _ => keep)
      ⟨hi, ?_, ⟨nd.append (List.nodup_singleton _) (by simpa using new), fun b hb => ?_⟩,
        fun x hx => let ⟨a, d, H⟩ := hd x hx; ⟨a, d, H.frame sb List.prefix_rfl ⟨rfl, rfl, rfl⟩⟩, nh⟩ (fun _ _ _ _ => .inl) fun _ _ _ => .inl
    · exact (G.signers.ok i r z hz).2.1
    · rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨n, h1, h2⟩ := lv b hb; exact ⟨n, List.mem_append_left _ h1, keep h2⟩
      · rw [List.mem_singleton.1 hb]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by rw [m.counts.2]; simp⟩
  obtain rfl := take_pure_inj e
  obtain ⟨share, pk, ⟨pub, y⟩, hk, hy, o⟩ := take_party m h hz
  obtain ⟨hp, sp, hs, ⟨k1, k2, k3, k4, k5⟩, e1, e2, hh⟩ := o _ (.refl _)
  obtain ⟨x, y', run, h1, h2⟩ := @nonce_runs _ D.O.ext D.O _ pub y sp (plays_ext D.O) hp hs
    (arr 32#usize (c.seed (.inr st.nonces))) (e1 ▸ cap.1) (e2 ▸ cap.2.1)
  have val : (sp.nonce D.O (bytes (arr 32#usize (c.seed (.inr st.nonces))).val)) =
      (ofFn ν, { sp with nonces := sp.nonces ++ [ofFn ν], issued := sp.issued + 1 }) := by
    have : D.O.digest (label "signer-nonce") [sp.key.holder sp.key.me, le 4 sp.key.me, bytes (arr 32#usize (c.seed (.inr st.nonces))).val,
        le 8 sp.issued] = ν := by
      rw [k4, k1, e2, show bytes (arr 32#usize (c.seed (.inr st.nonces))).val = _ from bytes_arr _ _, h.counts.2, hν, take_hid S hi]; rfl
    simp only [Signer.nonce, this]
  rw [val] at h1 h2
  rw [hy, ofParty, if_neg (by simp), if_pos ⟨by rw [GyreHelped.Small, strings_length hs.nonces, e1]; exact cap.1,
    by rw [hs.issued, e2]; exact cap.2.1, h.counts.2 ▸ cap.2.2⟩,
    take_perform (a := .nonce i r) (v' := some (.ok (bytes x.val))) (x := st.code.withSigner i r (pub, y')) (by
      simp only [act, hy]; rw [show @sign.Signer.nonce D.O.ext y _ = _ from run]; simp only [bind_tc_ok, Std.uncurry]; rfl)]
  refine ⟨by simp [h1], take_coded m h sb (rc _ (.refl _)).2 List.prefix_rfl ⟨rfl, rfl, rfl, rfl⟩ h.live rfl ⟨h.counts.1, by simp [h.counts.2]⟩
    (h.logs.frame sb rfl rfl (List.Subset.refl _) (List.Subset.refl _)) rfl rfl (fun _ _ ne => ⟨put_off ne, Code.withSigner_off _ _ ne⟩) put_self
    fun C le share' pk' hk' => ⟨_, Code.withSigner_at, ?_⟩⟩
  cases (hk C).symm.trans hk'
  refine ⟨hp, _, h2, ⟨k1, k2, (k3.trans (tableOf_key ..)).trans (tableOf_key ..).symm, k4, k5⟩, by rw [← e1], by rw [← e2],
    forall₂_imp_mem hh fun u b hb ⟨f1, f2, f3, f4⟩ => ⟨f1, f2, f3, fun a d H => ?_⟩⟩
  obtain ⟨a₀, d₀, H₀⟩ := hd b hb
  obtain ⟨rfl, rfl⟩ := H₀.unique H sb
  exact f4 _ _ H₀

/-- The making of the crate's signer. -/
theorem take_made [Wide] (m : Mirror D ω k t B) (h : Coded D ω k st B) (sb : Stable k k') (ex : Extends B.s s') (b : B.s.batches <+: s'.batches)
    (e : s' = { B.s with batches := s'.batches }) (no : k.signers i r = none) (k0 : k'.procs = k.procs)
    (k1 : ∀ i' r', (i', r') ≠ (i, r) → k'.signers i' r' = k.signers i' r') (k2 : k'.signers i r = some ⟨[], 0, []⟩)
    (cnt : k'.helpers = (if c.shared then k.helpers + 1 else k.helpers) ∧ k'.nonces = k.nonces) {share pk}
    (hk : holderKey GyreHelped.expand slots ω st.record i r = some (share, pk)) :
    let y := perform D.key D.g ω (.enrol i r) .plain true st fun _ x s =>
      { s with helpers := if c.shared then s.helpers + 1 else s.helpers, void := s.void ∨ x.signers i r = none }
    y.2.void ∨ (y.1 = true ∧ Coded D ω k' y.2 ⟨s', B.T, B.C⟩) := by
  rcases hp : some? (IsPublic · (c.setting r pk)) with _ | pub
  · rw [take_perform (v' := none) (x := st.code) (by simp only [act, hk, need, bind_tc_ok, Std.uncurry, hp])]
    exact .inl (.inr ((h.parties _ (.refl _)).noSigner i r no))
  have hp' := some?_spec hp
  obtain ⟨σ, eσ⟩ := (columns (c.setting r pk) 0).2.2 ⟨i, 0, 0, ω.key r i, fun a => ofFn (D.key r (.inr i) (.inr a)),
    fun a => ofFn (D.key r (.inr i) (.inl a))⟩ share
  obtain ⟨sk, h1, y, hy⟩ := some?_exists (R := fun sk => ∃ y : HolderKey (c.setting r pk), IsHolderKey sk y ∧ y.me = i ∧ y.share = share ∧
      y.K = ω.key r i ∧ y.holder = (fun a => ofFn (D.key r (.inr i) (.inr a))) ∧ y.helper = fun a => ofFn (D.key r (.inr i) (.inl a))) (by
    obtain ⟨sk, hsk⟩ := exists_holderKey (P := c.setting r pk) ⟨i, share.1, σ, ω.key r i, fun a => ofFn (D.key r (.inr i) (.inr a)),
      fun a => ofFn (D.key r (.inr i) (.inl a))⟩ (fun _ => List.length_ofFn) fun _ => List.length_ofFn
    exact ⟨sk, _, hsk, rfl, eσ, rfl, rfl, rfl⟩)
  obtain ⟨x, run, hw⟩ := WP.spec_imp_exists (((@signs _ D.O.ext D.O _ pub (plays_ext D.O) hp').1 sk y hy.1).1)
  rw [take_perform (v' := none) (x := st.code.withSigner i r (pub, x)) (by simp only [act, hk, need, bind_tc_ok, Std.uncurry, hp, h1, run]; rfl)]
  refine .inr ⟨rfl, take_coded m h sb ex b (by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩) ⟨h.live.1, ?_⟩ rfl ⟨by rw [cnt.1, ← h.counts.1], cnt.2 ▸ h.counts.2⟩
    (h.logs.frame sb (by rw [e]) (by rw [e]) (List.Subset.refl _) (List.Subset.refl _)) k0 rfl
    (fun _ _ ne => ⟨k1 _ _ ne, Code.withSigner_off _ _ ne⟩) k2 fun C le share' pk' hk' => ⟨_, Code.withSigner_at, ?_⟩⟩
  · rintro (f | f)
    · exact h.live.2 f
    · rw [Code.withSigner_at] at f; cases f
  · have : holderKey GyreHelped.expand slots (tableOf ω C) s' i r = some (share, pk) :=
      ((take_keys h.keys (by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩)).holderKey i r).symm.trans hk
    cases this.symm.trans hk'
    exact ⟨hp', _, hw, ⟨hy.2.1, hy.2.2.1, hy.2.2.2.1.trans (tableOf_key ..).symm, hy.2.2.2.2⟩, rfl, rfl, .nil⟩

theorem take_enrol [Wide] (D : Lot c) (i : Fin c.N) (r : Run c.p) (hq) : Step D (.inl ⟨.enrol i r, hq⟩) := by
  intro τ ω k B t v k' B' t' m g nb
  have cm := take_common m g nb
  have gr := take_grows g
  obtain ⟨t₁, t₂, -, g2, -⟩ := go_step g
  change Go _ _ (serveT (serve ω _) (if 2 ^ 255 ≤ k.helpers then _ else _) B) _ _ _ at g2
  have idle (e : (v, k') = (false, k) ∧ B' = B) (no : ∀ st, Coded D ω k st B → i ∈ c.Cs ∨ (st.code.signers i r).isSome ∨
      holderKey GyreHelped.expand slots ω st.record i r = none ∨ 2 ^ 255 ≤ st.helpers) : Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice →
      ∀ st y, Coded D ω k st B → host D.key D.g ω (.inl ⟨.enrol i r, hq⟩) st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    obtain ⟨e, rfl⟩ := e; cases e
    refine ⟨take_idle m cm gr, fun _ _ _ st y h e => .inr ?_⟩
    obtain rfl := take_pure_inj e
    rw [if_pos (no st h)]; exact ⟨rfl, h⟩
  split_ifs at g2 with cap
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g2
    exact idle ⟨e.symm, rfl⟩ fun st h => .inr (.inr (.inr (h.counts.1 ▸ cap)))
  obtain ⟨⟨v₁, h₁, k₁⟩, g3, e⟩ := serves_map.1 g2
  rw [go_moves] at g3
  simp only [Play.shim] at g3
  have made {s'} (hi : i ∉ c.Cs) (no : k.signers i r = none) (e1 : (v₁, k₁) = (true, k.toBook.put i r ⟨[], 0, []⟩)) (e2 : B' = ⟨s', B.T, B.C⟩)
      (rc : ∀ C, B.C.Le C → Reach (tableOf ω C) s' ∧ Extends B.s s') (b : B.s.batches <+: s'.batches) (es : s' = { B.s with batches := s'.batches })
      (has : ∀ C, B.C.Le C → (holderKey GyreHelped.expand slots (tableOf ω C) s' i r).isSome) : Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice →
      ∀ st y, Coded D ω k st B → host D.key D.g ω (.inl ⟨.enrol i r, hq⟩) st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    cases e1; subst e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨take_mirror m cm gr rc b (by rw [es]; exact ⟨rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl⟩ fun C le => ?_, fun _ _ _ st y h e => ?_⟩
    · have G := m.good C le
      exact take_signers G.signers G.reach (rc C le).2 cm.stable (fun _ _ ne => put_off (z := ⟨[], 0, []⟩) ne) (put_self (k := k)) rfl (by rw [es])
        (by rw [es]; exact ⟨rfl, rfl, rfl⟩) (fun _ _ _ _ _ _ f => by rw [es]; exact f) ⟨hi, has C le, by simp, by simp, by simp⟩
        (fun _ _ _ _ => .inl) fun _ _ _ f => .inl (by rw [es] at f; exact f)
    · obtain rfl := take_pure_inj e
      obtain ⟨⟨share, pk⟩, hk⟩ := Option.isSome_iff_exists.1 (has _ (.refl _))
      have hk' := ((take_keys h.keys (s' := s') (by rw [es]; exact ⟨rfl, rfl, rfl, rfl⟩)).holderKey i r).trans hk
      rw [if_neg (by
        rw [(h.parties _ (.refl _)).noSigner i r no, hk', h.counts.1]
        exact fun f => f.elim hi fun f => f.elim nofun fun f => f.elim nofun cap)]
      exact take_made m h cm.stable (rc _ (.refl _)).2 b es no rfl (fun _ _ ne => put_off (z := ⟨[], 0, []⟩) ne) (put_self (k := k))
        ⟨by simp, rfl⟩ hk'
  have same (e1 : (v₁, k₁) = (false, k.toBook)) : (v, k') = (false, k) := by cases e1; rw [← e]; simp
  split_ifs at g3 with no sh lt
  · obtain ⟨e1, rfl, -⟩ := serves_pure.1 g3; cases e1
    refine idle ⟨same rfl, rfl⟩ fun st h => no.imp_right fun f => .inl ?_
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 f
    obtain ⟨_, _, y, -, hy, -⟩ := take_party m h hz
    rw [hy]; rfl
  all_goals obtain ⟨has, B₁, t₃, g4, g5⟩ := serves_bind.1 g3
  all_goals obtain ⟨e1, rfl, -⟩ := serves_pure.1 g5
  all_goals have hi : i ∉ c.Cs := fun f => no (.inl f)
  all_goals have fr : k.signers i r = none := Option.not_isSome_iff_eq_none.1 fun f => no (.inr f)
  · obtain ⟨u, g6, rfl⟩ := serves_map.1 g4
    replace g6 := serves_call.1 g6
    have hk (C : Cells c) := (keyAgree_tableOf (ω := ω) (C := C) (C' := B.C) r).helperKey_eq GyreHelped.expand slots B.s ⟨i, lt⟩
    rcases ho : helperKey GyreHelped.expand slots (tableOf ω B.C) B.s ⟨i, lt⟩ r with _ | o
    · obtain ⟨rfl, rfl, -⟩ := take_pure (mv := .start ⟨i, lt⟩ r 0) rfl rfl (out := (none, B.s))
        (fun C => by simp only [answer, answerWith]; rw [hk, ho]) m g6
      cases e1
      refine idle ⟨same rfl, rfl⟩ fun st h => .inr (.inr (.inl ?_))
      rw [h.keys.holderKey (C := B.C), holderKey]; dsimp only; rw [if_pos sh, dif_pos lt, ho]; rfl
    · have good : (⟨i, lt⟩ : Fin c.M) ∉ c.Ch := fun f => hi ((c.few.2.2 sh _ i rfl).1 f)
      have room : B.s.batches.length < c.p.procs := m.counts.1 ▸ (not_le.1 cap).trans (Nat.pow_lt_pow_right (by decide) (by decide))
      obtain ⟨rfl, rfl, -, rc⟩ := take_pure (mv := .start ⟨i, lt⟩ r 0) rfl rfl
        (out := (some B.s.batches.length, { B.s with batches := B.s.batches ++ [Proc.start (.inl ⟨i, lt⟩) r 0 (o.rho, o.t)] }))
        (fun C => by simp only [answer, answerWith]; rw [hk, ho]; dsimp only; rw [if_pos ⟨good, room⟩]) m g6
      cases e1
      refine made hi fr rfl rfl rc (List.prefix_append _ _) rfl fun C le => ?_
      have := helperKey_stable _ _ _ (rc C le).2 (fun x hx => ((m.good C le).reach.core.key x hx).counted) ((hk C).trans ho)
      rw [holderKey]; dsimp only; rw [if_pos sh, dif_pos lt, this]; rfl
  · obtain ⟨rfl, rfl, -⟩ := serves_pure.1 g4; cases e1
    refine idle ⟨same rfl, rfl⟩ fun st h => .inr (.inr (.inl ?_))
    rw [holderKey]; dsimp only; rw [if_pos sh, dif_neg lt]
  · obtain ⟨rfl, rfl, -⟩ := serves_pure.1 g4
    have sg := (m.good _ (.refl _)).signers.stored i r
    by_cases sr : (i, r) ∈ k.stored
    · rw [decide_eq_true sr] at e1; cases e1
      obtain ⟨rc, hrc⟩ := sg.1 sr
      exact made hi fr rfl rfl (fun C le => ⟨(m.good C le).reach, .refl _⟩) List.prefix_rfl rfl
        fun C le => stored_key (m.good C le).reach (by simpa using sh) hrc
    · rw [decide_eq_false sr] at e1; cases e1
      refine idle ⟨same rfl, rfl⟩ fun st h => .inr (.inr (.inl ?_))
      rw [holderKey]; dsimp only
      rw [if_neg sh, h.keys.same.2.2, List.find?_eq_none.2 fun y hy f => sr (sg.2 ⟨y.2.2, by
        obtain ⟨rfl, rfl⟩ : y.1 = i ∧ y.2.1 = r := by simpa using f
        exact hy⟩)]
      rfl
end Refine.GyreHelpedBatch.Play.Hashed
