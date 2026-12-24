import Refine.GyreHelpedBatch.Proof.Play.TakeBase
/-! # A new signer and a new nonce -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {O : Oracles} {key : Keys c} {ω : Table c.p lock} {T : Tab c} {k k' : Book c} {s s' : Rec c} {x x' : Code c}

theorem take_lt (h : Reach ω s) {m : ℕ} {v} (e : s.nonces[m]? = some v) : m < 2 ^ 512 :=
  (List.getElem?_eq_some_iff.1 e).1.trans_le (take_cap h)

theorem step_nonce [Wide] (i : Fin c.N) (r : Run c.p) : Step O key (.nonce i r) := by
  intro ω T k s x g v h k' s' G D
  simp only [shim, toParty] at D
  rcases hz : k.signers i r with _ | z <;> rw [hz] at D
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e; exact .inl ⟨rfl, G⟩
  simp only [if_true] at D
  split_ifs at D with cap
  swap
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e; exact .inl ⟨rfl, G⟩
  obtain ⟨u, s₁, D₁, D₂⟩ := did_bind.1 D
  have rc := D₁.reach G.reach
  rw [did_move] at D₁
  simp only [answerAt, answer, answerWith, under_pure] at D₁
  split_ifs at D₁ with room
  swap
  · cases D₁; obtain ⟨e, rfl⟩ := did_pure.1 D₂; cases e; exact .inl ⟨rfl, G⟩
  cases D₁
  obtain ⟨e, rfl⟩ := did_pure.1 D₂
  split_ifs at e with few
  swap
  · cases e
    refine .inl ⟨rfl, rc.1, G.procs.frame G.reach rc.2 List.prefix_rfl rfl (fun _ _ _ => Iff.rfl) rfl rfl rfl,
      G.labels.frame (fun _ _ => Iff.rfl) rfl rfl, fun i' r' z' hz' => (G.signers.ok i' r' z' hz').frame G.reach rc.2 List.prefix_rfl
        (fun m _ hm => ?_) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) rfl, G.signers.none, G.signers.apart, fun i' r' e => ?_⟩
    · show (s.nonces ++ _)[m]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1, hm]
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (G.signers.stored i' r' e)
      rw [Links.holderKey_stable G.reach.core rc.2 hu]; rfl
  cases e
  obtain ⟨hi, share, pk, hk, ⟨nd, lv⟩, hd, nh, code⟩ := G.signers.ok i r z hz
  have lt : s.nonces.length < 2 ^ 512 := room.2
  have new (i' r' z') (hz' : k.signers i' r' = some z') : ofFn (dig s.nonces.length) ∉ z'.live := fun t => by
    obtain ⟨-, _, _, -, ⟨-, lv'⟩, -⟩ := G.signers.ok i' r' z' hz'
    obtain ⟨m, e, hm⟩ := lv' _ t
    have := (List.getElem?_eq_some_iff.1 hm).1
    rw [← dig_inj lt (take_lt G.reach hm) e] at this
    omega
  have keep {m : ℕ} {v} (hm : s.nonces[m]? = some v) : (s.nonces ++ [(i, true)])[m]? = some v := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1, hm]
  obtain ⟨H1, H2⟩ := take_held (k := k) (s := s) (k' := k.put i r { z with live := z.live ++ [ofFn (dig s.nonces.length)], issued := z.issued + 1 })
    (s' := { s with nonces := s.nonces ++ [(i, true)] }) rfl List.prefix_rfl ⟨rfl, rfl, rfl⟩ hd
  have good (x' : Code c) (cp : x'.procs = x.procs) (cx : ∀ i' r', (i', r') ≠ (i, r) → x'.signers i' r' = x.signers i' r')
      (cd : ∀ y ∈ x'.signers i r, SignerOk O key ω T (k.put i r { z with live := z.live ++ [ofFn (dig s.nonces.length)], issued := z.issued + 1 })
        { s with nonces := s.nonces ++ [(i, true)] } i r { z with live := z.live ++ [ofFn (dig s.nonces.length)], issued := z.issued + 1 } share pk y) :=
    take_put G rc (i := i) (r := r) (z' := { z with live := z.live ++ [ofFn (dig s.nonces.length)], issued := z.issued + 1 })
      List.prefix_rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ cp cx (fun _ _ _ _ _ _ _ hm => keep hm)
      ⟨hi, share, pk, Links.holderKey_stable G.reach.core rc.2 hk, ⟨List.Nodup.append nd (List.nodup_singleton _) (by
        simpa using new i r z hz), fun b hb => by
          rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨m, e, hm⟩ := lv b hb; exact ⟨m, e, keep hm⟩
          · exact ⟨_, List.mem_singleton.1 hb, by simp⟩⟩, H1, nh, cd⟩
      fun r' ne z' hz' b hb => by
        rcases List.mem_append.1 hb with hb | hb
        · exact G.signers.apart i r r' z hz z' hz' ne.symm b hb
        · rw [List.mem_singleton.1 hb]; exact new i r' z' hz'
  refine .inr ⟨by simp, _, has_pure, ?_⟩
  simp only [act]
  rcases hx : x.signers i r with _ | ⟨pub, y⟩
  · exact ⟨none, x, rfl, by simp, good x rfl (fun _ _ _ => rfl) (by simp [hx])⟩
  obtain ⟨hp, sp, hs, ⟨k1, k2, k3, k4, k5⟩, e1, e2, hh⟩ := code _ hx
  set O' := setDigest O (label "signer-nonce", [ofFn (key r (.inr i) (.inr i)), le 4 i, ofFn (c.seed (.inr s.nonces.length)), le 8 z.issued])
    (dig s.nonces.length)
  have cg := take_setDigest (l := "signer-nonce") (by decide) O [ofFn (key r (.inr i) (.inr i)), le 4 i, ofFn (c.seed (.inr s.nonces.length)), le 8 z.issued]
    (dig s.nonces.length)
  obtain ⟨w, y', run, h1, h2⟩ := @nonce_runs _ O'.ext O' _ pub y sp (plays_ext O') hp (take_congr cg hs)
    (arr 32#usize (c.seed (.inr s.nonces.length))) (e1 ▸ cap.1) (e2 ▸ cap.2)
  have val : (sp.nonce O' (bytes (arr 32#usize (c.seed (.inr s.nonces.length))).val)) = (ofFn (dig s.nonces.length),
      { sp with nonces := sp.nonces ++ [ofFn (dig s.nonces.length)], issued := sp.issued + 1 }) := by
    have : O'.digest (label "signer-nonce") [sp.key.holder sp.key.me, le 4 sp.key.me, bytes (arr 32#usize (c.seed (.inr s.nonces.length))).val, le 8 sp.issued] =
        dig s.nonces.length := if_pos (by rw [k4, k1, e2, show bytes (arr 32#usize (c.seed (.inr s.nonces.length))).val = _ from bytes_arr _ _]; rfl)
    simp only [Signer.nonce, this]
  rw [val] at h1 h2
  refine ⟨some (.ok (bytes w.val)), x.withSigner i r (pub, y'), ?_, by simp [h1], good _ rfl Code.withSigner_off fun u hu => ?_⟩
  · dsimp only; rw [show @sign.Signer.nonce O'.ext y _ = _ from run]; simp only [bind_tc_ok, Std.uncurry]; rfl
  · obtain rfl := Option.some.inj (Code.withSigner_at.symm.trans hu)
    exact ⟨hp, _, take_congr (fun p => ⟨(cg p).1.symm, (cg p).2.symm⟩) h2, ⟨k1, k2, k3, k4, k5⟩, by rw [← e1], by rw [← e2], H2 _ _ hh⟩

/-- The making of a signer, once the holder has its key. -/
theorem take_made [Wide] (G : Good O key ω T k s x) (rc : Reach ω s' ∧ Extends s s') {i r g} (hi : i ∉ c.Cs) (fresh : k.signers i r = none)
    (b : s.batches <+: s'.batches) (e : s' = { s with batches := s'.batches }) (has : (holderKey GyreHelped.expand slots ω s' i r).isSome) :
    Follows' O key ω T x g (.enrol i r) true .plain (k.put i r ⟨[], 0, []⟩) s' := by
  obtain ⟨⟨share, pk⟩, hk⟩ := Option.isSome_iff_exists.1 has
  have good (x' : Code c) (cp : x'.procs = x.procs) (cx : ∀ i' r', (i', r') ≠ (i, r) → x'.signers i' r' = x.signers i' r')
      (cd : ∀ y ∈ x'.signers i r, SignerOk O key ω T (k.put i r ⟨[], 0, []⟩) s' i r ⟨[], 0, []⟩ share pk y) :=
    take_put G rc (i := i) (r := r) (z' := ⟨[], 0, []⟩) b (by rw [e]; exact ⟨rfl, rfl⟩) (by rw [e]; exact ⟨rfl, rfl, rfl⟩) cp cx
      (fun _ _ _ _ _ _ _ hm => by rw [e]; exact hm) ⟨hi, share, pk, hk, by simp, by simp, by simp, cd⟩ (by simp)
  refine .inr ⟨by simp, _, has_pure, ?_⟩
  rcases hp : some? (IsPublic · (c.setting r pk)) with _ | pub
  · exact ⟨none, x, by simp only [act, hk, need, bind_tc_ok, Std.uncurry, hp], by simp,
      good x rfl (fun _ _ _ => rfl) (by simp [G.signers.none i r fresh])⟩
  have hp' := some?_spec hp
  obtain ⟨σ, eσ⟩ := (columns (c.setting r pk) 0).2.2 ⟨i, 0, 0, ω.key r i, fun a => ofFn (key r (.inr i) (.inr a)),
    fun a => ofFn (key r (.inr i) (.inl a))⟩ share
  obtain ⟨sk, h1, y, hy⟩ := some?_exists (R := fun sk => ∃ y : HolderKey (c.setting r pk), IsHolderKey sk y ∧ y.me = i ∧ y.share = share ∧
      y.K = ω.key r i ∧ y.holder = (fun a => ofFn (key r (.inr i) (.inr a))) ∧ y.helper = fun a => ofFn (key r (.inr i) (.inl a))) (by
    obtain ⟨sk, hsk⟩ := exists_holderKey (P := c.setting r pk) ⟨i, share.1, σ, ω.key r i, fun a => ofFn (key r (.inr i) (.inr a)),
      fun a => ofFn (key r (.inr i) (.inl a))⟩ (fun _ => List.length_ofFn) fun _ => List.length_ofFn
    exact ⟨sk, _, hsk, rfl, eσ, rfl, rfl, rfl⟩)
  obtain ⟨w, run, hw⟩ := WP.spec_imp_exists (((@signs _ O.ext O _ pub (plays_ext O) hp').1 sk y hy.1).1)
  refine ⟨none, x.withSigner i r (pub, w), ?_, by simp, good _ rfl Code.withSigner_off fun u hu => ?_⟩
  · simp only [act, hk, need, bind_tc_ok, Std.uncurry, hp, h1, run]; rfl
  · obtain rfl := Option.some.inj (Code.withSigner_at.symm.trans hu)
    exact ⟨hp', _, hw, hy.2, rfl, rfl, .nil⟩

theorem step_enrol [Wide] (i : Fin c.N) (r : Run c.p) : Step O key (.enrol i r) := by
  intro ω T k s x g v h k' s' G D
  simp only [shim] at D
  split_ifs at D with no sh lt
  · obtain ⟨e, rfl⟩ := did_pure.1 D; cases e; exact .inl ⟨rfl, G⟩
  all_goals obtain ⟨has, s₁, D₁, D₂⟩ := did_bind.1 D
  all_goals obtain ⟨e, rfl⟩ := did_pure.1 D₂
  all_goals have rc := D₁.reach G.reach
  all_goals have hi : i ∉ c.Cs := fun t => no (.inl t)
  all_goals have fr : k.signers i r = none := Option.not_isSome_iff_eq_none.1 fun t => no (.inr t)
  · obtain ⟨u, D₃, rfl⟩ := did_map.1 D₁
    clear D D₁ D₂
    rw [did_move] at D₃
    simp only [answerAt, answer, answerWith, under_pure] at D₃
    rcases ho : helperKey GyreHelped.expand slots ω s ⟨i, lt⟩ r with _ | o <;> rw [ho] at D₃ <;> dsimp only at D₃
    · cases D₃; cases e; exact .inl ⟨rfl, G⟩
    split_ifs at D₃
    swap
    · cases D₃; cases e; exact .inl ⟨rfl, G⟩
    cases D₃; cases e
    refine take_made G rc hi fr (List.prefix_append _ _) rfl ?_
    have := helperKey_stable _ _ ω rc.2 (fun x hx => (G.reach.core.key x hx).counted) ho
    rw [holderKey]; dsimp only; rw [if_pos sh, dif_pos lt, this]; rfl
  · obtain ⟨rfl, rfl⟩ := did_pure.1 D₁; cases e; exact .inl ⟨rfl, G⟩
  · obtain ⟨rfl, rfl⟩ := did_pure.1 D₁
    by_cases st : (i, r) ∈ k.stored
    · rw [decide_eq_true st] at e; cases e
      exact take_made G rc hi fr List.prefix_rfl rfl (G.signers.stored i r st)
    · rw [decide_eq_false st] at e; cases e; exact .inl ⟨rfl, G⟩
end Refine.GyreHelpedBatch.Play
