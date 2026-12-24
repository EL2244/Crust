import Refine.RimeOpen.Proof.Face.Base
/-! # open_link.rs: the signer -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
open Rime.Open Rime.OpenForm.Blame
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} {α β : Type}

/-! ## The lengths of values -/
theorem commit_short (hℓ : ℓ ∈ lines) (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) : (commitBytes v).length ≤ 2 ^ 24 := by
  obtain ⟨-, -, -, -, hK, -, -, -, hb⟩ := OpenTie.line_sizes ℓ hℓ
  have l : (listBytes v.2.2.1).length = 128 * (ℓ.K + 4) := by
    rw [listBytes_eq, List.length_flatMap]; simp [mul_comm]
  have w : 192 * bits ℓ.t * (ℓ.K + 4) ≤ 192 * 13 * 129 := Nat.mul_le_mul (by omega) (by omega)
  rw [commitBytes, List.length_append, List.length_append, List.length_append, l, wraps_len_t, length_B, length_B]
  omega
theorem reveal_short {v : Seed × List Seed × B 4627} (h : v.2.1.length ≤ 1000) : (revealBytes v).length ≤ 2 ^ 16 := by
  have := row_length v.2.1 fun s => s
  rw [revealBytes, List.length_append, List.length_append, length_B, length_B]
  change (v.2.1.flatMap B.bytes).length = _ at this
  omega
theorem sign_short' (hℓ : ℓ ∈ lines) (r : Fin ℓ.K → Outcome) : (signBytes r).length ≤ 2 ^ 20 := by
  obtain ⟨-, -, -, -, hK, -⟩ := OpenTie.line_sizes ℓ hℓ
  have : ((List.finRange ℓ.K).flatMap fun k => outcomeBytes (r k)).length ≤ ℓ.K * 3200 := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 3200 fun x hx => ?_).trans (by simp)
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    rw [outcome_len]; exact slot_le _
  rw [signBytes, List.length_append, codesBytes, le_length]
  omega
theorem shown_short (hℓ : ℓ ∈ lines) {a : Held (G φ κ)} {k u pick cms padded ctx M rep}
    (h : (step O g a () (.reveal u pick cms padded ctx M) (ofToken k none)).1 = some rep) : (revealBytes rep).length ≤ 2 ^ 16 := by
  obtain ⟨-, -, -, -, hK, -⟩ := OpenTie.line_sizes ℓ hℓ
  rcases Rime.OpenForm.Blame.step_reveal (can_step (O := O) (g := g) (a := a) () (.reveal u pick cms padded ctx M) (ofToken k none)) with
    d | ⟨k', -, -, d | ⟨rnd, sig, n, -, d⟩⟩ <;> rw [d] at h <;> cases h
  refine reveal_short ?_
  rw [nsOf, List.length_map]
  exact (List.length_filter_le ..).trans (by simp; omega)

/-! ## What the inner calls give -/
theorem by_err {P : Prop} {r : Res α} (h : By P r) (z) : r ≠ .Ok z := fun e => not_refuses (e ▸ h)
variable [X : rime.Ext] (hℓ : ℓ ∈ lines) {S : Links φ κ} {x : session.Signer} {a : Held (G φ κ)} (h : Signs O S x g a)
include h
theorem offer_gives (f) : open.Signer.open_offer x f ⦃ r => ∀ z, r = .Ok z → z.2.length ≤ 2 ^ 24 ⦄ :=
  spec_mono (h.offer f) fun r ⟨u, _, o, _, p⟩ z e => by
    subst e
    have := Sess.of_bytes (gives_ok p).1
    rw [length_B] at this
    exact this.le.trans (by decide)
include hℓ
theorem commit_gives (c) (q : Slice U8) (f) (hc : (∃ o, S.offer g a c o) ∨ ¬ owns c.owner g a) :
    open.Signer.open_commit x c q f ⦃ r => ∀ z, r = .Ok z → q.length ≤ 2 ^ 16 ∧ z.2.2.length ≤ 2 ^ 24 ⦄ := by
  rcases hc with ⟨o, ho⟩ | hc
  swap; · exact spec_mono (h.foreign.1 c q f hc) fun r p z e => (by_err p z e).elim
  refine spec_mono (h.commit c o q f ho) fun r ⟨p1, p2⟩ z e => ?_
  subst e
  obtain ⟨u, salt, T, eb⟩ : ∃ u salt, ∃ T : SignerSet (G φ κ), bytes q.val = commitRequestBytes u salt T := by
    by_contra n; push_neg at n; exact not_refuses (p1 n)
  have p := p2 u salt T eb
  split_ifs at p <;> try exact (not_refuses p).elim
  obtain ⟨rep, -, p, -⟩ := matches_ok p
  have l := Sess.of_bytes eb
  rw [commitRequestBytes, List.length_append, List.length_append, length_B, length_B] at l
  exact ⟨by simp [le16] at l ⊢; omega, (Sess.of_bytes p).le.trans (commit_short hℓ rep)⟩
omit hℓ in
theorem read_gives (c) (q : Slice U8) (hc : (∃ k, S.committed g a c k) ∨ ¬ owns c.owner g a) :
    open.Signer.read_open_reveal x c q ⦃ _ => True ⦄ ∧ open.Signer.read_open_pair x c q ⦃ _ => True ⦄ := by
  rcases hc with ⟨k, hk⟩ | hc
  · exact ⟨spec_mono (h.read c k q hk) fun _ _ => trivial, spec_mono (h.readPair c k q hk) fun _ _ => trivial⟩
  · exact ⟨spec_mono (h.foreign.2.1 c q hc).1 fun _ _ => trivial, spec_mono (h.foreign.2.1 c q hc).2 fun _ _ => trivial⟩
theorem reveal_gives (y : open.OpenRequest) (id s c m other)
    (hy : (∃ k u pick cms padded ctx M, S.request g a y k (.reveal u pick cms padded ctx M)) ∨ ¬ owns y.c.owner g a) :
    open.Signer.open_reveal x y id s c m ⦃ r => ∀ z, r = .Ok z → z.2.length ≤ 2 ^ 24 ⦄ ∧
      open.Signer.open_reveal_and_sign x y id s c m other ⦃ r => ∀ z, r = .Ok z → z.length ≤ 2 ^ 24 ⦄ := by
  rcases hy with ⟨k, u, pick, cms, padded, ctx, M, hy⟩ | hy
  swap
  · exact ⟨spec_mono (h.foreign.2.2.1 y id s c m other hy).1 fun r p z e => (by_err p z e).elim,
      spec_mono (h.foreign.2.2.1 y id s c m other hy).2 fun r p z e => (by_err p z e).elim⟩
  refine ⟨spec_mono (h.reveal y k _ _ _ _ _ _ id s c m hy) fun r p z e => ?_, spec_mono (h.signPair y k _ _ _ _ _ _ id s c m other hy) fun r p z e => ?_⟩
  · subst e
    split_ifs at p
    swap; · exact (not_refuses p).elim
    obtain ⟨rep, p1, p2, -⟩ := matches_ok p
    exact (Sess.of_bytes p2).le.trans ((shown_short hℓ p1).trans (by decide))
  · subst e
    by_cases c1 : other.length ≠ 4675
    · rw [if_pos c1] at p; exact (not_refuses p).elim
    by_cases c2 : ¬ (dig id = g.gid ∧ s.val = setNo k.S.1 ∧ bytes c.val = ctx ∧ bytes m.val = M)
    · rw [if_neg c1, if_pos c2] at p; exact (not_refuses p).elim
    rw [if_neg c1, if_neg c2] at p
    dsimp only at p
    cases hs : (step O g a () (.reveal u pick cms padded ctx M) (ofToken k none)).1 with
    | none => rw [hs] at p; exact (not_refuses p).elim
    | some rep =>
      rw [hs, Option.elim_some] at p
      by_cases c3 : ℓ.t ≠ 2
      · rw [if_pos c3] at p; exact (not_refuses p).elim
      rw [if_neg c3] at p
      obtain ⟨cn, -, p⟩ := p
      obtain ⟨rep', -, p⟩ := matches_ok p
      have l := Sess.of_bytes p
      have := shown_short hℓ hs
      have := sign_short' hℓ rep'
      rw [List.length_append] at l
      exact l.le.trans (by omega)
/-- The claim on Sign can hold only for a state whose signer set holds the party. -/
theorem revealed_mem {w k cn} (hw : S.revealed g a w k cn) : a.i ∈ k.S.1 := by
  by_contra hi
  obtain ⟨h2, h3, h5, -⟩ := OpenTie.line_sizes ℓ hℓ
  have big := Sess.big
  let u : Dig := fun j => if k.u j = 0 then 1 else 0
  have hu : u ≠ k.u := fun e => by
    have := congrFun e 0
    by_cases c : k.u 0 = 0 <;> simp [u, c] at this
    exact c this.symm
  have l : (signRequestBytes u k.S a.i (fun _ => 0) fun _ => 0).length = 64 + 48 * ℓ.t + 4627 * ℓ.t := by
    rw [signRequestBytes, List.length_append, List.length_append, row_length, row_length, listOf_length, listOf_length,
      Finset.erase_eq_of_notMem hi, k.S.2, length_B]
  let b : Slice U8 := .from (unbytes (signRequestBytes u k.S a.i (fun _ => 0) fun _ => 0)) (by rw [unbytes_length, l]; omega)
  have eb : bytes b.val = signRequestBytes u k.S a.i (fun _ => 0) fun _ => 0 := by simp [b]
  obtain ⟨r, -, p1, p2⟩ := spec_imp_exists (h.sign w k cn b hw)
  have p := p2 _ _ _ eb
  rw [if_pos hu] at p
  exact nomatch refuses_unique p (p1 (by have := Sess.of_bytes eb; rw [l] at this; show b.val.length ≠ _; omega))
theorem sign_gives (w) (q : Slice U8) (hw : (∃ k cn, S.revealed g a w k cn) ∨ ¬ owns w.c.owner g a) :
    open.Signer.open_sign x w q ⦃ r => ∀ z, r = .Ok z → q.length ≤ 2 ^ 16 ∧ z.length ≤ 2 ^ 24 ⦄ := by
  rcases hw with ⟨k, cn, hw⟩ | hw
  swap; · exact spec_mono (h.foreign.2.2.2 w q hw) fun r p z e => (by_err p z e).elim
  obtain ⟨h2, h3, h5, -⟩ := OpenTie.line_sizes ℓ hℓ
  refine spec_mono (h.sign w k cn q hw) fun r ⟨p1, p2⟩ z e => ?_
  subst e
  have n : q.length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1) := by by_contra n; exact not_refuses (p1 n)
  have l1 : (listOf k.S.1).length = ℓ.t := by rw [listOf_length, k.S.2]
  have l2 : (listOf (k.S.1.erase a.i)).length = ℓ.t - 1 := by rw [listOf_length, Finset.card_erase_of_mem (revealed_mem hℓ h hw), k.S.2]
  have lb : (bytes q.val).length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1) := by rw [Rust.bytes_length]; exact n
  have p := p2 (fix 64 (bytes q.val)) (fun j => fix 48 ((((bytes q.val).drop 64).take (48 * ℓ.t)).drop (48 * (listOf k.S.1).idxOf j)))
    (fun j => fix 4627 (((bytes q.val).drop (64 + 48 * ℓ.t)).drop (4627 * (listOf (k.S.1.erase a.i)).idxOf j))) (by
      rw [signRequestBytes, row_of _ (listOf_nodup _) _ (by rw [l1, List.length_take, List.length_drop]; omega),
        row_of _ (listOf_nodup _) _ (by rw [l2, List.length_drop]; omega), fix_take (by omega), ← List.take_add, List.take_append_drop])
  split_ifs at p
  · exact (not_refuses p).elim
  obtain ⟨rep, -, p⟩ := matches_ok p
  exact ⟨by omega, (Sess.of_bytes p).le.trans ((sign_short' hℓ rep).trans (by decide))⟩
omit hℓ h

/-! ## The public calls -/
omit X in
theorem wrap {inner : Result (Res α)} {Q : α → Prop} {P : α → Res β → Prop}
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible rime.Abort) α → Result (Res β)}
    (h : inner ⦃ r => ∀ z, r = .Ok z → Q z ⦄) (ho : ∀ z, Q z → f (.Continue z) ⦃ r => P z r ⦄) (he : ∀ e, f (.Break (.Err e)) = ok (.Err e)) :
    (inner >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ r => Wrapped inner r fun z => P z r ⦄ := by
  obtain ⟨r₀, e, p⟩ := spec_imp_exists h
  subst e
  rw [bind_tc_ok]
  rcases r₀ with z | e
  · exact Sess.try_ok _ _ (spec_mono (ho z (p z rfl)) fun r q => ⟨_, rfl, q⟩)
  · refine Sess.try_err _ _ ?_
    rw [he]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem signerFace (hℓ : ℓ ∈ lines) (hX : Computes φ O) {S : Links φ κ} {x : OpenSigner} {a : Held (G φ κ)} (hg : dig x.x.g.gid = g.gid)
    (hi : x.x.share.i.val = number a.i) (h : Signs O S x.x g a) : SignerFace O g S x a := by
  have big := Sess.big
  have head (step) (q : Slice U8) (hq : Room q.length) :
      OpenSigner.head x step q ⦃ r => bytes r.val = Host.head O g.gid (number a.i) step (bytes q.val) ⦄ := by
    rw [← hg, ← hi]; exact Host.head_spec hX step hq _ _
  have room {n} (hn : n ≤ 2 ^ 16) : Room n := by unfold Room; omega
  have frame (c : Array U8 64#usize) (m : Text) (hm : m.length ≤ 2 ^ 24) := Host.framed_spec c m (by omega)
  refine ⟨⟨rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩, fun q f => ?_, fun c q f hc => ?_, fun c q hc hq => ⟨?_, ?_⟩,
    fun y id s c m hy => ⟨?_, fun other => ?_⟩, fun w q hw => ?_⟩
  · unfold OpenSigner.offer
    refine Sess.spec_ite (fun c => (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; exact ⟨_, rfl, rfl⟩)) fun c => ?_
    have n : q.length = 32 := by scalar_tac
    simp only [if_neg (not_not.2 n)]
    refine wrap (offer_gives h f) (fun ⟨o, v⟩ hz => ?_) fun e => Sess.residual e
    exact spec_bind (head .Offer q (room (by omega))) fun c hc => spec_bind (frame c v hz) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, rfl, by rw [hr, bytes_append, hc]⟩
  · unfold OpenSigner.commit
    refine wrap (commit_gives hℓ h c q f hc) (fun ⟨k, o, v⟩ hz => ?_) fun e => Sess.residual e
    exact spec_bind (head .Commit q (room hz.1)) fun c hc => spec_bind (frame c v hz.2) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, rfl, rfl, by rw [hr, bytes_append, hc]⟩
  · unfold OpenSigner.read_reveal
    refine wrap (Q := fun _ => True) (spec_mono (read_gives h c q hc).1 fun _ _ _ _ => trivial) (fun z _ => ?_) fun e => Sess.residual e
    exact spec_bind (head .Reveal q hq) fun c hc => (spec_ok _).2 ⟨_, rfl, rfl, hc⟩
  · unfold OpenSigner.read_pair
    refine wrap (Q := fun _ => True) (spec_mono (read_gives h c q hc).2 fun _ _ _ _ => trivial) (fun ⟨z, o⟩ _ => ?_) fun e => Sess.residual e
    exact spec_bind (head .Pair q hq) fun c hc => (spec_ok _).2 ⟨_, rfl, rfl, rfl, hc⟩
  · unfold OpenSigner.reveal
    refine wrap (reveal_gives hℓ h y.q id s c m c hy).1 (fun ⟨w, v⟩ hz => ?_) fun e => Sess.residual e
    exact spec_bind (frame y.head v hz) fun r hr => (spec_ok _).2 ⟨_, rfl, rfl, hr⟩
  · unfold OpenSigner.reveal_and_sign
    refine wrap (reveal_gives hℓ h y.q id s c m other.deref hy).2 (fun v hz => ?_) fun e => Sess.residual e
    exact spec_bind (frame y.head v hz) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · unfold OpenSigner.sign
    refine wrap (sign_gives hℓ h w q hw) (fun v hz => ?_) fun e => Sess.residual e
    exact spec_bind (head .Sign q (room hz.1)) fun c hc => spec_bind (frame c v hz.2) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, show bytes r.val = _ by rw [hr, bytes_append, hc]⟩
end Rime.Tie.OpenTie.Face
