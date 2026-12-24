import Refine.MoulinHelped.Proof.Coordinator.Collect
import Refine.MoulinHelped.Proof.Short.Online
open Common MoulinHelped
/-! # The online phases on the coordinator's batch -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
open Refine.Helped.Short
open Refine.Helped.Sign (Loaded ReadyAs ReadyIn Same Admits less muAt request_spec kind_bytes try_ok try_err try_back)
variable {G : Setup} {X : Tables} {S : List (Party G)} {l : Link G} {p : ReadyBatch} {pub : ℕ → Vec 5 Fq} {terms : MoulinMajority.Vals} {at' : ℕ → Party G} {ρ : ℕ}
  {b : moulin_helped.deposit.Ready} {H : Here G} {keep : OutputShares}

theorem HelpReady.coordinator (h : HelpReady X S ρ b l p pub terms) : CoordinatorReady X S b.batch l p pub :=
  let ⟨H, keep, u, _, _, a, hA, hS, nd, ne, _⟩ := h; ⟨H, keep, u.batch, a, hA.1, hS, nd, ne⟩
/-- A follower's batch serves each state with the same link. -/
theorem HelpReady.signer {p'} (h : HelpReady X S ρ b l p' pub terms) (h0 : 3 ≤ H.l.n) (a : Alike l H.l) (e1 : p'.key = p.key) (e2 : p'.A = p.A)
    (e3 : p'.maskedKey = p.maskedKey) : Signer .follower b H keep (coordinatorShares terms) p := by
  obtain ⟨H', keep', -, u, -, a', -⟩ := h
  have t : H.l.task = H'.l.task := a.t.trans a'.t.symm
  exact ⟨loaded_alike u.toLoaded h0 a a' e1 e2 e3, t ▸ u.signers, t ▸ u.some, .inl rfl, fun x hx => by simp [coordinatorShares, weightAs, hx], u.keys, u.products, u.lives⟩
theorem brief_marked {m c k due seen accept w ts} {At : Four → Phase G → Prop} (hA : ∀ s x e, At s x → At { s with ended := e } x)
    {e : Turned Four (alloc.vec.Vec (alloc.vec.Vec U8))} (h : ShortRound X at' At S p pub ts m terms w e (.waits c k l due seen accept)) :
    ShortRound X at' (fun s x => At s x ∧ s.ended = (x matches .ended)) S p pub ts m terms w
      (e.1, { e.2 with ended := !(e.1 matches .Ok (.Reply _)) }) (.waits c k l due seen accept) := by
  obtain ⟨e, s⟩ := e
  unfold ShortRound at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · obtain ⟨f, rfl, a, u⟩ := h; exact ⟨f, rfl, a, hA _ _ _ u, rfl⟩
  · obtain ⟨v, out, rfl, a1, a2, a3, u⟩ := h; exact ⟨v, out, rfl, a1, a2, a3, hA _ _ _ u, rfl⟩
  obtain ⟨out, a, h⟩ := h
  refine ⟨out, a, ?_⟩
  split at h
  · obtain ⟨rfl, u⟩ := h; exact ⟨rfl, hA _ _ _ u, rfl⟩
  · obtain ⟨v, rfl, a1, u⟩ := h; exact ⟨v, rfl, a1, hA _ _ _ u, rfl⟩
theorem brief_mark {pub ts mu} (s x e) (h : Brief X S pub H keep terms p ts mu s x) : Brief X S pub H keep terms p ts mu { s with ended := e } x := by
  cases x
  · obtain ⟨r, w, H', h, k⟩ := h; exact ⟨r, w, H', { h with }, k⟩
  · exact h
theorem Brief.belongs {pub ts mu s x} (h0 : 3 ≤ H.l.n) (h : Brief X S pub H keep terms p ts mu s x) : Belongs .follower H s.follower := by
  cases x
  · obtain ⟨r, w, H', h, -⟩ := h; exact h.phase.belongs h0 h.ch
  · exact h
/-- The request for a phase of the kind k, and what spend takes of it. -/
theorem request_kind {role pub b} (h : ReadyAs role pub b H keep p) (ts m : Slice U8) (hts : ts.val.length < 256) (hm : m.val.length < 2 ^ 59) {k : U8} {κ}
    (e : byte k = κ) : sign.Batch.request b ts m (Array.to_slice (Array.make 1#usize [k])) ⦃ v =>
      bytes v.val = encode [H.l.sid, counted (nats ts.val), bytes m.val, [κ]] ∧
      v.deref.val.length < 2 ^ 60 ∧ ∀ ns, Admits H p (bytes v.deref.val) (bytes m.val) κ ns → ns = nats ts.val ⦄ := by
  subst e
  have lr := h.toLoaded.rid_length
  refine spec_mono (request_spec h.toLoaded ts m (by omega) (by omega) (kind_bytes k)) fun v ev => ?_
  have short : v.deref.val.length < 2 ^ 60 := by
    rw [deref_val, ← bytes_length, ev, Sign.counted_nats]; simp [encode_form, le, lr]
    have : (8 * m.val.length).log2 < 64 := lt_of_not_ge fun c => by
      have := (Nat.le_log2 (by rintro e; rw [e] at c; simp at c)).1 c; omega
    have := Nat.log2_le_self (8 * (ts.val.length + 1)); have := Nat.log2_le_self 8; omega
  refine ⟨ev, short, fun ns ad => ?_⟩
  have := Code.encode_inj (Code.short_of_length (ad.1 ▸ by rw [bytes_length]; omega))
    (Code.short_of_length (by rw [← ev, bytes_length, ← deref_val]; omega)) (ad.1.symm.trans (by rw [deref_val, ev]))
  simp only [List.cons.injEq, true_and, and_true] at this
  exact counted_same (ad.asked h).low this
theorem long_byte : byte moulin_helped.deposit.LONG = 2 := by unfold moulin_helped.deposit.LONG; rfl
theorem short_byte : byte moulin_helped.deposit.SHORT = 1 := by unfold moulin_helped.deposit.SHORT; rfl
theorem phases (R : Plan.Committee G ρ #(G.members ρ) (G.minBatch ρ) at') (S : List (Party G)) : Phases X at' S (HelpReady X S ρ) := by
  refine ⟨?_, fun b l p pub terms ⟨_, _, _, _, _, _, hA, hS, nd, _⟩ => ⟨hS, nd, hA.2⟩, ?_, ?_, ?_, fun b l p pub terms set ts m ⟨H, keep, h, _, _, _, _, _, _, _, _, _, e⟩ no =>
    unled h.batch.toLoaded set ts m fun c => no (c.2.trans e), ?_⟩
  · rintro b l p pub terms ⟨H, keep, h, -, -, a, -⟩
    exact a.t ▸ Sign.left_spec h.batch
  · rintro b l p pub terms set ts m ⟨H, keep, h, hs, hg, a, hA, hS, nd, ne, hl, hρ, kept⟩ hset hts hm
    dsimp only
    split_ifs with c
    · refine ⟨Stands X S (fun τ => nth (pub τ)) H keep p (nats ts.val) (muAt X p (bytes m.val)), ?_,
        fun s x b' p' ms w hx hb' e1 e2 e3 hw => stands_round X R h.batch.past a hρ hx hb'.coordinator e1 e2 e3 hw, ?_⟩
      swap
      · rintro s x b' l₂ p' pub' terms' ms ⟨hx, he⟩ ⟨H', keep', h', -, -, a', -⟩ ne'
        unfold coordinator.Online.round
        split
        · exact (spec_ok _).2 ⟨rfl, rfl⟩
        cases x with
        | ended => exact absurd he ‹_›
        | waits =>
          obtain ⟨r, wt, H₁, hw, -⟩ := hx
          have e : b'.batch.ch.session ≠ s.follower.ch.session := fun u =>
            ne' (a'.rid.symm.trans (h'.batch.toLoaded.rid.symm.trans (u ▸ (hw.phase.belongs h.batch.past hw.ch).1.trans a.rid)))
          simp [sign.Signing.belongs, Rust.array_eq, e]
      unfold moulin_helped.coordinator.long
      refine spec_bind (led_of h.batch.toLoaded set) fun z ez => ?_
      obtain rfl : z = true := ez.2 ⟨rfl, hset.trans kept.symm⟩
      simp only [Sign.req_true, try_ok, Std.lift, bind_tc_ok]
      refine spec_bind (request_kind h.batch ts m hts hm long_byte) fun v ⟨ev, sh, un⟩ => spec_bind (Sign.signing_spec (X := X) h v.deref m sh (by omega)) ?_
      rintro ⟨r, b'⟩ u
      rw [if_neg c.1] at u
      obtain ⟨s, y, rfl, -, h', sm, hw⟩ := u.1 _ ⟨by rwa [deref_val], c.2⟩
      simp only [uncurry_apply_pair, try_ok, coordinator.Online.on, LawfulMonad.bind_assoc, bind_tc_ok]
      refine spec_bind (to_vec_any _ (fun _ => rfl) set) fun st es => (spec_ok _).2 ⟨_, _, rfl, a.rid ▸ ev,
        ⟨H, keep, h', hs.same sm h'.batch.toLoaded h'.live, mt sm.2.2.2.1.1 hg, a, hA, hS, nd, ne, hl, hρ, sm.2.2.2.2.2.2 ▸ kept⟩,
        { echo := l.task.parties }, _, by rw [signing_eq, settled, answer_spend]; rfl, ⟨0, _, _, ⟨hw.toWaiting', hw.asked, hw.phase, a.t.symm, a.party.symm,
          a.n.symm, a.n.symm, rfl, by simp, by simp, ⟨by rw [deref_val, es, hset], a.t ▸ hS, nd, ne, h.batch.toLoaded.plain.2.1⟩, by simp [a.t], rfl, rfl,
          rfl, by simp, hl⟩, .inl ⟨_, hw, by rw [a.t, a.party]⟩⟩, rfl⟩
    · unfold moulin_helped.coordinator.long
      refine spec_bind (led_of h.batch.toLoaded set) fun z ez => ?_
      obtain rfl : z = true := ez.2 ⟨rfl, hset.trans kept.symm⟩
      simp only [Sign.req_true, try_ok, Std.lift, bind_tc_ok]
      refine spec_bind (request_kind h.batch ts m hts hm long_byte) fun v ⟨ev, sh, un⟩ => spec_bind (Sign.signing_spec (X := X) h v.deref m sh (by omega)) ?_
      rintro ⟨r, b'⟩ u
      obtain ⟨rfl, rfl⟩ : r = .Err .Task ∧ b' = b := by
        split_ifs at u with x
        exacts [Prod.mk.inj u, Prod.mk.inj (u.2 fun ns ad => c ⟨x, un ns ad ▸ ad.2⟩)]
      simp only [uncurry_apply_pair, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl⟩
  · rintro b l p pub terms set ts m ⟨H, keep, h, hs, hg, a, hA, hS, nd, ne, hl, hρ, kept⟩ hset hts hm
    have past := h.batch.past
    dsimp only
    split_ifs with c
    · refine ⟨Briefs X S (fun τ => nth (pub τ)) H keep terms p (nats ts.val) (muAt X p (bytes m.val)), ?_, ?_, ?_⟩
      · unfold moulin_helped.coordinator.FourRounds.start
        refine spec_bind (led_of h.batch.toLoaded set) fun z ez => ?_
        obtain rfl : z = true := ez.2 ⟨rfl, hset.trans kept.symm⟩
        simp only [Sign.req_true, try_ok, Std.lift, bind_tc_ok]
        refine spec_bind (request_kind h.batch ts m hts hm short_byte) fun v ⟨ev, sh, un⟩ => spec_bind (Short.opening_spec (X := X) h hs hg v.deref m sh (by omega)) ?_
        rintro ⟨r, b'⟩ u
        rw [if_neg c.1] at u
        obtain ⟨s, y, rfl, -, h', sm, hw⟩ := u.1 _ ⟨by rwa [deref_val], c.2⟩
        simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
        refine spec_bind (to_vec_any _ (fun _ => rfl) set) fun st es => (spec_ok _).2 ⟨_, _, rfl, a.rid ▸ ev,
          ⟨H, keep, h', hs.same sm h'.batch.toLoaded h'.live, mt sm.2.2.2.1.1 hg, a, hA, hS, nd, ne, hl, hρ, sm.2.2.2.2.2.2 ▸ kept⟩,
          Short.first p (nats ts.val), _, by rw [Short.short_eq, settled, answer_spend]; rfl, ⟨0, 0, _, ⟨hw.toSent', ?_, rfl, fun u => absurd rfl u,
            ⟨by rw [deref_val, es, hset], a.t ▸ hS, nd, ne, h.batch.toLoaded.plain.2.1⟩, by simp [sentAs, Short.first, rowSent, ownShare],
            by simp [Short.first, rowSent], fun u => absurd rfl u⟩, .inl ⟨_, _, .one, by rw [a.t], hw.stands⟩⟩, rfl⟩
        refine ⟨a.t.symm, a.party.symm, a.n.symm, a.n.symm, rfl, ?_⟩
        have z : (nats ts.val).length ≠ 0 := hw.asked.pos
        simp [Link.fields, lively, Short.first, rowSent, sentAs, Here.turned, Here.staged, Sign.opened, fastRounds, a.t, a.n, z]
      · rintro s x b' p' ms w ⟨hx, he⟩ hb' e1 e2 e3 hw
        have hb := hb'.signer (keep := keep) past a e1 e2 e3
        unfold moulin_helped.coordinator.FourRounds.round
        cases x with
        | ended => rw [if_pos he]; exact (spec_ok _).2 ⟨rfl, hx, he⟩
        | waits c k l₁ due seen accept =>
          rw [if_neg (by simp [he]), belongs_eq (hx.belongs past) hb, bind_tc_ok, if_pos rfl]
          refine spec_bind (brief_turn R (a.t ▸ hρ) hx hb (a.t ▸ hw)) ?_
          rintro ⟨e, s'⟩ g
          replace g := brief_marked brief_mark g
          rcases e with (_ | _) | _ <;> simp only [uncurry_apply_pair, bind_tc_ok] <;> exact (spec_ok _).2 g
      · rintro s x b' l₂ p' pub' terms' ms ⟨hx, -⟩ ⟨H', keep', h', -, -, a', -⟩ ne'
        have e : b'.batch.ch.session ≠ s.follower.ch.session := fun u =>
          ne' (a'.rid.symm.trans (h'.batch.toLoaded.rid.symm.trans (u ▸ (hx.belongs past).1.trans a.rid)))
        unfold moulin_helped.coordinator.FourRounds.round
        split
        · exact (spec_ok _).2 ⟨rfl, rfl⟩
        · simp [moulin_helped.short.Short.belongs, moulin_helped.short.Short.spends, Rust.array_eq, e, h'.live]
    · unfold moulin_helped.coordinator.FourRounds.start
      refine spec_bind (led_of h.batch.toLoaded set) fun z ez => ?_
      obtain rfl : z = true := ez.2 ⟨rfl, hset.trans kept.symm⟩
      simp only [Sign.req_true, try_ok, Std.lift, bind_tc_ok]
      refine spec_bind (request_kind h.batch ts m hts hm short_byte) fun v ⟨ev, sh, un⟩ => spec_bind (Short.opening_spec (X := X) h hs hg v.deref m sh (by omega)) ?_
      rintro ⟨r, b'⟩ u
      obtain ⟨rfl, rfl⟩ : r = .Err .Task ∧ b' = b := by
        split_ifs at u with x
        exacts [Prod.mk.inj u, Prod.mk.inj (u.2 fun ns ad => c ⟨x, un ns ad ▸ ad.2⟩)]
      simp only [uncurry_apply_pair, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl⟩
  · rintro b l p pub terms set ms w ⟨H, keep, h, -, -, a, -, hS, nd, ne, -, hρ, own⟩ hw
    have on {set : Slice U8} (hset : nats set.val = S.map G.point) := spec_mono (complaints_spec (l := l) (a.t ▸ h.batch.ch.group)
      ⟨hset, hS, nd, ne, a.t ▸ h.batch.toLoaded.plain.2.1⟩ hw) fun f hf => hf.1 at' (hρ ▸ R)
    exact ⟨on (set := b.set.deref) (by rwa [deref_val]), on⟩
  · rintro b l p pub terms x m ⟨H, keep, h, hs, -⟩
    obtain ⟨_, own, rfl⟩ := spec_imp_exists h.batch.ch.is_party
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (h.batch.ch.among (ps := b.signers.deref) (ls := H.l.task.signers.sort (· ≤ ·))
      (fun _ a => List.mem_append_left _ (mem_olds.2 (H.l.task.keepers_old ((Finset.mem_sort _).1 a)))) (by rw [deref_val]; exact hs.signers))
    obtain rfl : c = false := by simpa using hc
    refine ⟨?_, ?_, ?_⟩ <;> simp [moulin_helped.deposit.Ready.sign_long, moulin_helped.deposit.Ready.help_long,
      moulin_helped.deposit.Ready.sign_short, own, ec, Sign.req_false, try_err, try_back]
end Refine.Helped.Coordinator
