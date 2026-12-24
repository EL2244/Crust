import Refine.GlazeLasting.Proof.Check.Call
import Refine.GlazeLasting.Proof.Session.Base
import Refine.GlazeLasting.Proof.Use.Store
import Refine.GlazeLasting.Proof.Use.Trees
import Refine.GlazeLasting.Proof.Use.Streams
/-! # Refusals, partners, loops of two turns and the call -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Moulin (secret_deref secret_deref_mut secret_new)

section
variable {α β γ δ : Type}
theorem go_opt (o : Option α) (g : α → Go β) : (liftM o >>= g).run = o >>= fun y => (g y).run := by cases o <;> rfl
/-- A call that may refuse, against its text. -/
theorem gate {x : Result (core.result.Result α error.Abort)} {t : Except error.Abort β} {Q : α → β → Prop} (hx : x ⦃ r => Alike Q r t ⦄)
    {k : _ → Result γ} {g : β → Go δ} {R : γ → Except error.Abort δ → Prop}
    (stop : ∀ e, k (.Break (.Err e)) ⦃ r => R r (.error e) ⦄) (pass : ∀ a b, t = .ok b → Q a b → Runs (k (.Continue a)) (g b).run R) :
    Runs (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k) (liftM t >>= g).run R := by
  refine Runs.step (spec_mono hx fun r hr => ?_)
  rcases r with a | e <;> rcases t with e' | b <;> simp only [Alike] at hr
  · rw [branch_ok, bind_tc_ok]; exact pass a b rfl hr
  · rw [branch_err, bind_tc_ok, hr]; exact stop _
theorem alike_of {r : core.result.Result Unit error.Abort} {t} (h : outcome id r = t) : Alike (fun _ _ => True) r t := by
  subst h; cases r <;> simp [outcome, Alike]
theorem check_alike (e) (b : Bool) {p : Prop} (h : b = true ↔ p) : error.check e b ⦃ r => Alike (fun _ _ => True) r (need p e) ⦄ := by
  rw [check_eq]; cases b
  · rw [need_neg (by simpa using h)]; simp [Alike]
  · rw [need_pos (h.1 rfl)]; simp [Alike]
theorem each_zero {Z : Type} {f : Z → Result Z} (hf : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (hf x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem cols_wipe (x) : Array.Insts.ZeroizeZeroize.zeroize (N := 31#usize) (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes) x ⦃ _ => True ⦄ := by
  refine spec_bind (each_zero (fun x => ?_) _) fun _ _ => (spec_ok _).2 trivial
  show zq.Zq.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
  unfold zq.Zq.Insts.CoreDefaultDefault.default
  simp [core.default.DefaultArray.default]
theorem lanes_wipe (v : alloc.vec.Vec (Std.Array zq.Zq 31#usize)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 31#usize
    (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ := spec_bind (each_zero cols_wipe _) fun _ _ => (spec_ok _).2 trivial
/-- A loop on 0..2. -/
theorem two_turns (body : Span × α → Result (ControlFlow (Span × α) β)) (I : ℕ → α → Prop) (post : β → Prop) (s : α) (h0 : I 0 s)
    (hs : ∀ (e : Usize) it it' s, e.val < 2 → nextOf it = ok (some e, it') → I e.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (e.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I 2 s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, 2#usize⟩, s) ⦃ post ⦄ := index_loop body I post _ _ s (by simp) h0 hs hd
end

theorem cover_lt {p : Plan} {g e} (hg : g < p.groups) (he : e < 2) : p.cover g e < p.places := by unfold Plan.places Plan.cover; omega
theorem nats_at {v : List Usize} {w} (h : nats v = w) {i} (hi : i < v.length) : v[i].val = w[i]! := get_of_map h hi
/-- Partner k of an admitted session. -/
theorem partner_of {s σ L l} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ()) {k} (hk : k + 1 < σ.size) :
    let o := σ.others[k]!; let j := σ.pairs.set[o]!
    σ.others.length + 1 = σ.size ∧ o < σ.size ∧ j < l.store.n ∧ j ≠ l.store.party ∧ σ.partners[k]! = j ∧
      (l.prover j).tags.length = 683 ∧ (l.verifier j).keys.length = 683 := by
  obtain ⟨-, rise, -, -, pl, -⟩ := h.pairs
  have len : σ.others.length + 1 = σ.size := others_length pl
  have m : σ.others[k]! ∈ σ.others := by rw [getElem!_pos _ k (by omega)]; exact List.getElem_mem _
  obtain ⟨lt, ne⟩ := others_mem.1 m
  obtain ⟨same, -, inside⟩ := Loaded.admits_ok.1 ad
  have a : σ.pairs.set[σ.others[k]!]! < l.store.n := by rw [getElem!_pos σ.pairs.set _ lt]; exact (inside _ (List.getElem_mem _)).1
  have b : σ.pairs.set[σ.others[k]!]! ≠ l.store.party := by
    rw [on same.symm, Pairs.party, getElem!_pos σ.pairs.set _ lt, getElem!_pos σ.pairs.set _ pl]
    exact fun e => ne ((List.Nodup.getElem_inj_iff (rise.imp Nat.ne_of_lt)).1 e)
  have c := hl.place_lt a b
  have f := hl.store.fine
  refine ⟨len, lt, a, b, by simp [Sess.partners, show k < σ.others.length by omega], ?_, ?_⟩
  · unfold Loaded.prover; rw [getElem!_pos _ _ (by rw [f.partners.1]; exact c)]; exact (f.provers _ (List.getElem_mem _)).2
  · unfold Loaded.verifier; rw [getElem!_pos _ _ (by rw [f.partners.2]; exact c)]; exact (f.verifiers _ (List.getElem_mem _)).2
theorem toward_spec [Store.Laws] {L l} (hl : IsLoaded L l) (j : Usize) (a : j.val < l.store.n) (b : j.val ≠ l.store.party) :
    L.toward j ⦃ r => Trees.IsProver r.1 (l.prover j.val) ∧ Trees.IsVerifier r.2 (l.verifier j.val) ⦄ := by
  refine spec_mono (Store.Laws.toward j hl a b) ?_
  rintro r ⟨p, hp, v, hv, h1, h2⟩
  simp only [Option.mem_def] at hp hv
  simp only [Loaded.prover, Loaded.verifier, List.getElem!_eq_getElem?_getD, hp, hv]
  exact ⟨h1, h2⟩
theorem toward_length {σ : Sess} (h : σ.Fine) {j g} (hj : j < σ.size) (hg : g < σ.plan.groups) : (σ.toward j g).length = 2 * σ.plan.lanes := by
  have a : σ.plan.pads * (j + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ hj
  have b : σ.plan.lanes * (g + 1) ≤ σ.plan.lanes * σ.plan.groups := Nat.mul_le_mul_left _ hg
  have := h.plan.small
  simp only [Sess.toward, List.length_take, List.length_drop, h.lasting.2.2.2.2, Nat.mul_comm σ.size, Nat.mul_assoc, Nat.mul_succ] at a b ⊢
  omega

variable [Ext] [Arith.Laws] [Streams.Laws] [Code.Laws] [Ring.Slots] {R} [Ring.Laws R] [B : Session.Base]
theorem call_spec {s σ} (h : SessionIs s σ) (ready : 2 ≤ σ.stage) (g : Usize) (hg : g.val < σ.plan.groups) (cx) (c : Slice check.Claim) {x}
    (hc : ClaimsAre c.val x) (fit : ∀ a ∈ x, ∀ t ∈ a.terms, t.1 < σ.plan.n) :
    Runs (check.Session.call s g cx c) (call R σ g.val (bytes cx.val) x) fun r y => CallIs σ.plan r.1 y.1 ∧ y.1.group = g.val ∧
      PowersAre r.2.1.val y.2.1 ∧ y.2.1.length = σ.plan.lanes ∧ AreZ r.2.2.val y.2.2 ∧ y.2.2.length = σ.plan.lanes := by
  have el : s.plan.lanes.val = σ.plan.lanes := by rw [← h.plan]; rfl
  have fits := h.fine.plan
  have en : (alloc.vec.Vec.len s.slots).val = σ.plan.n := by rw [vec_len_val, held_length h.slots.1, h.fine.lasting.2.2.1]
  have ep : s.pairs.place.val = σ.pairs.place := by rw [h.pairs.1]
  have := width_val
  unfold check.Session.call call
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine .step (spec_mono (B.first _ g (h.plan ▸ fits) (by have := fits.2.2.2.1; omega)) fun a ha => ?_)
  rw [h.plan] at ha
  rw [← el, ← en]
  refine .bind (lanes_spec Streams.Laws.draw_p cx c hc _ _ (en ▸ fit)) ?_
  rintro ⟨W, V, b⟩ ⟨psi, beta⟩ - ⟨h1, h2, h3, h4⟩
  simp only [uncurry_apply_pair, el, en] at h1 h2 h3 h4
  simp only [uncurry_apply_pair, el, en, pure]
  refine .some (spec_bind (powers_spec _ (by simpa using h3) (by rcases fits.2.2.2.2 with c | c <;> omega)) fun p hp => ?_)
  step as ⟨f, hf⟩
  refine spec_bind (B.toward _ g h (ep ▸ h.pairs.2.2.2.2.1) hg) fun pads hpads => ?_
  rw [ep] at hpads
  refine spec_bind (call_loop (R := R) h ready _ a en W h1 (fun l => by simp [weights]) p hp h4 pads hpads
    (toward_length h.fine h.pairs.2.2.2.2.1 hg) _ _ rfl rfl V h2) ?_
  rintro ⟨v3, v4, s1, s2, k⟩ ⟨r1, r0, r2, r3, r4, r5⟩
  rw [ha] at r2
  refine (spec_ok _).2 ⟨⟨⟨rfl, hg, by simp [hf, ha]⟩, rfl, ⟨r1, by simp, ?_⟩, ⟨r2, by simp, ?_⟩, ⟨r3, by simp⟩, r4, by simp⟩, hp, h4, r5, by simp⟩
  · simp only [List.forall_mem_map, List.mem_range, Code.encode_length, List.length_map]
    intro l hl; rw [r0 l hl]
  · simp only [List.forall_mem_map, Code.encode_length, List.length_append, List.length_replicate, List.length_map, List.length_range]
    intro _ _
    have : σ.plan.lanes * (g.val + 1) ≤ σ.plan.lanes * σ.plan.groups := Nat.mul_le_mul_left _ hg
    simp only [Plan.rows, Plan.first, Nat.mul_assoc, Nat.mul_succ] at this ⊢
    omega

omit [Streams.Laws] [Code.Laws] [Ring.Slots] in
theorem omega_spec {s σ} (h : SessionIs s σ) (p : Slice (alloc.vec.Vec zq.Zq)) {beta} (hp : PowersAre p.val beta) (lb : beta.length = σ.plan.lanes)
    (k : Slice zq.Zq) {keyed} (hk : AreZ k.val keyed) (lk : keyed.length = σ.plan.lanes) (j g : Usize) (hj : j.val < σ.size) (hg : g.val < σ.plan.groups) :
    check.Session.omega s p k j g ⦃ r => AreZ r.val ((List.range σ.plan.lanes).map fun l => joined beta (σ.held j.val g.val) l - keyed[l]!) ⦄ := by
  have el : s.plan.lanes.val = σ.plan.lanes := by rw [← h.plan]; rfl
  have := h.fine.plan.small
  have := hk.length
  unfold check.Session.omega check.Session.omega_loop
  refine spec_bind (B.held j g h hj hg) fun held hh => spec_bind (count_spec _ (by omega)) fun n _ => ?_
  refine index_loop _ (fun i (r : alloc.vec.Vec zq.Zq) => AreZ r.val ((List.range i).map fun l => joined beta (σ.held j.val g.val) l - keyed[l]!)) _ _ _ _ (by simp) .nil ?_ ?_
  · intro i it it' y hi e t
    have hi' : i.val < k.val.length := by omega
    have : y.val.length = i.val := by simpa using t.length
    simp only [check.Session.omega_loop.body, e, bind_tc_ok, uncurry_apply_pair, secret_deref, slice_at k i hi']
    refine spec_bind (joined_spec p hp _ (by simpa using hh) (by simp [Sess.held, toward_length h.fine hj hg, lb]) i (by omega)) fun z hz => ?_
    refine spec_bind (Arith.Laws.sub hz (hk.get hi')) fun o ho => ?_
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by rw [hv, range_map_succ]; exact t.push ho⟩
  · intro it it' y e t
    simp only [check.Session.omega_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, el ▸ t⟩
end Refine.GlazeLasting.Check
