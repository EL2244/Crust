import Refine.Seed.Statement.SessionRound
import Refine.Seed.Proof.Setup
import Refine.Seed.Proof.Session
import Refine.Seed.Proof.Session.Names

/-! # The guard before a complaint, on a member that holds the machine's state -/

namespace Refine.Seed.Session.Proof.Guard

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Refine.Seed.Proof Rust Result ControlFlow Refine.Seed.SessionRound
open Refine.Seed.Log (Message bytesOf)
open Refine.Seed.Setup (said)
attribute [local irreducible] rising

/-- In a list of blocks of one length, the k-th block. -/
theorem block_getD {β : Type} (l : List β) (g : β → List ℕ) (w : ℕ) (hg : ∀ x ∈ l, (g x).length = w) (k : ℕ) (hk : k < l.length)
    (i : ℕ) (hi : i < w) (t : List ℕ) : (l.flatMap g ++ t).getD (w * k + i) 0 = (g l[k]).getD i 0 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    have hx := hg x (by simp)
    rw [List.flatMap_cons, List.append_assoc]
    cases k with
    | zero => simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]; exact List.getD_append _ _ _ _ (by omega)
    | succ k =>
      rw [List.getD_append_right _ _ _ _ (by rw [hx]; nlinarith), hx, show w * (k + 1) + i - w = w * k + i by
        rw [Nat.mul_succ]; omega]
      exact ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) k (by simpa using hk)

theorem blocks_length {β : Type} (l : List β) (g : β → List ℕ) (w : ℕ) (hg : ∀ x ∈ l, (g x).length = w) :
    (l.flatMap g).length = w * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, hg x (by simp), ih fun y hy => hg y (List.mem_cons_of_mem _ hy)]
    simp [Nat.mul_succ, Nat.add_comm]

theorem lists_true {β : Type} (joins : Slice U8) (body : Usize) (members : Slice U16) (l : List β) (p : β → ℕ) (g : β → List ℕ)
    (hg : ∀ x ∈ l, (g x).length = body.val) (hj : nats joins.val = l.flatMap fun x => p x :: g x)
    (hm : nats members.val = l.map p) (hb : body.val ≤ 2 ^ 14) (hl : l.length ≤ 128) :
    count.lists joins body members ⦃ r => r = true ⦄ := by
  have big := usize_big
  have lm : members.val.length = l.length := by simpa [nats] using congrArg List.length hm
  have lj : joins.val.length = (1 + body.val) * l.length := by
    have := blocks_length l (fun x => p x :: g x) (1 + body.val) fun x hx => by simp [hg x hx, Nat.add_comm]
    rw [← hj] at this; simpa [nats] using this
  unfold count.lists count.lists_loop
  step as ⟨i1, h1⟩
  have : i1.val * members.val.length ≤ Usize.max := by
    rw [h1, lm]; exact (Nat.mul_le_mul (by omega : _ ≤ 2 ^ 15) hl).trans (by omega)
  step as ⟨i3, h3⟩
  rw [if_neg (by simp; scalar_tac)]
  refine range_loop _ members.val.length (fun _ (a : Bool) => a = true) _ _ _ (by simp) (by simp) rfl ?_ ?_
  · rintro k it it' a hk e rfl
    unfold count.lists_loop.body
    simp only [e, bind_tc_ok]
    have kb : (1 + body.val) * k.val + 0 < (1 + body.val) * l.length := by nlinarith
    step as ⟨j, hj0⟩
    have : j.val * k.val ≤ Usize.max := by rw [hj0]; nlinarith
    step as ⟨j1, hj1⟩
    have e1 : j1.val = (1 + body.val) * k.val := by rw [hj1, hj0]
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    have a1 := block_getD l (fun x => p x :: g x) (1 + body.val) (fun x hx => by simp [hg x hx, Nat.add_comm]) k.val
      (by omega) 0 (by omega) []
    rw [List.append_nil, ← hj, Nat.add_zero, ← e1] at a1
    have a2 : x.val = p l[k.val] := by
      rw [← show _ = p l[k.val] from a1, hx, nats, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega)]; rfl
    have a3 : z.val = p l[k.val] := by
      have := congrArg (·[k.val]?) hm
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (show k.val < l.length by omega),
        Option.map_some, Option.some.injEq] at this
      rw [hz, this]
    rw [if_neg (by simp; rw [a2, a3])]
    simp
  · rintro it a e rfl
    unfold count.lists_loop.body
    simp only [e, bind_tc_ok]
    simp

variable [varve.Ext]

section Again
variable (fr : deal.Frame) (me : U16) (dk : Slice U8) (ps : Slice log.Post) (b : Slice U8)
  {xs : F → Option Message} (h : Came ps b xs) (hm : ∀ j ∈ fr.members.val, j.val < 256)
  (own : List (List ℕ)) (sm : List ℕ → Option (List (List ℕ))) (rc : HeldV → List ℕ → Option (List (List ℕ)))
  (hsm : ∀ s : Slice U8, fr.sums s ⦃ r => r.map (·.val.map words) = sm (nats s.val) ⦄)
  (hrc : ∀ (x : count.Held) (s : Slice U8), x.dealer ∈ fr.members.val → x.dealer ≠ me →
    holdV fr.n.val sm xs x.dealer.val = some (heldV x) →
    (xs x.dealer.val).bind (·.part) = some (nats s.val) →
    fr.receive x.dealer me x.parts.deref x.sums.deref dk s ⦃ r => r.map sharesV = rc (heldV x) (nats s.val) ⦄)
include h hm hsm hrc

theorem again_spec (j : U16) (jm : j ∈ fr.members.val) (id : Std.Array U8 48#usize) (v : HeldV)
    (hv : receivedV fr.n.val me.val own sm rc xs j.val = some (v, 2)) (hid : dig id = v.2.1) :
    count.again fr me dk j id ps b ⦃ o => o = some 2#u8 ⦄ := by
  unfold count.again
  apply spec_bind (hold_spec fr j ps b h (hm j jm) sm hsm)
  intro o ho
  unfold receivedV at hv
  obtain ⟨u, hu, hv⟩ := Option.map_eq_some_iff.1 hv
  rw [hu] at ho
  obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨d, -⟩ := holdV_some hu
  have d : x.dealer = j := UScalar.eq_of_val_eq d
  have c : j.val ≠ me.val := fun c => by rw [if_pos c] at hv; cases hv
  rw [if_neg c] at hv
  simp only [wraps, bind_tc_ok]
  apply spec_bind (part_of_spec ps b h j (hm j jm))
  rintro (_ | s) ⟨w, hp⟩
  · rw [← hp] at hv; cases hv
  obtain ⟨w1, w2⟩ := w s rfl
  simp only [wraps, bind_tc_ok]
  step as ⟨t, ht, _⟩
  have hp' : (xs j.val).bind (·.part) = some (nats t.val) := by rw [← hp, cut_body ht]; rfl
  have := hrc x t (d ▸ jm) (fun e => c (by rw [← d, e])) (by rw [d, hu]) (by rw [d, hp'])
  simp only [wraps, d] at this
  apply spec_bind this
  intro o5 h5
  rw [hp'] at hv
  dsimp only at hv
  rw [← h5] at hv
  obtain ⟨rfl, hv⟩ := Prod.mk.inj hv
  have e : x.id = id := dig_inj hid.symm
  cases o5 with
  | some _ => simp at hv
  | none => simp [e, count.COMPLAINT, core.array.equality.PartialEqArray.ne, array_eq]

theorem fail_again_spec (y : Slice U8) (pre post : List ℕ) (hp : pre.length = 6) (few : fr.members.val.length ≤ 128)
    (hy : nats y.val = pre ++ ((nats fr.members.val).flatMap
      (fun j => entryV (receivedV fr.n.val me.val own sm rc xs j)) ++ post)) :
    count.fail_again fr me dk y ps b ⦃ r => r = true ⦄ := by
  have big := usize_big
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  have hS : count.STATEMENT.val = 6 := by unfold count.STATEMENT; rfl
  generalize hR : receivedV fr.n.val me.val own sm rc xs = R at hy
  have ly : 6 + 49 * fr.members.val.length ≤ y.val.length := by
    have := congrArg List.length hy
    rw [List.length_append, List.length_append, blocks_length _ _ 49 fun _ _ => entryV_length _, hp] at this
    simp [nats] at this; omega
  unfold count.fail_again count.fail_again_loop
  refine range_loop _ fr.members.val.length (fun _ (a : Bool) => a = true) _ _ _ (by simp) (by simp) rfl ?_ ?_
  · rintro k it it' a hk e rfl
    unfold count.fail_again_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨a, ha⟩
    have ea : a.val = 6 + 49 * k.val := by rw [ha, h2, h1, hD, hS]
    have get : ∀ i < 49, (nats y.val).getD (a.val + i) 0 = (entryV (R fr.members.val[k.val].val)).getD i 0 := fun i hi => by
      rw [hy, List.getD_append_right _ _ _ _ (by omega), hp, ea, show 6 + 49 * k.val + i - 6 = 49 * k.val + i by omega,
        block_getD _ _ 49 (fun _ _ => entryV_length _) k.val (by simpa [nats] using hk) i hi]
      simp [nats]
    step as ⟨x, hx⟩
    have gx : (nats y.val).getD (a.val + 0) 0 = x.val := by
      rw [hx, nats, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]; rfl
    split
    swap
    · simp
    rename_i c
    have x2 : x.val = 2 := by rw [c]; unfold count.COMPLAINT; rfl
    step as ⟨i4, h4⟩
    step as ⟨d, hd⟩
    step as ⟨j, hj⟩
    have g0 := (get 0 (by omega)).symm.trans (gx.trans x2)
    rw [← hj] at g0 get
    rcases hr : R j.val with _ | ⟨v, w⟩
    · rw [hr] at g0; simp [entryV] at g0
    rw [hr] at g0 get
    obtain rfl : w = 2 := by simpa [entryV] using g0
    have ed : dig d = v.2.1 := by
      rw [Log.Proof.dig_at d y.val i4.val hd (by omega)]
      funext i
      have := get (1 + i.val) (by omega)
      rw [h4, Nat.add_assoc, this]
      simp only [entryV, Nat.add_comm 1, List.getD_cons_succ, if_neg (by decide : ¬ 2 = 0), bytesOf]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      exact Fin.ext (Nat.mod_eq_of_lt (v.2.1 i).isLt)
    apply spec_bind (again_spec fr me dk ps b h hm own sm rc hsm hrc j (hj ▸ List.getElem_mem hk) d v (hR ▸ hr) ed)
    rintro _ rfl
    exact ret (x := cont (it', true)) rfl
  · rintro it a e rfl
    unfold count.fail_again_loop.body
    simp only [e, bind_tc_ok]
    simp
end Again

variable {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : _root_.Seed.Session.Member (model st) (types st)} {r : session.Member}

omit [varve.Ext] in
theorem frame_head (x : List ℕ) (h : x.length < 2 ^ 16) (t : List ℕ) : Log.lengthAt (Log.frame x ++ t) 0 = x.length := by
  simp [Log.lengthAt, Log.frame]; omega

/-- The second reading on the member and the reply that the step state gives. -/
theorem state_again {x : F → Option Message} {b : Slice U8} {ps : alloc.vec.Vec log.Post} (w : World H st π id signer m r) (hl : m.last = some .deal)
    (h : Reads H st (dig r.context) 2 r.keys b ps.val x)
    (rd : ∀ s : U8, s.val = 2 → log.read st.n r.keys r.context s r.me b = ok (.Ok ps)) :
    session.Member.state r id ps.slice b ⦃ o => ∀ y, o.1 = .Ok y → session.Member.check_again o.2 st b y.slice ⦃ c =>
      c = if Thin st (octets y) then .Err .TooFew else .Ok () ⦄ ⦄ := by
  obtain ⟨fr, s, efr, hf⟩ := w.frame (by rw [hl]; decide)
  obtain ⟨vk, hk⟩ := w.keys
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := w.holds
  simp only [hl, number, _root_.Seed.Session.context, contextOf] at h2 h3 h4 h5 h7 h8 h10 h11
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  obtain ⟨m1, m2, m3⟩ := w.me
  have big := w.big
  obtain ⟨dt, edt, e11⟩ := Option.map_eq_some_iff.1 h11
  have ho : r.seed.owner.val = π.me := congrArg (·.2.1) h4
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (source_wide_spec H w.calls r.seed 0#u8 0#u16 (by omega))
  have es : wide z.val = (env H st π).seed :=
    hz.trans (congrArg (fun s : Key × ℕ × Dig => H.drawWide s.1 s.2.1 s.2.2 0 0) h4)
  obtain ⟨dk, ek, hdk⟩ := spec_imp_exists (CallsAre.kemExpanded_is w.calls z.val)
  have ed : nats dk.val.val = H.kemExpanded (env H st π).seed := by rw [hdk, es]
  generalize hrc0 : (fun (h : HeldV) (c : List ℕ) => (if c.length < 1568 then none else
    pointsV H (dig fr.run) (nats fr.members.val) s h π.me
      (H.decaps (H.kemExpanded (env H st π).seed) (c.take 1568)) (c.drop 1568)).map fun y => [residues y]) = rc
  have hrc : ∀ (y : count.Held) (c : Slice U8), y.dealer ∈ fr.members.val → y.dealer ≠ r.me →
      holdV fr.n.val (sumsV st) x y.dealer.val = some (heldV y) → (x y.dealer.val).bind (·.part) = some (nats c.val) →
      fr.receive y.dealer r.me y.parts.deref y.sums.deref dk.val.slice c ⦃ o => o.map sharesV = rc (heldV y) (nats c.val) ⦄ := by
    intro y c k1 k2 k3 k4
    subst hrc0
    obtain ⟨u, -, k3⟩ := Option.bind_eq_some_iff.1 k3
    obtain ⟨-, k3⟩ := Option.ite_none_right_eq_some.1 k3
    obtain ⟨sm, e1, k3⟩ := Option.map_eq_some_iff.1 k3
    obtain ⟨l, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨q1, q2⟩ := sums_rows (show y.sums.val.map words = _ from (congrArg (·.2.2.2.1) k3).symm)
    have ll := (unpackF_some e2).2.1
    refine spec_mono (receive_is w.calls fr y.dealer r.me _ _ _ c hf.single (List.mem_map_of_mem k1) w.me_lt
      (by rw [deref_eq]; exact q1) (by rw [q2, skip, hf.zero, hf.deg]; simp [chunks]) (by
        rw [q2]; intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
        have := List.mem_range.1 hk
        simp; omega) ed) fun o ho => ho.trans ?_
    dsimp only
    rw [m1, Rust.nats_length, deref_eq]; rfl
  clear h5 h10 h11 e11 h9
  unfold session.Member.state count.kem_seed
  rw [edt, efr]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair, ez, ek]
  refine spec_bind (receive_spec fr r.me _ dt.own ps.slice b (h.came a1) hf.single.small (nodup_of_numbers hf.members) (sumsV st)
    rc (sums_view hf) hrc) ?_
  rintro ⟨held, stm⟩ ⟨-, g2⟩
  dsimp only at g2 ⊢
  have few := hf.single.few
  have ls : stm.val.length = 49 * fr.members.val.length := by
    have := congrArg List.length g2
    rwa [Rust.nats_length, blocks_length _ _ 49 fun _ _ => entryV_length _, Rust.nats_length] at this
  have sg : r.signer = some signer := by rw [h8, hk]; rfl
  refine spec_mono (post_spec w.calls w.laws big _ id .State r.context _ _ signer w.signing.1 w.signing.2 (by
      show r.hedge.owner.val < 256
      rw [show r.hedge.owner.val = π.me from congrArg (·.2.1) h6.1]; omega) (fun _ _ => sg) (by show stm.val.length ≤ _; omega)
      (by rw [no_parts]; simp) (by rw [no_parts]; simp)) ?_
  rintro ⟨o, r'⟩ ⟨rfl, ho⟩ y rfl
  obtain ⟨sg, ey⟩ : ∃ sg, octets y = Log.frame ([3, 0] ++ nats stm.val) ++ Log.frame sg := by
    dsimp only [Log.written] at ho
    generalize H.sign _ _ _ _ = u at ho
    rcases u with _ | sg
    · cases ho
    · exact ⟨sg, (Sum.inl.inj ho).trans (by rw [no_parts]; simp [Log.replyOf, Log.headOf, stepNumber])⟩
  have lh : Log.lengthAt (nats y.slice.val) 0 = 2 + stm.val.length := by
    rw [show nats y.slice.val = _ from ey, frame_head _ (by simp [nats]; omega)]; simp [nats]; omega
  have ly : 4 + Log.lengthAt (nats y.slice.val) 0 ≤ y.slice.length := by
    have := congrArg List.length ey
    simp [octets, nats, Log.frame] at this
    rw [lh]; simp; omega
  have sy := fun v => Setup.Proof.says_spec y.slice st.n v a1 ly
  unfold session.Member.check_again count.kem_seed Thin
  apply spec_bind (sy _)
  intro c hc
  rw [show count.COMPLAINT.val = 2 by unfold count.COMPLAINT; rfl] at hc
  split
  · rename_i c0
    exact ret (if_neg fun t => t.1 (by rw [show said (octets y) _ _ = c.val from hc.symm, c0]; rfl)).symm
  rename_i c0
  have c0' : said (octets y) st.n.val 2 ≠ 0 := fun t => c0 (UScalar.eq_of_val_eq (hc.trans t))
  simp only [wraps, bind_tc_ok, ez, ek]
  have er : H.run (dig r.sid) (nats r.roster.slice.val) = dig fr.run := by
    rw [h6.2.1, show nats r.roster.slice.val = _ from h6.2.2, hf.run]; rfl
  rw [(names_true (H := H) w.calls.2.2.1).2 er, bind_tc_ok, if_pos rfl]
  have own := (w.inv.enough (by rw [hl]; decide)).2
  have lo := w.inv.joined _ _ own
  have lj : r.join.val.length = 1568 + if st.plan.count.val = 0 then 2592 else 5184 := by
    have := congrArg List.length h7
    simp only [octets, Rust.nats_length, if_true, List.length_append, Nat.one_le_ofNat] at this
    rw [this, lo.2.1, lo.2.2.2]
  apply spec_bind (lists_true r.roster.slice r.join.len fr.members.slice (present (parties st) m.joins) (·.1.val)
    (fun y => y.2.1 ++ y.2.2) (fun y hy => by
      obtain ⟨j, -, e⟩ := List.mem_filterMap.1 hy
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      have := w.inv.joined j u hu
      simp [this.2.1, this.2.2.2, lj]) h6.2.2 (by
      rw [show nats fr.members.slice.val = _ from hf.members, numbers, _root_.Seed.Session.members, rising_dom a1, List.map_map]; rfl)
    (by simp [lj]; split <;> omega) ((List.length_filterMap_le ..).trans (by simp [parties]; omega)))
  rintro _ rfl
  rw [if_pos rfl]
  apply spec_bind (CallsAre.kemKey_is w.calls z.val)
  intro v hv
  have := capsule_val
  step as ⟨s4, e4, _⟩
  apply spec_bind (Log.Proof.same_spec _ _)
  intro t ht
  rw [ht.2 (nats_injective (by
    rw [show nats v.slice.val = _ from hv, es, e4]
    have : nats (List.slice 0 wire.CAPSULE.val r.join.val) = (octets r.join).take 1568 := by simp [octets, nats, List.slice, *]
    simp only [if_true, Nat.one_le_ofNat] at h7
    rw [this, h7]; exact (List.take_left' lo.2.1).symm)), if_pos rfl]
  step as ⟨i2, hi2⟩
  rw [show fr.run = r.context from dig_inj (hf.run.trans h3.symm), rd _ (by simp [IScalar.hcast_val_eq, hi2])]
  simp only [wraps, bind_tc_ok]
  apply spec_bind (fail_again_spec fr r.me dk.val.slice ps.slice b (h.came a1) hf.single.small (sharesV dt.own) (sumsV st) rc
    (sums_view hf) hrc y.slice (((Log.frame ([3, 0] ++ nats stm.val)).take 6)) (Log.frame sg) (by simp [Log.frame]) few (by
      rw [show nats y.slice.val = _ from ey, ← g2]; simp [Log.frame]))
  rintro _ rfl
  rw [if_pos rfl]
  apply spec_bind (sy _)
  intro g hg
  rw [show count.GOOD.val = 1 by unfold count.GOOD; rfl] at hg
  split
  · rename_i lt
    exact ret (if_pos ⟨c0', by rw [show said (octets y) _ _ = g.val from hg.symm]; exact lt⟩).symm
  · rename_i lt
    exact ret (if_neg fun t => lt (by have := t.2; rw [show said (octets y) _ _ = g.val from hg.symm] at this; exact this)).symm

theorem passes_inv (w : World H st π id signer m r) (b : Slice U8) (hr : r.last = some .Deal) {o}
    (e : session.Member.step r st id b = .ok o) :
    session.Member.guarded r st id b ⦃ o' => if ∃ y, o.1 = .Ok y ∧ Thin st (octets y) then
      o'.1 = .Err .TooFew ∧ o'.2.last = some .Show else o' = o ⦄ := by
  have h2 := w.holds.2.1
  rw [hr] at h2
  have hl : m.last = some .deal := by
    rcases hl : m.last with _ | t <;> rw [hl] at h2
    · cases h2
    · cases t <;> first | rfl | cases h2
  obtain ⟨o, r'⟩ := o
  unfold session.Member.guarded
  rw [e]
  rcases o with y | a
  swap
  · simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (by rw [if_neg (by simp)])
  have again : session.Member.check_again r' st b y.slice ⦃ c => c = if Thin st (octets y) then .Err .TooFew else .Ok () ⦄ := by
    have a1 := (setup_sizes w.ok).1
    obtain ⟨m1, m2, m3⟩ := w.me
    have ko : Log.KeysOk r.keys := by
      have := w.holds.2.2.2.2.2.2.2.2.1
      have l1 := congrArg List.length this.1
      have l2 := congrArg List.length this.2
      simp only [words, Rust.nats_length, List.length_map] at l1 l2
      refine ⟨l1.trans l2.symm, fun k hk => ?_⟩
      rw [this.2] at hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hj
      obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hz
      exact w.laws.2.2.2.2.2 _ _ hx
    unfold session.Member.step session.Member.posts at e
    rw [name_test, if_pos (decide_eq_true w.holds.2.2.2.2.2.1.2.1), hr] at e
    simp only [step_eq, wraps, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false] at e
    have s2 := step8 .Deal
    generalize IScalar.hcast .U8 (read_discriminant session.Step.Deal : Isize) = s at e s2
    obtain ⟨u, eu, ho, hw⟩ := spec_imp_exists (Log.Proof.read_spec H.toCalls st.n r.keys r.context s r.me b
      (CallsAre.log_is w.calls) ko (by omega))
    rw [eu] at e
    rcases u with ps | a
    swap
    · simp only [wraps, bind_tc_ok] at e; cases Result.ok_injective e
    simp only [wraps, bind_tc_ok] at e
    rw [if_pos (by omega), s2, m1] at ho
    cases hp : Log.posts H.toCalls st.n.val r.keys (dig r.context) (stepNumber (some .Deal)) π.me (nats b.val) with
    | none => rw [hp] at ho; cases ho
    | some qs =>
      rw [hp] at ho
      obtain rfl := Sum.inl.inj ho
      have := state_again w hl (reads_of hp a1 (hw ps rfl)).1 fun s' hs => by rwa [show s' = s from UScalar.eq_of_val_eq (hs.trans s2.symm)]
      rw [e] at this
      exact (spec_ok _).1 this y rfl
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  apply spec_bind again
  rintro _ rfl
  by_cases t : Thin st (octets y)
  · simp only [if_pos t]
    unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    rw [show (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize =
      zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes from rfl, each_default _ 0#u8 rfl]
    simp only [bind_tc_ok]
    apply spec_bind (erase_spec r')
    rintro _ rfl
    obtain ⟨z, ez, -⟩ := spec_imp_exists spent_is
    simp only [ez, bind_tc_ok]
    exact ret (by rw [if_pos ⟨y, rfl, t⟩]; exact ⟨rfl, rfl⟩)
  · simp only [if_neg t]
    exact ret (by rw [if_neg fun ⟨_, c, d⟩ => t (by cases c; exact d)])

theorem passes : Passes := fun _ _ _ _ _ _ b _ vk _ hH hL hr hk hm hh l e =>
  passes_inv ⟨hH, hL, hr, ⟨vk, hk⟩, Reached.inv hm, hh⟩ b l e

theorem ends : Ends := fun r st id b o l e => by
  unfold session.Member.round session.Member.step at e
  rw [l] at e
  obtain ⟨_, -, e⟩ := Setup.Proof.bind_ok e
  obtain ⟨_ | _, -, e⟩ := Setup.Proof.bind_ok e
  · cases Result.ok_injective e; exact ⟨rfl, _, rfl⟩
  simp only [wraps, bind_tc_ok, if_true] at e
  obtain ⟨_ | _, -, e⟩ := Setup.Proof.bind_ok e
  · cases Result.ok_injective e; exact ⟨rfl, _, rfl⟩
  obtain ⟨_ | _, -, e⟩ := Setup.Proof.bind_ok e <;> simp only [wraps, bind_tc_ok] at e <;>
    (cases Result.ok_injective e; exact ⟨rfl, _, rfl⟩)

/-- A round's inner call does not read the secret of the identity. -/
theorem step_secret (r st) (id : setup.Identity) (s b) :
    session.Member.step r st { id with secret := s } b = session.Member.step r st id b := by
  have post : ∀ r, session.Member.post r { id with secret := s } = session.Member.post r id := fun _ => rfl
  have file : ∀ r st, session.Member.file r st { id with secret := s } = session.Member.file r st id := fun _ _ => by
    unfold session.Member.file; simp only [post]
  unfold session.Member.step session.Member.impl.join session.Member.deal session.Member.state session.Member.answer
    session.Member.settle session.Member.echo session.Member.coin session.Member.spread session.Member.gather session.Member.show
  simp only [post, file]

end Refine.Seed.Session.Proof.Guard
