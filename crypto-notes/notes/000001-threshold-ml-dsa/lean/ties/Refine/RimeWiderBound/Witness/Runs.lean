import Refine.RimeWiderBound.Witness.Steps
/-! # The translated calls run to a signature and to a certified record -/
noncomputable section
namespace Refine.RimeWider.Bound.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider RimeWider.Witness
open Common hiding fixed part
open Fips204 (part)
open Aeneas.Std.alloc.vec (Vec)

/-- The calls that compute φ. -/
@[reducible] def beside (φ : Fns) : rime_wider.Bound :=
  { outside φ with
    bound_offer gid i k nm x := inArray φ "offer" [bytes gid.val, le 2 i.val, bytes k.val, bytes nm.val, bytes x.val] _
    bound_token gid i v S h x := inArray φ "bound-token" [bytes gid.val, le 2 i.val, bytes v.val, le 8 S.val, bytes h.val, bytes x.val] _
    bound_session gid mu S d s h :=
      inArray φ "bound-session" [bytes gid.val, bytes mu.val, le 8 S.val, bytes d.val, bytes s.val, bytes h.val] _
    bound_gate k s j l := inArray φ "gate" [bytes k.val, bytes s.val, le 2 j.val, le 2 l.val] _
    bound_cover s j l x := inArray φ "cover" [bytes s.val, le 2 j.val, le 2 l.val, bytes x.val] _ }
theorem hashes' (φ : Fns) : @Hashes (beside φ) φ :=
  @Hashes.mk (beside φ) φ (fun _ _ _ _ _ => inArray_ok ..) (fun _ _ _ _ _ _ => inArray_ok ..) (fun _ _ _ _ _ _ => inArray_ok ..)
    (fun _ _ _ _ => inArray_ok ..) fun _ _ _ _ => inArray_ok ..
variable {ρ : Row}
theorem calm_mark (h : Calm ρ) (h9 : ρ ∈ nine) : Calm ρ.mark := ⟨nine_mark h9, h.draws, h.check, h.accept, h.sizes⟩
theorem row_marked (h9 : ρ ∈ nine) (x : Bytes) : rowOf (ρ.mark.title ++ x) = .ok ρ.mark := by
  have t := (tame (nine_rows h9)).title
  have k : ∀ ρ ∈ nine, (∃ y ∈ ρ.mark.title.head?, 128 ≤ y.val) ∧ plain ρ.mark.title = ρ.title := by decide +kernel
  obtain ⟨⟨y, hy, k1⟩, k2⟩ := k ρ h9
  generalize ρ.mark.title = l at hy k2
  cases l <;> cases hy
  refine need_then ⟨y, rfl, k1⟩ ?_
  rw [show plain (y :: _ ++ x) = plain (y :: _) ++ x from rfl, k2, List.take_left' t.1, t.2 h9]; rfl
theorem group_marked (h9 : ρ ∈ nine) : readGroup (toy ρ.mark) (rec₀ ρ.mark (64 * ρ.N)) = .ok (group₀ ρ.mark) :=
  ok_then (by rw [rec₀, List.append_assoc]; exact row_marked h9 _) (on₀ (nine_mark h9))

theorem session_runs (H : Refines) (h₀ : Calm ρ) (h9 : ρ ∈ nine) (f : ρ.family = 0) : SessionRuns ρ.tag := by
  have h := calm_mark h₀ h9
  have rd := group_marked h9
  let _ := beside (toy ρ.mark)
  have C := computes (sized ρ.mark)
  obtain ⟨R, B, ⟨M, -⟩, K, P, -, L⟩ := H (toy ρ.mark) C (hashes' _)
  obtain ⟨x, hx⟩ := found M h9 f
  have hF := fills ρ.mark (nine_rows h9)
  have dl := K.deal x ρ (toVecs enrolments).deref (toArray _ (zeros 64)) hx h9 hF
  have lo s i r e p := (K.load x ρ s i r e p hx h9 hF).1
  suffices ∃ e s record parcels g set q flags r sig ctx msg, named.bound.deal x e s = ok (.Ok (record, parcels)) ∧
      named.bound.Group.read record.deref = ok (.Ok g) ∧ Steers g set ctx msg q flags r sig ∧ ∀ l < ρ.mark.T, ∃ seed i p,
        i.val = (members (setOf set.val))[l]! ∧ keygen.enrol seed = ok e.val[i.val - 1]! ∧
        named.bound.Signer.load x seed i record.deref e (parcels.val[i.val - 1]!).deref = ok (.Ok p) ∧
        Answers p ctx msg (Function.update q 3 flags.val[l]!) fun k => (r k).val[l]! by
    obtain ⟨e, s, record, parcels, g, set, q, flags, r, sig, ctx, msg, k⟩ := this
    exact ⟨_, _, C, hashes' _, x, ρ, e, s, record, parcels, g, set, q, flags, r, sig, ctx, msg, hx, rfl, k⟩
  change readGroup _ (rec₀ _ (64 * ρ.mark.N)) = _ at rd
  clear hF hx C
  generalize ρ.mark = ρ at *
  have t := tame h.listed
  have ⟨t1, t2, t3, _⟩ := t.sizes
  have ⟨n10, t7, b10, k2⟩ := h.sizes
  have hS : ρ.Quorum (Finset.Icc 1 ρ.T) := ⟨by simp, Finset.Icc_subset_Icc_right t2.le⟩
  generalize Finset.Icc 1 ρ.T = S at hS
  have s64 : S ⊆ Finset.Icc 1 64 := hS.2.trans (Finset.Icc_subset_Icc_right t3)
  obtain ⟨set, hset⟩ := word64 (bitset_lt s64)
  replace hset : setOf set.val = S := by rw [hset, setOf_bitset s64]
  obtain ⟨⟨record, parcels⟩, e0, hr, hp⟩ := gives dl (by rw [enrolments_owned]; exact deal₀ h _)
  obtain ⟨g, e1, hg⟩ := gives (K.group record.deref (served ρ _)) (by rw [deref_bytes hr]; exact rd)
  have nil : bytes (toVec []).deref.val = [] := deref_bytes (toVec_bytes (by decide))
  have hn : bytes (toArray 16#usize (zeros 16)).val = zeros 16 := toArray_bytes List.length_replicate
  obtain ⟨r, q₁, q₂, q₃, q₄, σ, d₁, d₂, d₃, d₄, d₅, len, c0, c1, c2, c3, c4, c5, each⟩ :=
    headed h hS (bytes (toArray 48#usize (zeros 48)).val) (bytes (toArray 48#usize (zeros 48)).val)
  have ml : (members S).length = ρ.T := by rw [members_length, hS.1]
  have own (k) (hk : k < 5) : owned (toVecs ((members S).map (r k))).deref.val = (members S).map (r k) :=
    toVecs_owned (by rw [List.length_map, ml]; omega) fun b hb => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; exact len k hk j
  have back (k) (hk : k < 5) (l) (hl : l < ρ.T) (v) (hv : Same v (r k (members S)[l]!)) : v = (toVecs ((members S).map (r k))).val[l]! := by
    have e := own k hk
    rw [deref_val] at e
    refine same_vec hv ?_
    rw [owned_get e (by rw [List.length_map, ml]; exact hl), getElem!_pos _ l (by rw [List.length_map, ml]; exact hl), List.getElem_map,
      getElem!_pos _ l (ml ▸ hl)]
  have W := L g _ hg
  obtain ⟨ask, ea, ha⟩ := spec_imp_exists (W.ask (toArray 16#usize (zeros 16)))
  obtain ⟨⟨y₀, q1⟩, s0, h0, a1⟩ := gives (W.offered set (toArray 16#usize (zeros 16)) _) (by rw [own 0 (by decide), hset, hn]; exact c0)
  obtain ⟨_, y₁, s1, -, h1⟩ := moves ((W.steps y₀ _ h0 fun _ => rfl).2 _).1 (by rw [own 1 (by decide)]; exact c1)
  obtain ⟨q2, y₂, s2, a2, h2⟩ := moves ((W.steps y₁ _ h1 fun _ => rfl).1 (toVec []).deref (toVec []).deref) (by rw [nil]; exact c2)
  obtain ⟨flags, y₃, s3, a3, h3⟩ := moves ((W.steps y₂ _ h2 fun _ => rfl).2 _).2.1 (by rw [own 2 (by decide)]; exact c3)
  obtain ⟨o4, y₄, s4, a4, h4⟩ := moves ((W.steps y₃ _ h3 fun _ => rfl).2 _).2.2.1 (by rw [own 3 (by decide)]; exact c4)
  obtain ⟨o5, y₅, s5, a5, -⟩ := moves ((W.steps y₄ _ h4 fun _ => rfl).2 _).2.2.2 (by rw [own 4 (by decide)]; exact c5)
  cases a4 with | @some q4 _ a4 =>
  cases a5 with | @some sig _ a5 =>
  refine ⟨_, _, record, parcels, g, set, ([ask, q1, q2, ask, q4][·]!), flags, fun k => toVecs ((members S).map (r k)), sig, _, _,
    e0, e1, ⟨_, y₀, y₁, y₂, y₃, y₄, y₅, ea, s0, s1, s2, s3, s4, s5⟩, fun l hl => ?_⟩
  have hi : (members S)[l]! ∈ S := mem_members.1 (by rw [getElem!_pos _ l (ml ▸ hl)]; exact List.getElem_mem _)
  have back' k hk := back k hk l hl
  have b3 : bytes (flags.val[l]!).deref.val = q₃ := by
    rw [deref_val, owned_get a3 (by simpa using hl), AllLive.Tie.replicate_get _ _ _ hl]
  rw [hset]
  generalize (members S)[l]! = j at hi back'
  have hj := Finset.mem_Icc.1 (hS.2 hi)
  obtain ⟨i, rfl⟩ := word16 (n := j) (by omega)
  have sd : bytes (toArray 64#usize (seedOf i.val)).val = seedOf i.val := toArray_bytes List.length_replicate
  obtain ⟨v, en, hv⟩ := spec_imp_exists (M.enrol (toArray _ (seedOf i.val)))
  have ev : v = (toVecs enrolments).deref.val[i.val - 1]! := same_vec hv (by
    rw [owned_get enrolments_owned (by show _ < 10; omega), enrolments_get hj.1 (by omega), sd, enrol₀])
  have pc : bytes (parcels.val[i.val - 1]!).deref.val = parcel₀ ρ i.val := by
    rw [deref_val, owned_get hp (by simp [Row.parties]; omega), getElem!_pos _ _ (by simp [Row.parties]; omega), List.getElem_map]
    simp only [Row.parties, List.getElem_range']; congr 1; omega
  obtain ⟨p, ld, hp'⟩ := gives (lo (toArray _ (seedOf i.val)) i record.deref (toVecs enrolments).deref (parcels.val[i.val - 1]!).deref)
    (by rw [deref_bytes hr, enrolments_owned, pc]; exact load₀ h _ (mem_parties.2 hj))
  have A := P p _ hp'
  obtain ⟨p0, p1, p2, p3, p4⟩ := each i.val hi
  obtain ⟨⟨u₀, m0⟩, r0, u0, b0⟩ := gives (A.onOffer ask.deref (toArray _ (zeros 48))) (by rw [deref_bytes ha, hn]; exact p0)
  obtain ⟨_, r1, k1⟩ := gives (A.onCommit u₀ _ q1.deref (toArray _ (zeros 48)) u0 fun _ => rfl).2 (by rw [deref_bytes a1]; exact p1)
  obtain ⟨⟨u₁, m1⟩, rfl, u1, b1⟩ := taken_done k1
  obtain ⟨_, r2, k2⟩ := gives (A.onReveal u₁ _ q2.deref (toVec []).deref (toVec []).deref u1 fun _ => rfl).2.2
    (by rw [deref_bytes a2, nil]; exact p2)
  obtain ⟨⟨u₂, m2⟩, rfl, u2, b2⟩ := taken_done k2
  obtain ⟨_, r3, k3⟩ := gives (A.onFlag u₂ _ (flags.val[l]!).deref u2 fun _ => rfl).2 (by rw [b3]; exact p3)
  obtain ⟨⟨u₃, m3⟩, rfl, u3, b3'⟩ := taken_done k3
  obtain ⟨_, r4, k4⟩ := gives (A.onRespond u₃ _ q4.deref u3 fun _ => rfl) (by rw [deref_bytes a4]; exact p4)
  obtain ⟨m4, rfl, b4⟩ := taken_done k4
  rw [back' 0 (by decide) m0 b0] at r0; rw [back' 1 (by decide) m1 b1] at r1; rw [back' 2 (by decide) m2 b2] at r2
  rw [back' 3 (by decide) m3 b3'] at r3; rw [back' 4 (by decide) m4 b4] at r4
  exact ⟨_, i, p, rfl, ev ▸ en, ld, _, _, u₀, u₁, u₂, u₃, r0, r1, r2, r3, r4⟩

theorem keys_run (H : Refines) (h : Calm ρ) (h9 : ρ ∈ nine) : KeysRun := by
  have h' := calm_mark h h9
  let _ := beside (toy ρ)
  have C := computes (sized ρ)
  obtain ⟨R, B, ⟨-, G, -⟩, K, -⟩ := H (toy ρ) C (hashes' _)
  have n := h.sizes.1
  have g := (tame h.listed).grid
  have rd : read (toy ρ) (descr ρ.mark) = .ok (d₀ ρ true) := by
    have l := head_length h'
    refine ok_then (by rw [descr, List.append_assoc]; exact row_marked h9 _) (need_then (by rw [descr_length h']; omega) (need_then ?_ ?_))
    · rw [Row.digest, H_mute "row", descr, List.append_assoc, part, List.drop_left' (tame h'.listed).title.1,
        List.take_left' List.length_replicate]
    · rw [plain_mark h9, relabel, Row.digest, H_mute "row", descr, List.drop_left' l]
      exact ok_then (describe₀ h h9) rfl
  have hd : bytes (toVec (descr ρ.mark)).deref.val = descr ρ.mark := deref_bytes (toVec_bytes (by rw [descr_length h']; norm_num))
  have hr : bytes (toVec (rec₀ ρ.mark (64 * ρ.N))).val = _ :=
    toVec_bytes (by rw [rec_length h'.listed]; show 4517 + 352 * ρ.grid + 128 + _ ≤ _; omega)
  have hc : bytes (toVec (zeros 64 ++ reply₀ ρ 8)).val = _ :=
    toVec_bytes (by rw [List.length_append, List.length_replicate, reply_last]; omega)
  generalize (toVec (descr ρ.mark)).deref = d at hd
  generalize toVec (rec₀ ρ.mark (64 * ρ.N)) = record at hr
  generalize toVec (zeros 64 ++ reply₀ ρ 8) = certificate at hc
  have hm (k : ℕ) := entries_owned h (k + 1)
  generalize e : (fun k => toVecs (entries₀ ρ (k + 1))) = m
  replace hm (k : ℕ) : owned (m k).deref.val = entries₀ ρ (k + 1) := e ▸ hm k
  obtain ⟨y₀, e0, h0⟩ := gives (K.relay d (served ρ _)) (b := ⟨d₀ ρ true, []⟩) (by rw [hd, rd]; rfl)
  obtain ⟨y, q, rfl, rounds, -⟩ := chain (P := fun k x => R.relay x ⟨d₀ ρ true, replies₀ ρ k⟩) (Q := fun k x b x' =>
      keygen.Relay.impl.round x (m k).deref = ok (.Ok b, x') ∧ Same b (reply₀ ρ (k + 1))) h0 8
    fun k hk x hx => by
      obtain ⟨b, x', e, p, r⟩ := moves (G.round x _ (m k).deref hx) (by
        rw [hm]; exact relay₀ (d₀ ρ true) rfl hk fun u e1 e2 j hj => Seen.opens (β := true) (i := u.i) ⟨e1, rfl, e2⟩ hj)
      exact ⟨b, x', ⟨e, p⟩, r⟩
  obtain ⟨z, ez, -⟩ := gives (K.check d record.deref certificate.deref (served ρ _)) (b := group₀ ρ.mark) (by
    rw [hd, deref_bytes hr, deref_bytes hc]
    exact ok_then rd (ok_then (comesFrom₀ h'.listed (H_mute ..)) (need_then
      (by rw [List.length_append, List.length_replicate, reply_last]; rfl) (need_then (fun _ _ => rfl) (on₀ h'.listed)))))
  refine ⟨_, toy ρ, C, hashes' _, d, y, q, m, record, certificate, z, e0, fun k hk => (rounds k hk).1, ez, ?_, fun l hl => ?_⟩
  · have := congrArg List.length (hm 0)
    rwa [owned, List.length_map, deref_val, entries_length, n] at this
  obtain ⟨i, hi⟩ := word16 (n := l + 1) (by omega)
  have ip : i.val ∈ ρ.parties := mem_parties.2 (by omega)
  have asked (k : ℕ) (hk : k < 8) : bytes (q k).deref.val = reply₀ ρ (k + 1) := deref_bytes (rounds k hk).2
  have sent (k : ℕ) {v : Vec U8} (hv : Same v (zeros (len ρ (k + 1) i.val + 4627))) : v = (m k).val[l]! := same_vec hv (by
    have := hm k
    rw [deref_val] at this
    rw [owned_get this (by rw [entries_length]; omega), ← entries_get _ (by omega) (by omega), hi]; rfl)
  have heard {u : Run} {b z} (e : u.reply (toy ρ) b = .ok z) : u.onReply (toy ρ) b = .ok (.done z) := by
    have t := e
    rw [reply_eq] at t
    obtain ⟨_, t, -⟩ := Ends.bind_ok t
    rw [Run.onReply, t, e]; rfl
  obtain ⟨u₀, s0, a0⟩ := begin₀ (β := true) h ip (bytes (toArray 32#usize (zeros 32)).val)
  obtain ⟨⟨x₀, m0⟩, r0, p0, b0⟩ := gives (K.start (toArray _ (seedOf i.val)) i d (toArray _ (zeros 32)) (served ρ _))
    (by rw [hd, toArray_bytes (N := 64#usize) (b := seedOf i.val) List.length_replicate]; exact ok_then rd s0)
  obtain ⟨x, -, rfl, steps, u, p, a⟩ := chain (β := Unit) (P := fun k x => ∃ u, R.run x u ∧ At true ρ i.val k u) (Q := fun k x _ x' =>
      keygen.bound.KeyGen.on_reply x (q k).deref = ok (.Ok (.Done (.Send x' (m (k + 1)).val[l]!)))) ⟨u₀, p0, a0⟩ 7
    fun k hk x ⟨u, p, a⟩ => by
      obtain ⟨u', e, a'⟩ := step₀ (β := true) h ip h' hk a
      obtain ⟨o, eo, ho⟩ := gives (K.reply x u (q k).deref p (by rw [a.d]; rfl)) (by rw [asked k (by omega)]; exact heard e)
      obtain ⟨o, rfl, ho⟩ := taken_done ho
      cases o with
      | Send x' v => exact ⟨(), x', sent (k + 1) ho.2 ▸ eo, u', ho.1, a'⟩
      | Done => exact ho.elim
  obtain ⟨w, e⟩ := last₀ ip a
  obtain ⟨o, eo, ho⟩ := gives (K.reply _ u (q 7).deref p (by rw [a.d]; rfl)) (by rw [asked 7 (by omega)]; exact heard e)
  obtain ⟨o, rfl, ho⟩ := taken_done ho
  cases o with
  | Send => exact ho.elim
  | Done s r c =>
    rw [same_vec ho.2.1 hr, same_vec ho.2.2 hc] at eo
    rw [sent 0 (v := m0) b0] at r0
    exact ⟨i, _, _, x, s, hi, r0, steps, eo⟩
end Refine.RimeWider.Bound.Witness
