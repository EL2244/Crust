import Refine.SeedEngine.Statement.LinkRun
import Refine.SeedEngine.Proof.Honest.WholePrepare
import Refine.SeedEngine.Proof.Honest.WholeTake
import Refine.SeedEngine.Proof.Honest.Replies
import Refine.SeedEngine.Proof.Honest.LinkChecked
/-! # What the steps of the link read -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.LinkRun
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Proof.Whole
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator} {d : Dealer}

theorem same {y y' : Linked} (h1 : y.weights = y'.weights) (h2 : y.factors = y'.factors) :
    bitsOfK P y = bitsOfK P y' ∧ noteOf P y = noteOf P y' ∧ enterList P y = enterList P y' ∧ rowsOf P y = rowsOf P y' := by
  obtain ⟨w, f, c⟩ := y
  obtain ⟨w', f', c'⟩ := y'
  cases h1; cases h2
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem sums_congr {y : Linked} {a b : Mem} {u : Sums} (h0 : a.values u.nu.val = b.values u.nu.val)
    (h : ∀ w ∈ numberWires P d, a.values w = b.values w) : bitsOfK P y a d u = bitsOfK P y b d u ∧ noteOf P y a d u = noteOf P y b d u := by
  have e : sumZ P y a d u.modulus.val = sumZ P y b d u.modulus.val := funext fun t => congrArg List.sum (List.map_congr_left fun l hl =>
    Finset.sum_congr rfl fun i _ => congrArg _ (congrArg List.sum (List.map_congr_left fun w hw => by
      rw [h w.1.val (List.mem_flatMap.2 ⟨l, (List.mem_filter.1 hl).1, List.mem_map_of_mem hw⟩)])))
  have n : nuAt a u = nuAt b u := funext fun t => by rw [nuAt, nuAt, h0]
  have e' : noteE P y a d u = noteE P y b d u := funext fun t => by rw [noteE, noteE, e, n]
  have e'' : quotientK P y a d u = quotientK P y b d u := funext fun t => by rw [quotientK, quotientK, e, e', n]
  exact ⟨by rw [bitsOfK, bitsOfK, e''], by rw [noteOf, noteOf, e']⟩
/-- A dealer has one vector of sums, or one for each modulus. -/
theorem sums_shape (D : DealerOk P d) : d.sums.val = [] ∨ (∃ u, d.sums.val = [u]) ∨
    ∃ u v, d.sums.val = [u, v] ∧ u.modulus.val = 0 ∧ v.modulus.val = 1 := by
  have s : (d.sums.val.map (·.modulus.val)).Sublist [0, 1] := D.moduli ▸ List.filter_sublist
  generalize d.sums.val = l at s
  match l, s with
  | [], _ => exact .inl rfl
  | [u], _ => exact .inr (.inl ⟨u, rfl⟩)
  | [u, v], s => exact .inr (.inr ⟨u, v, rfl, by simpa using s.eq_of_length rfl⟩)
  | _ :: _ :: _ :: _, s => exact absurd s.length_le (by simp)
theorem nu_apart (D : DealerOk P d) {u v : Sums} (hu : u ∈ d.sums.val) (hv : v ∈ d.sums.val) :
    u.nu.val ≠ v.nu_bits.val ∧ u.nu.val ≠ v.quotients.val := by
  have a := (D.sums u hu).1.2.1
  have n : tieRing u.modulus.val ≠ .Bit := by unfold tieRing; split <;> nofun
  exact ⟨fun e => n (a.symm.trans (e ▸ (D.sums v hv).2.2.1.2.1)), fun e => n (a.symm.trans (e ▸ (D.sums v hv).2.2.2.1.2.1))⟩
theorem two_apart (D : DealerOk P d) {u v : Sums} (hu : u ∈ d.sums.val) (hv : v ∈ d.sums.val) (a : u.modulus.val = 0) (b : v.modulus.val = 1) :
    u.nu_bits.val ≠ v.nu_bits.val ∧ u.quotients.val ≠ v.quotients.val ∧ u.gaps.val ≠ v.gaps.val := by
  obtain ⟨-, u1, u2, u3, -⟩ := D.sums u hu
  obtain ⟨-, v1, v2, v3, -⟩ := D.sums v hv
  rw [a] at u1 u2 u3
  rw [b] at v1 v2 v3
  exact ⟨fun e => absurd (u2.2.2.symm.trans (e ▸ v2.2.2)) (by decide), fun e => absurd (u3.2.2.symm.trans (e ▸ v3.2.2)) (by decide),
    fun e => absurd (u1.2.2.2.symm.trans (e ▸ v1.2.2.2)) (by decide)⟩
/-- Step 1 writes the bits of N alone. -/
theorem enterN_at (D : DealerOk P d) (a : Mem) : ∀ u ∈ d.sums.val,
    (enterN a d).values u.nu.val = a.values u.nu.val ∧ (enterN a d).values u.nu_bits.val = bitsOfN a u := by
  have n := @nu_apart P d D
  have t := @two_apart P d D
  unfold enterN
  rcases sums_shape D with e | ⟨u, e⟩ | ⟨u, v, e, a, b⟩ <;> rw [e] at n t ⊢ <;> simp only [List.foldl, List.forall_mem_cons]
  · simp
  · simp [Function.update_of_ne (n (u := u) (v := u) (by simp) (by simp)).1]
  · simp [bitsOfN, nuAt, Function.update_of_ne (n (u := u) (v := u) (by simp) (by simp)).1, Function.update_of_ne (n (u := u) (v := v) (by simp) (by simp)).1,
      Function.update_of_ne (n (u := v) (v := u) (by simp) (by simp)).1, Function.update_of_ne (n (u := v) (v := v) (by simp) (by simp)).1,
      Function.update_of_ne (t (u := u) (v := v) (by simp) (by simp) a b).1]
/-- Step 3 writes the bits of k and the notes alone. -/
theorem enterK_at (D : DealerOk P d) (hq : ∀ u ∈ d.sums.val, u.quotients.val ∉ numberWires P d) (y : Linked) (a : Mem) :
    (∀ w, (∀ u ∈ d.sums.val, w ≠ u.quotients.val) → (enterK P y a d).values w = a.values w) ∧ ∀ u ∈ d.sums.val,
      (enterK P y a d).values u.quotients.val = bitsOfK P y a d u ∧ (enterK P y a d).handed u.gaps.val = noteOf P y a d u := by
  have n := @nu_apart P d D
  have t := @two_apart P d D
  unfold enterK
  rcases sums_shape D with e | ⟨u, e⟩ | ⟨u, v, e, a', b⟩ <;> rw [e] at n t hq ⊢ <;> simp only [List.foldl, List.forall_mem_cons]
  · simp
  · exact ⟨fun w h => Function.update_of_ne h.1 .., by simp⟩
  · obtain ⟨-, t1, t2⟩ := t (u := u) (v := v) (by simp) (by simp) a' b
    have c := sums_congr (P := P) (d := d) (y := y) (u := v) (b := a)
      (a := {a with values := Function.update a.values u.quotients.val (bitsOfK P y a d u)
                    handed := Function.update a.handed u.gaps.val (noteOf P y a d u)})
      (Function.update_of_ne (n (u := v) (v := u) (by simp) (by simp)).2 ..)
      fun w hw => Function.update_of_ne (fun e : w = u.quotients.val => hq u (by simp) (e ▸ hw)) ..
    refine ⟨fun w h => (Function.update_of_ne h.2.1 ..).trans (Function.update_of_ne h.1 ..), ?_⟩
    simp [c.1, c.2, Function.update_of_ne t1, Function.update_of_ne t2]
theorem leaves_congr {y : Linked} {χ} {a b : Mem} (h : ∀ w ∈ leafWires P d, a.values w = b.values w) : leaves P y χ a d = leaves P y χ b d :=
  funext fun i => by
    unfold leaves
    rw [List.map_congr_left fun c hc => by rw [h _ (Link.cell_wire hc)]]
theorem rows_other {y g χ} {a : Mem} {w : ℕ} (h : ∀ d ∈ dealers P, w ∉ [d.left.val, d.right.val, d.claims.val, d.last.val]) :
    (rowsOf P y g χ a).points w = a.points w := by
  unfold rowsOf
  dsimp only
  rw [Joined.foldl_keep fun d hd u => Function.update_of_ne (fun e => h d hd (by simp [e])) _ _, Joined.foldl_keep fun d hd u => ?_]
  have := h d hd
  simp only [List.mem_cons, not_or] at this
  simp only [firstLine, Function.update_of_ne this.1, Function.update_of_ne this.2.1, Function.update_of_ne this.2.2.1]
theorem rows_congr (ha : RowsApart P) (hd : d ∈ dealers P) {y g χ} {a b : Mem} (h : ∀ w ∈ listWire P d :: leafWires P d, a.points w = b.points w)
    (h1 : ∀ u ∈ d.sums.val, replyAt P a u.gaps.val = replyAt P b u.gaps.val) (h2 : replyAt P a d.list.val = replyAt P b d.list.val) :
    ∀ w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val], (rowsOf P y g χ a).points w = (rowsOf P y g χ b).points w := by
  obtain ⟨a1, a2, a3, a4⟩ := Joined.rows_at (y := y) (g := g) (χ := χ) ha hd a
  obtain ⟨b1, b2, b3, b4⟩ := Joined.rows_at (y := y) (g := g) (χ := χ) ha hd b
  have e1 : partOf P a d = partOf P b d := by rw [partOf, partOf, h _ List.mem_cons_self]
  have e2 : stage P g χ a d = stage P g χ b d := by
    rw [stage, stage, e1, h2, claimOf, claimOf, List.map_congr_left fun u hu => by rw [noteAt, h1 u hu]]; rfl
  have e3 : lastPart P y g χ a d = lastPart P y g χ b d := funext fun s => by
    unfold lastPart
    rw [e2]
    dsimp only
    congr 2
    refine List.ext_getElem (by simp) fun n n1 n2 => ?_
    simp only [List.getElem_mapIdx]
    rw [h _ (List.mem_cons_of_mem _ (Link.cell_wire (List.getElem_mem _)))]
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · rw [a1, b1, e1]
  · rw [a2, b2, e1]
  · rw [a3, b3, e2]
  · rw [a4, b4, e3]

/-- The place of the list of a dealer. -/
theorem list_facts (hp : OnFields P) (D : DealerOk P d) : let n := d.depth.val * (d.depth.val + 1)
    IsWire P (listMask P d) .K n ∧ (∃ r i, (node P (listMask P d)).op = .Drawn r i) ∧ IsWire P (listWire P d) .K n ∧
    (node P (listWire P d)).op = .Shown ∧ (step P d.list.val).public.isSome ∧
    ∀ T : Table, T.shown P d.list.val = (T.values (listWire P d)).sub (T.values (listMask P d)) := by
  obtain ⟨lt, kind, ring, count⟩ := D.list
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, ho, -, -, -, -, ok⟩ := hp.stepsF _ lt
  simp only [kind] at ok
  obtain ⟨-, -, -, a, o, u, ea, eo, eu, op, -⟩ := ok
  have e1 : listMask P d = a.val := by rw [listMask, ea]; rfl
  have e2 : listWire P d = o.val := by rw [listWire, eo]; rfl
  rw [e1, e2, ← ring, ← count]
  exact ⟨(hm a ea).1, (hm a ea).2, ho o eo, op, by simp [eu], fun T => by simp only [Table.shown, kind, ea, eo, Option.elim]⟩
theorem note_facts (hp : OnFields P) (D : DealerOk P d) {u : Sums} (hu : u ∈ d.sums.val) : d.owner.val < 32 ∧
    (step P u.gaps.val).senders.val = 2 ^ d.owner.val ∧ (step P u.gaps.val).form = none ∧ (step P u.gaps.val).public.isSome ∧
    d.owner.val ∈ members (preparers P) := by
  obtain ⟨lt, kind, -, -⟩ := (D.sums u hu).2.1
  have ok := (hp.stepsF _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [kind] at ok
  refine ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.2.2.2, ?_⟩
  simp only [members, Finset.mem_filter, Finset.mem_range]
  exact ⟨ok.1, hp.sender_prepares lt (by simp [Sends, ok.2.1])⟩
theorem owner_prepares (hp : OnFields P) (L : LinkOk P) (D : DealerOk P d) : d.owner.val ∈ members (preparers P) :=
  (note_facts hp D (Link.sumsAt_mem (Link.sums_pos L D))).2.2.2.2

/-- The public vector of a place that is neither packed, cut, loose nor of bits. -/
theorem after_public (hP : OnFields P) (pl : Placed P) {y : ℕ → Mem} (h : Through P T aes k done g z x' m reply y) {p : ℕ}
    (hp : p ∈ places P (done + 1)) (pk : (step P p).packed = none) (nc : ∀ c, (step P p).kind ≠ .Cut c) (nl : ¬ IsLoose (step P p))
    (nb : (step P p).ring ≠ .Bit) (hu : (step P p).public.isSome) : replyAt P T.mem p = partSum P z p := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [← getElem!_pos (places P (done + 1)) i hi] at *
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hP.preparers_card)
  have hj := target_of hj
  have lt : ∀ n < (places P (done + 1)).length, (places P (done + 1))[n]! < P.steps.val.length :=
    fun n hn => Relay.place_lt hP (by omega) h.round hn
  obtain ⟨u, c, ea⟩ := h.answer
  obtain ⟨reply', c', e, e1, -, e2, -⟩ := Honest.roundPasses_of padsCancel_holds aes P k (done + 1) g z x' m u h.sending h.round
  have same : reply j = reply' j := by
    rw [ea] at e1
    exact List.map_inj_left.1 (Except.ok.inj (Prod.mk.inj e1).1) j hj
  have op : (x' j).openedAt (reply j) i = some (partSum P z (places P (done + 1))[i]!, .none) := by
    rw [same, (e2 i hi).2 j hj fun c => absurd c nl, (e2 i hi).1 nc, pk]; rfl
  have th : (partSum P z (places P (done + 1))[i]!).There :=
    (Honest.fills_sumOf hP.degree (hP.step_ring (lt i hi)) ((padsCancel_holds aes P k _ g z x' m h.sending h.round).2 i hi pk nc)).there
  obtain ⟨w, r1, r2⟩ := h.sending.round hj h.round
  obtain ⟨s1, s2, -⟩ := h.sending.state j hj
  obtain ⟨-, -, -, parts, -, -, r3⟩ := Party.round_ok (s1 ▸ hP) (by have := h.round; rw [s1]; omega) r1
  have t1 : (x' j).plan = P := by rw [r2, r3]; exact s1
  have t2 : (x' j).done + 1 = done + 1 := by rw [r2, r3]; exact s2
  obtain ⟨cov, ey, all⟩ := h.after j hj
  obtain ⟨l, el, hl⟩ := range_split hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hu
  have ne := fun n hn e => places_ne hP (by omega) h.round hi hn (e : i ≠ n)
  have wb : b.val ∈ shownOf (step P (places P (done + 1))[i]!) := by rw [shownOf, hb]; simp
  have : (y j).publics b.val = partSum P z (places P (done + 1))[i]! := by
    rw [ey, Party.afterReply, t1, t2, List.takeWhile_eq_self_iff.2 fun n hn =>
      Option.isSome_iff_ne_none.2 (all n (List.mem_range.1 hn)), el, List.foldl_append, List.foldl_cons, op, Option.getD_some,
      fold_skip (·.publics b.val) _ l fun n hn _ => shows_publics (apart_steps pl.apart.2 (lt i hi) (lt n (hl n hn).2)
        (ne n (hl n hn).2 (hl n hn).1.ne) wb) _ _, shows_public hb nb]
  rw [replyAt, hb, ← this]
  exact (cov.publics _ (this ▸ th)).symm

/-- The one sender of a note sends what it was handed. -/
theorem note_sum {r} (S : Sending aes P k r g z x' m) (hr : r ≤ rounds P) (D : DealerOk P d) {u : Sums} (hu : u ∈ d.sums.val)
    (hp : u.gaps.val ∈ places P r) : partSum P z u.gaps.val = (z d.owner.val).mem.handed u.gaps.val := by
  obtain ⟨i32, hs, hf, -, mem⟩ := note_facts S.plain D hu
  obtain ⟨lt, hk, -, -⟩ := (D.sums u hu).2.1
  have t := target_of mem
  obtain ⟨-, o2, o3⟩ := Replies.owed S hr t hp (by simp [Sends, hs])
  have one : listed (step P u.gaps.val).senders.val = [d.owner.val] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (listed_nodup _) (List.nodup_singleton _)).2 fun j => ?_)
    rw [mem_listed, hs, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun c => c.2.symm, fun c => ⟨c ▸ i32, c.symm⟩⟩
  obtain ⟨s1, -, -, -, ty⟩ := S.state _ t
  unfold Party.Owed at o2
  rw [s1] at o2
  have th := o2.2 (o3 (Relay.unpacked_of_kind S.plain lt (by rw [hk]; nofun) (by rw [hk]; nofun)))
  simp only [hk] at th
  rw [partSum, one, List.foldl_cons, List.foldl_nil, Party.part]
  simp only [s1, hk]
  exact (ty.handed _ lt (th.2 hf)).has.2.zero_add

/-- prepare at a preparer is form, the step of the link, and changes of what is handed in for the check. -/
theorem prepare_link {a b : Party} (ok : RunOk a.plan) (hP : OnFields a.plan) (pr : a.Prepares) (g : a.prepare = .ok (.ok (), b)) : ∃ u,
    a.form.linkStep = .ok (.ok (), u) ∧ b.link = u.link ∧ b.mem.points = u.mem.points ∧ b.mem.values = u.mem.values ∧
    b.mem.publics = u.mem.publics ∧ ∀ p m, (step a.plan p).ring = tieRing m → b.mem.handed p = u.mem.handed p := by
  simp only [Party.prepare, bind_ite] at g
  split at g
  · cases halts_pure.1 g
  split at g
  · cases halts_pure.1 g
  obtain ⟨⟨e1, u⟩, g1, g⟩ := halts_bind.1 g
  have s := link_stays g1
  split at g
  · rename_i c; cases halts_pure.1 g; exact absurd rfl c
  rename_i c
  obtain rfl : e1 = .ok () := not_not.1 c
  split at g
  · cases halts_pure.1 g
  obtain ⟨w, g2, g⟩ := halts_bind.1 g
  obtain ⟨n, g⟩ := need_bind.1 g
  have wu : w.mem = u.mem ∧ w.link = u.link ∧ w.plan = u.plan := by
    split at g2
    · rcases weigh_parts g2 with ⟨-, e⟩ | ⟨t, i, a, -, -, -, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩
    · rw [← halts_pure.1 g2]; exact ⟨rfl, rfl, rfl⟩
  have wp : w.plan = a.plan := wu.2.2.trans s.1.plan
  rw [if_pos (show a.form.Prepares from pr)] at g1
  rw [← (Prod.mk.inj (halts_pure.1 g)).2]
  refine ⟨u, g1, wu.2.1, by rw [← wu.1], by rw [← wu.1], by rw [← wu.1], fun p m hp => ?_⟩
  rw [← wu.1]
  refine (foldl_handIn (wp ▸ ok) (wp ▸ hP) _ _ fun d hd => (List.of_mem_zip hd).1).1 fun d hd e => ?_
  have := hP.rings_whole (List.mem_map_of_mem (f := (·.ring)) (wp ▸ (List.of_mem_zip hd).1))
  rw [wp, hp] at e
  rw [← e, tieRing] at this
  split at this <;> simp at this

end Refine.SeedEngine.Batch.Proof.LinkRun
