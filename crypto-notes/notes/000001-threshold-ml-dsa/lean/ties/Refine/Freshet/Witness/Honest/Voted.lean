import Refine.Freshet.Witness.Honest.Steps
import Refine.Freshet.Witness.Honest.Good
import Refine.Freshet.Proof.Holding
import Refine.Freshet.Proof.Card
import Refine.Freshet.Proof.Finalization
import Refine.Freshet.Proof.Notarization
import Refine.Freshet.Proof.Lock
import Refine.Freshet.Proof.Progress.Verify
import Refine.Nilas.Proof.Signs.Outputs
/-! # One view on the prepared holdings, carried to the crate -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (Wide Gives)
variable {X : Ext} {O : Oracles} {g : Group} {u : Inputs} {v : View}

/-- H and the matrix are the standard's, and each challenge that a head gives on the message is quiet. -/
def Calm [Lock] (O : Oracles) (g : Group) (u : Inputs) (v : View) : Prop := Real O g ∧ ∀ head c ch,
  readClaim O g.s (bytes v.M.val) head = .ok c → c.accept.challenge O (runOf O g u).table = .ok ch → (runOf O g u).ended.Quiet O g ch

theorem place_of {T : Table} {M : Bytes} {p : ℕ} (e : T.terms.viewOf M >>= T.terms.place = .ok p) (n : (T.entry p).nonce ≠ noNonce) :
    T.placeOf M = .ok p := by
  obtain ⟨w, e1, e2⟩ := Laying.bind_ok e
  rw [Table.placeOf, e1]
  show (T.terms.place w >>= _) = _
  rw [e2]; exact if_neg n
theorem challenge_real (hH : Refine.Nilas.RealH O.toRange.toOracles) {o : Spec.Opened} {T : Table} {ch : Challenge} {p : ℕ}
    (hp : T.placeOf o.message = .ok p) (h : o.challenge O T = .ok ch) :
    ch.mu = Fips204.real.h (Fips204.real.h (T.terms.keyFor p) 64 ++ Nilas.formatted [] (o.salt ++ o.message)) 64 := by
  unfold Opened.challenge at h
  split_ifs at h
  rw [hp] at h
  cases h
  dsimp only
  rw [Refine.Nilas.Signs.take_real hH _ (by norm_num), Refine.Nilas.Signs.take_real hH _ (by norm_num)]
theorem challenge_place {o : Spec.Opened} {T : Table} {ch : Challenge} {p : ℕ} (hp : T.placeOf o.message = .ok p)
    (h : o.challenge O T = .ok ch) : ch.place = p := by
  unfold Opened.challenge at h
  split_ifs at h
  rw [hp] at h
  cases h; rfl
theorem found_of {α σ : Type} {r : Result (Option α × σ)} {Q : α → Prop} (h : r ⦃ x => ∃ a, x.1 = some a ∧ Q a ⦄) :
    Freshet.Run.found r ⦃ a => Q a ⦄ := by
  refine spec_bind h ?_
  rintro ⟨_, y⟩ ⟨a, rfl, c⟩
  exact (spec_ok _).2 c
variable [Lock]
theorem add_tests {s : Setting} {x y : Tally} {i : ℕ} {w : Bytes} (h : x.add s i w = .ok y) : y.tests = x.tests := by
  unfold Tally.add at h
  split_ifs at h
  obtain ⟨_, -, h⟩ := Laying.bind_ok h
  cases h; rfl
theorem rows_tests {s : Setting} {x y : Spec.Rows} {i : ℕ} {w : Bytes} (h : x.add s i w = .ok y) : y.tally.tests = x.tally.tests := by
  unfold Spec.Rows.add at h
  split_ifs at h
  obtain ⟨_, a, h⟩ := Laying.bind_ok h
  cases h; exact add_tests a
theorem shares_counts {s : Setting} {x y : Spec.Shares} {i : ℕ} {w : Bytes} (h : x.add s i w = .ok y) :
    y.tally.tests = x.tally.tests ∧ y.met = x.met ∧ y.decodings = x.decodings := by
  unfold Spec.Shares.add at h
  split_ifs at h
  split at h
  · cases h
  obtain ⟨_, a, h⟩ := Laying.bind_ok h
  cases h; exact ⟨add_tests a, rfl, rfl⟩
theorem claim_parts {s : Setting} {M head : Bytes} {c : Claim} (h : readClaim O s M head = .ok c) :
    c.accept.message = M ∧ c.accept.salt.length = 48 := by
  unfold readClaim at h
  split_ifs at h
  obtain ⟨_, -, h⟩ := Laying.bind_ok h
  cases h; exact ⟨rfl, List.length_ofFn⟩

theorem voted {s : setting.Setting} (U : Under X O s g.s) (h : (runOf O g u).Deals) (hv : v.Fair g u)
    {given : Prop → Prop → Prop} {A : Prop} (join : ∀ c r : Prop, (c → r) → (A → c) → given c r) (hA : A → Calm O g u v)
    {T : table.Table} {t : ℕ → table.Table} {x : ℕ → holding.Holding} {k : card.Carded}
    (hT : TableGood T ∧ tableOf T = (runOf O g u).table) (ht : ∀ l ∈ u.S, TableGood (t l) ∧ tableOf (t l) = (runOf O g u).table)
    (hx : ∀ l ∈ u.S, HoldingGood (runOf O g u).table (x l) ∧
      load (runOf O g u).table ((runOf O g u).done l).holding = .ok (holdingOf (x l)))
    (hk : CardedGood g.s k ∧ cardedOf k = ⟨(runOf O g u).table.tab, (runOf O g u).terms⟩) :
    @Voted O g u v _ X given s (runOf O g u).ended T t x k := by
  set R := runOf O g u with hR
  obtain ⟨-, -, V, L, -, -, -, -, Tb, -, W⟩ := facts h
  obtain ⟨short, ⟨p, hp, view⟩, nd, sub, len⟩ := hv
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.toFair.sizes
  have big := usize_big
  have ne : u.S ≠ [] := List.ne_nil_of_length_pos (show 0 < R.S.length by omega)
  have w : ∀ l ∈ u.S, (word l).val = l := fun l hl => word_val (by have : l ≤ R.g.s.n := (h.rising.2 l hl).2; omega)
  have hv : p < R.sh.views := hp.trans_le L.supply.1
  have rd := (if_pos hp).mp (Tb.reads p hv)
  have place : R.table.placeOf (bytes v.M.val) = .ok p := place_of view (by rw [rd.1, rd.2.1]; exact rd.2.2)
  obtain ⟨y, y', y'', a, b, r, head, c, z, ch, e1, e2, e3, e4, -, e6, e7, e8⟩ := W _ (bytes v.coins.val) p v.who place nd sub len
  obtain ⟨cm, cs⟩ := claim_parts e4
  have pl : ch.place = p := challenge_place (cm ▸ place) e7
  have ord : nats (vector (v.who.map word)).deref.val = v.who := by
    rw [deref_val, vector_val (by rw [List.length_map, len]; exact s3.trans (by omega)), nats, List.map_map]
    exact (List.map_congr_left fun l hl => w l (sub hl)).trans (List.map_id _)
  have tab : bytes T.tab.val = R.table.tab := congrArg Table.tab hT.2
  have Vo := fun l hl => ((Refine.Freshet.votes O).2.2 (t l) U.wide U.runs (ht l hl).1).2
  have G := gathers O g.s s U
  have N := notarizations O g.s s U
  have S := assembles O g.s s U
  unfold Voted
  dsimp only
  refine each_of ne (fun l hl => step_of (((Vo l hl (x l) fun _ => (ht l hl).2 ▸ (hx l hl).1).2 v.M short).1)
    (by rw [(ht l hl).2, Except.ok.inj ((hx l hl).2.symm.trans (e1 l hl).1)]; exact (e1 l hl).2.1)) (fun _ _ _ _ => trivial) fun a' ha => ?_
  refine val_of (P := fun q => bytes q.1.val = head) (spec_bind (spec_bind (G.2.2.2.1 T.tab v.M short) fun q ⟨q1, q2⟩ =>
    fold_ok (a := votesOf) (I := fun q => RowsGood O g.s q ∧ q.tally.tests.val = 0) (f := fun r l => r.add g.s l (a l)) (z := r)
      (fun l hl q q' hq e => snd_spec (spec_mono (step_of (b := ()) (z := q') ((G.2.2.2.2 q hq.1).1 (word l) (a' l).1.deref)
        (by rw [w l (sub hl), deref_val, (ha l (sub hl)).1, e]; rfl)) fun _ o => ⟨o.2.1, o.2.2, (rows_tests (o.2.1 ▸ e)).trans hq.2⟩))
      ⟨q2, congrArg (·.tally.tests) q1⟩ (by rw [q1, tab]; exact e2)) fun q ⟨q1, q2, q3⟩ =>
    found_of (spec_mono ((G.2.2.2.2 q q2).2 _ (by rw [q3]; norm_num)) fun ⟨o, _⟩ ⟨e, _⟩ => ?_)) fun hd eh => ⟨trivial, ?_⟩
  · rw [q1, ord] at e
    have := (congrArg (Option.map (·.1)) (congrArg Prod.fst e)).trans e3
    rw [Option.map_map] at this
    exact Option.map_eq_some_iff.1 this
  refine val_of (P := fun o => Freshet.openedOf o = c.accept ∧ o.n.val = g.s.n) (spec_bind (value_of (b := c) (N.1 v.M hd.1.deref short).1
    (by rw [deref_val, eh]; exact e4)) fun q ⟨q1, _, q2⟩ => spec_mono (N.2.1 q).1 fun _ c => ⟨q1 ▸ c.1, c.2 ▸ q2⟩)
    fun o ⟨ho, no⟩ => ⟨trivial, ?_⟩
  have so : Short o.message.val := short_of ((congrArg Spec.Opened.message ho).trans cm) (by rw [bytes_length]; exact short)
  refine each_of ne (fun l hl => step_of (((Vo l hl (a' l).2 (ha l hl).2.2).2 v.M short).2 o ((ht l hl).2 ▸ no))
    (by rw [(ht l hl).2, (ha l hl).2.1, ho]; exact (e1 l hl).2.2)) (fun _ _ _ _ => trivial) fun b' hb => ?_
  refine val_of (spec_bind (S.1 T.tab v.M short) fun q ⟨q1, q2⟩ =>
    fold_ok (a := sharesOf) (I := fun q => SharesGood O g.s q ∧ q.tally.tests.val = 0 ∧ q.met.val = 0 ∧ q.decodings.val = 0)
      (f := fun z l => z.add g.s l (b l)) (z := z)
      (fun l hl q q' hq e => snd_spec (spec_mono (step_of (b := ()) (z := q') ((S.2 q hq.1).1 (word l) (b' l).1.deref)
        (by rw [w l (sub hl), deref_val, (hb l (sub hl)).1, e]; rfl)) fun _ o =>
          have n := shares_counts (o.2.1 ▸ e); ⟨o.2.1, o.2.2, n.1.trans hq.2.1, n.2.1.trans hq.2.2.1, n.2.2.trans hq.2.2.2⟩))
      ⟨q2, congrArg (·.tally.tests) q1, congrArg (·.met) q1, congrArg (·.decodings) q1⟩ (by rw [q1, tab]; exact e6))
    fun z' ⟨z1, z2, z3, z4, z5⟩ => ⟨trivial, ?_⟩
  refine val_of (value_of (b := ch) ((N.2.2 o).2 T hT.1 so (hT.2 ▸ no)) (by rw [ho, hT.2]; exact e7)) fun ch' ⟨hc, _⟩ => ⟨trivial, ?_⟩
  rw [hc]
  refine join _ _ (fun ⟨real, quiet⟩ => ?_) fun i => ⟨(hA i).1, (hA i).2 head c ch e4 e7⟩
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (quiet_signs h real e7 quiet)
  have hκ : p / R.table.terms.span < R.sh.keys := Tb.table.2.2.2 ▸ (Dealt.count_ok h.ok Tb.table.2.1.1.2.2.1).2.2.2 p hv
  have made := e8 σ (by
    rw [Ended.response, pl, Ended.nonce, show R.ended.spun O g p = _ from ended_spun V L hp,
      show R.ended.key O g (p / R.ended.table.terms.span) = _ from ended_key V L hκ, fst_sum] at hσ
    exact hσ)
  refine val_of (P := fun f => bytes f.1.val = c.salt ++ σ ∧ f.2.val = []) (found_of (spec_mono ((S.2 z' z2).2 T o v.coins _ hT.1
    (fun _ _ => congrArg Table.s hT.2) so (hT.2 ▸ no) (by rw [z3]; norm_num) (by rw [z4]; norm_num) (by rw [z5]; norm_num)) fun ⟨f, _⟩ ⟨e, _⟩ => ?_))
    fun f ⟨f1, f2⟩ => ⟨f2, ?_⟩
  · rw [z1, hT.2, ho, ord] at e
    obtain ⟨f, rfl, e'⟩ := Option.map_eq_some_iff.1 ((congrArg Prod.fst e).trans made)
    exact ⟨f, rfl, (Prod.mk.inj e').1, List.map_eq_nil_iff.1 (Prod.mk.inj e').2⟩
  obtain ⟨o', e, iff⟩ := spec_imp_exists ((Refine.Freshet.cards O g.s s U).2.1 k v.M f.1.deref hk.1 short)
  have ver := Progress.signed_verifies hσ
  rw [pl, challenge_real real.1 (cm ▸ place) e7, cm] at ver
  rw [e, iff.2 (by
    rw [hk.2, deref_val, f1]
    refine ⟨p, view, by rw [List.length_append, Progress.verified_length ver]; exact congrArg (· + 3309) cs, ?_⟩
    rw [List.take_left' (l₁ := c.salt) cs, List.drop_left' (l₁ := c.salt) cs]
    exact congrArg (some <$> ·) ver)]

end Refine.Freshet.Prepare.Honest
