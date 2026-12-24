import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.End
/-! # All wires fit, and known values are those of the points -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner.Wires
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch now_eq Good moves mem_moves flows reached_good)
open Refine.SeedEngineFirm.Proof.Bridge (Live live_ends reached_held reached_settled once_of)
open Refine.SeedEngineFirm.Honest (Beside Values Shared OneSetup Slotted Sited Entered IsLast)
open Refine.SeedEngineFirm.Honest.Pair (cutAt)
open Refine.SeedEngineFirm.Honest.Gap (bare)
open Refine.SeedEngineFirm.Honest.Gap (From from_shared to_shares of_shares fills plus_reply set_shared list_facts last_is first_not_last)
open Refine.SeedEngineFirm.Honest.Round (Lens lensK lensQ lensS lensF lensP lensZ placed_ok)
open HonestLocal (Lanes fills_replicate)
variable {aes : Cipher} {T : Table} {b : Seen} {U j w c s d : ℕ} {P : Plan} {ring : Batch.Ring} {k : ℕ → keys.Keys} {rid : Bytes}

theorem add_less (h : Valid P.terms) (hr : Honest.Pair.Placed ring) {u v : Vec} (a : u.Has ring c) (e : v.Has ring c) : u.add (v.sub u) = v := by
  have one {R : Type} [CommRing R] (L : Lens P ring R) : u.add (v.sub u) = v :=
    L.ext (a.add (e.add a.neg)) e fun i _ => by rw [Vec.sub, L.at_add a (e.add a.neg), L.at_add e a.neg, L.at_neg a]; ring
  rcases hr with (rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, p, -⟩) | rfl | ⟨n, rfl, p, -⟩
  exacts [one (lensQ h), one (lensK h (.inl rfl)), one (lensF h), one (lensS h), one (lensP h), one (lensZ h p (.inr rfl)), one (lensK h (.inr rfl)),
    one (lensZ h p (.inl rfl))]
theorem sum_known (F : FirmOk P) (hw : w < P.nodes.val.length) (hl : Local (node P w).op) (hU : ∀ U, (node P w).op ≠ .OfSet U) (kn : Knows P w j)
    {x : ℕ → ℕ → Vec} {u V : ℕ → Vec} (hV : ∀ a ∈ operands (node P w).op, Shared P (node P a).ring (node P a).count.val s U d (x · a) (V a))
    (hp : ∀ p ∈ coefficients (node P w).op, Honest.Gap.Fits P p (u p)) :
    Batch.Shares P .Bit (node P w).count.val s U d (fun j => Batch.linear (node P w) (x j) u) (Batch.linear (node P w) V u) := by
  have N := F.nodes w hw
  have hm := F.toFramed.degree
  have bit {a} (m : a ∈ operands (node P w).op) (f : Feeds P w a) : Batch.Shares P .Bit (node P a).count.val s U d (x · a) (V a) :=
    to_shares (.inl rfl) (F.nodes a (f.1.trans hw)).2.1 (f.2.1 ▸ hV a m)
  have pub {p} (m : p ∈ coefficients (node P w).op) (i : IsShown P p .Bit (node P w).count.val) : (u p).Fills (deg P) 1 .Bit (node P w).count.val :=
    fills (.inl rfl) (i.2.2.1 ▸ (hp p m).1 i.2.1)
  obtain ⟨-, -, -, -, hn⟩ := N
  generalize ho : (node P w).op = op at hn hl hU hV hp bit pub
  cases op <;> simp only [Batch.linear, ho, Local] at hn hl ⊢
  case OfSet U => exact absurd rfl (hU U)
  case Xor a b => exact (hn.2.1.2 ▸ bit (by simp [operands]) hn.2.1.1).add hm (hn.2.2.2 ▸ bit (by simp [operands]) hn.2.2.1)
  case Not a => exact (hn.2.2 ▸ bit (by simp [operands]) hn.2.1).add hm (.const hm (by simpa using fills_replicate _ _ true) ..)
  case And a p => exact HonestLocal.times hm (hn.2.1.2 ▸ bit (by simp [operands]) hn.2.1.1) (pub (by simp [coefficients]) hn.2.2.1)
  case Flip a p => exact (hn.2.1.2 ▸ bit (by simp [operands]) hn.2.1.1).add hm (.const hm (pub (by simp [coefficients]) hn.2.2.1) ..)
  case Sum l one =>
    exact HonestLocal.fold (u := V) hm l.val (fun a m => (hn.2.2 a m).2 ▸ bit (List.mem_map_of_mem m) (hn.2.2 a m).1) (.const hm (fills_replicate ..) ..)
  case Concat l =>
    exact hn.2.1 ▸ Lanes.flat l.val fun a m => (Lanes.of (bit (List.mem_map_of_mem (f := fun a : Wire × Usize × Usize => a.1.val) m) (hn.2.2 a m).1)).run (hn.2.2 a m).2
  case Zero => exact .zero hm (.inl rfl) ..
  case Low a => simp [Knows, hn.2.2.2.2.2] at kn
  case Pick l p => simp [Knows, hn.2.1] at kn
section
variable (F : FirmOk P) (run : P.run = false) {setup seed} (O : OneSetup P.terms setup seed U k) (R : Slotted P)
include F run O
theorem drawn_known (hj : j ∈ members U) (hw : w < P.nodes.val.length) {G i} (e : (node P w).op = .Drawn G i) (kn : Knows P w j) {v : ℕ → Vec}
    (h : ∀ l ∈ members U, From T P l (allDrawn aes P (k l) [rid]) w (v l)) :
    Shared P (node P w).ring (node P w).count.val (node P w).slot.val U P.terms.f.val v ((allDrawn aes P (k j) [rid]).values w) := by
  have n := (F.nodes w hw).2.2.2.2
  rw [e] at n
  have B := batch_of F run
  have zero := (B.draw.2.regions _ (region_eq n.1 ▸ List.getElem_mem n.1 : region P G.val ∈ _)).1
  have own := (B.flow.drawn w hw G i e j (lt_of_member O.1 hj)).1 kn
  obtain ⟨s1, -, s3⟩ := Honest.Round.draws_share aes P setup seed U k rid (fun _ => True) (fun _ => T.mem) F O w hw G i e trivial
  have fr : FirmRing _ (node P w).ring := F.rings.2 _ (node_eq hw ▸ List.getElem_mem hw)
  rw [n.2.2.2.1.resolve_right fun q => by simp [show (node P w).ring = .P from q, FirmRing, PlainRing, ShortRing] at fr,
    show (allDrawn aes P (k j) [rid]).values w = _ from Eq.trans (by simp [allDrawn, drawnOn, e, zero, (O.2 j hj).2.2.1, own]) (s3 j hj own)]
  refine Honest.Whole.shared_more s1 (fun _ => id) le_rfl fun l hl => ?_
  have := (h l hl).cases (firmMirrored_holds P F)
  simp only [e] at this
  simp [this, Honest.Rows.allDrawn_eq e, Honest.Rows.drawnAt, zero, drawnOn, e]
include R
theorem worth_shared (hj : j ∈ members U) {e} (h : Worth T P j (allDrawn aes P (k j) [rid]) w e) : w < P.nodes.val.length → ∀ v : ℕ → Vec,
    (∀ l ∈ members U, From T P l (allDrawn aes P (k l) [rid]) w (v l)) →
      Shared P (node P w).ring (node P w).count.val (node P w).slot.val U P.terms.f.val v e := by
  have M := firmMirrored_holds P F
  have hm := F.toFramed.degree
  have : Nonempty Vec := ⟨.none⟩
  induction h with
  | drawn o kn => exact fun hw v h => drawn_known F run O hj hw o kn h
  | @set w S o kn =>
    intro hw v h
    have I l hl := (h l hl).cases M
    simp only [o] at I
    choose! z hz using I
    obtain ⟨e1, e2⟩ := (hz j hj).1 kn
    have bit := Batch.Proof.Safe.local_bit (F.nodes w hw) (by rw [o]; trivial)
    have := set_shared F.toFramed hw o ((R.sums _ (node_eq hw ▸ List.getElem_mem hw)).2 S o) O.1 (e1 ▸ e2) fun l hl c => ((hz l hl).1 c).1
    have f := fills (P := P) (.inl rfl) (e1 ▸ e2)
    rw [show Vec.k ((List.range (node P w).count.val).map ((T.values w).ks.getD · 0)) = T.values w by
      conv_rhs => rw [HonestLocal.eq_k f]
      have l := (HonestLocal.bits (HonestLocal.eq_k f ▸ f)).1
      exact congrArg _ (List.ext_getElem (by simp [l]) fun i h1 h2 => by simp [h2])] at this
    exact bit ▸ of_shares hm (.inl rfl) (this.congr (fun l hl => (hz l hl).2.symm) rfl)
  | @sum w X lo no kn _ ih =>
    intro hw v h
    have N := F.nodes w hw
    have I l (hl : l ∈ members U) : (∀ p ∈ coefficients (node P w).op, Honest.Gap.Fits P p (T.publics p)) ∧ ∃ Y : ℕ → Vec, (∀ a ∈ operands (node P w).op,
        From T P l (allDrawn aes P (k l) [rid]) a (Y a)) ∧ v l = Batch.linear (node P w) Y T.publics := by
      have := (h l hl).cases M
      split at this
      iterate 3 next e => rw [e] at lo; exact lo.elim
      · next e => exact absurd e (no _)
      · exact this
    choose! Y hY using fun l hl => (I l hl).2
    exact Batch.Proof.Safe.local_bit N lo ▸ of_shares hm (.inl rfl) ((sum_known F hw lo no kn (x := Y) (fun a ha =>
      (R.sums _ (node_eq hw ▸ List.getElem_mem hw)).1 a ha ▸ ih a ha ((Terms.before N a ha).trans hw) _ fun l hl => (hY l hl).1 a ha) (I j hj).1).congr
        (fun l hl => (hY l hl).2.symm) rfl)
  | @input w p a u G i ea eu o ka val pub =>
    intro hw v h
    have mem := node_eq hw ▸ List.getElem_mem hw
    have I l hl := (h l hl).cases M
    simp only [(M.kept w _ ea).2.1] at I
    have one l (hl : l ∈ members U) : Values (node P w).ring (node P w).count.val (T.publics u.val) ∧
        ∃ z, From T P l (allDrawn aes P (k l) [rid]) a z ∧ v l = z.add (T.publics u.val) := by
      obtain ⟨_, c, _, c', q⟩ := I l hl
      cases Option.mem_unique ea c
      cases Option.mem_unique eu c'
      exact q
    choose! z hz using fun l hl => (one l hl).2
    obtain ⟨hp, -, wa, -⟩ := Mirror.kept_place F.toFramed ea
    have slot : (node P a).slot = (node P w).slot := by
      obtain ⟨⟨p', c⟩, e1, e2⟩ := Option.map_eq_some_iff.1 ea
      obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getLast? e1)
      obtain ⟨-, a', ha', e'⟩ := (Honest.Parts.mem_moved F.toFramed fun _ => List.mem_range.1).1 m1
      cases e2
      cases e'
      obtain rfl : a'.2.val = w := of_decide_eq_true m2
      have S := R.masks _ (step_mem hp)
      exact ((mem_moves.1 ha').elim (fun t => S.1 _ t.1 _ t.2) fun t => S.2 _ t.2.2).symm
    have q := drawn_known F run O hj wa.1 o ka fun l hl => (hz l hl).1
    rw [wa.2.1, wa.2.2, slot] at q
    have ring : Honest.Pair.Placed (node P w).ring := by
      rcases F.rings.2 _ mem with (c | c | c | c) | c | ⟨n, p, ⟨c, le⟩ | ⟨c, le⟩⟩
      exacts [.inr (.inl c), .inl (.inl c), .inl (.inr (.inl c)), .inl (.inr (.inr (.inl c))), .inl (.inr (.inr (.inr (.inl c)))),
        absurd c ((M.kept w _ ea).2.2 n), .inl (.inr (.inr (.inr (.inr ⟨n, c, p, by have := F.rings.1; omega⟩))))]
    have := plus_reply F.terms ring (M.kept w _ ea).2.2 (F.nodes w hw).2.1 q (one j hj).1
    rw [pub, add_less F.terms ring ((Honest.Round.Values.told (m := deg P) q.1 (placed_ok ring)).has hm)
      ((Honest.Round.Values.told (m := deg P) val (placed_ok ring)).has hm), ← pub] at this
    exact Honest.Whole.shared_more this (fun _ => id) le_rfl fun l hl => (hz l hl).2.symm
end
variable {e : ℕ → Dying} {E : Desk} {G : ℕ → ℕ → Vec}
theorem many (h : Stand aes b U e E T G) (F : FirmOk b.P) : b.P.terms.f.val < (members U).card := by
  have s : members U ⊆ members (preparers b.P) := by rw [← h.most.1, Fit.members_and]; exact Finset.inter_subset_right
  have := h.most.2
  have := F.parties.2.2.1
  rw [Honest.Most, Finset.card_sdiff_of_subset s] at *
  omega
theorem wiresFit : WiresFit := by
  intro W X aes A al b U e E T G h g
  choose y L using fun j hj => last_of W A al h (j := j) hj
  obtain ⟨setup, seed, O⟩ := h.keys
  obtain ⟨o1, -, -, -, R, -⟩ := h.rules
  intro w hw
  have F := h.plan
  obtain ⟨j0, h0⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt (many h F))
  have run : b.P.run = false := (L j0 h0).same.1 ▸ (L j0 h0).pace.run
  have B := batch_of F run
  have st j (hj : j ∈ members U) : ∀ G ∈ b.P.regions.val, G.stream = .Source ∨ G.stream = .Mask ∨ G.stream = .Blind := by
    have := (h.each j hj).2.2.2.1.streams
    rwa [(h.each j hj).1] at this
  have fr {w} (hw : w < b.P.nodes.val.length) j hj := ((L j hj).from W A al (h.each j hj).2.2.1 R.link.2.1 (st j hj) hw).1
  have own {w} (c : w < b.P.own_wires.val) (o : (node b.P w).op = .Given) : (node b.P w).ring ≠ .K := fun r => ((B.search.plain.2.2 w c).1 o).1 (.inl (.inl r))
  have base w (hw : w < b.P.nodes.val.length) (nk : (node b.P w).op = .Given → (node b.P w).ring ≠ .K) :=
    from_shared F run O (many h F) R (fun w a c => (g w a c).imp fun V q => by
      rwa [Fitted, if_neg fun l => own c (last_is F l).1 (last_is F l).2] at q) w hw nk (T.points · w) (fr hw)
  by_cases nk : (node b.P w).op = .Given → (node b.P w).ring ≠ .K
  · have nl : ¬ IsLast b.P w := fun c => nk (last_is F c).1 (last_is F c).2
    by_cases kn : (node b.P w).op ≠ .Given ∧ ∃ j ∈ members U, Knows b.P w j
    · obtain ⟨o, j, hj, kn⟩ := kn
      exact ⟨T.values w, (if_neg nl).mpr (worth_shared F run O R hj ((L j hj).worth W A al (h.each j hj).2.2.1 R o1 (st j hj) hw o kn) hw _ (fr hw)),
        fun _ _ _ _ => rfl⟩
    · obtain ⟨V, q⟩ := base w hw nk
      exact ⟨V, (if_neg nl).mpr q, fun o j hj c => absurd ⟨o, j, hj, c⟩ kn⟩
  obtain ⟨o, r⟩ := Classical.not_imp.1 nk
  obtain ⟨d, hd, c⟩ := (R.given w (by simp [givens, hw, o])).resolve_left fun c => own c o (not_not.1 r)
  obtain ⟨l, hl⟩ := Honest.Gap.linked hd
  have Lk := link_ok F hl
  have D := Lk.dealers d hd
  have zero := (R.link.2.2 d hd).2
  have wire u (hu : u ∈ listWire b.P d :: leafWires b.P d) : (IsWire b.P u .Bit (node b.P u).count.val ∨ IsWire b.P u .K (node b.P u).count.val) ∧
      ((node b.P u).op = .Given → (node b.P u).ring ≠ .K) := by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨.inr ⟨(list_facts F.toFramed D).2.1.1, (list_facts F.toFramed D).2.1.2.1, rfl⟩, by simp [(list_facts F.toFramed D).2.2.1]⟩
    · have i := (Link.leaf_is Lk D hu).choose_spec
      exact ⟨.inl ⟨i.1, i.2.1, rfl⟩, by simp [i.2.1]⟩
  have : Nonempty Vec := ⟨.none⟩
  choose! V hV using fun u hu => base u ((wire u hu).1.elim (·.1) (·.1)) (wire u hu).2
  have cv u hu i := ((to_shares ((wire u hu).1.imp (·.2.1) (·.2.1)) (F.nodes u ((wire u hu).1.elim (·.1) (·.1))).2.1 (hV u hu)).2.2 i).1
  obtain ⟨a1, a2⟩ := Joined.rowShares (y := Honest.Gap.weighed b.P T b.rid) (g := b.views (l.after.val + 3)) (χ := Honest.Gap.expo b.P T b.rid)
    (x := Honest.pointsOf T) (v := { T.mem with points := V }) R.link.1 (fun _ _ => rfl) hd
    (fun i => zero (listWire b.P d) (by simp) ▸ cv _ List.mem_cons_self i) fun u hu i => cv u (List.mem_cons_of_mem _ hu) i
  have eq j hj := (((L j hj).made W A al (h.each j hj).2.2.1 R hl).2.rows (by omega) d hd w c).symm
  refine ⟨(Batch.rowsOf b.P (Honest.Gap.weighed b.P T b.rid) (b.views (l.after.val + 3)) (Honest.Gap.expo b.P T b.rid) { T.mem with points := V }).points w,
    ?_, fun n => absurd o n⟩
  rcases List.mem_append.1 (show w ∈ [d.left.val, d.right.val, d.claims.val] ++ [d.last.val] from c) with c | c
  · have i : IsWire b.P w .K d.depth.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl
      exacts [D.rows.1.1, D.rows.2.1.1, D.rows.2.2.1.1]
    rw [Fitted, if_neg (first_not_last R.link.1 hd c), i.2.1, i.2.2, zero w (List.mem_append_right _ (List.mem_cons_of_mem _ c))]
    exact of_shares F.toFramed.degree (.inr rfl) ((a1 w c).congr eq rfl)
  · obtain rfl := List.mem_singleton.1 c
    rw [Fitted, if_pos ⟨d, hd, rfl⟩]
    exact fun s _ => (a2 s).congr (fun j hj => by rw [eq j hj]) rfl

end Refine.SeedEngineFirm.Dispute.Owner.Wires
