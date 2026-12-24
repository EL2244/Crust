import Coordinator.FHear
import Coordinator.FGhost
import Coordinator.FClaim
import Coordinator.FMarkA
import Coordinator.JTop
/-! From the claims on the specification to the game. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R : Coordinator} {ask : Lang.Proc}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {o : Ops} {c : Docket × Octets}
  {w : World Store} {G : Nat → Option SP} {k : Key} {Ω : Pt → Big} {E : Env} {pad : Orc.Pad} {σ : Shadow} {t : RWorld K} {b : BK}
  {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {U : Setup}
variable {s : Sheet} {r : List Nat × Stage PartySlots} {y : Pit} {z : Seen}

/-- The claim of position i on position n can be tested at the stored share x of the end l, under the key toward the end l'. -/
def Filed (o : Ops) (W : Num → Com) (fs : List (Id × File)) (c : Docket × Octets) (s : Sheet) (D : PhaseCoord) (i n l l' : Place) (k : Nat)
    (p : Bytes → Claim → Prop) : Prop := ∃ (nm : Y) (x : File), let st := stOf o s D i n k nm (fpOf o (x.pk l') nm i n)
  c.2.nat = bytesOf nm ∧ fileAt fs (c.1.d, l.val) (bytesOf nm) = some x ∧ Said s D i n k ∧ (ClaimOk st ∧ Small st.ty ∧ st.Form) ∧
    (i.val < (W c.1.d).N ∧ n.val < (W c.1.d).N) ∧ p (x.pk l') st
variable (o W fs c s) in
def Tr (D : PhaseCoord) (r : List Nat × Stage PartySlots) : Prop :=
  Filed o W fs c s D (s.at (pi r)) (s.at (pj r)) (s.at (pj r)) (s.at (pi r)) (pk r) (Agrees o)
variable (o W fs c s) in
def Can (D : PhaseCoord) (r : List Nat × Stage PartySlots) (n : Nat) : Prop := let tk := tkOf D (s.at (pi r)) (s.at n) (pk r)
  Filed o W fs c s D (s.at (pi r)) (s.at n) (s.at (pi r)) (s.at n) (pk r) fun x st => IsBytes tk ∧ Ticketed o x st tk ∧ ¬ Agrees o x st
theorem at_count (p : Place → Bool) : (List.range s.S.length).countP (fun n => p (s.at n)) = (s.S.filter p).length := by
  have e : (List.range s.S.length).map s.at = s.S := List.ext_getElem (by simp) fun n a b => by
    simp [Sheet.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]
  rw [← List.countP_eq_length_filter]
  conv => rhs; rw [← e, List.countP_map]
  rfl
theorem led_found (H : Found) (hW : ∀ d, (W d).Fit) (hs : c.1.Has (sheetOf c.1 k)) (es : s = sheetOf c.1 k) (ag : c.1.Agreed W w) {P b l}
    (nd : r.2.good.Nodup) (gd : ∀ n ∈ r.2.good, n < s.S.length ∧ Honest W (c.1.who n))
    (ey : y = List.foldl (Pit.move o U s (c.1.hon W) (r.2.good.map s.at)) (.start s P) l) (tl : r.2.told = y.told) (kp : y.kept = true)
    (ba : Base o U s (c.1.hon W) P b) (ex : Extras o U s (c.1.hon W) P) (ca : Calm o U s (c.1.hon W) P y.D) (hh : Hashes o U s (c.1.hon W) y.D P)
    (fl : ∀ i ∈ s.S, ∀ Q, P i = some Q → ∃ (nm : Y) (x : File), c.2.nat = bytesOf nm ∧ fileAt fs (c.1.d, i.val) (bytesOf nm) = some x ∧
      ∀ j ∈ s.S, j.val < (W c.1.d).N ∧ (j ≠ i → Q.pk j = x.pk j))
    (lo : Looks c r (fun i j k => claim o s y.D (s.at i) (s.at j) k) (Tr W o c fs s y.D r) (Can W o c fs s y.D r) z) : ¬ Lost W c z := by
  have F := H o U s _ (r.2.good.map s.at) P b l ba ex
  have fm := (ey ▸ (form_run (sok_of (es ▸ hs)) l form_start).1 : Form o s y).told
  obtain ⟨f0, f1, f2, -, -, -, -, f3, f4, f5, f6⟩ := has_facts hs
  obtain ⟨t1, t2, t3, -⟩ := has_head hW hs ag.1
  have eI : s.I = c.1.I := by rw [es]; rfl
  rw [← es] at f0 f1 f2 f3 f4 f5 f6 t1 t2 t3
  dsimp only at F
  rw [← ey, ← tl, eI] at F
  obtain ⟨so, F⟩ := F ca hh
  have ln : min c.1.S.length 128 = s.S.length := by rw [f0, List.length_map]; omega
  have lt : ∀ n, s.at n ∈ s.S → n < s.S.length := fun n a => Classical.byContradiction fun v => (f4 n (by omega)).1 a
  have hon : ∀ n, s.at n ∈ s.S → Honest W (c.1.who n) → c.1.hon W (s.at n) := fun n a v => by
    unfold Docket.hon; rw [← (f3 n (lt n a)).1]; exact v
  have can : ∀ n Q nm x, Honest W (c.1.who (pi r)) → P (s.at (pi r)) = some Q → c.2.nat = bytesOf nm →
      fileAt fs (c.1.d, (s.at (pi r)).val) (bytesOf nm) = some x → (∀ j ∈ s.S, j.val < (W c.1.d).N ∧ (j ≠ s.at (pi r) → Q.pk j = x.pk j)) →
      Said s y.D (s.at (pi r)) (s.at n) (pk r) → ¬ Can W o c fs s y.D r n → pk r ∈ [1, 2] ∧ Agrees o (Q.pk (s.at n))
        (stOf o s y.D (s.at (pi r)) (s.at n) (pk r) nm (fpOf o (x.pk (s.at n)) nm (s.at (pi r)) (s.at n))) := fun n Q nm x a q e1 e2 e3 sd no => by
    obtain ⟨s1, -, s3⟩ := so _ _ _ sd nm _ (fp_octs (o := o) (nm := nm) (x.pk (s.at n)) (s.at (pi r)) (s.at n))
    obtain ⟨Q', q', -, u1, u2, u3⟩ := s3 (hon _ sd.1 a)
    cases q.symm.trans q'
    have m := mem_peers.1 sd.2.1
    rw [(e3 _ m.1).2 m.2] at u2 u3 ⊢
    have v := Classical.byContradiction fun v => no ⟨nm, x, e1, e2, sd, s1, ⟨(e3 _ sd.1).1, (e3 _ m.1).1⟩, u1, u2, v⟩
    exact ⟨Classical.byContradiction fun c => u3 c v, v⟩
  have o0 := fp_octs (o := o) (nm := default) [] 0 0
  have nx : (r.2.good.map s.at).Nodup := List.pairwise_map.2 (nd.imp_of_mem fun {a b} p q ne e => ne (by
    rw [← (f3 a (gd a p).1).2.2, e, (f3 b (gd b q).1).2.2]))
  have sub : ∀ i ∈ r.2.good.map s.at, i ∈ s.S ∧ c.1.hon W i := fun i m => by
    obtain ⟨n, p, rfl⟩ := List.mem_map.1 m
    exact ⟨(f3 n (gd n p).1).2.1, hon n (f3 n (gd n p).1).2.1 (gd n p).2⟩
  obtain ⟨few, fin⟩ := F nx kp sub
  unfold Lost
  rw [lo.eqs.1, lo.eqs.2, ← t2]
  rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨-, a3, a4 | ⟨a1, a4, a5, a6⟩⟩)
  · have sd := claim_nil.1 a1
    have m := mem_peers.1 sd.2.1
    obtain ⟨Q, q, -⟩ := (so _ _ _ sd default _ o0).2.1 (hon _ m.1 a2)
    obtain ⟨nm, x, e1, e2, e3⟩ := fl _ m.1 Q q
    obtain ⟨s1, s2, -⟩ := so _ _ _ sd nm _ (fp_octs (o := o) (nm := nm) (x.pk (s.at (pi r))) (s.at (pi r)) (s.at (pj r)))
    obtain ⟨Q', q', -, v⟩ := s2 (hon _ m.1 a2)
    cases q.symm.trans q'
    rw [(e3 _ sd.1).2 (Ne.symm m.2)] at v
    rw [lo.v ⟨nm, x, e1, e2, sd, s1, ⟨(e3 _ sd.1).1, (e3 _ m.1).1⟩, v⟩] at a3
    cases a3
  · obtain ⟨-, b1, b2⟩ := lo.one _ a3
    have sd := claim_nil.1 b1
    obtain ⟨Q, q, -⟩ := (so _ _ _ sd default _ o0).2.2 (hon _ sd.1 a2)
    obtain ⟨nm, x, e1, e2, e3⟩ := fl _ sd.1 Q q
    exact a1 (can _ Q nm x a2 q e1 e2 e3 sd b2).1
  · have m := sub _ (List.mem_map_of_mem a1)
    have f1 : 1 ≤ s.f := t2 ▸ (hW _).1
    cases q : P (s.at (pi r)) with
    | none =>
      have := lo.m (fun _ => false) fun n _ b _ => by
        obtain ⟨_, q', -⟩ := (so _ _ _ (claim_nil.1 b) default _ o0).2.2 m.2
        cases q.symm.trans q'
      rw [List.countP_false] at this
      simp only [Function.const] at this
      omega
    | some Q =>
      obtain ⟨nm, x, e1, e2, e3⟩ := fl _ m.1 Q q
      have v := few _ (List.mem_map_of_mem a1) (pk r) Q nm (fun u => fpOf o (x.pk u) nm (s.at (pi r)) u) q fun _ => fp_octs ..
      rw [← at_count, ← ln] at v
      exact absurd (Nat.le_trans a2 (lo.m _ fun n _ b1 b2 => decide_eq_true ⟨claim_nil.1 b1,
        (can n Q nm x (gd _ a1).2 q e1 e2 e3 (claim_nil.1 b1) b2).2⟩)) (Nat.not_le_of_lt v)
  · rcases fm with v | ⟨N, v, -⟩
    · exact a3 (by rw [tl, v.1]; rfl)
    · exact absurd (report_len s N) (Nat.not_le_of_lt (by rw [← v, ← tl]; exact a4))
  have z1 : ∀ n, n ∈ pz c r ↔ n < s.S.length ∧ r.2.told.getD (4 + n) 0 = 0 ∧ r.2.told.getD (132 + n) 0 = 0 := fun n => by
    simp only [pz, ln, List.mem_filter, List.mem_range, decide_eq_true_iff, Stage.Names, Stage.Late, ne_eq, Classical.not_not]
  have z2 : ∀ n ∈ pz c r, s.at n ∈ clear s r.2.told := fun n m => have v := (z1 n).1 m
    List.mem_filter.2 ⟨(f3 n v.1).2.1, decide_eq_true (by rw [(f3 n v.1).2.2]; exact v.2)⟩
  have z3 : ∀ u ∈ clear s r.2.told, ∃ n ∈ pz c r, s.at n = u := fun u m => have v := List.mem_filter.1 m
    ⟨_, (z1 _).2 ⟨(f5 u v.1).1, of_decide_eq_true v.2⟩, (f5 u v.1).2⟩
  have z4 : ∀ L : List Nat, L.Sublist (pz c r) → ∀ L' : List Place, (∀ n ∈ L, s.at n ∈ L') → L.length ≤ L'.length := fun L a L' e => by
    rw [← List.length_map (f := s.at)]
    exact List.Nodup.length_le_of_subset (List.pairwise_map.2 (((List.nodup_range.sublist List.filter_sublist).sublist a).imp_of_mem
      fun {a' b} p q ne e => ne (by rw [← (f3 a' ((z1 _).1 (a.subset p)).1).2.2, e, (f3 b ((z1 _).1 (a.subset q)).1).2.2])))
      fun u m => let ⟨n, p, v⟩ := List.mem_map.1 m; v ▸ e n p
  obtain ⟨w1, w2, w3⟩ := a4
  have := z4 _ (.refl _) _ z2
  obtain ⟨d1, d2⟩ := fin (by rw [List.length_map]; exact a1) a3 ⟨by rw [t3]; rw [f0, List.length_map] at w2; omega, t1 ▸ Nat.le_trans w3
    (z4 _ List.filter_sublist _ fun n m => have v := List.mem_filter.1 m; List.mem_filter.2 ⟨z2 n v.1, decide_eq_true
      ((f6 _).1 ((f3 n ((z1 n).1 v.1).1).1 ▸ of_decide_eq_true v.2))⟩)⟩ fun i m u hu sd => by
    obtain ⟨a, p, rfl⟩ := List.mem_map.1 m
    obtain ⟨n, q, rfl⟩ := z3 u hu
    exact claim_nil.2 sd (lo.t a5 a p n q)
  obtain ⟨b1, b2, b3, b4, b5⟩ := a6.resolve_left d1
  rcases d2 _ (z2 _ b2) b1 (by rw [(f3 _ ((z1 _).1 b2).1).2.2]; exact Classical.not_not.1 b3) with ⟨k, hk, u, hu, sd⟩ | ⟨k, hk, sd⟩
  · obtain ⟨n, q, rfl⟩ := z3 u hu
    exact claim_nil.2 sd (lo.a b4 k hk n q)
  · have := b5 _ (lo.e k hk fun n m => claim_nil.2 (sd _ (List.mem_map_of_mem m)))
    omega
noncomputable def reduceD : (Entry → Lang.Proc) → (Setup → E2E.Head → Nat → Nat → Prop) → (Num → Com) → Prog (Cmd XQ) Threshold.Ans (Docket × Octets) →
    (n k r g : Nat) → KemAdv := reduceG (β := List Nat) (fun _ _ a => .ret (numbers a.1.1.hs a.2)) fun U => orUnkeyed U (fun _ _ t => ¬ RReady U t) id
theorem found_core (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hF : Firsts Rep') (H : Found) (hE : envLaw.Supp E)
    (hp : Orc.goodPads.Supp pad) (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w σ t b gs fs u) (c : Docket × Octets) (B) :
    Always (oracleOf Ω E pad) (fun x => (x.x.1 ≠ [] → pj x.r < min c.1.S.length 128 ∧ ∃ o s D z i n k, Rep' o (some (s, D)) z ∧ x.x.1 = claim o s D i n k) ∧
      (bad W c w x = true → ¬ w.NoGood W ∧ (¬ Coll b.1.ro ∧ RReady (setup W hW) t ∧ Keyed W (setup W hW) (opsOf Ω E) w gs fs (c.1.hs.take 128) →
        Clash Ω (asks Ω (ghostD Rep' c.1 w x.r.2.phaseCoord))))) ((c.1.play code R W w B).bind (look code ask W c w)) := by
  obtain ⟨G, g1, g2, g3⟩ := played hR hL hS hE hp h c.1 fun _ _ _ => True
  have hO := tied Ω hE hp
  refine Always.bind (((g3 B).and (good_low B)).mono fun r ⟨q, lw⟩ => ?_)
  rcases q with q | ⟨k, l, hs, nd, gd, lk, pr⟩
  · refine (look_always (Tr := False) (Can := fun _ => False) hS hO q.2.2.1 lw rfl nofun nofun).mono fun y lo =>
      ⟨fun e => absurd (congrArg Prod.fst lo.eqs.2) e, fun z => False.elim ?_⟩
    rcases of_decide_eq_true z with z | z | ⟨-, ag, -, z⟩
    · rw [lo.eqs.2, q.1] at z; cases z
    · exact z (by rw [← lo.twice, lo.eqs.1, lo.eqs.2])
    unfold Lost at z
    rw [lo.eqs.1, lo.eqs.2] at z
    rcases z with z | z | z | z
    · exact z.1 rfl
    · exact (lo.one _ z.2.2).2.1 rfl
    · have := lo.m (fun _ => false) fun _ _ e => absurd rfl e
      have := (hW c.1.d).1
      simp only [List.countP_false, Function.const] at *
      omega
    · exact let ⟨n, m, y⟩ := z.1; y ((q.2.2.2 ag).1 n m)
  obtain ⟨f0, f1, -, -, -, -, -, f3, f4, -⟩ := has_facts hs
  have wh : ∀ n, (sheetOf c.1 k).at n ∈ (sheetOf c.1 k).S → (c.1.who n).2 = ((sheetOf c.1 k).at n).val := fun n a =>
    (f3 n (Classical.byContradiction fun v => (f4 n (by omega)).1 a)).1
  generalize ey : List.foldl _ _ l = p at lk pr
  refine (look_always hS hO lk.phaseCoord lw rfl (Tr := Tr W (opsOf Ω E) c fs (sheetOf c.1 k) p.D r)
    (Can := Can W (opsOf Ω E) c fs (sheetOf c.1 k) p.D r) ?_ ?_).mono fun y lo => ⟨fun e => ?_, fun z => ?_⟩
  · rintro ⟨nm, x, e1, e2, sd, s1, lt, a⟩
    obtain ⟨⟨c1, c2, c3, c4⟩, -, c6, -⟩ := claim_eq (o := opsOf Ω E) sd nm (fp_octs ..).1
    have m := mem_peers.1 sd.2.1
    have := sender_true hR hE hp h e1 s1 c1 (by rw [c2, c3]; exact ⟨lt.1, lt.2, m.2⟩) (c3.symm ▸ e2) (by rw [c2, c3, c4])
      (by rw [c2, c3, c4]; exact c6) (c2.symm ▸ a)
    rw [c2, c3] at this
    rw [wh _ sd.1, wh _ m.1]
    exact this
  · rintro n ⟨nm, x, e1, e2, sd, s1, lt, a1, a2, a3⟩
    obtain ⟨⟨c1, c2, c3, c4⟩, c5, -, c7⟩ := claim_eq (o := opsOf Ω E) sd nm (fp_octs ..).1
    have m := mem_peers.1 sd.2.1
    have := owner_can hR hE hp h e1 s1 c1 (by rw [c2, c3]; exact ⟨lt.1, lt.2, m.2⟩) (c2.symm ▸ e2) (by rw [c2, c3, c4])
      (by rw [c2, c3, c4]; exact c5) ⟨a1, c7⟩ (c3.symm ▸ a2) (c3.symm ▸ a3)
    rw [c2, c3] at this
    rw [wh _ sd.1, wh _ m.1]
    exact this
  · rw [lo.eqs.2] at e ⊢
    rw [lo.eqs.1, f0, List.length_map, Nat.min_eq_left f1]
    exact ⟨Classical.byContradiction fun v => (f4 _ (by omega)).1 (mem_peers.1 (claim_nil.1 e).2.1).1, _, _, _, _, _, _, _, lk.phaseCoord, rfl⟩
  rcases of_decide_eq_true z with z | z | ⟨nb, ag, nm, z⟩
  · rw [lo.eqs.2, lk.same.2.2.2.2] at z; cases z
  · exact absurd (by rw [← lo.twice, lo.eqs.1, lo.eqs.2]) z
  refine ⟨nb, fun ⟨n, rr, ky⟩ => Classical.byContradiction fun nc => ?_⟩
  rw [lo.eqs.1] at nc
  obtain ⟨ca, x, ba, -⟩ := pr ag ⟨n, with_ready rr, ghostD_sub nc⟩
  exact led_found H hW hs rfl ag nd gd ey.symm lk.same.1 lk.same.2.2.2.1 ba (extras_from hL hs ag hO g1 _) ca
    (hashes_from hL hs ag hF g1 nc lk.phaseCoord _) (fun i hi Q a => files_from hL hs ag h g1 g2 nm ky hi a) lo z
theorem scheme_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hF : Firsts Rep') (H : Found) :
    Scheme Rep (fun _ _ a => .ret (numbers a.1.1.hs a.2)) (fun U => orUnkeyed U (fun _ _ t => ¬ RReady U t) id) 2 (unfound code R ask)
      (fun W c w B => (c.1.play code R W w B).bind (look code ask W c w)) bad fun _ c w x => ghostD Rep' c.1 w x.r.2.phaseCoord := by
  refine ⟨fun _ _ _ => unfound_eq, fun W c w B q n _ h1 h2 => core_cost hR hS h1 h2,
      fun _ _ _ _ _ => ghostD_budget, fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩, ⟨by decide, fun U => SR.keys_mild U _ _⟩,
      fun W U cap np nk cm sm A _ _ _ _ => Rat.le_trans (filed_ref codec U cap np nk cm sm _ _) (cons_ge ..),
      fun W hW E pad Ω L hE hp c w σ t b gs fs u h => ?_⟩
  obtain ⟨v, b', k1, k2, k3⟩ := keys_gives (L := L) h (.refl b) h.good (fun _ (_ : List Nat) t => ¬ RReady (setup W hW) t) (l := id) (hs := c.1.hs) rfl
  refine ⟨_, t, b, v, b', rfl, .refl b, k1, id, fun B => (found_core hR hL hS hF H hE hp h c B).mono fun x q z => ?_⟩
  obtain ⟨nb, q⟩ := q.2 z
  refine Classical.byContradiction fun n => ?_
  obtain ⟨rr, ky⟩ := (k3.resolve_left fun e => n (.inr (.inr ⟨nb, .inl e⟩))).resolve_left fun e => n (.inr (.inr ⟨nb, .inr e⟩))
  exact n (.inl (q ⟨fun e => n (.inr (.inr ⟨nb, .inr (coll_ext e k2)⟩)), Classical.not_not.1 rr, ky⟩))
theorem finds_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hF : Firsts Rep') (H : Found) :
    Finds code R ask (reduceD code room) := bounded_by hR (scheme_of hR hL hS hF H)
end Threshold.Moulin.Out.F
