import MoulinProg.SOutcome
/-! The verdict on a reply after the outputs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable {W : Num → Com} {U : Setup} {o : Ops} {P : SP} {rid : Y} {cs : List Common}

theorem word_sameB {a b : Vec} {x : Nat} (h : ∀ n, x ≤ n → n < x + 8 → rd a n = rd b n) : word a x = word b x :=
  le_same fun k hk => by rw [getD_toList, getD_toList]; exact h _ (by omega) (by omega)
/-- hd with another th, and px with another out. -/
theorem Hdr.movedB {R : Par} {i : Place} {ep es mx : Nat} {hd hd' px px' sx : Vec} (h : Hdr R i ep es mx hd px sx)
    (hs : hd'.size = 608 ∧ Bnd hd' 256) (e : ∀ n, n < 544 → rd hd' n = rd hd n) (sp : px'.size = px.size) (bp : Bnd px' 256) :
    Hdr R i ep es mx hd' px' sx := by
  have w : ∀ x, x + 8 ≤ 544 → word hd' x = word hd x := fun x hx => word_sameB fun n _ _ => e n (by omega)
  have l : R.places.length ≤ 510 := by
    have a := h.par; have b1 := h.bnd 7; have b2 := h.bnd 8
    simp only [Par.places, List.length_append]; omega
  refine ⟨⟨h.me, hs.1, hs.2, ?_, h.places.keep (hs.1.trans h.size.symm) fun k _ hk => e k ?_⟩, h.ok, ?_, ?_, bp, h.bsx⟩
  · simp only [e _ (show 1 < 544 by decide), e _ (show 2 < 544 by decide), e _ (show 3 < 544 by decide), e _ (show 4 < 544 by decide),
      e _ (show 5 < 544 by decide), e _ (show 6 < 544 by decide), e _ (show 7 < 544 by decide), e _ (show 8 < 544 by decide),
      e _ (show 10 < 544 by decide)]
    exact h.par
  · rw [List.length_map] at hk; omega
  · rw [w 272 (by decide), sp]; exact h.out
  · rw [w 280 (by decide), w 288 (by decide)]; exact h.eng
theorem Kept.movedB {R : Par} {k : Key} {px px' : Vec} (h : Kept o R k cs px) (hK : R.kind = .batch → R.K ≤ 32) (sp : px'.size = px.size)
    (e : ∀ n, n < 292896 → rd px' n = rd px n) : Kept o R k cs px' :=
  ⟨fun b => have := hK b
    ⟨fun a ha => (e a (by have := nKit_le (K := R.K); unfold Par.T at ha; omega)).trans ((h.1 b).1 a ha), w4_iff.2 ((w4_iff.1 (h.1 b).2).keep sp fun n _ _ => e n (by omega))⟩,
   fun b => ⟨w8_iff.2 ((w8_iff.1 (h.2 b).1).keep sp fun n _ _ => e n (by omega)), w4_iff.2 ((w4_iff.1 (h.2 b).2).keep sp fun n _ _ => e n (by omega))⟩⟩
theorem hold_same {hd hd' : Vec} (e : ∀ n, n < 544 → rd hd' n = rd hd n) : holdAt hd' = holdAt hd ∧ holdLen hd' = holdLen hd := by
  unfold holdAt holdLen
  rw [e 1 (by decide), word_sameB (a := hd') (b := hd) fun n _ _ => e n (by omega)]
  exact ⟨rfl, rfl⟩
theorem holdLen_le (hd : Vec) : holdLen hd ≤ 110592 := by unfold holdLen; split <;> omega
theorem k_leB {R : Par} (ok : R.Ok) (b : R.kind = .batch) : R.K ≤ 32 := by
  have := ok.K_ok b
  omega
theorem Post.movedB {px px' sx kt : Vec} (h : Post o U P rid cs px sx kt) (ok : (U.par P.hd).Ok) (sp : px'.size = px.size)
    (e : ∀ n, n < 292896 → rd px' n = rd px n) : Post o U P rid cs px' sx kt :=
  ⟨h.cs_eq, h.len, h.own, h.sent, h.out, fun b => ⟨(h.kept b).1, (h.kept b).2.imp fun _ a => ⟨a.1, a.2.movedB (k_leB ok) sp e⟩⟩,
   fun a b c => ⟨w8_iff.2 ((w8_iff.1 (h.sum a b c).1).keep sp fun n _ _ => e n (by omega)),
     w4_iff.2 ((w4_iff.1 (h.sum a b c).2).keep sp fun n _ _ => e n (by omega))⟩,
   fun a b c => ⟨w8_iff.2 ((w8_iff.1 (h.seed a b c).1).keep sp fun n _ _ => e n (by omega)), (h.seed a b c).2⟩, h.key⟩

theorem at_subB : ((P.at U).G).Sublist (U.par P.hd).places := by
  show (if P.hd.kind = .reshare then (U.par P.hd).N else (U.par P.hd).S).Sublist _
  split
  · exact List.sublist_append_right ..
  · exact List.sublist_append_left ..
theorem holds_ofB (ok : (U.par P.hd).Ok) (me : P.i ∈ (U.par P.hd).places) (hk : (U.par P.hd).keeps P.i) : P.i ∈ (P.at U).G := by
  show P.i ∈ if P.hd.kind = .reshare then (U.par P.hd).N else (U.par P.hd).S
  have m := List.mem_append.1 me
  split
  · next c => exact m.resolve_left (hk.1.resolve_left fun a => a c)
  · next c =>
    refine Classical.byContradiction fun n => ?_
    have := m.resolve_left n
    rw [ok.N_nil c fun p => hk.2 ⟨p, n⟩] at this
    cases this
theorem listed_ofB (me : P.i ∈ (U.par P.hd).places) (hi : P.i ∈ (P.at U).G) (n : Nat) : P.i ∈ RO.listed U P.hd n := by
  unfold RO.listed
  split
  · next c =>
    have : (P.at U).G = (U.par P.hd).S := if_neg (by rw [c.1]; decide)
    exact this ▸ hi
  · exact me
theorem tnOk_post (n : Nat) : TnOk (postName U P n) := by
  unfold postName
  split <;> (repeat' split) <;> trivial
/-- The senders of tags. -/
def sendersPost (U : Setup) (P : SP) (n : Nat) : List Place := if P.hd.kind = .keygen ∧ n = 22 then [] else (P.at U).G.filter (· ≠ P.i)
theorem bad_eqB (n : Nat) (x : RReply) : ((sendersPost U P n).filter fun j => x.tags j ≠ tag o P P.th (postName U P n) j P.i j
      (if bit (Spreads U P n) = 0 then x.x.com.ents j else x.x.prv.sym j)) = badTags o U P n x := by
  unfold sendersPost badTags
  by_cases c : P.hd.kind = .keygen ∧ n = 22
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c, List.filter_filter]
    refine List.filter_congr fun j _ => ?_
    by_cases e : j = P.i
    · simp [e]
    · by_cases s : Spreads U P n <;> simp [e, postEnts, s]
theorem own_iffB {y : Got} {p : Plan} {px sx kt sec inp ix : Vec} {a b z : Nat} (h : Post o U P rid cs px sx kt) (hy : Located p y inp ix)
    (hx : Has sec z (body (ownOf U P cs.length))) (hab : (a, b) = p.ent P.i)
    (he : p.ent P.i = (if Spreads U P cs.length ∨ (P.hd.kind = .keygen ∧ cs.length = 22) then (0, 0) else postLen U P cs.length)) :
    z + (lenP a + 3 * b) ≤ sec.size ∧ rd ix (8 + P.i.val) + (lenP a + 3 * b) ≤ inp.size ∧
    (slice sec z (lenP a + 3 * b) = slice inp (rd ix (8 + P.i.val)) (lenP a + 3 * b) ↔ OwnOk U P cs.length y.1) := by
  have f := (hy.fits.2.2.2.2.1 P.i).1
  have g := (hy.parts P.i).1.body
  have lg : (body (y.1.x.com.ents P.i)).length = lenP a + 3 * b := by rw [length_body, f.1, f.2, ← hab]
  have g1 := g.1
  by_cases c : Spreads U P cs.length ∨ (P.hd.kind = .keygen ∧ cs.length = 22)
  · rw [he, if_pos c] at hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    have := hx.1
    refine ⟨by simp only [lenP]; omega, by omega, ⟨fun _ => c.elim .inl fun c => .inr (.inl c), fun _ => ?_⟩⟩
    exact slice_zero.trans slice_zero.symm
  · have e : ownOf U P cs.length = P.sent := by unfold ownOf; rw [if_neg fun a => c (.inl a), if_neg fun a => c (.inr a)]
    have w := h.own
    rw [e] at hx w
    rw [if_neg c] at he
    rw [he] at f
    have ls : (body P.sent).length = lenP a + 3 * b := by rw [length_body, w.1, w.2, ← he, ← hab]
    have s1 := hx.slice
    have s2 := g.slice
    have x1 := hx.1
    rw [ls] at s1 x1
    rw [lg] at s2 g1
    refine ⟨x1, g1, ⟨fun q => .inr (.inr (body_inj f w (by rw [← s1, ← s2, q]))), fun q => ?_⟩⟩
    have q := (q.resolve_left fun a => c (.inl a)).resolve_left fun a => c (.inr a)
    rw [← Array.toList_inj, s1, s2, q]
theorem stops_refuseB (j : Option Place) : Stops U (refuse P j) (refuse P j).1 := ⟨rfl, rfl, over_dead rfl⟩
/-- The result by the verdict v. -/
theorem verdict_post {px sx kt : Vec} {p : Plan} {y : Got} {v : Nat} (hr : P.rid = some rid) (h : Post o U P rid cs px sx kt)
    (hi : P.i ∈ (P.at U).G) (hp : stepPlan U P = some p) (hy : p.Fits y) {bad : Nat}
    (hb : bad = (((badTags o U P cs.length y.1).head?).map (·.val)).getD 256)
    (hv : v = if Received o U P y ∧ OwnOk U P cs.length y.1 then
      (if bad < 256 then (if P.hd.kind = .batch then 2 + bad else 0) else bit (Tests U P cs y.1)) else 0) :
    let r := reply o U P y.1 y.2.1 y.2.2
    (2 ≤ v → ∃ j : Place, v = 2 + j.val ∧ Stops U r (.complaint j)) ∧ (v = 0 → Stops U r .quiet ∧ r.2.1 = { P with dead := true }) ∧
    (v = 1 → Tests U P cs y.1 ∧ r = Next o U P rid cs y.1 { y.1.x.com with aux := [y.2.2] } (thOf o P y)) := by
  intro r
  have e : r = _ := reply_post o U hr h hi hp hy
  have no : r = refuse P → v = 0 → (2 ≤ v → ∃ j : Place, v = 2 + j.val ∧ Stops U r (.complaint j)) ∧
      (v = 0 → Stops U r .quiet ∧ r.2.1 = { P with dead := true }) ∧
      (v = 1 → Tests U P cs y.1 ∧ r = Next o U P rid cs y.1 { y.1.x.com with aux := [y.2.2] } (thOf o P y)) := fun a b =>
    ⟨by omega, fun _ => a ▸ ⟨stops_refuseB none, rfl⟩, by omega⟩
  by_cases c1 : Received o U P y
  · replace e := e.trans (if_neg (not_not_intro c1))
    by_cases c2 : OwnOk U P cs.length y.1
    · rw [if_neg (not_not_intro c2)] at e
      rw [if_pos ⟨c1, c2⟩] at hv
      cases q : badTags o U P cs.length y.1 with
      | nil =>
        rw [q] at e hb
        rw [if_neg (by rw [hb]; decide)] at hv
        by_cases c3 : Tests U P cs y.1
        · rw [bit_pos c3] at hv
          exact ⟨by omega, by omega, fun _ => ⟨c3, e.trans (if_pos c3)⟩⟩
        · exact no (e.trans (if_neg c3)) (hv.trans (bit_neg c3))
      | cons j l =>
        rw [q] at e hb
        have hb : bad = j.val := hb
        have e : r = refuse P (some j) := e
        rw [if_pos (by rw [hb]; exact j.isLt)] at hv
        have s : Stops U r (if P.hd.kind = .batch then .complaint j else .quiet) := e ▸ stops_refuseB (some j)
        by_cases c3 : P.hd.kind = .batch
        · rw [if_pos c3] at hv s
          exact ⟨fun _ => ⟨j, by omega, s⟩, by omega, by omega⟩
        · rw [if_neg c3] at hv s
          exact ⟨by omega, fun _ => ⟨s, by rw [e]; rfl⟩, by omega⟩
    · exact no (e.trans (if_pos c2)) (hv.trans (if_neg fun a => c2 a.2))
  · exact no (e.trans (if_pos c1)) (hv.trans (if_neg fun a => c1 a.1))
/-- Only the reply to round 27 writes a stored share. -/
theorem next_fileB {x : RReply} {c : Common} {th : Y} (h1 : ¬ (P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ cs.length = 26)))
    (h2 : P.hd.kind = .keygen → 22 ≤ cs.length ∧ cs.length ≤ 26) :
    (Next o U P rid cs x c th).2.2.isSome ↔ P.hd.kind = .keygen ∧ cs.length = 25 := by
  unfold Next
  dsimp only
  rw [if_neg h1]
  by_cases k : P.hd.kind = .keygen
  · have := h2 k
    rw [if_pos k]
    split
    · exact ⟨nofun, by omega⟩
    split
    · exact ⟨nofun, by omega⟩
    split
    · exact ⟨nofun, by omega⟩
    · refine ⟨fun _ => ⟨k, ?_⟩, fun _ => rfl⟩
      have : cs.length ≠ 26 := fun e => h1 (.inr ⟨k, e⟩)
      omega
  · rw [if_neg k]
    split <;> exact ⟨nofun, fun a => absurd a.1 k⟩
/-- A message of O is a sealed message of the step. -/
theorem seals_ofB {r : Res} {th : Y} {hd ks px sx kt res to : Vec} {x : Nat} (hr : P.round = cs.length + 2 ∧ P.phases = [])
    (hk : (U.par P.hd).keeps P.i ∧ P.t.dead P.i = false ∧ (P.t.tr P.i).length = (U.par P.hd).stop P.i) (hl : ¬ Spec.Leaves U P)
    (hn : P.hd.kind ≠ .reshare) (hf : r.2.2.isSome ↔ P.hd.kind = .keygen ∧ cs.length = 25) (h27 : P.round = 27 → P.hd.kind = .keygen)
    (hkg : P.hd.kind = .keygen → rd hd 1 % 2 ≠ 0)
    (ht : Has hd 544 (bytesOf th)) (hx : x = (64 + 64 * rd to 3) * rd to 2) (h : Sends o U W P rid th r (cs.length + 1) x hd px sx res kt) :
    Seals W U o P rid 3 r hd ks px sx kt res to := by
  obtain ⟨P', m, tags, file, cs', e, al, et, el, said, post, hfile⟩ := h
  have ef : r.2.2 = file := by rw [e]; rfl
  have e1 : P'.ω = P.ω := (congrArg SP.ω al).trans rfl
  have e2 : P'.t = P.t := (congrArg SP.t al).trans rfl
  have e3 : P'.out = P.out := (congrArg SP.out al).trans rfl
  have e4 : P'.hd = P.hd := (congrArg SP.hd al).trans rfl
  have e5 : P'.i = P.i := (congrArg SP.i al).trans rfl
  have e6 : P'.round = P.round := (congrArg SP.round al).trans rfl
  have e7 : P'.phases = P.phases := (congrArg SP.phases al).trans rfl
  have e8 : P'.p = P.p := (congrArg SP.p al).trans rfl
  have lb := Nat.le_trans said.sent.2 (holdLen_le hd)
  have sh0 := said.short
  have sh : (plain (m, tags) []).length ≤ 225000 := by split at sh0 <;> omega
  rw [length_body] at lb
  rw [ef] at hf
  refine ⟨P', (m, tags), [], file, e, by unfold Kin; rw [e1, e2, e3]; exact al, et ▸ ht, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    exact ⟨fun a => .inl (by omega), fun a => a.elim (fun b => ⟨h27 b, by omega⟩) fun b => absurd b.2 hn⟩
  · refine ⟨said.res.1, said.res.2.2.1, ?_, ?_⟩
    · rw [said.res.2.2.2.1]; unfold lenP at lb; omega
    · rw [said.res.2.2.2.2]; omega
  · exact ⟨hx ▸ said.text, by omega, by omega, fun a => by rwa [if_neg (hkg (hf.1 a).1)] at sh0, fun _ => sh⟩
  · rw [if_neg hl, if_pos (.inl rfl), e]
    refine ⟨cs', ⟨post.cs_eq, post.len, post.own, post.sent, post.out, post.kept, post.sum, post.seed, post.key⟩,
      ⟨show P'.round + 1 = _ by omega, fun a => absurd (e4 ▸ a) hn, e7.trans hr.2⟩, ?_, said.sent, fun y hy => ?_⟩
    · show (U.par P'.hd).keeps P'.i ∧ P'.t.dead P'.i = false ∧ (P'.t.tr P'.i).length = (U.par P'.hd).stop P'.i
      rw [e4, e5, e2]; exact hk
    · obtain ⟨a1, a2, a3, a4⟩ := hfile y hy
      have q := hf.1 (by rw [hy]; rfl)
      obtain ⟨k, b1, _, b3⟩ := post.key (.inl ⟨e4 ▸ q.1, by omega⟩)
      rw [a1] at b1
      cases b1
      exact ⟨b3, a2.trans et.symm, show FileOk W P'.p y from e8 ▸ a3, show Has sx _ (fileSec W P'.p y) from e8 ▸ a4⟩
end Threshold.JPf
