import Model.AR.LocalB
import Model.AR.LocalC
import Model.AR.BxA
import Model.PA.Open2
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {P Q : RProc K} {w : Wt}

theorem rloads_some {p : Party} {hd : Head} {nm : Option Y} : (rloads s p hd nm).isSome ↔
    p.1 = hd.desc ∧ p.2 ∈ hd.S ∧ ∃ d ∈ s.disk p, some d.name = nm ∧ hd.kh = some d.key := by
  unfold rloads
  split
  · rename_i h; rw [List.find?_isSome]; simp [h.1, h.2]
  · rename_i h; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact fun a => h ⟨a.1, a.2.1⟩
theorem RAdmit_grow {U : Setup} {p : Party} {hd : Head} {nm : Option Y} (e : Ext s s') (h : RAdmit U s p hd nm) : RAdmit U s' p hd nm := by
  have l : (rloads s p hd nm).isSome → (rloads s' p hd nm).isSome := fun a => by
    obtain ⟨a, b, d, d1, d2⟩ := rloads_some.1 a; exact rloads_some.2 ⟨a, b, d, e.disk _ _ d1, d2⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  cases k : hd.kind <;> rw [k] at h4 <;> dsimp only at h4 ⊢
  · exact h4
  · exact ⟨l h4.1, h4.2⟩
  · exact ⟨h4.1, h4.2.1, h4.2.2.imp l fun ⟨a, p', d, d1, d2⟩ => ⟨a, p', d, e.disk _ _ d1, d2⟩⟩
theorem twStatic_grow (h : Static c s x P) (e : Ext s s') (g : Grow x y) : Static c s' y P where
  ok := h.ok
  place := h.place
  hon := h.hon
  party := h.party
  slot := h.slot
  idx := h.idx
  admit := RAdmit_grow e h.admit
  kh := fun k => let ⟨a, p, d, d1, d2⟩ := h.kh k; ⟨a, p, d, e.disk _ _ d1, d2⟩
  load := by
    have := h.load
    split
    · rename_i o; rw [if_pos o] at this
      obtain ⟨d, d1, d2⟩ := this; exact ⟨d, e.disk _ _ d1, d2⟩
    · rename_i o; rwa [if_neg o] at this
  pk_lt := fun j a b => g.lt (h.pk_lt j a b)
  cts_places := h.cts_places
  draw := by
    obtain ⟨per, sd, k, z, a1, a3, a4, a5, a6, a7⟩ := h.draw
    refine ⟨per, sd, k, z, g.keys _ _ a1, g.lt a3, (g.name a3).trans a4, g.priv _ _ a5, a6, fun u hu => ?_⟩
    obtain ⟨b1, tg, b2, b3, b4⟩ := a7 u hu
    exact ⟨g.lt b1, tg, by rw [g.name b1, g.name a3]; exact g.encs _ _ b2, by rw [g.name b1]; exact g.lg.keep _ _ b3,
      b4.imp_right fun ⟨o, ek, c1, c2⟩ => ⟨o, ek, e.eks _ _ c1, c2⟩⟩
  noload := h.noload
theorem Static.cts_lt (h : Static c s x P) : ∀ e ∈ P.cts, e.2.2 < x.1.names.length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, a7⟩ := h.draw; exact fun e he => (a7 e he).1
theorem Static.sv_lt (h : Static c s x P) : P.sv < x.1.names.length := by
  obtain ⟨_, _, _, _, _, a, _⟩ := h.draw; exact a
theorem Static.congr (h : Static c s x P) (e : Q.p = P.p ∧ Q.hd = P.hd ∧ Q.name = P.name ∧ Q.i = P.i ∧ Q.nonce = P.nonce ∧
    Q.cts = P.cts ∧ Q.sv = P.sv ∧ Q.share = P.share ∧ Q.old = P.old) (hp : ∀ j, j ∉ keyPlaces (c.U.par P.hd) P.i → Q.pk j = P.pk j) :
    Static c s x Q := by
  obtain ⟨p, hd, nm, i, n, cts, sv, sh, od, pk⟩ := P; obtain ⟨p', hd', nm', i', n', cts', sv', sh', od', pk'⟩ := Q
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  refine ⟨h.ok, h.place, h.hon, h.party, h.slot, h.idx, h.admit, h.kh, ?_, fun j a b => ?_, h.cts_places, h.draw, h.noload⟩
  · refine twIte.2 ⟨fun o => ?_, fun o => (twIte.1 h.load).2 o⟩
    obtain ⟨d, d1, d2, d3, d4, d6, d5⟩ := (twIte.1 h.load).1 o
    exact ⟨d, d1, d2, d3, d4, d6, fun j a => (hp j a).trans (d5 j a)⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (hp j b)) (h.pk_lt j a b)
theorem SealedAt.grow {th G sk} (h : SealedAt x P th w G sk) (hp : ∀ j ∈ G, P.pk j < x.1.names.length) (g : Grow x y) :
    SealedAt y P th w G sk := by
  obtain ⟨r, r1, r2, r3⟩ := h.name
  refine ⟨g.lt h.lt, ⟨r, r1, fun e he => ?_, (g.name h.lt).trans r3⟩, fun j hj => ?_⟩
  · rw [g.name (hp _ (List.of_mem_zip he).1)]; exact (r2 e he).grow g
  · rw [g.name (hp j hj)]; exact twSome (fun _ => g.val) (h.sent j hj)
theorem last_kg {R : Par} (h : R.kind = .keygen) : lastRound R = 27 := by unfold lastRound; rw [h]
theorem last_ba {R : Par} (h : R.kind = .batch) : lastRound R = R.k + 10 := by unfold lastRound; rw [h]
theorem last_rs {R : Par} (h : R.kind = .reshare) : lastRound R = 6 := by unfold lastRound; rw [h]
theorem last_mid (R : Par) : 6 ≤ lastRound R ∧ lastRound R ≤ 27 := by
  cases h : R.kind
  · rw [last_kg h]; omega
  · rw [last_ba h]; have := k_batchL h; omega
  · rw [last_rs h]; omega
theorem listed_sub {U : Setup} {hd : Head} {r : Nat} {j : Id} (h : j ∈ listed U hd r) : j ∈ (U.par hd).places := by
  unfold listed at h; split at h
  · exact List.mem_append_left _ h
  · exact h
theorem listed_eq {U : Setup} {hd : Head} {r : Nat} (h : ¬ (hd.kind = .batch ∧ (U.par hd).k + 8 < r)) : listed U hd r = (U.par hd).places :=
  if_neg h
theorem listed_S {U : Setup} {hd : Head} {r : Nat} (k : hd.kind = .batch) (h : (U.par hd).k + 8 < r) : listed U hd r = (U.par hd).S :=
  if_pos ⟨k, h⟩
theorem S_listed {U : Setup} {hd : Head} {r : Nat} {j : Id} (h : j ∈ (U.par hd).S) : j ∈ listed U hd r := by
  unfold listed; split
  · exact h
  · exact List.mem_append_left _ h
theorem listed_anti {U : Setup} {hd : Head} {r r' : Nat} {j : Id} (l : r ≤ r') (h : j ∈ listed U hd r') : j ∈ listed U hd r := by
  by_cases q : hd.kind = .batch ∧ (U.par hd).k + 8 < r
  · rw [listed_S q.1 (by omega)] at h; exact S_listed h
  · rw [listed_eq q]; exact listed_sub h
theorem peers_others {U : Setup} {r : Nat} {j : Id} (h : j ∈ peers U P.hd P.i r) : j ∈ others U P := by
  unfold peers at h
  refine List.mem_filter.2 ⟨?_, (List.mem_filter.1 h).2⟩
  have := (List.mem_filter.1 h).1
  split at this
  · exact List.mem_append_right _ this
  · exact listed_sub this
theorem peers_eq {U : Setup} {r : Nat} (h : ¬ (P.hd.kind = .reshare ∧ r = 7)) (h' : ¬ (P.hd.kind = .batch ∧ (U.par P.hd).k + 8 < r)) :
    peers U P.hd P.i r = others U P := by
  unfold peers others; rw [if_neg h, listed_eq h']
theorem peers_listed {U : Setup} {hd : Head} {r : Nat} {i j : Id} (h : ¬ (hd.kind = .reshare ∧ r = 7)) :
    j ∈ peers U hd i r ↔ j ∈ listed U hd r ∧ j ≠ i := by
  unfold peers; rw [if_neg h]; simp
theorem peers_S {U : Setup} {hd : Head} {r : Nat} {i j : Id} (h : ¬ (hd.kind = .reshare ∧ r = 7)) (hj : j ∈ (U.par hd).S) (ne : j ≠ i) :
    j ∈ peers U hd i r := (peers_listed h).2 ⟨S_listed hj, ne⟩
theorem bearers_hon {U : Setup} {hd : Head} {i : Id} (_ : (U.par hd).Ok) (h : i ∈ bearers U hd) : i ∈ (U.par hd).hon (U.par hd).places := by
  unfold bearers whole at h; split at h
  · exact List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩
  · exact h
theorem bearers_listed {U : Setup} {hd : Head} {i : Id} (_ : (U.par hd).Ok) (r : Nat) (h : i ∈ bearers U hd) :
    i ∈ (U.par hd).hon (listed U hd r) := by
  unfold bearers whole at h; split at h
  · exact List.mem_filter.2 ⟨S_listed (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩
  · rename_i k; rw [listed_eq fun q => k q.1]; exact h
theorem Static.supports (h : Static c s x P) : Supports c.U P.hd (whole c.U P.hd) := by
  unfold Supports whole; split
  · rename_i k
    have a := h.admit.2.2.1.2.2 k; have b := c.U.fit2 P.hd.desc
    have e : (c.U.par P.hd).S.length = P.hd.W.length := List.length_map _
    refine ⟨h.ok.S_sorted.imp fun q e => by subst e; exact Nat.lt_irrefl _ q, fun _ q => q, ?_⟩
    unfold Cmt.gap Cmt.need; omega
  · rfl
theorem twSealed_grow (h : Sealed c.U x P) (hp : ∀ j ∈ others c.U P, P.pk j < x.1.names.length) (g : Grow x y) : Sealed c.U y P :=
  SealedAt.grow h (fun j hj => hp j (peers_others hj)) g
theorem partners_others {U : Setup} {j : Id} (h : j ∈ partners (U.par P.hd) P.i) : j ∈ others U P := by
  refine List.mem_filter.2 ⟨?_, by simpa using partner_neL h⟩
  unfold partners at h
  split at h
  · exact (List.mem_filter.1 h).1
  · exact D_placesL _ (List.mem_filter.1 h).1
theorem KeysUp.pk_lt {ns cts rc rid th pk rk} (h : KeysUp c x P ns cts rc rid th pk rk) (st : Static c s x P) :
    ∀ j ∈ others c.U P, pk j < x.1.names.length := fun j hj => by
  by_cases k : j ∈ keyPlaces (c.U.par P.hd) P.i
  · rw [← st.cts_places] at k
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 k
    obtain ⟨_, _, a⟩ := h.new; exact (a e he).1
  · rw [h.old j k]; exact st.pk_lt j hj k
theorem twPairM {a b n : KN K} {i j cx l r} (h : PairM x a b i j cx l r n) (g : Grow x y) : PairM y a b i j cx l r n :=
  let ⟨k, m, p, q, e, o⟩ := h
  ⟨k, m, g.lg.memo _ _ p, g.lt q, (g.name q).trans e, o.imp (·.grow g) fun t => ⟨t.1.grow g, t.2.1.grow g, t.2.2.1.grow g, t.2.2.2⟩⟩
theorem KeysUp.grow {ns cts rc rid th pk rk} (h : KeysUp c x P ns cts rc rid th pk rk) (st : Static c s x P) (g : Grow x y) :
    KeysUp c y P ns cts rc rid th pk rk := by
  refine ⟨fun j a => g.seen _ (h.seen j a), h.hrid.grow g, ?_, h.len, h.own, h.hth.grow g, ?_, h.old, h.rk_places, fun e he => ?_⟩
  · obtain ⟨z, a, b⟩ := h.rcpt; exact ⟨z, g.ro _ _ a, b⟩
  · obtain ⟨tk, a, b⟩ := h.new
    refine ⟨tk, a.grow g, fun e he => ?_⟩
    obtain ⟨b1, n, b2, b3⟩ := b e he
    exact ⟨g.lt b1, n, g.dec _ _ _ b2, by rw [g.name b1, g.name (st.cts_lt e he)]; exact twPairM b3 g⟩
  · obtain ⟨a, b⟩ := h.rks e he
    have : e.1 ∈ partners (c.U.par P.hd) P.i := h.rk_places ▸ List.mem_map_of_mem he
    exact ⟨g.lt a, by rw [g.name a, g.name (h.pk_lt st _ (partners_others this))]; exact b.grow g⟩
theorem fcalls_lt {R : Par} {i : Id} {pk : Id → Nat} {rk : List (Id × Nat)} {n : Nat} (h1 : ∀ e ∈ rk, e.2 < n)
    (h2 : ∀ j ∈ R.S, j ≠ i → pk j < n) : ∀ e ∈ fcalls R i pk rk, e.1 < n := fun e he => by
  unfold fcalls at he
  rcases List.mem_append.1 he with a | a
  · obtain ⟨u, hu, a⟩ := List.mem_flatMap.1 a
    rcases List.mem_append.1 a with a | a
    · obtain ⟨l, _, a⟩ := List.mem_flatMap.1 a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl <;> exact h1 u hu
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 a; exact h1 u hu
  · split at a
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
      exact h2 j (List.mem_filter.1 hj).1 (by simpa using (List.mem_filter.1 hj).2)
    · cases a
theorem S_others {U : Setup} {j : Id} (h : j ∈ (U.par P.hd).S) (ne : j ≠ P.i) : j ∈ others U P :=
  List.mem_filter.2 ⟨List.mem_append_left _ h, by simpa using ne⟩
theorem Fetched.grow {rid calls kn} (h : Fetched x.1 rid calls kn) (hl : ∀ e ∈ calls, e.1 < x.1.names.length) (g : Grow x y) :
    Fetched y.1 rid calls kn := by
  obtain ⟨bp, bq, a1, a2, a3, a4, a5⟩ := h
  refine ⟨bp, bq, a1, a2, a3, fun e he => ?_, fun e he => ?_⟩ <;> rw [g.name (hl _ (List.of_mem_zip he).1)]
  · exact (g.ans _ _ _ (a4 e he)).1
  · exact (g.ans _ _ _ (a5 e he)).1
theorem Seeds.lt {th l} (h : Seeds c x P th l) : ∀ a ∈ l, a < x.1.names.length := fun a ha =>
  let ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha; (h.2 n a hn).1
theorem Seeds.grow {th l} (h : Seeds c x P th l) (hv : P.sv < x.1.names.length) (g : Grow x y) : Seeds c y P th l :=
  ⟨h.1, fun n a e => let ⟨u, v⟩ := h.2 n a e; ⟨g.lt u, by rw [g.name u, g.name hv]; exact v⟩⟩
theorem Dithers.grow {rid salt ω} (h : Dithers x.1 P rid salt ω) (hs : ∀ a ∈ P.seeds, a < x.1.names.length) (g : Grow x y) :
    Dithers y.1 P rid salt ω :=
  let ⟨bs, a1, a2, a3⟩ := h
  ⟨bs, a1, a2, fun a d z e e' => by rw [g.name (hs d (List.mem_of_getElem? e))]; exact g.priv _ _ (a3 a d z e e')⟩
theorem Drawn.grow {rid th r wd sd ω} (h : Drawn x.1 P rid th r wd sd ω) (hv : P.sv < x.1.names.length)
    (hs : ∀ a ∈ P.seeds, a < x.1.names.length) (g : Grow x y) : Drawn y.1 P rid th r wd sd ω := by
  unfold Drawn at h ⊢
  split
  · rename_i o; rw [if_pos o] at h
    obtain ⟨d, z, a1, a2, a3, a4, a5⟩ := h
    exact ⟨d, z, a1, g.lt a2, by rw [g.name a2, g.name hv]; exact a3, by rw [g.name a2]; exact g.priv _ _ a4, a5⟩
  · rename_i o; rw [if_neg o] at h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    cases wd with
    | salt b =>
      dsimp only at h2 ⊢
      split
      · rename_i k; rw [if_pos k] at h2; exact h2.grow hs g
      · rename_i k; rwa [if_neg k] at h2
    | _ => exact h2
theorem TagsOf.grow {th tl v tg} (h : TagsOf c.U x.1 P th tl v tg) (hl : ∀ e ∈ tl, P.pk e.2 < x.1.names.length) (g : Grow x y) :
    TagsOf c.U y.1 P th tl v tg := ⟨h.1, fun e he => by
  obtain ⟨z, a, b⟩ := h.2 e he
  exact ⟨z, by rw [g.name (hl _ (List.of_mem_zip he).1)]; exact g.val a, b⟩⟩
theorem Checked.grow {th nm snd e ok} (h : Checked x.1 P th nm snd e ok) (hl : ∀ j ∈ snd, j ≠ P.i → P.pk j < x.1.names.length)
    (g : Grow x y) : Checked y.1 P th nm snd e ok := ⟨h.1, fun j a b => by
  rw [g.name (hl j a b)]; exact fun v => twSome (fun _ => g.priv _ _) (h.2 j a b v)⟩
theorem Got.grow {r sum rc th} (h : Got c x P r sum rc th) (hp : ∀ j ∈ others c.U P, P.pk j < x.1.names.length) (g : Grow x y) :
    Got c y P r sum rc th := by
  obtain ⟨z, a2, a3⟩ := h.rcpt
  refine ⟨⟨z, g.ro _ _ a2, a3⟩, h.len, h.sum.imp_right fun ⟨a, b⟩ => ⟨twSealed_grow a hp g, ?_⟩, h.hth.grow g⟩
  rw [g.name a.lt]; exact twSome (fun _ => g.opened _ _) b
theorem at_others {U : Setup} {j : Id} (h : j ∈ (P.at U).G) (ne : j ≠ P.i) : j ∈ others U P := by
  refine List.mem_filter.2 ⟨?_, by simpa using ne⟩
  unfold RProc.at at h; dsimp only at h
  split at h
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h
theorem EchoOk.grow {th nm sent len r ok e} (h : EchoOk c x P th nm sent len r ok e) (hp : ∀ j ∈ others c.U P, P.pk j < x.1.names.length)
    (g : Grow x y) : EchoOk c y P th nm sent len r ok e := ⟨h.1.grow (fun j a b => hp j (at_others a b)) g, h.2⟩
theorem SpreadOk.grow {th nm sent r ok e} (h : SpreadOk c x P th nm sent r ok e) (hp : ∀ j ∈ others c.U P, P.pk j < x.1.names.length)
    (g : Grow x y) : SpreadOk c y P th nm sent r ok e := ⟨h.1.grow (fun j a b => hp j (at_others a b)) g, h.2⟩
theorem lst_sub {R : Par} {r : Nat} {L : Lst} (h : R.lst r = some L) : L.snd ⊆ R.places ∧ L.rcv ⊆ R.places := by
  have a : R.S ⊆ R.places := fun _ h => List.mem_append_left _ h
  have b : R.N ⊆ R.places := fun _ h => List.mem_append_right _ h
  have e : R.places ⊆ R.places := fun _ h => h
  have n : ([] : List Id) ⊆ R.places := fun _ h => nomatch h
  unfold Par.lst Par.lstP at h
  repeat' split at h
  all_goals first | cases h; exact ⟨by first | exact e | exact a | exact D_placesL R, by first | exact e | exact a | exact b | exact n⟩ | cases h
theorem RunChecked.grow {r} (h : RunChecked c x P r) (hp : ∀ j ∈ others c.U P, P.pk j < x.1.names.length) (g : Grow x y) :
    RunChecked c y P r := by
  unfold RunChecked at h ⊢
  split
  · rename_i nm snd rcv ln el
    rw [el] at h; dsimp only at h
    split
    · rename_i o; rw [if_pos o] at h
      exact h.grow (fun j a b => hp j (List.mem_filter.2 ⟨(lst_sub el).1 a, by simpa using b⟩)) g
    · rename_i o; rwa [if_neg o] at h
  · rename_i ne
    split at h
    · rename_i el; exact absurd el (ne _ _ _ _)
    · exact h
theorem Took.grow {rid r sum rc th wd ok sd ω} (h : Took c x P rid r sum rc th wd ok sd ω)
    (hp : ∀ j ∈ others c.U P, P.pk j < x.1.names.length) (hv : P.sv < x.1.names.length) (hs : ∀ a ∈ P.seeds, a < x.1.names.length)
    (g : Grow x y) : Took c y P rid r sum rc th wd ok sd ω :=
  ⟨h.pre, h.got.grow hp g, h.form, ⟨h.word.1, h.word.2.grow g⟩, h.tags.grow hp g, h.drawn.grow hv hs g⟩
theorem Ext.rid (e : Ext s s') {r : Y} (h : r ∈ s.rids) : r ∈ s'.rids := e.rids.subset h
theorem KeyAt.grow {h : Nat} {b : Bool} (k : KeyAt x h b) (g : Grow x y) : KeyAt y h b := by
  unfold KeyAt; rw [g.name k.1]; exact ⟨g.lt k.1, k.2⟩
theorem Again.grow {α : Type} {T : Prog Bytes Y α} {a : α} (h : Again T a x.1.τ) (g : Grow x y) : Again T a y.1.τ :=
  fun τ' e => h τ' fun b v q => e b v (g.tau b v q)
theorem rloads_spec {p : Party} {hd : Head} {name : Option Y} (l : (rloads s p hd name).isSome) : p.1 = hd.desc ∧ p.2 ∈ hd.S ∧
    ∃ d ∈ s.disk p, rloads s p hd name = some d ∧ some d.name = name ∧ hd.kh = some d.key := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 l
  have e' := e
  unfold rloads at e'
  split at e'
  · rename_i q; exact ⟨q.1, q.2, d, List.mem_of_find?_eq_some e', e, by simpa using List.find?_some e'⟩
  · cases e'
theorem W_pre (hd : Head) : hd.W <+: hd.S := by
  unfold Head.W; split
  · exact List.take_prefix _ _
  · exact List.prefix_refl _
theorem W_all {hd : Head} (h : hd.kind ≠ .batch) : hd.W = hd.S := if_neg fun x => h x.1
theorem places_old' (U : Setup) {hd : Head} (h : hd.kind ≠ .reshare) : (U.par hd).places = hd.S.map oldId := by
  have eN : (U.par hd).N = (hd.S.drop hd.W.length).map oldId := if_neg h
  have eS : (U.par hd).S = hd.W.map oldId := rfl
  rw [Par.places, eN, eS, ← List.map_append, List.prefix_iff_eq_append.1 (W_pre hd)]
theorem old_places {U : Setup} {hd : Head} {j : Fin 128} (m : j ∈ hd.S) : oldId j ∈ (U.par hd).places := by
  by_cases k : hd.kind = .reshare
  · exact List.mem_append_left _ (List.mem_map_of_mem (by rw [W_all (by rw [k]; decide)]; exact m))
  · rw [places_old' U k]; exact List.mem_map_of_mem m
theorem radmit_place {U : Setup} {p : Party} {hd : Head} {name : Option Y} (A : RAdmit U s p hd name) (h1 : p.2.val < (U.com p.1).N)
    (h2 : (U.com p.1).cor p.2 = false) {i : Id} (ei : i = if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) :
    (U.par hd).Ok ∧ i ∈ (U.par hd).places ∧ (U.par hd).C i = false ∧ p = partyAt hd i ∧
      (hd.kind ≠ .keygen → (i.val < 128 ↔ (rloads s p hd name).isSome)) := by
  obtain ⟨a1, a2, a3, a4⟩ := A
  have ok : (U.par hd).Ok := PA.par_ok ⟨a1, a2, a3, fun hk => by rw [hk] at a4; exact a4.2.1, fun hk => by rw [hk] at a4; exact a4.2,
    fun hk e => by rw [hk] at a4; have := a4.2.1; rw [e] at this; exact Nat.lt_irrefl _ this⟩
  have old : p.1 = hd.desc → p.2 ∈ hd.S → i = oldId p.2 → i ∈ (U.par hd).places ∧ (U.par hd).C i = false ∧ p = partyAt hd i :=
    fun e m ei => by
      subst ei
      refine ⟨old_places m, by rw [PA.par_C_old, ← e, Cmt.bad, h2, Bool.and_false], ?_⟩
      unfold partyAt; rw [dif_pos (show (oldId p.2).val < 128 from p.2.isLt), ← e]; rfl
  refine ⟨ok, ?_⟩
  cases hk : hd.kind <;> rw [hk] at a4 ei
  · rw [if_neg fun q => by cases q.1] at ei
    have := old a4.1 (by rw [a4.2.1, PA.mem_parties, ← a4.1]; exact h1) ei
    exact ⟨this.1, this.2.1, this.2.2, fun q => absurd rfl q⟩
  · rw [if_neg fun q => by cases q.1] at ei
    have := old (rloads_spec a4.1).1 (rloads_spec a4.1).2.1 ei
    exact ⟨this.1, this.2.1, this.2.2, fun _ => ⟨fun _ => a4.1, fun _ => ei ▸ p.2.isLt⟩⟩
  · by_cases e : p.1 = hd.newDesc
    · rw [if_pos ⟨rfl, e⟩] at ei; subst ei
      have hi : ¬ (newId p.2).val < 128 := by simp [newId]
      have eN : (U.par hd).N = (U.com hd.newDesc).parties.map newId := if_pos hk
      refine ⟨List.mem_append_right _ (eN ▸ List.mem_map_of_mem (PA.mem_parties.2 (e ▸ h1))),
        by rw [PA.par_C_new, ← e, Cmt.bad, h2, Bool.and_false], ?_, fun _ => ⟨fun q => absurd q hi, fun q => ?_⟩⟩
      · unfold partyAt; rw [dif_neg hi, ← e]; exact Prod.ext rfl (Fin.ext (by simp [newId]))
      · have := a4.2.1; rw [(rloads_spec q).1.symm.trans e] at this; exact absurd this (Nat.lt_irrefl _)
    · rw [if_neg fun q => e q.2] at ei
      have l := a4.2.2.resolve_right fun q => e q.1
      have := old (rloads_spec l).1 (rloads_spec l).2.1 ei
      exact ⟨this.1, this.2.1, this.2.2, fun _ => ⟨fun _ => l, fun _ => ei ▸ p.2.isLt⟩⟩

end E2E.AR
