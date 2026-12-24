import Model.AR.Mono
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur cur' : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K}
  {P Q : RProc K} {m : Inner} {hs : List Nat} {ρ : Rec K}

theorem fm_nfell (h : Static c s x P) : ¬ Corrupted c.U P.p := fun q => by have := h.slot.2; rw [show (c.U.com P.p.1).cor P.p.2 = true from q] at this; cases this
/-- What descends from the draw of an honest process is not hot. -/
theorem fm_nhot (B : Base c s x) (h : Static c s x P) : ¬ Hot x (x.1.name P.sv) := by
  obtain ⟨_, _, _, _, _, _, e, _⟩ := h.draw
  rw [e]; exact fun q => fm_nfell h (B.felt _ q)
theorem fm_other {l : List Id} (nd : l.Nodup) (h : 2 ≤ l.length) (i : Id) : ∃ j ∈ l, j ≠ i := by
  match l, nd, h with
  | a :: b :: _, nd, _ =>
    by_cases e : a = i
    · exact ⟨b, by simp, fun q => (List.nodup_cons.1 nd).1 (by rw [e, ← q]; simp)⟩
    · exact ⟨a, by simp, e⟩
theorem fm_peer {U : Setup} {hd : Head} (ok : (U.par hd).Ok) (i : Id) (r : Nat) : ∃ j ∈ peers U hd i r, (U.par hd).C j = false := by
  have f1 : ∀ d, 1 ≤ (U.com d).f := fun d => by have := (U.fit d).1; unfold Cmt.f; omega
  by_cases q : hd.kind = .reshare ∧ r = 7
  · have a := tw_hon_lenN ok q.1; have b : 1 ≤ (U.par hd).f' := f1 _
    have nd : (U.par hd).N.Nodup := by
      have : (U.par hd).N = (U.com hd.newDesc).parties.map newId := if_pos q.1
      rw [this]
      exact List.pairwise_map.2 ((((List.nodup_finRange 128).sublist List.filter_sublist)).imp fun ne e => ne (by
        have := congrArg Fin.val e; simp only [newId] at this; exact Fin.ext (by omega)))
    obtain ⟨j, m, ne⟩ := fm_other (l := (U.par hd).hon (U.par hd).N) (nd.filter _) (by omega) i
    exact ⟨j, by unfold peers; rw [if_pos q]; exact List.mem_filter.2 ⟨(tw_mem_hon.1 m).1, by simpa using ne⟩, (tw_mem_hon.1 m).2⟩
  · have a := tw_hon_len ok; have b : 1 ≤ (U.par hd).f := f1 _
    obtain ⟨j, m, ne⟩ := fm_other (l := (U.par hd).hon (U.par hd).S) ((nodup_of_ltL ok.S_sorted).filter _) (by omega) i
    exact ⟨j, peers_S q (tw_mem_hon.1 m).1 ne, (tw_mem_hon.1 m).2⟩
theorem fm_ngone (B : Base c s x) {n} (h : Reg c s x σ n P m hs ρ) : ¬ Gone x n := by
  obtain ⟨_, co⟩ := h.sent.core'
  have sy := B.says co
  obtain ⟨j, a, b⟩ := fm_peer sy.static.ok P.i P.round
  exact h.name ▸ SealedAt.not_gone h.sealed a (sy.cold j (peers_others a) b)
theorem reg_back (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (B' : Base c s' y) {n} (h : Reg c s' y σ' n Q m hs ρ)
    (e : look σ.recs n = some ρ) : Reg c s x σ n Q m hs ρ := by
  obtain ⟨P₀, m₀, hs₀, r⟩ := (I.recs _ _ e).resolve_right fun q => fm_ngone B' h (q.1.grow M.grow)
  obtain ⟨rfl, rfl, rfl⟩ := B'.one_rec (M.reg I.ground r).sent h.sent
  exact r
theorem open_back (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (B' : Base c s' y) (h : Open c s' y σ' Q m ρ)
    (hm : look σ.msgs (y.1.name Q.sk) = some m) : Open c s x σ Q m ρ := by
  obtain ⟨⟨hs, g⟩, _⟩ := h
  obtain ⟨P₀, hs₀, ρ₀, r⟩ := (I.true_msg _ _ hm).resolve_right fun q => fm_ngone B' g (q.grow M.grow)
  have e : ρ₀ = ρ := Option.some.inj ((M.recs _ _ r.entry).symm.trans g.entry)
  subst e
  have r' := reg_back I M B' g r.entry
  unfold Open; rw [r'.name]; exact ⟨⟨hs, r'⟩, hm⟩
structure Hold (c : Cx) (cur : Option (RProc K)) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (s' : RWorld K) (y : SB K) (σ' : Sh K)
    (z' : RW K) : Prop where
  inv : Inv0 c cur s x σ z
  mono : Mono s x σ z s' y σ' z'
  base : Base c s' y
  msgs : σ'.msgs = σ.msgs
namespace Hold
variable (F : Hold c cur s x σ z s' y σ' z')
include F
theorem opn (h : Open c s x σ P m ρ) : Open c s' y σ' P m ρ := F.mono.opn F.inv.ground h
theorem opn' (h : Open c s' y σ' P m ρ) : Open c s x σ P m ρ := open_back F.inv F.mono F.base h (F.msgs ▸ h.2)
theorem top (h : Top c s x σ P m ρ) : Top c s' y σ' P m ρ := ⟨F.opn h.1, h.2.1, fun Q m' ρ' o => h.2.2 Q m' ρ' (F.opn' o)⟩
theorem top' (h : Top c s' y σ' P m ρ) : Top c s x σ P m ρ := ⟨F.opn' h.1, h.2.1, fun Q m' ρ' o => h.2.2 Q m' ρ' (F.opn o)⟩
theorem aud' {rid i a} (h : Aud c s' y σ' rid i a) : Aud c s x σ rid i a := let ⟨Q, m, ρ, u, v⟩ := h; ⟨Q, m, ρ, F.opn' u, v⟩
end Hold

theorem fm_flatMap {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, fm_flatMap fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem Core.two_inv (B : Base c s x) {u} (h : Core c s x P u ρ) (r : P.round = 2) : ∃ P₀ ns cts th, Static c s x P₀ ∧
    KeysUp c x P₀ ns cts P.rc ρ.rid th P.pk P.rk ∧ P₀.p = P.p ∧ P₀.hd = P.hd ∧ P₀.name = P.name ∧ P₀.i = P.i ∧ P₀.cts = P.cts := by
  cases h with
  | first st _ ku _ _ _ _ _ _ e => subst e; exact ⟨_, _, _, _, st, ku, rfl, rfl, rfl, rfl, rfl⟩
  | run h _ _ _ e | pass h _ _ _ _ _ e | seed h _ _ _ _ _ _ _ _ _ e | tz h _ _ _ _ _ _ _ _ e | tee h _ _ _ _ _ _ _ e
  | loaded h _ _ _ _ _ _ _ e | storedK h _ _ _ _ _ _ _ e | storedR h _ _ _ _ _ _ e =>
    subst e; have := (B.says h).round; simp only [next] at r; omega
theorem Ground.two_says (B : Ground c s x σ) {rid} (h : Two σ Q rid) : ∃ P u ρ, Says c s x P u ρ ∧ Core c s x P u ρ ∧ P.round = 2 ∧
    ρ.rid = rid ∧ Q = { eraseP P with sk := Q.sk } := by
  obtain ⟨P, u, ρ, co, r, e⟩ := B.two Q h.1
  have sy := B.toBase.says co
  have : P.rid = some rid := by have := h.2; rw [e] at this; exact this
  exact ⟨P, u, ρ, sy, co, r, Option.some.inj (sy.rid.1.symm.trans this), e⟩
theorem Ground.two_task (B : Ground c s x σ) {rid Q'} (h : Two σ Q rid) (h' : Two σ Q' rid) : Q.hd = Q'.hd ∧ Q.name = Q'.name := by
  obtain ⟨P, _, _, sy, _, _, rfl, e⟩ := B.two_says h
  obtain ⟨P', _, _, sy', _, _, r', e'⟩ := B.two_says h'
  obtain ⟨_, _, _, _, a, _⟩ := sy.rid; obtain ⟨_, _, _, _, a', _⟩ := sy'.rid
  have := Hs.inj B.sound a (r' ▸ a')
  injection this with h1 h2 _
  rw [e, e']; exact ⟨h1, h2⟩
theorem Ground.calls_lt (B : Ground c s x σ) (h : Q ∈ σ.two) : ∀ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, e.1 < x.1.names.length :=
  fcalls_lt (B.two_lt h).2.1 fun j hj ne => (B.two_lt h).1 j (S_others hj ne)
theorem Ground.far_others (B : Ground c s x σ) (h : Q ∈ σ.two) {e} (he : e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk) :
    far Q.i e ∈ others c.U Q ∧ (e.2.2.1 = Q.i ∨ e.2.2.2 = Q.i) ∧ e.2.2.1 ≠ e.2.2.2 := by
  obtain ⟨P, u, ρ, co, _, eq⟩ := B.two Q h
  have rk : Q.rk.map (·.1) = partners (c.U.par Q.hd) Q.i := by rw [eq]; exact (B.toBase.says co).rk.1
  have key : ∀ j ∈ others c.U Q, ∀ (k : Nat) (l : Lab), (far Q.i (k, l, Q.i, j) ∈ others c.U Q ∧ (Q.i = Q.i ∨ j = Q.i) ∧ Q.i ≠ j) ∧
      (far Q.i (k, l, j, Q.i) ∈ others c.U Q ∧ (j = Q.i ∨ Q.i = Q.i) ∧ j ≠ Q.i) := fun j hj k l => by
    have ne : j ≠ Q.i := by simpa using (List.mem_filter.1 hj).2
    exact ⟨⟨by simpa [far] using hj, .inl rfl, ne.symm⟩, by simpa [far, ne] using hj, .inr rfl, ne⟩
  have lh : ∀ j ∈ others c.U Q, ∀ (k : Nat) (l : Lab), far Q.i (k, l, lo Q.i j, hi Q.i j) ∈ others c.U Q ∧
      (lo Q.i j = Q.i ∨ hi Q.i j = Q.i) ∧ lo Q.i j ≠ hi Q.i j := fun j hj k l => by
    unfold lo hi; split
    · exact (key j hj k l).1
    · exact (key j hj k l).2
  unfold fcalls at he
  rcases List.mem_append.1 he with a | a
  · obtain ⟨v, hv, a⟩ := List.mem_flatMap.1 a
    have o : v.1 ∈ others c.U Q := partners_others (rk ▸ List.mem_map_of_mem hv)
    rcases List.mem_append.1 a with a | a
    · obtain ⟨l, _, a⟩ := List.mem_flatMap.1 a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl
      · exact (key _ o _ _).1
      · exact (key _ o _ _).2
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 a; exact lh _ o _ _
  · split at a
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
      exact lh _ (S_others (List.mem_filter.1 hj).1 (by simpa using (List.mem_filter.1 hj).2)) _ _
    · cases a
theorem kix_grow (B : Ground c s x σ) (g : Grow x y) (h : Q ∈ σ.two) (l) {j} (hj : j ∈ others c.U Q) : kix l y.1 Q j = kix l x.1 Q j := by
  unfold kix; rw [g.name ((B.two_lt h).1 j hj)]
theorem planS_grow (B : Ground c s x σ) (g : Grow x y) (h : Q ∈ σ.two) (l rid) : planS c.U l y.1 Q rid = planS c.U l x.1 Q rid := by
  unfold planS
  exact fm_flatMap fun e he => by
    have he := (List.mem_filter.1 he).1
    rw [g.name (B.calls_lt h e he), kix_grow B g h l (B.far_others h he).1]
theorem reads_grow (B : Ground c s x σ) (g : Grow x y) (h : Q ∈ σ.two) (l) {u : Kx × Lab × Id × Id}
    (a : u.2.2.1 ∈ (c.U.par Q.hd).places) (b : u.2.2.2 ∈ (c.U.par Q.hd).places) (ne : u.2.2.1 ≠ u.2.2.2) :
    Reads Q.i (kix l y.1 Q) u ↔ Reads Q.i (kix l x.1 Q) u := by
  refine and_congr_right fun e => ?_
  rw [kix_grow B g h l]
  refine List.mem_filter.2 ?_
  split
  · rename_i q; exact ⟨b, by simpa [← q] using ne.symm⟩
  · rename_i q; exact ⟨a, by simpa using q⟩
theorem planS_hid {l b rid e} (he : e ∈ planS c.U l b Q rid) : hid e.1.2 = true := by
  obtain ⟨a, _, he⟩ := List.mem_flatMap.1 he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> (unfold fcall; dsimp only; split <;> rfl)
theorem planB_hid {b e} (he : e ∈ planB b ρ) : hid e.1.2 = true := by
  unfold planB at he; split at he
  · rw [List.mem_singleton.1 he]; rfl
  · split at he
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 he; rfl
    · cases he
theorem planB_grow (B : Base c s x) (g : Grow x y) {u} (h : Core c s x P u ρ) : planB y.1 ρ = planB x.1 ρ := by
  have sy := B.says h
  have pd : planD y.1 ρ.P ρ.rid = planD x.1 ρ.P ρ.rid := by
    obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
    rw [sy.entry]; unfold planD
    exact List.map_congr_left fun e he => by rw [g.name (sd.lt _ (List.fst_mem_of_mem_zipIdx he))]
  have sd : ∀ d, ρ.seed = some d → d < x.1.names.length := fun d e => by
    have dr : ∀ {P rid th r wd ω}, Drawn x.1 P rid th r wd (some d) ω → d < x.1.names.length := fun q => by
      unfold Drawn at q; split at q
      · obtain ⟨_, _, a, b, _⟩ := q; cases a; exact b
      · cases q.1
    cases h with
    | run _ t | pass _ t => dsimp only at e; exact dr (e ▸ t.drawn)
    | _ => cases e
  unfold planB; rw [pd]; split
  · rename_i d e; rw [g.name (sd d e)]
  · rfl
theorem secrets_grow (B : Ground c s x σ) (g : Grow x y) (h : Q ∈ σ.two) : secretsOf y.1 Q = secretsOf x.1 Q :=
  List.map_congr_left fun a ha => g.name <| (List.mem_append.1 ha).elim ((B.two_lt h).2.2.1 a) fun q => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 q; exact (B.two_lt h).2.1 e he
theorem trueKey_iff (B : Ground c s x σ) (g : Grow x y) (so : Sound y) {rid j} (h : Two σ Q rid) (hj : j ∈ others c.U Q)
    (hk : j ∈ keyPlaces (c.U.par Q.hd) Q.i) (hc : (c.U.par Q.hd).C j = false) : TrueKey c.U y Q rid j ↔ TrueKey c.U x Q rid j := by
  have nm := g.name ((B.two_lt h.1).1 j hj)
  refine ⟨fun ⟨ns, a, b, cx, l, r, h1, h2, dr, e, per, v, n, t1, t2, t3⟩ => ?_, fun ⟨ns, a, b, cx, l, r, h1, h2, dr, e, per, v, n, t1, t2, t3⟩ =>
    ⟨ns, a, b, cx, l, r, h1.grow g, nm ▸ h2, dr, e, per, v, n, g.priv _ _ t1, t2, g.encs _ _ t3⟩⟩
  obtain ⟨P, u, ρ, sy, co, r2, rfl, eq⟩ := B.two_says h
  obtain ⟨P₀, ns₀, cts, th, st, ku, e1, e2, e3, e4, e5⟩ := co.two_inv B.toBase r2
  have q1 : Q.hd = P₀.hd := by rw [eq, e2]; rfl
  have q2 : Q.name = P₀.name := by rw [eq, e3]; rfl
  have q3 : Q.i = P₀.i := by rw [eq, e4]; rfl
  have q4 : Q.pk = P.pk := by rw [eq]; rfl
  have cold : Cold x (x.1.name (P.pk j)) := sy.cold j (by rw [eq] at hj; exact hj) (by rw [eq] at hc; exact hc)
  rw [nm] at h2
  have hr := ku.hrid; rw [← q1, ← q2] at hr
  have en := Hs.inj so h1 (hr.grow g)
  injection en with _ _ en
  have pl : j ∈ (c.U.par Q.hd).places := (List.mem_filter.1 hj).1
  have ej : ns j = ns₀ j := (List.map_inj_left.1 en) j pl
  obtain ⟨tk, _, nw⟩ := ku.new
  rw [q1, q3, ← st.cts_places] at hk
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk
  obtain ⟨_, n', dc, _, _, _, _, _, ⟨u1, u2, _, _, pn⟩ | ⟨_, _, ht, _⟩⟩ := nw d hd
  case inr => exact (ht.not_cold cold).elim
  have ct : (if Q.i < d.1 then r else l) = cts d.1 := by
    rw [← q4, h2, ← q3] at pn
    split at pn
    · cases pn
    · split at pn <;> rename_i lt <;> injection pn with _ _ _ _ _ p1 p2 <;> simp only [lt, if_true, if_false] at p1 p2 ⊢
      · exact p2
      · exact p1
  refine ⟨ns, a, b, cx, l, r, en ▸ hr, h2, dr, e, per, v, n, g.old_nonce _ _ _ _ t1 ?_, t2, g.old_ct _ _ t3 ?_ rfl⟩
  · rw [t2, ej]; exact ku.seen _ (q1 ▸ pl)
  · show (if Q.i < d.1 then r else l) ∈ _; rw [ct]; exact dc.1

end E2E.AR
