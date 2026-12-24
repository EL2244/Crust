import Coordinator.JGhost
import Model.PH.Pinned
/-! The processes at the end of the play, and the premises on them. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R : Coordinator}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {o : Ops} {c : Docket} {w : World Store}
  {G : Nat → Option SP} {s : Sheet} {k : Key}
variable {Ω : Pt → Big} {E : Env} {σ : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {z : Store}

/-- Q at position n is a process of the game, as the model has it. -/
def From (W : Num → Com) (U : Setup) (E : Env) (Ω : Pt → Big) (R : Option SP → Store → Prop) (c : Docket) (w : World Store) (σ : Shadow) (t : RWorld K)
    (b : BK) (n : Nat) (Q : SP) : Prop := ∃ h P P₀ x, c.hs[n]? = some h ∧ w.procs[h]? = some P ∧ P.who = c.who n ∧ Honest W P.who ∧
  σ.ix.getD h none = some x ∧ Linked U E W Ω R w σ.keys t b P P₀ x ∧ Q = after U (opsOf Ω E) P₀ P.calls
theorem cast_of (hL : Laid code Rep) (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w σ t b gs fs u) (c : Docket) :
    ∃ G, Cast c (Rep W (setup W hW) (opsOf Ω E)) (opsOf Ω E) (setup W hW) w G ∧
      ∀ n Q, G n = some Q → From W (setup W hW) E Ω (Rep W (setup W hW) (opsOf Ω E)) c w σ t b n Q := by
  generalize hU : setup W hW = U at h
  have one : ∀ n, ∃ x : Option SP, Sat (Rep W U (opsOf Ω E)) (opsOf Ω E) U x (c.partySlots w n) ∧ (∀ Q, x = some Q → (Q.dead = false ∧ SInv U Q ∧
      Q.p = (c.d.val, Fin.ofNat 128 (c.who n).2) ∧ (c.who n).2 < 128 ∧ ∀ j ∈ (U.par Q.hd).S, j.val < (U.com Q.hd.desc).N) ∧
      From W U E Ω (Rep W U (opsOf Ω E)) c w σ t b n Q) ∧
      ∀ z, c.partySlots w n = some z → z.1.head? = some 4 → z.2[1568]? = some 1 → ∃ Q, x = some Q := fun n => by
    cases e : c.partySlots w n with
    | none => exact ⟨none, nofun, nofun, nofun⟩
    | some z =>
    obtain ⟨P, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨e2, e3⟩ := Option.filter_eq_some_iff.1 e1
    obtain ⟨m, e4, e5⟩ := Option.bind_eq_some_iff.1 e2
    replace e3 : P.who = c.who n := of_decide_eq_true e3
    obtain ⟨hon, r⟩ := h.procs m P e5
    cases g : gs.getD m none with
    | none =>
      rw [g] at r
      exact ⟨none, fun _ y => by cases y; exact .inl r.2.1, nofun, fun _ y a d => by
        cases y; obtain ⟨_, v, -⟩ := hL.dead _ _ _ _ _ r.2.1 a d; cases v⟩
    | some P₀ =>
    rw [g] at r
    obtain ⟨x, r1, r2⟩ := r
    by_cases up : P.store.1.head? = some 4 ∧ (after U (opsOf Ω E) P₀ P.calls).dead = false
    case neg =>
      refine ⟨none, fun _ y => ?_, nofun, fun _ y a d => ?_⟩
      · cases y
        refine .inr ⟨_, r2.rep, ?_⟩
        by_cases a : P.store.1.head? = some 4
        · exact fun e _ inp msg => stuck_call r2.inv (.inl (Bool.not_eq_false _ ▸ fun d => up ⟨a, d⟩)) e inp msg
        · exact hL.mute _ _ _ _ _ r2.rep a
      · cases y
        obtain ⟨_, v, d⟩ := hL.dead _ _ _ _ _ r2.rep a d
        cases v
        exact absurd ⟨a, d⟩ up
    refine ⟨some _, ⟨r2.inv.ok, _, rfl, r2.rep, fun _ => up.1⟩, fun Q y => ?_, fun _ _ _ _ => ⟨_, rfl⟩⟩
    cases y
    obtain ⟨k1, k2, -⟩ := st_after_keeps (o := opsOf Ω E) P.calls P₀ r2.started.inv
    obtain ⟨_, _, _, l⟩ := hL.lay _ _ _ _ _ r2.rep up.1 up.2
    have f := facts hW hon r2.started
    refine ⟨⟨up.2, r2.inv, by rw [k1, r2.started.who.1, e3]; rfl, e3 ▸ Nat.lt_of_lt_of_le hon.1 (hW _).2.2.2.1, fun j hj => ?_⟩,
      m, P, P₀, x, e4, e5, e3, hon, r1, r2, rfl⟩
    obtain ⟨s1, ⟨-, s2, -⟩, -⟩ := f.sign (k2 ▸ l.up.1)
    rw [k2] at hj ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    rw [← f.run.2.1, ← hU, st_com_at]
    exact s2 _ (s1 ▸ List.mem_map_of_mem hi)
  obtain ⟨G, g⟩ := axiomOfChoice one
  exact ⟨G, ⟨fun n => (g n).1, fun n Q e => ((g n).2.1 Q e).1, fun n => (g n).2.2⟩, fun n Q e => ((g n).2.1 Q e).2⟩
theorem lay_at {U : Setup} (hL : Laid code Rep) (hs : c.Has (sheetOf c k)) (h : Cast c (Rep W U o) o U w G) (ag : c.Agreed W w) {n : Nat} {Q : SP}
    (a : G n = some Q) : ∃ z cs k', Lay o U Q z (sheetOf c k).rid cs k' ∧ k'.pk = k.pk := by
  have st := h.sat n
  rw [a] at st
  obtain ⟨-, z, e1, e2, e3⟩ := st
  have u1 := (h.up n Q a).1
  obtain ⟨rid, cs, k', l⟩ := hL.lay _ _ _ _ _ e2 (e3 u1) u1
  obtain ⟨g1, rfl, -⟩ := agreed_at hs ag e1 (e3 u1) l
  exact ⟨z, cs, k', l, g1⟩
/-- The key of the sheet is that of a ready holder, if there is one. -/
def KeyOf (W : Num → Com) (c : Docket) (w : World Store) (G : Nat → Option SP) (k : Key) : Prop :=
  c.Agreed W w → ∀ n Q, G n = some Q → ∃ n' Q', G n' = some Q' ∧ Q'.hd.kh = some k
theorem key_of {U : Setup} (hL : Laid code Rep) (h : Cast c (Rep W U o) o U w G) (hs : c.Has s) : ∃ k, c.Has (sheetOf c k) ∧ KeyOf W c w G k := by
  by_cases e : c.Agreed W w ∧ ∃ n Q, G n = some Q
  · obtain ⟨ag, n, Q, a⟩ := e
    obtain ⟨_, _, k', l, p⟩ := lay_at hL (has_sheet hs rfl) h ag a
    exact ⟨k', has_sheet hs p, fun _ _ _ _ => ⟨n, Q, a, l.up.2.2.2.2.1⟩⟩
  · exact ⟨s.k, has_sheet hs rfl, fun ag n Q a => absurd ⟨ag, n, Q, a⟩ e⟩
theorem From.one {U : Setup} {X : Option SP → Store → Prop} {n n' : Nat} {Q Q' : SP} {rid : Y} (f : From W U E Ω X c w σ t b n Q)
    (f' : From W U E Ω X c w σ t b n' Q') (nc : ¬ Coll b.1.ro) (a : Q.rid = some rid) (a' : Q'.rid = some rid) : Q.hd = Q'.hd := by
  obtain ⟨_, P, P₀, _, -, -, -, -, -, l, rfl⟩ := f
  obtain ⟨_, P', P₁, _, -, -, -, -, -, l', rfl⟩ := f'
  obtain ⟨_, -, -, -, -, x, x1, x2⟩ := l.rid _ a
  obtain ⟨_, -, -, -, -, y, y1, y2⟩ := l'.rid _ a'
  have e := no_coll nc x1 y1 (x2.trans y2.symm)
  rw [(st_after_keeps P.calls P₀ l.started.inv).2.1, (st_after_keeps P'.calls P₁ l'.started.inv).2.1]
  injection e with e
  injection e
theorem From.box {U : Setup} {X : Option SP → Store → Prop} {n : Nat} {Q : SP} {rid cs k'} (f : From W U E Ω X c w σ t b n Q) (d : Q.dead = false)
    (l : Lay o U Q z rid cs k') : ∃ P ∈ t.procs, RO.Up U Q.hd rid P ∧ P.i = Q.i ∧ P.out = Q.out ∧ P.share = Q.share ∧ P.cs = Q.cs ∧ P.st = Q.st := by
  obtain ⟨_, P, P₀, _, -, -, -, -, -, r, rfl⟩ := f
  obtain ⟨rp, m, x⟩ := r.box
  obtain ⟨-, x2, -, x4, -, x6, x7, -, -, -, -, -, x13, x14, x15, -, -, x18, -⟩ := x.same
  exact ⟨rp, List.mem_of_getElem? m, ⟨x13.trans d, x2, l.up.1, x7.trans l.up.2.2.2.1, cs, x14.trans l.up.2.1, l.up.2.2.1⟩, x4, x15, x6, x14, x18⟩
/-- As RReady, with a property of the key, the secret and the value of the shares. -/
def RWith (U : Setup) (tie : Key → (Nat → Int) → Sec → Prop) (t : RWorld K) : Prop := ∀ hd rid, (∃ P ∈ t.procs, RO.Up U hd rid P) →
  ∃ x d live a ka fam kf, (∀ k, hd.kh = some k → Many U t hd rid → tie k x ka) ∧ Truth (U.par hd) x d live a ka fam kf ∧
    ∀ P ∈ t.procs, RO.Up U hd rid P → Sits U t hd rid x d live fam kf P
theorem with_ready {U : Setup} (h : RReady U t) : RWith U (fun _ _ _ => True) t := fun hd rid u =>
  let ⟨x, d, live, a, ka, fam, kf, tr, al⟩ := h hd rid u; ⟨x, d, live, a, ka, fam, kf, fun _ _ _ => trivial, tr, al⟩
def Tie (E : Env) (k : Key) (x : Nat → Int) (ka : Sec) : Prop := ka = keySec x ∧ k.t = tOf (E.xa k.ρ) x
theorem with_pinned {U : Setup} (h : RPinned U E t) : RWith U (Tie E) t := h
/-- More than f positions hold ready processes. -/
def Plenty (W : Num → Com) (c : Docket) (G : Nat → Option SP) : Prop := ∃ L : List Nat, L.Nodup ∧ (W c.d).f < L.length ∧ ∀ n ∈ L, ∃ Q, G n = some Q
theorem base_of (hL : Laid code Rep) (hs : c.Has (sheetOf c k)) (h : Cast c (Rep W (setup W hW) (opsOf Ω E)) (opsOf Ω E) (setup W hW) w G)
    (f : ∀ n Q, G n = some Q → From W (setup W hW) E Ω (Rep W (setup W hW) (opsOf Ω E)) c w σ t b n Q) (hk : KeyOf W c w G k) (ag : c.Agreed W w)
    (nc : ¬ Coll b.1.ro) {tie} (rr : RWith (setup W hW) tie t) (nk : ¬ Clash Ω (asks Ω (ghost Rep' c w z))) :
    ∃ y, Base (opsOf Ω E) (setup W hW) (sheetOf c k) (c.hon W) (atPlace (sheetOf c k) G) y ∧ (Plenty W c G → tie k y.x y.ka) := by
  obtain ⟨t1, t2, t3, t4⟩ := has_head hW hs ag.1
  have sh : ∃ req M pub yp, IsBytes req ∧ IsBytes M ∧ Reads (sheetOf c k) req M pub yp := ⟨_, _, _, _, st_isBytes_nat _, st_isBytes_nat _, hs⟩
  by_cases e : ∃ n Q, G n = some Q
  case neg =>
    exact ⟨⟨⟨.keygen, 0, 0, [], 0, none, 0, 0⟩, fun _ => 0, ({} : PB.G2).d 0, fun _ => false, .zero, .zero, fun _ => .zero, fun _ => .zero⟩, ⟨sh, t4,
      fun _ _ Q _ a => absurd ⟨_, Q, a⟩ e, fun _ _ _ _ Q _ _ _ a => absurd ⟨_, Q, a⟩ e⟩, fun ⟨L, _, a, b⟩ =>
      let ⟨n, m⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt a); absurd ⟨n, b n m⟩ e⟩
  obtain ⟨n, Q, a⟩ := e
  obtain ⟨n₀, Q₀, a₀, k₀⟩ := hk ag n Q a
  clear a n Q
  obtain ⟨_, _, _, l₀, -⟩ := lay_at hL hs h ag a₀
  obtain ⟨P₀, m₀, u₀, -⟩ := (f _ _ a₀).box (h.up _ _ a₀).1 l₀
  obtain ⟨x, d, live, v, ka, fam, kf, ti, tr, all⟩ := rr _ _ ⟨P₀, m₀, u₀⟩
  have cm : (setup W hW).com Q₀.hd.desc = cmtOf (W c.d) c.d := by
    rw [← l₀.up.2.2.2.2.2.2.1, (h.up _ _ a₀).2.2.1]; exact st_com_at _
  have ef : ((setup W hW).par Q₀.hd).f = (W c.d).f := by
    show ((setup W hW).com Q₀.hd.desc).f = _
    rw [cm]; simp only [cmtOf, Cmt.f]; omega
  have each : ∀ i ∈ (sheetOf c k).S, ∀ Q, atPlace (sheetOf c k) G i = some Q → Q.hd = Q₀.hd ∧ ∃ P ∈ t.procs,
      RO.Up (setup W hW) Q₀.hd (sheetOf c k).rid P ∧ P.i = i ∧ P.out = Q.out ∧ P.share = Q.share ∧ P.cs = Q.cs ∧ P.st = Q.st := fun i hi Q a => by
    obtain ⟨_, _, _, l, e1, -⟩ := held_at hL hs h ag hi a
    have e := (f _ _ a).one (f _ _ a₀) nc l.up.2.2.2.1 l₀.up.2.2.2.1
    exact ⟨e, e ▸ e1 ▸ (f _ _ a).box (h.up _ _ a).1 l⟩
  refine ⟨⟨Q₀.hd, x, d, live, v, ka, fam, kf⟩, ⟨sh, t4, fun i hi Q _ a _ => ?_, fun i hi j hj Q Q' _ _ a a' _ _ ne => ?_⟩, fun ⟨L, n1, n2, n3⟩ => ti k k₀ ?_⟩
  · obtain ⟨e, P, m, u, p1, p2, p3, p4, p5⟩ := each i hi Q a
    obtain ⟨_, cs, k', l, e1, e2, -, e4, e5⟩ := held_at hL hs h ag hi a
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := all P m u
    rw [p1] at b1
    rw [p1, p2] at b2 b3
    rw [p1, p3] at b4
    rw [show k' = k from Option.some.inj (l.up.2.2.2.2.1.symm.trans (e ▸ k₀))] at e5
    refine ⟨⟨⟨e, e1, l.up.2.2.2.1, e4, b1⟩, (h.up _ _ a).2.1, ⟨b2, b3, b4, p5 ▸ b6⟩, fun cs' g => ?_⟩, k₀, e ▸ e2, t2.trans ef.symm,
      by rw [t1]; dsimp only; rw [cm]; rfl, by rw [t3]; dsimp only; rw [cm]; rfl, tr⟩
    obtain rfl : cs = cs' := Option.some.inj (l.up.2.1.symm.trans g)
    exact ⟨fun y => b5 _ y (p4.trans g), e ▸ l.codes.2, e ▸ e5⟩
  · obtain ⟨-, P, m, u, p1, p2, -⟩ := each i hi Q a
    obtain ⟨-, P', m', u', q1, q2, -⟩ := each j hj Q' a'
    have r1 := (all P m u).2.2.2.2.2.2 P' m' u' (by rw [p1, q1]; exact ne)
    have r2 := (all P' m' u').2.2.2.2.2.2 P m u (by rw [p1, q1]; exact ne.symm)
    rw [p1, p2, q1, q2] at r1 r2
    exact ⟨keys_eq hL hs h ag nk hi hj ne a a' (r1 0 · (by decide)) (r2 0 · (by decide)), r1⟩
  obtain ⟨-, -, -, -, -, -, -, f3, f4, -⟩ := has_facts hs
  have lt : ∀ n ∈ L, n < (sheetOf c k).S.length := fun n m => Nat.lt_of_not_le fun z => by
    obtain ⟨Q, a⟩ := n3 n m
    have := (h.up n Q a).2.2.2.1; have := (f4 n z).2; omega
  refine ⟨L.map (sheetOf c k).at, List.pairwise_map.2 (n1.imp_of_mem fun {a b} p q ne e => ne (by
    rw [← (f3 a (lt a p)).2.2, e, (f3 b (lt b q)).2.2])), by rw [ef, List.length_map]; exact n2, fun i m => ?_⟩
  obtain ⟨n, p, rfl⟩ := List.mem_map.1 m
  obtain ⟨Q, a⟩ := n3 n p
  obtain ⟨-, P, m, u, p1, -⟩ := each _ (f3 n (lt n p)).2.1 Q (by rw [atPlace, (f3 n (lt n p)).2.2, a])
  exact ⟨P, m, u, p1⟩
end Threshold.Moulin.Out
