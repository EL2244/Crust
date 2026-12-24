import Model.TR.TwE
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {P Q : RProc K} {u u' : Msg} {ρ ρ' : Rec K}
attribute [local irreducible] keygen keygenShape form

def PreOut (c : Cx) (s : RWorld K) (P : RProc K) (rid th : Y) (y : Reply) (ω : Om) (sd : Option Nat) (Q : RProc K) (u : Msg) (ρ : Rec K) : Prop :=
  (∃ m, (stepOf c P ω y).1 = .msg m ∧ Q = { P with th := th, ω := ω, t := (stepOf c P ω y).2, sk := Q.sk, round := P.round + 1 } ∧ u = m ∧
    ρ = { P := eraseP Q, rid := rid, x := some y, seed := sd
          tl := ((alone (c.U.par P.hd) P.i).newTags J0 P.i (Q.t.tr P.i) {}).map fun g : Tag => (g.nm, g.j) }) ∨
  (∃ o cs fst v, (stepOf c P ω y).1 = .pass o cs fst ∧ P.hd.kind ≠ .reshare ∧
    (if P.hd.kind = .keygen then rid ∈ s.kgs ∧ v = fst else rid ∈ s.bats ∧ v = form c.E o P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)) ∧
    Q = next { P with t := (stepOf c P ω y).2, out := o } cs th v Q.sk ∧ u = (if P.hd.kind = .keygen then { sum := v } else { ent := v }) ∧
    ρ = { P := eraseP Q, rid := rid, x := some y, seed := sd, tl := if P.hd.kind = .keygen then [] else toG c.U P .load }) ∨
  ∃ o cs fst k, (stepOf c P ω y).1 = .pass o cs fst ∧ P.hd.kind = .reshare ∧ P.hd.kh = some k ∧
    diskOf P th k o (cs.getD 2 .nil).sum ∈ s.disk P.p ∧
    Q = next { P with t := (stepOf c P ω y).2, out := o, key := some k } cs th .nil Q.sk ∧ u = {} ∧
    ρ = { P := eraseP Q, rid := rid, tl := toG c.U P .stored }
def WentOn (c : Cx) (P : RProc K) (rid th : Y) (cs : List Common) (cm : Common) (prv : Priv) (v : Vec) (nm : Tn) (Q : RProc K) (u : Msg)
    (ρ : Rec K) : Prop :=
  Q = next P (cs ++ [cm]) th v Q.sk ∧ u = { ent := v } ∧ ρ = { P := eraseP Q, rid := rid, x := some ⟨cm, prv⟩, tl := toG c.U P nm }
def PostOut (c : Cx) (s : RWorld K) (x : SB K) (P : RProc K) (rid th : Y) (cs : List Common) (y : RReply) (rc : List Y) (Q : RProc K)
    (u : Msg) (ρ : Rec K) : Prop :=
  (cs.length = 22 ∧ P.hd.kind = .keygen ∧ y.x.com.sum.Len (2902, 2902) ∧ y.x.com.word = .none ∧ Clean [] y.x.com ∧
    WentOn c P rid th cs { y.x.com with aux := [rc] } { y.x.prv with ok := fun _ => false } (form c.E P.out P.share.sec .seed) .omega Q u ρ) ∨
  (cs.length = 23 ∧ P.hd.kind = .keygen ∧ ∃ ok e V, EchoOk c x P P.th .omega P.sent (12, 0) y ok e ∧
    WordAt x c.U rid P.hd 23 { y.x.com with aux := [rc], word := .tie V } ∧
    WentOn c P rid th cs { y.x.com with aux := [rc], word := .tie V } { y.x.prv with ok := ok }
      (form c.E P.out P.share.sec (.tz (rhoOf (valV (P.at c.U).G e (12, 0)).p) (cs.getD 22 .nil).sum)) .Tz Q u ρ) ∨
  (cs.length = 24 ∧ P.hd.kind = .keygen ∧ ∃ ok e, SpreadOk c x P P.th .Tz P.sent y ok e ∧
    WentOn c P rid th cs { y.x.com with aux := [rc] } { y.x.prv with ok := ok }
      ⟨(form c.E P.out P.share.sec (.tee (tieOf (cs.getD 23 .nil).word))).p,
        (valV (P.at c.U).G e (0, groups (P.at c.U).f 1536)).q ++ (form c.E P.out P.share.sec (.tee (tieOf (cs.getD 23 .nil).word))).q⟩ .T Q u ρ) ∨
  (cs.length = (c.U.par P.hd).k + 7 ∧ P.hd.kind = .batch ∧ ∃ ok e, SpreadOk c x P P.th .load P.sent y ok e ∧
    WentOn c P rid th cs { y.x.com with aux := [rc] } { y.x.prv with ok := ok } (valV (P.at c.U).G e (groups (P.at c.U).f 2816, groups (P.at c.U).f (1536 * P.hd.K))) .loaded Q u ρ) ∨
  (cs.length = 25 ∧ P.hd.kind = .keygen ∧ ∃ ok e, EchoOk c x P P.th .T P.sent (88, groups (P.at c.U).f 1536 + 86) y ok e ∧
    diskOf P th (keyOf c P cs e) P.out (cs.getD 22 .nil).sum ∈ s.disk P.p ∧
    Q = next { P with key := some (keyOf c P cs e) } (cs ++ [bare y.x.com]) th .nil Q.sk ∧ u = {} ∧
    ρ = { P := eraseP Q, rid := rid, tl := toG c.U P .stored })
theorem Core.inv (h : Core c s x Q u ρ) (hr : 3 ≤ Q.round) : ∃ P m₀ ρ₀ y sum rc, Core c s x P m₀ ρ₀ ∧ ρ₀.rid = ρ.rid ∧
    Got c x P y sum rc Q.th ∧ ((∃ wd ok sd ω, Took c x P ρ.rid y sum rc Q.th wd ok sd ω ∧
      PreOut c s P ρ.rid Q.th (inner P y rc wd ok) ω sd Q u ρ) ∨ ∃ cs, P.cs = some cs ∧ PostOut c s x P ρ.rid Q.th cs y rc Q u ρ) := by
  cases h with
  | first st id ku hr' sd fe hm sk Q hQ => subst hQ; exact absurd hr (by dsimp only; omega)
  | run h0 t hm Q hQ => subst hQ; exact ⟨_, _, _, _, _, _, h0, rfl, t.got, .inl ⟨_, _, _, _, t, .inl ⟨_, hm, rfl, rfl, rfl⟩⟩⟩
  | pass h0 t hm hk hv Q hQ =>
    subst hQ; exact ⟨_, _, _, _, _, _, h0, rfl, t.got, .inl ⟨_, _, _, _, t, .inr (.inl ⟨_, _, _, _, hm, hk, hv, rfl, rfl, rfl⟩)⟩⟩
  | storedR h0 t hm hk kh hd Q hQ =>
    subst hQ; exact ⟨_, _, _, _, _, _, h0, rfl, t.got, .inl ⟨_, _, _, _, t, .inr (.inr ⟨_, _, _, _, hm, hk, kh, hd, rfl, rfl, rfl⟩)⟩⟩
  | seed h0 hk hc hl go e1 e2 e3 e4 Q hQ =>
    subst hQ e1; exact ⟨_, _, _, _, _, _, h0, rfl, go, .inr ⟨_, hc, .inl ⟨hl, hk, e2, e3, e4, rfl, rfl, rfl⟩⟩⟩
  | tz h0 hk hc hl go eo e1 e3 Q hQ =>
    subst hQ e1; exact ⟨_, _, _, _, _, _, h0, rfl, go, .inr ⟨_, hc, .inr (.inl ⟨hl, hk, _, _, _, eo, e3, rfl, rfl, rfl⟩)⟩⟩
  | tee h0 hk hc hl go eo e1 Q hQ =>
    subst hQ e1; exact ⟨_, _, _, _, _, _, h0, rfl, go, .inr ⟨_, hc, .inr (.inr (.inl ⟨hl, hk, _, _, eo, rfl, rfl, rfl⟩))⟩⟩
  | loaded h0 hk hc hl go eo e1 Q hQ =>
    subst hQ e1; exact ⟨_, _, _, _, _, _, h0, rfl, go, .inr ⟨_, hc, .inr (.inr (.inr (.inl ⟨hl, hk, _, _, eo, rfl, rfl, rfl⟩)))⟩⟩
  | storedK h0 hk hc hl go eo hd Q hQ =>
    subst hQ; exact ⟨_, _, _, _, _, _, h0, rfl, go, .inr ⟨_, hc, .inr (.inr (.inr (.inr ⟨hl, hk, _, _, eo, hd, rfl, rfl, rfl⟩)))⟩⟩
theorem Core.inv2 (h : Core c s x Q u ρ) (hr : Q.round = 2) : ∃ P ns cts known, Static c s x P ∧ Idle P ∧
    KeysUp c x P ns cts Q.rc ρ.rid Q.th Q.pk Q.rk ∧ Seeds c x P Q.th Q.seeds ∧ Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i Q.pk Q.rk) known ∧
    ((alone (c.U.par P.hd) P.i).step P.ω P.t (.join P.i ⟨fun _ => true, known, P.share⟩)).1 = .msg u ∧
    Q = { P with
      pk := Q.pk, rk := Q.rk, seeds := Q.seeds, rid := some ρ.rid, rc := Q.rc, th := Q.th, sk := Q.sk, round := 2
      t := ((alone (c.U.par P.hd) P.i).step P.ω P.t (.join P.i ⟨fun _ => true, known, P.share⟩)).2 } ∧ ρ = { P := eraseP Q, rid := ρ.rid } := by
  have no : ∀ {P : RProc K} {m ρ}, Core c s x P m ρ → P.round + 1 ≠ 2 := fun h0 e => by have := h0.pr.round; omega
  cases h with
  | first st id ku hr' sd fe hm sk Q hQ => subst hQ; exact ⟨_, _, _, _, st, id, ku, sd, fe, hm, rfl, rfl⟩
  | run h0 _ _ Q hQ | pass h0 _ _ _ _ Q hQ | storedR h0 _ _ _ _ _ Q hQ | seed h0 _ _ _ _ _ _ _ _ Q hQ | tz h0 _ _ _ _ _ _ _ Q hQ
  | tee h0 _ _ _ _ _ _ Q hQ | loaded h0 _ _ _ _ _ _ Q hQ | storedK h0 _ _ _ _ _ _ Q hQ => subst hQ; exact (no h0 hr).elim

noncomputable def okOf (R : Par) (r : Nat) (i : Id) : Id → Bool :=
  match R.lst r with
  | some ⟨some _, snd, rcv, _⟩ => if i ∈ rcv then fun j => decide (j ∈ snd ∧ j ≠ i) else fun _ => false
  | _ => fun _ => false
theorem RunChecked.ok {r : Reply} (h : RunChecked c x P r) : r.prv.ok = okOf (c.U.par P.hd) (P.t.tr P.i).length P.i := by
  unfold RunChecked at h; unfold okOf
  split
  · rename_i el
    rw [el] at h; dsimp only at h
    split
    · rename_i o; rw [if_pos o] at h; exact funext h.1
    · rename_i o; rwa [if_neg o] at h
  · rename_i ne
    split at h
    · rename_i el; exact absurd el (ne _ _ _ _)
    · exact h
theorem Got.prev (so : Sound x) {r r' : RReply} {sum sum' rc rc' th} (g : Got c x P r sum rc th) (g' : Got c x Q r' sum' rc' th) : P.th = Q.th :=
  (PCall.view.inj (g.hth.inj so g'.hth)).1
theorem Got.com (so : Sound x) {r r' : RReply} {sum sum' rc rc' th} (g : Got c x P r sum rc th) (g' : Got c x Q r' sum' rc' th) :
    rc = rc' ∧ r.x.com.sum = r'.x.com.sum ∧ r.x.com.ents = r'.x.com.ents ∧ r.x.com.word = r'.x.com.word := by
  obtain ⟨a1, a2, a3, a4⟩ := Common.mk.inj (PCall.view.inj (g.hth.inj so g'.hth)).2
  exact ⟨(List.cons.inj a4).1, a1, a2, a3⟩
theorem Got.same (so : Sound x) {r r' : RReply} {sum sum' rc rc' th} (g : Got c x P r sum rc th) (g' : Got c x Q r' sum' rc' th)
    (e1 : Q.hd = P.hd) (e2 : Q.i = P.i) (e3 : Q.round = P.round) : ∀ ok, ({ r.x.prv with ok := ok } : Priv) = { r'.x.prv with ok := ok } := by
  cases (g.com so g').1
  obtain ⟨z, b2, b3⟩ := g.rcpt; obtain ⟨z', d2, d3⟩ := g'.rcpt
  rw [e1, e2, e3] at d3
  have := so.inj _ _ _ _ rfl rfl b2 d2 (Option.some.inj (b3.symm.trans d3))
  obtain ⟨f1, f2, f3, _, f5, f6⟩ := Priv.mk.inj (Part.later.inj (KCall.rcpt.inj (Call.key.inj this).2).1).1
  exact fun _ => by dsimp only; rw [f1, f2, f3, f5, f6]
theorem Dithers.fn {b : ISt K} {rid salt ω ω'} (h : Dithers b P rid salt ω) (h' : Dithers b Q rid salt ω') (e2 : Q.i = P.i)
    (e : P.seeds.map b.name = Q.seeds.map b.name) : ω = ω' := by
  obtain ⟨bs, rfl, a2, a3⟩ := h; obtain ⟨bs', rfl, b2, b3⟩ := h'
  have ln : P.seeds.length = Q.seeds.length := by simpa using congrArg List.length e
  refine congrArg omOf (List.ext_getElem (by omega) fun l a a' => ?_)
  have p := a3 l _ _ (List.getElem?_eq_getElem (a2 ▸ a)) (List.getElem?_eq_getElem a)
  have q := b3 l _ _ (List.getElem?_eq_getElem (b2 ▸ a')) (List.getElem?_eq_getElem a')
  have n := congrArg (·[l]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem (a2 ▸ a), List.getElem?_eq_getElem (b2 ▸ a'), Option.map_some, Option.some.injEq] at n
  rw [← n, e2] at q; exact Option.some.inj (p.symm.trans q)
theorem Drawn.fn {b : ISt K} {rid th r wd sd sd' ω ω'} (h : Drawn b P rid th r wd sd ω) (h' : Drawn b Q rid th r wd sd' ω')
    (e1 : Q.hd = P.hd) (e2 : Q.i = P.i) (e3 : Q.ω = P.ω) (e4 : b.name P.sv = b.name Q.sv) (e5 : P.seeds.map b.name = Q.seeds.map b.name) :
    ω = ω' ∧ sd.map b.name = sd'.map b.name := by
  unfold Drawn at h h'
  rw [e1, e2, e3, ← e4] at h'
  split at h
  · rename_i o; rw [if_pos o] at h'
    obtain ⟨d, z, rfl, _, a3, a4, rfl⟩ := h; obtain ⟨d', z', rfl, _, b3, b4, rfl⟩ := h'
    rw [b3, ← a3] at b4
    exact ⟨by rw [Option.some.inj (a4.symm.trans b4)], congrArg some (a3.trans b3.symm)⟩
  · rename_i o; rw [if_neg o] at h'
    refine ⟨?_, by rw [h.1, h'.1]⟩
    have a := h.2; have a' := h'.2
    cases wd with
    | salt t =>
      dsimp only at a a'
      split at a
      · rename_i k; rw [if_pos k] at a'; exact a.fn a' e2 e5
      · rename_i k; rw [if_neg k] at a'; exact a.trans a'.symm
    | _ => exact a.trans a'.symm
theorem zipIdx_names {α β γ : Type} (f : α → β) (g : β × Nat → γ) {l l' : List α} (h : l.map f = l'.map f) :
    l.zipIdx.map (fun e => g (f e.1, e.2)) = l'.zipIdx.map fun e => g (f e.1, e.2) := by
  have : ∀ l : List α, l.zipIdx.map (fun e => g (f e.1, e.2)) = (l.map f).zipIdx.map g := fun l => by
    rw [List.zipIdx_map, List.map_map]; rfl
  rw [this, this, h]
theorem planD_congr {b : ISt K} {rid} (e : P.seeds.map b.name = Q.seeds.map b.name) (e1 : Q.i = P.i) (e2 : saltOf Q = saltOf P) :
    planD b P rid = planD b Q rid := by
  unfold planD; rw [e1, e2]
  exact zipIdx_names b.name (fun t => (((t.1, .dither rid (saltOf P) P.i t.2), .b P.i (Fin.ofNat 64 t.2)) : GK K × Sl)) e
theorem planB_congr {b : ISt K} (t : Twin c.U b P Q) (e1 : ρ.seed.map b.name = ρ'.seed.map b.name) (e2 : ρ.P = eraseP P) (e3 : ρ'.P = eraseP Q)
    (e4 : ρ.rid = ρ'.rid) : planB b ρ = planB b ρ' := by
  unfold planB
  rw [e2, e3, ← e4]
  cases h : ρ.seed <;> cases h' : ρ'.seed <;> rw [h, h'] at e1
  · dsimp only
    rw [show (eraseP Q).round = (eraseP P).round from t.more.1,
      planD_congr (P := eraseP P) (Q := eraseP Q) t.seeds t.eqs.2.1 (by unfold saltOf eraseP; dsimp only; rw [t.more.2.2.1, t.eqs.2.1])]
  · cases e1
  · cases e1
  · dsimp only; rw [Option.some.inj e1]; exact congrArg (fun i => [((b.name _, KCall.wide), Sl.b i 0)]) t.eqs.2.1.symm
theorem Twin.form {b : ISt K} (t : Twin c.U b P Q) :
    ∃ a1 a2 a3 a4 a5 a6, Q = { P with pk := a1, sv := a2, sk := a3, cts := a4, rk := a5, seeds := a6 } := ⟨_, _, _, _, _, _, t.rest⟩

end E2E.TR
