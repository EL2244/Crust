import Model.TR.AvQ
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ₀ : Sh K} {z z₀ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' ρ₀ : Rec K} {cur : Option (RProc K)} {u u₀ : Msg} {P' : Proc} {h : Nat}
attribute [local irreducible] valV readLong form syms

theorem av_kg_room (I : Inv0 c cur s x σ z) {rid} (hk : rid ∈ s.kgs) (hn : σ.num rid ∉ z.w.1.kgs) : z.w.1.kgs.length < c.cap.kg := by
  obtain ⟨a1, _, a3, a4⟩ := I.kgs
  have := av_sum_le (fun _ => 1) (l := σ.num rid :: z.w.1.kgs) (t := s.kgs.map σ.num) (List.nodup_cons.2 ⟨hn, a1⟩) fun a ha =>
    (List.mem_cons.1 ha).elim (fun e => e ▸ List.mem_map_of_mem hk) fun q => let ⟨r, b, _, e⟩ := a4 a q; e ▸ List.mem_map_of_mem b
  have one : ∀ u : List Nat, (u.map fun _ => 1).sum = u.length := fun u => by induction u <;> simp_all <;> omega
  rw [one, one, List.length_cons, List.length_map] at this; omega
theorem av_blk_room (I : Inv0 c cur s x σ z) {rid} (t : Two σ Q rid) (hk : rid ∈ s.bats) (hn : σ.num rid ∉ z.w.1.bats) :
    z.w.1.blocks + Q.hd.K / 4 ≤ c.cap.blk := by
  obtain ⟨a1, _, a3, _, kOf, a5, a6, a7, a8⟩ := I.bats
  have := av_sum_le kOf (l := σ.num rid :: z.w.1.bats) (t := s.bats.map σ.num) (List.nodup_cons.2 ⟨hn, a1⟩) fun a ha =>
    (List.mem_cons.1 ha).elim (fun e => e ▸ List.mem_map_of_mem hk) fun q => let ⟨r, b, e⟩ := a8 a q; e ▸ List.mem_map_of_mem b
  rw [List.map_cons, List.sum_cons, a7 Q rid t hk, List.map_map, ← a6] at this
  have e : (kOf ∘ σ.num) = fun r => kOf (σ.num r) := rfl
  rw [e, ← a5] at this; omega
theorem PartySlot.at (I : Inv0 c cur s x σ z) (co : Core c s x P₀ u₀ ρ₀) (T : PartySlot c x σ z P₀ ρ₀.rid σ₀ z₀ h P') (nr : P₀.hd.kind ≠ .reshare) (n th) :
    P'.at c.W n th = ⟨n, P₀.i, (c.U.par P₀.hd).S, (c.U.par P₀.hd).f, (c.U.par P₀.hd).C, fun _ => true, th⟩ ∧
      (P₀.at c.U).G = (c.U.par P₀.hd).S ∧ (P₀.at c.U).f = (c.U.par P₀.hd).f := by
  obtain ⟨_, a2, a3, _, _, _, a7⟩ := T.alike
  have k : P'.hd.kind = P₀.hd.kind := by rw [a2]; rfl
  unfold Proc.at RProc.at; dsimp only
  rw [k, a3, a7, a2, av_parI I co, if_neg nr, if_neg nr]; exact ⟨rfl, rfl, rfl⟩
theorem av_ptag {n i G f C cs nm} {y : Id → Vec} {e} (hG : (P.at c.U).G = G) (hi : P.i = i) (he : e ∈ toG c.U P nm) :
    e.1 = nm ∧ (⟨n, nm, i, e.2, (cs, none), y e.2⟩ : PTag) ∈ (⟨n, i, G, f, C, fun _ => true, (cs, none)⟩ : At).mkTags nm y := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  have hj := List.mem_filter.1 hj
  exact ⟨rfl, List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hG ▸ hj.1, by simpa [hi] using hj.2⟩, rfl⟩⟩
theorem av_pass (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) (V : Prev c s x P₀ u₀ ρ₀ P ρ)
    (T : PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P') (hcs : P₀.cs = none) {y : Reply} {ω c' : Om} {th sk o cs fst v} (ck : RunChecked c x P₀ y)
    (hm : (stepOf c P₀ ω y).1 = .pass o cs fst) (Bl : Blocks c x z P₀ ρ ω c') (nr : P₀.hd.kind ≠ .reshare)
    (hv : if P₀.hd.kind = .keygen then ρ.rid ∈ s.kgs ∧ v = fst else ρ.rid ∈ s.bats ∧ v = form c.E o P₀.share.sec (.load (rhoAt P₀.hd.kh) P₀.hd.K))
    (eP : P = next { P₀ with t := (stepOf c P₀ ω y).2, out := o } cs th v sk)
    (tl : ρ.tl = if P₀.hd.kind = .keygen then [] else toG c.U P₀ .load) :
    Res c s x σ z P ρ z₀ h (if P₀.hd.kind = .keygen then { sum := v } else { ent := v }) c' y := by
  have I := D.inv; have sy := I.says V.core; have st := sy.static
  obtain ⟨ω₀, p, t, J, J', S⟩ := av_step D hx nb V T hcs ck (by rw [hm]; nofun) (by rw [hm]; nofun) Bl
  obtain ⟨l1, l2, _, l4, l5, l6⟩ := T.live
  rw [S.real] at hm eP
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := emit_pass hm
  rw [m6] at eP
  have eo : (c.U.par P₀.hd).out (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J') P₀.i (P₀.t.tr P₀.i ++ [y]) = o := by
    rw [m4]; exact (out_congr st.ok (fun k => (keeps_S st.ok k st.place).1 m3) S.seq' _).symm
  have l15 : 15 ≤ (P₀.t.tr P₀.i).length ∧ (P₀.hd.kind = .keygen → (P₀.t.tr P₀.i).length = 21) := by
    cases k : P₀.hd.kind
    · rw [tw_stop_keygen k] at m2; simp at m2; exact ⟨by omega, fun _ => m2⟩
    · have a := (tw_stop_ba (R := c.U.par P₀.hd) k P₀.i).1 m3; have b := k_batchL (R := c.U.par P₀.hd) k
      rw [← m2, List.length_append, List.length_singleton] at a
      exact ⟨by rcases b with b | b <;> omega, nofun⟩
    · exact absurd k nr
  have ef : (c.U.par P₀.hd).conv (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J') P₀.i o = fst := by
    rw [m5]; refine (conv_congr st.ok st.place S.seq' (S.beq ?_) _).symm
    cases k : P₀.hd.kind
    · exact .inr ⟨rfl, l15.2 k⟩
    · exact .inl rfl
    · exact absurd k nr
  have sp : (c.U.par P₀.hd).step (p.merge ω₀ c') t (.reply P₀.i y) = (.pass o cs fst, { t with
      tr := upd t.tr P₀.i (P₀.t.tr P₀.i ++ [y]), tags := [] ++ t.tags }) := by
    rw [S.ideal]; unfold Par.emit; dsimp only; rw [if_pos ⟨m2, m3⟩, eo, ef, m1]; rfl
  have ln := (List.getElem?_eq_some_iff.1 S.eng).1
  have a3 : P'.i = P₀.i := T.alike.2.2.1
  have a2 : P'.hd.kind = P₀.hd.kind ∧ P'.hd.K = P₀.hd.K := by rw [T.alike.2.1]; exact ⟨rfl, rfl⟩
  have rd := sy.round; rw [csOf_none hcs, List.length_map] at rd
  have nf := D.nofin hx
  have wk : z₀.w.1.kgs = z.w.1.kgs ∧ z₀.w.1.bats = z.w.1.bats ∧ z₀.w.1.blocks = z.w.1.blocks := by rw [T.world.1]; exact ⟨rfl, rfl, rfl⟩
  have base : ∀ (W : World) (u : Msg), W.procs = z₀.w.1.procs.set h { P' with cs := some cs, sent := v } → u.seeds = [] →
      W = { z₀.w.1 with procs := W.procs, tags := W.tags, kgs := W.kgs, bats := W.bats, blocks := W.blocks } → (∀ g ∈ z₀.w.1.tags, g ∈ W.tags) →
      (W.kgs = z₀.w.1.kgs ∨ (σ.num ρ.rid ∉ z₀.w.1.kgs ∧ W.kgs = z₀.w.1.kgs ++ [σ.num ρ.rid] ∧ ρ.rid ∈ s.kgs)) →
      ((W.bats = z₀.w.1.bats ∧ W.blocks = z₀.w.1.blocks) ∨ (σ.num ρ.rid ∉ z₀.w.1.bats ∧ W.bats = σ.num ρ.rid :: z₀.w.1.bats ∧
        W.blocks = z₀.w.1.blocks + P.hd.K / 4 ∧ ρ.rid ∈ s.bats)) →
      (∀ e ∈ ρ.tl, pre e.1 = false ∧ (⟨σ.num ρ.rid, e.1, P.i, e.2, (cs, none), tval (P.at c.U).f e.1 u.ent e.2⟩ : PTag) ∈ W.tags) →
      Rep c s x σ z P ρ z₀ h u (W, { z₀.w.2.1 with out := upd2 z₀.w.2.1.out (σ.num ρ.rid) P₀.i o }, z₀.w.2.2.1,
        z₀.w.2.2.2.set (σ.num ρ.rid) (after1 (c.U.par P₀.hd) ω₀ c' p t (.reply P₀.i y))) { P' with cs := some cs, sent := v } := by
    intro W u h1 h2 h3 h4 h5 h6 h7
    unfold after1; rw [sp]
    subst eP
    refine { procs := h1, eng := ⟨ω₀, p, t, _, _, _, S.eng, rfl, S.agree, S.plan, by
               rw [if_neg fun q => by have := q.2.1; simp only [next] at this; omega]; exact h2⟩
             world := ⟨h3, rfl, rfl⟩, tags := h4, vault := fun a j h => av_upd2_ne _ _ h, kgs := h5, bats := h6
             cur := fun z₁ ez => ?_, logged := fun z₁ ez e he => by unfold Logged; rw [if_neg (by simp [(h7 e he).1]), ez]; exact (h7 e he).2 }
    obtain ⟨_, _, _, _, _⟩ := z₁; dsimp only at ez; subst ez
    exact ⟨T.alike, T.key, ⟨_, _, _, J, J', List.getElem?_set_self ln, S.join.1, S.join.2.1, S.join.2.2.1, S.join.2.2.2.1,
      fun y r => (S.agree (l := []) (tr := [])).s y (S.pin y r) |>.1, S.seq, fun h => nomatch h⟩, fun _ => av_upd2_self ..,
      fun _ => ⟨l1, rfl, fun _ => rfl, l4, l5, l6⟩, fun h => absurd h nf⟩
  have up := hcs ▸ T.up
  cases k : P₀.hd.kind with
  | reshare => exact absurd k nr
  | keygen =>
    rw [if_pos k] at hv tl; rw [if_pos rfl, hv.2]
    have go := steps_passK (c := c) (v := z₀.w.2.1) (τ := z₀.w.2.2.1) (ω := c') (x := y) up S.eng (by rw [a3, sp]) (a2.1.trans k)
      (by rw [wk.1]; exact (Classical.em _).imp_right (av_kg_room I hv.1))
    rw [← hv.2] at go; rw [← hv.2]
    refine ⟨_, _, base { z₀.w.1.put h { P' with cs := some cs, sent := v } with
      kgs := if σ.num ρ.rid ∈ z₀.w.1.kgs then z₀.w.1.kgs else z₀.w.1.kgs ++ [σ.num ρ.rid] } _ rfl rfl rfl (fun _ h => h) ?_ (.inl ⟨rfl, rfl⟩)
      (fun e he => by rw [tl] at he; cases he), by rw [← a3]; exact go⟩
    dsimp only; split
    · exact .inl rfl
    · exact .inr ⟨‹_›, rfl, hv.1⟩
  | batch =>
    have nk : P₀.hd.kind ≠ .keygen := by rw [k]; nofun
    rw [if_neg nk] at hv tl; rw [if_neg nofun]
    obtain ⟨_, co, _⟩ := D.core
    obtain ⟨Q, t1, _, t3, _⟩ := I.two_of co D.reg.anc
    have eK : P.hd = P₀.hd := V.same.2.1.symm
    have go := steps_passB (c := c) (v := z₀.w.2.1) (τ := z₀.w.2.2.1) (ω := c') (x := y) (e := v) up S.eng (by rw [a3, sp]) (a2.1.trans k)
      (by rw [wk.2.1, wk.2.2, a2.2, ← eK, ← t3]; exact (Classical.em _).imp_right (av_blk_room I t1 hv.1)) (by rw [a3, T.key, T.alike.2.2.2.1, a2.2]; exact hv.2)
    have ea := PartySlot.at I V.core (V.rid ▸ T) nr (σ.num ρ.rid) (cs, none)
    have ep : c.W.par P'.hd = c.U.par P₀.hd := by rw [T.alike.2.1, ← V.rid]; exact av_parI I V.core
    rw [ea.1, ep, a2.2] at go
    refine ⟨_, _, base { z₀.w.1.put h { P' with cs := some cs, sent := v } ((⟨σ.num ρ.rid, P₀.i, (c.U.par P₀.hd).S, (c.U.par P₀.hd).f,
        (c.U.par P₀.hd).C, fun _ => true, (cs, none)⟩ : At).mkTags .load (syms (c.U.par P₀.hd).f v)) with
      bats := if σ.num ρ.rid ∈ z₀.w.1.bats then z₀.w.1.bats else σ.num ρ.rid :: z₀.w.1.bats
      blocks := if σ.num ρ.rid ∈ z₀.w.1.bats then z₀.w.1.blocks else z₀.w.1.blocks + P₀.hd.K / 4 } _ rfl rfl rfl
      (fun _ h => List.mem_append_right _ h) (.inl rfl) ?_ (fun e he => ?_), by rw [a3] at go; exact a3 ▸ go⟩
    · dsimp only; split
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨‹_›, rfl, by rw [eK], hv.1⟩
    · rw [tl] at he
      have := av_ptag (n := σ.num ρ.rid) (f := (c.U.par P₀.hd).f) (C := (c.U.par P₀.hd).C) (cs := cs) (y := syms (c.U.par P₀.hd).f v) ea.2.1 rfl he
      have ef : (P.at c.U).f = (c.U.par P₀.hd).f := by rw [← ea.2.2]; unfold RProc.at; rw [eK]
      rw [this.1, ef, ← V.same.1]; exact ⟨rfl, List.mem_append_left _ this.2⟩
theorem av_post (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (V : Prev c s x P₀ u₀ ρ₀ P ρ) (T : PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P')
    {cs th sk v nm} {y : Reply} {g : Id → Vec} (hcs : P₀.cs = some cs) (l : 16 ≤ cs.length) (nr : P₀.hd.kind ≠ .reshare)
    (eP : P = next P₀ (cs ++ [y.com]) th v sk) (sd : ρ.seed = none) (tl : ρ.tl = toG c.U P₀ nm) (np : pre nm = false)
    (hg : ∀ j, tval (c.U.par P₀.hd).f nm v j = g j)
    (go : Does c z₀.w.2 z₀.w.1 (.reply h y) (.out (.msg { ent := v })) (sentW c z₀.w.1 h (σ.num ρ.rid) P' (cs ++ [y.com]) v nm g)) (c') :
    Res c s x σ z P ρ z₀ h { ent := P.sent } c' y := by
  have I := D.inv
  rw [show P.sent = v by rw [eP]; rfl]
  obtain ⟨l1, _, _, l4, l5, l6⟩ := T.live
  obtain ⟨_, _, _, ω, p, t, J, J', a0, a1, _, a2, a3, a4, a5, a6, a7, _⟩ := T.eng
  have a1 : z₀.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P₀.hd, ω, p, t)) := by
    rw [a1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 a0).1
  have rd := (I.says V.core).round; rw [csOf_some hcs] at rd
  have ea := PartySlot.at I V.core (V.rid ▸ T) nr (σ.num ρ.rid) (cs ++ [y.com], none)
  obtain ⟨_, co, _⟩ := D.core
  have pl : planB x.1 ρ = [] := by
    unfold planB; rw [sd, (I.says co).entry]; exact if_neg (show P.round ≠ 3 by have := V.round; omega)
  have nf := D.nofin hx
  subst eP
  refine ⟨(_, z₀.w.2), { P' with cs := some (cs ++ [y.com]), sent := v }, ?_, go _⟩
  refine { procs := rfl, eng := ⟨ω, p, t, ω, p, t, a1, av_set_self a1, .refl (a3 ▸ nofun : t.join P₀.i ≠ none), by rw [pl]; exact fun _ h => absurd h List.not_mem_nil,
             by rw [if_neg fun q => by have := q.2.1; simp only [next] at this; omega]⟩
           world := ⟨rfl, rfl, rfl⟩, tags := fun _ h => List.mem_append_right _ h, vault := fun _ _ _ => rfl
           kgs := .inl rfl, bats := .inl ⟨rfl, rfl⟩
           cur := fun z₁ ez => ⟨T.alike, ez ▸ T.key, ⟨ω, p, t, J, J', ez ▸ a1, a2, a3, a4, a5, a6, a7, fun h => nomatch h⟩,
             fun _ => ez ▸ T.out (by rw [hcs]; nofun), fun _ => ⟨l1, rfl, fun _ => rfl, l4, l5, l6⟩, fun h => absurd h nf⟩
           logged := fun z₁ ez e he => ?_ }
  rw [tl] at he
  have := av_ptag (n := σ.num ρ.rid) (f := (c.U.par P₀.hd).f) (C := (c.U.par P₀.hd).C) (cs := cs ++ [y.com]) (y := g) ea.2.1 rfl he
  unfold Logged; rw [this.1, if_neg (by simp [np]), ez, show ((next P₀ (cs ++ [y.com]) th v sk).at c.U).f = _ from ea.2.2, hg]
  show (⟨σ.num ρ.rid, nm, P₀.i, e.2, (cs ++ [y.com], none), g e.2⟩ : PTag) ∈
    (P'.at c.W (σ.num ρ.rid) (cs ++ [y.com], none)).mkTags nm g ++ z₀.w.1.tags
  rw [ea.1]; exact List.mem_append.2 (.inl this.2)
theorem av_judge {a a' : At} {tags nm} {pre pre' : Prop} {ok e len e'} (_hC : ∀ j, a.C j = true) (h : a.judge [] nm pre ok e len = .ok e')
    (hp : pre → pre') (eq : a'.i = a.i ∧ a'.G = a.G ∧ a'.f = a.f)
    (ht : ∀ j ∈ a.G, j ≠ a.i → a'.C j = false → a'.link j = true ∧ (⟨a'.n, nm, j, a.i, a'.th, e j⟩ : PTag) ∈ tags) :
    a'.judge tags nm pre' ok e len = .ok e' ∧ e' = e := by
  unfold At.judge at h ⊢
  split at h
  · cases h
  rename_i q
  split at h
  · cases h
  rename_i fa
  split at h
  case isFalse => cases h
  rename_i ft
  cases h
  rw [if_neg (not_not_intro (hp (Classical.not_not.1 q))), eq.1, eq.2.1, eq.2.2, List.filter_eq_nil_iff.2 fun j hj g => ?_]
  · exact ⟨if_pos ft, rfl⟩
  · have g := _root_.of_decide_eq_true g
    have : ok j = true := byContradiction fun n => List.filter_eq_nil_iff.1 fa j hj (decide_eq_true ⟨g.1, fun v => n v.1⟩)
    refine g.2 ⟨this, ?_⟩
    cases hc : a'.C j
    · exact .inr (ht j hj g.1 hc)
    · exact .inl rfl

end E2E.TR
