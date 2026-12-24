import Model.TR.AvP
import Model.TR.Ideal
import Model.TR.TwB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ₀ : Sh K} {z z₀ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' ρ₀ : Rec K} {cur : Option (RProc K)} {u u₀ : Msg} {P' : Proc} {h : Nat}

structure Rep (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (ρ : Rec K) (z₀ : RW K) (h : Nat) (u : Msg) (w : IW)
    (P₁ : Proc) : Prop where
  procs : w.1.procs = z₀.w.1.procs.set h P₁
  eng : ∃ ω₀ p₀ t₀ ω' p' t', z₀.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω₀, p₀, t₀)) ∧
    w.2.2.2 = z₀.w.2.2.2.set (σ.num ρ.rid) (some (c.U.par P.hd, ω', p', t')) ∧ Agree P.i ω₀ p₀ t₀ ω' p' t' ∧
    (∀ e ∈ planB x.1 ρ, p'.b P.i = true ∧ ∃ v, look z.Γ e.1 = some v ∧ Has e.2 ω' v) ∧
    if P.hd.kind = .batch ∧ P.round = 4 ∧ P.i ∈ (c.U.par P.hd).D then
      P.cs = none ∧ ∃ J, u.seeds = (audOf (c.U.par P.hd) (csOf P)).map (view (c.U.par P.hd).C ω' P.i J).blk else u.seeds = []
  world : w.1 = { z₀.w.1 with procs := w.1.procs, tags := w.1.tags, kgs := w.1.kgs, bats := w.1.bats, blocks := w.1.blocks } ∧
    w.2.2.1 = z₀.w.2.2.1 ∧ w.2.1 = { z₀.w.2.1 with out := w.2.1.out }
  tags : ∀ g ∈ z₀.w.1.tags, g ∈ w.1.tags
  vault : ∀ a j, (a, j) ≠ (σ.num ρ.rid, P.i) → w.2.1.out a j = z₀.w.2.1.out a j
  kgs : w.1.kgs = z₀.w.1.kgs ∨ (σ.num ρ.rid ∉ z₀.w.1.kgs ∧ w.1.kgs = z₀.w.1.kgs ++ [σ.num ρ.rid] ∧ ρ.rid ∈ s.kgs)
  bats : (w.1.bats = z₀.w.1.bats ∧ w.1.blocks = z₀.w.1.blocks) ∨ (σ.num ρ.rid ∉ z₀.w.1.bats ∧ w.1.bats = σ.num ρ.rid :: z₀.w.1.bats ∧
    w.1.blocks = z₀.w.1.blocks + P.hd.K / 4 ∧ ρ.rid ∈ s.bats)
  cur : ∀ z₁ : RW K, z₁.w = w → Cur c s x σ z₁ P ρ.rid P₁
  logged : ∀ z₁ : RW K, z₁.w = w → ∀ e ∈ ρ.tl, Logged z₁ (σ.num ρ.rid) e.1 P.i e.2 (csOf P) (tval (P.at c.U).f e.1 u.ent e.2)
def Res (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (ρ : Rec K) (z₀ : RW K) (h : Nat) (u : Msg) (c' : Om)
    (y : Reply) : Prop := ∃ w P₁, Rep c s x σ z P ρ z₀ h u w P₁ ∧ Steps c (.pure c') z₀.w.1 z₀.w.2 (.reply h y) (.out (.msg u)) w.1 w.2

theorem av_blk_om (C C' : Id → Bool) (i : Id) (J J' : Join) {bs : List Big} {a : Nat} (ha : a < 64) {v : Big} (hv : bs[a]? = some v) {ω : Om}
    (h : ∀ y, ω.2.2 (i, ⟨a, ha⟩, y) = v.2.2.2 y) : (view C (omOf bs) i J).blk a = (view C' ω i J').blk a := by
  funext n k; unfold view; dsimp only; split
  · rw [h]; simp [omOf, hv]
  · rfl
theorem av_lst {R : Par} {r nm snd rcv len} (h : R.lst r = some ⟨some nm, snd, rcv, len⟩) : pre nm = true ∧ 1 ≤ r ∧ ∀ f v j, tval f nm v j = v := by
  have : R.k ≠ 0 := by unfold Par.k; split <;> omega
  unfold Par.lst Par.lstP at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals exact ⟨rfl, by omega, fun _ _ _ => rfl⟩
theorem av_newTags (R : Par) (i : Id) (tr : List Reply) {J : Join} (hl : J.link = fun _ => true) (u : Msg) {g : Tag}
    (h : g ∈ (alone R i).newTags J0 i tr {}) : pre g.nm = true ∧ (∀ f v j, tval f g.nm v j = v) ∧
      (⟨g.nm, i, g.j, tr.map (·.com), u.ent⟩ : Tag) ∈ R.newTags J i tr u := by
  rw [alone_newTags] at h
  unfold Par.newTags at h ⊢
  split at h
  · rename_i nm snd rcv len e
    split at h
    · rename_i q
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      rw [if_pos q]
      exact ⟨(av_lst e).1, (av_lst e).2.2, List.mem_map.2 ⟨j, by rw [hl]; exact hj, rfl⟩⟩
    · cases h
  · cases h
theorem av_seeds (R : Par) (v : View) (k : Vec) (i : Id) (tr : List Reply) :
    if R.kind = .batch ∧ tr.length = 2 ∧ i ∈ R.D then (R.send v k i tr).seeds = (audOf R (tr.map (·.com))).map v.blk
    else (R.send v k i tr).seeds = [] := by
  split
  · rename_i q
    have := k_batchL q.1
    unfold Par.send audOf; rw [if_neg (by rw [q.1]; nofun)]
    by_cases p : R.pk
    · rw [if_pos p, if_pos p]; unfold Par.sendP; dsimp only
      rw [if_neg (by omega), if_pos (by omega)]; exact if_pos q.2
    · rw [if_neg p, if_neg p]; unfold Par.sendKB; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact if_pos q
  · rename_i q; exact (send_seeds k tr).resolve_right fun g => q ⟨g.1, g.2.2.1, g.2.1⟩
theorem PartySlot.logged {rid} (S : PartySlot c x σ z P₀ rid σ₀ z₀ h P') {nm i j cs v} (g : Logged z (σ.num rid) nm i j cs v) :
    Logged z₀ (σ.num rid) nm i j cs v := by
  unfold Logged at *; split
  · rename_i e; rw [if_pos e] at g
    obtain ⟨_, _, _, _, _, _, _, _, a1, a2, A, _⟩ := S.eng
    obtain ⟨R, ω, p, t, b1, b2⟩ := g
    cases a1.symm.trans b1
    exact ⟨_, _, _, _, by rw [a2]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 a1).1, A.tags _ b2⟩
  · rename_i e; rw [if_neg e] at g; rw [S.world.1]; exact g
structure Blocks (c : Cx) (x : SB K) (z : RW K) (P₀ : RProc K) (ρ : Rec K) (ω c' : Om) : Prop where
  new : planB x.1 ρ ≠ [] → (P₀.hd.kind = .batch ∧ P₀.t.tr P₀.i = []) ∨ (P₀.hd.kind = .keygen ∧ (P₀.t.tr P₀.i).length = 21)
  has : ∀ e ∈ planB x.1 ρ, ∃ a v, e.2 = .b P₀.i a ∧ look z.Γ e.1 = some v ∧ Has e.2 c' v
  beq : (P₀.hd.kind = .batch ∧ P₀.t.tr P₀.i = []) ∨ (P₀.hd.kind = .keygen ∧ (P₀.t.tr P₀.i).length = 21) → ∀ (ω' : Om) J J',
    (∀ a, ω'.2.2 (P₀.i, a) = c'.2.2 (P₀.i, a)) →
      BEq (c.U.par P₀.hd) P₀.i (view (alone (c.U.par P₀.hd) P₀.i).C ω P₀.i J) (view (c.U.par P₀.hd).C ω' P₀.i J')
  old : P₀.hd.kind = .batch → P₀.t.tr P₀.i ≠ [] → ω = P₀.ω
structure RunStep (c : Cx) (x : SB K) (σ : Sh K) (z z₀ : RW K) (P₀ : RProc K) (ρ : Rec K) (ω : Om) (y : Reply) (c' ω₀ : Om) (p : Pin)
    (t : RunSt) (J J' : Join) : Prop where
  eng : z₀.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P₀.hd, ω₀, p, t))
  join : P₀.t.join P₀.i = some J ∧ t.join P₀.i = some J' ∧ J'.link = (fun _ => true) ∧ J'.key = P₀.share ∧ J.key = P₀.share
  pin : ∀ y, Reads P₀.i (fun _ => .inl ()) y → p.s y = true
  live : t.dead P₀.i = false ∧ t.tr P₀.i = P₀.t.tr P₀.i
  nob : P₀.hd.kind ≠ .batch → p.b P₀.i = false
  seq : SEq (c.U.par P₀.hd) P₀.i J.known (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J').s
  seq' : SEq (c.U.par P₀.hd) P₀.i (view (alone (c.U.par P₀.hd) P₀.i).C ω P₀.i J).s (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J').s
  beq : P₀.hd.kind = .batch ∨ (P₀.hd.kind = .keygen ∧ (P₀.t.tr P₀.i).length = 21) →
    BEq (c.U.par P₀.hd) P₀.i (view (alone (c.U.par P₀.hd) P₀.i).C ω P₀.i J) (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J')
  plan : ∀ e ∈ planB x.1 ρ, (p.need (c.U.par P₀.hd) t (.reply P₀.i y)).b P₀.i = true ∧ ∃ v, look z.Γ e.1 = some v ∧ Has e.2 (p.merge ω₀ c') v
  real : stepOf c P₀ ω y = (alone (c.U.par P₀.hd) P₀.i).emit ω P₀.t J P₀.i (P₀.t.tr P₀.i ++ [y])
  lt : (P₀.t.tr P₀.i).length < (c.U.par P₀.hd).stop P₀.i
  ideal : (c.U.par P₀.hd).step (p.merge ω₀ c') t (.reply P₀.i y) = (c.U.par P₀.hd).emit (p.merge ω₀ c') t J' P₀.i (P₀.t.tr P₀.i ++ [y])
theorem av_step (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) (V : Prev c s x P₀ u₀ ρ₀ P ρ)
    (S : PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P') (hcs : P₀.cs = none) {y : Reply} {ω c' : Om} (ck : RunChecked c x P₀ y)
    (nq : (stepOf c P₀ ω y).1 ≠ .quiet) (nc : ∀ j, (stepOf c P₀ ω y).1 ≠ .complaint j) (Bl : Blocks c x z P₀ ρ ω c') :
    ∃ ω₀ p t J J', RunStep c x σ z z₀ P₀ ρ ω y c' ω₀ p t J J' := by
  have I := D.inv; have sy := I.says V.core; have st := sy.static
  obtain ⟨_, _, _, ω₀, p, t, J, J', a0, a1, _, a2, a3, a4, a5, a6, a7, a8⟩ := S.eng
  have a1 : z₀.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P₀.hd, ω₀, p, t)) := by
    rw [a1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 a0).1
  obtain ⟨b1, b2, b3⟩ := a8 hcs
  obtain ⟨J₁, c1, _, c3, c4, c6⟩ := step_alone_inv ω P₀.t y nq nc
  cases a2.symm.trans c1
  obtain ⟨J₁, d1, _, d3, _⟩ := sy.join
  cases a2.symm.trans d1
  have ag : Agree P₀.i ω₀ p t (p.merge ω₀ c') p t :=
    av_merge_agree (fun _ h => h) (fun _ h => .inl h) id (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ h => h) (by rw [a3]; simp)
  have sq : SEq (c.U.par P₀.hd) P₀.i J.known (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J').s := by rw [ag.view_s _ a4 a6]; exact a7
  have sq' : SEq (c.U.par P₀.hd) P₀.i (view (alone (c.U.par P₀.hd) P₀.i).C ω P₀.i J).s (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J').s :=
    fun l a b us => ⟨((view_alone _ _ l a b us).1).trans (sq l a b us).1, ((view_alone _ _ l a b us).2).trans (sq l a b us).2⟩
  have mg : p.b P₀.i = false → ∀ u, (p.merge ω₀ c').2.2 (P₀.i, u) = c'.2.2 (P₀.i, u) := fun h u => by simp [Pin.merge, h]
  have nw : (P₀.hd.kind = .batch ∧ P₀.t.tr P₀.i = []) ∨ (P₀.hd.kind = .keygen ∧ (P₀.t.tr P₀.i).length = 21) → p.b P₀.i = false := fun q => by
    rw [if_neg fun g => q.elim (fun q => g.2 q.2) fun q => by rw [q.1] at g; cases g.1] at b3; exact b3
  have bq : P₀.hd.kind = .batch ∨ (P₀.hd.kind = .keygen ∧ (P₀.t.tr P₀.i).length = 21) →
      BEq (c.U.par P₀.hd) P₀.i (view (alone (c.U.par P₀.hd) P₀.i).C ω P₀.i J) (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J') := fun q => by
    by_cases e : P₀.hd.kind = .batch ∧ P₀.t.tr P₀.i ≠ []
    · rw [if_pos e] at b3
      rw [Bl.old e.1 e.2]; unfold BEq
      rw [av_view_blk (ω := ω₀) _ J' fun u => by simp [Pin.merge, b3.1]]; exact b3.2
    · have q' := q.imp_left fun k => And.intro k (byContradiction fun n => e ⟨k, n⟩)
      exact Bl.beq q' _ _ _ (mg (nw q'))
  refine ⟨ω₀, p, t, J, J', a1, ⟨a2, a3, a4, a5, d3⟩, a6, ⟨b1, b2⟩, fun k => by rw [if_neg fun q => k q.1] at b3; exact b3, sq, sq', bq,
    fun e he => ?_, c6, c3, ?_⟩
  · have q := Bl.new (List.ne_nil_of_mem he)
    obtain ⟨a, v, e1, e2, e3⟩ := Bl.has e he
    refine ⟨?_, v, e2, by rw [e1] at e3 ⊢; exact fun n => (mg (nw q) _).trans (e3 n)⟩
    rcases q with q | q
    · simp [Pin.need, Setup.par, q.1]
    · simp [Pin.need, b2, q.2]
  · rw [← b2] at c3 c4 ⊢
    refine step_run _ t J' y y.com.ents a3 b1 c3 ?_ fun nm snd rcv len el hi j hj ne _ hC => ⟨by rw [a4], ?_⟩
    · rw [a5, ← send_congr st.ok st.place sq' _ _ fun k _ => bq (.inl k), ← d3]; exact c4
    · unfold RunChecked at ck
      rw [b2] at el ⊢; rw [el] at ck; dsimp only at ck; rw [if_pos hi] at ck
      have hj' : j ∈ others c.U P₀ := av_others.2 ⟨(lst_sub el).1 hj, ne⟩
      have := S.logged (D.logged hx nb V (by
        have := V.round; have := sy.round; rw [csOf_none hcs, List.length_map] at this; have := (av_lst el).2.1; omega) hj' hC
        (ck.2 j hj ne (av_nonval I V.core hj' hC)))
      unfold Logged at this; rw [if_pos (av_lst el).1, csOf_none hcs] at this
      obtain ⟨_, _, _, _, g1, g2⟩ := this
      cases a1.symm.trans g1; exact g2
theorem RunStep.agree {ω y c' ω₀ p t J J'} (S : RunStep c x σ z z₀ P₀ ρ ω y c' ω₀ p t J J') {l tr} :
    Agree P₀.i ω₀ p t (p.merge ω₀ c') (p.need (c.U.par P₀.hd) t (.reply P₀.i y)) { t with tr := upd t.tr P₀.i tr, tags := l ++ t.tags } :=
  av_merge_agree (fun y h => by simp [Pin.need, h]) (fun y h => by
      simp only [Pin.need, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.imp_right fun ⟨J₁, a, b⟩ => by cases S.join.2.1.symm.trans a; exact av_keys_true S.join.2.2.1 ▸ b)
    (fun h => by simp [Pin.need, h]) (fun j e => ⟨by simp [Pin.need, e], rfl, av_upd_ne _ _ e, rfl⟩) (fun _ h => List.mem_append_right _ h)
    (by simp [S.join.2.1])
theorem PartySlot.up {rid} (S : PartySlot c x σ z P₀ rid σ₀ z₀ h P') : Up z₀.w.1 h (σ.num rid) (fun _ => σ.num rid) P' P₀.cs :=
  ⟨S.proc.2, S.live.1, S.alike.2.2.2.2.2.1, S.live.2.1⟩
theorem av_run (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) (V : Prev c s x P₀ u₀ ρ₀ P ρ)
    (T : PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P') (hcs : P₀.cs = none) {y : Reply} {ω c' : Om} {th sk} (ck : RunChecked c x P₀ y)
    (hm : (stepOf c P₀ ω y).1 = .msg u) (Bl : Blocks c x z P₀ ρ ω c')
    (eP : P = { P₀ with th := th, ω := ω, t := (stepOf c P₀ ω y).2, sk := sk, round := P₀.round + 1 })
    (tl : ρ.tl = ((alone (c.U.par P₀.hd) P₀.i).newTags J0 P₀.i (P.t.tr P₀.i) {}).map fun g : Tag => (g.nm, g.j)) :
    Res c s x σ z P ρ z₀ h u c' y := by
  have I := D.inv; have sy := I.says V.core; have st := sy.static
  obtain ⟨ω₀, p, t, J, J', S⟩ := av_step D hx nb V T hcs ck (by rw [hm]; nofun) (by rw [hm]; nofun) Bl
  obtain ⟨l1, l2, _, l4, l5, l6⟩ := T.live
  rw [S.real] at hm eP
  obtain ⟨m1, m2, m3⟩ := emit_msg hm
  rw [m3] at eP
  have em : (c.U.par P₀.hd).send (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J') J'.key P₀.i (P₀.t.tr P₀.i ++ [y]) = u := by
    rw [m1, S.join.2.2.2.1, S.join.2.2.2.2]; exact (send_congr st.ok st.place S.seq' _ _ fun k _ => S.beq (.inl k)).symm
  have sp : (c.U.par P₀.hd).step (p.merge ω₀ c') t (.reply P₀.i y) = (.msg u, { t with
      tr := upd t.tr P₀.i (P₀.t.tr P₀.i ++ [y]), tags := (c.U.par P₀.hd).newTags J' P₀.i (P₀.t.tr P₀.i ++ [y]) u ++ t.tags }) := by
    rw [S.ideal]; unfold Par.emit; dsimp only; rw [if_neg m2, em]
  have ln := (List.getElem?_eq_some_iff.1 S.eng).1
  have a3 : P'.i = P₀.i := T.alike.2.2.1
  have rd := sy.round; rw [csOf_none hcs, List.length_map] at rd
  have nf := D.nofin hx
  subst eP
  refine ⟨(z₀.w.1, z₀.w.2.1, z₀.w.2.2.1, z₀.w.2.2.2.set (σ.num ρ.rid) (after1 (c.U.par P₀.hd) ω₀ c' p t (.reply P₀.i y))), P', ?_,
    a3 ▸ steps_msg (hcs ▸ T.up) S.eng (by rw [a3, sp])⟩
  unfold after1; rw [sp]
  have cs : ∀ (a b d e f), csOf { P₀ with th := a, ω := b, t := { P₀.t with tr := upd P₀.t.tr P₀.i (P₀.t.tr P₀.i ++ [y]), tags := d }, sk := e, round := f } =
      (P₀.t.tr P₀.i ++ [y]).map (·.com) := fun _ _ _ _ _ => by rw [csOf_none (by exact hcs)]; dsimp only; rw [av_upd]
  refine { procs := av_set_self T.proc.2, eng := ⟨ω₀, p, t, _, _, _, S.eng, rfl, S.agree, S.plan, ?_⟩, world := ⟨rfl, rfl, rfl⟩
           tags := fun g h => h, vault := fun a j h => rfl, kgs := .inl rfl, bats := .inl ⟨rfl, rfl⟩
           cur := fun z₁ ez => ?_, logged := fun z₁ ez e he => ?_ }
  · have := av_seeds (c.U.par P₀.hd) (view (c.U.par P₀.hd).C (p.merge ω₀ c') P₀.i J') J'.key P₀.i (P₀.t.tr P₀.i ++ [y])
    rw [em] at this; rw [cs]; dsimp only
    split <;> rename_i q
    · rw [if_pos ⟨q.1, by simp; omega, q.2.2⟩] at this; exact ⟨hcs, J', this⟩
    · rwa [if_neg fun g => q ⟨g.1, by have := g.2.1; simp at this; omega, g.2.2⟩] at this
  · obtain ⟨_, _, _, _, _⟩ := z₁; dsimp only at ez; subst ez
    refine ⟨T.alike, T.key, ⟨_, _, _, J, J', List.getElem?_set_self ln, S.join.1, S.join.2.1, S.join.2.2.1, S.join.2.2.2.1,
      fun y r => (S.agree (l := []) (tr := [])).s y (S.pin y r) |>.1, S.seq, fun _ _ => ⟨S.live.1, by simp only [av_upd], ?_⟩⟩,
      fun h => absurd hcs h, fun _ => ⟨l1, l2, fun h => absurd hcs h, l4, l5, l6⟩, fun h => absurd h nf⟩
    dsimp only
    by_cases k : P₀.hd.kind = .batch
    · rw [if_pos k]; exact ⟨by simp [Pin.need, Setup.par, k], S.beq (.inl k)⟩
    · rw [if_neg k]
      have : ¬ 21 ≤ (t.tr P₀.i).length := fun q => by
        have l := S.lt; rw [S.live.2] at q
        cases kk : P₀.hd.kind
        · rw [tw_stop_keygen kk] at l m2; exact m2 ⟨by simp; omega, keeps_kg kk _⟩
        · exact k kk
        · rw [tw_stop_reshare kk] at l; split at l <;> omega
      simp [Pin.need, S.nob k, Setup.par, k, this]
  · rw [tl] at he; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    dsimp only at hg; rw [av_upd] at hg
    have := av_newTags _ _ _ S.join.2.2.1 u hg
    unfold Logged; rw [if_pos this.1, this.2.1, cs, ez]
    exact ⟨_, _, _, _, List.getElem?_set_self ln, List.mem_append_left _ this.2.2⟩

end E2E.TR
