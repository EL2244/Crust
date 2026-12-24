import Model.TR.AvR
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ₀ : Sh K} {z z₀ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' ρ₀ : Rec K} {cur : Option (RProc K)} {u u₀ : Msg} {P' : Proc} {h : Nat}
attribute [local irreducible] valV readLong form syms

theorem av_planD {b : ISt K} {rid e} : e ∈ planD b P rid ↔
    ∃ a d, P.seeds[a]? = some d ∧ e = ((b.name d, .dither rid (saltOf P) P.i a), .b P.i (Fin.ofNat 64 a)) := by
  unfold planD; rw [List.mem_map]
  exact ⟨fun ⟨⟨d, a⟩, h, e⟩ => ⟨a, d, List.mem_zipIdx_iff_getElem?.1 h, e.symm⟩, fun ⟨a, d, h, e⟩ => ⟨(d, a), List.mem_zipIdx_iff_getElem?.2 h, e.symm⟩⟩
theorem av_K (st : Static c s x P) (k : P.hd.kind = .batch) : nPairs (c.U.par P.hd) ≤ 64 := pairs_le st.ok k
theorem av_planB (B : Base c s x) (co : Core c s x P u ρ) {e} (he : e ∈ planB x.1 ρ) :
    (∃ d, ρ.seed = some d ∧ e = ((x.1.name d, .wide), .b P.i 0)) ∨ (ρ.seed = none ∧ P.round = 3 ∧ P.hd.kind = .batch ∧ ∃ a d, a < 64 ∧
      P.seeds[a]? = some d ∧ e = ((x.1.name d, .dither ρ.rid (saltOf P) P.i a), .b P.i (Fin.ofNat 64 a))) := by
  have sy := B.says co
  unfold planB at he; rw [sy.entry] at he; split at he
  · exact .inl ⟨_, ‹_›, List.mem_singleton.1 he⟩
  · split at he
    · obtain ⟨a, d, g, e⟩ := av_planD.1 he
      obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
      have l : a < P.seeds.length := (List.getElem?_eq_some_iff.1 g).1
      rw [sd.1] at l; split at l
      · rename_i q; have := av_K sy.static q.1; exact .inr ⟨‹_›, ‹_›, q.1, a, d, by omega, g, e⟩
      · cases l
    · cases he
theorem av_seedN (co : Core c s x P u ρ) {d} (e : ρ.seed = some d) : x.1.name d = .der (x.1.name P.sv) (.seed P.th P.i 0) ∧
    (look x.1.priv (x.1.name d, .wide)).isSome := by
  cases co with
  | run _ tk _ _ q | pass _ tk _ _ _ _ q =>
    subst q; dsimp only at e; subst e
    have dr := tk.drawn; unfold Drawn at dr; split at dr
    · obtain ⟨d', _, e, _, a, b, _⟩ := dr; cases e; exact ⟨a, by rw [b]; rfl⟩
    · cases dr.1
  | _ => cases e
theorem av_blocks (I : Inv0 c cur s x σ z) (co : Core c s x P u ρ) (V : Prev c s x P₀ u₀ ρ₀ P ρ) {y sum rc wd ok ω c'}
    (tk : Took c x P₀ ρ.rid y sum rc P.th wd ok ρ.seed ω) (es : P.seeds = P₀.seeds)
    (hd : P₀.hd.kind = .batch → P₀.t.tr P₀.i = [] → Dithers x.1 P ρ.rid (saltOf P) ω)
    (hc : ∀ e ∈ planB x.1 ρ, ∀ v, look z.Γ e.1 = some v → Has e.2 c' v) : Blocks c x z P₀ ρ ω c' := by
  have s0 := I.says V.core; have sy := I.says co
  obtain ⟨e1, e2, _⟩ := V.same
  have rd := s0.round; rw [csOf_none tk.pre, List.length_map] at rd
  have r1 := V.round
  obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
  have dr := tk.drawn; unfold Drawn at dr
  have gd : ∀ {a d q}, P.seeds[a]? = some d → hid q = true → q.isEcho = false → look z.Γ (x.1.name d, q) = look x.1.priv (x.1.name d, q) := fun g hq he => by
    rw [I.same.gam _ _ hq (.inl he), (sd.2 _ _ g).2]; rfl
  have gw : ∀ {d}, ρ.seed = some d → look z.Γ (x.1.name d, .wide) = look x.1.priv (x.1.name d, .wide) := fun g => by
    rw [I.same.gam _ _ rfl, (av_seedN co g).1]; rfl
  have t3 : P.round = 3 → P₀.t.tr P₀.i = [] := fun r => List.length_eq_zero_iff.1 (by omega)
  refine ⟨fun n => ?_, fun e he => ?_, fun q ω' J J' ag => ⟨fun k => ?_, fun k hD a ha => ?_⟩, fun k n => ?_⟩
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n
    rcases av_planB I.base co he with ⟨d, g, _⟩ | ⟨_, r, k, _⟩
    · split at dr
      · exact .inr ‹_›
      · rw [dr.1] at g; cases g
    · exact .inl ⟨e2 ▸ k, t3 r⟩
  · rcases av_planB I.base co he with ⟨d, g, q⟩ | ⟨_, r, k, a, d, _, g, q⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (av_seedN co g).2
      exact ⟨0, v, by rw [q, e1], by rw [q]; exact (gw g).trans hv, hc e he v (by rw [q]; exact (gw g).trans hv)⟩
    · obtain ⟨bs, _, l, w⟩ := hd (e2 ▸ k) (t3 r)
      have hv := (gd g rfl rfl).trans (w a d _ g (List.getElem?_eq_getElem (l ▸ (List.getElem?_eq_some_iff.1 g).1)))
      exact ⟨_, _, by rw [q, e1], by rw [q]; exact hv, hc e he _ (by rw [q]; exact hv)⟩
  · have k : P₀.hd.kind = .keygen := k
    rw [if_pos (q.resolve_left fun g => by rw [k] at g; cases g.1)] at dr
    obtain ⟨d, v, g, _, _, w, rfl⟩ := dr
    have := hc ((x.1.name d, .wide), .b ρ.P.i 0) (by unfold planB; rw [g]; simp) v ((gw g).trans w)
    rw [sy.entry] at this
    exact av_blk_om _ _ _ _ _ (by decide) rfl fun y => (ag _).trans (e1 ▸ this y)
  · have k : P₀.hd.kind = .batch := k
    have n := (q.resolve_right fun g => by rw [k] at g; cases g.1).2
    obtain ⟨bs, rfl, l, w⟩ := hd k n
    have ha : a < P.seeds.length := by rw [sd.1, if_pos ⟨e2 ▸ k, e2 ▸ e1 ▸ hD⟩, ← e2]; exact ha
    have l64 : a < 64 := by have := av_K s0.static k; have : a < nPairs (c.U.par P₀.hd) := ‹_›; omega
    have g := List.getElem?_eq_getElem ha
    have hv := List.getElem?_eq_getElem (l ▸ ha : a < bs.length)
    have sn : ρ.seed = none := by rw [if_neg fun g => by rw [k] at g; cases g.1] at dr; exact dr.1
    have := hc ((x.1.name P.seeds[a], .dither ρ.rid (saltOf P) P.i a), .b P.i (Fin.ofNat 64 a)) (by
      unfold planB; rw [sn, sy.entry]; dsimp only
      rw [if_pos (show (eraseP P).round = 3 by rw [n] at rd; show P.round = 3; simp at rd; omega)]
      exact av_planD.2 ⟨a, _, g, rfl⟩) _ ((gd g rfl rfl).trans (w a _ _ g hv))
    rw [show Fin.ofNat 64 a = ⟨a, l64⟩ from Fin.ext (Nat.mod_eq_of_lt l64)] at this
    exact av_blk_om _ _ _ _ _ l64 hv fun y => (ag _).trans (e1 ▸ this y)
  · rw [if_neg fun g => by rw [k] at g; cases g.1] at dr
    have := dr.2; split at this
    · rwa [if_neg fun g => n (List.length_eq_zero_iff.1 g.2)] at this
    · exact this
theorem av_tieOk {bs : List Big} (l : bs.length = 86) : TieOk (.tie (bs.map fun z => tab 3840 fun n => ((z.byte n % 16 : Nat) : Int) - 8)) := by
  refine ⟨by simp [l], fun r hr => ?_⟩
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp [tab], fun a ha => ?_⟩
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 ha
  omega
theorem av_auth (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) (V : Prev c s x P₀ u₀ ρ₀ P ρ)
    (T : PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P') {cs nm e ok} (hcs : P₀.cs = some cs) (l : 16 ≤ cs.length) (np : pre nm = false)
    (ck : Checked x.1 P₀ P₀.th nm (P₀.at c.U).G e ok) {j} (hj : j ∈ (P₀.at c.U).G) (ne : j ≠ P₀.i) (hC : (c.U.par P₀.hd).C j = false) :
    (⟨σ.num ρ.rid, nm, j, P₀.i, (cs, none), e j⟩ : PTag) ∈ z₀.w.1.tags := by
  have hj' := at_others hj ne
  have := T.logged (D.logged hx nb V (by have := V.round; have := (D.inv.says V.core).round; rw [csOf_some hcs] at this; omega) hj' hC
    (ck.2 j hj ne (av_nonval D.inv V.core hj' hC)))
  unfold Logged at this; rwa [if_neg (by simp [np]), csOf_some hcs] at this
theorem Due.prev (_ : Due c cur s x σ z P m hs ρ) (co : Core c s x P₀ u₀ ρ₀) {y sum rc} (g : Got c x P₀ y sum rc P.th) (r : ρ₀.rid = ρ.rid)
    (e : P₀.i = P.i ∧ P₀.hd = P.hd ∧ P₀.name = P.name ∧ P₀.pk = P.pk) (rd : P₀.round + 1 = P.round) : Prev c s x P₀ u₀ ρ₀ P ρ :=
  ⟨co, ⟨_, _, _, g⟩, r, e, rd⟩
theorem av_reply (D : Due c cur s x σ z P m hs ρ) (nb : ρ.rid ∉ σ.burnt) (co : Core c s x P u ρ) {y : Reply} (ey : ρ.x = some y) :
    ∃ P₀ u₀ ρ₀, Prev c s x P₀ u₀ ρ₀ P ρ ∧ P₀.rk = P.rk ∧ ∀ σ₀ z₀ h P' c', PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P' →
      (∀ e ∈ planB x.1 ρ, ∀ v, look z.Γ e.1 = some v → Has e.2 c' v) → Res c s x σ z P ρ z₀ h u c' y := by
  have I := D.inv
  have hx : ρ.x ≠ none := by rw [ey]; nofun
  have sy := I.says co
  have co' := co
  cases co with
  | first | storedK | storedR => cases ey
  | @run P₀ _ _ _ _ _ th _ _ _ ω _ _ c0 tk hm _ eP =>
    cases ey
    have et : P.th = th := by rw [eP]
    have V := D.prev c0 (et ▸ tk.got) rfl (by rw [eP]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [eP])
    refine ⟨P₀, _, _, V, by rw [eP], fun _ _ _ _ _ T hc => av_run D hx nb V T tk.pre tk.tags hm
      (av_blocks I co' V (et ▸ tk) (by rw [eP]) (fun k n => ?_) hc) eP rfl⟩
    obtain ⟨_, _, _, _, _, g⟩ := sy.join
    have cs : P.cs = none := by rw [eP]; exact tk.pre
    have := (g cs).2 (V.same.2.1 ▸ k) fun e => by
      have := sy.round; rw [csOf_none cs, e] at this; have := D.reg.sent.round; simp at *; omega
    rwa [show P.ω = ω by rw [eP]] at this
  | @pass P₀ _ _ _ _ _ th _ _ _ ω _ _ _ _ _ c0 tk hm nr hv _ eP =>
    cases ey
    have et : P.th = th := by rw [eP]; rfl
    have V := D.prev c0 (et ▸ tk.got) rfl (by rw [eP]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [eP]; rfl)
    refine ⟨P₀, _, _, V, (by rw [eP]; try rfl), fun _ _ _ _ _ T hc => av_pass D hx nb V T tk.pre tk.tags hm
      (av_blocks I co' V (et ▸ tk) (by rw [eP]; rfl) (fun k n => ?_) hc) nr hv eP rfl⟩
    obtain ⟨J, _, _, _, _, q⟩ := step_alone_inv ω P₀.t _ (by unfold stepOf at hm; rw [hm]; nofun) (by unfold stepOf at hm; rw [hm]; nofun)
    unfold stepOf at hm; rw [q] at hm
    have := (emit_pass hm).2.1; have := (tw_stop_ba (R := c.U.par P₀.hd) k P₀.i).2.2.1; rw [n] at *; simp at *; omega
  | @seed P₀ _ _ y _ rc th cs _ cm c0 k hcs l g ec a1 a2 _ _ eP =>
    cases ey
    have V := D.prev c0 (by rw [eP]; exact g) rfl (by rw [eP]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [eP]; rfl)
    refine ⟨P₀, _, _, V, (by rw [eP]; try rfl), fun _ _ _ _ c' T _ => ?_⟩
    exact av_post D hx V T hcs (by omega) (by rw [k]; nofun) eP rfl rfl rfl (fun _ => rfl) (does_seed (hcs ▸ T.up) (by rw [T.alike.2.1]; exact k) l ⟨a1, a2⟩
      (by rw [T.alike.2.2.1, T.out (by rw [hcs]; nofun), T.key])) c'
  | @tz P₀ _ ρ₀ y _ rc th cs _ ok e W cm c0 k hcs l g ek ec wd _ eP =>
    cases ey
    have V := D.prev c0 (by rw [eP]; exact g) rfl (by rw [eP]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [eP]; rfl)
    refine ⟨P₀, _, _, V, (by rw [eP]; try rfl), fun _ z₀ _ P' c' T _ => ?_⟩
    have nr : P₀.hd.kind ≠ .reshare := by rw [k]; nofun
    have ea := PartySlot.at I c0 T nr (σ.num ρ₀.rid) (cs, none)
    unfold WordAt at wd; rw [if_neg (by rw [k]; nofun), if_pos ⟨k, rfl⟩] at wd
    obtain ⟨bs, w1, _, w3⟩ := wd
    have jd : (P'.at c.W (σ.num ρ₀.rid) (cs, none)).echo z₀.w.1.tags .omega P'.sent (12, 0) TieOk ⟨cm, { y.x.prv with ok := ok }⟩ = .ok e ∧
        e = y.x.com.ents := by
      rw [T.live.2.2.1 (by rw [hcs]; nofun), ea.1]; subst ec
      exact av_judge (fun _ => rfl) ek.2.2 (fun q => ⟨q.1, by rw [w3]; exact av_tieOk w1, ea.2.1 ▸ q.2.2.1, q.2.2.2⟩) ⟨rfl, ea.2.1.symm, ea.2.2.symm⟩
        fun j hj ne hC => ⟨rfl, av_auth D hx nb V T hcs (by omega) rfl ek.1 hj ne hC⟩
    have go := does_tz (u := z₀.w.2) (hcs ▸ T.up) (by rw [T.alike.2.1]; exact k) l jd.1 rfl
    rw [T.alike.2.2.1, T.out (by rw [hcs]; nofun), T.key, ea.1, show cm.ents = e by rw [jd.2, ec], ← ea.2.1] at go
    exact av_post D hx V T hcs (by omega) nr eP rfl rfl rfl (fun _ => rfl) go c'
  | @tee P₀ _ ρ₀ y _ rc th cs _ ok e cm c0 k hcs l g ek ec _ eP =>
    cases ey
    have V := D.prev c0 (by rw [eP]; exact g) rfl (by rw [eP]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [eP]; rfl)
    refine ⟨P₀, _, _, V, (by rw [eP]; try rfl), fun _ z₀ _ P' c' T _ => ?_⟩
    have nr : P₀.hd.kind ≠ .reshare := by rw [k]; nofun
    have ea := PartySlot.at I c0 T nr (σ.num ρ₀.rid) (cs, none)
    have jd : (P'.at c.W (σ.num ρ₀.rid) (cs, none)).spread z₀.w.1.tags .Tz P'.sent ⟨cm, { y.x.prv with ok := ok }⟩ = .ok e := by
      rw [T.live.2.2.1 (by rw [hcs]; nofun), ea.1, ← ea.2.1, ← ea.2.2]; subst ec
      exact (av_judge (a' := ⟨σ.num ρ₀.rid, P₀.i, (P₀.at c.U).G, (P₀.at c.U).f, (c.U.par P₀.hd).C, fun _ => true, (cs, none)⟩)
        (fun _ => rfl) ek.2.2 id ⟨rfl, rfl, rfl⟩ fun j hj ne hC => ⟨rfl, by
        have := av_auth D hx nb V T hcs (by omega) rfl ek.1 hj ne hC; dsimp only; rw [if_neg ne]; exact this⟩).1
    have go := does_tee (u := z₀.w.2) (hcs ▸ T.up) (by rw [T.alike.2.1]; exact k) l jd rfl rfl
    rw [T.alike.2.2.1, T.out (by rw [hcs]; nofun), T.key, ea.1, ← ea.2.1, ← ea.2.2] at go
    exact av_post D hx V T hcs (by omega) nr eP rfl rfl rfl (fun _ => rfl) go c'
  | @loaded P₀ _ ρ₀ y _ rc th cs _ ok e cm c0 k hcs l g ek ec _ eP =>
    cases ey
    have V := D.prev c0 (by rw [eP]; exact g) rfl (by rw [eP]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [eP]; rfl)
    refine ⟨P₀, _, _, V, (by rw [eP]; try rfl), fun _ z₀ _ P' c' T _ => ?_⟩
    have nr : P₀.hd.kind ≠ .reshare := by rw [k]; nofun
    have ea := PartySlot.at I c0 T nr (σ.num ρ₀.rid) (cs, none)
    have k9 := k_batchL (R := c.U.par P₀.hd) k
    have jd : (P'.at c.W (σ.num ρ₀.rid) (cs, none)).spread z₀.w.1.tags .load P'.sent ⟨cm, { y.x.prv with ok := ok }⟩ = .ok e := by
      rw [T.live.2.2.1 (by rw [hcs]; nofun), ea.1, ← ea.2.1, ← ea.2.2]; subst ec
      exact (av_judge (a' := ⟨σ.num ρ₀.rid, P₀.i, (P₀.at c.U).G, (P₀.at c.U).f, (c.U.par P₀.hd).C, fun _ => true, (cs, none)⟩)
        (fun _ => rfl) ek.2.2 id ⟨rfl, rfl, rfl⟩ fun j hj ne hC => ⟨rfl, by
        have := av_auth D hx nb V T hcs (by omega) rfl ek.1 hj ne hC; dsimp only; rw [if_neg ne]; exact this⟩).1
    have go := does_loaded (u := z₀.w.2) (hcs ▸ T.up) (by rw [T.alike.2.1]; exact k)
      (by rw [T.alike.2.1]; exact l.trans (congrArg (·.k + 7) (av_parI I c0).symm)) jd rfl
    rw [ea.1, ← ea.2.1, ← ea.2.2, show P'.hd.K = P₀.hd.K by rw [T.alike.2.1]; rfl] at go
    exact av_post D hx V T hcs (by omega) nr eP rfl rfl rfl (fun _ => rfl) go c'
end E2E.TR
