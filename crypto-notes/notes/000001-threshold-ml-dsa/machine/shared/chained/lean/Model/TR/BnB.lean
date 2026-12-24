import Model.TR.BnA
import Model.PA.Open2
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z v : RW K} {P Q : RProc K} {rid : Y} {ω ω₀ : Om}
  {p p₀ : Pin} {t t₀ : RunSt} {u : Msg} {ρ : Rec K} {R : Par} {m : Inner}

structure BPre (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (Q : RProc K) (rid : Y) (ω₀ : Om) (p₀ : Pin) (t₀ : RunSt) : Prop where
  inv : Inv0 c none s x σ z
  two : Two σ Q rid
  kind : Q.hd.kind = .batch
  msgs : ∀ th i ids l, (look x.1.opened (.vk th i false ids l)).isSome → (look σ.msgs (.vk th i false ids l)).isSome
  all : ∀ i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places, .failed Q.hd rid i ∈ s.log ∧ ∃ Q', Two σ Q' rid ∧ Q'.i = i
  line : look σ.line (rid, (c.U.par Q.hd).k + 8) = none
  new : rid ∉ σ.burnt
  eng : z.w.2.2.2[σ.num rid]? = some (some (c.U.par Q.hd, ω₀, p₀, t₀))
namespace BPre
variable (H : BPre c s x σ z Q rid ω₀ p₀ t₀)
include H
theorem mem : rid ∈ s.rids := (H.inv.eng _ _ H.two).1.1
theorem early (o : Open c s x σ P m ρ) (hx : ρ.x ≠ none) (e : ρ.rid = rid) : P.round < (c.U.par Q.hd).k + 8 := by
  generalize hn : (c.U.par Q.hd).k + 8 = n
  have n8 : 8 ≤ n := by omega
  have key : ∀ (k : Nat) (P : RProc K) m ρ, Open c s x σ P m ρ → ρ.x ≠ none → ρ.rid = rid → P.round = n + k → False := fun k => by
    induction k with
    | zero => intro P m ρ o a b d; have := (H.inv.line rid n P.th).2 ⟨P, m, ρ, o, a, b, d, rfl⟩; rw [← hn, H.line] at this; cases this
    | succ k ih =>
      intro P m ρ o a b d
      obtain ⟨_, co⟩ := o.core
      obtain ⟨P', m', ρ', _, _, _, g1, g2, g3, _, g5, _⟩ := H.inv.prev co (by omega) fun th i ids l _ => H.msgs th i ids l
      exact ih P' m' ρ' g1 g2 (g3.trans b) (by omega)
  exact Nat.lt_of_not_le fun h => key (P.round - n) P m ρ o hx e (by omega)
theorem hd_of (co : Core c s x P u ρ) (e : ρ.rid = rid) : P.hd = Q.hd := by
  obtain ⟨P', _, ρ', b1, _, b2, b3⟩ := H.inv.two_core H.two
  rw [b3]; exact (co.same_rid H.inv.sound b1 (e.trans b2.symm)).1
theorem nofin (i : Id) : (rid, i) ∉ σ.fin := fun h => by
  obtain ⟨_, P, m, ρ, a, b, _, d, _⟩ := H.inv.fin _ _ h
  obtain ⟨_, co⟩ := a.1.core
  have := H.early a.1 a.2.1 b
  rw [d, H.hd_of co b, last_ba H.kind] at this; omega
theorem alive (i : Id) : Alive σ z.w.1 (c.U.par Q.hd) rid (σ.num rid) t₀ i := fun h e => by
  obtain ⟨_, _, _, _, _, _, a⟩ := H.inv.hs _ _ _ e
  obtain ⟨P₀, m₀, ρ₀, o, a1, a2, a3⟩ := a.resolve_left H.new
  obtain ⟨P, m, ρ, tp, b1, b2⟩ := o.to_top a1
  have er := b1.trans a2; have ei := b2.trans a3
  obtain ⟨_, P', g1, C⟩ := H.inv.top P m ρ tp (er ▸ H.new)
  obtain ⟨_, co⟩ := tp.1.core
  have lt := H.early tp.1 tp.2.1 er
  have hd := H.hd_of co er
  have rd := (H.inv.says co).round
  have kb : (c.U.par P.hd).kind = .batch := by rw [hd]; exact H.kind
  have cs : P.cs = none := byContradiction fun q => by
    rcases co.shape with d | d | d
    · exact q d.2.2.1
    · have := (d.2.2.2.2.1 q).2; have := (tw_stop_ba kb P.i).2.2.1; rw [hd] at *; omega
    · exact d.2.2.1 kb
  have nf : (ρ.rid, P.i) ∉ σ.fin := er ▸ H.nofin _
  obtain ⟨ω, p, t, J, J', d1, _, d3, d4, _, _, _, d8⟩ := C.eng
  rw [er, hd, H.eng] at d1; cases d1
  obtain ⟨f1, f2, _⟩ := d8 cs nf
  rw [er, ei] at g1; unfold Sh.proc at g1; rw [e] at g1
  refine ⟨P', _, J', g1, (C.live nf).1, (C.live nf).2.1.trans cs, er ▸ C.alike.2.2.2.2.2.1, C.alike.2.2.1.trans ei, ei ▸ d3, d4, ei ▸ f1, ?_⟩
  rw [← ei, f2]
  unfold csOf at rd; rw [cs] at rd; simp at rd; omega
theorem start : BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ ((c.U.par Q.hd).hon (c.U.par Q.hd).places) σ z ω₀ p₀ t₀ where
  sh := rfl
  hs_old := fun _ _ h => h
  hs_new := fun _ _ _ h => .inl h
  rest := ⟨rfl, rfl, rfl⟩
  known := ⟨fun _ h => h, fun _ h => .inl h⟩
  world := rfl
  vault := ⟨rfl, fun _ _ _ => rfl⟩
  tau := rfl
  old := fun _ _ h => h
  new := fun _ _ h => .inl (List.getElem?_eq_some_iff.1 h).1
  eng := av_set_self H.eng
  s_old := fun _ h => ⟨h, fun _ => ⟨rfl, rfl⟩⟩
  s_new := fun _ h => .inl h
  b_old := fun _ h => ⟨h, fun _ => rfl⟩
  tags := fun _ h => h
  join := (H.inv.pins rid H.mem _ _ _ _ H.eng).2
  alive := fun i _ => H.alive i
  done := fun _ h h' => absurd h h'
end BPre

theorem BL.at {todo} (B : BL c x σ z rid R ω₀ p₀ t₀ todo σ' v ω p t) (e : z.w.2.2.2[σ.num rid]? = some (some (R, ω₀, p₀, t₀))) :
    v.w.2.2.2[σ.num rid]? = some (some (R, ω, p, t)) := by
  rw [B.eng]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
theorem BL.back {todo} (B : BL c x σ z rid R ω₀ p₀ t₀ todo σ' v ω p t) {h : Nat} {P' : Proc} (e : v.w.1.procs[h]? = some P')
    (lt : h < z.w.1.procs.length) : z.w.1.procs[h]? = some P' := by
  have := B.old h _ (List.getElem?_eq_getElem lt); rw [e] at this; rw [this]; exact List.getElem?_eq_getElem lt

theorem bn_join (H : BPre c s x σ z Q rid ω₀ p₀ t₀) {todo} (B : BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ todo σ' v ω p t) {Pe : RProc K}
    (T : Two σ Pe rid) (hi : Pe.i ∈ todo) : Tri c No (.ret ()) (join c.U c.cap σ' Pe rid) x v fun _ y σ₁ v₁ => y = x ∧
      (look σ₁.hs (rid, Pe.i)).isSome ∧ ∃ ω₁ p₁ t₁, BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ todo σ₁ v₁ ω₁ p₁ t₁ := by
  have I := H.inv
  cases e : look σ'.hs (rid, Pe.i) with
  | some h => unfold join; rw [if_pos (by rw [e]; rfl)]; exact Tri.ret ⟨rfl, by rw [e]; rfl, _, _, _, B⟩
  | none =>
  obtain ⟨P, u, ρ, co, _, er, eP⟩ := I.two_core T
  have e1 : Pe.hd = P.hd := by rw [eP]; rfl
  have e2 : Pe.name = P.name := by rw [eP]; rfl
  have e3 : Pe.i = P.i := by rw [eP]; rfl
  have e4 : Pe.pk = P.pk := by rw [eP]; rfl
  have e5 : Pe.rk = P.rk := by rw [eP]; rfl
  have hd := H.hd_of co er
  have e0 : look σ.hs (ρ.rid, P.i) = none := by
    cases q : look σ.hs (ρ.rid, P.i) with
    | none => rfl
    | some h => rw [er, ← e3] at q; rw [B.hs_old _ _ q] at e; cases e
  obtain ⟨ω', p', t', J, _⟩ := I.jpre co ⟨Pe, T.1, by rw [eP]; rfl, e1, e2, e3, by rw [eP]; rfl, by rw [eP]; rfl, e4, e5, by rw [eP]; rfl⟩ e0
  rw [er] at J
  have rd : ∀ hd nm, σ'.rid c.cap hd nm rid = σ.rid c.cap hd nm rid := fun _ _ => by rw [B.sh]; rfl
  have nu : σ'.num rid = σ.num rid := by rw [B.sh]; rfl
  have pa : ∀ P : RProc K, partyI c σ' rid P = partyI c σ rid P := fun _ => by unfold partyI; rw [rd]
  have nm : σ'.names = σ.names := by rw [B.sh]
  have tj : t.join P.i = none := byContradiction fun q => by have := (B.join _).1.1 q; rw [← e3, e] at this; cases this
  have J' : JPre c x σ' v P rid ω p t :=
    { same := B.same I.same, place := J.place, new := e3 ▸ e, kh := J.kh
      read := fun d hd m => ⟨(J.read d hd m).1, (J.read d hd m).2.imp_right fun a => a.imp (B.rest.2.1 ▸ ·) (B.known.1 _)⟩
      eng := ⟨by rw [nu, hd]; exact B.at H.eng, tj⟩
      idx := by rw [rd, nu, B.world]; exact J.idx
      free := by
        rw [rd]; rintro ⟨P', a1, a2, n, ns, a3, a4⟩
        obtain ⟨h, a1⟩ := List.mem_iff_getElem?.1 a1
        rcases B.new h P' a1 with a | a
        · refine J.free ⟨P', List.mem_of_getElem? (B.back a1 a), a2, n, ns, a3, ?_⟩
          rw [B.world] at a4; exact a4
        · rw [a2, ← e3, e] at a; cases a
      slot := by rw [pa]; exact J.slot
      admit := by rw [pa, rd, nm, B.world]; exact J.admit
      pos := by rw [pa, rd]; exact J.pos
      quiet := by rw [B.world]; exact J.quiet
      src := by rw [pa, B.world, B.vault.1]; exact J.src }
  refine (join_tri J' ⟨e1, e2, e3, e4, e5⟩).mono ?_ fun _ _ d => d
  rintro _ _ σ₁ v₁ ⟨rfl, F⟩
  obtain ⟨kn, ω₁, p₁, _, w, ag, pb, _⟩ := F.world
  have hs : σ₁.hs = ((rid, P.i), v.w.1.procs.length) :: σ'.hs := by rw [F.sh]
  have keep : ∀ a h, look σ'.hs a = some h → look σ₁.hs a = some h := fun a h q => by
    rw [hs, av_look_cons, if_neg fun g => by rw [← g, ← e3, e] at q; cases q]; exact q
  have pr : v₁.w.1.procs = v.w.1.procs ++ [newP c σ' rid P] := by rw [w]
  have pk : ∀ (h : Nat) P', v.w.1.procs[h]? = some P' → v₁.w.1.procs[h]? = some P' := fun h P' q => by
    rw [pr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1]; exact q
  have pn : v₁.w.1.procs[v.w.1.procs.length]? = some (newP c σ' rid P) := by rw [pr]; simp
  have hon : P.i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places := hd ▸ tw_mem_hon.2 J.place
  refine ⟨rfl, by rw [hs, e3, av_look_cons, if_pos rfl]; rfl, ω₁, p₁,
    { t with join := upd t.join P.i (some ⟨fun _ => true, kn, P.share⟩), tr := upd t.tr P.i [] },
    { sh := by rw [F.sh, B.sh], hs_old := fun a h q => keep a h (B.hs_old a h q), hs_new := fun rid' i h q => ?_
      rest := ⟨F.rest.1.trans B.rest.1, F.rest.2.1.trans B.rest.2.1, F.rest.2.2.trans B.rest.2.2⟩
      known := ⟨fun k q => F.known.1 k (B.known.1 k q), fun k q => (F.known.2 k q).elim (B.known.2 k) fun a => .inr (.inr ⟨Pe, T, ?_⟩)⟩
      world := by rw [w, B.world], vault := ⟨by rw [w, B.vault.1], fun a j ne => ?_⟩, tau := by rw [w]; exact B.tau
      old := fun h P' q => pk h _ (B.old h P' q), new := fun h P' q => ?_
      eng := by rw [w, B.eng, nu, hd]; exact List.set_set ..
      s_old := fun y q => ⟨(ag.s y (B.s_old y q).1).1, fun n => ⟨((ag.s y (B.s_old y q).1).2 n).1.trans ((B.s_old y q).2 n).1,
        ((ag.s y (B.s_old y q).1).2 n).2.trans ((B.s_old y q).2 n).2⟩⟩
      s_new := fun y q => (ag.s_new y q).elim (B.s_new y) fun a => .inr ⟨_, hon, a⟩
      b_old := fun j q => ⟨(ag.blk j (B.b_old j q).1).1, fun n => ((ag.blk j (B.b_old j q).1).2 n).trans ((B.b_old j q).2 n)⟩
      tags := B.tags, join := fun i => ?_, alive := fun i q h a => ?_
      done := fun i a b => ⟨fun Q' d f k g nl => F.known.1 _ ((B.done i a b).1 Q' d f k g nl), fun l d k g => F.known.1 _ ((B.done i a b).2 l d k g)⟩ }⟩
  · rw [hs, av_look_cons] at q; split at q
    · rename_i g; cases g; cases q
      refine .inr ⟨rfl, Pe, _, T, e3, pn, ?_, rfl⟩
      unfold Alike partyI; rw [e1, e2, e3, ← rd, ← nm, ← nu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (B.hs_new _ _ _ q).imp_right fun ⟨a, Q', P', b1, b2, b3, b4⟩ => ⟨a, Q', P', b1, b2, pk _ _ b3, b4⟩
  · unfold badCalls; rw [e1, e3, e4, e5]; exact a
  · rw [w]; exact (av_upd2_ne _ _ fun g => ne (nu ▸ (Prod.mk.inj g).1)).trans (B.vault.2 a j ne)
  · by_cases lt : h < v.w.1.procs.length
    · rw [pr, List.getElem?_append_left lt] at q; exact (B.new h P' q).imp_right (keep _ _)
    · have l2 := (List.getElem?_eq_some_iff.1 q).1
      have : h = v.w.1.procs.length := by rw [pr] at l2; simp at l2; omega
      subst this; rw [pn] at q; cases q
      exact .inr (by rw [hs, av_look_cons]; exact if_pos rfl)
  · by_cases g : i = P.i
    · subst g; dsimp only; rw [av_upd, hs, av_look_cons, if_pos rfl]; exact ⟨⟨fun _ => rfl, fun _ => nofun⟩, nofun⟩
    · dsimp only
      rw [av_upd_ne _ _ g, av_upd_ne _ _ g, pb, hs, av_look_cons, if_neg fun q => g (Prod.mk.inj q).2.symm]; exact B.join i
  · rw [hs, av_look_cons] at a; split at a
    · rename_i g; cases g; cases a
      exact ⟨_, _, _, pn, rfl, rfl, by rw [← nu]; rfl, rfl, av_upd .., rfl, ((B.join _).2 tj).2.2, by dsimp only; rw [av_upd]; simp⟩
    · rename_i g
      have g : i ≠ P.i := fun q => g (by rw [q])
      obtain ⟨P', ns, J₁, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := B.alive i q h a
      exact ⟨P', ns, J₁, pk _ _ b1, b2, b3, b4, b5, (av_upd_ne _ _ g).trans b6, b7, b8, by dsimp only; rw [av_upd_ne _ _ g]; exact b9⟩

end E2E.TR
