import Model.TR.AvG
import Model.TR.FiB
import Model.TR.Rules
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ₀ : Sh K} {z z₀ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' ρ₀ : Rec K} {cur : Option (RProc K)} {u u₀ : Msg} {P' : Proc} {h : Nat}

theorem av_seq {α β : Type} {T : M K α} {k : α → M K β} {R : α → RW K → Prop} {S : β → RW K → Prop}
    (h : Tri c No (.ret ()) T x z fun _ y a v => y = x ∧ R a v) (H : ∀ a v, R a v → Tri c No (.ret ()) (k a) x v fun _ y b v' => y = x ∧ S b v') :
    Tri c No (.ret ()) (T.bind k) x z fun _ y b v => y = x ∧ S b v := Tri.bindR h H
theorem Due.keys (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) : ∃ Q, Two σ Q ρ.rid ∧ Q.i = P.i ∧ Q.pk = P.pk ∧
    ∀ j ∈ others c.U P, (c.U.par P.hd).C j = false → (ρ.rid, x.1.name (P.pk j)) ∉ σ.alts := by
  have I := D.inv
  obtain ⟨_, co, _⟩ := D.core
  obtain ⟨Q, t1, _, t3, _, t5, _, t7, _⟩ := I.two_of co D.reg.anc
  refine ⟨Q, t1, t5, t7, fun j hj hc => ?_⟩
  by_cases kb : P.hd.kind = .batch
  · intro q
    have := ((I.alts.2.2 Q _ t1 j (by unfold others; rw [t3, t5]; exact hj) (t3 ▸ hc)).1 (t7 ▸ q)).1
    unfold keyPlaces at this; rw [t3, show (c.U.par P.hd).kind = .batch from kb] at this; cases this
  have := D.peers j (by rw [peers_eq (D.not7 hx) fun q => kb q.1]; exact hj)
  rw [if_neg (by simp [hc])] at this
  obtain ⟨T, _, _, ρT, a, an, b, d, e⟩ := this
  obtain ⟨_, cT⟩ := a.core'
  obtain ⟨Q', g1, _, _, _, g5, _, g7, _⟩ := I.two_of cT an
  rw [(cT.same_th I.sound co d).1] at g1
  have := shared_true I t1 g1 (by unfold others; rw [t3, t5, g5, b]; exact hj) (by rw [t7, g7, t5, g5, b]; exact e.symm)
  rwa [t7, g5, b] at this
structure PartySlot (c : Cx) (x : SB K) (σ : Sh K) (z : RW K) (P₀ : RProc K) (rid : Y) (σ₀ : Sh K) (z₀ : RW K) (h : Nat) (P' : Proc) : Prop where
  zx : z₀.x = z.x ∧ z₀.Γ = z.Γ ∧ z₀.used = z.used
  kmono : ∀ k ∈ z.known, k ∈ z₀.known
  knew : ∀ k ∈ z₀.known, k ∈ z.known ∨ (look x.1.opened k.1).isSome ∨
    ∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, (c.U.par Q.hd).C (far Q.i e) = true ∧
      k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2)
  proc : σ₀.proc rid P₀.i = h ∧ z₀.w.1.procs[h]? = some P'
  procs : (look σ.hs (rid, P₀.i) = some h ∧ σ₀.hs = σ.hs ∧ z₀.w.1.procs = z.w.1.procs) ∨ (look σ.hs (rid, P₀.i) = none ∧
    σ₀.hs = ((rid, P₀.i), z.w.1.procs.length) :: σ.hs ∧ h = z.w.1.procs.length ∧ z₀.w.1.procs = z.w.1.procs ++ [P'])
  world : z₀.w.1 = { z.w.1 with procs := z₀.w.1.procs } ∧ z₀.w.2.2.1 = z.w.2.2.1 ∧ z₀.w.2.1 = { z.w.2.1 with key := z₀.w.2.1.key }
  vault : ∀ a j, (a, j) ≠ (σ.num rid, P₀.i) → z₀.w.2.1.key a j = z.w.2.1.key a j
  alike : Alike c σ rid P₀ P'
  key : z₀.w.2.1.key (σ.num rid) P₀.i = P₀.share
  eng : ∃ ω p t ω₀ p₀ t₀ J J', z.w.2.2.2[σ.num rid]? = some (some (c.U.par P₀.hd, ω, p, t)) ∧
    z₀.w.2.2.2 = z.w.2.2.2.set (σ.num rid) (some (c.U.par P₀.hd, ω₀, p₀, t₀)) ∧ Agree P₀.i ω p t ω₀ p₀ t₀ ∧
    P₀.t.join P₀.i = some J ∧ t₀.join P₀.i = some J' ∧ J'.link = (fun _ => true) ∧ J'.key = P₀.share ∧
    (∀ y, Reads P₀.i (fun _ => .inl ()) y → p₀.s y = true) ∧ SEq (c.U.par P₀.hd) P₀.i J.known (view (c.U.par P₀.hd).C ω₀ P₀.i J').s ∧
    (P₀.cs = none → t₀.dead P₀.i = false ∧ t₀.tr P₀.i = P₀.t.tr P₀.i ∧ if P₀.hd.kind = .batch ∧ P₀.t.tr P₀.i ≠ [] then p₀.b P₀.i = true ∧
      BEq (c.U.par P₀.hd) P₀.i (view (alone (c.U.par P₀.hd) P₀.i).C P₀.ω P₀.i J) (view (c.U.par P₀.hd).C ω₀ P₀.i J') else p₀.b P₀.i = false)
  out : P₀.cs ≠ none → z₀.w.2.1.out (σ.num rid) P₀.i = P₀.out
  live : P'.dead = false ∧ P'.cs = P₀.cs ∧ (P₀.cs ≠ none → P'.sent = P₀.sent) ∧ P'.st = [] ∧ P'.unused = [] ∧ P'.phases = []
theorem Agree.refl {i ω p t} (h : RunSt.join t i ≠ none) : Agree i ω p t ω p t :=
  ⟨fun _ h => ⟨h, fun _ => ⟨rfl, rfl⟩⟩, fun _ h => .inl h, fun _ h => ⟨h, fun _ => rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, h⟩
theorem av_partySlot (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) (V : Prev c s x P₀ u₀ ρ₀ P ρ)
    (rk : P₀.rk = P.rk) (ln) : Tri c No (.ret ()) (join c.U c.cap { σ with line := ln } (eraseP P) ρ.rid) x z fun _ y σ₀ z₀ => y = x ∧
      σ₀ = { σ with line := ln, hs := σ₀.hs } ∧ ∃ h P', PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P' := by
  have I := D.inv
  obtain ⟨_, co, _⟩ := D.core
  obtain ⟨e1, e2, e3, e4⟩ := V.same
  have s0 := I.says V.core
  by_cases r3 : P.round = 3
  · obtain ⟨ω, p, t, J, j1, j2, j3⟩ := I.jpre co D.reg.anc (D.unjoined hx r3 nb)
    obtain ⟨Q, t1, _, t3, _, t5, _, t7, t8, _⟩ := I.two_of co D.reg.anc
    have sh := (I.base.one_place V.core co V.rid e1).1
    obtain ⟨c1, c2⟩ : P₀.cs = none ∧ P₀.t.tr P₀.i = [] := by
      have := V.round
      rcases V.core.shape with q | q | q
      · exact ⟨q.2.2.1, q.2.2.2.1⟩
      · omega
      · have := q.1; have := last_mid (c.U.par P₀.hd); omega
    have J' : JPre c x { σ with line := ln } z P ρ.rid ω p t := by cases J; constructor <;> assumption
    refine (join_tri J' ⟨rfl, rfl, rfl, rfl, rfl⟩).mono (fun _ y σ₀ v ⟨e, E⟩ => ⟨e, by rw [E.sh], z.w.1.procs.length, newP c σ ρ.rid P, ?_⟩)
      fun _ _ d => d
    obtain ⟨kn, ω', p', f1, w, A, pb, ps⟩ := E.world
    obtain ⟨J₀, k1, _, _, k4, _⟩ := s0.join
    rw [V.rid, e2, e1, e4, rk] at k4
    have sq := join_seq I co D.reg.anc (let ⟨_, _, _, _, q⟩ := D.keys hx; q) J.eng.1 A (k := P.share) k4 f1
    refine ⟨⟨E.rest.1, E.rest.2.2, E.rest.2.1⟩, E.known.1, fun k h => (E.known.2 k h).imp_right fun ⟨e, he, b, q, r⟩ => ?_,
      ⟨by rw [E.sh, e1]; simp only [Sh.proc, av_look_cons, if_true, Option.getD_some], by rw [w]; simp [newP, partyI, Sh.rid, Sh.num]⟩,
      .inr ⟨e1 ▸ J.new, by rw [E.sh, e1], rfl, by rw [w]; rfl⟩, ⟨by rw [w], by rw [w], by rw [w]⟩,
      fun a j q => by rw [w]; exact av_upd2_ne _ _ (e1 ▸ q), ?_, by rw [w, e1, sh]; exact av_upd2_self .., ?_, fun q => absurd c1 q,
      rfl, c1.symm, fun q => absurd c1 q, rfl, rfl, rfl⟩
    · have he := List.mem_filter.1 he
      cases en : x.1.name e.1 with
      | val a =>
        rw [en] at q; unfold gkey at q; dsimp only at q
        cases o : x.1.owner a (fcall ρ.rid b e.2.1 e.2.2.1 e.2.2.2) with
        | none => rw [q, o] at r; simp [readable, isVal] at r
        | some n => left; rw [q, o]; obtain ⟨g, _⟩ := owner_some o; exact twSome (fun _ h => h) (by
            have := (I.sound.own _ g).1; dsimp only at this ⊢; simp [this])
      | _ => exact .inr ⟨Q, ρ.rid, b, t1, e, by rw [t3, t5, t7, t8]; exact he.1, by rw [t3, t5]; exact he.2, by rw [q, en]; rfl⟩
    · unfold Alike partyI newP partyI; rw [e1, e2, e3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [e1, e2, sh]
      refine ⟨ω, p, t, ω', p', _, J₀, ⟨fun _ => true, kn, P.share⟩, J.eng.1, by rw [w]; rfl, A, e1 ▸ k1, av_upd .., rfl, rfl, ps, sq, fun _ =>
        ⟨j3, by rw [← e1, c2]; exact e1 ▸ av_upd .., ?_⟩⟩
      rw [if_neg fun q => q.2 (e1 ▸ c2), pb]; exact j1
  · have h4 : 4 ≤ P.round := by have := D.reg.sent.round; omega
    obtain ⟨T, mT, ρT, o, n, a1, a2, a3⟩ := D.peer_prev hx V h4 (listed_anti (by have := V.round; omega) co.listed) co.static.hon
    obtain ⟨_, cT⟩ := o.core
    have tw := (I.base.twinC cT V.core (a2.trans e1.symm) a3).1.rest
    have rd := (cT.same_th I.sound V.core a3).2.2.2.1
    obtain ⟨b0, P', b1, C⟩ := I.top T mT ρT ⟨o, n, fun Q₁ m₁ ρ₁ o₁ n₁ a b => by
      have := D.below hx o₁ n₁ (a.trans a1) (b.trans a2); have := V.round; omega⟩ (a1 ▸ nb)
    rw [a1, a2] at b0 b1; rw [a1] at C
    obtain ⟨h, eh⟩ := Option.isSome_iff_exists.1 b0
    have ep : σ.proc ρ.rid P.i = h := by simp only [Sh.proc, eh, Option.getD_some]
    have nf : (ρ.rid, T.i) ∉ σ.fin := a2 ▸ D.nofin hx
    unfold join
    rw [if_pos (by exact b0)]
    obtain ⟨ω, p, t, J, J', g1, g2, g3, g4, g5, g6, g7, g8⟩ := C.eng
    obtain ⟨a, b, d, e, f, g, rfl⟩ : ∃ a b d e f g, P₀ = { T with pk := a, sv := b, sk := d, cts := e, rk := f, seeds := g } :=
      ⟨_, _, _, _, _, _, tw⟩
    refine Tri.ret ⟨rfl, rfl, h, P', ⟨rfl, rfl, rfl⟩, fun _ q => q, fun _ q => .inl q, ⟨a2 ▸ ep, ep ▸ b1⟩, .inl ⟨a2 ▸ eh, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      fun _ _ _ => rfl, C.alike, C.key, ⟨ω, p, t, ω, p, t, J, J', g1, av_set_self g1, .refl (by rw [g3]; simp), g2, g3, g4, g5, g6, g7, fun q => ?_⟩,
      C.out, C.live nf⟩
    obtain ⟨c1, c2, c3⟩ := g8 q nf
    have ne : T.t.tr T.i ≠ [] := fun e => by
      have := s0.round; unfold csOf at this; rw [q] at this; dsimp only at this rd; rw [e] at this; have := V.round; simp at *; omega
    refine ⟨c1, c2, ?_⟩
    dsimp only; split at c3 <;> rename_i k
    · rw [if_pos ⟨k, ne⟩]; exact c3
    · rw [if_neg fun q => k q.1]; exact c3

end E2E.TR
