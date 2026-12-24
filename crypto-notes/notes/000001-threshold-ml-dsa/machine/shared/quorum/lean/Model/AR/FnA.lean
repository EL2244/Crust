import Model.AR.EmS
import Model.AR.FmD
import Model.AR.Seal
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {P Q : RProc K} {m : Inner} {hs : List Nat} {ρ : Rec K}

theorem fn_mono (st : SealStep x z y v) (fr : List (KN K × Y × Head)) : Mono s x σ z s y { σ with frecs := fr } v := by
  have e : v.w = z.w := by rw [st.right]
  exact { Mono.refl s x σ z with
    grow := st.grow, used := by rw [st.right]; exact fun _ h => h, known := by rw [st.right]; exact fun _ h => h
    runs := fun _ _ h => e ▸ h, ptags := fun _ h => e ▸ h, etags := fun _ _ ω p t h => ⟨ω, p, t, e ▸ h, fun _ h => h⟩
    disk := fun _ _ h => ⟨e ▸ h, by rw [e]⟩, mark := fun _ h => e ▸ h, appr := ⟨fun _ h => e ▸ h, fun _ h => e ▸ h⟩
    ilog := fun _ h => e ▸ h }
def FTag (c : Cx) (s : RWorld K) (y : SB K) (σ : Sh K) (k : GK K) : Prop :=
  ∃ i j r, k.2 = .vtag i j r true ∧ ∃ Q, Two σ Q r ∧ Q.i = i ∧ Q.hd.kind = .batch ∧ j ∈ others c.U Q ∧ y.1.name (Q.pk j) = k.1 ∧
    .failed Q.hd r i ∈ s.log
theorem fn_left (I : Inv0 c none s x σ z) (st : SealStep x z y v) (fr : List (KN K × Y × Head))
    (vk : ∀ th i w ids l, w ≠ some true → .vk th i w ids l ∈ y.1.names → .vk th i w ids l ∈ x.1.names)
    (pend : ((y.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup ∧ ∀ e ∈ y.1.pend, e ∈ x.1.pend ∨
      (isFail e.sk = true ∧ e.m = ({}, []) ∧ ∃ Q rid ids l, Two σ Q rid ∧ e.sk = .vk rid Q.i true ids l ∧ e.hs = secretsOf y.1 Q))
    (newp : NewP x y fun k => Hot y k.1 ∨ FTag c s y σ k)
    (fvk : ∀ r i ids l, .vk r i true ids l ∈ y.1.names →
      (Gone y (.vk r i true ids l) ∧ ∃ hd name nl, Hs y (.rid hd name nl) r ∧ (c.U.par hd).C i = true) ∨ ∃ Q sk, Two σ Q r ∧ Q.i = i ∧ Q.hd.kind = .batch ∧
      SealedAt y Q r true (others c.U Q) sk ∧ y.1.name sk = .vk r i true ids l ∧ look fr (.vk r i true ids l) = some (r, Q.hd) ∧
      .failed Q.hd r i ∈ s.log)
    (link : ∀ e ∈ y.1.link, e ∈ x.1.link ∨ ∃ rid i a, SeedOf x σ e.1 rid i a ∧ SeedOf x σ e.2.1 rid i a)
    (expo : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → ¬ Hot y n → (look x.1.opened n).isSome ∨
      (∃ rid ∈ σ.burnt, ∃ k l h, n = .der k (.run rid l h)) ∨ ∃ rid i a, SeedOf x σ n rid i a ∧ (rid ∈ σ.burnt ∨ Aud c s x σ rid i a))
    (src : LinkSrc y) : Inv0 c none s y { σ with frecs := fr } v := by
  have B := I.ground
  have g := st.grow
  have M : Mono s x σ z s y { σ with frecs := fr } v := fn_mono st fr
  have F : Hold c none s x σ z s y { σ with frecs := fr } v := ⟨I, M, I.base.grow g st.sound rfl, rfl⟩
  have hw : v.w = z.w := by rw [st.right]
  have hu : v.used = z.used := by rw [st.right]
  have hk : v.known = z.known := by rw [st.right]
  have sl : Seals c none s y { σ with frecs := fr } := by
    refine ⟨recs_keep I M rfl, fun th i ids l h => I.vk th i ids l (vk th i _ ids l nofun h), ⟨pend.1, fun e he np => ?_⟩,
      fun n P m hs ρ r o ne => ?_, fvk, fun e he => ?_, fun n o => (Classical.em (Hot y n)).imp_right fun nh => ⟨fun k => ?_, fun k => ?_⟩, src,
      precs_keep I M rfl, fun th i ids l h => I.ps.vk th i ids l (vk _ _ _ _ _ nofun h), fun e he q => ppend_keep I M e
        ((pend.2 e he).resolve_right fun ⟨_, _, _, _, _, _, _, u, _⟩ => by rw [u] at q; cases q) q⟩
    · rcases pend.2 e he with q | ⟨q1, q2⟩
      · exact pend_keep I M e q np
      · rw [if_pos q1]; exact .inr q2
    · have o' : look x.1.opened n = none := by
        cases q : look x.1.opened n with
        | none => rfl
        | some t => rw [g.opened _ _ q] at o; cases o
      obtain ⟨e, he, q⟩ := I.waits n P m hs ρ (reg_back I M F.base r r.entry) o' ne
      exact ⟨e, g.pend e he, q⟩
    · rcases link e he with q | ⟨rid, i, a, p, q⟩
      · exact link_keep I M e q
      · obtain ⟨Q, d, t, e1, e2, e3⟩ := p.mono B M; obtain ⟨Q', d', t', f1, f2, f3⟩ := q.mono B M
        exact .inr ⟨Q, Q', rid, a, d, d', t, t', e1.trans f1.symm, e2, f2, e3.symm, f3.symm⟩
    · rcases expo n o (.inr k) nh with q | q | ⟨_, _, _, q, _⟩
      · exact ((expo_keep I M n q).resolve_left nh).1 k
      · exact q
      · rw [q.opens I] at k; cases k
    · rcases expo n o (.inl k) nh with q | ⟨_, _, _, _, _, q⟩ | ⟨rid, i, a, p, q⟩
      · exact ((expo_keep I M n q).resolve_left nh).2 k
      · rw [q] at k; cases k
      · obtain ⟨Q, d, t, e1, e2, e3⟩ := p.mono B M
        exact ⟨Q, rid, a, d, t, e2, e3, e1 ▸ q.imp id (M.aud B)⟩
  have mv : Moves c σ s s y := ⟨.refl s, rfl, rfl, rfl, fun _ h => .inl h, .inl rfl, .inl ⟨rfl, rfl⟩,
    fun Q h nf => (I.stat Q h nf).grow (.refl s) g, fun Q h => ⟨Q, h, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ h => h⟩
  exact { toInvS := F.invS st.same I.rids rfl rfl rfl mv.stat mv.keep (known_same B M (.inl rfl)) (fun _ h => .inl h) sl
            (newp.mono fun k w => w.elim (·.allowed) fun ⟨i, j, r, e, q⟩ => ⟨fun _ _ _ e' => (by rw [e] at e'; cases e'), fun _ _ _ e' => (by
              rw [e] at e'; cases e'; exact .inr q), fun _ _ _ _ _ e' => (by rw [e] at e'; cases e'), fun _ _ _ e' => by rw [e] at e'; cases e'⟩)
          toInvG := F.invG ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ st.same rfl (Nat.le_refl _) hu (.of_eq (by rw [hw])) fun k h => .inl (hk ▸ h)
          toInvI := F.invI ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ mv rfl (by rw [hw]) (by rw [hw]) (by rw [hw]) }

end E2E.AR
