import Model.AR.EmX
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q C : RProc K} {m m' : Inner}
  {hs hs' : List Nat} {ρ ρ' : Rec K}
attribute [local irreducible] regSh

theorem em_bind_ret {Q A α : Type} (T : Skel.Prog Q A α) : T.bind .ret = T := by
  induction T with
  | ret => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
theorem em_mapR {α : Type} {γ : Type} {D : α → SB K → Prop} {T : BP K α} {T' : M K α} {S : SB K → RW K → Prop} {φ : α → M K γ} {ψ : α → γ}
    (h : Tri c No T T' x z fun a y b v => b = a ∧ S y v) (hφ : ∀ a, φ a = .ret (ψ a)) :
    Tri c D T (T'.bind φ) x z fun a y b v => b = ψ a ∧ S y v := by
  rw [← em_bind_ret T]
  exact Tri.bind (h.mono (fun _ _ _ _ h => h) fun _ _ d => d.elim) fun a y b v q => by rw [q.1, hφ a]; exact Tri.ret ⟨rfl, q.2⟩
theorem em_now (hA : StAdvance K) {β : Type} (I : Inv0 c none s x σ z) (r : Reg c s x σ (x.1.name C.sk) C m hs ρ)
    (hm : look σ.msgs (x.1.name C.sk) = none) (os : (look x.1.opened (x.1.name C.sk)).isSome)
    (opn : ∀ th i ids l, .vk th i false ids l ≠ x.1.name C.sk →
      ((look σ.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome))
    (hb : ∀ a i ids l, (look x.1.opened (.vk a i true ids l)).isSome → a ∈ σ.burnt ∨ Gone x (.vk a i true ids l)) (hw : Warm x)
    (dw : Down c s x σ)
    (φ : Sh K → Bytes → M K β) (ψ : Sh K → Bytes → β) (hφ : ∀ a b, φ a b = .ret (ψ a b)) :
    Tri c (fun _ _ => Doom c.U s) (getBytes (.seal C.sk C.th C.i false m hs))
      ((advance c.U c.cap σ (x.1.name C.sk) ρ).bind fun u =>
        (loc c.cd c.nk c.cm u.2 (getBytes (.seal C.sk C.th C.i false u.1 hs))).bind (φ u.2)) x z
      fun a y b v => ∃ σ', b = ψ σ' a ∧ EmEnd c s x σ z s C m hs ρ y σ' v := by
  obtain ⟨_, co⟩ := r.sent.core'
  rcases em_due_or I r hm (fun th i ids l o ne => (opn th i ids l ne).2 o) dw (fun _ h => nomatch h)
    (fun th i ids l h => by
      by_cases q : .vk th i false ids l = x.1.name C.sk
      · rw [q]; exact os
      · exact (opn th i ids l q).1 h) (fun _ _ _ _ _ _ _ => hw.at I.sound _) (fun j hj => by
      have := I.partners co (r.sealed.allTags I.sound os) j hj
      split at this
      · exact .inl this
      · obtain ⟨Q, m', hs', ρ', k, r⟩ := this; exact .inr ⟨Q, m', hs', ρ', k.sent.1, k.sent.2, r⟩) with D | d
  · refine Tri.bindR (hA c _ s x σ z C m hs ρ D) fun u v ⟨a1, a2, a3, a4, a5, _, _, a8, _⟩ => ?_
    rw [a1]
    refine (em_mapR (ψ := ψ _) (em_seal_open ⟨a2, fun th i ids l => ?_, fun a i ids l h => a8 ▸ hb a i ids l h, hw⟩ r.sent (a3.anc r.anc)
      r.sealed os (by rw [a3.recs _ _ r.entry]; rfl)) (hφ _)).mono (fun a y' b v' ⟨e, E⟩ => ⟨_, e, E.from a3 a4⟩) fun _ _ d => d
    rw [a5, em_look_cons]; split
    · rename_i q; rw [← q]; exact ⟨fun _ => os, fun _ => rfl⟩
    · rename_i q; exact opn _ _ _ _ fun e => q e.symm
  · exact Tri.doom (em_postT d)
noncomputable def emPick (c : Cx) (σ : Sh K) (b : ISt K) (n : KN K) (ρ : Rec K) (ph : Inner) : M K (Inner × Sh K) :=
  if b.bytes n = none then .ret (((b.pend.find? (·.sk = n)).map (·.m)).getD ph, σ)
  else match look σ.msgs n with | some m => .ret (m, σ) | none => advance c.U c.cap σ n ρ
theorem em_tail (hA : StAdvance K) {β : Type} (L : EmLI c s C m hs ρ x σ z) (S : EmSk s s') {k : Nat} {v : RW K} {ph : Inner}
    (sent : ∀ j ∈ peers c.U C.hd C.i C.round, (valAt x.1 (x.1.name (C.pk j)) (.vtag C.i j C.th false)).isSome) (st : SealStep x z y v)
    (o : VkeyOut x z C.th C.i false ((peers c.U C.hd C.i C.round).map fun j => (j, C.pk j)) k y v)
    (sh : m.shape = ph.shape) (φ : Sh K → Bytes → M K β) (ψ : Sh K → Bytes → β) (hφ : ∀ a b, φ a b = .ret (ψ a b)) :
    Tri c (fun _ _ => Doom c.U s') (getBytes (.seal k C.th C.i false m hs))
      (M.bind (emPick c (regSh σ (y.1.name k) { ρ with P := { ρ.P with sk := k } }) v.x.1 (y.1.name k) { ρ with P := { ρ.P with sk := k } } ph)
        fun u => (loc c.cd c.nk c.cm u.2 (getBytes (.seal k C.th C.i false u.1 hs))).bind (φ u.2)) y v
      fun a y' b v' => ∃ σ', b = ψ σ' a ∧ EmEnd c s x σ z s' { C with sk := k } m hs { ρ with P := { ρ.P with sk := k } } y' σ' v' := by
  have I := L.inv; have B := I.toInv0.ground
  have g := st.grow; have so := st.sound
  obtain ⟨r, e3, e4, nk⟩ := o.name
  obtain ⟨_, co⟩ := L.sent.core'
  have pkn : ∀ j ∈ peers c.U C.hd C.i C.round, y.1.name (C.pk j) = x.1.name (C.pk j) := fun j hj => g.name (co.pk_lt j (peers_others hj))
  have sl : Sealed c.U y { C with sk := k } := by
    refine ⟨by show k < _; rw [o.names, o.idx]; simp, ⟨r, e3.trans (List.length_map _), fun e he => ?_, nk⟩, fun j hj => ?_⟩
    · have := e4 ((e.1, x.1.name (C.pk e.1)), e.2) (by
        rw [List.map_map, List.zip_map_left]; exact List.mem_map.2 ⟨e, he, rfl⟩)
      show CompN y C.th C.i false (e.1, y.1.name (C.pk e.1)) e.2
      rw [pkn _ (List.of_mem_zip he).1]; exact this
    · show (valAt y.1 (y.1.name (C.pk j)) _).isSome
      rw [pkn j hj]; exact twSome (fun _ => g.val) (sent j hj)
  have by' : y.1.bytes (y.1.name k) = look y.1.opened (y.1.name k) := em_bytes sl
  have bv : v.x.1.bytes (y.1.name k) = look y.1.opened (y.1.name k) := (st.same.bytes _).trans by'
  have rw0 : ∀ n r, (regSh σ n r).w = σ.w ∧ (regSh σ n r).msgs = σ.msgs ∧ (regSh σ n r).burnt = σ.burnt := fun n r => by
    rw [regSh_eq]; exact ⟨rfl, rfl, rfl⟩
  have ops : ∀ n, (look y.1.opened n).isSome → n ≠ y.1.name k → n.opens ≠ some .tag → (look x.1.opened n).isSome := fun n h ne nt => by
    rcases o.opened n with e | ⟨_, e | e⟩
    · exact e ▸ h
    · exact absurd e nt
    · exact absurd e.1 ne
  have hw : Warm y := I.warm.grow I.sound g
  have np : NewP x y fun a => Hot y a.1 := fun a u h => (o.priv a u h).imp_right (·.1)
  have op : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome := fun n h q =>
    ops n h (fun e => by rw [e, nk] at q; rcases q with q | q <;> cases q) fun e => by rw [e] at q; rcases q with q | q <;> cases q
  have hb : ∀ a i ids l, (look y.1.opened (.vk a i true ids l)).isSome → a ∈ σ.burnt ∨ Gone y (.vk a i true ids l) := fun a i ids l h =>
    (I.burns _ _ _ _ (ops _ h (fun e => by rw [nk] at e; cases e) nofun)).imp_right (·.grow g)
  have opn : ∀ th i ids l, .vk th i false ids l ≠ y.1.name k →
      ((look σ.msgs (.vk th i false ids l)).isSome ↔ (look y.1.opened (.vk th i false ids l)).isSome) := fun th i ids l ne => by
    rw [I.msgs]; exact ⟨twSome (g.opened _), fun h => ops _ h ne nofun⟩
  have S₀ := (L.sent.grow (.refl s) g).setSk k
  unfold emPick
  by_cases ho : look y.1.opened (y.1.name k) = none
  · rw [if_pos (bv.trans ho)]
    have hn : hs.map y.1.name = hs.map x.1.name := List.map_congr_left fun d hd => by
      obtain ⟨u, co, _, e⟩ := L.sent.core
      obtain ⟨_, _, _, _, q⟩ := hs_spec B.toBase co (e ▸ hd)
      exact g.name (co.seeds_lt d (List.mem_of_getElem? q))
    refine (em_mapR (Tri.sealV st.same so k C.th C.i m _ ph hs ⟨_, _, nk⟩ (fun a ha => ?_) (o.pend.1 ▸ I.pend.1)
      (fun d hd => em_pend_of I.toInv0 g so S₀ sl d (o.pend.1 ▸ hd)) sh (if_pos (by'.trans ho)).symm) (hφ _)).mono
      (fun a y' b v' ⟨e, st', p⟩ => ⟨_, e, ?_⟩) fun _ _ d => d
    · rw [(List.map_inj_left.1 hn) a ha]; exact em_secret I.toInv0 L.sent L.anc a ha
    · have g' := st'.grow
      have n' : y'.1.name k = y.1.name k := g'.name sl.lt
      have nm' : y'.1.name = y.1.name := by funext a; unfold ISt.name; rw [p.names]
      obtain ⟨_, c₀⟩ := S₀.core'
      have sl' : Sealed c.U y' { C with sk := k } := sl.grow c₀.pk_lt g'
      obtain ⟨I', M, Q, hs₁, ρ', rg⟩ := em_reg (z' := v') L S k (g.trans g') st'.sound st'.same (.of (by rw [st'.right, st.right])) sl'
        (by rw [p.names, n']; exact o.names) (fun a u h => (np a u (p.priv ▸ h)).imp_right (·.grow g')) (by
          rw [nm', ← o.pend.1]
          exact p.new.elim .inl fun no => p.pend.imp (·.1) fun q => ⟨no, q.2.2⟩) (fun _ => by
          rw [n']; rcases p.pend with ⟨a, b⟩ | ⟨_, _, a, b, e⟩
          · rw [a]; exact let ⟨d, u, w, _⟩ := b ho; ⟨d, u, w⟩
          · exact ⟨_, e ▸ List.mem_cons_self, rfl⟩) (p.link.trans o.link) fun n h q =>
          op n ((p.opened n h).resolve_right fun w => by rw [ho] at w; cases w.1) q
      rw [n'] at I' M rg
      refine ⟨⟨I', fun th i ids l => ?_, fun a i ids l h => (rw0 _ _).2.2 ▸ (hb a i ids l (p.vk .. ▸ h)).imp_right (·.grow g'),
        hw.grow so g'⟩, M, (rw0 _ _).1,
        (L.sent.grow S.ext (g.trans g')).setSk _, sl', by show (look _ (y'.1.name _)).isSome; rw [n', rg.entry]; rfl⟩
      rw [(rw0 _ _).2.1, p.vk, I.msgs]
      exact ⟨twSome (g.opened _), fun h => ops _ h (fun e => by rw [e, ho] at h; cases h) nofun⟩
  · rw [if_neg fun q => ho (bv.symm.trans q)]
    obtain ⟨I', M, Q, hs₁, ρ', rg⟩ := em_reg L S k g so st.same (.of st.right) sl o.names np (.inl o.pend.1) (fun q => absurd q ho) o.link op
    have S₁ := (L.sent.grow S.ext g).setSk k
    have A₁ : Anc (regSh σ (y.1.name k) { ρ with P := { ρ.P with sk := k } }) { C with sk := k } := M.anc L.anc
    have os : (look y.1.opened (y.1.name k)).isSome := Option.isSome_iff_ne_none.2 ho
    cases hm : look (regSh σ (y.1.name k) { ρ with P := { ρ.P with sk := k } }).msgs (y.1.name k) with
    | some m₂ =>
      obtain ⟨Q₂, _, ρ₂, a⟩ := (I'.true_msg _ _ hm).resolve_right (em_warm I'.base S₁ sl)
      have t := em_sk_eq a.sealed sl a.name
      have em := (I'.base.twin a.sent S₁ t.1 t.2).2.1
      subst em
      refine (em_mapR (em_seal_open ⟨I', fun th i ids l => ?_, fun a i ids l h => (rw0 _ _).2.2 ▸ hb a i ids l h, hw⟩ S₁ A₁ sl os
        (by show (look _ (y.1.name _)).isSome; rw [rg.entry]; rfl)) (hφ _)).mono
        (fun a y' b v' ⟨e, E⟩ => ⟨_, e, E.from M (rw0 _ _).1⟩) fun _ _ d => d
      by_cases q : .vk th i false ids l = y.1.name k
      · rw [q, hm, os]; simp
      · rw [(rw0 _ _).2.1]; exact opn _ _ _ _ q
    | none =>
      have nx : look σ.recs (y.1.name k) = none := by
        cases q : look σ.recs (y.1.name k) with
        | none => rfl
        | some r₁ =>
          obtain ⟨Q₁, _, _, a⟩ := (I.recs _ _ q).resolve_right fun w => em_warm I'.base S₁ sl (w.1.grow g)
          obtain ⟨_, _, _, mem⟩ := a.sealed.isVk
          rcases o.opened (y.1.name k) with e | ⟨_, e | ⟨_, no⟩⟩
          · rw [e, nk, ← I.msgs, ← nk, ← (rw0 _ _).2.1, hm] at os; cases os
          · rw [nk] at e; cases e
          · exact absurd (a.name ▸ mem) no
      have rg' : Reg c s' y (regSh σ (y.1.name k) { ρ with P := { ρ.P with sk := k } }) (y.1.name k)
        { C with sk := k } m hs { ρ with P := { ρ.P with sk := k } } := ⟨S₁, sl, A₁, rfl, by rw [regSh_look, if_pos ⟨rfl, nx⟩]⟩
      have ob := fun {Q m' ρ'} (h : Open c s' y _ Q m' ρ') => open_back I.toInv0 M I'.base h ((rw0 _ _).2.1 ▸ h.2)
      exact (em_now (C := { C with sk := k }) hA I' rg' hm os (fun th i ids l ne => by rw [(rw0 _ _).2.1]; exact opn _ _ _ _ ne)
        (fun a i ids l h => (rw0 _ _).2.2 ▸ hb a i ids l h) hw
        (fun Q m' ρ' o h => let ⟨Q₀, m₀, ρ₀, o₀, r⟩ := em_down I Q m' ρ' (ob o) h; ⟨Q₀, m₀, ρ₀, M.opn B o₀, r⟩) φ ψ hφ).mono
        (fun a y' b v' ⟨σ', e, E⟩ => ⟨σ', e, E.from M (rw0 _ _).1⟩) fun _ _ d => d

end E2E.AR
