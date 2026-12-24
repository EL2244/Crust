import Model.TR.EmU
import Model.TR.FmC
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q : RProc K} {m : Inner} {hs : List Nat}
  {ρ : Rec K} {cur cur' : Option (RProc K)}

structure EmSk (s s' : RWorld K) : Prop where
  rest : s' = { s with procs := s'.procs }
  back : ∀ Q' ∈ s'.procs, ∃ Q ∈ s.procs, Q' = { Q with sk := Q'.sk }
  fwd : ∀ Q ∈ s.procs, ∃ k, { Q with sk := k } ∈ s'.procs
  cnt : s.procs.countP (·.rid.isSome) ≤ s'.procs.countP (·.rid.isSome)
theorem EmSk.refl (s : RWorld K) : EmSk s s := ⟨rfl, fun Q h => ⟨Q, h, rfl⟩, fun Q h => ⟨Q.sk, h⟩, Nat.le_refl _⟩
theorem EmSk.ext (S : EmSk s s') : Ext s s' := by
  rw [S.rest]; exact ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
structure EmR (z : RW K) (y : SB K) (z' : RW K) : Prop where
  w1 : z'.w.1 = z.w.1
  w2 : z'.w.2.1 = z.w.2.1
  w3 : z'.w.2.2.2 = z.w.2.2.2
  used : z'.used = z.used
  known : (∀ k ∈ z.known, k ∈ z'.known) ∧ ∀ k ∈ z'.known, k ∈ z.known ∨ (look y.1.opened k.1).isSome
theorem EmR.of (h : z' = { z with x := z'.x }) : EmR z y z' := by
  rw [h]; exact ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h⟩
structure EmSh (σ σ' : Sh K) : Prop where
  rest : σ' = { σ with recs := σ'.recs, w := σ'.w }
  rids : σ'.w.rids = σ.w.rids
  recs : ∀ a v, look σ.recs a = some v → look σ'.recs a = some v
theorem EmSh.refl (σ : Sh K) : EmSh σ σ := ⟨rfl, rfl, fun _ _ h => h⟩
theorem em_mono (e : Ext s s') (g : Grow x y) (H : EmSh σ σ') (R : EmR z y z') : Mono s x σ z s' y σ' z' := by
  have M := Mono.quiet (σ := σ) e g σ'.w (by rw [H.rids]; exact List.prefix_rfl) [] R.w1 R.w2 R.w3 (fun _ h => R.used ▸ h) R.known.1
  rw [H.rest]
  exact { M with recs := H.recs }
def EmKnown (c : Cx) (cur : Option (RProc K)) (s : RWorld K) (x : SB K) (σ : Sh K) (cur' : Option (RProc K)) (s' : RWorld K) (y : SB K)
    (σ' : Sh K) : Prop :=
  ∀ P m hs ρ, Known c cur s x σ P m hs ρ → ∃ P' hs' ρ', Known c cur' s' y σ' P' m hs' ρ' ∧ P'.i = P.i ∧ P'.th = P.th ∧ P'.hd = P.hd ∧
    P'.round = P.round ∧ ρ'.tl = ρ.tl ∧ ∀ j ∈ others c.U P, y.1.name (P'.pk j) = x.1.name (P.pk j)
theorem em_known_same (B : Ground c s x σ) (M : Mono s x σ z s' y σ' z') : EmKnown c cur s x σ cur s' y σ' := fun P _ hs ρ h =>
  let ⟨_, co⟩ := h.sent.1.core'
  ⟨P, hs, ρ, M.knownS B (.inr rfl) h, rfl, rfl, rfl, rfl, rfl, fun _ hj => M.pkName B co hj⟩
theorem em_static_sk (h : Static c s x P) (k : Nat) : Static c s x { P with sk := k } := by cases h; constructor <;> assumption
theorem em_left (I : Inv0 c cur s x σ z) (S : EmSk s s') (g : Grow x y) (H : EmSh σ σ') (R : EmR z y z') (same : Same y z') (so : Sound y)
    (kn : EmKnown c cur s x σ cur' s' y σ')
    (recs : ∀ n ρ, look σ'.recs n = some ρ → ∃ P m hs, Reg c s' y σ' n P m hs ρ)
    (vk : ∀ th i ids l, .vk th i false ids l ∈ y.1.names → (look σ'.recs (.vk th i false ids l)).isSome)
    (pend : y.1.pend = x.1.pend ∨ ∃ e P hs ρ, y.1.pend = e :: x.1.pend ∧ isFail e.sk = false ∧ (∀ d ∈ x.1.pend, d.sk ≠ e.sk) ∧
      Reg c s' y σ' e.sk P e.m hs ρ ∧ e.hs = hs.map y.1.name)
    (waits : ∀ n P m hs ρ, Reg c s' y σ' n P m hs ρ → look y.1.opened n = none → cur' ≠ some P → ∃ e ∈ y.1.pend, e.sk = n)
    (fvk : ∀ th i ids l, .vk th i true ids l ∈ y.1.names → .vk th i true ids l ∈ x.1.names)
    (pvk : ∀ th i ids l, .vk th i none ids l ∈ y.1.names → .vk th i none ids l ∈ x.1.names) (lk : y.1.link = x.1.link)
    (expo : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome ∨
      ∃ P m hs ρ Q m' ρ', Sent c s x P m hs ρ ∧ Anc σ P ∧ Open c s' y σ' Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.hd = P.hd ∧
        Q.round = P.round ∧ csOf Q = csOf P ∧ ∃ d ∈ hs, Cls x.1 (x.1.name d) n)
    (newp : ∀ k v, look y.1.priv k = some v → look x.1.priv k = some v ∨ (∃ a j i, k.2 = .thash a j i) ∨
      ∃ i j th, k.2 = .vtag i j th false ∧ ∃ P m hs ρ, Known c cur' s' y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧
        j ∈ peers c.U P.hd P.i P.round ∧ y.1.name (P.pk j) = k.1) : Inv0 c cur' s' y σ' z' := by
  have B := I.ground
  have M : Mono s x σ z s' y σ' z' := em_mono S.ext g H R
  have ed : s'.disk = s.disk := by rw [S.rest]
  have B' : Base c s' y := B.toBase.grow g so ed
  have F : Hold c cur s x σ z s' y σ' z' := ⟨I, M, B', by rw [H.rest]⟩
  have E : SameI σ σ' := by rw [H.rest]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have st : ∀ Q ∈ s'.procs, Static c s' y Q := fun Q' h => by
    obtain ⟨Q, a, e⟩ := S.back Q' h; rw [e]; exact em_static_sk ((I.stat Q a).grow M.ext g) _
  have mv : Moves c σ s s' y := ⟨S.ext, ed, by rw [S.rest], by rw [S.rest], fun a h => .inl (by rw [S.rest] at h; exact h),
    .inl (by rw [S.rest]), .inl ⟨by rw [S.rest], by rw [S.rest]⟩, st, fun Q h => let ⟨_, a⟩ := S.fwd Q h; ⟨_, a, rfl, rfl⟩, S.cnt,
    fun _ _ _ h => by rw [S.rest] at h; exact h⟩
  have tw : ∀ {Q rid}, Two σ' Q rid → Two σ Q rid := fun h => ⟨E.two ▸ h.1, h.2⟩
  have el : σ'.line = σ.line := by rw [H.rest]
  have es : σ'.shown = σ.shown := by rw [H.rest]
  have hsn : ∀ {P m hs ρ}, Sent c s x P m hs ρ → hs.map y.1.name = hs.map x.1.name := fun h => List.map_congr_left fun d hd => by
    obtain ⟨u, co, _, e⟩ := h.core
    obtain ⟨_, _, a, _, q⟩ := hs_spec B.toBase co (e ▸ hd)
    exact g.name (co.seeds_lt d (List.mem_of_getElem? q))
  have old : ∀ e ∈ x.1.pend, isPh e.sk = false → if isFail e.sk then e.m = ({}, []) ∧ ∃ Q rid ids l, Two σ' Q rid ∧ e.sk = .vk rid Q.i true ids l ∧
      e.hs = secretsOf y.1 Q else ∃ P hs ρ, Reg c s' y σ' e.sk P e.m hs ρ ∧ e.hs = hs.map y.1.name := fun e he np => by
    have := I.pend.2 e he np
    split <;> rename_i q
    · rw [if_pos q] at this
      obtain ⟨a, Q, rid, ids, l, t, b, d⟩ := this
      exact ⟨a, Q, rid, ids, l, M.twoM t, b, by rw [secrets_grow B g t.1]; exact d⟩
    · rw [if_neg q] at this
      obtain ⟨P, hs, ρ, r, d⟩ := this
      exact ⟨P, hs, ρ, M.reg B r, by rw [hsn r.sent]; exact d⟩
  refine { toInvG := F.invG E.toSameG same mv.rids S.cnt R.used (.of_eq R.w3) fun k h => (R.known.2 k h).imp_right fun q => .inr (.inl q)
           toInvI := F.invI E mv H.rids R.w1 R.w2 R.w3
           same := same, sound := so, rids := H.rids.trans (I.rids.trans mv.rids.symm), stat := st
           two := fun Q h => let ⟨P, u, ρ, a, b⟩ := I.two Q (E.two ▸ h); ⟨P, u, ρ, a.grow M.ext g, b⟩
           recs := recs, vk := vk, waits := waits
           true_msg := fun n m h => let ⟨P, hs, ρ, r⟩ := I.true_msg n m (F.msgs ▸ h); ⟨P, hs, ρ, M.reg B r⟩
           pend := ?_, line := fun rid r th => ?_, vtag := fun k i j th v h => ?_, ftag := fun k i j a v h => ?_
           echo := fun k nm i j th v u h => ?_, nonce := fun k e l v h => ?_
           shown := fun k h => twSome (fun _ => g.val) (I.shown k (es ▸ h)), logged := fun P m ρ o e he => ?_
           fvk := fun a i ids l h => ?_, burnt := fun rid h => ?_, link := link_step I M lk, expo := expo_step I M expo
           src := I.src.grow g lk
           ps := PS.keep I M (by rw [H.rest]) pvk (fun d hd q => ?pp) fun k i j th v h => ?pt }
  case pp =>
    rcases pend with e | ⟨e, P, hs, ρ, a1, _, _, a4, _⟩
    · exact e ▸ hd
    · rw [a1] at hd
      refine (List.mem_cons.1 hd).resolve_left fun u => ?_
      obtain ⟨_, _, w, _⟩ := a4.sealed.isVk
      rw [u, ← a4.name, w] at q; cases q
  case pt =>
    rcases newp _ _ h with h | ⟨_, _, _, e⟩ | ⟨_, _, _, e, _⟩
    · exact h
    · cases e
    · cases e
  · rcases pend with e | ⟨e, P, hs, ρ, a1, a2, a3, a4, a5⟩
    · rw [e]; exact ⟨I.pend.1, old⟩
    · rw [a1, List.filter_cons_of_pos (by simp [a2]), List.map_cons]
      refine ⟨List.nodup_cons.2 ⟨fun q => ?_, I.pend.1⟩, fun d hd => ?_⟩
      · obtain ⟨d, hd, q⟩ := List.mem_map.1 q; exact a3 d (List.mem_filter.1 hd).1 q
      · rcases List.mem_cons.1 hd with rfl | hd
        · intro _; rw [if_neg (by simp [a2])]; exact ⟨P, hs, ρ, a4, a5⟩
        · exact old d hd
  · rw [el, I.line]; exact ⟨fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn o, r⟩, fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn' o, r⟩⟩
  · rcases newp _ _ h with h | ⟨_, _, _, e⟩ | ⟨_, _, _, e, r⟩
    · obtain ⟨P, m, hs, ρ, a1, a3, a4, a5, a6⟩ := I.vtag k i j th v h
      obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, _, b6⟩ := kn P m hs ρ a1
      exact ⟨P', m, hs', ρ', b1, b2.trans a3, b3.trans a4, by rw [b4, b2, b5]; exact a5, (b6 j (peers_others a5)).trans a6⟩
    · cases e
    · cases e; exact r
  · rcases newp _ _ h with h | ⟨_, _, _, e⟩ | ⟨_, _, _, e, _⟩
    · obtain ⟨Q, a1, a2, a3, a4, a5, a6⟩ := I.ftag k i j a v h
      exact ⟨Q, M.twoM a1, a2, a3, a4, (M.pkTwo B a1.1 a4).trans a5, M.ext.log _ a6⟩
    · cases e
    · cases e
  · rcases newp _ _ h with h | ⟨_, _, _, e⟩ | ⟨_, _, _, e, _⟩
    · rcases I.echo k nm i j th v u h with ⟨P, m, hs, ρ, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a, b⟩ | a
      · obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, b6, b7⟩ := kn P m hs ρ a1
        obtain ⟨_, co⟩ := a1.sent.1.core'
        refine .inl ⟨P', m, hs', ρ', b1, b2.trans a2, b3.trans a3, b6 ▸ a4, ?_,
          (b7 j (peers_others ((B.toBase.says co).tl _ a4))).trans a6, fun q => M.shown _ (a7 (b5 ▸ q))⟩
        rw [a5]; unfold RProc.at; rw [b4]
      · exact .inr (.inl ⟨M.shown _ a, M.phTag B b fun _ q => E.lau ▸ q⟩)
      · exact .inr (.inr (M.pecho B a))
    · cases e
    · cases e
  · rcases newp _ _ h with h | ⟨_, _, _, e⟩ | ⟨_, _, _, e, _⟩
    · obtain ⟨Q, a, b, d⟩ := I.nonce k e l v h
      obtain ⟨k', hk⟩ := S.fwd Q a
      exact ⟨_, hk, b, (g.name (I.stat Q a).sv_lt).trans d⟩
    · cases e
    · cases e
  · obtain ⟨u, co⟩ := (F.opn' o).core
    have sy := B.toBase.says co
    have := I.logged P m ρ (F.opn' o) e he
    rw [M.pkName B co (peers_others (sy.tl e he)), M.num B sy.rid.2.1]
    exact ⟨M.shown _ this.1, fun a b => M.logged (this.2 a (E.burnt ▸ b))⟩
  · obtain ⟨Q, sk, a1, a2, a3, a4, a5, a6, a7⟩ := I.fvk a i ids l (fvk _ _ _ _ h)
    exact ⟨Q, sk, M.twoM a1, a2, a3, a4.grow (B.two_lt a1.1).1 g, (g.name a4.lt).trans a5, by rw [H.rest]; exact a6, M.ext.log _ a7⟩
  · obtain ⟨Q, a, t, k, f⟩ := I.burnt rid (E.burnt ▸ h)
    exact ⟨Q, el ▸ a, M.twoM t, k, fun i hi => ⟨M.ext.log _ (f i hi).1, let ⟨Q', u, v⟩ := (f i hi).2; ⟨Q', M.twoM u, v⟩⟩⟩

theorem em_same (I : Inv0 c cur s x σ z) (g : Grow x y) (H : EmSh σ σ') (hr : σ'.recs = σ.recs) (R : EmR z y z') (same : Same y z')
    (so : Sound y) (vk : ∀ th i w ids l, .vk th i w ids l ∈ y.1.names → .vk th i w ids l ∈ x.1.names) (pd : y.1.pend = x.1.pend)
    (lk : y.1.link = x.1.link)
    (expo : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome ∨
      ∃ P m hs ρ Q m' ρ', Sent c s x P m hs ρ ∧ Anc σ P ∧ Open c s y σ' Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.hd = P.hd ∧
        Q.round = P.round ∧ csOf Q = csOf P ∧ ∃ d ∈ hs, Cls x.1 (x.1.name d) n)
    (newp : ∀ k v, look y.1.priv k = some v → look x.1.priv k = some v ∨ (∃ a j i, k.2 = .thash a j i) ∨
      ∃ i j th, k.2 = .vtag i j th false ∧ ∃ P m hs ρ, Known c cur s y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧
        j ∈ peers c.U P.hd P.i P.round ∧ y.1.name (P.pk j) = k.1) : Inv0 c cur s y σ' z' := by
  have B := I.ground
  have M : Mono s x σ z s y σ' z' := em_mono (.refl s) g H R
  refine em_left I (.refl s) g H R same so (em_known_same B M)
    (fun n r h => let ⟨P, m, hs, a⟩ := I.recs n r (hr ▸ h); ⟨P, m, hs, M.reg B a⟩) (fun th i ids l h => hr ▸ I.vk th i ids l (vk _ _ _ _ _ h))
    (.inl pd) (fun n P m hs r a o k => ?_) (fun _ _ _ _ => vk _ _ _ _ _) (fun _ _ _ _ => vk _ _ _ _ _) lk expo newp
  rw [pd]
  refine I.waits n P m hs r (reg_back I M (B.toBase.grow g so rfl) a (hr ▸ a.entry)) ?_ k
  cases q : look x.1.opened n with
  | none => rfl
  | some t => rw [g.opened _ _ q] at o; cases o

end E2E.TR
