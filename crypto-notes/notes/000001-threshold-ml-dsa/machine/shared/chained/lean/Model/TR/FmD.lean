import Model.TR.FmC
import Model.TR.BxB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {cur cur' : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K}
  {P Q : RProc K} {m : Inner} {hs : List Nat} {ρ : Rec K}

def StaysKnown (c : Cx) (cur : Option (RProc K)) (s : RWorld K) (x : SB K) (σ : Sh K) (cur' : Option (RProc K)) (s' : RWorld K) (y : SB K)
    (σ' : Sh K) : Prop :=
  ∀ P m hs ρ, Known c cur s x σ P m hs ρ → ∃ P' hs' ρ', Known c cur' s' y σ' P' m hs' ρ' ∧ P'.i = P.i ∧ P'.th = P.th ∧ P'.hd = P.hd ∧
    P'.round = P.round ∧ ρ'.tl = ρ.tl ∧ ∀ j ∈ others c.U P, y.1.name (P'.pk j) = x.1.name (P.pk j)
theorem known_same (B : Ground c s x σ) (M : Mono s x σ z s' y σ' z') (cu : cur = none ∨ cur = cur') :
    StaysKnown c cur s x σ cur' s' y σ' := fun P _ hs ρ h =>
  let ⟨_, co⟩ := h.sent.1.core'
  ⟨P, hs, ρ, M.knownS B cu h, rfl, rfl, rfl, rfl, rfl, fun _ hj => M.pkName B co hj⟩
structure Allowed (c : Cx) (cur' : Option (RProc K)) (s' : RWorld K) (y : SB K) (σ' : Sh K) (z' : RW K) (k : GK K) : Prop where
  vtag : ∀ i j th, k.2 = .vtag i j th false → ∃ P m hs ρ, Known c cur' s' y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧
    j ∈ peers c.U P.hd P.i P.round ∧ y.1.name (P.pk j) = k.1
  ftag : ∀ i j rid, k.2 = .vtag i j rid true → ∃ Q, Two σ' Q rid ∧ Q.i = i ∧ Q.hd.kind = .batch ∧ j ∈ others c.U Q ∧
    y.1.name (Q.pk j) = k.1 ∧ .failed Q.hd rid i ∈ s'.log
  echo : ∀ nm i j th v, k.2 = .echo nm i j th v →
    (∃ P m hs ρ, Known c cur' s' y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧ (nm, j) ∈ ρ.tl ∧ v = tval (P.at c.U).f nm m.1.ent j ∧
      y.1.name (P.pk j) = k.1 ∧ (P.round = 3 → k ∈ σ'.shown)) ∨ (k ∈ σ'.shown ∧ PhTag c s' y σ' z' k.1 nm i j th v) ∨
      PEcho c s' y σ' k.1 nm i j th v
  nonce : ∀ e u v, k.2 = .nonce e u → look y.1.priv k = some v → ∃ Q ∈ s'.procs, Q.nonce = v.y ∧ y.1.name Q.sv = .der k.1 (.sv e u)
  ptag : ∀ i j th, k.2 = .vtag i j th none →
    ∃ P κ k' nm th' m, PSent c s' y σ' P κ k' nm th th' m ∧ P.i = i ∧ j ∈ pG c.U P ∧ y.1.name (P.pk j) = k.1
def Dull (k : GK K) : Prop := (∀ i j th w, k.2 ≠ .vtag i j th w) ∧ (∀ nm i j th v, k.2 ≠ .echo nm i j th v) ∧ ∀ e u, k.2 ≠ .nonce e u
theorem Dull.allowed {k : GK K} (h : Dull k) : Allowed c cur' s' y σ' z' k :=
  ⟨fun _ _ _ e => absurd e (h.1 _ _ _ _), fun _ _ _ e => absurd e (h.1 _ _ _ _), fun _ _ _ _ _ e => absurd e (h.2.1 _ _ _ _ _),
    fun _ _ _ e => absurd e (h.2.2 _ _), fun _ _ _ e => absurd e (h.1 _ _ _ _)⟩

structure Seals (c : Cx) (cur' : Option (RProc K)) (s' : RWorld K) (y : SB K) (σ' : Sh K) : Prop where
  recs : ∀ n ρ, look σ'.recs n = some ρ → ∃ P m hs, Reg c s' y σ' n P m hs ρ
  vk : ∀ th i ids l, .vk th i false ids l ∈ y.1.names → (look σ'.recs (.vk th i false ids l)).isSome
  pend : ((y.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup ∧ ∀ e ∈ y.1.pend, isPh e.sk = false →
    if isFail e.sk then e.m = ({}, []) ∧ ∃ Q rid ids l, Two σ' Q rid ∧ e.sk = .vk rid Q.i true ids l ∧ e.hs = secretsOf y.1 Q
    else ∃ P hs ρ, Reg c s' y σ' e.sk P e.m hs ρ ∧ e.hs = hs.map y.1.name
  waits : ∀ n P m hs ρ, Reg c s' y σ' n P m hs ρ → look y.1.opened n = none → cur' ≠ some P → ∃ e ∈ y.1.pend, e.sk = n
  fvk : ∀ r i ids l, .vk r i true ids l ∈ y.1.names → ∃ Q sk, Two σ' Q r ∧ Q.i = i ∧ Q.hd.kind = .batch ∧
    SealedAt y Q r true (others c.U Q) sk ∧ y.1.name sk = .vk r i true ids l ∧ look σ'.frecs (.vk r i true ids l) = some (r, Q.hd) ∧
    .failed Q.hd r i ∈ s'.log
  link : ∀ e ∈ y.1.link, ∃ (Q Q' : RProc K) (rid : Y) (n a a' : Nat), Two σ' Q rid ∧ Two σ' Q' rid ∧ Q.i = Q'.i ∧ Q.seeds[n]? = some a ∧
    Q'.seeds[n]? = some a' ∧ e.1 = y.1.name a ∧ e.2.1 = y.1.name a'
  expo : ∀ n, (look y.1.opened n).isSome → (n.opens = some .run → ∃ rid ∈ σ'.burnt, ∃ k l h, n = .der k (.run rid l h)) ∧
    (n.opens = some .seed → ∃ (Q : RProc K) (rid : Y) (a d : Nat), Two σ' Q rid ∧ Q.seeds[a]? = some d ∧ y.1.name d = n ∧
      (rid ∈ σ'.burnt ∨ Aud c s' y σ' rid Q.i a))
  src : LinkSrc y
  precs : ∀ n r, look σ'.precs n = some r → ∃ m, PReg c s' y σ' n r m
  pvk : ∀ th i ids l, .vk th i none ids l ∈ y.1.names → (look σ'.precs (.vk th i none ids l)).isSome
  ppend : ∀ e ∈ y.1.pend, isPh e.sk = true → e.hs = [] ∧ ∃ r, PReg c s' y σ' e.sk r e.m
section parts
variable (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z')
include I M
theorem recs_keep (e : σ'.recs = σ.recs) : ∀ n ρ, look σ'.recs n = some ρ → ∃ P m hs, Reg c s' y σ' n P m hs ρ := fun n ρ h =>
  let ⟨P, m, hs, r⟩ := I.recs n ρ (e ▸ h); ⟨P, m, hs, M.reg I.ground r⟩
omit I in
theorem Sent.hs_lt (B : Base c s x) (h : Sent c s x P m hs ρ) : hs.map y.1.name = hs.map x.1.name := by
  obtain ⟨u, co, _, rfl⟩ := h.core
  refine List.map_congr_left fun a ha => ?_
  unfold hsOf audited at ha; split at ha
  · cases ha
  · obtain ⟨n, _, rfl⟩ := List.mem_map.1 ha
    by_cases l : n < P.seeds.length
    · exact M.grow.name (co.seeds_lt _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]; exact List.getElem_mem l))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt l)]
      exact M.grow.name (Nat.lt_of_le_of_lt (Nat.zero_le _) (B.says co).static.sv_lt)
theorem pend_keep : ∀ e ∈ x.1.pend, isPh e.sk = false →
    if isFail e.sk then e.m = ({}, []) ∧ ∃ Q rid ids l, Two σ' Q rid ∧ e.sk = .vk rid Q.i true ids l ∧ e.hs = secretsOf y.1 Q
    else ∃ P hs ρ, Reg c s' y σ' e.sk P e.m hs ρ ∧ e.hs = hs.map y.1.name := fun e he np => by
  have := I.pend.2 e he np
  split
  · rename_i q; rw [if_pos q] at this
    obtain ⟨a, Q, rid, ids, l, b, d, f⟩ := this
    exact ⟨a, Q, rid, ids, l, M.twoM b, d, by rw [secrets_grow I.ground M.grow b.1]; exact f⟩
  · rename_i q; rw [if_neg q] at this
    obtain ⟨P, hs, ρ, a, b⟩ := this
    exact ⟨P, hs, ρ, M.reg I.ground a, by rw [Sent.hs_lt M I.base a.sent]; exact b⟩
theorem precs_keep (e : σ'.precs = σ.precs) : ∀ n r, look σ'.precs n = some r → ∃ m, PReg c s' y σ' n r m := fun n r h =>
  let ⟨m, a⟩ := I.ps.recs n r (e ▸ h); ⟨m, M.preg I.ground a⟩
theorem ppend_keep : ∀ e ∈ x.1.pend, isPh e.sk = true → e.hs = [] ∧ ∃ r, PReg c s' y σ' e.sk r e.m := fun d hd q =>
  let ⟨a, r, b⟩ := I.ps.pend d hd q; ⟨a, r, M.preg I.ground b⟩
theorem fvk_keep (e : σ'.frecs = σ.frecs) : ∀ r i ids l, .vk r i true ids l ∈ x.1.names → ∃ Q sk, Two σ' Q r ∧ Q.i = i ∧
    Q.hd.kind = .batch ∧ SealedAt y Q r true (others c.U Q) sk ∧ y.1.name sk = .vk r i true ids l ∧
    look σ'.frecs (.vk r i true ids l) = some (r, Q.hd) ∧ .failed Q.hd r i ∈ s'.log := fun r i ids l h =>
  let ⟨Q, sk, a1, a2, a3, a4, a5, a6, a7⟩ := I.fvk r i ids l h
  ⟨Q, sk, M.twoM a1, a2, a3, a4.grow (I.ground.two_lt a1.1).1 M.grow, (M.grow.name a4.lt).trans a5, e ▸ a6, M.ext.log _ a7⟩
theorem link_keep : ∀ e ∈ x.1.link, ∃ (Q Q' : RProc K) (rid : Y) (n a a' : Nat), Two σ' Q rid ∧ Two σ' Q' rid ∧ Q.i = Q'.i ∧
    Q.seeds[n]? = some a ∧ Q'.seeds[n]? = some a' ∧ e.1 = y.1.name a ∧ e.2.1 = y.1.name a' := fun e he =>
  let ⟨Q, Q', rid, n, a, a', b1, b2, b3, b4, b5, b6, b7⟩ := I.link e he
  ⟨Q, Q', rid, n, a, a', M.twoM b1, M.twoM b2, b3, b4, b5,
    by rw [M.grow.name ((I.ground.two_lt b1.1).2.2.1 a (List.mem_of_getElem? b4))]; exact b6,
    by rw [M.grow.name ((I.ground.two_lt b2.1).2.2.1 a' (List.mem_of_getElem? b5))]; exact b7⟩
theorem expo_keep : ∀ n, (look x.1.opened n).isSome → (n.opens = some .run → ∃ rid ∈ σ'.burnt, ∃ k l h, n = .der k (.run rid l h)) ∧
    (n.opens = some .seed → ∃ (Q : RProc K) (rid : Y) (a d : Nat), Two σ' Q rid ∧ Q.seeds[a]? = some d ∧ y.1.name d = n ∧
      (rid ∈ σ'.burnt ∨ Aud c s' y σ' rid Q.i a)) := fun n h =>
  ⟨fun q => let ⟨rid, a, b⟩ := (I.expo n h).1 q; ⟨rid, M.burnt _ a, b⟩, fun q =>
    let ⟨Q, rid, a, d, b1, b2, b3, b4⟩ := (I.expo n h).2 q
    ⟨Q, rid, a, d, M.twoM b1, b2, (M.grow.name ((I.ground.two_lt b1.1).2.2.1 d (List.mem_of_getElem? b2))).trans b3,
      b4.imp (M.burnt _) (M.aud I.ground)⟩⟩
theorem seals_keep (B' : Base c s' y) (cu : cur = none ∨ cur = cur') (e1 : σ'.recs = σ.recs) (e2 : σ'.frecs = σ.frecs)
    (hp : y.1.pend = x.1.pend) (ho : y.1.opened = x.1.opened) (hl : y.1.link = x.1.link)
    (hv : ∀ th i w ids l, .vk th i w ids l ∈ y.1.names → .vk th i w ids l ∈ x.1.names)
    (e3 : σ'.precs = σ.precs := by rfl) : Seals c cur' s' y σ' where
  recs := recs_keep I M e1
  vk := fun th i ids l h => e1 ▸ I.vk th i ids l (hv _ _ _ _ _ h)
  pend := by rw [hp]; exact ⟨I.pend.1, pend_keep I M⟩
  waits := fun n P m hs ρ r o ne => by
    rw [hp]; exact I.waits n P m hs ρ (reg_back I M B' r (e1 ▸ r.entry)) (ho ▸ o) (cu.elim (fun q e => by rw [q] at e; cases e) (· ▸ ne))
  fvk := fun r i ids l h => fvk_keep I M e2 r i ids l (hv _ _ _ _ _ h)
  link := by rw [hl]; exact link_keep I M
  expo := by rw [ho]; exact expo_keep I M
  src := I.src.grow M.grow hl
  precs := precs_keep I M e3
  pvk := fun th i ids l h => e3 ▸ I.ps.vk th i ids l (hv _ _ _ _ _ h)
  ppend := by rw [hp]; exact ppend_keep I M
end parts

theorem Hold.invS (F : Hold c cur s x σ z s' y σ' z') (same : Same y z') (hr : σ'.w.rids = s'.rids) (ht : σ'.two = σ.two)
    (hl : σ'.line = σ.line) (hb : σ'.burnt = σ.burnt) (la : ∀ κ ∈ σ'.lau, κ ∈ σ.lau) (stat : ∀ Q ∈ s'.procs, Static c s' y Q)
    (keep : ∀ Q ∈ s.procs, ∃ Q' ∈ s'.procs, Q'.nonce = Q.nonce ∧ Q'.sv = Q.sv) (kn : StaysKnown c cur s x σ cur' s' y σ')
    (sh : ∀ k ∈ σ'.shown, k ∈ σ.shown ∨ (valAt y.1 k.1 k.2).isSome) (S : Seals c cur' s' y σ')
    (hp : NewP x y (Allowed c cur' s' y σ' z')) : InvS c cur' s' y σ' z' := by
  have I := F.inv; have M := F.mono; have B := I.ground; have g := M.grow
  refine { same := same, sound := F.base.sound, rids := hr, stat := stat, recs := S.recs, vk := S.vk, pend := S.pend, waits := S.waits
           fvk := S.fvk, link := S.link, expo := S.expo, src := S.src
           ps := ⟨S.precs, S.pvk, S.ppend, fun k i j th v h => (hp _ _ h).elim (fun q => M.ptag B (I.ps.tag k i j th v q)) fun a => a.ptag i j th rfl⟩
           two := fun Q h => let ⟨P, u, ρ, a, b⟩ := I.two Q (ht ▸ h); ⟨P, u, ρ, a.grow M.ext g, b⟩
           true_msg := fun n m h => let ⟨P, hs, ρ, r⟩ := I.true_msg n m (F.msgs ▸ h); ⟨P, hs, ρ, M.reg B r⟩
           line := fun rid r th => ?_, vtag := fun k i j th v h => ?_, ftag := fun k i j r v h => ?_
           echo := fun k nm i j th v u h => ?_, nonce := fun k e l v h => ?_
           shown := fun k h => (sh k h).elim (fun q => twSome (fun _ => g.val) (I.shown k q)) id
           logged := fun P m ρ o e he => ?_, burnt := fun rid h => ?_ }
  · rw [hl, I.line]; exact ⟨fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn o, r⟩, fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn' o, r⟩⟩
  · rcases hp _ _ h with h | a
    · obtain ⟨P, m, hs, ρ, a1, a2, a3, a4, a5⟩ := I.vtag k i j th v h
      obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, _, b7⟩ := kn P m hs ρ a1
      exact ⟨P', m, hs', ρ', b1, b2.trans a2, b3.trans a3, by rw [b4, b2, b5]; exact a4, (b7 j (mo_peers a4)).trans a5⟩
    · exact a.vtag i j th rfl
  · rcases hp _ _ h with h | a
    · obtain ⟨Q, a1, a2, a3, a4, a5, a6⟩ := I.ftag k i j r v h
      exact ⟨Q, M.twoM a1, a2, a3, a4, (M.pkTwo B a1.1 a4).trans a5, M.ext.log _ a6⟩
    · exact a.ftag i j r rfl
  · rcases hp _ _ h with h | a
    · rcases I.echo k nm i j th v u h with ⟨P, m, hs, ρ, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a, b⟩ | a
      · obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, b6, b7⟩ := kn P m hs ρ a1
        obtain ⟨_, co⟩ := a1.sent.1.core'
        exact .inl ⟨P', m, hs', ρ', b1, b2.trans a2, b3.trans a3, b6 ▸ a4, by rw [a5]; simp only [RProc.at, b4],
          (b7 j (mo_peers ((I.says co).tl _ a4))).trans a6, fun q => M.shown _ (a7 (b5 ▸ q))⟩
      · exact .inr (.inl ⟨M.shown _ a, M.phTag B b la⟩)
      · exact .inr (.inr (M.pecho B a))
    · exact a.echo nm i j th v rfl
  · rcases hp _ _ h with h | a
    · obtain ⟨Q, a, b, d⟩ := I.nonce k e l v h
      obtain ⟨Q', a', b', d'⟩ := keep Q a
      exact ⟨Q', a', b'.trans b, by rw [d', g.name (I.stat Q a).sv_lt]; exact d⟩
    · exact a.nonce e l v rfl h
  · have o' := F.opn' o
    obtain ⟨_, co⟩ := o'.core
    have sy := I.says co
    obtain ⟨a, b⟩ := I.logged P m ρ o' e he
    rw [M.pkName B co (mo_peers (sy.tl e he)), M.num B sy.rid.2.1, hb]
    exact ⟨M.shown _ a, fun u v => M.logged (b u v)⟩
  · obtain ⟨Q, a, b, d, e⟩ := I.burnt rid (hb ▸ h)
    exact ⟨Q, hl ▸ a, M.twoM b, d, fun i hi => let ⟨u, Q', v, w⟩ := e i hi; ⟨M.ext.log _ u, Q', M.twoM v, w⟩⟩

end E2E.TR
