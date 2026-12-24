import Model.AR.FmC
import Model.AR.BxB
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur cur' : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K}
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
  vtag : ∀ i j th, k.2 = .vtag i j th false → Hot y k.1 ∨ ∃ P m hs ρ, Known c cur' s' y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧
    j ∈ peers c.U P.hd P.i P.round ∧ y.1.name (P.pk j) = k.1
  ftag : ∀ i j rid, k.2 = .vtag i j rid true → Hot y k.1 ∨ ∃ Q, Two σ' Q rid ∧ Q.i = i ∧ Q.hd.kind = .batch ∧ j ∈ others c.U Q ∧
    y.1.name (Q.pk j) = k.1 ∧ .failed Q.hd rid i ∈ s'.log
  echo : ∀ nm i j th v, k.2 = .echo nm i j th v → Hot y k.1 ∨
    (∃ P m hs ρ, Known c cur' s' y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧ (nm, j) ∈ ρ.tl ∧ v = tval (P.at c.U).f nm m.1.ent j ∧
      y.1.name (P.pk j) = k.1 ∧ (P.round = 3 → k ∈ σ'.shown)) ∨ Aside c s' y σ' k.1 nm i j th v
  ptag : ∀ i j th, k.2 = .vtag i j th none → Hot y k.1 ∨ PTied c s' y σ' k.1 i j th
def Dull (k : GK K) : Prop := (∀ i j th w, k.2 ≠ .vtag i j th w) ∧ (∀ nm i j th v, k.2 ≠ .echo nm i j th v) ∧ ∀ e u, k.2 ≠ .nonce e u
theorem Dull.allowed {k : GK K} (h : Dull k) : Allowed c cur' s' y σ' z' k :=
  ⟨fun _ _ _ e => absurd e (h.1 _ _ _ _), fun _ _ _ e => absurd e (h.1 _ _ _ _), fun _ _ _ _ _ e => absurd e (h.2.1 _ _ _ _ _),
    fun _ _ _ e => absurd e (h.1 _ _ _ _)⟩
theorem Hot.allowed {k : GK K} (h : Hot y k.1) : Allowed c cur' s' y σ' z' k :=
  ⟨fun _ _ _ _ => .inl h, fun _ _ _ _ => .inl h, fun _ _ _ _ _ _ => .inl h, fun _ _ _ _ => .inl h⟩
theorem Allowed.aside {n : KN K} {nm i j th v} (h : Aside c s' y σ' n nm i j th v) : Allowed c cur' s' y σ' z' (n, .echo nm i j th v) :=
  ⟨nofun, nofun, fun _ _ _ _ _ e => by cases e; exact .inr (.inr h), nofun⟩

structure Seals (c : Cx) (cur' : Option (RProc K)) (s' : RWorld K) (y : SB K) (σ' : Sh K) : Prop where
  recs : ∀ n ρ, look σ'.recs n = some ρ → (∃ P m hs, Reg c s' y σ' n P m hs ρ) ∨ (Gone y n ∧ Corrupted c.U ρ.P.p)
  vk : ∀ th i ids l, .vk th i false ids l ∈ y.1.names → (look σ'.recs (.vk th i false ids l)).isSome
  pend : ((y.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup ∧ ∀ e ∈ y.1.pend, isPh e.sk = false → (Gone y e.sk ∧ ∀ a ∈ e.hs, Hot y a) ∨
    if isFail e.sk then e.m = ({}, []) ∧ ∃ Q rid ids l, Two σ' Q rid ∧ e.sk = .vk rid Q.i true ids l ∧ e.hs = secretsOf y.1 Q
    else ∃ P hs ρ, Reg c s' y σ' e.sk P e.m hs ρ ∧ e.hs = hs.map y.1.name
  waits : ∀ n P m hs ρ, Reg c s' y σ' n P m hs ρ → look y.1.opened n = none → cur' ≠ some P → ∃ e ∈ y.1.pend, e.sk = n
  fvk : ∀ r i ids l, .vk r i true ids l ∈ y.1.names →
    (Gone y (.vk r i true ids l) ∧ ∃ hd name nl, Hs y (.rid hd name nl) r ∧ (c.U.par hd).C i = true) ∨ ∃ Q sk, Two σ' Q r ∧ Q.i = i ∧ Q.hd.kind = .batch ∧
    SealedAt y Q r true (others c.U Q) sk ∧ y.1.name sk = .vk r i true ids l ∧ look σ'.frecs (.vk r i true ids l) = some (r, Q.hd) ∧
    .failed Q.hd r i ∈ s'.log
  link : ∀ e ∈ y.1.link, (Under y e.1 ∧ Under y e.2.1 ∧ ∃ k k' t t' i i' a, e.1 = .der k (.seed t i a) ∧ e.2.1 = .der k' (.seed t' i' a)) ∨
    ∃ (Q Q' : RProc K) (rid : Y) (n a a' : Nat), Two σ' Q rid ∧ Two σ' Q' rid ∧ Q.i = Q'.i ∧ Q.seeds[n]? = some a ∧
    Q'.seeds[n]? = some a' ∧ e.1 = y.1.name a ∧ e.2.1 = y.1.name a'
  expo : ∀ n, (look y.1.opened n).isSome → Hot y n ∨ (n.opens = some .run → ∃ rid ∈ σ'.burnt, ∃ k l h, n = .der k (.run rid l h)) ∧
    (n.opens = some .seed → ∃ (Q : RProc K) (rid : Y) (a d : Nat), Two σ' Q rid ∧ Q.seeds[a]? = some d ∧ y.1.name d = n ∧
      (rid ∈ σ'.burnt ∨ Aud c s' y σ' rid Q.i a))
  src : LinkSrc y
  precs : ∀ n r, look σ'.precs n = some r → (∃ m, PReg c s' y σ' n r m) ∨ (Gone y n ∧ Corrupted c.U r.P.p)
  pvk : ∀ th i ids l, .vk th i none ids l ∈ y.1.names → (look σ'.precs (.vk th i none ids l)).isSome
  ppend : ∀ e ∈ y.1.pend, isPh e.sk = true → e.hs = [] ∧ ((∃ r, PReg c s' y σ' e.sk r e.m) ∨ Gone y e.sk)
section parts
variable (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z')
include I M
theorem recs_keep (e : σ'.recs = σ.recs) : ∀ n ρ, look σ'.recs n = some ρ →
    (∃ P m hs, Reg c s' y σ' n P m hs ρ) ∨ (Gone y n ∧ Corrupted c.U ρ.P.p) := fun n ρ h =>
  (I.recs n ρ (e ▸ h)).imp (fun ⟨P, m, hs, r⟩ => ⟨P, m, hs, M.reg I.ground r⟩) fun a => ⟨a.1.grow M.grow, a.2⟩
theorem ptied_keep {k i j th} (h : PTied c s x σ k i j th) : PTied c s' y σ' k i j th :=
  let ⟨P, κ, t, m, a, b⟩ := h
  let ⟨_, _, co, _⟩ := a.core
  ⟨P, κ, t, m, M.psent I.ground a, b.imp (fun q => ⟨q.1, q.2.1, (M.pkName I.ground co (pG_others q.2.1)).trans q.2.2⟩) (M.bound I.ground)⟩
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
theorem pend_keep : ∀ e ∈ x.1.pend, isPh e.sk = false → (Gone y e.sk ∧ ∀ a ∈ e.hs, Hot y a) ∨
    if isFail e.sk then e.m = ({}, []) ∧ ∃ Q rid ids l, Two σ' Q rid ∧ e.sk = .vk rid Q.i true ids l ∧ e.hs = secretsOf y.1 Q
    else ∃ P hs ρ, Reg c s' y σ' e.sk P e.m hs ρ ∧ e.hs = hs.map y.1.name := fun e he np => by
  refine (I.pend.2 e he np).imp (fun a => ⟨a.1.grow M.grow, fun u h => (a.2 u h).grow M.grow⟩) fun this => ?_
  split
  · rename_i q; rw [if_pos q] at this
    obtain ⟨a, Q, rid, ids, l, b, d, f⟩ := this
    exact ⟨a, Q, rid, ids, l, M.twoM b, d, by rw [secrets_grow I.ground M.grow b.1]; exact f⟩
  · rename_i q; rw [if_neg q] at this
    obtain ⟨P, hs, ρ, a, b⟩ := this
    exact ⟨P, hs, ρ, M.reg I.ground a, by rw [Sent.hs_lt M I.base a.sent]; exact b⟩
theorem precs_keep (e : σ'.precs = σ.precs) : ∀ n r, look σ'.precs n = some r →
    (∃ m, PReg c s' y σ' n r m) ∨ (Gone y n ∧ Corrupted c.U r.P.p) := fun n r h =>
  (I.ps.recs n r (e ▸ h)).imp (fun ⟨m, a⟩ => ⟨m, M.preg I.ground a⟩) fun a => ⟨a.1.grow M.grow, a.2⟩
theorem ppend_keep : ∀ e ∈ x.1.pend, isPh e.sk = true → e.hs = [] ∧ ((∃ r, PReg c s' y σ' e.sk r e.m) ∨ Gone y e.sk) := fun d hd q =>
  (I.ps.pend d hd q).imp_right (·.imp (fun ⟨r, b⟩ => ⟨r, M.preg I.ground b⟩) (·.grow M.grow))
theorem fvk_keep (e : σ'.frecs = σ.frecs) : ∀ r i ids l, .vk r i true ids l ∈ x.1.names →
    (Gone y (.vk r i true ids l) ∧ ∃ hd name nl, Hs y (.rid hd name nl) r ∧ (c.U.par hd).C i = true) ∨
    ∃ Q sk, Two σ' Q r ∧ Q.i = i ∧
    Q.hd.kind = .batch ∧ SealedAt y Q r true (others c.U Q) sk ∧ y.1.name sk = .vk r i true ids l ∧
    look σ'.frecs (.vk r i true ids l) = some (r, Q.hd) ∧ .failed Q.hd r i ∈ s'.log := fun r i ids l h =>
  (I.fvk r i ids l h).imp (fun ⟨a, hd, nm, nl, b, d⟩ => ⟨a.grow M.grow, hd, nm, nl, b.grow M.grow, d⟩) fun ⟨Q, sk, a1, a2, a3, a4, a5, a6, a7⟩ =>
  ⟨Q, sk, M.twoM a1, a2, a3, a4.grow (I.ground.two_lt a1.1).1 M.grow, (M.grow.name a4.lt).trans a5, e ▸ a6, M.ext.log _ a7⟩
theorem link_keep : ∀ e ∈ x.1.link,
    (Under y e.1 ∧ Under y e.2.1 ∧ ∃ k k' t t' i i' a, e.1 = .der k (.seed t i a) ∧ e.2.1 = .der k' (.seed t' i' a)) ∨
    ∃ (Q Q' : RProc K) (rid : Y) (n a a' : Nat), Two σ' Q rid ∧ Two σ' Q' rid ∧ Q.i = Q'.i ∧
    Q.seeds[n]? = some a ∧ Q'.seeds[n]? = some a' ∧ e.1 = y.1.name a ∧ e.2.1 = y.1.name a' := fun e he =>
  (I.link e he).imp (fun a => ⟨a.1.grow M.grow, a.2.1.grow M.grow, a.2.2⟩) fun ⟨Q, Q', rid, n, a, a', b1, b2, b3, b4, b5, b6, b7⟩ =>
  ⟨Q, Q', rid, n, a, a', M.twoM b1, M.twoM b2, b3, b4, b5,
    by rw [M.grow.name ((I.ground.two_lt b1.1).2.2.1 a (List.mem_of_getElem? b4))]; exact b6,
    by rw [M.grow.name ((I.ground.two_lt b2.1).2.2.1 a' (List.mem_of_getElem? b5))]; exact b7⟩
theorem expo_keep : ∀ n, (look x.1.opened n).isSome → Hot y n ∨
    (n.opens = some .run → ∃ rid ∈ σ'.burnt, ∃ k l h, n = .der k (.run rid l h)) ∧
    (n.opens = some .seed → ∃ (Q : RProc K) (rid : Y) (a d : Nat), Two σ' Q rid ∧ Q.seeds[a]? = some d ∧ y.1.name d = n ∧
      (rid ∈ σ'.burnt ∨ Aud c s' y σ' rid Q.i a)) := fun n h =>
  (I.expo n h).imp (·.grow M.grow) fun o => ⟨fun q => let ⟨rid, a, b⟩ := o.1 q; ⟨rid, M.burnt _ a, b⟩, fun q =>
    let ⟨Q, rid, a, d, b1, b2, b3, b4⟩ := o.2 q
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
    (hl : σ'.line = σ.line) (hb : σ'.burnt = σ.burnt) (stat : ∀ Q ∈ s'.procs, ¬ Corrupted c.U Q.p → Static c s' y Q)
    (_keep : ∀ Q ∈ s.procs, ∃ Q' ∈ s'.procs, Q'.nonce = Q.nonce ∧ Q'.sv = Q.sv) (kn : StaysKnown c cur s x σ cur' s' y σ')
    (sh : ∀ k ∈ σ'.shown, k ∈ σ.shown ∨ (valAt y.1 k.1 k.2).isSome) (S : Seals c cur' s' y σ')
    (hp : NewP x y (Allowed c cur' s' y σ' z')) : InvS c cur' s' y σ' z' := by
  have I := F.inv; have M := F.mono; have B := I.ground; have g := M.grow
  refine { same := same, sound := F.base.sound, rids := hr, stat := stat, recs := S.recs, vk := S.vk, pend := S.pend, waits := S.waits
           fvk := S.fvk, link := S.link, expo := S.expo, src := S.src, felt := F.base.felt
           ps := ⟨S.precs, S.pvk, S.ppend, fun k i j th v h => (hp _ _ h).elim 
             (fun q => (I.ps.tag k i j th v q).imp (·.grow g) (ptied_keep I M)) fun a => a.ptag i j th rfl⟩
           two := fun Q h => let ⟨P, u, ρ, a, b⟩ := I.two Q (ht ▸ h); ⟨P, u, ρ, a.grow M.ext g, b⟩
           true_msg := fun n m h => (I.true_msg n m (F.msgs ▸ h)).imp (fun ⟨P, hs, ρ, r⟩ => ⟨P, hs, ρ, M.reg B r⟩) (·.grow g)
           line := fun rid r th => ?_, vtag := fun k i j th v h => ?_, ftag := fun k i j r v h => ?_
           echo := fun k nm i j th v u h => ?_
           shown := fun k h => (sh k h).elim (fun q => twSome (fun _ => g.val) (I.shown k q)) id
           logged := fun P m ρ o e he => ?_, burnt := fun rid h => ?_ }
  · rw [hl, I.line]; exact ⟨fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn o, r⟩, fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn' o, r⟩⟩
  · rcases hp _ _ h with h | a
    · refine (I.vtag k i j th v h).imp (·.grow g) fun ⟨P, m, hs, ρ, a1, a2, a3, a4, a5⟩ => ?_
      obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, _, b7⟩ := kn P m hs ρ a1
      exact ⟨P', m, hs', ρ', b1, b2.trans a2, b3.trans a3, by rw [b4, b2, b5]; exact a4, (b7 j (mo_peers a4)).trans a5⟩
    · exact a.vtag i j th rfl
  · rcases hp _ _ h with h | a
    · refine (I.ftag k i j r v h).imp (·.grow g) fun ⟨Q, a1, a2, a3, a4, a5, a6⟩ => ?_
      exact ⟨Q, M.twoM a1, a2, a3, a4, (M.pkTwo B a1.1 a4).trans a5, M.ext.log _ a6⟩
    · exact a.ftag i j r rfl
  · rcases hp _ _ h with h | a
    · refine (I.echo k nm i j th v u h).imp (·.grow g) ?_
      rintro (⟨P, m, hs, ρ, a1, a2, a3, a4, a5, a6, a7⟩ | a)
      · obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, b6, b7⟩ := kn P m hs ρ a1
        obtain ⟨_, co⟩ := a1.sent.1.core'
        exact .inl ⟨P', m, hs', ρ', b1, b2.trans a2, b3.trans a3, b6 ▸ a4, by rw [a5]; simp only [RProc.at, b4],
          (b7 j (mo_peers ((I.says co).tl _ a4))).trans a6, fun q => M.shown _ (a7 (b5 ▸ q))⟩
      · exact .inr (M.aside B a)
    · exact a.echo nm i j th v rfl
  · have o' := F.opn' o
    obtain ⟨_, co⟩ := o'.core
    have sy := I.says co
    obtain ⟨a, b⟩ := I.logged P m ρ o' e he
    rw [M.pkName B co (mo_peers (sy.tl e he)), M.num B sy.rid.2.1, hb]
    exact ⟨M.shown _ a, fun u v => M.logged (b u v)⟩
  · obtain ⟨Q, a, b, d, e⟩ := I.burnt rid (hb ▸ h)
    exact ⟨Q, hl ▸ a, M.twoM b, d, fun i hi => let ⟨u, Q', v, w⟩ := e i hi; ⟨M.ext.log _ u, Q', M.twoM v, w⟩⟩

end E2E.AR
