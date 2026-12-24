import Model.AR.EmU
import Model.AR.FmD
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q : RProc K} {m : Inner} {hs : List Nat}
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
    (recs : ∀ n ρ, look σ'.recs n = some ρ → (∃ P m hs, Reg c s' y σ' n P m hs ρ) ∨ (Gone y n ∧ Corrupted c.U ρ.P.p))
    (vk : ∀ th i ids l, .vk th i false ids l ∈ y.1.names → (look σ'.recs (.vk th i false ids l)).isSome)
    (pend : y.1.pend = x.1.pend ∨ ∃ e P hs ρ, y.1.pend = e :: x.1.pend ∧ isFail e.sk = false ∧ (∀ d ∈ x.1.pend, d.sk ≠ e.sk) ∧
      Reg c s' y σ' e.sk P e.m hs ρ ∧ e.hs = hs.map y.1.name)
    (waits : ∀ n P m hs ρ, Reg c s' y σ' n P m hs ρ → look y.1.opened n = none → cur' ≠ some P → ∃ e ∈ y.1.pend, e.sk = n)
    (fvk : ∀ th i ids l, .vk th i true ids l ∈ y.1.names → .vk th i true ids l ∈ x.1.names)
    (pvk : ∀ th i ids l, .vk th i none ids l ∈ y.1.names → .vk th i none ids l ∈ x.1.names) (lk : y.1.link = x.1.link)
    (expo : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → ¬ Hot y n → (look x.1.opened n).isSome ∨
      ∃ P m hs ρ Q m' ρ', Sent c s x P m hs ρ ∧ Anc σ P ∧ Open c s' y σ' Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.hd = P.hd ∧
        Q.round = P.round ∧ csOf Q = csOf P ∧ ∃ d ∈ hs, Cls x.1 (x.1.name d) n)
    (newp : ∀ k v, look y.1.priv k = some v → look x.1.priv k = some v ∨ (Hot y k.1 ∨ ∃ a j i, k.2 = .thash a j i) ∨
      ∃ i j th, k.2 = .vtag i j th false ∧ ∃ P m hs ρ, Known c cur' s' y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧
        j ∈ peers c.U P.hd P.i P.round ∧ y.1.name (P.pk j) = k.1) : Inv0 c cur' s' y σ' z' := by
  have B := I.ground
  have M : Mono s x σ z s' y σ' z' := em_mono S.ext g H R
  have ed : s'.disk = s.disk := by rw [S.rest]
  have B' : Base c s' y := B.toBase.grow g so ed
  have F : Hold c cur s x σ z s' y σ' z' := ⟨I, M, B', by rw [H.rest]⟩
  have E : SameI σ σ' := by rw [H.rest]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  have st : ∀ Q ∈ s'.procs, ¬ Corrupted c.U Q.p → Static c s' y Q := fun Q' h nf => by
    obtain ⟨Q, a, e⟩ := S.back Q' h; rw [e] at nf ⊢; exact em_static_sk ((I.stat Q a nf).grow M.ext g) _
  have mv : Moves c σ s s' y := ⟨S.ext, ed, by rw [S.rest], by rw [S.rest], fun a h => .inl (by rw [S.rest] at h; exact h),
    .inl (by rw [S.rest]), .inl ⟨by rw [S.rest], by rw [S.rest]⟩, st, fun Q h => let ⟨_, a⟩ := S.fwd Q h; ⟨_, a, rfl, rfl⟩, S.cnt,
    fun _ _ _ h => by rw [S.rest] at h; exact h⟩
  have old := pend_keep I M
  have sl : Seals c cur' s' y σ' := by
    refine ⟨recs, vk, ?_, waits, fun a i ids l h => fvk_keep I M (by rw [H.rest]) a i ids l (fvk _ _ _ _ h), lk ▸ link_keep I M,
      expo_step I M expo, I.src.grow g lk, precs_keep I M (by rw [H.rest]),
      fun th i ids l h => by rw [H.rest]; exact I.ps.vk th i ids l (pvk _ _ _ _ h), fun d hd q => ppend_keep I M d ?_ q⟩
    · rcases pend with e | ⟨e, P, hs, ρ, a1, a2, a3, a4, a5⟩
      · rw [e]; exact ⟨I.pend.1, old⟩
      · rw [a1, List.filter_cons_of_pos (by simp [a2]), List.map_cons]
        refine ⟨List.nodup_cons.2 ⟨fun q => ?_, I.pend.1⟩, fun d hd => ?_⟩
        · obtain ⟨d, hd, q⟩ := List.mem_map.1 q; exact a3 d (List.mem_filter.1 hd).1 q
        · rcases List.mem_cons.1 hd with rfl | hd
          · intro _; rw [if_neg (by simp [a2])]; exact .inr ⟨P, hs, ρ, a4, a5⟩
          · exact old d hd
    · rcases pend with e | ⟨e, P, hs, ρ, a1, _, _, a4, _⟩
      · exact e ▸ hd
      · rw [a1] at hd
        refine (List.mem_cons.1 hd).resolve_left fun u => ?_
        obtain ⟨_, _, w, _⟩ := a4.sealed.isVk
        rw [u, ← a4.name, w] at q; cases q
  have np : NewP x y (Allowed c cur' s' y σ' z') := fun k v h => (newp k v h).imp_right fun q => by
    rcases q with (q | ⟨_, _, _, e⟩) | ⟨_, _, _, e, r⟩
    · exact q.allowed
    · exact Dull.allowed ⟨fun _ _ _ _ q => (by rw [e] at q; cases q), fun _ _ _ _ _ q => (by rw [e] at q; cases q), fun _ _ q => by rw [e] at q; cases q⟩
    · exact ⟨fun _ _ _ q => (by rw [e] at q; cases q; exact .inr r), fun _ _ _ q => (by rw [e] at q; cases q),
        fun _ _ _ _ _ q => (by rw [e] at q; cases q), fun _ _ _ q => by rw [e] at q; cases q⟩
  exact { toInvG := F.invG E.toSameG same mv.rids S.cnt R.used (.of_eq R.w3) fun k h => (R.known.2 k h).imp_right fun q => .inr (.inl q)
          toInvI := F.invI E mv H.rids R.w1 R.w2 R.w3
          toInvS := F.invS same (H.rids.trans (I.rids.trans mv.rids.symm)) E.two (by rw [H.rest]) E.burnt st mv.keep kn
            (fun k h => .inl (by rw [H.rest] at h; exact h)) sl np }

theorem em_same (I : Inv0 c cur s x σ z) (g : Grow x y) (H : EmSh σ σ') (hr : σ'.recs = σ.recs) (R : EmR z y z') (same : Same y z')
    (so : Sound y) (vk : ∀ th i w ids l, .vk th i w ids l ∈ y.1.names → .vk th i w ids l ∈ x.1.names) (pd : y.1.pend = x.1.pend)
    (lk : y.1.link = x.1.link)
    (expo : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → ¬ Hot y n → (look x.1.opened n).isSome ∨
      ∃ P m hs ρ Q m' ρ', Sent c s x P m hs ρ ∧ Anc σ P ∧ Open c s y σ' Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.hd = P.hd ∧
        Q.round = P.round ∧ csOf Q = csOf P ∧ ∃ d ∈ hs, Cls x.1 (x.1.name d) n)
    (newp : ∀ k v, look y.1.priv k = some v → look x.1.priv k = some v ∨ (Hot y k.1 ∨ ∃ a j i, k.2 = .thash a j i) ∨
      ∃ i j th, k.2 = .vtag i j th false ∧ ∃ P m hs ρ, Known c cur s y σ' P m hs ρ ∧ P.i = i ∧ P.th = th ∧
        j ∈ peers c.U P.hd P.i P.round ∧ y.1.name (P.pk j) = k.1) : Inv0 c cur s y σ' z' := by
  have B := I.ground
  have M : Mono s x σ z s y σ' z' := em_mono (.refl s) g H R
  refine em_left I (.refl s) g H R same so (em_known_same B M)
    (recs_keep I M hr) (fun th i ids l h => hr ▸ I.vk th i ids l (vk _ _ _ _ _ h))
    (.inl pd) (fun n P m hs r a o k => ?_) (fun _ _ _ _ => vk _ _ _ _ _) (fun _ _ _ _ => vk _ _ _ _ _) lk expo newp
  rw [pd]
  refine I.waits n P m hs r (reg_back I M (B.toBase.grow g so rfl) a (hr ▸ a.entry)) ?_ k
  cases q : look x.1.opened n with
  | none => rfl
  | some t => rw [g.opened _ _ q] at o; cases o

end E2E.AR
