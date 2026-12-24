import Model.SKC.End
import Model.SR.Frame
namespace E2E.SKC
open MM Classical Skel E2E E2E.RO E2E.SK E2E.SR
section
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {l : List (Party × Y)} {s : RWorld K} {h : Nat} {P : RProc K} {rid : Y}

def Lasts (s : RWorld K) (h : Nat) (P : RProc K) : Prop := s.procs[h]? = some P ∧ P.dead = false ∧ ∃ rid cs, P.rid = some rid ∧
  P.cs = some cs ∧ ((P.hd.kind = .keygen ∧ 26 ≤ cs.length) ∨ P.hd.kind = .reshare)
abbrev MK (l : List (Party × Y)) (T : RP K) : Prop := All (fun r => r.2.marks = l) T
theorem mk_ite {c : Prop} [Decidable c] {a b : RP K} (ha : MK l a) (hb : MK l b) : MK l (if c then a else b) := by split <;> assumption
theorem mk_map {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, (f x).2.marks = l) : MK l (X.map f) := All.bind' _ hf
variable (e : s.marks = l)
include e
theorem mk_onOk {v} {k : (Id → Vec) → RP K} (hk : ∀ v, MK l (k v)) : MK l (ronOk s h P v k) := by
  unfold ronOk; split
  · exact e
  · exact e
  · exact hk _
theorem mk_receive {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, MK l (k c th)) : MK l (receive U s h P x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => mk_ite e (All.bind' _ fun _ => hk _ _)
theorem mk_echo {th nm sent len x} {k : (Id → Vec) → RP K} (hk : ∀ v, MK l (k v)) : MK l (echoIn U s h P th nm sent len x k) :=
  All.bind' _ fun _ => mk_ite e (mk_onOk e hk)
theorem mk_spread {th nm sent x} {k : (Id → Vec) → RP K} (hk : ∀ v, MK l (k v)) : MK l (spreadIn U s h P th nm sent x k) :=
  All.bind' _ fun _ => mk_ite e (mk_onOk e hk)
theorem mk_emit (m hs) : MK l (emit U s h P rid m hs) := All.bind' _ fun _ => mk_map _ fun _ => e
theorem mk_write (k d) : MK l (rwrite U s h P rid k d) := All.bind' _ fun _ => mk_emit (by exact e) _ _
theorem mk_passed (cs first) : MK l (rpassed U cap E s h P rid cs first) := by
  unfold rpassed; split
  · exact mk_ite (All.fail _) (mk_emit (by exact e) _ _)
  · exact mk_ite (All.fail _) (All.bind' _ fun _ => mk_emit (by exact e) _ _)
  · split
    · exact mk_write e _ _
    · exact All.fail _
theorem mk_keygen (cs x sum rc) (hl : ¬ 26 ≤ cs.length) : MK l (rkeygen U E s h P rid cs x sum rc) := by
  unfold rkeygen; dsimp only; rw [if_neg hl]
  exact (mk_receive e fun _ _ => mk_ite (mk_ite e (All.bind' _ fun _ => mk_emit e _ _))
    (mk_ite (mk_echo e fun _ => All.bind' _ fun _ => All.bind' _ fun _ => mk_emit e _ _)
      (mk_ite (mk_spread e fun _ => All.bind' _ fun _ => mk_emit e _ _) (mk_echo e fun _ => mk_ite e (mk_write e _ _)))))
theorem mk_batch (cs x sum rc) : MK l (rbatch U s h P rid cs x sum rc) :=
  mk_ite e (mk_receive e fun _ _ => mk_ite (mk_spread e fun _ => All.bind' _ fun _ => mk_emit e _ _) (mk_echo e fun _ => e))
theorem mk_begin (cs k nm I M) : MK l (rbegin U E s h P rid cs k nm I M) :=
  All.bind' _ fun _ => mk_ite e (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => mk_map _ fun _ => e)
theorem mk_online (cs k nm t φ x sum) : MK l (ronline U E s h P cs k nm t φ x sum) := by
  unfold ronline
  refine mk_ite e (All.bind' _ fun _ => mk_ite e (mk_ite (All.bind' _ fun _ => mk_ite e (mk_echo e fun _ => All.bind' _ fun o => ?_))
    (mk_echo e fun _ => mk_map _ fun _ => e)))
  cases o with
  | none => exact e
  | some L => exact All.bind' _ fun _ => mk_map _ fun _ => e
theorem mk_free (t φ j x) : MK l (rfree s h P t φ j x) := mk_ite e (mk_ite e (mk_ite e e))
attribute [local irreducible] Par.step in
theorem mk_run (x sum rc) : MK l (rrun U cap E s h P rid x sum rc) := by
  refine mk_ite e (mk_receive e fun _ _ => mk_ite e (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_))
  dsimp only
  split
  · exact All.bind' _ fun _ => mk_emit e _ _
  · exact mk_passed e _ _
  · exact e
  · exact e
theorem mk_hello (p hd name per seed) : MK l (rhello U s p hd name per seed) :=
  All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => mk_map _ fun _ => e
omit e

attribute [local irreducible] Par.step in
theorem mk_step (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K)
    (hq : ∀ h x sum rc P, q = .reply h x sum rc → ¬ Lasts s h P) :
    MK s.marks (rstep U cap E np named s q) := by
  cases q with
  | first h ns cts rc =>
    simp only [rstep]; split
    · refine mk_ite rfl (All.bind' _ fun u => ?_)
      split
      · exact rfl
      · refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
        dsimp only; split
        · exact rfl
        · exact All.fail _
    · exact rfl
  | hash x => exact mk_map _ fun _ => rfl
  | ro c => exact mk_map _ fun _ => rfl
  | ek p => exact mk_map _ fun _ => rfl
  | setEk p e => simp only [rstep]; split <;> exact rfl
  | okRun p a => exact rfl
  | approve p a => exact mk_ite rfl rfl
  | withdraw p a => exact rfl
  | task p hd name per seed =>
    refine mk_ite rfl (mk_ite (All.fail _) (mk_ite (mk_hello rfl _ _ _ _ _) ?_))
    split
    · exact mk_hello (by rfl) _ _ _ _ _
    · exact rfl
  | drop h => simp only [rstep]; split <;> exact rfl
  | copy h => simp only [rstep]; split; exact mk_ite (All.fail _) rfl; exact rfl
  | handed h t =>
    simp only [rstep]; split
    · exact mk_ite rfl (mk_ite rfl (All.bind' _ fun _ => rfl))
    · exact rfl
  | fin h =>
    simp only [rstep]; split
    · split
      · exact mk_ite rfl (All.bind' _ fun _ => mk_map _ fun _ => rfl)
      · exact rfl
    · exact rfl
  | reply h x sum rc =>
    simp only [rstep]; split
    · rename_i P hP
      split
      · exact mk_run rfl _ _ _
      · rename_i rid cs a b d
        split
        · next k => exact mk_keygen rfl _ _ _ _ fun g => hq h x sum rc P rfl ⟨hP, a, rid, cs, b, d, .inl ⟨k, g⟩⟩
        · exact mk_batch rfl _ _ _ _
        · next k => exact absurd ⟨hP, a, rid, cs, b, d, .inr k⟩ (hq h x sum rc P rfl)
      · exact rfl
    · exact rfl
  | request h I M =>
    simp only [rstep]; split
    · split
      · exact mk_begin rfl _ _ _ _ _
      · exact rfl
    · exact rfl
  | phase h t x sum =>
    simp only [rstep]; split
    · split
      · exact mk_ite rfl (mk_online rfl _ _ _ _ _ _ _)
      · exact rfl
    · exact rfl
  | free h t j x =>
    simp only [rstep]; split
    · exact mk_ite rfl (mk_free rfl _ _ _ _)
    · exact rfl

end
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P : RProc K}

theorem post_all {α : Type} {p : α → Prop} {T : BP K α} (a : All p T) : Post c T x fun r _ => p r := fun _ hr => En.all_supp a hr
theorem post_last (xr sum rc) : Post c (rlast c.U s h P xr sum rc) x fun r _ => r.2.marks = s.marks ∨
    (r.2.marks = (P.p, P.th) :: s.marks ∧ (P.round = 2 ∨ (x.1.bytes (x.1.name P.sk)).isSome)) := by
  unfold rlast receive
  have ro : ∀ u : Call K, Post c (getBig (.ro u)) x fun _ y => y.1.opened = x.1.opened ∧ y.1.names = x.1.names := fun u =>
    Post.getBig (q := .ro u) trivial fun _ _ o => ⟨o.2.1.2.2.1, o.2.2.1⟩
  refine (ro _).bind fun q y ⟨e1, e2⟩ => ?_
  have sm : Post c (if P.round = 2 then Prog.ret (decide (sum = [])) else getBit (K := K) (.sum P.sk sum)) y fun a _ =>
      a = true → P.round = 2 ∨ (x.1.bytes (x.1.name P.sk)).isSome := by
    split
    · exact Post.ret fun _ => .inl ‹_›
    · refine (Post.sum P.sk sum).mono fun a _ o t => .inr ?_
      have := o.2.1 t
      have n : y.1.name P.sk = x.1.name P.sk := by unfold ISt.name; rw [e2]
      have b : ∀ n, y.1.bytes n = x.1.bytes n := fun n => by cases n <;> first | rfl | (simp only [ISt.bytes, e1])
      rw [n, b] at this; rw [this]; rfl
  refine sm.bind fun ok y' so => ?_
  split
  · exact Post.ret (.inl rfl)
  rename_i a
  have a := so (Classical.not_not.1 a).2.2
  refine post_all (p := fun r : RAns K × RWorld K => r.2.marks = s.marks ∨ (r.2.marks = (P.p, P.th) :: s.marks ∧ _))
    (All.bind' _ fun _ => All.bind' _ fun _ => ?_)
  split
  · exact .inl rfl
  unfold ronOk; split
  · exact .inl rfl
  · exact .inl rfl
  · split
    · exact .inr ⟨rfl, a⟩
    · exact All.fail _
theorem stored_of {u ρ} (co : Core c s x P u ρ) (hx : ρ.x = none) (hr : 3 ≤ P.round) : ∃ d ∈ s.disk P.p, d.name = P.th := by
  cases co with
  | first _ _ _ _ _ _ _ _ _ e => rw [e] at hr; exact absurd (show 3 ≤ 2 from hr) (by decide)
  | storedK _ _ _ _ _ _ m _ e => rw [e]; exact ⟨_, m, rfl⟩
  | storedR _ _ _ _ _ m _ e => rw [e]; exact ⟨_, m, rfl⟩
  | _ => cases hx
theorem all_stored (H : RInv c s x σ z) (L : Lasts s h P) (ho : P.round = 2 ∨ (x.1.bytes (x.1.name P.sk)).isSome) :
    ∀ i ∈ c.U.good P.p.1, ∃ d ∈ s.disk (atId P.p.1 i), d.name = P.th := by
  obtain ⟨hP, dead, rid, cs, hr, hc, kd⟩ := L
  have I := H.inv.toInv0
  have pi := H.procs P (List.mem_of_getElem? hP)
  obtain ⟨P₀, u, ρ, co, _, _, sent, eq⟩ := pi.live rid hr dead (Bool.eq_false_iff.2 fun a => by rw [pi.dead_t a] at hc; cases hc)
  have nb : P.hd.kind ≠ .batch := by rcases kd with k | k; rw [k.1]; decide; rw [k]; decide
  obtain rfl : P = P₀ := eq.resolve_right fun ⟨⟨k, _, _, _, _, _, _, e⟩, _⟩ => nb (by rw [e]; exact k)
  have sy := I.says co
  have ec : csOf P = cs := by unfold csOf; rw [hc]; rfl
  have sh : P.round = lastRound (c.U.par P.hd) + 1 ∧ ρ.x = none ∧ ¬ Old P := by
    rcases co.shape with q | q | q
    · rw [hc] at q; cases q.2.2.1
    · rcases kd with k | k
      · have := sy.round; have l : lastRound (c.U.par P.hd) = 27 := by
          unfold lastRound; rw [show (c.U.par P.hd).kind = .keygen from k.1]
        rw [ec] at this; omega
      · exact absurd k (q.2.2.2.2.1 (by rw [hc]; nofun)).1
    · exact ⟨q.1, q.2.1, q.2.2.2.2.1⟩
  have lr : (P.hd.kind = .keygen ∧ P.round = 28) ∨ (P.hd.kind = .reshare ∧ P.round = 7) := by
    rcases kd with k | k
    · exact .inl ⟨k.1, by rw [sh.1]; unfold lastRound; rw [show (c.U.par P.hd).kind = .keygen from k.1]⟩
    · exact .inr ⟨k, by rw [sh.1]; unfold lastRound; rw [show (c.U.par P.hd).kind = .reshare from k]⟩
  have r3 : 3 ≤ P.round := by omega
  obtain ⟨_, _, _, sl, _⟩ := sent.resolve_left (by omega)
  obtain ⟨_, _, nm, _⟩ := SealedAt.isVk sl
  have op : (look x.1.opened (x.1.name P.sk)).isSome := by have := ho.resolve_left (by omega); rw [nm] at this ⊢; exact this
  have pa := I.partners co (SealedAt.allTags I.sound sl op)
  have St := sy.static
  intro i hi
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
  obtain ⟨b1, b2⟩ := List.mem_filter.1 hb
  have ea : atId P.p.1 (oldId b) = (P.p.1, b) := Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt b.isLt))
  have bad : (c.U.com P.p.1).bad b = false := by unfold Cmt.bad; simp_all [Cmt.parties]
  have pl : ∃ j, partyAt P.hd j = (P.p.1, b) ∧ (c.U.par P.hd).C j = false ∧ (j ≠ P.i → j ∈ peers c.U P.hd P.i P.round) := by
    rcases lr with ⟨k, r⟩ | ⟨k, r⟩
    · have ad := St.admit.2.2.2; rw [k] at ad
      refine ⟨oldId b, by unfold partyAt; rw [dif_pos (show (oldId b).val < 128 from b.isLt), ad.1]; rfl,
        by rw [PA.par_C_old, ← ad.1]; exact bad, fun ne => ?_⟩
      rw [peers_eq (by rw [k]; nofun) (by rw [k]; nofun)]
      refine List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨b, ?_, rfl⟩), by simpa using ne⟩
      rw [PA.W_plain (U := c.U) (PA.not_pk (by rw [show (c.U.par P.hd).kind = P.hd.kind from rfl, k]; nofun)), ad.2.1, ← ad.1]; exact b1
    · have nw : P.p.1 = P.hd.newDesc := Classical.byContradiction fun q => sh.2.2 ⟨by rw [k]; nofun, by
        rw [St.idx, if_neg fun g => q g.2]; exact P.p.2.isLt⟩
      refine ⟨newId b, by unfold partyAt; rw [dif_neg (by simp [newId]), nw]; exact Prod.ext rfl (Fin.ext (by simp [newId])),
        by rw [PA.par_C_new, ← nw]; exact bad, fun ne => ?_⟩
      unfold peers; rw [if_pos ⟨k, r⟩]
      refine List.mem_filter.2 ⟨?_, by simpa using ne⟩
      show newId b ∈ (if P.hd.kind = .reshare then _ else _)
      rw [if_pos k, ← nw]; exact List.mem_map.2 ⟨b, b1, rfl⟩
  obtain ⟨j, j1, j2, j3⟩ := pl
  rw [ea, ← j1]
  by_cases e : j = P.i
  · rw [e, ← St.party]; exact stored_of co sh.2.1 r3
  · have := pa j (j3 e)
    rw [if_neg (by simp [j2])] at this
    obtain ⟨Q, _, _, ρ', kn, q1, q2, _⟩ := this
    obtain ⟨_, cq⟩ := (kn.elim (·.sent) fun g => nomatch g.1).core'
    have sm := cq.same_th I.sound co q2
    obtain ⟨d, d1, d2⟩ := stored_of cq ((cq.same_sort I.sound co sm.1 sm.2.2.2.1).2 sh.2.1) (by omega)
    exact ⟨d, by rw [← q1, ← sm.2.1, ← cq.static.party]; exact d1, d2.trans q2⟩
theorem wake_marks (s : RWorld K) (q : RCmd K) : (s.wake q).marks = s.marks ∧ (s.wake q).disk = s.disk := by cases q <;> exact ⟨rfl, rfl⟩
theorem post_stored (q : RCmd K) (H : RInv c (s.wake q) x σ z) (A : AllStored c.U s) :
    Post c (rctrl c.U c.cap c.E c.np c.named s q) x fun r _ => AllStored c.U r.2 := by
  have A' : AllStored c.U (s.wake q) := by unfold AllStored; rw [(wake_marks s q).1, (wake_marks s q).2]; exact A
  have dk : All (fun r => ∀ p, (s.wake q).disk p ⊆ r.2.disk p) (rctrl c.U c.cap c.E c.np c.named s q) :=
    (L.rctrl_all c.U c.cap c.E c.np c.named s q).mono fun r f => by
      cases f <;> first | assumption | (intro p; simp only [*]; exact List.Subset.refl _)
  unfold rctrl at dk ⊢
  generalize s.wake q = t at H A' dk
  have fin : ∀ {r : RAns K × RWorld K}, (∀ p, t.disk p ⊆ r.2.disk p) → (∀ e ∈ r.2.marks, e ∈ t.marks ∨
      ∀ i ∈ c.U.good e.1.1, ∃ d ∈ t.disk (atId e.1.1 i), d.name = e.2) → AllStored c.U r.2 := fun g m p y hm i hi =>
    let ⟨d, a, b⟩ := (m _ hm).elim (fun o => A' p y o i hi) fun o => o i hi; ⟨d, g _ a, b⟩
  by_cases g : ∃ h xr sum rc P, q = .reply h xr sum rc ∧ Lasts t h P
  · obtain ⟨h, xr, sum, rc, P, rfl, L⟩ := g
    have e : rstep c.U c.cap c.E c.np c.named t (.reply h xr sum rc) = rlast c.U t h P xr sum rc := by
      obtain ⟨hP, dead, rid, cs, hr, hc, kd⟩ := L
      simp only [rstep, hP, dead, hr, hc]
      rcases kd with k | k
      · rw [k.1]; unfold rkeygen; exact if_pos k.2
      · rw [k]
    rw [e] at dk ⊢
    refine ((post_last xr sum rc).and (post_all dk)).mono fun r _ ⟨m, d⟩ => fin d fun e he => ?_
    rcases m with m | ⟨m, o⟩ <;> rw [m] at he
    · exact .inl he
    · exact (List.mem_cons.1 he).elim (fun w => .inr (by rw [w]; exact all_stored H L o)) .inl
  · exact post_all ((all_and (mk_step c.np c.named t q fun h xr sum rc P e L => g ⟨h, xr, sum, rc, P, e, L⟩) dk).mono
      fun r ⟨m, d⟩ => fin d fun e he => .inl (m ▸ he))

end E2E.SKC
