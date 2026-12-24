import Model.AS.End
import Model.AR.Box
/-! The real side over one command. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SK E2E.AR E2E.AX
open E2E.SKC (Named AllStored Lasts mk_step rk_step ctrl_all all_and wake_marks wake_parts)
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P : RProc K}

theorem post_all {α : Type} {p : α → Prop} {T : BP K α} (a : All p T) : Post c T x fun r _ => p r := fun _ hr => SR.En.all_supp a hr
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
theorem all_stored (H : RInv c s x σ z) (L : Lasts s h P) (st : ¬ Cor c.U P.p) (ho : P.round = 2 ∨ (x.1.bytes (x.1.name P.sk)).isSome) :
    ∀ i ∈ c.U.good P.p.1, ∃ d ∈ s.disk (atId P.p.1 i), d.name = P.th := by
  obtain ⟨hP, dead, rid, cs, hr, hc, kd⟩ := L
  have I := H.inv.toInv0
  have pi := H.procs P (List.mem_of_getElem? hP) st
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
theorem post_stored (q : RCmd K) (H : RInv c (s.wake q) x σ z) (A : AllStored c.U s) (U : Setup)
    (hq : ∀ h xr sum rc, q = .reply h xr sum rc → U = c.U) (st : ∀ p, partySlot (s.wake q) q = some p → ¬ Cor c.U p) :
    Post c (rctrl U c.cap c.E c.np c.named s q) x fun r _ => AllStored c.U r.2 := by
  have A' : AllStored c.U (s.wake q) := by unfold AllStored; rw [(wake_marks s q).1, (wake_marks s q).2]; exact A
  have dk : All (fun r => ∀ p, (s.wake q).disk p ⊆ r.2.disk p) (rctrl U c.cap c.E c.np c.named s q) :=
    (L.rctrl_all U c.cap c.E c.np c.named s q).mono fun r f => by
      cases f <;> first | assumption | (intro p; simp only [*]; exact List.Subset.refl _)
  unfold rctrl at dk ⊢
  generalize s.wake q = t at H A' dk st
  have fin : ∀ {r : RAns K × RWorld K}, (∀ p, t.disk p ⊆ r.2.disk p) → (∀ e ∈ r.2.marks, e ∈ t.marks ∨
      ∀ i ∈ c.U.good e.1.1, ∃ d ∈ t.disk (atId e.1.1 i), d.name = e.2) → AllStored c.U r.2 := fun g m p y hm i hi =>
    let ⟨d, a, b⟩ := (m _ hm).elim (fun o => A' p y o i hi) fun o => o i hi; ⟨d, g _ a, b⟩
  by_cases g : ∃ h xr sum rc P, q = .reply h xr sum rc ∧ Lasts t h P
  · obtain ⟨h, xr, sum, rc, P, rfl, L⟩ := g
    obtain rfl := hq _ _ _ _ rfl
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
    · exact (List.mem_cons.1 he).elim (fun w => .inr (by rw [w]; exact all_stored H L (st _ (by simp only [partySlot, L.1]; rfl)) o)) .inl
  · exact post_all ((all_and (mk_step c.np c.named t q fun h xr sum rc P e L => g ⟨h, xr, sum, rc, P, e, L⟩) dk).mono
      fun r ⟨m, d⟩ => fin d fun e he => .inl (m ▸ he))
theorem up_supp {α : Type} {T : BP K α} {r} (h : ((up T).run (c.sa K) x).Supp r) : (T.run (c.st K) x).Supp r := by
  induction T generalizing x with
  | ret a => exact h
  | coin d k ih => obtain ⟨b, hb, h⟩ := supp_bind h; exact SR.supp_bind_intro hb (ih b h)
  | ask q k ih =>
    rw [up] at h
    obtain ⟨⟨a, y⟩, hb, h⟩ := supp_bind h
    cases a with
    | a a => exact SR.supp_bind_intro (a := (a, y)) (SR.supp_bind_intro hb ⟨1, List.mem_singleton.2 rfl, by decide⟩) (ih a h)
    | _ => obtain ⟨b, -⟩ := supp_bind h; exact b.elim

structure Past (U : Setup) (s : RWorld K) (b : ISt K) : Prop where
  link : Link U s b
  named : Named s
  stored : AllStored U s
theorem Past.init (U : Setup) : Past U ({} : RWorld K) {} :=
  ⟨⟨SKC.Link.init.inv, fun _ _ _ _ _ m => (nomatch m), fun _ _ m => nomatch m⟩, ⟨fun _ m => (nomatch m), fun _ _ _ _ _ m => nomatch m⟩,
    fun _ _ m => nomatch m⟩
/-- Only a reply to round 1 names a new run. -/
def Opens1 (q : RCmdA K) (s t : RWorld K) : Prop :=
  t.rids = s.rids ∨ (t.log = s.log ∧ (∃ y, t.rids = s.rids ++ [y]) ∧ ∃ h ns cts rc, q = .c (.first h ns cts rc))
attribute [local irreducible] rctrl in
theorem ctrl_ways (a : ZA K) (q : RCmdA K) :
    All (fun r => More a.U r.2.U ∧ ∃ e, r.2.s = { a.s with eks := e }) (rctrlA c.cap c.E c.np c.named a q) ∨ ∃ y U l, q = .c y ∧
      rctrlA c.cap c.E c.np c.named a q = goA c.cap c.E c.np c.named a U y l ∧ (∀ h xr sum rc, y = .reply h xr sum rc → U = a.U) ∧
      ∀ p, partySlot a.s y = some p → ¬ Cor a.U p := by
  have no : More a.U a.U ∧ ∃ e, a.s = { a.s with eks := e } := ⟨.refl _, _, rfl⟩
  unfold rctrlA; dsimp only
  split
  · split
    · exact .inl no
    rename_i g
    have g := fun p u v => g ⟨p, u, v⟩
    split
    · exact .inl fun b => by cases b <;> first | exact All.fail _ | exact no
    · exact .inr ⟨_, _, _, rfl, rfl, nofun, g⟩
    · split
      · exact .inr ⟨_, _, _, rfl, rfl, nofun, g⟩
      · exact .inl no
    · split
      · exact .inr ⟨_, _, _, rfl, rfl, nofun, g⟩
      · exact .inl no
    · exact .inr ⟨_, _, _, rfl, rfl, fun _ _ _ _ _ => rfl, g⟩
  · split
    · next p _ =>
      refine .inl (?_ : More a.U (a.free p).U ∧ ∃ e, (a.free p).s = { a.s with eks := e })
      rcases free_cases a p with e | ⟨-, e⟩ <;> rw [e]
      · exact no
      · exact ⟨.refl _, _, rfl⟩
    · split
      · exact .inl fun b => by cases b <;> first | exact All.fail _ | exact ⟨more_add _ _, no.2⟩
      · exact .inl ⟨more_add _ _, _, rfl⟩
theorem Past.step {a : ZA K} (L : Past c.U a.s x.1) (e : a.U = c.U) (H : RInv c a.s x σ z) (q : RCmdA K) {r}
    (hr : ((rctrlA c.cap c.E c.np c.named a q).run (c.sa K) x).Supp r) : Opens1 q a.s r.1.2.s ∧
    ∀ {c' : Cx} {σ' z'}, c'.U = r.1.2.U → RInv c' r.1.2.s r.2 σ' z' → Past c'.U r.1.2.s r.2.1 := by
  have af := sa_aft L.link.inv hr
  rcases ctrl_ways (c := c) a q with w | ⟨y, U, l, rfl, w, hq, st⟩
  · obtain ⟨m, _, w⟩ := SR.En.all_supp w hr
    rw [w]
    refine ⟨.inl rfl, fun e' H' => ?_⟩
    rw [e, ← e'] at m
    refine ⟨L.link.step m af (Wk.kept ⟨rfl, fun _ _ _ _ _ u => u⟩) (List.Subset.refl _) H', L.named, fun p y u i hi => L.stored p y u i ?_⟩
    obtain ⟨g, _, e', k⟩ := m
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
    rw [e'] at hb
    refine List.mem_map_of_mem (List.mem_filter.2 ⟨(List.mem_filter.1 hb).1, ?_⟩)
    have : (!g p.1 b) = true := (List.mem_filter.1 hb).2
    cases u : (c.U.com p.1).cor b
    · rfl
    · rw [k _ _ u] at this; cases this
  · rw [w, goA] at hr
    obtain ⟨u, hu, hr⟩ := SR.supp_run_bind hr
    obtain rfl := supp_pure hr
    have hu := up_supp hu
    rw [e] at hq st
    have st : ∀ p, partySlot (a.s.wake y) y = some p → ¬ Cor c.U p := by cases y <;> exact st
    have n := SR.En.all_supp (ctrl_all c.np c.named a.s y L.named) hu
    have nw := SR.En.all_supp (Wk.nw_step (U := U) (cap := c.cap) (E := c.E) c.np c.named (a.s.wake y) y st) hu
    have lg := SR.En.all_supp (T.log_sub U c.cap c.E c.np c.named a.s y) hu
    have sd := post_stored y (H.wake y) L.stored U hq st u hu
    refine ⟨Classical.byContradiction fun no => no (n.2.imp_right fun g => ⟨g.1, g.2, Classical.byContradiction fun k => no (.inl ?_)⟩),
      fun {c' _ _} e' H' => ?_⟩
    · exact (SR.En.all_supp (rk_step (U := U) (cap := c.cap) (E := c.E) c.np c.named (a.s.wake y) y
        fun h ns cts rc v => k ⟨h, ns, cts, rc, by rw [v]⟩) hu).trans (wake_parts a.s y).2.1
    · have e' : c'.U = c.U := e'.trans e
      obtain ⟨_, _, v⟩ := N.wake_eq a.s y
      rw [v, ← e'] at nw
      exact ⟨L.link.step (e' ▸ .refl _) af nw lg H', n.1, e' ▸ sd⟩

end E2E.AS
