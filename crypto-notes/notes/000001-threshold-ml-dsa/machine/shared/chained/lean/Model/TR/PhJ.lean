import Model.TR.PhH
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm μ : Y} {k : Key} {cm : Common} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

theorem PPartySlot.other (I : Inv c none s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) (hn : Q.name = some nm) {κ : Kap} (e : κ.1 = ρ.rid) {j : Id}
    (hb : (κ, j) ∈ σ.beg) : ∃ R a b R' th, PPartySlot c s x σ z R a b R' cm k ∧ b.rid = κ.1 ∧ R.i = j ∧ R.hd = Q.hd ∧ R.name = some nm ∧
      R.th = Q.th ∧ csOf R = csOf Q ∧ Fits s R.p nm κ.2.2.2 ∧ Hs x (.sign κ.2.1 κ.2.2.1 κ.2.2.2) th ∧
      E2E.Shape κ.2.2.1 ∧ (∀ a ∈ κ.2.2.1, Had c σ Q.hd (csOf Q) κ.1 j a) ∧
      ∀ a ∈ κ.2.2.1, .started κ.1 j a th ∈ s.log := by
  obtain ⟨P₀, P, m₀, hs, ρ₀, nm', th, a1, a2, a3, a4, a5, -, a7, a8, a9, b1, b4, -, b6⟩ := I.beg _ _ hb
  obtain ⟨_, co⟩ := a1.core'; obtain ⟨_, co'⟩ := St.top.1.core
  obtain ⟨eh, en, -⟩ := co.same_rid I.sound co' (a3.trans e)
  obtain ⟨R, a, b, R', cm', St', er, tw, -⟩ := ready_partySlot (k := k) I a1 a2 a3 a4 (eh ▸ St.kh)
  obtain ⟨e1, e2, e3, e4, -, rfl, -⟩ := St.same I St' (er.trans e)
  cases a7.symm.trans (en.trans hn)
  have q := tw.rest
  have ec : csOf P₀ = csOf R := by rw [q]; rfl
  exact ⟨R, a, b, R', th, St', er, by rw [q]; exact a5, e2, e3.trans hn, e1, e4, by rw [q]; exact a8, a9, b1,
    by rw [← eh, ← e4, ← ec]; exact b4, b6⟩
theorem mem_mkTags {P' : Proc} {R : Par} (hb : P'.hd.kind = .batch) (hR : (wide c.U c.cap).par P'.hd = R) (hl : P'.link = fun _ => true)
    {n th nm v j} (hj : j ∈ R.S) (ne : j ≠ P'.i) : (⟨n, nm, P'.i, j, th, v j⟩ : PTag) ∈ (P'.at (wide c.U c.cap) n th).mkTags nm v :=
  List.mem_map.2 ⟨j, List.mem_filter.2 ⟨(ph_at hb hR th).2 ▸ hj, by simp [Proc.at, hl, ne]⟩, rfl⟩
theorem PhIdeal.congr {Q : RProc K} {A B : Proc} {cs κ φ} (h : PhIdeal c x σ z Q A k cs κ φ) (e : B.p = A.p ∧ B.name = A.name ∧ B.hd = A.hd ∧
    B.st = A.st) : PhIdeal c x σ z Q B k cs κ φ :=
  ⟨⟨h.head.1, h.head.2.1, h.head.2.2.1, by have := h.head.2.2.2; unfold Admits at *; rw [e.1, e.2.1, e.2.2.1]; exact this⟩, h.len, h.pub, h.sent,
    h.kept, by rw [e.2.2.2]; exact h.vals⟩

theorem PPartySlot.signer (I : Inv c none s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) {i : Id} (f : (ρ.rid, i) ∈ σ.fin) :
    i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S := by
  obtain ⟨-, R, _, _, t, e, rfl, -, kp⟩ := I.fin _ _ f
  obtain ⟨_, _, sy⟩ := t.1.phSays I
  have eh := (ph_task I St.top.1 t.1 e).1
  rw [← eh]
  exact tw_mem_hon.2 ⟨(keeps_S sy.static.ok (show R.hd.kind = _ from eh ▸ St.batch) sy.static.place).1 kp, sy.static.hon⟩
theorem ph_none (I : Inv c none s x σ z) {r : Y} {i : Id} {R' : Proc} (nb : r ∉ σ.burnt) (hs : (look σ.hs (r, i)).isSome)
    (a : z.w.1.procs[σ.proc r i]? = some R') (nf : (r, i) ∉ σ.fin) : R'.phases = [] := by
  obtain ⟨h', eh⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨_, _, -, -, -, -, b⟩ := I.hs _ _ _ eh
  obtain ⟨R, _, _, o, hx, rfl, rfl⟩ := b.resolve_left nb
  obtain ⟨R₁, _, ρ₁, t, e1, e2⟩ := o.to_top hx
  obtain ⟨-, R'', b1, cu⟩ := I.top _ _ _ t (e1 ▸ nb)
  rw [e1, e2, a] at b1; cases b1
  exact (cu.live (by rw [e1, e2]; exact nf)).2.2.2.2.2

theorem launch_tri {T : BP K γ} {k' : Sh K → M K δ} (H : RInv c s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) (hn : Q.name = some nm)
    {κ : Kap} (e : κ.1 = ρ.rid) (hb : ∀ j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S, (κ, j) ∈ σ.beg) (hμ : Again (muProg k κ.2.2.2) μ x.1.τ)
    (hD : Doom c.U s → Post c T x F)
    (hk : ∀ σ' W, RInv c s x σ' (z.pw W) → κ ∈ σ'.lau → σ' = { σ with lau := σ'.lau } → Mono s x σ z s x σ' (z.pw W) → Tri c F T (k' σ') x (z.pw W) S) :
    Tri c F T ((launch c.U c.cap σ Q.hd k nm κ).bind k') x z S := by
  have I := H.inv
  have ok := St.ok
  have pl := bearers_batch (U := c.U) St.batch
  obtain ⟨_, co⟩ := St.top.1.core
  unfold launch
  by_cases h1 : κ ∈ σ.lau
  · rw [if_pos h1]; exact hk σ z.w.1 H h1 rfl (.refl ..)
  rw [if_neg h1]
  by_cases h2 : ∃ κ' ∈ σ.lau, κ'.1 = κ.1 ∧ ∃ a ∈ κ.2.2.1, a ∈ κ'.2.2.1
  · obtain ⟨κ', l1, l2, a, l3, l4⟩ := h2
    obtain ⟨R₀, o, -, f2⟩ := I.lau.2.2 κ' l1
    obtain ⟨R₁, _, r₁, co₁, -, f1, f3⟩ := I.toInv0.two_core o
    have eh : R₀.hd = Q.hd := by rw [f3]; exact (co₁.same_rid I.sound co (f1.trans (l2.trans e))).1
    rw [eh] at f2
    obtain ⟨_, _, _, _, th, -, -, -, -, -, -, -, -, a5, -⟩ := St.other I hn e (hb _ (St.place I))
    obtain ⟨_, _, _, _, th', -, -, -, -, -, -, -, -, b5, -⟩ := St.other I hn (l2.trans e) (f2 _ (St.place I))
    refine Tri.doom (hD (doom_phase (hd := Q.hd) (rid := ρ.rid) (th := th) (th' := th') (a := a)
      (I.toInv0.opens co (by have := St.round; omega)) (fun q => h1 ?_) fun j hj => ?_))
    · subst q
      have := Hs.inj I.sound a5 b5
      injection this with u0 u1 u2
      rwa [show κ = κ' from Prod.ext l2.symm (Prod.ext u0 (Prod.ext u1 u2))]
    · obtain ⟨_, _, _, _, t1, -, -, -, -, -, -, -, -, c5, -, -, c6⟩ := St.other I hn e (hb j (pl ▸ hj))
      obtain ⟨_, _, _, _, t2, -, -, -, -, -, -, -, -, d5, -, -, d6⟩ := St.other I hn (l2.trans e) (f2 j (pl ▸ hj))
      exact ⟨by rw [a5.fn c5, ← e]; exact c6 a l3, by rw [b5.fn d5, ← e, ← l2]; exact d6 a l4⟩
  rw [if_neg h2, Ph.bind_assoc]
  have can : ∀ j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S, Can c s x σ z Q.hd nm κ (csOf Q ++ [cm]) k j := fun j hj => by
    obtain ⟨R, a, b, R', th, S1, a1, a2, a3, a4, -, a5, a6, -, -, a7, -⟩ := St.other I hn e (hb j hj)
    exact ⟨R, a, b, R', cm, S1, a1, a2, a3, a4, by rw [a5], a6, fun t ht => (S1.phs.1 t).2 ⟨by rw [a3, a5, a1, a2]; exact a7 t ht,
      fun κ' l1 l2 l3 => h2 ⟨κ', l1, l2.trans a1, t, ht, l3⟩⟩⟩
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, hJ, -⟩ := St.other I hn e (hb _ (St.place I))
  refine launch_loop (done := []) I hJ hμ _ z.w.1 ((nodup_of_ltL ok.S_sorted).filter _) can
    ⟨rfl, rfl, fun _ _ => rfl, nofun, fun _ a => a, fun _ a => a, ⟨fun _ a => a, fun _ a => a⟩, fun _ _ _ _ _ a => .inl a⟩ fun _ W L => ?_
  rw [List.nil_append] at L
  have sp : ∀ (h : Nat) R', z.w.1.procs[h]? = some R' → W.procs[h]? = some R' ∧ (∀ j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S, h ≠ σ.proc κ.1 j) ∨
      ∃ R a b, PPartySlot c s x σ z R a b R' cm k ∧ b.rid = κ.1 ∧ R.hd = Q.hd ∧ csOf R = csOf Q ∧ h = σ.proc κ.1 R.i ∧ (κ, R.i) ∈ σ.beg ∧
        W.procs[h]? = some (taken R' κ μ) ∧ Admits W R' κ.2.2.2 ∧ ∀ j ∈ (c.U.par Q.hd).S, j ≠ R.i →
          (⟨σ.num κ.1, .sign, R.i, j, (csOf Q ++ [cm], some (κ.2.2.1, κ.2.2.2, [])), .nil⟩ : PTag) ∈ W.tags :=
    fun h R' a => by
    by_cases e1 : ∃ j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S, h = σ.proc κ.1 j
    · obtain ⟨j, hj, rfl⟩ := e1
      obtain ⟨R, a', b, R'', _, S1, a1, rfl, a3, -, -, a5, -⟩ := St.other I hn e (hb j hj)
      have := S1.up.here; rw [a1, a] at this; cases this
      obtain ⟨d1, d2, d3⟩ := L.mine _ hj _ a
      refine .inr ⟨R, a', b, S1, a1, a3, a5, rfl, hb _ hj, d1, d2, fun j hj ne => d3 _ ?_⟩
      rw [← S1.pi]; exact mem_mkTags (v := fun _ => .nil) S1.kind S1.par S1.link (by rwa [a3]) (by rwa [S1.pi])
    · exact .inl ⟨(L.other h fun j hj e => e1 ⟨j, hj, e⟩).trans a, fun j hj e => e1 ⟨j, hj, e⟩⟩
  have T : PStep s s σ { σ with lau := σ.lau ++ [κ] } z.w.1 W := ⟨rfl, fun Q a => ⟨Q, a, rfl⟩, fun Q a => ⟨Q, a, rfl⟩, rfl, fun _ a => a,
    fun _ a => .inl a, rfl, rfl, fun _ a => a, List.prefix_append _ _, fun _ _ a => a, L.ideal, L.len, fun h R' a =>
      (sp h R' a).elim (fun b => ⟨_, _, b.1, fun _ => ⟨rfl, rfl⟩⟩) fun ⟨_, _, _, S1, _, _, _, _, _, b, _⟩ =>
        ⟨_, _, b, fun r => absurd S1.rdy r⟩, L.tags, L.ilog, L.appr, fun _ a => a⟩
  have M := T.mono (x := x)
  have new : ∀ κ', κ' ∈ σ.lau ++ [κ] → κ' ∈ σ.lau ∨ κ' = κ := fun κ' a => by simpa using a
  have ef1 : ∀ r, κ.1 ≠ r → (σ.lau ++ [κ]).filter (·.1 = r) = σ.lau.filter (·.1 = r) := fun r ne => by simp [List.filter_append, ne]
  have ef2 : (σ.lau ++ [κ]).filter (·.1 = κ.1) = σ.lau.filter (·.1 = κ.1) ++ [κ] := by simp [List.filter_append]
  refine hk _ W (H.ideal T rfl (I.pstep T ?pt ?tag ?rdy (fun _ _ a => .inl a) ⟨?nd, ?dis, fun κ' a => (new κ' a).imp id ?two⟩
    (fun _ _ _ a => .inl a) ?bg)) (by simp) rfl M
  case two =>
    rintro rfl
    obtain ⟨_, -, -, an⟩ := St.top.1.sent
    obtain ⟨R, a, -, b, -⟩ := I.toInv0.two_of co an
    exact ⟨R, e ▸ a, b ▸ St.batch, b ▸ hb⟩
  case nd => exact List.nodup_append.2 ⟨I.lau.1, by simp, fun a ha b hb e => h1 (by cases List.mem_singleton.1 hb; exact e ▸ ha)⟩
  case dis =>
    intro a ha b hb e1 ne t t1 t2
    rcases new a ha with ha | ea <;> rcases new b hb with hb | eb
    · exact I.lau.2.1 a ha b hb e1 ne t t1 t2
    · exact h2 ⟨a, ha, eb ▸ e1, t, eb ▸ t2, t1⟩
    · exact h2 ⟨b, hb, ea ▸ e1.symm, t, ea ▸ t1, t2⟩
    · exact ne (ea.trans eb.symm)
  case bg =>
    intro n' i cs' J M a
    exact (L.begun _ _ _ _ _ a).imp id fun b => ⟨κ, by simp, b⟩
  case pt =>
    intro r i R₂ a hs t κ' φ cs' u1 u2 u3 j hj ne rr v hr hv
    have a : W.procs[σ.proc r i]? = some R₂ := a
    have hh' : σ.proc r i < z.w.1.procs.length := L.len ▸ (List.getElem?_eq_some_iff.1 a).1
    have old := I.ptags r i _ (List.getElem?_eq_getElem hh') hs
    have u1 : ((σ.lau ++ [κ]).filter (·.1 = r))[t]? = some κ' := u1
    rcases sp _ _ (List.getElem?_eq_getElem hh') with ⟨d, far⟩ | ⟨R, _, b, S1, a1, a3, a4, a5, -, d, -, tg⟩ <;> rw [a] at d <;>
      have d := Option.some.inj d <;> rw [d] at u2 u3 hj ⊢
    · by_cases q : κ.1 = r
      · subst q
        rw [ph_none I (e ▸ (I.fin _ _ St.fin).1) hs (List.getElem?_eq_getElem hh') fun f => far i (St.signer I (e ▸ f)) rfl] at u2
        cases u2
      · exact L.tags _ (old t κ' φ cs' (ef1 r q ▸ u1) u2 u3 j hj ne rr v hr hv)
    · have q := ph_hs_inj I (a := (r, i)) (b := (κ.1, R.i)) hs (a1 ▸ S1.hs) a5
      injection q with q1 q2; subst q1 q2
      rw [ef2] at u1
      have u2 : (z.w.1.procs[σ.proc κ.1 R.i].phases ++ [{ I := κ.2.2.1, M := κ.2.2.2, μ := μ }])[t]? = some φ := u2
      have ln : z.w.1.procs[σ.proc κ.1 R.i].phases.length = (σ.lau.filter (·.1 = κ.1)).length := by
        have := S1.phs.2.1; rwa [a1] at this
      by_cases lt : t < (σ.lau.filter (·.1 = κ.1)).length
      · rw [List.getElem?_append_left lt] at u1; rw [List.getElem?_append_left (ln ▸ lt)] at u2
        exact L.tags _ (old t κ' φ cs' u1 u2 u3 j hj ne rr v hr hv)
      · rw [List.getElem?_append_right (by omega)] at u1 u2
        cases List.mem_singleton.1 (List.mem_of_getElem? u1); cases List.mem_singleton.1 (List.mem_of_getElem? u2)
        cases Nat.le_zero.1 hr.1
        cases S1.up.cs.symm.trans u3
        cases (show v = .nil from hv)
        rw [a4]; exact tg j (by have := S1.par; rw [a3] at this; exact this ▸ hj) ne
  case tag =>
    intro R a b cm' κ' j o e1 r19 hb' la hj ne bg l1 l2
    cases (new _ l2).resolve_left l1
    obtain ⟨R₁, a', b', R', _, S1, a1, a2, a3, -, -, a4, -⟩ := St.other I hn e bg
    obtain ⟨rfl, -, rfl⟩ := (I.toInv0.open_same S1.top.1 o S1.top.2.1 (a1.trans e1.symm) (by rw [S1.round, r19, (ph_task I o S1.top.1 (a1.trans e1.symm)).1])).2 a2
    cases last_unique I.toInv0 S1.ok S1.last (e1 ▸ la)
    rcases sp _ _ S1.up.here with ⟨-, d⟩ | ⟨R₂, _, _, S2, b1, -, -, b3, -, -, -, tg⟩
    · exact absurd (by rw [a1]) (d _ (a3 ▸ S1.place I))
    have q := (S1.own I S2.top (I.fin _ _ S2.fin).1 (by rw [b1, b3])).1
    subst q
    rw [a4]; exact tg j (a3 ▸ hj) ne
  case rdy =>
    intro R a b R' R'' cm' k' t p1 p2 cu f hb' e1 e2 ph
    rcases sp _ _ p1 with ⟨d, far⟩ | ⟨R₂, _, _, S2, b1, -, -, b3, b4, d, ad, -⟩ <;> cases d.symm.trans p2
    · have ne : κ.1 ≠ b.rid := fun e3 => by
        exact far R.i (St.signer I ((e3.symm.trans e) ▸ f)) (by rw [e3])
      refine ⟨fun u => (ph.1 u).trans (and_congr_right fun _ => ⟨fun g κ' l1 l2 => (new κ' l1).elim (g κ' · l2) fun e3 => absurd (e3 ▸ l2) ne,
        fun g κ' l1 => g κ' (List.mem_append_left _ l1)⟩), ef1 _ ne ▸ ph.2.1, fun t κ' φ u v => M.phIdeal (ph.2.2 t κ' φ (ef1 _ ne ▸ u) v) fun _ => rfl⟩
    · obtain ⟨rfl, rfl⟩ := S2.own I t (I.fin _ _ f).1 (by rw [b1, b3])
      cases S2.kh.symm.trans e2
      rw [← b1] at ef2
      refine ⟨fun u => ?_, by show (_ ++ _ : List Phase).length = _; rw [ef2]; simp [ph.2.1], fun t κ' φ u v => ?_⟩
      · show u ∈ List.filter _ _ ↔ _
        rw [List.mem_filter, ph.1 u]
        exact ⟨fun ⟨⟨g1, g2⟩, g3⟩ => ⟨g1, fun κ' l1 l2 => (new κ' l1).elim (g2 κ' · l2) fun e3 => by rw [e3]; simpa using g3⟩,
          fun ⟨g1, g2⟩ => ⟨⟨g1, fun κ' l1 => g2 κ' (List.mem_append_left _ l1)⟩, by simpa using g2 κ (by simp) b1.symm⟩⟩
      · rw [ef2] at u
        have v' : (R'.phases ++ [{ I := κ.2.2.1, M := κ.2.2.2, μ := μ }])[t]? = some φ := v
        by_cases lt : t < R'.phases.length
        · rw [List.getElem?_append_left (ph.2.1 ▸ lt)] at u; rw [List.getElem?_append_left lt] at v'
          exact (M.phIdeal (ph.2.2 t κ' φ u v') fun _ => rfl).congr ⟨rfl, rfl, rfl, rfl⟩
        · rw [List.getElem?_append_right (ph.2.1 ▸ Nat.le_of_not_lt lt)] at u; rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at v'
          cases List.mem_singleton.1 (List.mem_of_getElem? u); cases List.mem_singleton.1 (List.mem_of_getElem? v')
          have no : ∀ t, ¬ (look σ.pm (κ, R.i, t)).isSome := fun t a => h1 (I.pm _ _ _ a).1
          exact ⟨⟨rfl, rfl, b4, ad⟩, ⟨Nat.zero_le _, rfl⟩, ⟨hμ, nofun, rfl⟩, rfl, fun t => ⟨fun a => (no t a).elim, fun a => by simp at a⟩,
            fun t u a => (no t (by have a : look σ.pm _ = _ := a; rw [a]; rfl)).elim⟩

end E2E.TR
