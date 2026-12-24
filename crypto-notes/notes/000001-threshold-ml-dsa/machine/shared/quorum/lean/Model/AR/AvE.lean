import Model.AR.AvA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ σ₁ : Sh K} {z z₁ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' : Rec K} {cur : Option (RProc K)} {P' : Proc}

def advKeys (c : Cx) (b : ISt K) (P : RProc K) (m : Inner) (ρ : Rec K) : List (GK K) :=
  ρ.tl.map fun e => (b.name (P.pk e.2), .echo e.1 P.i e.2 P.th (tval (P.at c.U).f e.1 m.1.ent e.2))
def advSh (c : Cx) (x : SB K) (σ : Sh K) (P : RProc K) (m : Inner) (ρ : Rec K) : Sh K :=
  { σ with msgs := (x.1.name P.sk, m) :: σ.msgs, shown := advKeys c x.1 P m ρ ++ σ.shown }
noncomputable def advZ (z : RW K) (n : KN K) (m : Inner) : RW K :=
  { z with x := ({ z.x.1 with pend := z.x.1.pend.map fun e => if e.sk = n then { e with m := m } else e }, z.x.2) }
structure StepEff (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (m : Inner) (ρ : Rec K) (σ₁ : Sh K) (z₁ : RW K)
    (P' : Proc) : Prop where
  procs : (∃ h P₀, look σ.hs (ρ.rid, P.i) = some h ∧ σ₁.hs = σ.hs ∧ z.w.1.procs[h]? = some P₀ ∧ z₁.w.1.procs = z.w.1.procs.set h P') ∨
    (look σ.hs (ρ.rid, P.i) = none ∧ σ₁.hs = ((ρ.rid, P.i), z.w.1.procs.length) :: σ.hs ∧ z₁.w.1.procs = z.w.1.procs ++ [P'])
  eng : ∃ ω p t ω' p' t', z.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω, p, t)) ∧
    z₁.w.2.2.2 = z.w.2.2.2.set (σ.num ρ.rid) (some (c.U.par P.hd, ω', p', t')) ∧ Agree P.i ω p t ω' p' t' ∧
    ∀ e ∈ planB x.1 ρ, p'.b P.i = true ∧ ∃ v, look z.Γ e.1 = some v ∧ Has e.2 ω' v ∧ look σ₁.rest e.1 = some (blank e.2 v)
  keys : ∃ Q, Two σ Q ρ.rid ∧ Q.i = P.i ∧ ∀ j ∈ others c.U P, (c.U.par P.hd).C j = false → kix σ.alts x.1 Q j = .inl ()
  used : z₁.used = (planB x.1 ρ).map (·.1) ++ z.used ∧ ∀ e ∈ planB x.1 ρ, e.1 ∉ z.used ∧ ∀ rid, OfRun e.1 rid → rid = ρ.rid
  rest : ∀ k ∈ z.used, look σ₁.rest k = look σ.rest k
  blk : σ₁.blk = if P.round = 3 then ((ρ.rid, P.i), planB x.1 ρ) :: σ.blk else σ.blk
  aud : P.round = 4 → P.hd.kind = .batch → ∀ a ∈ audOf (c.U.par P.hd) (csOf P), ∀ l, look σ.blk (ρ.rid, P.i) = some l →
    ∀ e ∈ l, e.2 = .b P.i (Fin.ofNat 64 a) → e.1 ∈ z₁.known
  world : z₁.w.1 = { z.w.1 with procs := z₁.w.1.procs, tags := z₁.w.1.tags, kgs := z₁.w.1.kgs, bats := z₁.w.1.bats, blocks := z₁.w.1.blocks } ∧
    z₁.w.2.2.1 = z.w.2.2.1 ∧ z₁.w.2.1.disk = z.w.2.1.disk ∧ z₁.w.2.1.kinds = z.w.2.1.kinds
  tags : ∀ g ∈ z.w.1.tags, g ∈ z₁.w.1.tags
  vault : ∀ a j, (a, j) ≠ (σ.num ρ.rid, P.i) → z₁.w.2.1.key a j = z.w.2.1.key a j ∧ z₁.w.2.1.out a j = z.w.2.1.out a j
  kgs : z₁.w.1.kgs = z.w.1.kgs ∨ (σ.num ρ.rid ∉ z.w.1.kgs ∧ z₁.w.1.kgs = z.w.1.kgs ++ [σ.num ρ.rid] ∧ ρ.rid ∈ s.kgs)
  bats : (z₁.w.1.bats = z.w.1.bats ∧ z₁.w.1.blocks = z.w.1.blocks) ∨ (σ.num ρ.rid ∉ z.w.1.bats ∧ z₁.w.1.bats = σ.num ρ.rid :: z.w.1.bats ∧
    z₁.w.1.blocks = z.w.1.blocks + P.hd.K / 4 ∧ ρ.rid ∈ s.bats)
  cur : Cur c s x σ z₁ P ρ.rid P'
  logged : ∀ e ∈ ρ.tl, Logged z₁ (σ.num ρ.rid) e.1 P.i e.2 (csOf P) (tval (P.at c.U).f e.1 m.1.ent e.2)
structure AvMid (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (m : Inner) (ρ : Rec K) (σ₁ : Sh K) (z₁ : RW K) :
    Prop where
  sh : σ₁ = { σ with line := σ₁.line, hs := σ₁.hs, rest := σ₁.rest, blk := σ₁.blk }
  line : σ₁.line = if ρ.x = none then σ.line else ((ρ.rid, P.round), P.th) :: σ.line
  zx : z₁.x = z.x ∧ z₁.Γ = z.Γ
  kmono : ∀ k ∈ z.known, k ∈ z₁.known
  knew : ∀ k ∈ z₁.known, k ∈ z.known ∨ k ∈ z₁.used ∨ (look x.1.opened k.1).isSome ∨ (ρ.rid ∈ σ.burnt ∧ OfRun k ρ.rid) ∨
    ∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, (c.U.par Q.hd).C (far Q.i e) = true ∧
      k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2)
  body : ((ρ.x = none ∨ ρ.rid ∈ σ.burnt) ∧ ρ.seed = none ∧ σ₁.hs = σ.hs ∧ σ₁.rest = σ.rest ∧ σ₁.blk = σ.blk ∧ z₁.used = z.used ∧ z₁.w = z.w) ∨
    (ρ.x ≠ none ∧ ρ.rid ∉ σ.burnt ∧ ∃ P', StepEff c s x σ z P m ρ σ₁ z₁ P')

theorem StepEff.engAt (F : StepEff c s x σ z P m ρ σ₁ z₁ P') {a R ω p t} (h : z.w.2.2.2[a]? = some (some (R, ω, p, t))) :
    (a ≠ σ.num ρ.rid ∧ z₁.w.2.2.2[a]? = some (some (R, ω, p, t))) ∨
    (a = σ.num ρ.rid ∧ ∃ ω' p' t', z₁.w.2.2.2[a]? = some (some (R, ω', p', t')) ∧ Agree P.i ω p t ω' p' t') := by
  obtain ⟨ω₀, p₀, t₀, ω', p', t', a1, a2, a3, _⟩ := F.eng
  by_cases e : σ.num ρ.rid = a
  · subst e; cases a1.symm.trans h
    exact .inr ⟨rfl, ω', p', t', by rw [a2]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, a3⟩
  · exact .inl ⟨fun q => e q.symm, by rw [a2, List.getElem?_set_ne e]; exact h⟩
theorem StepEff.hsM (F : StepEff c s x σ z P m ρ σ₁ z₁ P') {a v} (h : look σ.hs a = some v) : look σ₁.hs a = some v := by
  rcases F.procs with ⟨_, _, _, e, _⟩ | ⟨n, e, _⟩ <;> rw [e]
  · exact h
  · rw [av_look_cons, if_neg fun q => by rw [← q, n] at h; cases h]; exact h
theorem StepEff.hsB (F : StepEff c s x σ z P m ρ σ₁ z₁ P') {a v} (h : look σ₁.hs a = some v) : look σ.hs a = some v ∨ a = (ρ.rid, P.i) := by
  rcases F.procs with ⟨_, _, _, e, _⟩ | ⟨n, e, _⟩ <;> rw [e] at h
  · exact .inl h
  · rw [av_look_cons] at h; split at h
    · exact .inr (Eq.symm ‹_›)
    · exact .inl h
theorem StepEff.own (F : StepEff c s x σ z P m ρ σ₁ z₁ P') : ∃ h, look σ₁.hs (ρ.rid, P.i) = some h ∧ z₁.w.1.procs[h]? = some P' := by
  rcases F.procs with ⟨h, _, a, e, b, d⟩ | ⟨n, e, d⟩
  · exact ⟨h, e ▸ a, by rw [d]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 b).1⟩
  · exact ⟨_, by rw [e, av_look_cons, if_pos rfl], by rw [d]; simp⟩
theorem StepEff.other (I : Inv0 c cur s x σ z) (F : StepEff c s x σ z P m ρ σ₁ z₁ P') {a h P₂} (ne : a ≠ (ρ.rid, P.i))
    (e : look σ.hs a = some h) (q : z.w.1.procs[h]? = some P₂) : z₁.w.1.procs[h]? = some P₂ := by
  rcases F.procs with ⟨h', _, b, _, _, d⟩ | ⟨_, _, d⟩ <;> rw [d]
  · rw [List.getElem?_set_ne fun (g : h' = h) => ne (av_hs_inj I e (g ▸ b))]; exact q
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1]; exact q
theorem StepEff.back (F : StepEff c s x σ z P m ρ σ₁ z₁ P') {h P₂} (q : z₁.w.1.procs[h]? = some P₂) :
    z.w.1.procs[h]? = some P₂ ∨ (look σ₁.hs (ρ.rid, P.i) = some h ∧ P₂ = P') := by
  rcases F.procs with ⟨h', _, b, e, g, d⟩ | ⟨_, e, d⟩ <;> rw [d] at q
  · by_cases k : h' = h
    · subst k; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 g).1] at q; cases q; exact .inr ⟨e ▸ b, rfl⟩
    · rw [List.getElem?_set_ne k] at q; exact .inl q
  · by_cases k : h < z.w.1.procs.length
    · rw [List.getElem?_append_left k] at q; exact .inl q
    · have l := (List.getElem?_eq_some_iff.1 q).1
      have : h = z.w.1.procs.length := by simp at l; omega
      subst this; simp at q; exact .inr ⟨by rw [e, av_look_cons, if_pos rfl], q.symm⟩

theorem AvMid.mono (D : Due c cur s x σ z P m hs ρ) (F : AvMid c s x σ z P m ρ σ₁ z₁) :
    Mono s x σ z s x (advSh c x σ₁ P m ρ) (advZ z₁ (x.1.name P.sk) m) := by
  have ms : ∀ a v, look σ.msgs a = some v → look (advSh c x σ₁ P m ρ).msgs a = some v := fun a b h => by
    show look (_ :: σ₁.msgs) a = _
    rw [F.sh, av_look_cons, if_neg fun e => by rw [← e, D.new] at h; cases h]; exact h
  have ln : ∀ a v, look σ.line a = some v → look σ₁.line a = some v := fun a b h => by
    rw [F.line]; split
    · exact h
    · rw [av_look_cons]; split
      · rename_i e q; rw [(D.line e).1 b (q ▸ h)]
      · exact h
  have sw : ∀ a ∈ σ.shown, a ∈ (advSh c x σ₁ P m ρ).shown := fun a h => List.mem_append_right _ (by rw [F.sh]; exact h)
  have R := Mono.refl s x σ z
  rcases F.body with ⟨_, _, b1, b2, b3, b4, b5⟩ | ⟨hx, _, P', E⟩
  · rw [F.sh] at ms sw ⊢
    exact { R with
      msgs := ms, line := ln, shown := sw, hs := b1 ▸ R.hs, blk := b3 ▸ R.blk, used := b4 ▸ R.used, known := F.kmono
      runs := b5 ▸ R.runs, ptags := b5 ▸ R.ptags, etags := b5 ▸ R.etags, disk := b5 ▸ R.disk, mark := b5 ▸ R.mark, appr := b5 ▸ R.appr
      ilog := b5 ▸ R.ilog }
  · have w := E.world.1
    have hb : ∀ a v, look σ.blk a = some v → look σ₁.blk a = some v := fun a v h => by
      rw [E.blk]; split
      · rename_i r; rw [av_look_cons, if_neg fun e => by rw [← e, D.noblk hx r] at h; cases h]; exact h
      · exact h
    rw [F.sh] at ms sw ⊢
    exact { R with
      msgs := ms, line := ln, shown := sw, hs := fun _ _ h => E.hsM h, blk := hb, known := F.kmono
      used := fun k h => by show k ∈ z₁.used; rw [E.used.1]; exact List.mem_append_right _ h
      runs := fun a r h => by show z₁.w.1.runs[a]? = _; rw [w]; exact h
      ptags := E.tags
      etags := fun a R ω p t h => (E.engAt h).elim (fun q => ⟨ω, p, t, q.2, fun _ g => g⟩) fun ⟨_, ω', p', t', q, A⟩ => ⟨ω', p', t', q, A.tags⟩
      disk := fun p d h => ⟨by show z₁.w.1.disk p = _; rw [w]; exact h, by show z₁.w.2.1.disk p = _; rw [E.world.2.2.1]⟩
      mark := fun p h => by show z₁.w.1.mark p = _; rw [w]; exact h
      appr := ⟨fun a h => by show a ∈ z₁.w.1.appr; rw [w]; exact h, fun a h => by show a ∈ z₁.w.1.holds; rw [w]; exact h⟩
      ilog := fun a h => by show a ∈ z₁.w.1.log; rw [w]; exact h }
theorem av_reg_back (hr : σ₁.recs = σ.recs) (ht : σ₁.two = σ.two) {n hs'} (h : Reg c s x σ₁ n Q m' hs' ρ') : Reg c s x σ n Q m' hs' ρ' :=
  ⟨h.sent, h.sealed, by unfold Anc; rw [← ht]; exact h.anc, h.name, hr ▸ h.entry⟩
theorem AvMid.opened (D : Due c cur s x σ z P m hs ρ) (F : AvMid c s x σ z P m ρ σ₁ z₁) :
    Open c s x (advSh c x σ₁ P m ρ) Q m' ρ' ↔ Open c s x σ Q m' ρ' ∨ (Q = P ∧ m' = m ∧ ρ' = ρ) := by
  have M := F.mono D
  constructor
  · rintro ⟨⟨hs', r⟩, e⟩
    have r' : Reg c s x σ _ Q m' hs' ρ' := av_reg_back (by rw [F.sh]; rfl) (by rw [F.sh]; rfl) r
    have e : look (_ :: σ₁.msgs) (x.1.name Q.sk) = some m' := e
    rw [av_look_cons] at e; split at e
    · rename_i en
      have e1 : ρ' = ρ := Option.some.inj (r'.entry.symm.trans (en ▸ D.reg.entry))
      subst e1
      have := D.inv.base.one_rec r'.sent D.reg.sent
      exact .inr ⟨this.1, this.2.1, rfl⟩
    · exact .inl ⟨⟨hs', r'⟩, by rw [F.sh] at e; exact e⟩
  · rintro (h | ⟨rfl, rfl, rfl⟩)
    · exact M.opn D.inv.ground h
    · exact ⟨⟨hs, M.reg D.inv.ground D.reg⟩, by show look (_ :: σ₁.msgs) _ = _; rw [av_look_cons, if_pos rfl]⟩
theorem AvMid.tau (F : AvMid c s x σ z P m ρ σ₁ z₁) : z₁.w.2.2.1 = z.w.2.2.1 := by
  rcases F.body with b | ⟨_, _, _, E⟩
  · rw [b.2.2.2.2.2.2]
  · exact E.world.2.1
theorem AvMid.same (D : Due c cur s x σ z P m hs ρ) (F : AvMid c s x σ z P m ρ σ₁ z₁) : Same x (advZ z₁ (x.1.name P.sk) m) := by
  have S := D.inv.same
  obtain ⟨ids, l, nv, _⟩ := SealedAt.isVk D.reg.sealed
  refine ⟨S.tau.trans F.tau.symm, ?_, ?_, ?_, fun n k h => by show look z₁.Γ _ = _; rw [F.zx.2]; exact S.gamE n k h, S.early⟩
  · show (_, z₁.x.2) = _
    unfold advZ; rw [F.zx.1, S.rest]
  · show _ = (z₁.x.1.pend.map _).map blankP
    rw [F.zx.1, S.pend, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp]; split
    · rename_i q
      obtain ⟨b, hb, eb⟩ := List.mem_map.1 (S.pend ▸ List.mem_map_of_mem (f := blankP) ha)
      have e1 : b.sk = a.sk := congrArg (·.1.sk) eb
      have := (D.inv.pend.2 b hb (by rw [e1, q, nv]; rfl)).resolve_left fun g => D.stands (by rw [← q, ← e1]; exact g.1)
      rw [if_neg (by rw [e1, q, nv]; simp [isFail])] at this
      obtain ⟨Q, hs', ρ', r, _⟩ := this
      have e2 : ρ' = ρ := Option.some.inj (r.entry.symm.trans (e1 ▸ q ▸ D.reg.entry))
      subst e2
      have e3 := (D.inv.base.one_rec r.sent D.reg.sent).2.1
      have e4 : b.m.shape = a.m.shape := congrArg (·.2) eb
      unfold blankP; dsimp only; rw [← e3, e4]
    · rfl
  · show _ = (z₁.x.1.pend.map _).filter _
    rw [F.zx.1, S.fail]
    generalize z.x.1.pend = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons]; split
      · rename_i q; rw [List.filter_cons_of_neg (by rw [q, nv]; simp [isFail]), List.filter_cons_of_neg (by dsimp only; rw [q, nv]; simp [isFail]), ih]
      · rw [List.filter_cons, List.filter_cons, ih]

end E2E.AR
