import Model.AR.CutA
import Model.AR.CutT
import Model.AR.PsA
/-! The waiting sums of the party that is corrupted get their true messages. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c c' : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ : Sh K} {z v : RW K} {o : Shown} {w : IW} {n : KN K} {m : Inner}

def CtPat (x : SB K) (v : RW K) (n : KN K) : Prop := x.1.pend.filter (·.sk = n) = v.x.1.pend.filter (·.sk = n)
theorem cut_same (S : Same x v) (nf : isFail n = false) (hm : ∀ d ∈ x.1.pend, d.sk = n → d.m = m) : Same x (advZ v n m) := by
  refine ⟨S.tau, ?_, ?_, ?_, S.gamE, S.early⟩
  · show (_, v.x.2) = _
    unfold advZ; rw [S.rest]
  · show _ = (v.x.1.pend.map _).map blankP
    rw [S.pend, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp]; split
    · rename_i q
      obtain ⟨b, hb, eb⟩ := List.mem_map.1 (S.pend ▸ List.mem_map_of_mem (f := blankP) ha)
      have e1 : b.sk = a.sk := congrArg (·.1.sk) eb
      have e3 := hm b hb (e1.trans q)
      have e4 : b.m.shape = a.m.shape := congrArg (·.2) eb
      unfold blankP; dsimp only; rw [← e3, e4]
    · rfl
  · show _ = (v.x.1.pend.map _).filter _
    rw [S.fail]
    generalize v.x.1.pend = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons]; split
      · rename_i q; rw [List.filter_cons_of_neg (by rw [q, nf]; simp), List.filter_cons_of_neg (by dsimp only; rw [q, nf]; simp), ih]
      · rw [List.filter_cons, List.filter_cons, ih]
theorem cut_other {n' : KN K} (ne : n' ≠ n) (l : List (Pend K)) :
    (l.map fun e => if e.sk = n then { e with m := m } else e).filter (·.sk = n') = l.filter (·.sk = n') := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons]; split
    · rename_i q
      rw [List.filter_cons_of_neg (by dsimp only; rw [q]; simpa using ne.symm), List.filter_cons_of_neg (by rw [q]; simpa using ne.symm), ih]
    · rw [List.filter_cons, List.filter_cons, ih]
/-- What one turn of a loop gives. -/
def CtStep (c : Cx) (p : Party) (s : RWorld K) (x : SB K) (σ : Sh K) (z v v' : RW K) : Prop :=
  Taught c p s x σ z v' ∧ v'.w = v.w ∧ ∀ n, CtPat x v n → CtPat x v' n
theorem cut_turn (T : Taught c p s x σ z v) {kl} (hk : ∀ k ∈ kl, MayKnow c p s x z k) (nf : isFail n = false)
    (hm : ∀ d ∈ x.1.pend, d.sk = n → d.m = m) :
    CtStep c p s x σ z v (advZ { v with known := kl ++ v.known } n m) ∧ CtPat x (advZ { v with known := kl ++ v.known } n m) n := by
  have S : Same x { v with known := kl ++ v.known } := ⟨T.same.tau, T.same.rest, T.same.pend, T.same.fail, T.same.gamE, T.same.early⟩
  have a : CtPat x (advZ { v with known := kl ++ v.known } n m) n := patch_filter _ _ T.same.pend hm
  refine ⟨⟨⟨cut_same S nf hm, T.zz, fun k h => List.mem_append_right _ (T.old k h), fun e h => List.mem_append_right _ (T.plans e h),
    fun k h => (List.mem_append.1 h).elim (hk k) (T.may k)⟩, rfl, fun n' h => ?_⟩, a⟩
  by_cases e : n' = n
  · exact e ▸ a
  · exact h.trans (cut_other e _).symm
theorem cut_loop {α β : Type} (g : α → M K β) (key : α → KN K) (R : α → β → Prop) : ∀ (l : List α) (v : RW K), Taught c p s x σ z v →
    (∀ r ∈ l, ∀ v, Taught c p s x σ z v → Tri c' No (.ret ()) (g r) x v fun _ y b v' =>
      y = x ∧ CtStep c p s x σ z v v' ∧ CtPat x v' (key r) ∧ R r b) →
    Tri c' No (.ret ()) (eachM g l) x v fun _ y bs v' => y = x ∧ CtStep c p s x σ z v v' ∧ (∀ r ∈ l, CtPat x v' (key r)) ∧
      (∀ b ∈ bs, ∃ r ∈ l, R r b) ∧ ∀ r ∈ l, ∃ b ∈ bs, R r b
  | [], _, T, _ => Tri.ret ⟨rfl, ⟨T, rfl, fun _ h => h⟩, nofun, nofun, nofun⟩
  | r :: l, v, T, h => by
    unfold eachM
    refine Tri.bindR (h r List.mem_cons_self v T) fun b v₁ ⟨a1, a2, a3⟩ => ?_
    refine Tri.bindR (cut_loop g key R l v₁ a1.1 fun d hd => h d (List.mem_cons_of_mem _ hd)) fun bs v₂ ⟨b1, b2, b3, b4⟩ =>
      Tri.ret ⟨rfl, ⟨b1.1, b1.2.1.trans a1.2.1, fun n q => b1.2.2 n (a1.2.2 n q)⟩, List.forall_mem_cons.2 ⟨b1.2.2 _ a2, b2⟩,
        List.forall_mem_cons.2 ⟨⟨r, List.mem_cons_self, a3⟩, fun d hd => let ⟨u, q, e⟩ := b3 d hd; ⟨u, List.mem_cons_of_mem _ q, e⟩⟩,
        List.forall_mem_cons.2 ⟨⟨b, List.mem_cons_self, a3⟩, fun d hd => let ⟨u, q, e⟩ := b4 d hd; ⟨u, List.mem_cons_of_mem _ q, e⟩⟩⟩
theorem cut_look {X Z : Type} [DecidableEq X] {τ : Table X Z} {a : X} : (look τ a).isSome ↔ ∃ e ∈ τ, e.1 = a := by
  induction τ with
  | nil => exact ⟨nofun, nofun⟩
  | cons e τ ih =>
    obtain ⟨u, b⟩ := e
    by_cases q : u = a
    · subst q; exact ⟨fun _ => ⟨_, List.mem_cons_self, rfl⟩, fun _ => by rw [bx_self]; rfl⟩
    · rw [bx_ne q, ih]; simp [q]
theorem cut_none {a : Option Bytes} (h : ¬ a.isSome = true) : a = none := by cases a <;> simp_all
theorem cut_round (I : Inv c none s x σ z) {P hs ρ} (r : Reg c s x σ n P m hs ρ) :
    isFail n = false ∧ ((look σ.msgs n).isSome ↔ (look x.1.opened n).isSome) ∧
      (look x.1.opened n = none → ∀ d ∈ x.1.pend, d.sk = n → d.m = m) := by
  obtain ⟨ids, l, e, mem⟩ := SealedAt.isVk r.sealed
  rw [r.name] at e mem
  refine ⟨by rw [e]; rfl, by rw [e]; exact I.msgs .., fun op d hd q => ?_⟩
  have := (I.pend.2 d hd (by rw [q, e]; rfl)).resolve_left fun g => by have := I.gone n mem (q ▸ g.1); rw [op] at this; cases this
  rw [if_neg (by rw [q, e]; simp [isFail])] at this
  obtain ⟨P', hs', ρ', r', -⟩ := this
  obtain rfl : ρ' = ρ := Option.some.inj ((q ▸ r'.entry).symm.trans r.entry)
  exact (I.toInv0.base.one_rec r'.sent r.sent).2.1
theorem cut_phase (I : Inv c none s x σ z) {ρ} (r : PReg c s x σ n ρ m) :
    isFail n = false ∧ x.1.bytes n = look x.1.opened n ∧ (look x.1.opened n = none → ∀ d ∈ x.1.pend, d.sk = n → d.m = m) := by
  obtain ⟨P, th, sk, a1, -, a3, a4, -⟩ := r
  obtain ⟨ids, l, e, mem⟩ := a3.isVk
  rw [a4] at e mem
  refine ⟨by rw [e]; rfl, by rw [e]; rfl, fun op d hd q => ?_⟩
  obtain ⟨ρ', Q, t, sk', b1, -, b3, b4, -⟩ := (I.ps.pend d hd (by rw [q, e]; rfl)).2.resolve_right fun g => by
    have := I.gone n mem (q ▸ g); rw [op] at this; cases this
  obtain ⟨_, _, g, _⟩ := b3.isVk
  rw [b4, q, e] at g; injection g with g1 g2
  subst g1
  exact ((a1.same I b1).2.2.2 g2).2.symm
theorem cut_patch {β : Type} {b : β} {Q : Unit → SB K → β → RW K → Prop} (h : Q () x b (advZ v n m)) :
    Tri c' No (.ret ()) ((patch n m).bind fun _ => .ret b) x v Q := (Tri.ret (z := advZ v n m) h :)
theorem cut_patch' {Q : Unit → SB K → Unit → RW K → Prop} (h : Q () x () (advZ v n m)) : Tri c' No (.ret ()) (patch n m) x v Q :=
  (Tri.ret (z := advZ v n m) h :)
theorem cut_purge (S : Same x v) (U : Setup) (ms) : purge U σ v.x.1 p ms = purge U σ x.1 p ms := by unfold purge; rw [bn_name S]

theorem stCut (K : Kem1) : StCut K := fun c p s x σ z o w H hp C => by
  have I := H.inv
  unfold sCut
  refine Tri.get (Tri.bindR (cut_teach (z := z) I hp C) fun _ v₀ ⟨T₀, w₀⟩ => ?_)
  refine Tri.bindR (R := fun ms v => v.w = w ∧ CutOut c p s x σ z ms v) ?_ fun ms v ⟨a, b⟩ =>
    Tri.ret ⟨rfl, a, ms, cut_purge (v := z) I.same _ _, b⟩
  unfold ownAll
  refine Tri.get (Tri.bindR (cut_loop (c := c) (p := p) (s := s) (σ := σ) (z := z) _ (·.1) (fun _ _ => True) _ v₀ T₀ fun r hr v T => ?_)
    fun _ v₁ ⟨s₁, p₁, _⟩ => ?_)
  · obtain ⟨g2, g3⟩ := _root_.of_decide_eq_true (List.mem_filter.1 hr).2
    have g1 := mem_firsts.1 (List.mem_filter.1 hr).1
    obtain ⟨m, rg⟩ := (I.ps.recs _ _ g1).resolve_right fun q => cut_hon hp (g2 ▸ q.2)
    obtain ⟨nf, eb, hm⟩ := cut_phase I rg
    rw [T₀.same.bytes, eb] at g3
    refine Tri.bindR (true_psi_tri K c p s x σ z v r.1 r.2 m H hp T rg g2) fun a v' ⟨e1, kl, e2, hk⟩ => ?_
    subst e1 e2
    exact cut_patch' ⟨rfl, (cut_turn T hk nf (hm g3)).1, (cut_turn T hk nf (hm g3)).2, trivial⟩
  refine (cut_loop (c := c) (p := p) (s := s) (σ := σ) (z := z) _ (·.1) (fun r b => b.1 = r.1) _ v₁ s₁.1 fun r hr v T => ?_).mono
    (fun _ _ ms v₂ ⟨e, s₂, p₂, b1, b2⟩ => ⟨e, s₂.2.1.trans (s₁.2.1.trans w₀), s₂.1.same, s₂.1.zz, ⟨s₂.1.old, s₂.1.plans, s₂.1.may⟩,
      fun n => cut_look.trans ⟨fun ⟨b, hb, q⟩ => ?_, fun ⟨g3, ρ, g1, g2⟩ => ?_⟩, fun n op h => ?_⟩) fun _ _ d => d
  · obtain ⟨g2, g3⟩ := _root_.of_decide_eq_true (List.mem_filter.1 hr).2
    have g1 := mem_firsts.1 (List.mem_filter.1 hr).1
    obtain ⟨P, m, hs, rg⟩ := (I.recs _ _ g1).resolve_right fun q => cut_hon hp (g2 ▸ q.2)
    obtain ⟨nf, eb, hm⟩ := cut_round I rg
    have op := cut_none fun q => by have := eb.2 q; rw [g3] at this; cases this
    obtain ⟨_, co⟩ := rg.sent.core'
    have ep : P.p = p := by rw [← g2, (I.toInv0.says co).entry]; rfl
    refine Tri.bindR (true_msg_tri K c p s x σ z o w v r.1 P m hs r.2 H hp C T rg ep g3) fun a v' ⟨e1, kl, e2, hk⟩ => ?_
    subst e1 e2
    exact cut_patch ⟨rfl, (cut_turn T hk nf (hm op)).1, (cut_turn T hk nf (hm op)).2, rfl⟩
  · obtain ⟨r, hr, e⟩ := b1 b hb
    obtain ⟨g2, g3⟩ := _root_.of_decide_eq_true (List.mem_filter.1 hr).2
    have g1 := mem_firsts.1 (List.mem_filter.1 hr).1
    rw [← q, e]; exact ⟨g3, r.2, g1, g2⟩
  · exact b2 (n, ρ) (List.mem_filter.2 ⟨mem_firsts.2 g1, decide_eq_true ⟨g2, g3⟩⟩)
  · rcases h with ⟨ρ, g1, g2⟩ | ⟨ρ, g1, g2⟩
    · obtain ⟨P, m, hs, rg⟩ := (I.recs _ _ g1).resolve_right fun q => cut_hon hp (g2 ▸ q.2)
      have g3 : look σ.msgs n = none := by
        cases q : look σ.msgs n with
        | none => rfl
        | some _ => have := (cut_round I rg).2.1.1 (by rw [q]; rfl); rw [op] at this; cases this
      exact p₂ (n, ρ) (List.mem_filter.2 ⟨mem_firsts.2 g1, decide_eq_true ⟨g2, g3⟩⟩)
    · obtain ⟨m, rg⟩ := (I.ps.recs _ _ g1).resolve_right fun q => cut_hon hp (g2 ▸ q.2)
      exact s₂.2.2 n (p₁ (n, ρ) (List.mem_filter.2 ⟨mem_firsts.2 g1, decide_eq_true ⟨g2, by rw [T₀.same.bytes, (cut_phase I rg).2.1]; exact op⟩⟩))

end E2E.AR
