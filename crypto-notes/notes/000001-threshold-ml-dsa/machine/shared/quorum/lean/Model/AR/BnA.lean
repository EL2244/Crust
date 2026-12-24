import Model.AR.Join
import Model.AR.Mono
import Model.AR.Rules
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z v : RW K} {P Q : RProc K} {rid : Y}
  {ω ω₀ : Om} {p p₀ : Pin} {t t₀ : RunSt} {u : Msg} {ρ : Rec K} {R : Par}

def Alive (σ : Sh K) (W : World) (R : Par) (rid : Y) (n : Nat) (t : RunSt) (i : Id) : Prop :=
  ∀ h, look σ.hs (rid, i) = some h → ∃ P' ns J, W.procs[h]? = some P' ∧ P'.dead = false ∧ P'.cs = none ∧ P'.run = some (n, ns) ∧ P'.i = i ∧
    t.join i = some J ∧ J.link = (fun _ => true) ∧ t.dead i = false ∧ (t.tr i).length < R.k + 6
structure BL (c : Cx) (x : SB K) (σ : Sh K) (z : RW K) (rid : Y) (R : Par) (ω₀ : Om) (p₀ : Pin) (t₀ : RunSt) (todo : List Id)
    (σ' : Sh K) (v : RW K) (ω : Om) (p : Pin) (t : RunSt) : Prop where
  sh : σ' = { σ with hs := σ'.hs }
  hs_old : ∀ a h, look σ.hs a = some h → look σ'.hs a = some h
  hs_new : ∀ rid' i h, look σ'.hs (rid', i) = some h → look σ.hs (rid', i) = some h ∨ (rid' = rid ∧
    ∃ Q P', Two σ Q rid ∧ Q.i = i ∧ v.w.1.procs[h]? = some P' ∧ Alike c σ rid Q P')
  rest : v.x = z.x ∧ v.used = z.used ∧ v.Γ = z.Γ
  known : (∀ k ∈ z.known, k ∈ v.known) ∧ ∀ k ∈ v.known, k ∈ z.known ∨ k ∈ z.used ∨ ∃ Q, Two σ Q rid ∧ ∃ e ∈ badCalls c.U Q, ∃ m,
    k = gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) ∧ readable k = false
  world : v.w.1 = { z.w.1 with procs := v.w.1.procs }
  vault : v.w.2.1 = { z.w.2.1 with key := v.w.2.1.key } ∧ ∀ a j, a ≠ σ.num rid → v.w.2.1.key a j = z.w.2.1.key a j
  tau : v.w.2.2.1 = z.w.2.2.1
  old : ∀ (h : Nat) P', z.w.1.procs[h]? = some P' → v.w.1.procs[h]? = some P'
  new : ∀ (h : Nat) P', v.w.1.procs[h]? = some P' → h < z.w.1.procs.length ∨ look σ'.hs (rid, P'.i) = some h
  eng : v.w.2.2.2 = z.w.2.2.2.set (σ.num rid) (some (R, ω, p, t))
  s_old : ∀ y, p₀.s y = true → p.s y = true ∧ ∀ n, ω.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω₀.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) ∧
    ω.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω₀.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n)
  s_new : ∀ y, p.s y = true → p₀.s y = true ∨ ∃ i ∈ R.hon R.places, Reads i (fun _ => .inl ()) y
  b_old : ∀ j, p₀.b j = true → p.b j = true ∧ ∀ u, ω.2.2 (j, u) = ω₀.2.2 (j, u)
  tags : ∀ g ∈ t₀.tags, g ∈ t.tags
  join : ∀ i, (t.join i ≠ none ↔ (look σ'.hs (rid, i)).isSome) ∧ (t.join i = none → R.C i = false → p.b i = false ∧ t.tr i = [] ∧ t.dead i = false)
  alive : ∀ i ∈ todo, Alive σ' v.w.1 R rid (σ.num rid) t i
  done : ∀ i ∈ R.hon R.places, i ∉ todo → (∀ Q, Two σ Q rid → Q.i = i → ∀ e ∈ planS c.U σ.alts x.1 Q rid, notLate e = true → e.1 ∈ v.known) ∧
    ∀ l, look σ.blk (rid, i) = some l → ∀ e ∈ l, e.1 ∈ v.known

theorem bn_name (h : Same x z) : z.x.1.name = x.1.name := by funext a; rw [h.rest]; rfl
theorem bn_planS (h : Same x z) (U alts) : planS U alts z.x.1 P rid = planS U alts x.1 P rid := by
  unfold planS kix; rw [bn_name h]
theorem BL.same {todo} (B : BL c x σ z rid R ω₀ p₀ t₀ todo σ' v ω p t) (h : Same x z) : Same x v :=
  ⟨h.tau.trans B.tau.symm, by rw [B.rest.1]; exact h.rest, by rw [B.rest.1]; exact h.pend, by rw [B.rest.1]; exact h.fail,
    by rw [B.rest.2.2]; exact h.gamE, h.early⟩
theorem BL.has {todo} (B : BL c x σ z rid R ω₀ p₀ t₀ todo σ' v ω p t) {e : Sl} {a}
    (h : match e with | .p k l a b => p₀.s (k, l, a, b) = true | .q k l a b => p₀.s (k, l, a, b) = true | .b j _ => p₀.b j = true)
    (H : Has e ω₀ a) : Has e ω a := by
  cases e with
  | p k l a b => exact fun n => ((B.s_old _ h).2 n).1.trans (H n)
  | q k l a b => exact fun n => ((B.s_old _ h).2 n).2.trans (H n)
  | b j a => exact fun n => ((B.b_old _ h).2 _).trans (H n)

theorem bn_partner {i j : Id} (h : j ∈ partners R i) : j ∈ R.places ∧ j ≠ i := by
  unfold partners at h; have h := List.mem_filter.1 h
  refine ⟨?_, by simpa using h.2⟩
  have a := h.1; split at a
  · exact a
  · exact D_placesL R a
theorem bn_mem_plan {U : Setup} {alts} {b : ISt K} {e : GK K × Sl} (rk : P.rk.map (·.1) = partners (U.par P.hd) P.i)
    (h : e ∈ planS U alts b P rid) : ∃ d ∈ fcalls (U.par P.hd) P.i P.pk P.rk, ∃ j, j ∈ (U.par P.hd).hon (U.par P.hd).places ∧ j ≠ P.i ∧
      ((d.2.2.1 = P.i ∧ d.2.2.2 = j) ∨ (d.2.2.1 = j ∧ d.2.2.2 = P.i)) ∧ (notLate e = true → d.2.1 ≠ .late) ∧
      (e = ((b.name d.1, fcall rid false d.2.1 d.2.2.1 d.2.2.2), .p (kix alts b P j) d.2.1 d.2.2.1 d.2.2.2) ∨
       e = ((b.name d.1, fcall rid true d.2.1 d.2.2.1 d.2.2.2), .q (kix alts b P j) d.2.1 d.2.2.1 d.2.2.2)) := by
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 h
  have hd := List.mem_filter.1 hd
  have us := (used_iff P.pk P.rk rk d.2.1 d.2.2.1 d.2.2.2).2 ⟨d, hd.1, rfl⟩
  have key : ∃ j, j ∈ (U.par P.hd).places ∧ j ≠ P.i ∧ ((d.2.2.1 = P.i ∧ d.2.2.2 = j) ∨ (d.2.2.1 = j ∧ d.2.2.2 = P.i)) := by
    rcases us with ⟨j, hj, ⟨a, e⟩ | ⟨a, e1, e2⟩⟩ | ⟨_, _, j, hj, ne, e1, e2⟩
    · exact ⟨j, (bn_partner hj).1, (bn_partner hj).2, e⟩
    · exact ⟨j, (bn_partner hj).1, (bn_partner hj).2, by rw [e1, e2]; exact lohiL _ _⟩
    · exact ⟨j, List.mem_append_left _ hj, ne, by rw [e1, e2]; exact lohiL _ _⟩
  obtain ⟨j, a1, a2, a3⟩ := key
  have a4 : notLate e = true → d.2.1 ≠ .late := fun n q => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [notLate, fcall, q] at n
  have f : far P.i d = j := by unfold far; rcases a3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, a2]
  refine ⟨d, hd.1, j, tw_mem_hon.2 ⟨a1, by simpa [f] using hd.2⟩, a2, a3, a4, ?_⟩
  simpa only [f, List.mem_cons, List.not_mem_nil, or_false] using he
theorem bn_mix {F : Type} [Field F] {C : Id → Bool} {al : Id → Alt} {i j a b : Id} {l : Lab} (w : Ix → F) (kn) (hc : C j = false) (ne : j ≠ i)
    (e : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) (n : Fin (2 ^ 22)) : mix C (fun _ => true) al i w kn l a b n = w (.inl (), l, a, b, n) := by
  unfold mix rdS
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc, ne, n.isLt]
theorem bn_fill {C : Id → Bool} {i : Id} {J : Join} (hl : J.link = fun _ => true) {e : Sl} {a : Big}
    (h : match e with
      | .p k l u w => k = .inl () ∧ l ≠ .late ∧ ∃ j, C j = false ∧ j ≠ i ∧ ((u = i ∧ w = j) ∨ (u = j ∧ w = i))
      | .q k l u w => k = .inl () ∧ l ≠ .late ∧ ∃ j, C j = false ∧ j ≠ i ∧ ((u = i ∧ w = j) ∨ (u = j ∧ w = i))
      | .b j _ => j = i) (H : Has e ω a) : fill (view C ω i J).early e (blank e a) = a := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  cases e with
  | p k l u w =>
    obtain ⟨rfl, nl, j, b1, b2, b3⟩ := h
    refine Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl)
    simp only [fill, View.early, view, hl, if_neg nl, bn_mix _ _ b1 b2 b3]; exact H n
  | q k l u w =>
    obtain ⟨rfl, nl, j, b1, b2, b3⟩ := h
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl))
    simp only [fill, View.early, view, hl, if_neg nl, bn_mix _ _ b1 b2 b3]; exact H n
  | b j a =>
    subst h
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun y => ?_)))
    have := H y
    simp only [fill, View.early, view, dif_pos (And.intro a.isLt (And.intro y.1.isLt y.2.isLt))]
    rw [show ω.2.2 (j, ⟨a.val, a.isLt⟩, ⟨y.1.val, y.1.isLt⟩, ⟨y.2.val, y.2.isLt⟩) = a4 y from this]
    exact Fin.ext (Nat.mod_eq_of_lt (a4 y).isLt)
theorem bn_teach (w : View) : ∀ (l : List (GK K × Sl)) (z : RW K),
    (∀ e ∈ l, e.1 ∈ z.used ∧ ∃ a, look z.Γ e.1 = some a ∧ look σ.rest e.1 = some (blank e.2 a) ∧ fill w e.2 (blank e.2 a) = a) →
    Tri c No (.ret ()) (eachM (fun e : GK K × Sl => match look σ.rest e.1 with | some a => learn e.1 (fill w e.2 a) | none => .fail) l) x z
      fun _ y _ v => y = x ∧ v = { z with known := v.known } ∧ ∀ k, k ∈ v.known ↔ k ∈ z.known ∨ k ∈ l.map (·.1)
  | [], z, _ => Tri.ret ⟨rfl, rfl, fun k => by simp⟩
  | e :: l, z, h => by
    obtain ⟨a1, a, a2, a3, a4⟩ := h e List.mem_cons_self
    unfold eachM; rw [a3]; dsimp only; rw [a4]
    refine Tri.bindR (Tri.learnR a1 a2) fun _ v q => ?_
    subst q
    refine Tri.bindR (bn_teach w l _ fun d hd => h d (List.mem_cons_of_mem _ hd)) fun _ v ⟨q1, q2⟩ => Tri.ret ⟨rfl, by rw [q1], fun k => ?_⟩
    rw [q2]; simp only [List.mem_cons, List.map_cons]; grind

theorem bn_kix (I : Inv0 c cur s x σ z) (h : Two σ Q rid) (k : Q.hd.kind = .batch) {j : Id}
    (hj : j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places) (ne : j ≠ Q.i) : kix σ.alts x.1 Q j = .inl () := by
  unfold kix; rw [h.2]; refine if_neg fun q => ?_
  obtain ⟨P, _, ρ, b1, _, b2, b3⟩ := I.two_core h
  have nv : isVal (x.1.name (Q.pk j)) = false := by
    rw [b3] at hj ne ⊢
    exact ((I.says b1).cold j (List.mem_filter.2 ⟨(tw_mem_hon.1 hj).1, decide_eq_true ne⟩) (tw_mem_hon.1 hj).2).sec.1
  obtain ⟨Q', j', a1, _, a3, _⟩ := (I.alts.2.1 _ q).resolve_left (by simp [nv])
  obtain ⟨P', _, ρ', d1, _, d2, d3⟩ := I.two_core a1
  have e : Q'.hd = Q.hd := by rw [b3, d3]; exact (d1.same_rid I.sound b1 (d2.trans b2.symm)).1
  unfold keyPlaces at a3; rw [e, show (c.U.par Q.hd).kind = .batch from k] at a3; cases a3
theorem bn_hd (I : Inv0 c cur s x σ z) {Q' : RProc K} (h : Two σ Q rid) (h' : Two σ Q' rid) : Q'.hd = Q.hd ∧ Q'.name = Q.name := by
  obtain ⟨P, _, ρ, b1, _, b2, b3⟩ := I.two_core h
  obtain ⟨P', _, ρ', d1, _, d2, d3⟩ := I.two_core h'
  have := d1.same_rid I.sound b1 (d2.trans b2.symm)
  rw [b3, d3]; exact ⟨this.1, this.2.1⟩
theorem bn_rk (I : Inv0 c cur s x σ z) (h : Two σ Q rid) : Q.rk.map (·.1) = partners (c.U.par Q.hd) Q.i ∧
    Q.i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places := by
  obtain ⟨P, _, ρ, b1, _, b2, b3⟩ := I.two_core h
  have sy := I.says b1
  rw [b3]; exact ⟨sy.rk.1, tw_mem_hon.2 ⟨sy.static.place, sy.static.hon⟩⟩
theorem bn_plan_eq (I : Inv0 c cur s x σ z) {Q' : RProc K} (h : Two σ Q rid) (h' : Two σ Q' rid) (k : Q.hd.kind = .batch) (e : Q'.i = Q.i) :
    planS c.U σ.alts x.1 Q' rid = planS c.U σ.alts x.1 Q rid := by
  have hd := bn_hd I h h'; have rk := (bn_rk I h).1
  obtain ⟨P, _, ρ, b1, _, b2, b3⟩ := I.two_core h
  obtain ⟨P', _, ρ', d1, _, d2, d3⟩ := I.two_core h'
  have kn := (I.base.one_place b1 d1 (b2.trans d2.symm) (by rw [b3, d3] at e; exact e.symm)).2.2.2.2 (by rw [b3] at k; exact k)
  refine Kin.planS (P := Q) (Q := Q') ?_ hd.1 e (h'.2.trans h.2.symm) rk _ _
  rw [b3, d3]; exact ⟨kn.pk, kn.sv, kn.rk⟩

end E2E.AR
