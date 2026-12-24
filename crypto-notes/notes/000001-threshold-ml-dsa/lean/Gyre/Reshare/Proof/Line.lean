import Gyre.Reshare.Proof.OnPoly
/-! # A fit name that an honest party stored is genuine -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

theorem honest_many {c : Committee p} (fit : c.Fit) {J : Finset (Party p)} (hJ : ∀ i ∈ J, i ∈ p.C → i ∈ c.members)
    (h : 2 * c.f + 1 ≤ #J) : c.f + 1 ≤ #(J \ p.C) := by
  have a := card_sdiff_add_card_inter J p.C
  have b : #(J ∩ p.C) ≤ #(p.C ∩ c.members) :=
    card_le_card fun i hi => mem_inter.2 ⟨(mem_inter.1 hi).2, hJ i (mem_inter.1 hi).1 (mem_inter.1 hi).2⟩
  have := fit
  unfold Committee.Fit at this
  omega
theorem poly_ext {c : Committee p} (ok : c.Ok) {K : Finset (Party p)} (hK : K ⊆ c.members) (hc : c.f + 1 ≤ #K) {P Q : Fq[X]}
    (hP : P.natDegree ≤ c.f) (hQ : Q.natDegree ≤ c.f) (h : ∀ i ∈ K, P.eval (c.point i) = Q.eval (c.point i)) : P = Q := by
  refine sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (K.image c.point) (fun y hy => ?_) ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    rw [eval_sub, h i hi, sub_self]
  · rw [card_image_of_injOn (ok.2.2.2.2.1.mono hK)]
    have := (natDegree_sub_le P Q).trans (max_le hP hQ)
    omega
theorem flatMap_piece {β γ : Type} (f : β → List γ) (L : ℕ) (hf : ∀ b, (f b).length = L) (l : List β) (j : ℕ) (h : j < l.length) :
    ((l.flatMap f).drop (L * j)).take L = f l[j] := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    cases j with
    | zero => simpa using List.take_left' (hf a)
    | succ j =>
      rw [List.flatMap_cons, show L * (j + 1) = (f a).length + L * j by rw [hf]; ring, List.drop_length_add_append]
      exact ih j (by simpa using h)
theorem slice_gift (new : Committee p) (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (x : Fq) (j : Party p) (k : Fin (5 * 256)) :
    (slice (((List.finRange p.N).flatMap (gift new s1 τ)).map (eval x)) j).getD k 0 =
      (s1 k + ∑ e ∈ range new.f, new.point j ^ (e + 1) • τ (1280 * e + k)).eval x := by
  rw [List.map_flatMap, slice, flatMap_piece _ 1280 (fun b => by rw [List.length_map, gift, List.length_ofFn]) _ _ (by simp),
    gift, List.map_ofFn, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]
  simp
theorem reshare_tell {S : Type} [CommRing S] [Algebra Fq S] {n : ℕ} {s1 : Vec 5 S} {τ : ℕ → S} {old : Name p} {new} {W : View p}
    (h : ((program Γ H E n s1 τ (.reshare old new)).run W).1.front.1 ∈ ({3, 4} : Set ℕ)) : W = [.echoed, .echoed] ∧ 1280 * new.f ≤ n := by
  simp only [program] at h
  split at h
  · refine ⟨?_, ‹_›⟩
    match W with
    | [] => simp [Plan.run_nil, Plan.front] at h
    | [e] => cases e <;> simp [Plan.run, Plan.after, Plan.front] at h
    | [e, e'] => cases e <;> cases e' <;> first | rfl | simp [Plan.run, Plan.after, Plan.front] at h
    | e :: e' :: e'' :: W =>
      have : ((Plan.echo (.lock (.echo (.tell ((List.finRange p.N).flatMap (gift new s1 τ)) .stop))) : Plan S).run [e, e', e'']).1 = .stop := by
        cases e <;> cases e' <;> cases e'' <;> rfl
      rw [show e :: e' :: e'' :: W = [e, e', e''] ++ W from rfl, Plan.run_append, this, Plan.stop_run] at h
      simp [Plan.front] at h
  · rw [Plan.stop_run] at h; simp [Plan.front] at h
theorem tell_run {S : Type} [CommRing S] [Algebra Fq S] {n : ℕ} (s1 : Vec 5 S) (τ : ℕ → S) (old : Name p) {new : Committee p}
    (h : 1280 * new.f ≤ n) : (program Γ H E n s1 τ (.reshare old new)).run ([.echoed, .echoed] : View p) =
      (.tell ((List.finRange p.N).flatMap (gift new s1 τ)) .stop, true) := by
  simp only [program, if_pos h]; rfl
theorem degree_moved (ω : Coins p) (old : Name p) (c r M V i) : (keyPoly Γ H E ω (.moved old c r M V) i).natDegree ≤ c.f := by
  rcases V with _ | ⟨e, V⟩
  · simp [keyPoly]
  cases e <;> try simp only [keyPoly, Pi.zero_apply, natDegree_zero, Nat.zero_le]
  exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_monomial_le _).trans (mem_range.1 hk)))
theorem zero_moved (ω : Coins p) (old : Name p) (c r M D h V i) :
    (keyPoly Γ H E ω (.moved old c r M (.dealt D h :: V)) i).eval 0 = (keyPoly Γ H E ω old i).eval 0 := by
  simp [keyPoly, eval_finsetSum]
theorem eval_moved (ω : Coins p) (old : Name p) (c r M D h V i) (j : Party p) :
    (keyPoly Γ H E ω (.moved old c r M (.dealt D h :: V)) i).eval (c.point j) = (keyPoly Γ H E ω old i +
      ∑ e ∈ range c.f, c.point j ^ (e + 1) • tapePoly ω (⟨.reshare old c, r⟩, M) D h (1280 * e + i)).eval 0 := by
  simp only [keyPoly, eval_add, eval_C, eval_finsetSum, eval_monomial, eval_smul, smul_eq_mul, tapeClear]
  exact congrArg _ (sum_congr rfl fun e _ => mul_comm _ _)

variable (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
include G B hL
theorem Basic.born_spec {j c r M V rho t v} (hd : (j, .born c r M V rho t, v) ∈ s.disk) (fit : c.Fit) (ω' : Coins p) :
    (∀ i, (keyPoly Γ H E ω' (.born c r M V rho t) i).natDegree ≤ c.f) ∧
      (sharing Γ H E ω' (⟨.keygen c, r⟩, M) V).1 = .store rho t (keyPoly Γ H E ω' (.born c r M V rho t)) ∧
      (ω' = ω → v = fun i => (keyPoly Γ H E ω' (.born c r M V rho t) i).eval (c.point j)) := by
  obtain ⟨-, x, hx, hv, hn⟩ := B.stored j _ v hd
  have hne : x.view ≠ [] := by
    intro h; rw [← hv, h] at hn; cases hn
  obtain ⟨D, h, W, e₁, -⟩ := B.tested _ j x hx hne
  have hj := B.passed hL (sid := (Name.born c r M V rho t).sid) fit hx e₁
  rw [hv] at e₁
  subst e₁
  have c₁ := node_eq (H := H) (E := E) G ω s _ hj 0 (by simp) (by funext; simp [Task.name, Name.sid]) W
  have c₂ := node_eq (H := H) (E := E) G ω' s _ hj 0 (by simp) (by funext; simp [Task.name, Name.sid]) W
  have e₂ := (congrArg Prod.fst (bare_run (H := H) (E := E) G (⟨.keygen c, r⟩, M) D 0 (tapePoly ω (⟨.keygen c, r⟩, M) D h) W)).symm.trans
    (congrArg Prod.fst (bare_run (H := H) (E := E) G (⟨.keygen c, r⟩, M) D 0 (tapePoly ω' (⟨.keygen c, r⟩, M) D h) W))
  rw [c₁.1] at hn
  have low := c₂.2
  simp only [keyPoly, sharing, Task.name, Option.elim]
  simp only [Name.sid] at hn low
  dsimp only at e₂
  generalize hc : ((program Γ H E (size (⟨.keygen c, r⟩, M) D) 0 (tapePoly ω (⟨.keygen c, r⟩, M) D h) (.keygen c)).run W).1 = a at hn e₂
  generalize hc' : ((program Γ H E (size (⟨.keygen c, r⟩, M) D) 0 (tapePoly ω' (⟨.keygen c, r⟩, M) D h) (.keygen c)).run W).1 = a'
    at low e₂
  cases a <;> simp only [Plan.map, reduceCtorEq] at hn
  cases a' <;> simp only [Plan.map, reduceCtorEq] at e₂
  injection hn with a₁ a₂ a₃
  injection e₂ with b₁ b₂ b₃
  refine ⟨low, by rw [← b₁, ← b₂, a₁, a₂], ?_⟩
  rintro rfl
  rw [hc] at hc'
  injection hc' with _ _ d₃
  rw [← a₃, d₃]; rfl
theorem Basic.onPoly_of (ω' : Coins p) (s' : State p) {sid : Sid p} (fit : sid.1.com.Fit) {j x} (hx : s.member sid j = some x)
    (hs : ∀ n ∈ sid.1.name, (∀ i, (keyPoly Γ H E ω' n i).natDegree ≤ n.com.f) ∧
      s'.stored j n = some fun i => (keyPoly Γ H E ω' n i).eval (n.com.point j))
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω' s' sid j V = ((sharing Γ H E ω' sid V).1.map (eval (sid.1.com.point j)), (sharing Γ H E ω' sid V).2) ∧
    (sharing Γ H E ω' sid V).1.Low sid.1.com.f := by
  have hne : x.view ≠ [] := by
    intro h; rw [h] at hV; cases V <;> simp_all
  obtain ⟨D, h, W, e₁, -⟩ := B.tested sid j x hx hne
  obtain ⟨U, rfl⟩ := head_eq e₁ h₀ hV
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind with
  | keygen c => exact node_eq G ω' s' _ (B.passed hL fit hx e₁) 0 (by simp) (by funext; simp [Task.name]) U
  | sign name w b =>
    obtain ⟨a₁, a₂⟩ := hs name rfl
    exact node_eq G ω' s' _ (B.passed hL fit hx e₁) (keyPoly Γ H E ω' name) a₁ (by simp only [Task.name, Option.bind_some, a₂]; rfl) U
  | reshare name c =>
    obtain ⟨a₁, a₂⟩ := hs name rfl
    exact node_eq G ω' s' _ (B.passed hL fit hx e₁) (keyPoly Γ H E ω' name) a₁ (by simp only [Task.name, Option.bind_some, a₂]; rfl) U
omit G hL in
theorem Basic.holds' {sid : Sid p} {j x} (hx : s.member sid j = some x) {n} (hn : n ∈ sid.1.name) : ∃ v, s.stored j n = some v := by
  obtain ⟨m, -, hm, hj, ht, -⟩ := member_spec hx
  rw [← hj]
  exact Option.isSome_iff_exists.1 (B.holds x (List.mem_of_getElem? hm) n (ht ▸ hn))
omit G hL in
/-- An honest member that sent the shares of a resharing stands at its last node. -/
theorem Basic.giver {old new r M V i} (h : (i, (⟨.reshare old new, r⟩, M), .shares V []) ∈ s.said) :
    ∃ x D hd, s.member (⟨.reshare old new, r⟩, M) i = some x ∧ V <+: x.view ∧ V = [.dealt D hd, .echoed, .echoed] ∧
      1280 * new.f ≤ size (⟨.reshare old new, r⟩, M) D ∧ ((⟨.reshare old new, r⟩, M), V, 0) ∈ s.first := by
  obtain ⟨x, hx, hV, hk, -⟩ := B.said i _ _ h
  obtain ⟨D, hd, W, rfl⟩ := ne_nil_of_kind (V := V) (by intro e; rw [e] at hk; simp at hk)
  obtain ⟨rfl, hn⟩ := reshare_tell hk
  have e : skeleton Γ H E (⟨.reshare old new, r⟩, M) [.dealt D hd, .echoed, .echoed] = _ := tell_run 0 0 old hn
  obtain ⟨k, hf⟩ := B.released i _ _ _ h (by rw [e])
  have := (B.first.2 _ _ k hf).2.1
  rw [e] at this
  subst this
  exact ⟨x, D, hd, hx, hV, rfl, hn, hf⟩
/-- The induction along the line of a name. -/
theorem Basic.key_spec {j name v} (hd : (j, name, v) ∈ s.disk) (fit : name.Fit) :
    (∀ ω' i, (keyPoly Γ H E ω' name i).natDegree ≤ name.com.f) ∧
      (v = fun i => (keyPoly Γ H E ω name i).eval (name.com.point j)) ∧
      name.root.sid ∈ s.born ∧ (∃ i, (s.stored i name.root).isSome) ∧
      ∀ old c r M V, name = .moved old c r M V → ∃ i x D hd, s.member name.sid i = some x ∧ V <+: x.view ∧
        V = [.dealt D hd, .echoed, .echoed] ∧ (name.sid, V, 0) ∈ s.first ∧ (s.stored i old).isSome := by
  induction name generalizing j v with
  | born c r M V rho t =>
    exact ⟨fun ω' => (B.born_spec G hL hd fit ω').1, (B.born_spec G hL hd fit ω).2.2 rfl, (B.stored j _ v hd).1, ⟨j, mem_stored hd⟩,
      fun _ _ _ _ _ h => by cases h⟩
  | moved old c r M V ih =>
    obtain ⟨-, -, ok, J, P, hJ, hc, hv, hcut, hfit, rfl⟩ := B.stored j _ v hd
    have many := honest_many fit.1.com (J := J) (fun i hi _ => hJ hi) hc
    have each : ∀ i ∈ J \ p.C, ∃ x D hd, s.member (⟨.reshare old c, r⟩, M) i = some x ∧ V <+: x.view ∧
        V = [.dealt D hd, .echoed, .echoed] ∧ 1280 * c.f ≤ size (⟨.reshare old c, r⟩, M) D ∧
        ((⟨.reshare old c, r⟩, M), V, 0) ∈ s.first := fun i hi =>
      B.giver ((hv i (mem_sdiff.1 hi).1).resolve_left (mem_sdiff.1 hi).2)
    obtain ⟨i₀, hi₀⟩ : (J \ p.C).Nonempty := card_pos.1 (by omega)
    obtain ⟨x₀, D, h, hx₀, hV₀, rfl, hn, hf⟩ := each i₀ hi₀
    obtain ⟨v₀, hv₀⟩ := B.holds' hx₀ (n := old) rfl
    obtain ⟨deg, -, r₁, r₂, -⟩ := ih (stored_mem hv₀) fit.1
    refine ⟨fun ω' => degree_moved ω' old c r M _, funext fun k => ?_, r₁, r₂, ?_⟩
    · refine Eq.trans ?_ (eval_moved ω old c r M D h _ k j).symm
      rw [← Engine.Poly.eval_zero_poly (P k)]
      refine congrArg (eval 0) (poly_ext ok.1 (sdiff_subset.trans hJ) many (n_degree (hcut k)) ?_ fun i hi => ?_)
      · exact (natDegree_add_le _ _).trans (max_le (deg ω k) (natDegree_sum_le_of_forall_le _ _ fun e _ =>
          (natDegree_smul_le _ _).trans (by
            obtain ⟨W, hW⟩ := hV₀
            exact (tapePoly_at ω (B.passed hL (sid := (⟨.reshare old c, r⟩, M)) fit.1.com hx₀ hW.symm) _).1)))
      · obtain ⟨x, D', h', hx, hV, -⟩ := each i hi
        obtain ⟨u, hu⟩ := B.holds' hx (n := old) rfl
        have e := (B.onPoly_of G hL ω s (sid := (⟨.reshare old c, r⟩, M)) fit.1.com hx (V := [.dealt D h, .echoed, .echoed]) (fun n hn' => by
          cases hn'
          exact ⟨deg ω, by rw [hu, (ih (stored_mem hu) fit.1).2.1]⟩) (by simp) (head_of_prefix hV (by simp))).1
        have e' : sharing Γ H E ω (⟨.reshare old c, r⟩, M) [.dealt D h, .echoed, .echoed] = _ := tell_run _ _ old hn
        rw [n_eval]
        refine (hfit k i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2).trans ?_
        show (slice (node Γ H E ω s (⟨.reshare old c, r⟩, M) i _).1.sent j).getD k 0 = _
        rw [e, e']
        exact slice_gift c _ _ _ j k
    · intro _ _ _ _ _ e
      cases e
      exact ⟨i₀, x₀, D, h, hx₀, hV₀, rfl, hf, by simp [hv₀]⟩
omit G B hL in
theorem Task.Fit.name {x : Task p} (h : x.Fit) {n} (hn : n ∈ x.name) : n.Fit ∧ n.com = x.com := by
  obtain ⟨kind, r⟩ := x
  cases kind <;> cases hn <;> exact ⟨h, rfl⟩
/-- For any coins, and any state whose share for the member's task is the point of the key's polynomials on them. -/
theorem Basic.onPoly' (ω' : Coins p) (s' : State p) {sid : Sid p} (fit : sid.1.Fit) {j x} (hx : s.member sid j = some x)
    (hs : ∀ n ∈ sid.1.name, s'.stored j n = some fun i => (keyPoly Γ H E ω' n i).eval (n.com.point j))
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω' s' sid j V = ((sharing Γ H E ω' sid V).1.map (eval (sid.1.com.point j)), (sharing Γ H E ω' sid V).2) ∧
    (sharing Γ H E ω' sid V).1.Low sid.1.com.f :=
  B.onPoly_of G hL ω' s' fit.com hx (fun n hn =>
    let ⟨_, hv⟩ := B.holds' hx hn
    ⟨(B.key_spec G hL (stored_mem hv) (fit.name hn).1).1 ω', hs n hn⟩) h₀ hV
theorem Basic.onPoly {sid : Sid p} (fit : sid.1.Fit) {j x} (hx : s.member sid j = some x) {V : View p} (h₀ : V ≠ [])
    (hV : V.head? = x.view.head?) :
    node Γ H E ω s sid j V = ((sharing Γ H E ω sid V).1.map (eval (sid.1.com.point j)), (sharing Γ H E ω sid V).2) ∧
    (sharing Γ H E ω sid V).1.Low sid.1.com.f :=
  B.onPoly' G hL ω s fit hx (fun n hn => by
    obtain ⟨v, hv⟩ := B.holds' hx hn
    rw [hv, (B.key_spec G hL (stored_mem hv) (fit.name hn).1).2.1]) h₀ hV
end Gyre.Reshare
