import Gyre.Reshare.Proof.Apart
/-! # A newcomer takes its share in both games alike -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω ω₁ ω₂ : Coins p} {s s' s₁ : State p} {g N : ℕ} {π : Record p}

/-- The reply and the state after the move of a newcomer. -/
def received (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (j : Party p) (sid : Sid p) (V : View p)
    (J : Finset (Party p)) (v : Party p → List Fq) (s : State p) : List Fq × State p :=
  match sid.1.kind with
  | .reshare old new => if j ∉ p.C ∧ j ∈ new.members ∧ sid.1.Ok ∧ J ⊆ old.com.members ∧
        ∀ i ∈ J, i ∈ p.C ∨ (i, sid, .shares V []) ∈ s.said then
      (pick old.com J fun i => if i ∈ p.C then v i else slice (node Γ H E ω s sid i V).1.sent j).elim ([], s) fun x =>
        ([1], s.keep j (.moved old new sid.1.rows sid.2 V) x) else ([], s)
  | _ => ([], s)
theorem answer_receive {Q σ : Type} {R : Q → Type} (hook : Hook p Q R σ) (j sid V J v) (z : σ) :
    answer Γ H E hook ω (.receive j sid V J v) (s, z) =
      pure ((received Γ H E ω j sid V J v s).1, (received Γ H E ω j sid V J v s).2, z) := by
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind <;> simp only [answer, received]
  split
  · generalize pick _ _ _ = o
    cases o <;> rfl
  · rfl
theorem Extends.descends_back (h : Extends s s₁) {n : Name p} (hb : n.root.sid ∈ s.born) (hn : Descends g s₁ n) : Descends g s n := by
  obtain ⟨g', hg'⟩ := List.mem_iff_getElem?.1 hb
  have a := h.born_get hg'
  obtain ⟨l₁, e₁⟩ := List.getElem?_eq_some_iff.1 a
  obtain ⟨l₂, e₂⟩ := List.getElem?_eq_some_iff.1 hn.1
  have nd : s₁.born.Nodup := Engine.nodup_eraseDups _
  obtain rfl : g' = g := (nd.getElem_inj_iff).1 (e₁.trans e₂.symm)
  exact ⟨hg', hn.2⟩
/-- The polynomial in the old members' points whose value at 0 is a coefficient of the newcomer's share. -/
def giftPoly (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (old : Name p) (new : Committee p) (r : ℕ) (M : Members p)
    (D : Finset (Party p)) (h : Party p → Option (Header p)) (j : Party p) (k : Fin (5 * 256)) : Fq[X] :=
  keyPoly Γ H E ω old k + ∑ e ∈ range new.f, new.point j ^ (e + 1) • tapePoly ω (⟨.reshare old new, r⟩, M) D h (1280 * e + k)
/-- With f + 1 honest givers on polynomials, the rule asks only that the corrupt givers fit them. -/
theorem fitting_iff {t : State p} {old : Name p} {sid : Sid p} {j V J v} (ok : old.com.Ok) (hJ : J ⊆ old.com.members)
    (many : old.com.f + 1 ≤ #(J \ p.C)) (Q : Fin (5 * 256) → Fq[X]) (deg : ∀ k, (Q k).natDegree ≤ old.com.f)
    (hQ : ∀ i ∈ J \ p.C, ∀ k, (slice (node Γ H E ω t sid i V).1.sent j).getD k.val 0 = (Q k).eval (old.com.point i)) :
    ((∃ P, Fitting Γ H E ω t sid old j V J v P) ↔ ∀ k, ∀ i ∈ J, i ∈ p.C → (Q k).eval (old.com.point i) = (v i).getD k.val 0) ∧
    ∀ P, Fitting Γ H E ω t sid old j V J v P → ∀ k, P k 0 = (Q k).eval 0 := by
  have one : ∀ P, Fitting Γ H E ω t sid old j V J v P → ∀ k, (P k).poly = Q k := fun P hP k =>
    poly_ext ok (sdiff_subset.trans hJ) many (n_degree (hP k).1) (deg k) fun i hi => by
      rw [n_eval, (hP k).2 i (mem_sdiff.1 hi).1, if_neg (mem_sdiff.1 hi).2, hQ i hi]
  refine ⟨⟨fun ⟨P, hP⟩ k i hi hC => ?_, fun h => ⟨fun k e => (Q k).coeff e.val, fun k => ?_⟩⟩,
    fun P hP k => by rw [← one P hP, Engine.Poly.eval_zero_poly]⟩
  · rw [← one P hP, n_eval, (hP k).2 i hi, if_pos hC]
  · have at' : ∀ i, old.com.at (fun e => (Q k).coeff e.val) i = (Q k).eval (old.com.point i) := fun i => by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((deg k).trans ok.2.2.2.1)), Committee.at, Finset.sum_range]
    refine ⟨funext fun e => ?_, fun i hi => ?_⟩
    · unfold Committee.cut
      split
      · rfl
      · exact (coeff_eq_zero_of_natDegree_lt (by have := deg k; omega)).symm
    · rw [at']
      split
      · exact h k i hi ‹_›
      · exact (hQ i (mem_sdiff.2 ⟨hi, ‹_›⟩) k).symm
theorem Basic.gift_at (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) (ω' : Coins p) (t : State p) {old new r M D h i}
    (fit : Name.Fit old) (hi : (i, (⟨.reshare old new, r⟩, M), .shares [.dealt D h, .echoed, .echoed] []) ∈ s.said)
    (hs : t.stored i old = some fun k => (keyPoly Γ H E ω' old k).eval (old.com.point i)) (j k) :
    (giftPoly Γ H E ω' old new r M D h j k).natDegree ≤ old.com.f ∧
    (slice (node Γ H E ω' t (⟨.reshare old new, r⟩, M) i [.dealt D h, .echoed, .echoed]).1.sent j).getD k.val 0 =
      (giftPoly Γ H E ω' old new r M D h j k).eval (old.com.point i) := by
  obtain ⟨x, D', h', hx, hV, e, hn, -⟩ := B.giver hi
  cases e
  obtain ⟨u, hu⟩ := B.holds' hx (n := old) rfl
  have e := (B.onPoly' G hL ω' t (sid := (⟨.reshare old new, r⟩, M)) fit hx (V := [.dealt D h, .echoed, .echoed])
    (fun n hn' => by cases hn'; exact hs) (by simp) (head_of_prefix hV (by simp))).1
  have e' : sharing Γ H E ω' (⟨.reshare old new, r⟩, M) [.dealt D h, .echoed, .echoed] = _ := tell_run _ _ old hn
  refine ⟨(natDegree_add_le _ _).trans (max_le ((B.key_spec G hL (stored_mem hu) fit).1 ω' k)
    (natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_smul_le _ _).trans ?_)), ?_⟩
  · obtain ⟨W, hW⟩ := hV
    exact (tapePoly_at ω' (B.passed hL (sid := (⟨.reshare old new, r⟩, M)) fit.com hx hW.symm) _).1
  · rw [e, e']
    exact slice_gift new _ _ _ j k
theorem Beside.keep {z} (h : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z) (j n) {v v' : Vec 5 Fq}
    (hv : v' = if Descends g s n then fun i => (keyPoly Γ H E ω₂ n i).eval (n.com.point j) else v) :
    Beside (Γ := Γ) H E g ω₁ ω₂ (s.keep j n v) (s'.keep j n v') z := by
  refine ⟨?_, h.count, h.cache, fun m hm => ?_⟩
  · rw [h.state, hv]
    simp only [State.keep, List.map_append, List.map_cons, List.map_nil]
    rfl
  · obtain ⟨name, a, ⟨i, b⟩, c⟩ := h.log m hm
    exact ⟨name, a, ⟨i, (extends_keep s j n v).isSome b⟩, c⟩
theorem Beside.stored {z} (h : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z) (j n) : s'.stored j n = (s.stored j n).map fun v =>
    if Descends g s n then fun i => (keyPoly Γ H E ω₂ n i).eval (n.com.point j) else v := by
  rw [h.state]
  exact stored_map s (fun j n v => if Descends g s n then fun i => (keyPoly Γ H E ω₂ n i).eval (n.com.point j) else v) j n

/-- The two games agree on whether a set of 2 f + 1 or more valid givers fits, and the shares that it gives stand beside each other. -/
theorem fitting_alike (G : Γ.Good) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
    (hh : Hopeful Γ H E g N π ω₁ s) {z} (hb : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z) {old new r M V} {J : Finset (Party p)} (j v)
    (ok : Task.Ok ⟨.reshare old new, r⟩) (hJ : J ⊆ old.com.members) (hc : 2 * old.com.f + 1 ≤ #J)
    (hv : ∀ i ∈ J, i ∈ p.C ∨ (i, (⟨.reshare old new, r⟩, M), Statement.shares V []) ∈ s.said) :
    ((∃ P, Fitting Γ H E ω₁ s (⟨.reshare old new, r⟩, M) old j V J v P) ↔
      ∃ P, Fitting Γ H E ω₂ s' (⟨.reshare old new, r⟩, M) old j V J v P) ∧
    ((∃ P, Fitting Γ H E ω₂ s' (⟨.reshare old new, r⟩, M) old j V J v P) →
      (fun k => epsilon (Fitting Γ H E ω₂ s' (⟨.reshare old new, r⟩, M) old j V J v) k 0) =
        if Descends g s (.moved old new r M V) then fun i => (keyPoly Γ H E ω₂ (.moved old new r M V) i).eval (new.point j)
        else fun k => epsilon (Fitting Γ H E ω₁ s (⟨.reshare old new, r⟩, M) old j V J v) k 0) := by
  obtain ⟨s₁, F⟩ := hh.final G
  have B := hh.basic G
  have hL := hh.not_lucky
  have gave : ∀ i ∈ J \ p.C, (i, (⟨.reshare old new, r⟩, M), Statement.shares V []) ∈ s.said := fun i hi =>
    (hv i (mem_sdiff.1 hi).1).resolve_left (mem_sdiff.1 hi).2
  by_cases on : Descends g s old
  · have many := honest_many on.2.com (J := J) (fun i hi _ => hJ hi) hc
    obtain ⟨i₀, hi₀⟩ : (J \ p.C).Nonempty := card_pos.1 (by omega)
    obtain ⟨x₀, D, h, hx₀, hV₀, rfl, -, hf⟩ := B.giver (gave i₀ hi₀)
    have hf₁ := F.ext.first.subset hf
    have on₁ : OnLine g s₁ (⟨.reshare old new, r⟩, M) := ⟨old, rfl, F.ext.descends on⟩
    obtain ⟨b, hbm, eb⟩ := F.first_in_record hf₁ (.inr on₁)
    have newFit : new.Fit := (F.formed.fit b hbm).2.2 old new (by rw [eb])
    have holds : ∀ i ∈ J \ p.C, ∃ u, s.stored i old = some u := fun i hi =>
      let ⟨_, _, _, hx, _⟩ := B.giver (gave i hi); B.holds' hx (n := old) rfl
    have g₁ := fun i (hi : i ∈ J \ p.C) => B.gift_at G hL ω₁ s on.2 (gave i hi) (by
      obtain ⟨u, hu⟩ := holds i hi
      rw [hu, (B.key_spec G hL (stored_mem hu) on.2).2.1]) j
    have g₂ := fun i (hi : i ∈ J \ p.C) => B.gift_at G hL ω₂ s' on.2 (gave i hi) (by
      obtain ⟨u, hu⟩ := holds i hi
      rw [hb.stored, hu, Option.map_some, if_pos on]) j
    obtain ⟨f₁, -⟩ := fitting_iff (v := v) ok.1 hJ many _ (fun k => (g₁ i₀ hi₀ k).1) fun i hi k => (g₁ i hi k).2
    obtain ⟨f₂, v₂⟩ := fitting_iff (v := v) ok.1 hJ many _ (fun k => (g₂ i₀ hi₀ k).1) fun i hi k => (g₂ i hi k).2
    have same : ∀ k, ∀ i ∈ J, i ∈ p.C → (giftPoly Γ H E ω₁ old new r M D h j k).eval (old.com.point i) =
        (giftPoly Γ H E ω₂ old new r M D h j k).eval (old.com.point i) := by
      intro k i hi hC
      have pad : i ∈ old.com.padded := (Committee.padded_spec ok.1 on.2.com).1 (mem_inter.2 ⟨hC, hJ hi⟩)
      obtain ⟨u, hu⟩ := holds i₀ hi₀
      obtain ⟨b', hb', e', pre⟩ := F.name_in_record G (stored_mem (F.ext.stored hu)) (F.ext.descends on)
      have ek := L.keys b' hb' old e'.symm (head_of_prefix pre (F.batch G hb').2.2.2.1.ne_nil).symm k i pad
      have pre' : b.view <+: [.dealt D h, .echoed, .echoed] := by
        rw [(F.batch G hbm).1, eb]
        exact (F.basic.used_view G F.luck on₁.fit hf₁).choose_spec.choose_spec.2.1
      obtain ⟨D', h', W, ev, -, -, -, -, c₁, c₂⟩ := F.formed.head b hbm
      rw [ev] at pre'
      obtain ⟨e, -⟩ := List.cons_prefix_cons.1 pre'
      cases e
      have et : ∀ y, (tapePoly ω₁ (⟨.reshare old new, r⟩, M) D h y).eval (old.com.point i) =
          (tapePoly ω₂ (⟨.reshare old new, r⟩, M) D h y).eval (old.com.point i) := by
        refine tapePoly_at_eq (sid := (⟨.reshare old new, r⟩, M)) fun a ha hn t => ?_
        have hC' : a ∉ p.C := fun hC' => by
          obtain ⟨k, hk, hp⟩ := c₂ a ha hC'
          rw [show h a = some k from hk, Option.bind_some] at hn
          rw [hn] at hp; cases hp
        obtain ⟨-, m, hm, -⟩ := c₁ a ha hC'
        have := L.padded b hbm a m ⟨D, h, W, ev, ha, hC', hm⟩ t i (by rw [eb]; exact pad)
        rw [eb] at this hm
        simp only [show M a = some m from hm, Option.getD_some]
        exact this
      simp only [giftPoly, eval_add, eval_finsetSum, eval_smul, ek, et]
    refine ⟨?_, fun hP => ?_⟩
    · rw [f₁, f₂]
      exact forall_congr' fun k => forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hC => by rw [same k i hi hC]
    · rw [if_pos ⟨on.1, on.2, newFit⟩]
      funext k
      rw [v₂ _ (epsilon_spec hP), eval_moved]; rfl
  · have e : Fitting Γ H E ω₂ s' (⟨.reshare old new, r⟩, M) old j V J v = Fitting Γ H E ω₁ s (⟨.reshare old new, r⟩, M) old j V J v := by
      have nodes : ∀ i ∈ J, i ∉ p.C → node Γ H E ω₂ s' (⟨.reshare old new, r⟩, M) i V = node Γ H E ω₁ s (⟨.reshare old new, r⟩, M) i V := by
        intro i hi hC
        obtain ⟨x, D, h, hx, hV, rfl, -⟩ := B.giver (gave i (mem_sdiff.2 ⟨hi, hC⟩))
        obtain ⟨u, hu⟩ := B.holds' hx (n := old) rfl
        obtain ⟨x', hx', gr⟩ := F.ext.member hx
        refine (F.node_apart G L (fun b hbm eb => ?_) hx' (by simp) (head_of_prefix (hV.trans gr.2.2.2.1) (by simp)) s s' i).1
          fun n hn => ?_
        · rcases F.batch_cases hbm with c | ⟨n, hn, c⟩
          · obtain ⟨⟨_, c⟩, -⟩ := mem_born.1 (List.mem_of_getElem? c)
            rw [eb] at c; cases c
          · rw [eb] at hn
            cases hn
            exact on (F.ext.descends_back (B.key_spec G hL (stored_mem hu) c.2).2.2.1 c)
        · cases hn
          rw [hb.stored, hu, Option.map_some, if_neg on]
      funext P
      refine propext (forall_congr' fun k => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_)
      by_cases hC : i ∈ p.C
      · rw [if_pos hC, if_pos hC]
      · rw [nodes i hi hC]
    rw [e]
    exact ⟨Iff.rfl, fun _ => (if_neg fun c => on ⟨c.1, c.2.1⟩).symm⟩

/-- Both games take the same set of givers, so they reply alike. -/
theorem beside_received (G : Γ.Good) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
    (hh : Hopeful Γ H E g N π ω₁ s) {z} (hb : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z) (j sid V J v) :
    (received Γ H E ω₁ j sid V J v s).1 = (received Γ H E ω₂ j sid V J v s').1 ∧
    Beside (Γ := Γ) H E g ω₁ ω₂ (received Γ H E ω₁ j sid V J v s).2 (received Γ H E ω₂ j sid V J v s').2 z := by
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  rcases kind with _ | _ | ⟨old, new⟩
  · exact ⟨rfl, hb⟩
  · exact ⟨rfl, hb⟩
  have said : s'.said = s.said := by rw [hb.state]
  simp only [received, said]
  split
  swap
  · exact ⟨rfl, hb⟩
  obtain ⟨-, -, ok, hJ, hv⟩ := ‹_ ∧ _›
  have both := fun J' (a : J' ⊆ J) b => fitting_alike G L hh hb (M := M) (V := V) j v ok (a.trans hJ) b fun i hi => hv i (a hi)
  have same : chosen old.com J (fun i => if i ∈ p.C then v i else slice (node Γ H E ω₁ s (⟨.reshare old new, r⟩, M) i V).1.sent j) =
      chosen old.com J fun i => if i ∈ p.C then v i else slice (node Γ H E ω₂ s' (⟨.reshare old new, r⟩, M) i V).1.sent j :=
    chosen_congr fun J' a b => (both J' a b).1
  rw [pick_eq, pick_eq, same]
  generalize e : chosen _ _ _ = o
  rcases o with _ | J'
  · simp only [Option.map_none, Option.elim_none]
    exact ⟨trivial, hb⟩
  · obtain ⟨a, b, -, c⟩ := chosen_some e
    simp only [Option.map_some, Option.elim_some]
    exact ⟨trivial, hb.keep j _ ((both J' a b).2 c)⟩

theorem stepReceive : StepReceive := by
  intro p Γ G H E g N π ω₁ ω₂ k δ L mv hk s s' z hh hb
  cases mv <;> first | cases hk | skip
  rename_i j sid V J v
  unfold hostReal hostMiddle hostPlain
  rw [answer_receive, answer_receive]
  exact .ret fun _ => beside_received G L hh hb j sid V J v
end Gyre.Reshare
