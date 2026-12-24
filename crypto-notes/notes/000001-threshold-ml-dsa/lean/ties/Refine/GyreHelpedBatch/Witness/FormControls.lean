import Refine.GyreHelpedBatch.Witness.FormReach
/-! # Two controls on the test of form

The twin that passes is `named_met`. The proofs take one holder and two honest helpers, under oracles made for the run, on which each MAC is zero. -/
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)
open KeyJoin

/-- The premise of `FormsTrue` on points: helper `a` holds `F a` at each step between the batches. -/
def Holding (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256) {c : Committee} (u : Crew c) (l : Fin c.M → List Bytes) (F : Fin c.M → Key.Forms Fq c.N c.M 284 11) : Prop :=
  ∀ a m, m <+: l a → (u.after O K raw a m).phase = .middle → (u.after O K raw a m).forms O (u.member a) a = F a
/-- Some key value is not well formed. -/
def IllFormed {c : Committee} (F : Fin c.M → Key.Forms Fq c.N c.M 284 11) : Prop :=
  ∃ n < c.N * 284 * 11, ¬ Key.Formed c.h [c.l] univ (formsAt F n)
/-- **A dealing that is not well formed is refused,** in one case for a degree and in one for the lanes. At each coin but zero, with true MACs
and no clash, each helper sends its list `L a` of the test of form, gets all these lists as they were sent, and refuses. -/
def FormRefused : Prop := ∀ e ∈ [Abort.Fit, .Check], ∃ (c : Committee) (F : Fin c.M → Key.Forms Fq c.N c.M 284 11), IllFormed F ∧ ∀ δ ≠ 0,
  ∃ O K raw, ∃ (u : Crew c) (p m₁ : Fin c.M → List Bytes) (x b : Bytes) (L : Fin c.M → List Fq), let l a := p a ++ [x, b]
    Holding O K raw u l F ∧ Apart O K raw u ∅ l m₁ ∧ TrueMacs O K raw u ∅ l ∧ readLists c.M 32 b = some L ∧
    ∀ a, let y := u.after O K raw a (p a ++ [x])
      ((u.after O K raw a (p a)).round O K (u.member a) x).1 = .ok (19 :: wire (L a)) ∧ y.phase = .middle ∧ .coin δ ∈ y.view ∧
      (y.round O K (u.member a) b).1 = .error e
/-- **True MACs are needed.** For each set of bad coins within the count, a run meets the other premises of `FormsTrue` on points that are
not well formed, and each helper stands between the batches, where it holds its points. In the proof one helper gets copies of its own lists
in the name of the other, who has sent its true list of the test of form and no list of `ρ`. -/
def MacsNeeded : Prop := ∃ (c : Committee) (F : Fin c.M → Key.Forms Fq c.N c.M 284 11), IllFormed F ∧ ∀ bad : Finset (Ext Fq),
  #bad ≤ c.N * 284 * 11 → ∃ O K raw, ∃ (u : Crew c) (l m₁ : Fin c.M → List Bytes), let y a := u.after O K raw a (l a)
    Holding O K raw u l F ∧ Apart O K raw u ∅ l m₁ ∧ (∀ a, (y a).phase = .middle) ∧
    ∃ j, (y j).Waits O (u.member j) j 1 ∧ ∀ δ, .coin δ ∈ (y j).view → δ ∉ bad

theorem three_cases {γ : Type} {U : List γ} {e a b c : γ} (h : U ++ [e] <+: [a, b, c]) : U = [] ∧ e = a ∨ U = [a] ∧ e = b ∨ U = [a, b] ∧ e = c := by
  rcases U with _ | ⟨_, _ | ⟨_, _ | ⟨_, U⟩⟩⟩ <;> simp_all [List.cons_prefix_cons]
theorem ill {s t : Fin 2 → Fq} (h : s 0 ≠ s 1 ∨ t 0 ≠ s 0) : IllFormed (c := duo) fun a => points (spike (s a) (t a)) := by
  refine ⟨0, by decide, fun ⟨P, p1, p2, hq⟩ => ?_⟩
  obtain ⟨Q, q1, q2, q3⟩ := hq 1 (by simp)
  have e (a) := spike_at (s a) (t a) (u := 0) (by omega)
  rw [eq_C_of_natDegree_le_zero p1] at p2 q3
  rw [eq_C_of_natDegree_le_zero q1] at q2 q3
  simp only [eval_C, formsAt, (e _).1, (e _).2, if_true] at p2 q2 q3
  exact h.elim (· ((p2 0 (mem_univ _)).symm.trans (p2 1 (mem_univ _))))
    (· ((q2 0 (mem_univ _)).symm.trans ((q3 0 (by omega)).trans (p2 0 (mem_univ _)))))
/-- The lists of the test of form. -/
def lists (s t : Fin 2 → Fq) (δ : Ext Fq) (a : Fin 2) : List Fq := (formList (mem a) (points (spike (s a) (t a))) δ).map (·.1)
theorem lists_at (s t δ a) (k : Fin 16) : (lists s t δ a).length = 32 ∧ (lists s t δ a).getD k 0 = δ k * s a ∧ (lists s t δ a).getD (16 + k) 0 = δ k * t a := by
  obtain ⟨g₁, g₂, g₃⟩ := formList_get (mem a) (points (spike (s a) (t a))) δ k
  exact ⟨List.length_map .. |>.trans g₃, (List.getD_map _ (0, 0) (·.1)).trans ((congrArg Prod.fst g₁).trans (spike_comb ..).1),
    (List.getD_map _ (0, 0) (·.1)).trans ((congrArg Prod.fst g₂).trans (spike_comb ..).2)⟩
theorem refuses {O : Oracles} {s t δ e a o} {y : Party duo} (n : Party.node O (mem a) y a = tailF (mem a) a o (points (spike (s a) (t a))) 0 δ)
    (p : y.phase = .middle) {b} (rd : readLists 2 32 b = some (lists s t δ)) (hδ : δ ≠ 0)
    (h : e = .Fit ∧ s 0 ≠ s 1 ∨ e = .Check ∧ s 0 = s 1 ∧ t 0 = t 1 ∧ t 0 ≠ s 0) : (Party.round O flat (mem a) y b).1 = .error e := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hδ
  obtain ⟨v, hv⟩ : ∃ v, v = formList (mem a) (points (spike (s a) (t a))) δ := ⟨_, rfl⟩
  have l : v.length = 32 := by rw [hv, (formList_get _ _ _ 0).2.2]
  obtain ⟨kk, n'⟩ : ∃ k, Party.node O (mem a) y a = .list v k := ⟨_, by rw [n, hv]; rfl⟩
  suffices Party.helps O (mem a) y a b = .error e by
    unfold Party.round
    simp only [p, dif_pos (show (mem a).me < (mem a).c.M from a.2)]
    erw [this]
  have hr : Party.hear O (mem a) y a b = if Party.Fit (mem a) v (lists s t δ) then
      .ok (Party.after (mem a) (Party.absorb O (mem a) y b) [.listed (polysOf 2 32 (lists s t δ))]) else .error .Fit := by
    rw [Party.hear, n']
    simp only [l]
    erw [rd]
    exact if_neg (not_not.2 (by rw [hv]; rfl))
  rw [Party.helps, p]
  simp only [hr]
  have := k.2
  rcases h with ⟨rfl, h⟩ | ⟨rfl, hs, ht, h⟩
  · rw [if_neg fun f => ?_]; · rfl
    obtain ⟨P, p1, p2⟩ := f k (by omega)
    rw [hv, (formList_get _ _ _ k).1] at p1
    rw [eq_C_of_natDegree_le_zero p1] at p2
    simp only [eval_C, (lists_at _ _ _ _ k).2.1] at p2
    exact h (mul_left_cancel₀ hk ((p2 0 (mem_univ _)).symm.trans (p2 1 (mem_univ _))))
  · have same : lists s t δ = fun _ => v.map (·.1) := _root_.funext fun c => by
      rw [hv, lists, show s c = s a by fin_cases c <;> fin_cases a <;> simp [hs], show t c = t a by fin_cases c <;> fin_cases a <;> simp [ht]]
      rfl
    rw [if_pos (same ▸ fit_same v)]
    generalize hy : Party.after (mem a) (Party.absorb O (mem a) y b) [.listed (polysOf 2 32 (lists s t δ))] = y'
    have n₄ : Party.node O (mem a) y' a = .stop := by
      rw [← hy, show Party.node O (mem a) _ a = _ from node_absorb (w := mem a) y _ _, n, tailF, Plan.after_list_listed,
        if_pos (by rw [polys_length, ← l, hv]; rfl), if_neg fun q => ?_]
      have q := q k this 0 (by simp) 0 (by simp)
      rw [poly_at _ (by omega), poly_at _ (by omega), same, through_const, through_const, eval_C, eval_C,
        ← congrFun same 0, (lists_at _ _ _ _ k).2.1, (lists_at _ _ _ _ k).2.2] at q
      exact h (mul_left_cancel₀ hk q)
    simp only [Except.bind]
    rw [toss_same (w := mem a) (fun _ _ e => by cases n₄.symm.trans e), Party.speak]
    simp only [n₄]
    rw [← hy, show Party.view _ = y.view ++ [_] from rfl, List.getLast?_concat]
theorem form_refused : FormRefused := by
  have main {e} (s t : Fin 2 → Fq) (h : e = .Fit ∧ s 0 ≠ s 1 ∨ e = .Check ∧ s 0 = s 1 ∧ t 0 = t 1 ∧ t 0 ≠ s 0) :
      ∃ (c : Committee) (F : Fin c.M → Key.Forms Fq c.N c.M 284 11), IllFormed F ∧ ∀ δ ≠ 0,
      ∃ O K raw, ∃ (u : Crew c) (p m₁ : Fin c.M → List Bytes) (x b : Bytes) (L : Fin c.M → List Fq), let l a := p a ++ [x, b]
        Holding O K raw u l F ∧ Apart O K raw u ∅ l m₁ ∧ TrueMacs O K raw u ∅ l ∧ readLists c.M 32 b = some L ∧
        ∀ a, let y := u.after O K raw a (p a ++ [x])
          ((u.after O K raw a (p a)).round O K (u.member a) x).1 = .ok (19 :: wire (L a)) ∧ y.phase = .middle ∧ .coin δ ∈ y.view ∧
          (y.round O K (u.member a) b).1 = .error e := by
    refine ⟨duo, _, ill (s := s) (t := t) (h.imp (·.2) (·.2.2.2)), fun δ hδ => ?_⟩
    obtain ⟨O, o, rho, pre, u, m₁, d₁, R⟩ := reach (fun a => spike (s a) (t a)) (fun _ => by simp [spike]) δ
    choose y₂ y₃ a₂ a₃ n₂ n₃ _ cv sent using R.echoes
    have rd := Relay.readLists_wire (lists s t δ) (fun a => (lists_at s t δ a 0).1) (by norm_num)
    generalize le 4 2 ++ _ = b at rd
    generalize listMsg (ofFn o.coins) = b₁ at a₂ a₃
    have a₁ (a) : crew.after O flat 0 a (pre a ++ []) = u a := by rw [List.append_nil]; exact R.ends a
    refine ⟨O, flat, 0, crew, fun a => pre a ++ [b₁], fun _ => m₁, sealMsg [], b, lists s t δ, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨R.holds _, R.apart (fun _ => [b₁, sealMsg [], b]) (fun k => if k = 1 then b₁ else if k = 2 then [] else b) fun a U c hU => ?_,
      fun a _ m c k hm => ?_, rd, fun a => ?_⟩
    · intro y ph
      rw [Party.taken, if_neg (by simp [ph])]
      rcases three_cases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [y]
      · rw [a₁, (R.stands a).1]; exact ⟨1, by omega, by omega, (R.stands a).2.2.2.1, rfl⟩
      · rw [a₂, (n₂ a).1]; exact ⟨2, by omega, by omega, (n₂ a).2.2, rfl⟩
      · rw [a₃, (n₃ a).1]; exact ⟨3, by omega, by omega, (n₃ a).2.2, rfl⟩
    · intro y wt _ e _
      have ws := wt.2
      rcases snoc_prefix hm with q | ⟨U, rfl, q⟩
      · exact ((R.early a m c q).1 wt.1).elim
      rcases three_cases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [y] at ws ⊢
      · erw [a₁, (R.stands a).1] at ws; exact ws.elim
      · erw [a₂, (n₂ a).1] at ws
        refine ⟨pre e ++ [b₁], (List.prefix_append_right_inj _).2 ⟨_, rfl⟩, ?_⟩
        rw [a₂, a₂]
        exact ⟨⟨(n₂ e).2.1, by erw [(n₂ e).1]; exact ws⟩, (n₂ a).2.2.trans (n₂ e).2.2.symm, fun _ _ _ _ n => by cases (n₂ e).1.symm.trans n⟩
      · erw [a₃, (n₃ a).1] at ws; exact ws.elim
    · rw [a₂, a₃]
      exact ⟨sent a, (n₃ a).2.1, (cv a δ).2 rfl, refuses (n₃ a).1 (n₃ a).2.1 rd hδ h⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  exacts [main ![0, 1] ![0, 1] (.inl ⟨rfl, zero_ne_one⟩), main 0 1 (.inr ⟨rfl, rfl, rfl, one_ne_zero⟩)]
theorem macs_needed : MacsNeeded := by
  refine ⟨duo, _, ill (s := ![0, 1]) (t := ![0, 1]) (.inl zero_ne_one), fun bad hbad => ?_⟩
  obtain ⟨δ, hδ⟩ := Pair.fresh bad (hbad.trans (by decide))
  obtain ⟨O, o, rho, pre, u, m₁, d₁, R⟩ := reach (fun a => spike (![0, 1] a) (![0, 1] a)) (fun _ => by simp [spike]) δ
  choose y₂ y₃ a₂ a₃ n₂ n₃ s₃ cv _ using R.echoes
  obtain ⟨b₃, y₄, y₅, e₄, e₅, n₄, wt, c₅⟩ := R.passes 0 (n₃ 0).1 (n₃ 0).2.1 (n₃ 0).2.2 (s₃ 0) fun k => (spike_comb ..).2.trans (spike_comb ..).1.symm
  generalize listMsg (ofFn o.coins) = b₁ at a₂ a₃
  have a₁ (a) : crew.after O flat 0 a (pre a ++ []) = u a := by rw [List.append_nil]; exact R.ends a
  have a₄ : crew.after O flat 0 0 (pre 0 ++ [b₁, sealMsg [], b₃]) = y₄ := by
    rw [show [b₁, sealMsg [], b₃] = [b₁, sealMsg []] ++ [b₃] from rfl, ← List.append_assoc]
    exact (after_snoc' (w := mem 0) _).trans ((congrArg (next O 0 · _) (a₃ 0)).trans e₄)
  have a₅ : crew.after O flat 0 0 (pre 0 ++ [b₁, sealMsg [], b₃, sealMsg (ofFn o.rho)]) = y₅ := by
    rw [show [b₁, sealMsg [], b₃, sealMsg (ofFn o.rho)] = [b₁, sealMsg [], b₃] ++ [sealMsg (ofFn o.rho)] from rfl, ← List.append_assoc]
    exact (after_snoc' (w := mem 0) _).trans ((congrArg (next O 0 · _) a₄).trans e₅)
  rw [← a₅] at wt c₅
  let s : Fin 2 → List Bytes := ![[b₁, sealMsg [], b₃, sealMsg (ofFn o.rho)], [b₁, sealMsg []]]
  refine ⟨O, flat, 0, crew, fun a => pre a ++ s a, fun _ => m₁, R.holds s, R.apart s (fun k => if k = 1 then b₁ else if k = 2 then [] else
    if k = 3 then b₃ else (ofFn fun _ : Fin 2 => ofFn o.rho).flatMap three) fun a U c hU => ?_, fun a => ?_, 0, wt,
    fun δ' h => ?_⟩
  · intro y ph
    have late (h : 2 ≤ U.length) : a = 0 := by
      fin_cases a; · rfl
      have := hU.length_le
      simp [s] at this; omega
    have hU' : U ++ [c] <+: s 0 := hU.trans (by fin_cases a; exacts [List.prefix_rfl, ⟨_, rfl⟩])
    rw [Party.taken, if_neg (by simp [ph])]
    rcases four hU' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [y]
    · rw [a₁, (R.stands a).1]; exact ⟨1, by omega, by omega, (R.stands a).2.2.2.1, rfl⟩
    · rw [a₂, (n₂ a).1]; exact ⟨2, by omega, by omega, (n₂ a).2.2, rfl⟩
    · rw [a₃, (n₃ a).1]; exact ⟨3, by omega, by omega, (n₃ a).2.2, rfl⟩
    · obtain rfl := late (by simp)
      rw [a₄, n₄.1]
      refine ⟨4, by omega, by omega, n₄.2, ?_⟩
      simp only [tailR, List.length_map]
      rw [read_seal _ (by simp)]
      rfl
  · fin_cases a
    exacts [wt.1, (congrArg Party.phase (a₃ 1)).trans (n₃ 1).2.1]
  · rwa [(cv 0 δ').1 (c₅ δ' h)]
end Refine.GyreHelpedBatch.Witness.Crew
