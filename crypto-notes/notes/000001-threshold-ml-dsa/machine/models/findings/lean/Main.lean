import Bound
namespace Moulin.Ident
open Classical

variable {N : Nat}

def Settled (P : Params) (t : State N) : Prop := t.wide = true ∨ P.f ≤ 2 * card t.Id

def InvU (P : Params) (wd : World N) (s : State N) (n : Nat) : Prop :=
  (∃ m, n ≤ m + P.j0 N + 1 ∧ G (P.e N) (card wd.B) s.O0 s.Disp m) ∧
  (Settled P s ∨ ((s.psi ≤ P.j0 N → n ≤ s.psi) ∧ (IsEmpty s.Susp → G (P.e N) (card wd.B) s.O0 s.Disp n)))

theorem choose1_O0 (P : Params) (s : State N) : (choose1 P s).O0 = s.O0 := by
  simp [State.O0, choose1_Id, choose1_Late]

theorem InvU.choose1 {P : Params} {wd : World N} {s n} (h : InvU P wd s n) : InvU P wd (choose1 P s) n := by
  refine ⟨by rw [choose1_O0, choose1_Disp]; exact h.1, ?_⟩
  by_cases hh : P.f ≤ 2 * card s.Id
  · exact Or.inl (Or.inr (by rw [choose1_Id]; exact hh))
  · rcases choose1_cases P s with ⟨_, _, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl (Or.inl (by simp [h2, hh]))
    · rcases h.2 with (h' | h') | h'
      · exact Or.inl (Or.inl (by simp [h2, hh, h']))
      · exact absurd h' hh
      · right
        have e : (Moulin.Ident.choose1 P s).psi = s.psi := by
          simp only [State.psi, State.O1, h1, choose1_Id, choose1_Late, choose1_Disp]
        rw [e, h1, choose1_O0, choose1_Disp]; exact h'

theorem settled_noSusp {P : Params} {wd : World N} {t : State N} (hi : Inv0 P wd t)
    (hs : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) (h : Settled P t) : IsEmpty t.Susp := by
  rcases h with h | h
  · exact hi.wideSusp h
  · rcases hs with hs | hs
    · exact hs
    · intro x
      cases hx : t.Susp x
      · rfl
      · have h1 := card_lt_of_sub (a := t.Id) (b := t.O1) (fun y hy => by simp [State.O1, union, hy]) x
          (by simp [State.O1, union, hx]) (hi.suspId x hx)
        have := two_j0_le_f P N
        rw [State.psi_eq] at hs; omega

theorem Grow.o1 {wd : World N} {t u pl Z ex} (h : Grow wd t u pl Z ex) : u.O1 = union t.O1 Z := by
  rw [State.O1_eq, State.O1_eq, h.o0, h.susp, union_assoc, union_comm Z, ← union_assoc]

theorem Opened.o1 {P : Params} {wd : World N} {t u pl Z} (h : Opened P wd t u pl)
    (z : u.Susp = union t.Susp Z) : u.O1 = union t.O1 Z := by
  simp only [State.O1, h.id, h.late, z, union_assoc]

theorem InvU.step {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hj : card wd.B ≤ P.e N) {t pl k fd u n}
    (hi : Inv0 P wd t) (hsp : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) (hp : PlanOK P t pl k)
    (hs : Sound wd pl fd) (hh : HasFinding fd) (hn : Notes P t pl fd u) (h : InvU P wd t n) :
    InvU P wd u (n + 1) := by
  have hO := O2_eq_O1 hi hj hsp
  have gstep : ∀ {Z ex m}, IsEmpty t.Susp → Grow wd t u pl Z ex → G (P.e N) (card wd.B) t.O0 t.Disp m →
      G (P.e N) (card wd.B) u.O0 u.Disp (m + 1) := by
    intro Z ex m he hg hG
    rw [hg.o0, hg.disp]
    exact hG.step (fun p hp => (hi.pairs p hp).1) (hp.base hi hj he) hp.covers hp.cardX hg.zX hg.exX hg.some
  rcases notes_cases hT hN hf hj hi hp hO hs hh hn with ⟨Z, ex, hg⟩ | ho
  ·
    have hmono : t.psi ≤ u.psi := by
      rw [State.psi_eq, State.psi_eq, hg.o1, hg.disp]; exact psi_mono _ _ _ _
    by_cases hset : Settled P t
    · obtain ⟨m, hm, hG⟩ := h.1
      refine ⟨⟨m + 1, by omega, gstep (settled_noSusp hi hsp hset) hg hG⟩, Or.inl ?_⟩
      rcases hset with h' | h'
      · exact Or.inl (hg.wide ▸ h')
      · exact Or.inr (by have := card_mono hg.idSub; omega)
    · obtain ⟨h1, h2⟩ := h.2.resolve_left hset
      have h3 : IsEmpty u.Susp → G (P.e N) (card wd.B) u.O0 u.Disp (n + 1) := fun he => by
        rw [hg.susp] at he; exact gstep he hg (h2 he)
      by_cases hpsi : t.psi ≤ P.j0 N
      · have := apart_grow (hp.early hi hj hpsi) hg.zX hg.exX hg.some
        have h4 := h1 hpsi
        refine ⟨⟨0, by omega, G_zero _ _ _ _⟩, Or.inr ⟨fun _ => ?_, h3⟩⟩
        rw [State.psi_eq] at h4; rw [State.psi_eq, hg.o1, hg.disp]; omega
      · have he := hsp.resolve_right hpsi
        exact ⟨⟨n + 1, by omega, h3 (hg.susp ▸ he)⟩, Or.inr ⟨fun _ => by omega, h3⟩⟩
  ·
    have hset : ¬ Settled P t := fun h' => by
      rcases h' with h' | h'
      · simp [ho.notWide] at h'
      · exact ho.notHalf h'
    obtain ⟨h1, h2⟩ := h.2.resolve_left hset
    have e0 : u.O0 = t.O0 := by simp [State.O0, ho.id, ho.late]
    have first : ∃ m, n + 1 ≤ m + P.j0 N + 1 ∧ G (P.e N) (card wd.B) u.O0 u.Disp m := by
      by_cases hpsi : t.psi ≤ P.j0 N
      · exact ⟨0, by have := h1 hpsi; omega, G_zero _ _ _ _⟩
      · exact ⟨n, by omega, by rw [e0, ho.disp]; exact h2 (hsp.resolve_right hpsi)⟩
    refine ⟨first, ?_⟩
    rcases ho.res with ⟨hw, _, _⟩ | ⟨_, Z, z1, z2, z3, _⟩
    · exact Or.inl (Or.inl hw)
    · have e1 : u.O1 = union t.O1 Z := by rw [State.O1_eq, State.O1_eq, e0, z1, union_assoc]
      refine Or.inr ⟨fun hu => ?_, fun he => ?_⟩
      · have hmono := psi_mono t.O1 Z t.Disp []
        rw [State.psi_eq, e1, ho.disp] at hu ⊢
        rw [List.append_nil] at hmono
        have hpsi : t.psi ≤ P.j0 N := by rw [State.psi_eq]; omega
        have := apart_grow (ex := []) (hp.early hi hj hpsi) z3 (by simp) (Or.inl z2)
        have h4 := h1 hpsi
        rw [State.psi_eq] at h4; rw [List.append_nil] at this; omega
      · obtain ⟨x, hx⟩ := z2
        have := he x
        simp [z1, union, hx] at this

theorem Run.invU {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hj : card wd.B ≤ P.e N) {s n} (h : Run P wd s n) : InvU P wd s n := by
  induction h with
  | init => exact ⟨⟨0, by omega, G_zero _ _ _ _⟩, Or.inr ⟨fun _ => Nat.zero_le _, fun _ => G_zero _ _ _ _⟩⟩
  | finding fd hr hc hs hh hn ih =>
    obtain ⟨k, hp⟩ := hc.planOK
    have e := hc.eq_choose1
    subst e
    exact InvU.step hT hN hf hj (hr.inv0 hf).choose1 (choose1_susp _ _) hp hs hh hn ih.choose1
  | noFinding hr hc hn ih =>
    have e := hc.eq_choose1
    subst e
    rw [notes_none (hr.inv0 hf).choose1 hn]; exact ih.choose1
  | retire _ hc ih => rw [hc.eq_choose1]; exact ih.choose1
  | signed _ ih => exact ih

def InvS (wd : World N) (s : State N) (n : Nat) : Prop :=
  s.wide = false ∧ Sub s.Susp wd.C ∧ n ≤ s.psi

theorem InvS.psi_le {P : Params} {wd : World N} {s n} (hi : Inv0 P wd s) (h : InvS wd s n) :
    s.psi ≤ card wd.B := by
  rw [State.psi_eq]
  refine psi_le_bad (fun x hx => ?_) hi.coversB
  simp only [State.O1_eq, union, Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · exact hi.O0B x hx
  · exact wd.sub x (h.2.1 x hx)

theorem InvS.choose1 {P : Params} {wd : World N} (hj : card wd.B ≤ P.j0 N) {s n} (hi : Inv0 P wd s)
    (h : InvS wd s n) : InvS wd (choose1 P s) n := by
  have := h.psi_le hi
  rcases choose1_cases P s with ⟨h0, _, _⟩ | ⟨_, h1, h2⟩
  · omega
  · refine ⟨by simp [h2, h.1], h1 ▸ h.2.1, ?_⟩
    simp only [State.psi, State.O1, h1, choose1_Id, choose1_Late, choose1_Disp]; exact h.2.2

theorem Run.invS {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hj : card wd.B ≤ P.j0 N) {s n} (h : Run P wd s n) : InvS wd s n := by
  have hj' : card wd.B ≤ P.e N := by have := two_j0_le_e P N; omega
  have hC : 2 * card wd.C ≤ P.f := by have := two_j0_le_f P N; have := card_mono wd.sub; omega
  induction h with
  | init => exact ⟨rfl, by simp [State.init, Sub, emp], Nat.zero_le _⟩
  | finding fd hr hc hs hh hn ih =>
    obtain ⟨k, hp⟩ := hc.planOK
    have e := hc.eq_choose1
    subst e
    have hi := (hr.inv0 hf).choose1
    have h := ih.choose1 hj (hr.inv0 hf)
    have hpsi : (choose1 P _).psi ≤ P.j0 N := Nat.le_trans (h.psi_le hi) hj
    have h4 := h.2.2
    rw [State.psi_eq] at h4
    rcases notes_cases hT hN hf hj' hi hp (O2_eq_O1 hi hj' (Or.inr hpsi)) hs hh hn with ⟨Z, ex, hg⟩ | ho
    · have := apart_grow (hp.early hi hj' hpsi) hg.zX hg.exX hg.some
      exact ⟨hg.wide ▸ h.1, hg.susp ▸ h.2.1, by rw [State.psi_eq, hg.o1, hg.disp]; omega⟩
    · rcases ho.res with ⟨_, _, h'⟩ | ⟨hw, Z, z1, z2, z3, z4, _⟩
      · exact absurd hC h'
      · have e1 := ho.o1 z1
        have := apart_grow (ex := []) (hp.early hi hj' hpsi) z3 (by simp) (Or.inl z2)
        refine ⟨hw, fun x hx => ?_, ?_⟩
        · simp only [z1, union, Bool.or_eq_true] at hx
          rcases hx with hx | hx
          · exact h.2.1 x hx
          · exact z4 hC x hx
        · rw [List.append_nil] at this
          rw [State.psi_eq, e1, ho.disp]; omega
  | noFinding hr hc hn ih =>
    have e := hc.eq_choose1
    subst e
    rw [notes_none (hr.inv0 hf).choose1 hn]; exact ih.choose1 hj (hr.inv0 hf)
  | retire hr hc ih => rw [hc.eq_choose1]; exact ih.choose1 hj (hr.inv0 hf)
  | signed _ ih => exact ih

/-- No honest party enters Id, and no pair has two honest ends (specs/moulin-majority.md, section 10); no honest party is identified, and
no dispute pair of two honest parties is formed (proofs/moulin-majority.md, section 3). For any number of late parties and any tie-break.
Proved here: Algorithm 11 and the rule on more than f distinct pairs add no honest party. Assumed (`Sound`):
what the rounds deliver as findings. Left out: the chances that tags, hashes or the check fail. -/
theorem no_false_blame {P : Params} {wd : World N} (hf : card wd.C ≤ P.f) {s n} (h : Run P wd s n) :
    Sub s.Id wd.C ∧ ∀ p ∈ s.Disp, meets wd.C p = true :=
  ⟨(h.inv0 hf).idC, fun p hp => ((h.inv0 hf).pairs p hp).2⟩

theorem never_bottom {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hC : card wd.C ≤ P.e N) {s n} (h : Run P wd s n) :
    (∀ t, ¬ Chooses P s t none) ∧ ∃ pl, Chooses P s (choose1 P s) (some pl) ∧ P.T ≤ card pl.W :=
  h.neverBot hT hN hf hC

theorem failed_sets_bounded {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hj : card wd.B ≤ P.e N) {s n} (h : Run P wd s n) :
    n ≤ bound P N (card wd.B) := by
  simp only [bound]; split
  · rename_i h0
    have a := h.invS hT hN hf h0
    exact Nat.le_trans a.2.2 (a.psi_le (h.inv0 hf))
  · obtain ⟨m, hm, hG⟩ := (h.invU hT hN hf hj).1
    have := hG.le_Phi hj (h.inv0 hf).O0B (h.inv0 hf).coversB
    omega

def majority (T : Nat) : Params := ⟨T, (T - 1) / 2⟩
def helped (T f : Nat) : Params := ⟨max T (2 * f + 1), f⟩

theorem majority_guarantees {T : Nat} (h3 : 3 ≤ T) (hN : T ≤ N) {wd : World N}
    (hf : card wd.C ≤ (T - 1) / 2) (hj : card wd.B ≤ N - T) {s n} (h : Run (majority T) wd s n) :
    Sub s.Id wd.C ∧ (∀ p ∈ s.Disp, meets wd.C p = true) ∧ (∀ t, ¬ Chooses (majority T) s t none) ∧
      n ≤ bound (majority T) N (card wd.B) := by
  have hT : 2 * (majority T).f + 1 ≤ (majority T).T := by simp only [majority]; omega
  have a := no_false_blame (P := majority T) hf h
  exact ⟨a.1, a.2, (never_bottom hT hN hf (Nat.le_trans (card_mono wd.sub) hj) h).1,
    failed_sets_bounded hT hN hf hj h⟩

theorem helped_guarantees {T f : Nat} (hT : T ≤ N) (hN : 2 * f + 1 ≤ N) {wd : World N}
    (hf : card wd.C ≤ f) (hj : card wd.B ≤ N - max T (2 * f + 1)) {s n} (h : Run (helped T f) wd s n) :
    Sub s.Id wd.C ∧ (∀ p ∈ s.Disp, meets wd.C p = true) ∧ (∀ t, ¬ Chooses (helped T f) s t none) ∧
      n ≤ bound (helped T f) N (card wd.B) := by
  have h1 : 2 * (helped T f).f + 1 ≤ (helped T f).T := by simp only [helped]; omega
  have h2 : (helped T f).T ≤ N := by simp only [helped]; omega
  have a := no_false_blame (P := helped T f) hf h
  exact ⟨a.1, a.2, (never_bottom h1 h2 hf (Nat.le_trans (card_mono wd.sub) hj) h).1,
    failed_sets_bounded h1 h2 hf hj h⟩

#print axioms no_false_blame
#print axioms never_bottom
#print axioms failed_sets_bounded
#print axioms majority_guarantees
#print axioms helped_guarantees
#print axioms chooses_total
#print axioms notes_total
#print axioms never_passes_at_2f1

end Moulin.Ident
