import Model.PB.BaseB
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel Skel.Dist

attribute [local irreducible] form hidK hidB hk liveOf stored

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g g' : G2} {a : VA}

theorem base_join (B : Base E cap k j h g) {n i l kn src} (L : Legal E h cap (.join n i l kn src)) {R ω t fx t' fx' pc}
    (hr : g.s.runs[n]? = some (R, ω, t, fx))
    (A : ActRes j { g with s := joinS g.s n i src } n (.join i ⟨l, kn, loadKey g.s src⟩) a g' R ω t fx t' fx' pc) :
    Base E cap k j ((.join n i l kn src, a) :: h) g' := by
  have h3 : ∀ n' i' p k d, VQ.join n i l kn src ≠ .store n' i' p k d := fun _ _ _ _ _ z => by cases z
  have h4 : passOf (.join n i l kn src, a) = none := rfl
  have P : VH.pars ((.join n i l kn src, a) :: h) = h.pars := pars_cons_of fun _ z => by cases z
  have F := firsts_cons_none B.legal h4 .keygen
  have hR := B.run_par hr
  have e0 : pc = none := by
    cases e : pc with
    | none => rfl
    | some cs => obtain ⟨_, _, z, _⟩ := A.trans.pass cs e; cases z
  obtain ⟨_, hout, rfl⟩ := A.nopass e0
  have np := B.join_not_passed L
  have ns : ∀ i p k d, ¬ h.Stored n i p k d := fun i p k d s => let ⟨cs, c⟩ := B.stored_passed s; np i cs c
  obtain ⟨R0, c1, c2, c3, c4, _⟩ := L.2.2.2
  rw [hR] at c1; cases c1
  have j0 : t.join i = none := by
    cases e : t.join i with
    | none => rfl
    | some J => obtain ⟨s, z⟩ := ((B.join n R ω t _ hr i).1).1 (by rw [e]; rfl); exact absurd z (c4 s)
  have J : t'.join = E2E.upd t.join i (some ⟨l, kn, loadKey g.s src⟩) := by
    rcases A.trans.join with c | ⟨_, _, e, _, _, _, c⟩
    · exact absurd ⟨c2, c3, j0⟩ (c.2 _ _ rfl)
    · cases e; exact c
  have TR : ∀ i', t'.tr i' = t.tr i' := fun i' => (A.trans.tr i').elim id fun ⟨_, z, _⟩ => by cases z
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ : g'.s.nk = g.s.nk ∧ g'.s.nb = g.s.nb ∧
      g'.s.lin = (if src.any (· ∈ g.s.disks) then n :: g.s.lin else g.s.lin) ∧ g'.w = g.w ∧ g'.d = g.d ∧ g'.xk = g.xk ∧ g'.lt = g.lt := by
    rcases A.ghost with c | c | c
    · exact c.2
    · have := c.1.1; rw [e0] at this; cases this
    · have := c.1.1; rw [e0] at this; cases this
  have key : g'.s.v.key = upd2 g.s.v.key n i (loadKey g.s src) := A.key
  have disk : g'.s.v.disk = g.s.v.disk := A.disk
  have runs : g'.s.runs = g.s.runs.set n (R, ω, t', fx') := A.runs
  have run : ∀ (m : Nat) r, g'.s.runs[m]? = some r → (m = n ∧ r = (R, ω, t', fx')) ∨ (m ≠ n ∧ g.s.runs[m]? = some r) :=
    fun m r e => set_get (runs ▸ e)
  have JJ : ∀ m i' s, VH.Joined ((.join n i l kn src, a) :: h) m i' s ↔ (m = n ∧ i' = i ∧ s = src) ∨ h.Joined m i' s :=
    fun m i' s => by
      rw [joined_cons]
      exact or_congr_left ⟨fun ⟨_, _, z⟩ => by cases z; exact ⟨rfl, rfl, rfl⟩, fun ⟨z1, z2, z3⟩ => ⟨l, kn, by rw [z1, z2, z3]⟩⟩
  have JN : ∀ {m i'}, ¬ (m = n ∧ i' = i) → ∀ s, VH.Joined ((.join n i l kn src, a) :: h) m i' s ↔ h.Joined m i' s :=
    fun c s => by rw [JJ]; exact ⟨fun z => z.elim (fun z => absurd ⟨z.1, z.2.1⟩ c) id, .inr⟩
  have LN : ∀ {m}, m ≠ n → (m ∈ g'.s.lin ↔ m ∈ g.s.lin) := fun c => by rw [g3]; split <;> simp [c]
  have L0 : ∀ {m}, m ∈ g.s.lin → m ∈ g'.s.lin := fun c => by rw [g3]; split <;> simp [c]
  refine ⟨⟨L, B.legal⟩, by rw [P, runs, set_map_eq (r' := (R, ω, t', fx')) _ hr rfl, B.pars], by rw [P, A.kinds]; exact B.kinds, P ▸ B.ok, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, by rw [F, g1, B.nk], ?_, ?_, ?_, ?_, ?_⟩
  · intro m R' ω' u fu e
    rcases run m _ e with ⟨_, z⟩ | ⟨_, z⟩
    · cases z; exact A.trans.ok
    · exact B.eng m R' ω' u fu z
  · intro m R' ω' u fu e i'
    rw [key]
    rcases run m _ e with ⟨rfl, z⟩ | ⟨c, z⟩
    · cases z
      rw [J]
      by_cases c : i' = i
      · subst c
        rw [upd_self, upd2_self]
        exact ⟨⟨fun _ => ⟨src, (JJ _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)⟩, fun _ => rfl⟩, fun J z => by cases z; rfl⟩
      · simp only [upd_ne _ _ c, upd2_ne _ _ (fun z : m = m ∧ i' = i => c z.2), JN (fun z : m = m ∧ i' = i => c z.2)]
        exact B.join _ _ _ _ _ hr i'
    · simp only [upd2_ne _ _ (fun z : m = n ∧ i' = i => c z.1), JN (fun z : m = n ∧ i' = i => c z.1)]
      exact B.join m R' ω' u fu z i'
  · intro m i'
    rw [key, disk]
    by_cases c : m = n ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := c
      rw [upd2_self]
      refine ⟨fun p z => ?_, fun z => ?_⟩
      · rcases (JJ _ _ _).1 z with z | z
        · rw [← z.2.2]; rfl
        · exact absurd z (c4 _)
      · cases src with
        | none => rfl
        | some p => exact absurd ⟨p, (JJ _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)⟩ z
    · simp only [upd2_ne _ _ c, JN c]; exact B.key m i'
  · simp only [passed_of h4]
    intro m R' ω' u fu e i' cs
    rcases run m _ e with ⟨rfl, z⟩ | ⟨_, z⟩
    · cases z
      rw [TR, J]
      by_cases c : i' = i
      · subst c
        refine ⟨fun z => absurd z (np _ _), fun z => ?_⟩
        have := z.2.2.1; rw [(B.eng _ _ _ _ _ hr).fresh _ j0] at this
        have := stop_ge R i'; simp at *; omega
      · rw [upd_ne _ _ c]; exact B.pass _ _ _ _ _ hr i' cs
    · exact B.pass m R' ω' u fu z i' cs
  · simp only [passed_of h4, P]; exact B.passRun
  · simp only [passed_of h4]
    intro m R' ω' u fu e
    rcases run m _ e with ⟨rfl, z⟩ | ⟨_, z⟩
    · cases z; exact B.fix _ _ _ _ _ hr
    · exact B.fix m R' ω' u fu z
  · simp only [passed_of h4, hout]; exact B.out0
  · intro m
    rw [F]
    constructor
    · intro c
      have old : m ∈ g.s.lin → ∃ n0, (h.firsts .keygen)[j]? = some n0 ∧ VH.Root ((.join n i l kn src, a) :: h) m n0 := fun c =>
        let ⟨n0, d1, d2⟩ := (B.lin m).1 c; ⟨n0, d1, root_mono (List.suffix_cons _ _) d2⟩
      rw [g3] at c
      split at c
      · rename_i z
        rcases List.mem_cons.1 c with rfl | c
        · cases src with
          | none => cases z
          | some p =>
            obtain ⟨m0, i0, k0, d0, s, l0⟩ := (B.disks p).1 (by simpa using z)
            obtain ⟨n0, d1, d2⟩ := (B.lin m0).1 l0
            exact ⟨n0, d1, .step ⟨i, p, i0, (JJ _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩), (stored_of h3).2 s⟩
              (root_mono (List.suffix_cons _ _) d2)⟩
        · exact old c
      · exact old c
    · rintro ⟨n0, d1, d2⟩
      rcases root_cons_join ns d2 with d2 | ⟨rfl, p, m0, i0, k0, d0, rfl, s, r⟩
      · exact L0 ((B.lin m).2 ⟨n0, d1, d2⟩)
      · have : p ∈ g.s.disks := (B.disks p).2 ⟨m0, i0, k0, d0, s, (B.lin m0).2 ⟨n0, d1, r⟩⟩
        rw [g3, if_pos (by simpa using this)]; exact List.mem_cons_self
  · simp only [stored_of h3]
    intro p
    rw [A.disks]
    show p ∈ g.s.disks ↔ _
    rw [B.disks p]
    constructor <;> rintro ⟨m, i', k', d, s, z⟩
    · exact ⟨m, i', k', d, s, L0 z⟩
    · exact ⟨m, i', k', d, s, (LN fun e => ns _ _ _ _ (e ▸ s)).1 z⟩
  · simp only [stored_of h3, P, A.own, disk, hout]; exact B.store
  · simp only [stored_of h3, disk]; exact B.disk0
  · intro m i' w v c
    rw [formed_of fun _ _ _ z => by cases z] at c
    obtain ⟨cs, c'⟩ := B.formed_passed c
    have ne : m ≠ n := fun e => np i' cs (e ▸ c')
    rw [B.form m i' w v c]
    refine (entry_congr w (by rw [hout]; rfl) (by rw [key, upd2_ne _ _ fun z => ne z.1]) ?_ (LN ne) (fun _ => g4) (by rw [g5])
      (by rw [g6.1]) (by rw [g6.2])).symm
    rw [runs, List.getElem?_set_ne (Ne.symm ne)]

theorem base_init' (E : Env) (cap : Caps) (k : FKey) (j : Nat) : Base E cap k j [] {} := by
  have r : ∀ (n : Nat) x, ¬ (({} : G2).s.runs[n]? = some x) := fun n x e => by cases e
  refine ⟨trivial, rfl, rfl, fun _ c => (by cases c), fun n _ _ _ _ e => absurd e (r n _), fun n _ _ _ _ e => absurd e (r n _),
    fun n i => ⟨fun p ⟨_, _, _, c⟩ => (by cases c), fun _ => rfl⟩, fun n _ _ _ _ e => absurd e (r n _),
    fun _ _ _ ⟨_, _, _, c⟩ => (by cases c), fun n _ _ _ _ e => absurd e (r n _), fun _ _ _ => rfl, rfl,
    fun n => ⟨fun c => (by cases c), fun ⟨_, c, _⟩ => (by cases c)⟩,
    fun p => ⟨fun c => (by cases c), fun ⟨_, _, _, _, _, c⟩ => (by cases c)⟩, fun _ _ _ _ _ ⟨_, c⟩ => (by cases c),
    fun _ _ => rfl, fun _ _ _ _ c => (by cases c)⟩

theorem base_keeps' (E : Env) (cap : Caps) (k : FKey) (j : Nat) :
    Keeps (guarded E cap (core2 E k j)) fun s => Base E cap k j s.1 s.2 := by
  intro s q τ r B hr
  obtain ⟨L, y, hy, rfl⟩ := supp_guarded hr
  obtain ⟨h, g⟩ := s
  show Base E cap k j ((q, y.1.1) :: h) y.1.2
  have quiet : y.1.2 = g → (∀ R, q ≠ .new R) → (∀ n i l k s, q ≠ .join n i l k s) → (∀ n i p k d, q ≠ .store n i p k d) →
      passOf (q, y.1.1) = none → (∀ n i w v, q = .form n i w → y.1.1 = .vec v → v = g.entry E k n i w) →
      Base E cap k j ((q, y.1.1) :: h) y.1.2 := fun e h1 h2 h3 h4 h5 => e ▸ base_quiet B L h1 h2 h3 h4 h5
  cases q with
  | hash x =>
    obtain ⟨z, _, rfl⟩ := supp_pmap hy
    exact quiet rfl (by intros; simp) (by intros; simp) (by intros; simp) rfl (fun _ _ _ _ e => by cases e)
  | encResp n i I l c =>
    obtain ⟨z, _, rfl⟩ := supp_pmap hy
    exact quiet rfl (by intros; simp) (by intros; simp) (by intros; simp) rfl (fun _ _ _ _ e => by cases e)
  | forge n k' M σ =>
    obtain ⟨z, _, rfl⟩ := supp_pmap hy
    exact quiet rfl (by intros; simp) (by intros; simp) (by intros; simp) rfl (fun _ _ _ _ e => by cases e)
  | guess n p x =>
    cases supp_ret hy
    exact quiet rfl (by intros; simp) (by intros; simp) (by intros; simp) rfl (fun _ _ _ _ e => by cases e)
  | form n i w =>
    cases supp_ret hy
    exact quiet rfl (by intros; simp) (by intros; simp) (by intros; simp) rfl (fun _ _ _ _ e e' => by cases e; cases e'; rfl)
  | store n i p k' d => cases supp_ret hy; exact base_store B L
  | new R =>
    obtain ⟨z, hz, e⟩ := supp_map (supp_ofD hy).1
    obtain ⟨ω, _, rfl⟩ := supp_map hz
    rw [e]; exact base_new B L ω
  | join n i l kn src =>
    obtain ⟨R, ω, t, fx, e⟩ := act2_run (supp_ofD hy).1
    obtain ⟨t', fx', pc, A⟩ := act2_res e (B.eng n R ω t fx e) (supp_ofD hy).1
    exact base_join B L e A
  | reply n i x =>
    obtain ⟨R, ω, t, fx, e⟩ := act2_run (supp_ofD hy).1
    obtain ⟨t', fx', pc, A⟩ := act2_res e (B.eng n R ω t fx e) (supp_ofD hy).1
    exact base_act B L (.inl ⟨i, x, rfl, rfl⟩) e A
  | fin n i =>
    obtain ⟨R, ω, t, fx, e⟩ := act2_run (supp_ofD hy).1
    obtain ⟨t', fx', pc, A⟩ := act2_res e (B.eng n R ω t fx e) (supp_ofD hy).1
    exact base_act B L (.inr (.inl ⟨i, rfl, rfl⟩)) e A
  | peek n i l kn =>
    obtain ⟨R, ω, t, fx, e⟩ := act2_run (supp_ofD hy).1
    obtain ⟨t', fx', pc, A⟩ := act2_res e (B.eng n R ω t fx e) (supp_ofD hy).1
    exact base_act B L (.inr (.inr ⟨i, l, kn, rfl, rfl⟩)) e A

end E2E.PB
