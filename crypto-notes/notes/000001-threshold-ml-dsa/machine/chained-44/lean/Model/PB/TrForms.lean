import Model.PB.TrTrue
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2}

def WL (E : Env) (cap : Caps) (h : VH) (n : Nat) (i : Id) (w : What) : Prop :=
  Legal E h cap (.form n i w) ∨ ∃ v, h.Formed n i w v
theorem WL.elim (hl : AllLegal E cap h) {n i w} (hw : WL E cap h n i w) :
    ∃ h' R cs, h' <:+ h ∧ h.pars[n]? = some R ∧ h.Passed n i cs ∧ LegalForm E h' R n i cs w := by
  rcases hw with ⟨-, -, -, R, cs, a, b, c⟩ | ⟨v, f⟩
  · exact ⟨h, R, cs, List.suffix_refl _, a, b, c⟩
  · obtain ⟨h', R, cs, s, a, b, c⟩ := formed_facts hl f
    exact ⟨h', R, cs, s, pars_mono s a, passed_mono s b, c⟩
theorem kind_of_legal {h' R n i cs w} (c : LegalForm E h' R n i cs w) :
    match w with | .seed | .tz .. | .tee _ => R.kind = .keygen | _ => R.kind = .batch := by
  cases w <;> first | exact c | exact c.1
theorem vadd_p {a b : Vec} {t : Nat} (ha : t < a.p.length) (hb : t < b.p.length) :
    (vadd a b).p.getD t 0 = a.p.getD t 0 + b.p.getD t 0 := zip_getD 0 ha hb
theorem vadd_q {a b : Vec} {t : Nat} (ha : t < a.q.length) (hb : t < b.q.length) :
    (vadd a b).q.getD t 0 = a.q.getD t 0 + b.q.getD t 0 := zip_getD 0 ha hb
theorem hid_kg {n R ω t fx} (r : g.s.runs[n]? = some (R, ω, t, fx)) (c : R.kind = .keygen) : g.hid k n = hidK k g.w := by
  unfold G2.hid; simp only [r, c]
theorem hid_bat {n R ω t x} (r : g.s.runs[n]? = some (R, ω, t, some x)) (c : R.kind = .batch) :
    g.hid k n = hidB k R.f R.K (liveOf R x.cs) R.inX (g.xk n) (g.d n) := by unfold G2.hid; simp only [r, c]

variable (hI : Inv E cap k j (h, g))
include hI
theorem run' {n i w} (hw : WL E cap h n i w) : ∃ R ω t x h' cs, g.s.runs[n]? = some (R, ω, t, some x) ∧ R.Ok ∧ h' <:+ h ∧
    h.Passed n i cs ∧ cs.take (R.k + 6) = x.cs ∧ LegalForm E h' R n i cs w := by
  have hB := hI.1
  obtain ⟨h', R, cs, s, a, b, c⟩ := hw.elim hB.legal
  obtain ⟨ω, t, fx, r⟩ := run_of_par hB a
  have nr : R.kind ≠ .reshare := fun e => by have := kind_of_legal c; cases w <;> simp [e] at this
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (((hB.fix n R ω t fx r).2.1 nr).2 ⟨i, cs, b⟩)
  exact ⟨R, ω, t, x, h', cs, r, ok_of_run hB r, s, b, (hB.fix n R ω t _ r).2.2 x rfl i cs b, c⟩

theorem tz_rho {n i ρ d} (hn : n ∈ g.s.lin) (hw : WL E cap h n i (.tz ρ d)) : ρ = k.rho := by
  obtain ⟨R, ω, t, x, h', cs, r, hR, s, -, -, c, ⟨e, sd, al, op, rfl⟩, -⟩ := run' hI hw
  obtain ⟨a, ka, a1, -, -, ft⟩ := entries_fit hI hn r
  obtain ⟨l, v⟩ := short_true hR (fun u => (ft _ e (all_mono s al) rfl u).1) op
  unfold FKey.rho
  congr 1
  refine ext_getD 0 (by rw [l, tab_len]) fun u hu => ?_
  rw [l] at hu
  rw [v u hu, hid_kg r c, hid_seed, vadd_p (by rw [(form_len E a ka .seed nofun).1]; exact hu) (by rw [tab_len]; exact hu)]
  have : (form E a ka .seed).p = tab 12 fun n => a.p (5506 + n) := rfl
  rw [this, tab_getD, tab_getD, tab_getD, if_pos hu, if_pos hu, if_pos hu, (a1 c).2.2.2.1 u hu]; grind
theorem tz' {n i ρ d} (hn : n ∈ g.s.lin) (hw : WL E cap h n i (.tz ρ d)) :
    ρ = k.rho ∧ ∀ n' ∈ g.s.lin, ∀ i' ρ' d' v, h.Formed n' i' (.tz ρ' d') v → d' = d := by
  refine ⟨tz_rho hI hn hw, fun n' hn' i' ρ' d' v f => ?_⟩
  obtain ⟨-, R, -, -, a, -, c, -⟩ := hw.elim hI.1.legal
  obtain ⟨h', R', cs', s, a', -, c', -⟩ := formed_facts hI.1.legal f
  obtain rfl := lin_keygen hI.1 hn hn' a (pars_mono s a') c c'
  rcases hw with ⟨-, -, -, R1, cs1, -, -, -, -, u⟩ | ⟨v0, f0⟩
  · exact u i' ρ' d' v f
  · rcases hI.1.legal.two f0 f with e | ⟨h2, -, ⟨-, -, -, R1, cs1, -, -, -, -, u⟩, c2⟩ | ⟨h2, -, ⟨-, -, -, R1, cs1, -, -, -, -, u⟩, c2⟩
    · cases e; rfl
    · exact u i' ρ' d' v c2
    · exact (u i ρ d v0 c2).symm

theorem tee' {n i V} (hn : n ∈ g.s.lin) (hw : Legal E h cap (.form n i (.tee V))) :
    TieOk (.tie V) ∧ ∀ n' ∈ g.s.lin, ∀ i' V' v, h.Formed n' i' (.tee V') v → V' = V := by
  obtain ⟨-, -, -, R, cs, a, -, c, tk, u⟩ := hw
  refine ⟨tk, fun n' hn' i' V' v f => ?_⟩
  obtain ⟨h', R', cs', s, a', -, c', -⟩ := formed_facts hI.1.legal f
  obtain rfl := lin_keygen hI.1 hn hn' a (pars_mono s a') c c'
  exact u i' V' v f

theorem store_key {n R cs k' d} (hn : n ∈ g.s.lin) (e : h.pars[n]? = some R) (c : R.kind = .keygen)
    (ls : LegalStore E h R n cs k' d) : KeyAt E k h g k' ∧ testSum k.s 0 = 1 ∧ testSum k.s 1 = 1 := by
  unfold LegalStore at ls
  rw [if_pos c] at ls
  obtain ⟨e1, e2, tt, V, al1, op1, al2, op2, kt⟩ := ls
  have hR := hI.1.ok R (List.mem_of_getElem? e)
  obtain ⟨i0, hi0⟩ := hon_ne hR
  have ρ := tz_rho hI hn (.inr ⟨_, al1 i0 hi0⟩)
  obtain ⟨R1, ω, t, x, h', cs', r, -⟩ := run' hI (.inr ⟨_, al2 i0 hi0⟩)
  obtain rfl : R1 = R := by have := par_of_run hI.1 r; rw [e] at this; cases this; rfl
  obtain ⟨a, ka, a1, -, -, ft⟩ := entries_fit hI hn r
  obtain ⟨-, b0, b1, -, vq⟩ := a1 c
  rw [ρ] at al1 kt
  obtain ⟨l, v⟩ := longQ_true hR (fun u => (ft _ e1 al1 rfl u).2) op1
  have mv := move_key E (E.xa k.rho) a ka k.rho rfl k.s d d l fun u hu => by
    rw [v u hu, hid_kg r c, hid_tz, vadd_q (by rw [(form_len E a ka (.tz k.rho d) (fun _ _ _ e => by cases e)).2]; exact hu)
      (by unfold tOf; rw [tab_len]; exact hu)]
  obtain ⟨-, v2⟩ := short_true hR (fun u => (ft _ e2 al2 rfl u).1) op2
  have tp : (form E a ka (.tee V)).p = tab 2 (fun n => a.p (5504 + n)) ++ tab 49 fun l => rowV V a.p l + a.p (5518 + l) := rfl
  have bit : ∀ u, u < 2 → testSum k.s u = 1 := fun u hu => by
    have := v2 u hu
    rw [hid_kg r c, hid_tee, vadd_p (by rw [(form_len E a ka (.tee V) (fun _ _ _ e => by cases e)).1]; show u < 51; omega)
      (by simp only [List.length_append, tab_len]; simp; omega), tp, List.getD_eq_getElem?_getD (l := tab 2 _ ++ _),
      List.getElem?_append_left (by rw [tab_len]; exact hu), ← List.getD_eq_getElem?_getD, tab_getD, if_pos hu] at this
    generalize testSum k.s = F at this ⊢
    match u, hu with
    | 0, _ => simp only [Nat.add_zero, b0] at this ⊢; simp at this; grind
    | 1, _ => simp only [b1] at this ⊢; simp at this; grind
  refine ⟨⟨n, hn, i0, _, d, _, al1 i0 hi0, ?_⟩, bit 0 (by omega), bit 1 (by omega)⟩
  obtain ⟨ρ', t'⟩ := k'
  simp only at ρ kt
  rw [ρ, kt, mv, vq]; rfl
theorem key_at {n m k' d} (hn : n ∈ g.s.lin) (p : h.Parent n m k' d) : KeyAt E k h g k' :=
  let ⟨_, q, j', _, st⟩ := p; (hI.2.key m (lin_parent hI.1 hn p) j' q k' d st).1

variable {n : Nat} {R : Par} {x : Fix} (hb : IsBat g n R x)
include hb
theorem run_bat {i w} (hw : WL E cap h n i w) : ∃ ω t h' cs, g.s.runs[n]? = some (R, ω, t, some x) ∧ R.Ok ∧ h' <:+ h ∧
    cs.take (R.k + 6) = x.cs ∧ LegalForm E h' R n i cs w := by
  obtain ⟨R1, ω, t, x1, h', cs, r, a, b, -, c, d⟩ := run' hI hw
  obtain ⟨-, -, ω', t', r'⟩ := hb
  rw [r] at r'; cases r'
  exact ⟨ω, t, h', cs, r, a, b, c, d⟩
theorem parent_key {h' : VH} {m k' d} (s : h' <:+ h) (p : h'.Parent n m k' d) : KeyAt E k h g k' :=
  key_at hI hb.1 (parent_mono s p)

theorem load' {i ρ K} (hw : WL E cap h n i (.load ρ K)) : ρ = k.rho ∧ K = R.K := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, e, m, k', d, p, rfl⟩ := run_bat hI hb hw
  exact ⟨keyAt_rho (parent_key hI hb s p), e⟩

theorem psi' {i I M} (hw : WL E cap h n i (.psi I M)) :
    Shape I ∧ phNo I < R.nph x.cs ∧ (∀ a ∈ nonces I, a < R.K) ∧
      (∀ i' I' M' v, h.Formed n i' (.psi I' M') v → (I' = I ∧ M' = M) ∨ ∀ c ∈ I, c ∉ I') ∧
      ∀ c ∈ I.dropLast, 32 ≤ c → ∃ i' I' l y, h.Formed n i' (.key I' l y) ⟨[1], []⟩ ∧ c ∈ back I' l := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, sh, pn, lt, -, bk⟩ := run_bat hI hb hw
  refine ⟨sh, by rw [← tk, nph_take]; exact pn, lt, fun i' I' M' v f => ?_, fun c hc h32 => ?_⟩
  · rcases hw with ⟨-, -, -, R1, cs1, -, -, -, -, -, -, u, -⟩ | ⟨v0, f0⟩
    · exact u i' I' M' v f
    · rcases hI.1.legal.two f0 f with e | ⟨h2, -, ⟨-, -, -, R1, cs1, -, -, -, -, -, -, u, -⟩, c2⟩ |
        ⟨h2, -, ⟨-, -, -, R1, cs1, -, -, -, -, -, -, u, -⟩, c2⟩
      · cases e; exact .inl ⟨rfl, rfl⟩
      · exact u i' I' M' v c2
      · rcases u i I M v0 c2 with ⟨a, b⟩ | a
        · exact .inl ⟨a.symm, b.symm⟩
        · exact .inr fun y hy hy' => a y hy' hy
  · obtain ⟨i', I', l, y, f, m⟩ := bk c hc h32
    exact ⟨i', I', l, y, formed_mono s f, m⟩

end E2E.PB.Tr
