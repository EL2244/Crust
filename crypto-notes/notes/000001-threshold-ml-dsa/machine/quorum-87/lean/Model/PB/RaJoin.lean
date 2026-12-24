import Model.PB.RaStep
import Model.PB.HistF
namespace E2E.PB.Ra
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

def Jp (h : VH) (n : Nat) (i : Id) : Prop := ∃ p, h.Joined n i (some p)
def Pp (h : VH) (n : Nat) (i : Id) : Prop := ∃ cs, h.Passed n i cs
theorem ite_of {α : Type} {p : Prop} {inst : Decidable p} {a b c : α} (h1 : p → c = a) (h2 : ¬ p → c = b) :
    c = @ite _ p inst a b := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›
variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} (B : Base E cap k j h g)
include B

theorem par_of {n : Nat} {R ω t fx} (l : g.s.runs[n]? = some (R, ω, t, fx)) : h.pars[n]? = some R := by
  rw [← B.pars, List.getElem?_map, l]; rfl
theorem run_of {n : Nat} {R} (l : h.pars[n]? = some R) : ∃ ω t fx, g.s.runs[n]? = some (R, ω, t, fx) := by
  rw [← B.pars, List.getElem?_map, Option.map_eq_some_iff] at l
  obtain ⟨⟨R', ω, t, fx⟩, a, rfl⟩ := l; exact ⟨ω, t, fx, a⟩
theorem loaded {n : Nat} {R ω t fx} (l : g.s.runs[n]? = some (R, ω, t, fx)) (hk : R.kind ≠ .keygen) {i} (hi : i ∈ R.S)
    (jn : (t.join i).isSome) : Jp h n i ∧ (g.s.v.key n i).Len (3968, 1792) := by
  obtain ⟨src, c⟩ := (B.join n R ω t fx l i).1.1 jn
  obtain ⟨R', a, _, _, d⟩ := joined_facts B.legal c
  rw [par_of B l] at a; cases a
  rw [if_neg (by simp [hk, hi])] at d
  obtain ⟨p, m, j', k', d, _, rfl, e, _⟩ := d
  obtain ⟨_, _, _, f⟩ := B.store _ _ _ _ _ e
  exact ⟨⟨p, c⟩, by rw [(B.key n i).1 p c, f]; exact stored_len _ _ _⟩
theorem lin_nil (e : g.s.nk = j) : g.s.lin = [] := List.eq_nil_iff_forall_not_mem.2 fun n hn => by
  obtain ⟨n0, a, _⟩ := (B.lin n).1 hn
  have := (List.getElem?_eq_some_iff.1 a).1
  have := B.nk; omega
theorem pre_of_base (n : Nat) : Pre j (Jp h) (Pp h) g n := by
  refine ⟨fun R ω t fx l => ?_, lin_nil B⟩
  have pr := par_of B l
  have np : fx = none → R.kind ≠ .reshare → ∀ i, ¬ Pp h n i := fun a b i ⟨cs, c⟩ => by
    have := ((B.fix n R ω t fx l).2.1 b).2 ⟨i, cs, c⟩
    rw [a] at this; cases this
  refine ⟨B.ok R (List.mem_of_getElem? pr), B.eng n R ω t fx l, fun i => (B.join n R ω t fx l i).2,
    fun a i hi jn => loaded B l (by rw [a]; decide) hi jn, np, fun a b => ⟨fun c => ?_, fun i ⟨p, c⟩ => ?_⟩,
    fun i ⟨cs, c⟩ => ((B.pass n R ω t fx l i cs).1 c).1⟩
  · obtain ⟨n0, d, e⟩ := (B.lin n).1 c
    obtain rfl := root_of_keygen B.legal e pr b
    obtain ⟨⟨i, cs, f⟩, _⟩ := mem_firsts.1 (List.mem_of_getElem? d)
    exact np a (by rw [b]; decide) i ⟨cs, f⟩
  · obtain ⟨R', _, _, _, _, _, d, e, _⟩ := joined_src B.legal c
    rw [pr] at d; cases d; exact e b

theorem join_link {s : SSt} (L : LinkS k (Jp h) (Pp h) s g) {n i l kn src} (hq : Legal E h cap (.join n i l kn src)) :
    LinkS k (fun m i' => Jp h m i' ∨ (m = n ∧ i' = i ∧ ∃ p, src = some p)) (Pp h)
      { s with v := { s.v with key := upd2 s.v.key n i (loadKey s src) } } { g with s := joinS g.s n i src } ∧
    Pre j (fun m i' => Jp h m i' ∨ (m = n ∧ i' = i ∧ ∃ p, src = some p)) (Pp h) { g with s := joinS g.s n i src } n := by
  obtain ⟨R, pr, hi, hc, nj, hs⟩ := hq.2.2.2
  obtain ⟨ω, t', fx', l1⟩ := run_of B pr
  have P := pre_of_base B n
  have eo := B.eng n R ω t' fx' l1
  have ni : ¬ (t'.join i).isSome := fun c => by obtain ⟨x, c⟩ := (B.join n R ω t' fx' l1 i).1.1 c; exact nj x c
  have np : ∀ i', ¬ Pp h n i' := fun i' ⟨cs, c⟩ => by
    have := ((B.pass n R ω t' fx' l1 i' cs).1 c).2.2.1
    have := stop_ge R i'
    exact ni (eo.all i' ((B.pass n R ω t' fx' l1 i' cs).1 c).2.1.2 (by omega) i (List.mem_filter.2 ⟨hi, by simp [hc]⟩)).1
  have fn : fx' = none := by
    by_cases a : R.kind = .reshare
    · exact (B.fix n R ω t' fx' l1).1 a
    · cases fx' with
      | none => rfl
      | some y => obtain ⟨i', c⟩ := ((B.fix n R ω t' _ l1).2.1 a).1 rfl; exact absurd c (np i')
  have lm : ∀ m, m ∈ (joinS g.s n i src).lin ↔ m ∈ g.s.lin ∨ (m = n ∧ ∃ p, src = some p ∧ p ∈ g.s.disks) := fun m => by
    unfold joinS; cases src with
    | none => simp
    | some p => by_cases a : p ∈ g.s.disks <;> simp [a, or_comm]
  have kne : ∀ (v : Nat → Id → Vec) x i', i' ≠ i → upd2 v n i x n i' = v n i' := fun v x i' a => by simp [upd2, upd, a]
  have kn' : ∀ (v : Nat → Id → Vec) x m, m ≠ n → upd2 v n i x m = v m := fun v x m a => by simp [upd2, upd, a]
  have ke : ∀ (v : Nat → Id → Vec) x, upd2 v n i x n i = x := fun v x => by simp [upd2, upd]
  have par : ∀ p, src = some p → ∃ m j' k' d R', h.Stored m j' p k' d ∧ h.pars[m]? = some R' ∧ Follows R R' ∧ down R' j' = i ∧
      R.kind ≠ .keygen ∧ ∀ m' k'' d', h.Parent n m' k'' d' → m' = m := fun p e => by
    by_cases a : R.kind = .keygen ∨ i ∉ R.S
    · rw [if_pos a, e] at hs; cases hs
    · rw [if_neg a] at hs
      obtain ⟨p', m, j', k', d, R', b1, b2, b3, b4, b5, b6⟩ := hs
      rw [e] at b1; cases b1
      exact ⟨m, j', k', d, R', b2, b3, b4, b5, fun c => a (Or.inl c), fun _ _ _ c => (b6 _ _ _ c).1⟩
  have up : ∀ p, src = some p → n ∈ g.s.lin → p ∈ g.s.disks := fun p e c => by
    obtain ⟨m, j', k', d, R', b2, _, _, _, b5, b6⟩ := par p e
    obtain ⟨n0, d1, d2⟩ := (B.lin n).1 c
    cases d2 with
    | self a b => rw [pr] at a; cases a; exact absurd b b5
    | step a b => obtain rfl := b6 _ _ _ a; exact (B.disks p).2 ⟨_, j', k', d, b2, (B.lin _).2 ⟨n0, d1, b⟩⟩
  have dn : ∀ p i', src = some p → p ∈ g.s.disks → Jp h n i' → n ∈ g.s.lin := fun p i' e c ⟨p', a⟩ => by
    obtain ⟨m, j', k', d, R', b2, _, _, _, _, b6⟩ := par p e
    obtain ⟨m', _, _, _, d1, d2⟩ := (B.disks p).1 c
    obtain ⟨rfl, _⟩ := stored_unique B.legal b2 d1
    obtain ⟨_, m2, j2, k2, e2, _, _, _, _, _, f, _⟩ := joined_src B.legal a
    have q : h.Parent n m2 k2 e2 := ⟨i', p', j2, a, f⟩
    obtain rfl := b6 _ _ _ q
    obtain ⟨n0, d3, d4⟩ := (B.lin _).1 d2
    exact (B.lin n).2 ⟨n0, d3, .step q d4⟩
  have lt : n < s.runs.length := by rw [L.len]; exact (List.getElem?_eq_some_iff.1 l1).1
  refine ⟨⟨L.nk, L.kinds, L.len, fun m R' ω' u fy hm => ?_, fun m hm => ?_, L.disk⟩, fun R' ω' u fy hm => ?_, fun e => ?_⟩
  · obtain ⟨u', fy', a1, a2, a3, a4, a5, a6⟩ := L.run m R' ω' u fy hm
    by_cases e : m = n
    · subst e
      rw [l1] at a1; cases a1
      refine ⟨t', fx', l1, a2, fun i' J c => ?_, ?_, fun i' => ?_, fun i' => ?_⟩
      · show J.key = upd2 _ _ _ _ _ _
        rw [kne _ _ _ fun d => ni (by rw [← strip_some a2, ← d, c]; rfl)]; exact a3 i' J c
      · subst fn; exact ⟨a4.1, fun _ _ c => nomatch c⟩
      · refine ite_of (fun x => ?_) fun x => ?_
        · show upd2 s.v.key m i (loadKey s src) m i' = Vec.plus (upd2 g.s.v.key m i (loadKey g.s src) m i') (hk k).vec R.cOld i'
          by_cases c : i' = i
          · subst c
            rw [ke, ke]
            have ⟨p, hp⟩ : ∃ p, src = some p := x.2.elim (fun ⟨p, d⟩ => absurd d (nj _)) fun d => d.2.2
            have d : p ∈ g.s.disks := by
              rcases (lm _).1 x.1 with y | ⟨_, p', y, z⟩
              · exact up p hp y
              · rw [hp] at y; cases y; exact z
            obtain ⟨m', j', k', d', R', b2, b3, b4, b5, _⟩ := par p hp
            obtain ⟨R'', c1, c2, _⟩ := B.store _ _ _ _ _ b2
            rw [b3] at c1; cases c1
            rw [hp]
            show s.v.disk p = (g.s.v.disk p).plus _ _ _
            rw [L.disk p]; unfold G2.disk
            rw [if_pos d, c2]
            exact plus_congr _ _ (b5 ▸ ell_down b4 j') (b5 ▸ ell_down b4 j')
          · have y : Jp h m i' := x.2.resolve_right fun y => c y.2.1
            have z : m ∈ g.s.lin := by
              rcases (lm _).1 x.1 with z | ⟨_, p, z, w⟩
              · exact z
              · exact dn p i' z w y
            rw [kne _ _ _ c, kne _ _ _ c, a5 i', if_pos ⟨z, y⟩]
        · show upd2 s.v.key m i (loadKey s src) m i' = upd2 g.s.v.key m i (loadKey g.s src) m i'
          by_cases c : i' = i
          · subst c
            rw [ke, ke]
            rcases hp : src with _ | p
            · rfl
            · show s.v.disk p = g.s.v.disk p
              rw [L.disk p]; unfold G2.disk
              rw [if_neg fun d => x ⟨(lm _).2 (Or.inr ⟨rfl, p, hp, d⟩), Or.inr ⟨rfl, rfl, p, hp⟩⟩]
          · rw [kne _ _ _ c, kne _ _ _ c, a5 i', if_neg fun y => x ⟨(lm _).2 (Or.inl y.1), Or.inl y.2⟩]
      · rw [if_neg (np i')]; exact (a6 i').trans (if_neg (np i'))
    · have lm' : m ∈ (joinS g.s n i src).lin ↔ m ∈ g.s.lin := by rw [lm]; simp [e]
      have be : bOf k { g with s := joinS g.s n i src } m = bOf k g m := by unfold bOf; simp only [lm']; rfl
      have le : lOf { g with s := joinS g.s n i src } R' m = lOf g R' m := by unfold lOf; simp only [lm']
      refine ⟨u', fy', a1, a2, fun i' J c => ?_, by rw [be, le]; exact a4, fun i' => ?_, fun i' => by rw [be, le]; exact a6 i'⟩
      · show J.key = upd2 _ _ _ _ _ _
        rw [kn' _ _ _ e]; exact a3 i' J c
      · refine ite_of (fun x => ?_) fun x => ?_
        · show upd2 s.v.key n i (loadKey s src) m i' = Vec.plus (upd2 g.s.v.key n i (loadKey g.s src) m i') (hk k).vec R'.cOld i'
          rw [kn' _ _ _ e, kn' _ _ _ e, a5 i', if_pos ⟨lm'.1 x.1, x.2.resolve_right fun y => e y.1⟩]
        · show upd2 s.v.key n i (loadKey s src) m i' = upd2 g.s.v.key n i (loadKey g.s src) m i'
          rw [kn' _ _ _ e, kn' _ _ _ e, a5 i', if_neg fun y => x ⟨lm'.2 y.1, Or.inl y.2⟩]
  · have e : m ≠ n := by have : s.runs.length ≤ m := hm; omega
    refine ⟨?_, (L.rest m hm).2⟩
    show upd2 _ _ _ _ _ = upd2 _ _ _ _ _
    rw [kn' _ _ _ e, kn' _ _ _ e]; exact (L.rest m hm).1
  · have hm' : g.s.runs[n]? = some (R', ω', u, fy) := hm
    rw [l1] at hm'; cases hm'
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := P.run R ω t' fx' l1
    have ne : ∀ i', (t'.join i').isSome → i' ≠ i := fun i' c d => ni (d ▸ c)
    refine ⟨p1, p2, fun i' J c => ?_, fun a i' b c => ⟨Or.inl (p4 a i' b c).1, ?_⟩, p5, fun a b => ⟨fun c => ?_, fun i' c => ?_⟩, p7⟩
    · show J.key = upd2 _ _ _ _ _ _
      rw [kne _ _ _ (ne i' (by rw [c]; rfl))]; exact p3 i' J c
    · show (upd2 _ _ _ _ _ _ : Vec).Len _
      rw [kne _ _ _ (ne i' c)]; exact (p4 a i' b c).2
    · rcases (lm _).1 c with c | ⟨_, p, c, _⟩
      · exact (p6 a b).1 c
      · obtain ⟨_, _, _, _, _, _, _, _, _, d, _⟩ := par p c; exact d b
    · rcases c with c | ⟨_, _, p, c⟩
      · exact (p6 a b).2 i' c
      · obtain ⟨_, _, _, _, _, _, _, _, _, d, _⟩ := par p c; exact d b
  · have l0 := lin_nil B e
    refine List.eq_nil_iff_forall_not_mem.2 fun m c => ?_
    rcases (lm _).1 c with c | ⟨_, p, _, c⟩
    · rw [l0] at c; cases c
    · obtain ⟨_, _, _, _, _, d⟩ := (B.disks p).1 c
      rw [l0] at d; cases d

end E2E.PB.Ra
