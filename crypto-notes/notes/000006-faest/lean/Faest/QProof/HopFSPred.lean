import Faest.QProof.Games
import Faest.Proof.SoundFinal
import Faest.Proof.SoundStep
/-! The monotone predicate of the QROM soundness proof and its step bound. -/
namespace Faest
namespace Ctx
variable {C : Ctx}

/-- A collision, or a chain that ends in a first bad challenge. -/
def FS0 (C : Ctx) (top : C.Top) (pk : PK C.P) (G : C.F04) (H : C.F5) (c : Cache C.P.M) : Prop :=
  ¬ C.Guard c ∨
  (∃ ch1 z T, C.Link1 c ch1 z T ∧ ¬ C.Good1 ((C.famOf G z T).resp H) ch1) ∨
  (∃ ch2 y z T, C.Link2 c ch2 y ∧ C.Link1 c y.ch1 z T ∧ ¬ C.Good2 top pk ((C.famOf G z T).resp H) y ch2) ∨
  (∃ (x : Msg3 C) (a : C.Ans), ∃ y z T, ((⟨.H23, x.bits⟩ : Query), a) ∈ c ∧ C.Link2 c x.ch2 y ∧ C.Link1 c y.ch1 z T ∧
    C.Good1 ((C.famOf G z T).resp H) y.ch1 ∧ C.Good2 top pk ((C.famOf G z T).resp H) y x.ch2 ∧
    C.grindOk (a.setWidth _) = true ∧
    C.Acc pk ((C.famOf G z T).resp H) y x ((a.setWidth C.P.lam).setWidth _))

variable {top : C.Top} {pk : PK C.P} {G : C.F04} {H : C.F5}

theorem Link1.sub {c c' : Cache C.P.M} (hs : ∀ e ∈ c, e ∈ c') (he : Ext c c') {ch z T}
    (h : C.Link1 c ch z T) : C.Link1 c' ch z T :=
  let ⟨⟨a, ha, e⟩, ht⟩ := h; ⟨⟨a, hs _ ha, e⟩, ht.ext he⟩

theorem Link2.sub {c c' : Cache C.P.M} (hs : ∀ e ∈ c, e ∈ c') {ch y}
    (h : C.Link2 c ch y) : C.Link2 c' ch y :=
  let ⟨a, ha, e⟩ := h; ⟨a, hs _ ha, e⟩

theorem noColl_sub {m t n} {c c' : Cache m} (hs : ∀ e ∈ c, e ∈ c') (h : NoColl t n c') : NoColl t n c :=
  fun e he e' he' => h e (hs e he) e' (hs e' he')

theorem FS0.sub {c c' : Cache C.P.M} (hs : ∀ e ∈ c, e ∈ c') (he : Ext c c')
    (h : C.FS0 top pk G H c) : C.FS0 top pk G H c' := by
  rcases h with h | ⟨ch, z, T, l, b⟩ | ⟨ch, y, z, T, l2, l1, b⟩ | ⟨x, a, y, z, T, m, l2, l1, r⟩
  · exact Or.inl fun g => h ⟨noColl_sub hs g.1, noColl_sub hs g.2.1, noColl_sub hs g.2.2⟩
  · exact Or.inr (Or.inl ⟨ch, z, T, l.sub hs he, b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ch, y, z, T, l2.sub hs, l1.sub hs he, b⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, a, y, z, T, hs _ m, l2.sub hs, l1.sub hs he, r⟩))

theorem noColl_cons {m t n} {c : Cache m} {q : Query} {a} (h : NoColl t n c)
    (hb : q.tag = t → ¬ HitAns t n a c) : NoColl t n ((q, a) :: c) := by
  intro e he e' he' ht ht' hv
  rcases List.mem_cons.1 he with rfl | g <;> rcases List.mem_cons.1 he' with rfl | g'
  · rfl
  · exact absurd ⟨e', g', ht', hv.symm⟩ (hb ht)
  · exact absurd ⟨e, g, ht, hv⟩ (hb ht')
  · exact h e g e' g' ht ht' hv

theorem fs_step (hC : C.OK) (hpk : ∀ k, C.validKey pk k = false) {c : Cache C.P.M} {q : Query} {a}
    (hq : c.lookup q = none) (h0 : ¬ C.FS0 top pk G H c) (h : C.FS0 top pk G H ((q, a) :: c)) :
    C.bad top pk G H q a c := by
  apply Classical.byContradiction; intro hb
  have g : C.Guard c := Classical.byContradiction fun hn => h0 (Or.inl hn)
  have g' : C.Guard ((q, a) :: c) :=
    ⟨noColl_cons g.1 fun ht hh => hb (by unfold bad; rw [ht]; exact Or.inl hh),
     noColl_cons g.2.1 fun ht hh => hb (by unfold bad; rw [ht]; exact Or.inl hh),
     noColl_cons g.2.2 fun ht hh => hb (by unfold bad; rw [ht]; exact Or.inl hh)⟩
  have L1 : ∀ {ch z T}, C.Link1 ((q, a) :: c) ch z T → C.Link1 c ch z T ∨
      (q = ⟨.H21, z.bits⟩ ∧ a.setWidth _ = ch ∧ C.IsTree c z.com T) := by
    rintro ch z T ⟨⟨a1, m, e⟩, ht⟩
    rcases List.mem_cons.1 m with m | m
    · cases m
      exact Or.inr ⟨rfl, e, ht.of_cons (by simp)⟩
    · refine Or.inl ⟨⟨a1, m, e⟩, ?_⟩
      by_cases t1 : q.tag = .H1
      · have : C.HasTree c z.com := Classical.byContradiction fun hn => hb (by
          unfold bad; rw [t1]; exact Or.inr ⟨g.1, z, ⟨a1, m⟩, hn, ⟨T, ht⟩⟩)
        obtain ⟨T', hT'⟩ := this
        have := (hT'.ext (Ext.cons hq a)).unique hC.params g'.1 ht
        exact this ▸ hT'
      · exact ht.of_cons t1
  have L2 : ∀ {ch y}, C.Link2 ((q, a) :: c) ch y → C.Link2 c ch y ∨
      (q = ⟨.H22, y.bits⟩ ∧ a.setWidth _ = ch) := by
    rintro ch y ⟨a1, m, e⟩
    rcases List.mem_cons.1 m with m | m
    · cases m; exact Or.inr ⟨rfl, e⟩
    · exact Or.inl ⟨a1, m, e⟩
  have P1 : ∀ {ch y z T}, C.Link2 c ch y → C.Link1 ((q, a) :: c) y.ch1 z T → C.Link1 c y.ch1 z T := by
    rintro ch y z T ⟨a2, m, _⟩ l1
    rcases L1 l1 with l | ⟨rfl, e, _⟩
    · exact l
    · exact absurd (Or.inr (Or.inl ⟨_, m, rfl, by rw [e]; exact (isPrefixOf_z2 ..).2 rfl⟩)) hb
  rcases h with h | ⟨ch, z, T, l, b⟩ | ⟨ch, y, z, T, l2, l1, b⟩ | ⟨x, a3, y, z, T, m, l2, l1, r⟩
  · exact h g'
  · rcases L1 l with l | ⟨rfl, e, ht⟩
    · exact h0 (Or.inr (Or.inl ⟨ch, z, T, l, b⟩))
    · exact hb (Or.inr (Or.inr ⟨g.1, z, T, rfl, ht, by rw [e]; exact b⟩))
  · rcases L2 l2 with l2 | ⟨rfl, e⟩
    · exact h0 (Or.inr (Or.inr (Or.inl ⟨ch, y, z, T, l2, P1 l2 l1, b⟩)))
    · rcases L1 l1 with l | ⟨e', _⟩
      · exact hb (Or.inr (Or.inr ⟨g, y, z, T, rfl, l, by rw [e]; exact b⟩))
      · cases e'
  · rcases List.mem_cons.1 m with m' | m'
    · cases m'
      rcases L2 l2 with l2 | ⟨e', _⟩
      · exact hb ⟨g, x, y, z, T, rfl, l2, P1 l2 l1, r.1, r.2.1, r.2.2.1,
          ⟨hpk _, fun _ _ _ _ _ => hpk _⟩, r.2.2.2⟩
      · cases e'
    · rcases L2 l2 with l2 | ⟨rfl, e⟩
      · exact h0 (Or.inr (Or.inr (Or.inr ⟨x, a3, y, z, T, m', l2, P1 l2 l1, r⟩)))
      · exact hb (Or.inr (Or.inl ⟨(⟨.H23, x.bits⟩, a3), m', rfl, by rw [e]; exact (isPrefixOf_z3 ..).2 rfl⟩))

theorem bad3_seven (hC : C.OK) (hcs : C.CSOK top) (hpk : ∀ k, C.validKey pk k = false) (inp)
    (c : Cache C.P.M) : avg (fun a => ind (C.Bad3 top pk G H inp a c)) ≤ 7 / 2 ^ C.P.lam := by
  have hl := step_two_pow_pos C.P.lam
  refine avg_ind_le_of_exists (step_div_nn (by decide) hl) ?_
  rintro ⟨_, hg, x, y, z, T, hx, h2, h1, g1, g2, _⟩
  have c1 := claim1 hC hcs pk c (famOf_length G z T) H g1 g2
  have z0 : (lsum (List.range C.P.tau) fun i => lsum (Enum.elems : List C.Chal) fun δ =>
      ind (C.InZ pk c (C.famOf G z T) y.d ((C.famOf G z T).o i) δ ∧
        C.Acc pk ((C.famOf G z T).resp H) y x δ)) = 0 := by
    rw [lsum_congr (g := fun _ => 0), lsum_zero]
    intro i _
    rw [lsum_congr (g := fun _ => 0), lsum_zero]
    intro δ _
    exact ind_false fun h => by have := h.1.1; rw [hpk] at this; cases this
  rw [z0] at c1
  have c2 := chal_count hC.params fun δ => C.InU pk c (C.famOf G z T) y.d δ ∧
    C.Acc pk ((C.famOf G z T).resp H) y x δ
  refine Rat.le_trans (Rat.le_trans (avg_mono fun a => ind_mono ?_) c2) ?_
  · rintro ⟨_, x', y', z', T', hx', h2', h1', _, _, h⟩
    have ex : x = x' := Msg3.bits_inj (hx.symm.trans hx')
    subst ex
    have ey : y = y' := h2.unique hg h2'
    subst ey
    obtain ⟨rfl, rfl⟩ := h1.unique hC.params hg h1'
    exact h
  · exact div_le_div_right' (Rat.le_of_lt hl) (by grind)

/-- The chance that a fresh answer at a point with tag `t` is bad, for caches of length at most `n`. -/
def fsDelta (C : Ctx) (n : Rat) : Tag → Rat
  | .H1 => 3 * n / 2 ^ (2 * C.P.lam)
  | .H21 => (1 + ((C.P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) * 2 ^ (3 * C.P.nD) / 2 ^ (4 * C.P.lam)
      + 2 * n / 2 ^ (8 * C.P.lam + 64)
  | .H22 => (1 + 1 / 2 ^ 38) / 2 ^ C.P.lam + 2 * n / 2 ^ (3 * C.P.lam + 64)
  | .H23 => 7 / 2 ^ C.P.lam
  | _ => 0

theorem count_div_le {m} (t : Tag) {c : Cache m} {n : Nat} (h : c.length ≤ n) (k : Nat) :
    (count t c : Rat) / 2 ^ k ≤ n / 2 ^ k :=
  div_le_div_right' (Rat.le_of_lt (step_two_pow_pos k))
    (Rat.natCast_le_natCast.2 (Nat.le_trans List.countP_le_length h))

theorem bad_avg (hC : C.OK) (hcs : C.CSOK top) (hpk : ∀ k, C.validKey pk k = false) {c : Cache C.P.M}
    (hk : KeysNodup c) {n : Nat} (hn : c.length ≤ n) {q : Query} (hq : c.lookup q = none) :
    avg (fun a => ind (C.bad top pk G H q a c)) ≤ C.fsDelta n q.tag := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  obtain ⟨t, x⟩ := q
  cases t <;> simp only [bad, fsDelta]
  case H1 =>
    have a1 := hitAns_bound (m := C.P.M) (n := 2 * C.P.lam) (by unfold Params.M; omega) .H1 c
    have a2 := late_bound hC.params hk (q := ⟨.H1, x⟩) rfl hq
    have b1 := count_div_le .H1 hn (2 * C.P.lam)
    have b2 := count_div_le .H21 hn (2 * C.P.lam)
    have b3 := step_div_nn n0 (step_two_pow_pos (2 * C.P.lam))
    have := avg_ind_or_le (fun a => HitAns .H1 (2 * C.P.lam) a c) (fun a => C.Late ⟨.H1, x⟩ a c)
    rw [Rat.div_def] at *
    grind
  case H21 =>
    have a1 := hitAns_bound (m := C.P.M) (n := 8 * C.P.lam + 64) (Nat.le_refl _) .H21 c
    have a2 := hitPre_bound (m := C.P.M) (n := 8 * C.P.lam + 64) (Nat.le_refl _) .H22 c
    have a3 := bad1_bound hC G H x c
    have b1 := count_div_le .H21 hn (8 * C.P.lam + 64)
    have b2 := count_div_le .H22 hn (8 * C.P.lam + 64)
    have := avg_ind_or_le (fun a => HitAns .H21 (8 * C.P.lam + 64) a c)
      (fun a => HitPre .H22 (8 * C.P.lam + 64) a c ∨ C.Bad1 G H x a c)
    have := avg_ind_or_le (fun a => HitPre .H22 (8 * C.P.lam + 64) a c) (fun a => C.Bad1 G H x a c)
    unfold epsV at a3
    simp only [Rat.div_def] at *
    grind
  case H22 =>
    have a1 := hitAns_bound (m := C.P.M) (n := 3 * C.P.lam + 64) (by unfold Params.M; omega) .H22 c
    have a2 := hitPre_bound (m := C.P.M) (n := 3 * C.P.lam + 64) (by unfold Params.M; omega) .H23 c
    have a3 := bad2_bound hC hcs pk G H x c
    have b1 := count_div_le .H22 hn (3 * C.P.lam + 64)
    have b2 := count_div_le .H23 hn (3 * C.P.lam + 64)
    have := avg_ind_or_le (fun a => HitAns .H22 (3 * C.P.lam + 64) a c)
      (fun a => HitPre .H23 (3 * C.P.lam + 64) a c ∨ C.Bad2 top pk G H x a c)
    have := avg_ind_or_le (fun a => HitPre .H23 (3 * C.P.lam + 64) a c) (fun a => C.Bad2 top pk G H x a c)
    unfold epsZK at a3
    simp only [Rat.div_def] at *
    grind
  case H23 => exact bad3_seven hC hcs hpk x c
  all_goals simp only [ind_false not_false, avg_zero]; exact Rat.le_refl

/-- The tags that are recorded. -/
def fsT (q : Query) : Bool := q.tag = .H1 || q.tag = .H21 || q.tag = .H22 || q.tag = .H23

def gOf (C : Ctx) (F : Fn C.P.M) : C.F04 := fun x => F (C.enc04 x)
def h5Of (C : Ctx) (F : Fn C.P.M) : C.F5 := fun x => F (C.enc5 x)

/-- The monotone closure of `FS0`. -/
def FS (C : Ctx) (top : C.Top) (pk : PK C.P) (F : Fn C.P.M) (c : Cache C.P.M) : Prop :=
  ∃ c', KeysNodup c' ∧ (∀ e ∈ c', e ∈ c ∧ fsT e.1 = true) ∧ C.FS0 top pk (C.gOf F) (C.h5Of F) c'

theorem FS.mono {F} {c c' : Cache C.P.M} (hs : ∀ e ∈ c, fsT e.1 = true → e ∈ c') (h : C.FS top pk F c) :
    C.FS top pk F c' :=
  let ⟨d, k, s, p⟩ := h; ⟨d, k, fun e he => ⟨hs e (s e he).1 (s e he).2, (s e he).2⟩, p⟩

theorem FS.nil {F} : ¬ C.FS top pk F [] := by
  rintro ⟨d, _, s, p⟩
  have : d = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => nomatch (s e he).1
  subst this
  rcases p with h | ⟨_, _, _, ⟨⟨_, m, _⟩, _⟩, _⟩ | ⟨_, _, _, _, ⟨_, m, _⟩, _⟩ | ⟨_, _, _, _, _, m, _⟩
  · exact h ⟨(fun _ he => nomatch he), (fun _ he => nomatch he), (fun _ he => nomatch he)⟩
  all_goals cases m

theorem FS.congr {F F' : Fn C.P.M} (h : ∀ q, ¬ fsT q = true → F q = F' q) (c) :
    C.FS top pk F c ↔ C.FS top pk F' c := by
  have e1 : C.gOf F = C.gOf F' := funext fun x => h _ (by cases x <;> simp [enc04, fsT])
  have e2 : C.h5Of F = C.h5Of F' := funext fun x => h _ (by simp [enc5, fsT])
  unfold FS; rw [e1, e2]

theorem FS.of_nodup {F} {c : Cache C.P.M} (hk : KeysNodup c) (h : C.FS top pk F c) :
    C.FS0 top pk (C.gOf F) (C.h5Of F) c :=
  let ⟨_, _, s, p⟩ := h
  p.sub (fun e he => (s e he).1) fun _ _ hl => hk.lookup_of_mem (s _ (mem_of_lookup hl)).1

theorem FS.step (hC : C.OK) (hcs : C.CSOK top) (hpk : ∀ k, C.validKey pk k = false) {F} {c : Cache C.P.M}
    (hk : KeysNodup c) (hT : ∀ e ∈ c, fsT e.1 = true) {n : Nat} (hn : c.length ≤ n) {q : Query}
    (hq : c.lookup q = none) (h0 : ¬ C.FS top pk F c) :
    avg (fun a => ind (C.FS top pk F ((q, a) :: c))) ≤ C.fsDelta n q.tag :=
  Rat.le_trans (avg_mono fun a => ind_mono fun h => fs_step hC hpk hq
    (fun p => h0 ⟨c, hk, fun e he => ⟨he, hT e he⟩, p⟩) (h.of_nodup (hk.cons hq a)))
    (bad_avg hC hcs hpk hk hn hq)

end Ctx
end Faest
