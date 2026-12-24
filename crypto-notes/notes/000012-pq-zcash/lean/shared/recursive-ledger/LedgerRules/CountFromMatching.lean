import LedgerRules.OrderTransport
/-! Count and the first clause of PrivOn from one matching that serves all orders, or from that clause and a unique frame. -/
namespace LedgerRules.Criterion
variable {D : Design} {mde : Mode} {P : List Ev → Bool} {L : Leak}
theorem oeq_refl {lt d} : OEq lt lt d d := ⟨rfl, fun _ _ _ _ => ⟨Iff.rfl, rfl⟩⟩
theorem oeq_trans {a b c d e f} (x : OEq a b d e) (y : OEq b c e f) : OEq a c d f :=
  ⟨x.1.trans y.1, fun r s u v => ⟨(x.2 r s u v).1.trans (y.2 r s u v).1, (x.2 r s u v).2.trans (y.2 r s u v).2⟩⟩
theorem good_nm {accts roles} {p r : Play D accts roles} (g : p.good mde P = true) (x : r.x = p.x) (f : fair mde r.w = fair mde p.w) (n : r.named = true) :
    r.good mde P = true := by rw [← g, Play.good, Play.good, f, x, n, (good_fair g).2.2.1, taped, taped, List.reverse_inj.1 x]
theorem named_of [Keys D] {accts roles} {p r : Play D accts roles} (g : p.good mde P = true) (e : r.ms.map Move.input = p.ms.map Move.input) : r.named = true :=
  (named_eq e).trans (good_fair g).2.2.1
variable (D mde P L) in
/-- one matching S serves every play r of p's requests that looks like p -/
def Uniform : Prop := ∀ accts roles (p q : Play D accts roles), p.good mde P = true → q.good mde P = true →
  LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ S, BiU S ∧
  ∀ r : Play D accts roles, r.act = p.act → r.good mde P = true → OEq p.lt r.lt (p.seen 0) (r.seen 0) →
    ∀ lt, StrictTotal lt → OrdPair r.lt lt (C2 S) → ∃ r' : Play D accts roles, r'.lt = lt ∧ r'.act = q.act ∧ r'.x = q.x ∧
      r'.good mde P = true ∧ PR (C2 S) (r.seen 0) (r'.seen 0)
variable (D mde P) in
/-- requests and looks fix the frame -/
def Unique : Prop := ∀ accts roles (p r : Play D accts roles), p.good mde P = true → r.good mde P = true → r.act = p.act →
  OEq p.lt r.lt (p.seen 0) (r.seen 0) → r.seen 0 = p.seen 0
theorem pr_back {S} (u : BiU S) {d e} (h : PR (C2 S) d e) : d = dmap (back S) e := by
  induction h with
  | w c => rw [dmap, back_eq u c]
  | n | nil => rfl
  | cons _ _ i j => rw [dmap, ← i, ← j]
  | set _ i => rw [dmap, ← i]
theorem Uniform.fr (h : Uniform D mde P L) {accts roles} {p q : Play D accts roles} (g : p.good mde P = true) (g' : q.good mde P = true)
    (l : LeakEq (L roles p.x) (L roles q.x)) (e : OEq p.lt q.lt (p.seen 1) (q.seen 1)) : ∃ S, BiU S ∧
    ∀ r : Play D accts roles, r.act = p.act → r.good mde P = true → OEq p.lt r.lt (p.seen 0) (r.seen 0) →
      ∃ d, Fr mde P L p q d ∧ PR (C2 S) (r.seen 0) d := by
  obtain ⟨S, u, k⟩ := h accts roles p q g g' l e
  refine ⟨S, u, fun r a b c => ?_⟩
  obtain ⟨r', e1, e2, e3, e4, m⟩ := k r a b c _ (pull_ord r.ord (back S)) (pull_ord2 u)
  exact ⟨_, ⟨r', e2, e4, congrArg _ e3, oeq_trans c (oeq_of u (e1 ▸ pull_ord2 u) m), rfl⟩, m⟩
theorem Uniform.count (h : Uniform D mde P L) : Count D mde P L := fun _ _ p q g g' l e => by
  obtain ⟨S, u, k⟩ := h.fr g g' l e
  have f : ∀ d, Fr mde P L p p d → Fr mde P L p q (dmap (back (flip S)) d) ∧ d = dmap (back S) (dmap (back (flip S)) d) := by
    rintro _ ⟨r, a, b, _, c, rfl⟩
    obtain ⟨d, x, m⟩ := k r a b c
    rw [← pr_back u.flip (m.flip.mono fun _ _ _ _ z => Cl.flip z)]; exact ⟨x, pr_back u m⟩
  exact ⟨_, fun d x => (f d x).1, fun d d' x y e => by rw [(f d x).2, (f d' y).2, e]⟩
theorem Uniform.priv (h : Uniform D mde P L) (a : Admit D) (nd : ∀ x, P x = true → noDisk x = true) : PrivOn D mde P L :=
  fun accts roles p q g g' l => ⟨fun e => by
    obtain ⟨S, _, k⟩ := h.fr g g' l e
    obtain ⟨_, ⟨r, x1, x2, x3, x4, _⟩, _⟩ := k p rfl g oeq_refl
    exact ⟨r, x1, x2, x3 ▸ l, x4⟩, a accts roles p q (nd _ (Bool.and_eq_true_iff.1 g).2) (nd _ (Bool.and_eq_true_iff.1 g').2)⟩
theorem Unique.count (u : Unique D mde P) (h : ∀ a r, PrivX D mde P L a r) : Count D mde P L := fun accts roles p q g g' l e => by
  obtain ⟨r, x1, x2, x3, x4⟩ := h accts roles p q g g' l e
  refine ⟨fun _ => r.seen 0, fun _ _ => ⟨r, x1, x2, congrArg _ x3, x4, rfl⟩, ?_⟩
  rintro _ _ ⟨a, a1, a2, _, a3, rfl⟩ ⟨b, b1, b2, _, b3, rfl⟩ _
  rw [u _ _ p a g a2 a1 a3, u _ _ p b g b2 b1 b3]
theorem Unique.sub {A B : List Ev → Bool} (s : Unique D mde A) (m : ∀ x, B x = true → A x = true) : Unique D mde B :=
  have g : ∀ {accts roles} (p : Play D accts roles), p.good mde B = true → p.good mde A = true :=
    fun _ g => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 g).imp_right (m _))
  fun a r p q x y => s a r p q (g p x) (g q y)
end LedgerRules.Criterion
