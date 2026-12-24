import LedgerRules.PassiveMatching
import LedgerRules.PassiveAnchors
import LedgerRules.ReductionClassTest
import LedgerRules.PaymentKeyInputs
import LedgerRules.AdmissibilityClause
/-! The static part of PasParts from pasF, for any leak that gives HK. -/
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits PaymentKeys LedgerRules.Priv LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {g : CoreLeakView.Dial}
theorem lr_all2 {α β : Type} {Q : α → β → Prop} {l l'} (h : Priv.All2 Q l l') : LR Q l l' := by
  induction h with | nil => exact lr_nil | cons a _ i => exact lr_cons.2 ⟨a, i⟩
theorem pas_part (D : DialOk g P) {accts roles} {p q : KP P two R accts roles} {G : KP P two R accts roles → Prop}
    (f : ∀ r, G r → Fol accts roles g r.w) (a : G p) (b : G q) (k : p.w.hkeys = []) (k' : q.w.hkeys = []) (h : HK g roles p.x q.x) :
    ∃ S, BiU S ∧ LR (DP fun a b => C2 S a b ∨ ∃ l, a = .h DomainTagNumber.an l) p.w.view q.w.view ∧
      ∀ r r' : KP P two R accts roles, G r → G r' → r.x = p.x → r'.x = q.x → DeliverySim.Same r.w p.w → DeliverySim.Same r'.w q.w →
        OrdPair r.lt r'.lt (C2 S) → LR (DP (C2 S)) r.w.view r'.w.view := by
  obtain ⟨S, u, s⟩ := pasF D (f p a) (f q b) ⟨k.trans k'.symm, by rw [k]; exact nofun⟩ h
  refine ⟨S, u, (lr_all2 (s _ _ _ _ (f p a) (f q b) rfl rfl (fun _ y e => ⟨y, e, rfl, rfl, rfl, rfl⟩) fun _ y e => ⟨y, e, rfl, rfl, rfl, rfl⟩).1).mono
    fun _ _ _ _ d => d.mono fun _ _ _ => Or.imp_right fun ⟨_, _, e, _⟩ => ?_, fun r r' c c' x x' m m' o =>
    lr_all2 ((s _ _ _ _ (f r c) (f r' c') (List.reverse_inj.1 x) (List.reverse_inj.1 x') m m').2 r.ord r'.ord o).2⟩
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
  cases e; exact ⟨_, rfl⟩
/-- what the twin run and the world-level conditions give on a class B -/
structure Twins (P two R g) (mde : Mode) (B : List Ev → Bool) : Prop where
  cls : ∀ x, B x = true → calm x = true ∧ noHk x = true ∧ pasv x = true
  eq : ∀ accts roles (p r : KP P two R accts roles), p.good mde B = true → r.act = p.act → r.x = p.x ∧ (r.named = true → r.good mde B = true) ∧ DeliverySim.Same r.w p.w ∧
    ∀ (j : Nat) e, p.x[j]? = some e → ordEv e = true → ow (ent r j) = ow (ent p j)
  ex : ∀ accts roles (p : KP P two R accts roles), p.good mde B = true → ∀ lt, StrictTotal lt →
    ∃ r : KP P two R accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input
  fol : ∀ accts roles (p : KP P two R accts roles), p.good mde B = true → Fol accts roles g p.w
theorem Twins.sub {mde A B} (t : Twins P two R g mde A) (m : ∀ x, B x = true → A x = true) : Twins P two R g mde B :=
  have up : ∀ {accts roles} {p : KP P two R accts roles}, p.good mde B = true → p.good mde A = true :=
    fun g => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 g).imp_right (m _))
  ⟨fun x h => t.cls x (m x h), fun a r p q h e => let ⟨x, y, z⟩ := t.eq a r p q (up h) e
    ⟨x, fun n => Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 (y n)).1, x ▸ (Bool.and_eq_true_iff.1 h).2⟩, z⟩,
   fun a r p h => t.ex a r p (up h), fun a r p h => t.fol a r p (up h)⟩
theorem calm_disk {x} (h : calm x = true) : noDisk x = true := List.all_eq_true.2 fun e m => by
  have := List.all_eq_true.1 h e m; split
  · cases this
  · rfl
theorem Twins.law {mde B} {L : Leak} (t : Twins P two R g mde B) (D : DialOk g P)
    (hk : ∀ C x y, B x = true → B y = true → x.length = y.length → LeakEq (L C x) (L C y) → HK g C x y) :
    PrivOn (design P two R) mde B L ∧ Count (design P two R) mde B L := by
  have k : PkO P two R := pkO_K (by rw [D.lay.2.2]; rfl)
  have nk : ∀ {accts roles} (p : KP P two R accts roles), p.good mde B = true → p.w.hkeys = [] := fun p h =>
    let c := t.cls _ (Bool.and_eq_true_iff.1 h).2; (k _ _ p c.1 c.2.1).1
  have u : Uniform (design P two R) mde B L := PasParts.uniform (Same := fun r p => DeliverySim.Same r.w p.w) ⟨k, fun x h => ⟨(t.cls x h).1, (t.cls x h).2.1⟩, fun _ _ _ => lens.2, t.eq, t.ex,
    fun a r p q h h' l n => pas_part D (t.fol a r) h h' (nk p h) (nk q h')
      (hk _ _ _ (Bool.and_eq_true_iff.1 h).2 (Bool.and_eq_true_iff.1 h').2 (by rw [lens.1, lens.1, n]) l)⟩
  exact ⟨u.priv (admit_K D.lay.2.2) fun x h => calm_disk (t.cls x h).1, u.count⟩
/-- Whole runs: equal leaks and no word written give alike views, with no premise on earlier views. -/
def Whole (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles),
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → p.ms.length = q.ms.length →
  (∀ m ∈ p.ms, m.input = .nil) → (∀ m ∈ q.ms, m.input = .nil) →
  ∃ r : Play D accts roles, r.act = q.act ∧ r.x = q.x ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0)
theorem Twins.whole {mde B} {L : Leak} (t : Twins P two R g mde B) (D : DialOk g P)
    (hk : ∀ C x y, B x = true → B y = true → x.length = y.length → LeakEq (L C x) (L C y) → HK g C x y) : Whole (design P two R) mde B L := by
  intro a C p q h h' l n i i'
  have nk : ∀ p : KP P two R a C, p.good mde B = true → p.w.hkeys = [] := fun p h =>
    let c := t.cls _ (Bool.and_eq_true_iff.1 h).2; (pkO_K (by rw [D.lay.2.2]; rfl) _ _ p c.1 c.2.1).1
  obtain ⟨S, u, _, s⟩ := pas_part D (t.fol a C) h h' (nk p h) (nk q h')
    (hk _ _ _ (Bool.and_eq_true_iff.1 h).2 (Bool.and_eq_true_iff.1 h').2 (by rw [lens.1, lens.1, n]) l)
  obtain ⟨r, e, b, c⟩ := t.ex a C q h' _ (pull_ord p.ord (back S))
  obtain ⟨x, gd, sm, _⟩ := t.eq a C q r h' b
  have o : OrdPair p.lt r.lt (C2 S) := e ▸ pull_ord2 u
  refine ⟨r, b, x, oeq_of u o (.cons ?_ (pr_list.2 ((s p r h (gd (named_of h' c)) rfl x (t.eq a C p p h rfl).2.2.1 sm o).map fun _ _ => wire_pr r.ord o)))⟩
  rw [List.append_nil, List.append_nil, c]
  refine pr_list.2 ⟨by simpa using n, fun k _ _ v w => ?_⟩
  obtain ⟨_, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? v); obtain ⟨_, m', rfl⟩ := List.mem_map.1 (List.mem_of_getElem? w)
  rw [i _ m, i' _ m']; exact .nil
/-- under the recursive design's leak; under L0, the anchor's block, repeats of bytes and served ranges; under L0 and the anchor's block -/
theorem Twins.three {mde B} (t : Twins P two R g mde B) (D : DialOk g P) (d : DOk g) (dc) :
    let Law B L := (PrivOn (design P two R) mde B L ∧ Count (design P two R) mde B L) ∧ Whole (design P two R) mde B L
    Law B (leakK g) ∧ Law (fun x => B x && corBase g dc x) (leakC g dc) ∧
    Law (fun x => B x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have f := fun {B L} (t : Twins P two R g mde B) hk => And.intro (t.law (L := L) D hk) (t.whole D hk)
  ⟨f t fun _ _ _ _ _ _ => kk_of_iso d, f (t.sub fun _ h => (Bool.and_eq_true_iff.1 h).1)
    fun _ _ _ a b n => by simp only [Bool.and_eq_true] at a b; exact hk_of_C d a.2 b.2 (hbit_pasv (t.cls _ a.1).2.2 (t.cls _ b.1).2.2 n),
   f (t.sub fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1.1) fun _ _ _ a b n => by
    simp only [Bool.and_eq_true] at a b; exact hk_of_A d a.1.2 b.1.2 (hbit_pasv (t.cls _ a.1.1).2.2 (t.cls _ b.1.1).2.2 n) a.2 b.2⟩
end LedgerRules.Criterion
