import LedgerRules.ByteAdversariesLemmas
/-! From the clauses to the premises of the law. -/
namespace LedgerRules.Law
open LedgerRules.Criterion List
theorem countBox_of {D mde P L accts roles} (h : CountAt D mde P L accts roles) (u : ∀ p r : Play D accts roles, p.good mde P = true → r.good mde P = true → r.act = p.act →
    LeakEq (L roles p.x) (L roles r.x) → OEq p.lt r.lt (p.seen 0) (r.seen 0) → L roles r.x = L roles p.x) : CountBox D mde P L accts roles := fun p q g g' l e =>
  let ⟨f, a, b⟩ := h p q g g' l e
  have k : ∀ d, FrBox mde P L p p d → Fr mde P L p p d := fun _ ⟨r, x, y, z, v⟩ => ⟨r, x, y, u p r g y x z v.1, v⟩
  ⟨f, fun d m => let ⟨r, x, y, z, v⟩ := a d (k d m); ⟨r, x, y, z ▸ l, v⟩, fun d e m n => b d e (k d m) (k e n)⟩
/-- N names the literal leaks: a one-to-one match between worlds, finer than renaming -/
structure Names (P : List Ev → Bool) (C : List Role) (L N : Leak) : Prop where
  iso : ∀ x y, P x = true → P y = true → LeakEq (N C x) (N C y) → LeakEq (L C x) (L C y)
  lit : ∀ x y, P x = true → P y = true → x.map Ev.req = y.map Ev.req → (LeakEq (N C x) (N C y) ↔ L C x = L C y)
theorem countBox_names {D mde P L N accts roles} (h : CountAt D mde P L accts roles) (n : Names P roles L N) : CountBox D mde P N accts roles := fun p q g g' l e =>
  have c : ∀ {p : Play D accts roles}, p.good mde P = true → P p.x = true := fun g => (good_fair g).2.2.2
  let ⟨f, a, b⟩ := h p q g g' (n.iso _ _ (c g) (c g') l) e
  have k : ∀ d, FrBox mde P N p p d → Fr mde P L p p d := fun _ ⟨r, x, y, z, v⟩ => ⟨r, x, y, (n.lit _ _ (c y) (c g) (congrArg (·.1) x)).1 (Obs.Iso.symm z), v⟩
  ⟨f, fun d m => let ⟨r, x, y, z, v⟩ := a d (k d m); ⟨r, x, y, Obs.Iso.trans l (Obs.Iso.symm ((n.lit _ _ (c y) (c g') (congrArg (·.1) x)).2 z)), v⟩, fun d e m n => b d e (k d m) (k e n)⟩
/-- a code of (requests, literal leak), one to one in the leak, is a naming -/
theorem names_code {P C} {L : Leak} (κ : List Ev → Doc Nat → Nat) (i : ∀ r a b, κ r a = κ r b → a = b) (s : ∀ r a r' b, κ r a = κ r' b → LeakEq a b) :
    Names P C L fun C x => .n (κ (x.map Ev.req) (L C x)) := by
  have z : ∀ {a b : Nat}, LeakEq (.n a) (.n b) → a = b := fun {a b} ⟨_, _, h⟩ => by
    simp only [Doc.toObs, Obs.map] at h; generalize p : zig a = u, q : zig b = v at h; cases h; unfold zig at p q; split at p <;> split at q <;> omega
  exact ⟨fun _ _ _ _ h => s _ _ _ _ (z h), fun _ _ _ _ e => ⟨fun h => i _ _ _ (e ▸ z h), fun h => by simp only [e, h]; exact Obs.Iso.refl _⟩⟩
/-- Wire, Loc with Rd empty, the clauses and Flat give the bound for adversaries that write nothing -/
theorem Exp.quietNoWrite {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a} {X : Exp W A} {w' L n M N} {e : Code W G a} (ok : X.Ok)
    (cnt : CountAt X.D X.mde X.P L X.accts X.roles) (b : X.Byte e n M N) (b' : (X.other w').Byte e n M N) (rd : ∀ d x, ¬ X.Rd d x) (fl : X.Flat)
    (q : X.Quiet L fun _ => w') : X.Adv w' L e n M N fun _ => 0 :=
  Exp.bytes_quiet ok (countBox_of cnt fun p r g _ x _ _ => by rw [(fl.eq p r g x).1]) b b' rd fl q
/-- the words that rd computes, beside those of the frame -/
def RdOf (rd : Doc Unit → List Term) (d : Doc Term) (x : Term) : Prop := d.skel ≠ (frame [] []).skel ∧ x ∉ d.words ∧ ∃ r ∈ rd d.skel, r.wf = true ∧ x = r.run d.words
theorem rdOk_of (rd) : RdOk (RdOf rd) := ⟨fun _ h => h.1 rfl, fun _ d d' _ u p ⟨n, o, r, m, w, e⟩ => let k := pr_iff.1 p
  have c := e ▸ (run_cl (skel_len k.1) r false w).mono fun a b z => k.2 (a, b) z
  ⟨_, ⟨k.1 ▸ n, fun z => let ⟨_, a, b⟩ := p.left _ z; o ((u _ _ _ _ c b).1 rfl ▸ a), r, k.1 ▸ m, w, rfl⟩, c⟩⟩
theorem Loc.sub {D accts roles mde Rd} {P Q : List Ev → Bool} (h : Loc D accts roles mde P Rd) (s : ∀ x, Q x = true → P x = true) : Loc D accts roles mde Q Rd := fun p lt g o a =>
  let g := Bool.and_eq_true_iff.1 g; let ⟨q, a, b, c, d, e⟩ := h p lt (Bool.and_eq_true_iff.2 ⟨g.1, s _ g.2⟩) o a
  ⟨q, a, b, c, Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 d).1, c ▸ g.2⟩, e⟩
/-- Rerun gives Loc, with at most (size + 1)^3 words to ask -/
theorem loc_of_rerun {D mde P} (h : LedgerRules.Rerun D mde P) : ∃ rd : Doc Unit → List Term, (∀ s, (rd s).length ≤ (s.size + 1) ^ 3) ∧ ∀ accts roles, Loc D accts roles mde P (RdOf rd) := by
  obtain ⟨rd, a, h⟩ := h; refine ⟨rd, fun s => (a s).1, fun accts roles p lt g o ag => ?_⟩
  by_cases z : (p.seen 1).skel = (frame [] []).skel
  · obtain ⟨l0, o0, ms, u, r⟩ := p; cases ms with
    | cons => cases z
    | nil =>
      cases r; refine ⟨⟨lt, o, [], _, rfl⟩, rfl, rfl, rfl, ?_, rfl, fun _ _ => rfl⟩
      have := good_fair g
      refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨?_, rfl⟩, this.2.2.1⟩, this.2.2.2⟩
      simp [fair, fair0, taped, World.start, seedsOn]
  · have k : ∀ x ∈ (p.seen 1).words ++ (rd (p.seen 1).skel).map (·.run (p.seen 1).words), x ∈ (p.seen 1).words ∨ RdOf rd (p.seen 1) x := fun x m =>
      Classical.or_iff_not_imp_left.2 fun n => let ⟨r, u, e⟩ := mem_map.1 ((mem_append.1 m).resolve_left n); ⟨z, n, r, u, (Bool.and_eq_true_iff.1 (all_eq_true.1 (a _).2 r u)).1, e.symm⟩
    exact h accts roles p lt g o fun a x b y => ag a b (k a x) (k b y)
#print axioms Exp.quietNoWrite
#print axioms loc_of_rerun
#print axioms names_code
end LedgerRules.Law
