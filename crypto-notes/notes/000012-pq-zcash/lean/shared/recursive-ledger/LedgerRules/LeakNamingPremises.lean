import LedgerRules.LeakDocumentParts
/-! The design's leak: events of a passive run by name; the naming premises of the privacy theorem. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable (g : CoreLeakView.Dial) (s : CoreLeakView.S)
abbrev qK (k : Nat) : AllowedLeakage.Plan := (s.t.plan k).q
def ClN (k : Nat) : Prop := (s.t.plan k).no = 0 ∧ (s.t.plan k).closed = true
def FoN (f : Form) : Prop := ∃ k e fee a, ClN s k ∧ f = CoreLeakView.tagF g (CoreLeakView.formOf s k e fee, a) ∧ e + 1 < 2 ^ 64 ∧ fee ≤ (qK s k).cap
def jobF (r fee : Nat) : Form := ⟨qK s r, 0, fee, (qK s r).chg, [], [], true⟩
/-- a form of an honest plan in an object of the coalition: whole, or plan words only -/
def HfN (f : Form) : Prop := ∃ r, ClN s r ∧ (f = CoreLeakView.formOf s r f.e f.fee ∧ f.e + 1 < 2 ^ 64 ∧ f.fee ≤ (qK s r).cap ∨
  f = { CoreLeakView.formOf s r 0 f.fee with skip := [(qK s r).me] })
open Classical in
def LfN : LEv → Prop
  | .send _ st => ∀ f ∈ st.forms, FoN g s f | .block _ _ _ ss => ∀ st ∈ ss, ∀ f ∈ st.forms, FoN g s f | .held fs => fs.filter (fun f => ¬HfN s f) = []
  | .notes ns => ∀ n ∈ ns, scK s n | .read _ _ _ _ xs => ∀ q ∈ xs, ∀ n ∈ q.2.notes, scK s n
  | .job _ f _ => ∃ r fee, ClN s r ∧ f = jobF s r fee | .plan k _ p _ => (k = .press ∨ k = .plan) ∧ ∃ r, ClN s r ∧ p = qK s r
  | .seed k => ∃ j, k = 4 * (j + 1) | .list .. => False | _ => True
theorem held_iff {g s fs} : LfN g s (.held fs) ↔ ∀ f ∈ fs, HfN s f := by simp [LfN]
def unO : LEv → LEv | .oracle p => .pak (p, 0) | z => z
theorem unO_pak {z a} (h : unO z = .pak a) : z = .pak a ∨ z = .oracle a.1 := by cases z <;> cases h <;> simp
def opens : LEv → Prop | .job .. | .plan .. => True | _ => False
/-- an event of a passive run and the items beside it -/
def ShN (z : LEv) (e : CoreLeakView.Ex) : Prop := (∀ x ∈ flat z, LfN g s x) ∧ match e with
  | .opened k r => ClN s r ∧ ((k = .job ∧ ∃ t fee a, z = .job t (jobF s r fee) a) ∨ (k = .press ∨ k = .plan) ∧ ∃ t b, z = .plan k t (qK s r) b)
  | .host p => ∃ a, unO z = .pak a ∧ a.1 = p
  | _ => ∀ x ∈ flat z, ¬opens x
def rxK (τ : List Nat) (v : Nat) : Nat := τ.getD v (τ.sum + 1 + v)
theorem rxK_inj {τ : List Nat} (h : τ.Pairwise (· < ·)) {v u} (e : rxK τ v = rxK τ u) : v = u := by
  have le : ∀ i (l : i < τ.length), τ[i] ≤ τ.sum := fun i l => by
    have : ∀ (l : List Nat) a, a ∈ l → a ≤ l.sum := fun l => by induction l <;> simp; rename_i ih; exact fun a m => by have := ih a m; omega
    exact this _ _ (List.getElem_mem l)
  have p := List.pairwise_iff_getElem.1 h
  unfold rxK at e; by_cases a : v < τ.length <;> by_cases b : u < τ.length <;> simp [List.getD_eq_getElem?_getD, a, b] at e
  · rcases Nat.lt_trichotomy v u with l | l | l
    · have := p v u a b l; omega
    · exact l
    · have := p u v b a l; omega
  · have := le v a; omega
  · have := le u b; omega
  · exact e
/-- the world c.X is that of the ledger s -/
structure KX (c : Cx) : Prop where
  on : c.on = CoreLeakView.on g ∧ c.T = CoreLeakView.lower g s c.C
  ok : SOk s
  len : s.ex.length = s.t.out.length
  sh : ∀ z ∈ zs s, ShN g s z.1 z.2
  wf : c.X.WF
  sk : c.X.pl = plK s ∧ c.X.cf = cfK s ∧ c.X.src = srcK s ∧ c.X.sc = scK s ∧ c.X.run = runK s ∧ c.ix = ixK s
  one : ∀ r, c.X.hf r = true ∧ c.X.rs r = some r ∧ c.X.kc r = (ax s (r / 2)).cap ∧ c.X.own r = (s.t.plan (r / 2)).p
  rx : ∀ v u, c.rx v = c.rx u → v = u
  cl : ∀ k, ClN s k → let r := 2 * k; let q := qK s k; c.X.tf r = !CoreLeakView.spends s k ∧
    (∀ t, c.X.gnd r = some t ↔ q.ext.coin = 0 ∧ t < c.X.n r ∧ ixK s r t = 0) ∧ (∀ t, c.X.sp r t → (c.X.acc r t).1 = c.X.own r) ∧ q.net = q.pub ∧
    c.X.rng r = limbs 0 (uu (c.X.c r)) 0 0 ∧ ∀ j, let y := c.X.run_ r (0 - ofInt q.pub) (q.ext.coin == 0) j
      c.X.nums r j = limbs y.1 (uu y.2.toNat) (x1K s g.win k) 0
  seeds : ∀ y ∈ s.seeds, scK s y.1 ∧ (∃ r t, c.X.src y.1.cls = .out r t) ∧ ∀ j, y.2 = j + 1 → c.X.sd y.1.cls = (3 * j + 2, 0)
  sd : ∀ k r t, c.X.src k = .out r t → (c.X.sd k).1 % 3 = 0 ∨ ∃ j, c.X.sd k = (3 * j + 2, 0) ∧ ((c.X.at_ r t).n, j + 1) ∈ s.seeds
def lastK (C : List LedgerRules.Role) : List Nt := let v := (leakN (CoreLeakView.on g) C s.t.out.reverse).words
  ((s.seeds.filter fun y => v.contains (.rcm (4 * y.2)) && v.contains (.pad y.1.id) &&
    y.1.key.all fun a => v.contains (.key a.1 a.2) || v.contains (.party a.1)).map (·.1)).eraseDups
variable {g s} {c : Cx} (k : KX g s c)
include k
theorem zs_fst : (zs s).map (·.1) = s.t.out.reverse := by rw [zs, List.map_reverse, List.map_fst_zip (by rw [k.len]; exact Nat.le_refl _)]
theorem T_eq : c.T = (zs s).map (·.1) ++ [.notes (lastK g s c.C)] := by rw [zs_fst k, k.on.2]; rfl
theorem lf {z x} (m : z ∈ c.T) (f : x ∈ flat z) : LfN g s x := by
  rw [T_eq k, List.mem_append, List.mem_map, List.mem_singleton] at m
  rcases m with ⟨y, m, rfl⟩ | rfl
  · exact (k.sh y m).1 x f
  · simp only [flat, List.mem_singleton] at f; subst f; intro n m
    simp only [lastK, List.mem_eraseDups, List.mem_map, List.mem_filter] at m; obtain ⟨y, m, rfl⟩ := m; exact (k.seeds y m.1).1
theorem run2 {r} (h : ClN s r) : runK s (2 * r) ∧ 2 * r / 2 = r := ⟨⟨by omega, by rw [show 2 * r / 2 = r by omega]; exact h.1⟩, by omega⟩
theorem nK (r) : c.X.n r = (wireK s r).length := by simp [LeakWd.n, k.sk.1, plK]
theorem origK {r t a} (e : (wireK s r)[t]? = some a) : c.orig r t = a := by
  have := (wire_r k.ok e).1
  simp only [Cx.orig, LeakWd.at_, k.sk.1, k.sk.2.2.2.2.2, plK, ixK, List.getD_eq_getElem?_getD, List.getElem?_map, e, Option.map_some, Option.getD_some]
  cases a; simp at this; simp [this]
theorem actsK (r) : c.acts r = wireK s r := List.ext_getElem (by simp [Cx.acts, nK k]) fun t a b => by
  simp only [Cx.acts, List.getElem_map, List.getElem_range]; exact origK k (List.getElem?_eq_getElem b)
theorem q_facts {r} (h : ClN s r) : let q := qK s r; q.f = 2 * r ∧ q.me = 2 * r ∧ Full q ∧ q.ord ≠ [] ∧ wireK s (2 * r) = mine q ∧
    (wireK s (2 * r)).Perm q.acts ∧ 0 < c.X.n (2 * r) ∧ (c.X.pl (2 * r)).chg = q.chg ∧ (c.X.pl (2 * r)).cap = q.cap ∧ (c.X.pl (2 * r)).ext = q.ext ∧
    (∀ f, c.X.cf (2 * r) f = CoreLeakView.chgAt q f) ∧ ∀ n ∈ q.notes, scK s n := by
  have p := k.ok.plan r h.1; have o := p.ord; rw [h.2, if_pos rfl] at o; obtain ⟨u, e⟩ := run2 k h
  have w : wireK s (2 * r) = (qK s r).ord.filterMap ((qK s r).acts[·]?) := by simp [wireK, u, e, ordK, h.2]
  have pm : (wireK s (2 * r)).Perm (qK s r).acts := by
    rw [w]; refine (o.filterMap _).trans (.of_eq ?_)
    generalize (s.t.plan r).q.acts = l; induction l with
    | nil => rfl
    | cons a l ih => simp [List.range_succ_eq_map, List.filterMap_map, Function.comp_def, ih]
  have ar : ∀ a ∈ wireK s (2 * r), a.r = 2 * r ∧ scK s a.n := fun a m => by
    obtain ⟨t, l, rfl⟩ := List.getElem_of_mem m; have := wire_r k.ok (List.getElem?_eq_getElem l); exact ⟨this.1, this.2.1⟩
  refine ⟨p.f.1, p.f.2, fun _ i l => o.mem_iff.2 (List.mem_range.2 l), fun z => ?_, ?_, pm, ?_, by simp [k.sk.1, plK, e], by simp [k.sk.1, plK, e],
    by simp [k.sk.1, plK, e], fun f => by simp [k.sk.2.1, cfK, e], fun n m => ?_⟩
  · have := o.length_eq; have := p.slot.2.2; simp [z] at *; omega
  · rw [mine, ← w]; exact (List.filter_eq_self.2 fun a m => by simp [own, (ar a m).1, p.f.2]).symm
  · rw [nK k, pm.length_eq]; exact p.slot.2.2
  · rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨_, _, _, z, _⟩ := cf_eq k.ok u; exact .inr ⟨2 * r, 0, u, by simpa [plK, e] using z⟩
    · obtain ⟨a, z, rfl⟩ := List.mem_map.1 m; exact (ar a (pm.mem_iff.2 z)).2
/-- every plan in an event is a closed plan, up to the tag -/
theorem plansK {x} (l : LfN g s x) : (∀ p ∈ plans x, ∃ r, ClN s r ∧ p.f = (qK s r).f ∧ p.chg = (qK s r).chg ∧ p.acts = (qK s r).acts) ∧
    ∀ f ∈ forms x, scK s f.chg := by
  have fo : ∀ f, FoN g s f → (∃ r, ClN s r ∧ f.p.f = (qK s r).f ∧ f.p.chg = (qK s r).chg ∧ f.p.acts = (qK s r).acts) ∧ scK s f.chg := by
    rintro _ ⟨r, e, fee, a, h, rfl, _⟩
    exact ⟨⟨r, h, rfl, rfl, rfl⟩, .inr ⟨2 * r, fee, (run2 k h).1, by simp [cfK, CoreLeakView.tagF, CoreLeakView.formOf, (run2 k h).2]⟩⟩
  have ho : ∀ f, HfN s f → (∃ r, ClN s r ∧ f.p.f = (qK s r).f ∧ f.p.chg = (qK s r).chg ∧ f.p.acts = (qK s r).acts) ∧ scK s f.chg := by
    rintro f ⟨r, h, e | e⟩ <;> (try replace e := e.1) <;>
      exact ⟨⟨r, h, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl⟩, .inr ⟨2 * r, f.fee, (run2 k h).1, by rw [cfK, (run2 k h).2]; exact congrArg Form.chg e⟩⟩
  have l' := l
  cases x <;> simp only [plans, forms, LfN, List.mem_map, List.mem_flatMap, List.mem_singleton, List.not_mem_nil, false_and, exists_false, false_imp_iff, implies_true, and_true] at l ⊢
  case send => exact ⟨fun _ ⟨f, m, e⟩ => e ▸ (fo f (l f m)).1, fun f m => (fo f (l f m)).2⟩
  case block => exact ⟨fun _ ⟨f, ⟨t, u, m⟩, e⟩ => e ▸ (fo f (l t u f m)).1, fun f ⟨t, u, m⟩ => (fo f (l t u f m)).2⟩
  case job => obtain ⟨r, fee, h, rfl⟩ := l
              exact ⟨fun _ ⟨f, m, e⟩ => e ▸ m ▸ ⟨r, h, rfl, rfl, rfl⟩, fun f m => m ▸ (q_facts k h).2.2.2.2.2.2.2.2.2.2.2 _ (List.mem_cons_self ..)⟩
  case plan => obtain ⟨_, r, h, rfl⟩ := l; exact fun p m => m ▸ ⟨r, h, rfl, rfl, rfl⟩
  case held => exact ⟨fun _ ⟨f, m, e⟩ => e ▸ (ho f (held_iff.1 l' f m)).1, fun f m => (ho f (held_iff.1 l' f m)).2⟩
theorem notesK {n} (m : n ∈ notes c.T) : scK s n := by
  simp only [notes, List.mem_eraseDups, List.mem_flatMap] at m; obtain ⟨x, ⟨z, a, b⟩, m⟩ := m
  have l := lf k a b; have p := plansK k l
  simp only [notesOf, List.mem_append, List.mem_flatMap, List.mem_map] at m
  rcases m with (m | ⟨f, m, rfl⟩) | ⟨q, m, u⟩
  · split at m
    · exact l n m
    · exact absurd l id
    · obtain ⟨q, u, v⟩ := List.mem_flatMap.1 m; exact l q u n v
    · cases m
  · exact p.2 f m
  · obtain ⟨r, h, _, e1, e2⟩ := p.1 q m
    exact (q_facts k h).2.2.2.2.2.2.2.2.2.2.2 n (by simpa only [Plan.notes, e1, e2] using u)
theorem fitsK : c.Fits ∧ c.FitShape ∧ c.FitPlan := by
  have id1 : ∀ {m d}, scK s m → scK s d → m.id = d.id → AllowedLeakage.SymbolicName.cm m = AllowedLeakage.SymbolicName.cm d := fun {m d} a b e => by
    obtain ⟨c1, c2, c3, c4⟩ := id_key k.ok a b e
    have p := (sc_v k.ok a).2.1; have q := (sc_v k.ok b).2.1
    simp only [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.clW, AllowedLeakage.SymbolicName.pkn, p, q, c1, c2, ← c3]; cases z : m.key <;> simp [c4, z]
  have sh : ∀ {x}, Sh c.C c.T x → LfN g s x := fun ⟨z, a, _, b⟩ => lf k a b
  refine ⟨⟨k.wf, ⟨fun m d a b => ?_, fun r u _ => ?_⟩, fun a m d b e => id1 (notesK k m) (k.sk.2.2.2.1 ▸ b) e, fun q m _ => ?_, fun r t u a b e => ?_,
    fun v u _ _ => k.rx v u⟩, ⟨fun f a => ?_, fun j p a => ?_⟩, fun _ _ _ _ a => ?_, fun _ a => sh a⟩
  · rw [k.sk.2.2.2.1] at a b; refine ⟨id1 a b, fun e => ?_⟩
    obtain ⟨c1, c2, _, c3, c4⟩ := cm_data e
    by_cases n : m.cls % 4 = 3
    · obtain ⟨y, p, rfl⟩ := sc_adv k.ok a n; obtain ⟨z, q, rfl⟩ := sc_adv k.ok b (c2 ▸ n); rw [(((k.ok.got y p).2 z q).2 c2).2 c1]
    obtain ⟨_, p, _⟩ := sc_mk k.ok a n; obtain ⟨_, q, _⟩ := sc_mk k.ok b (c2 ▸ n)
    have p := congrArg AllowedLeakage.Note.id p; have q := congrArg AllowedLeakage.Note.id q
    rw [p, q]; simp only [mkNote, c1, c2, ← c3]; cases z : m.key <;> simp [c4, z]
  · obtain ⟨_, _, _, a, b⟩ := cf_eq k.ok (k.sk.2.2.2.2.1 ▸ u); rw [k.sk.1, k.sk.2.1, a]; simp [b, mkNote]
  · simp only [fees, List.mem_map, List.mem_flatMap] at m; obtain ⟨p, ⟨x, ⟨z, a, b⟩, m⟩, rfl⟩ := m
    obtain ⟨r, h, e1, e2, _⟩ := (plansK k (lf k a b)).1 p m; have := q_facts k h
    simp only [e1, e2, this.1, this.2.2.2.2.2.2.2.1]
  · rw [nK k] at a b; rw [k.sk.2.2.2.2.2] at e
    exact place_inj k.ok (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b) (by simpa [ixK, List.getD_eq_getElem?_getD, a, b] using e)
  · obtain ⟨r, h, b, u, e, l⟩ : ∃ r, ClN s r ∧ f.e + 1 < 2 ^ 64 ∧ (Full (qK s r) → Full f.p) ∧ f.p.f = (qK s r).f ∧
        (f.skip.contains (qK s r).me = false → f.chg = CoreLeakView.chgAt (qK s r) f.fee ∧ f.fee ≤ (qK s r).cap) := by
      rcases a with ⟨t, ⟨x, a, ⟨_, rfl⟩ | ⟨_, _, _, ss, rfl, u⟩⟩, m⟩ | ⟨fs, a, m⟩
      · obtain ⟨r, _, _, _, h, rfl, b, l⟩ := sh a f m; exact ⟨r, h, b, id, rfl, fun _ => ⟨rfl, l⟩⟩
      · obtain ⟨r, _, _, _, h, rfl, b, l⟩ := sh a t u f m; exact ⟨r, h, b, id, rfl, fun _ => ⟨rfl, l⟩⟩
      · obtain ⟨r, h, ⟨e, b, l⟩ | e⟩ := held_iff.1 (sh a) f m
        · exact ⟨r, h, b, by rw [e]; exact id, by rw [e]; rfl, fun _ => ⟨congrArg Form.chg e, l⟩⟩
        · exact ⟨r, h, by rw [e]; exact (by decide : 0 + 1 < 2 ^ 64), by rw [e]; exact id, by rw [e]; rfl, fun z => by rw [e] at z; simp at z⟩
    have q := q_facts k h
    refine ⟨b, u q.2.2.1, fun _ z => ?_⟩
    rw [e, q.1] at z ⊢; rw [q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.1, k.sk.2.2.2.2.1]; exact ⟨(run2 k h).1, l (q.2.1 ▸ z)⟩
  · obtain ⟨r, h, rfl⟩ : ∃ r, ClN s r ∧ p = qK s r := by
      cases j
      · obtain ⟨_, _, _, a, _⟩ := a; exact (sh a).2
      · obtain ⟨_, _, _, a, rfl⟩ := a; obtain ⟨r, _, h, rfl⟩ := sh a; exact ⟨r, h, rfl⟩
    have q := q_facts k h
    rw [q.2.1, actsK k, k.sk.2.2.2.2.1, q.2.2.2.2.2.2.2.1]
    refine ⟨q.2.2.1, (run2 k h).1, fun _ => q.2.2.2.2.1, fun a => ⟨fun m => ⟨q.2.2.2.2.2.1.mem_iff.1 m, ?_⟩, fun m => q.2.2.2.2.2.1.mem_iff.2 m.1⟩, fun _ => ⟨q.1, rfl⟩⟩
    obtain ⟨t, l, rfl⟩ := List.getElem_of_mem m; exact (wire_r k.ok (List.getElem?_eq_getElem l)).1
  · obtain ⟨u, r, h, rfl⟩ := sh a; exact ⟨(q_facts k h).2.2.1, u.imp id .inl⟩
end LedgerRules.Priv.TallyMatch
