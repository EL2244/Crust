import DevicePrivacy.LedgerRules.TidyReadInvariants
import DevicePrivacy.LedgerRules.WordMapNaturality
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Two worlds whose views are related: knowledge, held proofs and signatures, honest keys and proof steps go over. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Criterion.AccountWord
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
abbrev KC (P two R lt) := designQ P two R Term (symOps lt)
abbrev auT (x : Term) : Term := .h 0 (.ofList [.h DomainTagNumber.key (.ofList [x])])
theorem DL.left {α β} {R : α → β → Prop} {d d'} (h : DL R d d') : ∀ a ∈ d.words, ∃ b ∈ d'.words, R a b := by
  induction h with
  | w r => exact all_one ⟨_, .head _, r⟩
  | n | nil => exact nofun
  | cons _ _ i j =>
    exact all_app (fun a m => let ⟨b, x, y⟩ := i a m; ⟨b, List.mem_append_left _ x, y⟩) fun a m => let ⟨b, x, y⟩ := j a m; ⟨b, List.mem_append_right _ x, y⟩
  | set φ p _ i =>
    intro a m; simp only [Doc.words] at m ⊢; rw [← toList_words] at m ⊢
    obtain ⟨x, q, m⟩ := List.mem_flatMap.1 m; obtain ⟨b, k, r⟩ := i x q a m
    exact ⟨b, List.mem_flatMap.2 ⟨_, p x q, k⟩, r⟩
variable (accts roles) in
/-- what is known of a reachable world -/
structure Sane (w : World (KC P two R lt)) : Prop where
  read : Read (symEnv accts roles lt) w
  proper : ∀ x ∈ w.K, Proper x
  seed : ∀ p, .seed p ∈ w.K → p ∈ w.bad
  au : ∀ p, p ∉ w.bad → Term.known w.K (auT (.seed p)) = true → ∃ d ∈ w.view, Au d (auT (.seed p))
  good : ∀ y ∈ w.KF, ((KC P two R lt).R y.1 y.2).isSome = true
theorem dut (hv : P.vt.on = false) {Q : Term → Prop} (h : ∀ t xs, t ≠ DomainTagNumber.key ∧ t ≠ 0 → Q (.h t xs)) (t : ∀ g a, Q (auT (.h g a))) (n : ∀ k, Q (.num k))
    (c : ∀ a b, Q (.coin a b)) (k : ∀ a b c, Q (.h DomainTagNumber.key (.ofList [a, b, c]))) (kn : ∀ K x, (∀ k ∈ K, Q k) → Term.known K x = true → Q x) :
    Dut (symOps lt) P (hGap P two R) (symEnv accts roles lt) Q :=
  ⟨⟨fun t _ => h t _, fun _ => t .., n, fun _ _ => h DomainTagNumber.nf _ (by decide), hv⟩, kn, fun _ _ => c .., fun _ => c .., fun _ _ _ => k .., fun _ _ => c ..⟩
theorem sane (hv : P.vt.on = false) {ms} {w : World (KC P two R lt)} (r : run (symEnv accts roles lt) (World.start _) ms = some w)
    (nd : noDisk w.ev.reverse = true) : Sane accts roles w where
  read := run_read hv r nd
  proper := (run_tidy (dut hv (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial)
    fun _ _ _ => known_proper) r nd (fun _ _ _ _ => trivial) fun _ _ => trivial).K
  seed p m := Classical.byContradiction fun n => (run_tidy (Q := (· ≠ .seed p)) (dut hv (fun _ _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)
    (fun _ _ => nofun) (fun _ _ _ => nofun) fun K x a k e => a _ (der_of_known (e ▸ k)).seed rfl) r nd (fun _ _ _ _ => nofun)
    fun q b e => n (Term.seed.inj e ▸ b)).K _ m rfl
  au p n k := Classical.byContradiction fun no => by
    have kn : ∀ K x, (∀ k ∈ K, k ∉ [.seed p, .h DomainTagNumber.key (.ofList [.seed p]), auT (.seed p)]) → Term.known K x = true →
        x ∉ [.seed p, .h DomainTagNumber.key (.ofList [.seed p]), auT (.seed p)] := fun K x a k m => by
      have s : ¬ Der (· ∈ K) (.seed p) := fun d => a _ d.seed (by simp)
      have s2 : ¬ Der (· ∈ K) (.h DomainTagNumber.key (.ofList [.seed p])) := (opaque_h (.head _) s).secret fun d => a _ d (by simp)
      have s3 : ¬ Der (· ∈ K) (auT (.seed p)) := (opaque_h (.head _) s2).secret fun d => a _ d (by simp)
      have := der_of_known k
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> contradiction
    refine kn _ _ (run_tidy (dut hv ?_ ?_ ?_ ?_ ?_ kn) r nd (fun d m q a e => no ⟨d, m, ?_⟩) fun q b e => n ?_).K k (by simp)
    · simp +contextual
    iterate 4 simp [Term.ofList]
    · have e : auT (.seed q) ∈ _ := e
      simp [Term.ofList] at e; exact e ▸ a
    · have e : Term.seed q ∈ _ := e
      simp at e; exact e ▸ b
  good y m := let ⟨_, e, _⟩ := (run_inv r).good y (List.mem_append_left _ m); e ▸ rfl

variable (accts roles S) in
structure Tw (w : World (KC P two R lt)) (w' : World (KC P two R lt')) : Prop where
  a : Sane accts roles w
  b : Sane accts roles w'
  u : BiU S
  o : OrdPair lt lt' (C2 S)
  fw : ∀ d ∈ w.view, ∃ d' ∈ w'.view, DL (C2 S) d d'
  bw : ∀ d' ∈ w'.view, ∃ d ∈ w.view, DL (C2 (flip S)) d' d
variable {w : World (KC P two R lt)} {w' : World (KC P two R lt')} (t : Tw accts roles S w w')
def TabRel (S : Term → Term → Prop) (a b : List (Fact Term × Wit Term)) : Prop := ∀ g : Fact (W2 S), mapF W2.l g ∈ a.map Prod.fst → mapF W2.r g ∈ b.map Prod.fst
theorem restrict_some {W} [DecidableEq W] {c : Core W} {tab : Tab c} : ∀ {fs}, (∀ f ∈ fs, f ∈ tab.map Prod.fst) → ∃ tb, restrict tab fs = some tb
  | [], _ => ⟨_, rfl⟩
  | f :: fs, h => by
    obtain ⟨y, m, rfl⟩ := List.mem_map.1 (h f (.head _))
    obtain ⟨x, e⟩ := look_of_mem m; obtain ⟨tb, e'⟩ := restrict_some fun f m => h f (.tail _ m)
    exact ⟨(_, x) :: tb, by simp only [restrict, List.mapM_cons, e] at e' ⊢; rw [e']; rfl⟩
theorem TabRel.restrict {a : Tab (KC P two R lt)} {b : Tab (KC P two R lt')} (h : TabRel S a b) {gs : List (Fact (W2 S))} {tb}
    (e : restrict a (gs.map (mapF W2.l)) = some tb) : ∃ tb', restrict b (gs.map (mapF W2.r)) = some tb' :=
  restrict_some (List.forall_mem_map.2 fun g m => h g <| by
    obtain ⟨y, q, k⟩ := List.mem_map.1 (restrict_fst e ▸ List.mem_map_of_mem m :); exact List.mem_map.2 ⟨y, restrict_sub e y q, k⟩)
theorem TabRel.cons (u : BiU S) {a b} (h : TabRel S a b) (g : Fact (W2 S)) (x y) : TabRel S ((mapF W2.l g, x) :: a) ((mapF W2.r g, y) :: b) := fun k m =>
  (List.mem_cons.1 m).elim (fun e => mapF_inj _ (oh_l u Term.lt).inj e ▸ .head _) fun m => .tail _ (h k m)
include t
theorem Tw.symm : Tw accts roles (flip S) w' w := ⟨t.b, t.a, t.u.flip, fun _ _ _ _ x y => (t.o _ _ _ _ x.flip y.flip).symm, t.bw, t.fw⟩
theorem Tw.word {a} (m : a ∈ w.K) : ∃ b ∈ w'.K, C2 S a b := by
  obtain ⟨d, q, m⟩ := (t.a.read.K a).1 m; obtain ⟨d', q', k⟩ := t.fw d q; obtain ⟨b, m', r⟩ := k.left a m
  exact ⟨b, (t.b.read.K b).2 ⟨d', q', m'⟩, r⟩
theorem Tw.known {a b} (c : C2 S a b) (k : Term.known w.K a = true) : Term.known w'.K b = true := by
  obtain ⟨b', x⟩ := (der_of_known k).lift (S := fun a b => b ∈ w'.K ∧ C2 S a b) fun a m => let ⟨b, q⟩ := t.word m; ⟨b, .base q⟩
  rw [(t.u _ _ _ _ c (x.mono fun _ _ q => q.2)).1 rfl]
  exact cl_built (fun a _ q => known_mem q.1 (t.b.proper a q.1)) x.flip
theorem Tw.can {d d'} (h : PR (C2 S) d d') (k : can (symEnv accts roles lt) w.K d = true) : can (symEnv accts roles lt') w'.K d' = true :=
  can_iff.2 fun b m => let ⟨a, q, c⟩ := h.flip.left b m; t.known c (can_iff.1 k a q)
theorem Tw.honest {a b} (c : C2 S a b) (k : Term.known w.K a = true) (h : honestKey (symEnv accts roles lt) w a = true) :
    honestKey (symEnv accts roles lt') w' b = true := by
  simp only [honestKey, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at h ⊢
  obtain ⟨x, -, nb, rfl⟩ := h
  obtain ⟨d, m, au⟩ := t.a.au x.1 nb k
  obtain ⟨d', m', r⟩ := t.fw d m
  obtain ⟨b', au', c'⟩ := r.au au
  cases (t.u _ _ _ _ c c').1 rfl
  have no : ∀ s ∈ w'.K, b ≠ auT s := fun s q e => by
    obtain ⟨s0, q0, c0⟩ := t.symm.word q
    have := (t.u _ _ _ _ c (.h 0 (.cons (.h DomainTagNumber.key (.cons c0.flip .nil)) .nil))).2 e
    cases this; exact nb (t.a.seed _ q0)
  rcases t.b.read.au d' m' b au' with ⟨y, my, e⟩ | ⟨s, q, e⟩
  · exact ⟨y, my, fun q => no _ (t.b.read.bad _ q) e, e.symm⟩
  · exact absurd e (no s ((t.b.read.K s).2 ⟨d', m', q⟩))
theorem Tw.sig {s : W2 S × W2 S} (k : Term.known w.K s.1.l = true) (h : sigOk (symEnv accts roles lt) w w.KS (Prod.map W2.l W2.l s) = true) :
    sigOk (symEnv accts roles lt') w' w'.KS (Prod.map W2.r W2.r s) = true := by
  simp only [sigOk, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h ⊢
  refine h.imp (fun m => ?_) fun n => Bool.eq_false_iff.2 fun q => Bool.eq_false_iff.1 n (t.symm.honest s.1.2.flip (t.known s.1.2 k) q)
  obtain ⟨d, q, g⟩ := (t.a.read.KS _).1 m; obtain ⟨d', q', r⟩ := t.fw d q; obtain ⟨y, g', a, b⟩ := r.sig g
  exact (t.b.read.KS _).2 ⟨d', q', (Prod.ext ((t.u _ _ _ _ a s.1.2).1 rfl) ((t.u _ _ _ _ b s.2.2).1 rfl) : y = Prod.map W2.r W2.r s) ▸ g'⟩
theorem Tw.kf : TabRel S w.KF w'.KF := fun g m => by
  obtain ⟨d, q, y, e, m⟩ := (t.a.read.KF _).1 m; obtain ⟨d', q', r⟩ := t.fw d q; obtain ⟨_, e', r⟩ := r.ent e
  obtain ⟨z, rfl, rfl⟩ := lift_ent t.u (r.pr (flat_ent y))
  rw [facts_nat (oh_l t.u lt)] at m
  obtain ⟨g', m, k⟩ := List.mem_map.1 m
  exact (t.b.read.KF _).2 ⟨d', q', _, e', facts_nat (oh_r t.u t.o) z ▸ mapF_inj _ (oh_l t.u lt).inj k ▸ List.mem_map_of_mem m⟩
omit t in
theorem sig_word {W} [DecidableEq W] {o : Ops W} {Hs f x s} (e : ChainCircuits.R o P Hs box f x = some s) : ∀ y ∈ s, y.1 ∈ (dWit x).words := by
  cases f <;> cases x <;> try cases e
  · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; cases (ite_some e).2; exact nofun
  · cases (ite_some e).2; split; exact nofun; exact all_one (.head _)
  · exact nofun
theorem Tw.steps (hv : P.vt = .empty) : ∀ {st : Steps (KC P two R lt)} {st' : Steps (KC P two R lt')} {tab tab' tb}, PR (C2 S) (docSteps st) (docSteps st') →
    TabRel S tab tab' → (∀ y ∈ tab', ((KC P two R lt').R y.1 y.2).isSome = true) →
    runSteps (symEnv accts roles lt) w (some w.K) w.KS tab st = some tb →
    ∃ tb', runSteps (symEnv accts roles lt') w' (some w'.K) w'.KS tab' st' = some tb' ∧ TabRel S tb tb'
  | [], [], _, _, _, _, r, _, e => by cases e; exact ⟨_, rfl, r⟩
  | .own f x :: _, .own f' x' :: _, _, _, _, .cons (.cons _ (.cons a (.cons b _))) h, r, g, e => by
    replace e := bind_some e; obtain ⟨_, k, e⟩ := e
    replace e := bind_some e; obtain ⟨s, q, e⟩ := e
    replace e := bind_some e; obtain ⟨_, sg, e⟩ := e
    have k := Bool.and_eq_true_iff.1 (guard_some.1 k)
    have k' := Bool.and_eq_true_iff.2 ⟨t.can b k.1, t.can a k.2⟩
    obtain ⟨f, rfl, rfl⟩ := lift_fact t.u a; obtain ⟨x, rfl, rfl⟩ := lift_wit t.u b
    have sw := sig_word q
    obtain ⟨s, q0, rfl⟩ := Option.map_eq_some_iff.1 ((R_nat (oh_l t.u lt) (hGap_nat P two R) box_nat (hv ▸ empty_nat) f x).symm.trans q)
    have q' := (R_nat (oh_r t.u t.o) (hGap_nat P two R) box_nat (hv ▸ empty_nat) f x).trans (congrArg _ q0)
    obtain ⟨tb', a, b⟩ := Tw.steps hv h (r.cons t.u f _ (mapW W2.r x)) (List.forall_mem_cons.2 ⟨congrArg Option.isSome q', g⟩) e
    refine ⟨tb', Option.bind_eq_some_iff.2 ⟨(), guard_some.2 k', Option.bind_eq_some_iff.2 ⟨_, q', Option.bind_eq_some_iff.2 ⟨(), guard_some.2 ?_, a⟩⟩⟩, b⟩
    exact List.all_eq_true.2 (List.forall_mem_map.2 fun y m => t.sig (can_iff.1 k.1 _ (sw _ (List.mem_map_of_mem m) :))
      (List.all_eq_true.1 (guard_some.1 sg) _ (List.mem_map_of_mem m)))
  | .via x l :: _, .via x' l' :: _, _, _, _, .cons (.cons _ (.cons a b)) h, r, g, e => by
    replace e := bind_some e; obtain ⟨_, k, e⟩ := e
    replace e := bind_some e; obtain ⟨pr, q, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨f, y⟩, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, po, e⟩ := e
    have k := Bool.and_eq_true_iff.1 (guard_some.1 k)
    obtain ⟨x, rfl, rfl⟩ := lift_op t.u a; obtain ⟨l, rfl, rfl⟩ := lift_facts t.u b
    replace po := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (guard_some.1 po)).1
    obtain ⟨f, po0, rfl⟩ := Option.map_eq_some_iff.1 ((postF_nat (oh_l t.u lt) x l).symm.trans po)
    have po' : (KC P two R lt').postF (mapO W2.r x) (l.map (mapF W2.r)) = some (mapF W2.r f) :=
      (postF_nat (P := P) (oh_r t.u t.o) x l).trans (congrArg _ po0)
    obtain ⟨pr', q'⟩ := r.restrict q
    obtain ⟨y', s, p1, p2, p3⟩ := designQ_post (symOps lt') P two R _ pr' _ (fun y m => g y (restrict_sub q' y m)) (restrict_fst q' ▸ po' :)
    obtain ⟨tb', c, d⟩ := Tw.steps hv h (r.cons t.u f _ y') (List.forall_mem_cons.2 ⟨congrArg Option.isSome p2, g⟩) e
    refine ⟨tb', Option.bind_eq_some_iff.2 ⟨(), guard_some.2 (Bool.and_eq_true_iff.2 ⟨t.can a k.1, ?_⟩), Option.bind_eq_some_iff.2 ⟨_, q',
      Option.bind_eq_some_iff.2 ⟨_, p1, Option.bind_eq_some_iff.2 ⟨_, p2, Option.bind_eq_some_iff.2 ⟨(), guard_some.2
        (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 po', List.all_eq_true.2 fun z m => List.contains_iff_mem.2 (List.mem_flatMap.2 (p3 z m))⟩), c⟩⟩⟩⟩⟩, d⟩
    refine List.all_eq_true.2 (List.forall_mem_map.2 fun z m => t.can ?_ (List.all_eq_true.1 k.2 _ (List.mem_map_of_mem m)))
    show PR _ (dFact _) (dFact _)
    rw [n_fact, n_fact]; exact pr_dmap _
  | .own .. :: _, .via .. :: _, _, _, _, .cons (.cons a _) _, _, _, _ | .via .. :: _, .own .. :: _, _, _, _, .cons (.cons a _) _, _, _, _ =>
    absurd (pr_iff.1 a).1 (by decide)
end DevicePrivacy.LedgerRules.Criterion
