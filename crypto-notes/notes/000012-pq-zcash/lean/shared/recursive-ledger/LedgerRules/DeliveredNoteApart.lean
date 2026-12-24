import LedgerRules.CoinAge
import LedgerRules.PrivacyStepGrowth
/-! A delivered note shares no class with a note of an honest plan, if no plan is in flight when it is delivered. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.Age
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
def Nd (w : World c) (n : c.Note) : Prop := ∃ z ∈ w.names, z.nid = c.nid n ∧ z.note.isSome ∧ z.ref.isSome
theorem nd_one (x : Name c) {n} (h : Nd w n ∨ x.nid = c.nid n ∧ x.note.isSome ∧ x.ref.isSome) : Nd (w.nameS [x]) n := by
  simp only [Nd, World.nameS, List.foldl_cons, List.foldl_nil]; split <;> rename_i k
  · rcases h with ⟨z, m, a, b, d⟩ | ⟨a, b, d⟩
    · exact ⟨_, List.mem_map_of_mem m, by split <;> simp [a, b, d]⟩
    · obtain ⟨y, m, q⟩ := List.any_eq_true.1 k; exact ⟨_, List.mem_map_of_mem m, by rw [if_pos q]; simp [b, d, ← a, eq_of_beq q]⟩
  · exact h.elim (fun ⟨z, m, a⟩ => ⟨z, by simp [m], a⟩) fun a => ⟨x, by simp, a⟩
theorem nd_nameS {n} : ∀ (xs : List (Name c)) (w : World c), (Nd w n ∨ ∃ x ∈ xs, x.nid = c.nid n ∧ x.note.isSome ∧ x.ref.isSome) → Nd (w.nameS xs) n
  | [], _, h => h.resolve_right nofun
  | x :: xs, w, h => nd_nameS xs (w.nameS [x]) (by
    rcases h with h | ⟨y, m, a⟩
    · exact .inl (nd_one x (.inl h))
    · rcases List.mem_cons.1 m with rfl | m; exact .inl (nd_one _ (.inr a)); exact .inr ⟨y, m, a⟩)
theorem nd_fold {r n} : ∀ (l : List (Option c.Note × Nat)) (w : World c), (Nd w n ∨ ∃ i, (some n, i) ∈ l) →
    Nd (l.foldl (fun w x => w.name x.1.toList (some r) (some (.out r x.2))) w) n
  | [], _, h => h.resolve_right nofun
  | x :: l, w, h => nd_fold l _ (by
    rcases h with h | ⟨i, m⟩
    · exact .inl (nd_nameS _ _ (.inl h))
    · rcases List.mem_cons.1 m with rfl | m; exact .inl (nd_nameS _ _ (.inr ⟨_, .head _, rfl, rfl, rfl⟩)); exact .inr ⟨i, m⟩)
theorem nameS_keep {i k ρ} : ∀ (xs : List (Name c)) (w : World c), (∃ y ∈ w.names, y.nid = i ∧ y.note = some k ∧ y.ref = some ρ) →
    ∃ y ∈ (w.nameS xs).names, y.nid = i ∧ y.note = some k ∧ y.ref = some ρ
  | [], _, h => h
  | x :: xs, w, ⟨y, my, a, yk, yr⟩ => nameS_keep xs (w.nameS [x]) (by
    simp only [World.nameS, List.foldl_cons, List.foldl_nil]; split
    · exact ⟨_, List.mem_map_of_mem my, by split <;> simp [a, yk, yr]⟩
    · exact ⟨y, by simp [my], a, yk, yr⟩)
def prv : Ev → Option (Nat × Nat) | .prove _ r fee _ _ _ _ true => some (r, fee) | _ => none
/-- what a step does to plans -/
theorem step_pl {m G} (i : Inv E w G) (nj : c.joint = false) (h : step E w m = some v) : ∃ e, v.ev = e :: w.ev ∧ (∀ r f, prv e = some (r, f) →
      ∃ x, w.plan? r = some x ∧ x.closed = true ∧ ∀ n ∈ (c.made x.plan f).2, Nd v n) ∧ ∀ r z, v.plan? r = some z →
    (∃ x, w.plan? r = some x ∧ (z.plan = x.plan ∧ z.outs = x.outs ∧ z.closed = x.closed ∨ dlv e = false ∧ x.closed = false ∧ z.closed = true ∧
      z.outs = x.outs.map (·.map (c.closeOut z.plan)) ∧ ∃ l o, c.join x.plan l o = some z.plan)) ∨
    dlv e = false ∧ (∀ n, some n ∈ z.outs → Nd v n) ∧ ∃ ks dk ch q y, c.part ks dk ch q (fun i => E.coin (if e.tape = 0 then w.t else e.tape - 1) (2 * i)) = some (z.plan, y) := by
  have same : ∀ {Q : Nat → PlanRec c → PlanRec c → Prop} {R : Nat → PlanRec c → Prop}, v.plans = w.plans → ∀ r z, v.plan? r = some z →
      (∃ x, w.plan? r = some x ∧ (z.plan = x.plan ∧ z.outs = x.outs ∧ z.closed = x.closed ∨ Q r z x)) ∨ R r z :=
    fun e r z a => .inl ⟨z, by simpa only [World.plan?, e] using a, .inl ⟨rfl, rfl, rfl⟩⟩
  have snoc : ∀ {y r z}, v.plans = w.plans ++ [y] → v.plan? r = some z → w.plan? r = some z ∨ y = some z := fun e a => by
    simp only [World.plan?, e, get_snoc] at a; split at a; exact .inr a; exact .inl a
  have blk : ∀ {tip b tab held vs hon}, addBlock E w tip b tab held vs hon = v → v.plans = w.plans ∧ ∃ e, v.ev = e :: w.ev ∧ prv e = none := fun e => by
    unfold addBlock at e; split at e
    · subst e; exact ⟨rfl, _, rfl, rfl⟩
    · dsimp only at e; generalize hw : World.nameChg w _ = w1 at e
      obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
      subst e; exact ⟨rfl, _, rfl, rfl⟩
  have st : ∀ {r y k z}, v.plans = w.plans.set r y → v.plan? k = some z → w.plan? k = some z ∨ k = r ∧ y = some z := fun e a => by
    simp only [World.plan?, e, List.getElem?_set] at a; split at a
    · split at a; exact .inr ⟨Eq.symm ‹_›, a⟩; cases a
    · exact .inl a
  cases m
  case join =>
    obtain ⟨y, o, q, _, e, _, op, k⟩ := inv_join i nj h
    refine ⟨_, q.1, nofun, fun r z a => .inl ?_⟩
    rcases st e a with a | ⟨rfl, a⟩
    · exact ⟨z, a, .inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨x, l, p, j, _, _, ou, cl, _⟩ := k z a; exact ⟨x, p, .inr ⟨rfl, op x p, cl, ou, l, o, j⟩⟩
  all_goals simp only [step] at h
  case plan =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    split at h; · cases h; exact ⟨_, rfl, nofun, fun r z a => .inl ⟨z, (snoc rfl a).resolve_right nofun, .inl ⟨rfl, rfl, rfl⟩⟩⟩
    split at h; · cases h; exact ⟨_, rfl, nofun, fun r z a => .inl ⟨z, (snoc rfl a).resolve_right nofun, .inl ⟨rfl, rfl, rfl⟩⟩⟩
    rename_i hp; generalize hw : List.foldl _ _ _ = w1 at h
    have k := fun n a => hw ▸ nd_fold (n := n) _ _ (.inr a)
    obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
    cases h; refine ⟨_, rfl, nofun, fun r z a => (snoc rfl a).imp (fun a => ⟨z, a, .inl ⟨rfl, rfl, rfl⟩⟩) ?_⟩
    rintro ⟨⟩; refine ⟨rfl, fun n m => nd_nameS _ _ (.inl (k n ?_)), _, _, _, _, _, hp⟩
    obtain ⟨j, e⟩ := List.mem_iff_getElem?.1 m; exact ⟨j, List.mem_zipIdx_iff_getElem?.2 e⟩
  case press =>
    split at h; · cases h
    split at h; · cases h; exact ⟨_, rfl, nofun, same rfl⟩
    rename_i x e; split at h <;> cases h
    · exact ⟨_, rfl, nofun, same rfl⟩
    · refine ⟨_, rfl, nofun, fun r z a => .inl ?_⟩
      rcases st rfl a with a | ⟨rfl, ⟨⟩⟩
      · exact ⟨z, a, .inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨x, (Option.filter_eq_some_iff.1 e).1, .inl ⟨rfl, rfl, rfl⟩⟩
  case prove =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
    generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
    cases res with
    | none => cases h; exact ⟨_, rfl, nofun, same rfl⟩
    | some z =>
      obtain ⟨x, hx, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h
      rw [Option.filter_eq_some_iff] at hx
      refine ⟨_, rfl, ?_, same rfl⟩
      rintro _ _ ⟨⟩; obtain ⟨b, _, _, po⟩ := i.plan _ x hx.1
      exact ⟨x, hx.1, (po.press _ (Option.isSome_iff_exists.1 hx.2).choose_spec).1, fun n m => nd_nameS _ _ (.inr ⟨_, List.mem_map_of_mem m, rfl, rfl, rfl⟩)⟩
  case mine =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; split at h
    · cases h; exact ⟨_, rfl, nofun, same rfl⟩
    · obtain ⟨a, e, b, d⟩ := blk (Option.some.inj h); exact ⟨e, b, by simp [d], same a⟩
  case forge => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨a, e, b, d⟩ := blk (Option.some.inj h); exact ⟨e, b, by simp [d], same a⟩
  case deliver => obtain ⟨_, _, h⟩ := bind_some h; unchg h w; cases h; exact ⟨_, rfl, nofun, same rfl⟩
  all_goals (repeat' first | (obtain ⟨_, _, h⟩ := bind_some h) | split at h) <;> cases h <;> exact ⟨_, rfl, nofun, same rfl⟩
end
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s : CoreLeakView.S} {accts roles}
def S3 (n m : Note Term) : Prop := n.pk = m.pk ∧ n.rcm = m.rcm ∧ n.psi = m.psi
theorem made_at (hP : P.Ok) {G} (i : Inv (symEnv accts roles lt) w G) {r x f} (e : w.plan? r = some x) {n : Note Term} (m : n ∈ madeAll (cD lt P two Kc) x.plan f) :
    (∀ T, Old T n.rcm → Old T x.plan.dr.tr) ∧ (some n ∈ x.outs ∨ ∀ f', ∃ k ∈ ((cD lt P two Kc).made x.plan f').2, S3 k n) := by
  obtain ⟨b, _, _, d, o, fr⟩ := plan_from hP i e; have a := from_acts hP fr; have O := from_O hP fr
  rw [fr.run.dr.2.1, fr.run.D.au.2.1]
  rcases List.mem_append.1 m with m | m
  · obtain ⟨y, my, sp, rfl⟩ : ∃ y, some y ∈ d.acts ∧ y.1.sp = false ∧ y.1.nt = n := by
      change n ∈ Plan.outs x.plan at m; unfold Plan.outs at m; split at m
      · simp only [SReq.acts, a.1, List.mem_map, List.mem_filter] at m; obtain ⟨_, ⟨⟨y, u, rfl⟩, q⟩, rfl⟩ := m
        obtain ⟨j, _, u⟩ := List.mem_filterMap.1 u
        exact ⟨y, List.mem_of_getElem? (Option.join_eq_some_iff.1 u), by simp at q; exact q.2, rfl⟩
      · rename_i ne; cases cl : x.closed
        · rw [(fr.opn cl).2] at m; obtain ⟨_, u, q⟩ := List.mem_filterMap.1 m; obtain ⟨y, rfl, q'⟩ := Option.bind_eq_some_iff.1 q
          split at q' <;> cases q'; exact ⟨y, u, by simp_all, rfl⟩
        · rw [fr.shut cl] at ne; exact absurd rfl ne
    rw [O.1.acts] at my; rcases List.mem_append.1 my with u | u <;> obtain ⟨z, mz, q⟩ := List.mem_map.1 u
    · cases q; cases sp
    · have k := O.2 z.2; erw [O.1.out, List.mem_zipIdx_iff_getElem?.1 mz, Option.bind_some, q] at k
      refine ⟨fun T => ?_, .inl (List.mem_of_getElem? (Option.join_eq_some_iff.1 k))⟩
      split at q <;> cases q; simp [ouI, coD, H, Term.ofList, Old, n2]
  · change n ∈ (Option.toList _).map _ at m; rw [a.2.2] at m; cases List.mem_singleton.1 m
    refine ⟨fun T => by simp [ChainCircuits.atFee, coC, coD, H, Term.ofList, Old, n2]; exact fun a _ => a, .inr fun f' => ?_⟩
    change ∃ k ∈ (Option.toList _).map _, _; rw [a.2.2]; exact ⟨_, .head _, rfl, rfl, rfl⟩
structure AI (w : World (cD lt P two Kc)) : Prop where
  ap : ∀ m ∈ (show List (Note Term) from w.got), ∀ r x, w.plan? r = some x → ∀ n ∈ madeAll (cD lt P two Kc) x.plan 0, ¬S3 n m
  op : ∀ r x, w.plan? r = some x → x.closed = false → ∀ m ∈ (show List (Note Term) from w.got), ∃ T, Old T m.rcm ∧ ¬Old T x.plan.dr.tr
  no : ∀ r x, w.plan? r = some x → ∀ n, some n ∈ x.outs → Nd w n
  nc : ∀ e ∈ w.ev, ∀ r f, prv e = some (r, f) → ∃ x, Cl w r x ∧ ∀ n ∈ ((cD lt P two Kc).made x.plan f).2, Nd w n
  gr : ∀ z ∈ w.names, ∀ j, z.ref = some (.got j) → j < w.got.length
/-- the note was delivered before, or had no name of its class and no reference and no plan is in flight -/
def Calm (w v : World (cD lt P two Kc)) : Prop := ∀ a N tip, v.ev = .deliver a N tip :: w.ev → (∀ m ∈ v.got, m ∈ w.got) ∨
  N.cls = N.id ∧ N.ref = some (.got w.got.length) ∧ ∀ r x, w.plan? r = some x → ∃ e ∈ w.ev, ∃ f, prv e = some (r, f)
theorem ai_step (hP : P.Ok) {m G} (i : Inv (symEnv accts roles lt) w G) (old : Clean (Old w.t) w) (nd : (v.names.map (·.nid)).Nodup) (h : AI w)
    (st : step (symEnv accts roles lt) w m = some v) (ta : ∀ e ∈ v.ev, e.tape = 0) (c : Calm w v) : AI v := by
  have ok := LedgerRules.step_ok i st; have iv := ok.inv
  obtain ⟨xs, en, nm, _⟩ := (Criterion.step_grow i (fun pl f n m => by
    change n ∈ (Option.toList _).map _ at m; change ((Option.toList _).map _).head? = _
    generalize SReq.chg .. = o at m ⊢; cases o
    · cases m
    · cases List.mem_singleton.1 m; rfl) st).names
  have up : ∀ {n}, Nd w n → Nd v n := fun k => by unfold Nd; rw [en]; exact nd_nameS xs w (.inl k)
  obtain ⟨e, ev, p1, p2⟩ := step_pl i rfl st
  have nc : ∀ e ∈ v.ev, ∀ r f, prv e = some (r, f) → ∃ x, Cl v r x ∧ ∀ n ∈ ((cD lt P two Kc).made x.plan f).2, Nd v n := fun y m r f q => by
    obtain ⟨x, a, b, k⟩ : ∃ x, w.plan? r = some x ∧ x.closed = true ∧ ∀ n ∈ ((cD lt P two Kc).made x.plan f).2, Nd v n := by
      rcases List.mem_cons.1 (ev ▸ m) with rfl | m
      · exact p1 r f q
      · obtain ⟨x, a, k⟩ := h.nc y m r f q; exact ⟨x, a.1, a.2, fun n u => up (k n u)⟩
    obtain ⟨_, _, z⟩ := ok.le.closed r x a b; exact ⟨_, ⟨z, b⟩, k⟩
  have no : ∀ r x, v.plan? r = some x → ∀ n, some n ∈ x.outs → Nd v n := fun r z a n m => by
    rcases p2 r z a with ⟨x, b, ⟨_, q, _⟩ | ⟨_, _, _, q, _⟩⟩ | ⟨_, q, _⟩
    · exact up (h.no r x b n (q ▸ m))
    · rw [q] at m; obtain ⟨y, u, q⟩ := List.mem_map.1 m; obtain ⟨_, rfl, rfl⟩ := Option.map_eq_some_iff.1 q; exact up (h.no r x b _ u)
    · exact q n m
  have gr : ∀ z ∈ v.names, ∀ j, z.ref = some (.got j) → j < v.got.length := by
    rw [en]; refine nameS_ok (fun y x a b _ j q => ?_) xs w (fun x m j q => ?_) fun y m j q => Nat.lt_of_lt_of_le (h.gr y m j q) ok.le.got.length_le
    · cases k : y.ref <;> simp only [k] at q; exact b j q; exact a j (k.trans q)
    · obtain ⟨n, u, _⟩ := (nm x m).ref _ q; exact (List.getElem?_eq_some_iff.1 u).1
  have keep : ∀ m ∈ (show List (Note Term) from w.got), ∀ r z, v.plan? r = some z → (∀ n ∈ madeAll (cD lt P two Kc) z.plan 0, ¬S3 n m) ∧
      (z.closed = false → ∃ T, Old T m.rcm ∧ ¬Old T z.plan.dr.tr) := fun m mm r z a => by
    have fin : (∃ T, Old T m.rcm ∧ ¬Old T z.plan.dr.tr) → ∀ n ∈ madeAll (cD lt P two Kc) z.plan 0, ¬S3 n m :=
      fun ⟨T, p, q⟩ n u k => q ((made_at hP iv a u).1 T (k.2.1 ▸ p))
    rcases p2 r z a with ⟨x, b, ⟨q, _, cl⟩ | ⟨_, o, cl, _, l, od, j⟩⟩ | ⟨_, _, ks, dk, ch, q, y, pt⟩
    · rw [q, cl]; exact ⟨h.ap m mm r x b, fun o => h.op r x b o m mm⟩
    · refine ⟨fin ?_, by simp [cl]⟩
      obtain ⟨p, j, e⟩ := Option.map_eq_some_iff.1 (LedgerRules.ite_some j).2
      rw [← e, show (Plan.shut _ p).dr.tr = p.dr.tr from rfl, (close_lay P lt j).2.1]; exact h.op r x b o m mm
    · suffices k : ∃ T, Old T m.rcm ∧ ¬Old T z.plan.dr.tr from ⟨fin k, fun _ => k⟩
      refine ⟨w.t, old.got m mm _ (by simp [dNote, Doc.words, Doc.ws, Doc.list, cD, cK, core, coreAt]), ?_⟩
      obtain ⟨p, j, e'⟩ := Option.map_eq_some_iff.1 pt; obtain ⟨d, dr, j⟩ := Option.bind_eq_some_iff.1 j
      have D := (draft_ok hP.on dr).1; obtain ⟨l, ck⟩ := D.ck
      rw [← (Prod.mk.inj e').1, (close_lay P lt j).2.1, show ({ d with hd.memo := [] } : Draft Term).tr = d.tr from rfl, D.au.2.1, ck, ta e (ev ▸ .head _)]
      simp [coD, H, Term.ofList, Old, symEnv]
  rcases step_ng st with ⟨a, n, tip, rfl⟩ | ⟨k, _⟩
  case inr => exact ⟨fun m u r z a => (keep m (k.2 ▸ u) r z a).1, fun r z a o m u => (keep m (k.2 ▸ u) r z a).2 o, no, nc, gr⟩
  have e2 : v.ev = .deliver a (LedgerRules.nm (symEnv accts roles lt) v n) tip :: w.ev := by
    obtain ⟨_, _, st⟩ := bind_some st; unchg st w; cases st; rfl
  rcases c _ _ _ e2 with c | ⟨c1, c2, c3⟩
  · exact ⟨fun m u r z a => (keep m (c m u) r z a).1, fun r z a o m u => (keep m (c m u) r z a).2 o, no, nc, gr⟩
  have F : v.got = w.got ++ [n] ∧ v.plan? = w.plan? := by obtain ⟨_, _, st⟩ := bind_some st; unchg st w; cases st; exact ⟨rfl, rfl⟩
  have cl : ∀ r x, w.plan? r = some x → x.closed = true ∧ ∃ f, ∀ n ∈ ((cD lt P two Kc).made x.plan f).2, Nd w n := fun r x b => by
    obtain ⟨y, u, f, q⟩ := c3 r x b; obtain ⟨x', a, k⟩ := h.nc y u r f q; cases a.1.symm.trans b; exact ⟨a.2, f, k⟩
  refine ⟨fun m u r z b k mk s3 => ?_, fun r z b o => by rw [F.2] at b; simp [(cl r z b).1] at o, no, nc, gr⟩
  rw [F.1] at u; rcases List.mem_append.1 u with u | u
  · exact (keep m u r z b).1 k mk s3
  cases List.mem_singleton.1 u; rw [F.2] at b
  obtain ⟨k', ⟨y, my, y1, y2, y3⟩, s3⟩ : ∃ k' : Note Term, Nd w k' ∧ S3 k' n := by
    rcases (made_at hP i b mk).2 with q | q
    · exact ⟨k, h.no r z b k q, s3⟩
    · obtain ⟨f, t⟩ := (cl r z b).2; obtain ⟨k', u, q⟩ := q f; exact ⟨k', t k' u, q.1.trans s3.1, q.2.1.trans s3.2.1, q.2.2.trans s3.2.2⟩
  obtain ⟨k2, yk⟩ := Option.isSome_iff_exists.1 y2; obtain rfl : k2 = k' := cm_inj (((i.name y my).nid _ yk).trans y1)
  obtain ⟨ρ, yr⟩ := Option.isSome_iff_exists.1 y3
  obtain ⟨y', my', z1, z2, z3⟩ : ∃ y' ∈ v.names, y'.nid = y.nid ∧ y'.note = some k2 ∧ y'.ref = some ρ := by
    rw [en]; exact nameS_keep xs w ⟨y, my, rfl, yk, yr⟩
  unfold LedgerRules.nm nmS at c1 c2; dsimp only at c1 c2
  cases ei : v.names[v.names.findIdx (·.nid == (sv n).1)]? with
  | none => simp [ei] at c2
  | some z =>
    have li := (List.getElem?_eq_some_iff.1 ei).1; have zn : z.nid = (sv n).1 := (List.getElem?_eq_some_iff.1 ei).2 ▸ eq_of_beq (List.findIdx_getElem (w := li))
    rw [ei, Option.bind_some] at c1 c2
    cases e' : z.note with
    | none => simp [e'] at c2
    | some n' =>
      obtain rfl : n' = n := cm_inj (((iv.name z (List.mem_of_getElem? ei)).nid _ e').trans zn)
      simp only [e', Option.bind_some] at c1 c2
      cases q : List.findIdx? _ v.names <;> rw [q] at c1
      · have := List.findIdx?_eq_none_iff.1 q y' my'
        have e2 : (cD lt P two Kc).cls k2 = (cD lt P two Kc).cls n' := by show (symOps lt).H _ [k2.rcm, k2.psi] = _; rw [s3.2.1, s3.2.2]; rfl
        rw [z2, z3] at this; change (_ && true && (_ == _)) = false at this; simp [e2] at this
        obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem my'
        have ij := (List.getElem?_inj (i := j) (j := v.names.findIdx (·.nid == (sv n').1)) (by simpa using lj) nd).1 (by
          rw [List.getElem?_map, List.getElem?_map, ei, List.getElem?_eq_getElem lj]; exact congrArg some (this.trans zn.symm))
        rw [← ij, List.getElem?_eq_getElem lj] at ei; cases ei
        exact Nat.lt_irrefl _ (h.gr y my _ (yr.trans (z3.symm.trans c2)))
      · rw [Option.getD_some] at c1; subst c1; obtain ⟨_, k, _⟩ := List.findIdx?_eq_some_iff_getElem.1 q
        rw [(List.getElem?_eq_some_iff.1 ei).2] at k; simp [zn] at k
end LedgerRules.Priv.DeliverySim.PostAnswers
