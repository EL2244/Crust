import DevicePrivacy.LedgerRules.RelatedWorldsTransfer
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The second clause of PrivOn (admissibility), whatever the leak. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
theorem can_cl {K} {d : Doc W} : can E K d = true ↔ d.Cl (E.knows K · = true) := can_iff
theorem steps_can {K held} : ∀ {st : Steps c} {tab tb}, runSteps E w (some K) held tab st = some tb → (docSteps st).Cl (E.knows K · = true)
  | [], _, _, _ => cl_nil
  | .own f x :: _, _, _, e => by
    replace e := bind_some e; obtain ⟨_, k, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    have k := Bool.and_eq_true_iff.1 (guard_some.1 k)
    exact cl_cons.2 ⟨cl_cons.2 ⟨cl_n, cl_cons.2 ⟨can_cl.1 k.2, cl_cons.2 ⟨can_cl.1 k.1, cl_nil⟩⟩⟩, steps_can e⟩
  | .via x l :: _, _, _, e => by
    replace e := bind_some e; obtain ⟨_, k, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨_, _⟩, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    have k := Bool.and_eq_true_iff.1 (guard_some.1 k)
    exact cl_cons.2 ⟨cl_cons.2 ⟨cl_n, cl_cons.2 ⟨can_cl.1 k.1, cl_map.2 fun f m => can_cl.1 (List.all_eq_true.1 k.2 f m)⟩⟩, steps_can e⟩
theorem mapM_all {α β} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome = true) ↔ (l.mapM f).isSome = true
  | [] => by simp
  | a :: l => by rw [List.forall_mem_cons, mapM_all, List.mapM_cons]; cases f a <;> cases l.mapM f <;> simp
theorem plan_can {p d tip q tape} : (Move.plan (c := c) p d tip q tape).input.Cl (E.knows w.K · = true) ↔
    ∀ x, .word x ∈ q.outs.map (·.1) ++ [q.chg] → E.knows w.K x = true := by
  refine cl_list.trans ⟨fun h x m => h _ (List.mem_filterMap.2 ⟨_, m, rfl⟩) x (.head _), fun h _ m => ?_⟩
  obtain ⟨y, k, e⟩ := List.mem_filterMap.1 m
  cases y <;> cases e; exact cl_w.2 (h _ k)
/-- the coalition knows what it writes -/
theorem input_can {m} (h : step E w m = some v) : can E w.K m.input = true := by
  rw [can_cl]
  cases m with
  | plan p d tip q =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, a, h⟩ := h
    replace h := bind_some h; obtain ⟨_, b, -⟩ := h
    refine plan_can.2 fun x m => (List.mem_append.1 m).elim (fun m => ?_) fun m => (ite_some (List.mem_singleton.1 m ▸ b :)).1
    obtain ⟨y, m, e⟩ := List.mem_map.1 m; obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    have := mapM_all.2 (congrArg Option.isSome a) (y, i) (List.mem_zipIdx_iff_getElem?.2 m)
    simpa [e, payee] using this
  | join =>
    obtain ⟨_, g, -⟩ := bind_some h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true, List.all_eq_true] at g
    exact cl_map.2 fun a m => can_cl.1 (g.1.2 a m)
  | pressX => obtain ⟨_, g, -⟩ := bind_some h; exact cl_tup.2 (by simpa [cl_n] using can_cl.1 (Bool.and_eq_true_iff.1 (guard_some.1 g)).1)
  | answer =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, e, -⟩ := h
    obtain ⟨_, e, -⟩ := Option.bind_eq_some_iff.1 e
    exact cl_tup.2 (by simpa [cl_n] using ⟨steps_can e, cl_map.2 fun f m => can_cl.1 (List.all_eq_true.1 (guard_some.1 g) f m)⟩)
  | forge =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    obtain ⟨_, e, -⟩ := bind_some h
    exact cl_tup.2 (by simpa [cl_n] using ⟨can_cl.1 (guard_some.1 g), steps_can e⟩)
  | offer =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    obtain ⟨_, e, -⟩ := bind_some h
    obtain ⟨_, e, -⟩ := Option.bind_eq_some_iff.1 e
    exact cl_tup.2 (by simpa using ⟨can_cl.1 (Bool.and_eq_true_iff.1 (guard_some.1 g)).1, steps_can e⟩)
  | deliver =>
    obtain ⟨_, g, -⟩ := bind_some h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    exact cl_tup.2 (by simpa [cl_n] using can_cl.1 g.1.1)
  | _ => exact cl_nil
theorem some_bind {α β} {a : Option α} {f : α → Option β} (x) (e : a = some x) (h : (f x).isSome = true) : (a >>= f).isSome = true := e ▸ h
theorem bind_all {α β} {a : Option α} {f : α → Option β} (e : a.isSome = true) (h : ∀ x, (f x).isSome = true) : (a >>= f).isSome = true := by
  cases a; cases e; exact h _
theorem plan_runs {p d tip q tape} (f : (Move.plan p d tip q tape).formed E w = true) (k : can E w.K (Move.plan (c := c) p d tip q tape).input = true) :
    (step E w (.plan p d tip q tape)).isSome = true := by
  have k := plan_can.1 (can_cl.1 k)
  simp only [Move.formed, Bool.and_eq_true, decide_eq_true_eq] at f
  have py : ∀ y ∈ q.chg :: q.outs.map (·.1), (payee E w y).isSome = true := fun y m => by
    have := List.all_eq_true.1 f.2 y m
    cases y with
    | acct => simpa [payee] using this
    | word x => simpa [payee] using k x (by simpa [or_comm] using m)
  refine some_bind _ (List.getElem?_eq_getElem f.1.1.1.1.1) (some_bind () (guard_some.2 (by simp only [Bool.and_eq_true, decide_eq_true_eq, f, and_self]))
    (bind_all (mapM_all.1 fun y m => ?_) fun _ => bind_all (py _ (.head _)) fun _ => ?_))
  · rw [Option.isSome_map]; exact py _ (.tail _ (List.mem_map_of_mem (AccountWord.zi m)))
  · dsimp only; split; rfl; split <;> rfl
def tagD {α} : Doc α → Option Int | .cons (.n k) _ => some k | _ => none
theorem PR.tag {α β} {R : α → β → Prop} {d d'} (h : PR R d d') : tagD d = tagD d' := by
  cases h with | cons a => cases a <;> rfl | _ => rfl
def mtag : Move c → Nat | .pressX .. => 1 | .answer .. => 2 | .forge .. => 3 | .offer .. => 4 | .deliver .. => 5 | _ => 0
omit [DecidableEq W] in
theorem tag_plan {p d tip q tape} : tagD (Move.plan (c := c) p d tip q tape).input = none := by
  unfold Move.input; dsimp only; generalize _ ++ [q.chg] = l
  induction l with | nil => rfl | cons a _ i => cases a; exact i; rfl
end
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
  {w : World (KC P two R lt)} {w' : World (KC P two R lt')}
theorem tag_eq (m : Move (KC P two R lt)) : ((tagD m.input).getD 0).toNat = mtag m := by
  cases m with
  | plan => rw [tag_plan]; rfl
  | join _ _ hos => cases hos <;> rfl
  | _ => rfl
theorem PR.mtag {Q} {m : Move (KC P two R lt)} {m' : Move (KC P two R lt')} (h : PR Q m.input m'.input) : mtag m = mtag m' := by
  rw [← tag_eq, h.tag, tag_eq]
theorem Tw.admit (t : Tw accts roles S w w') (hv : P.vt = .empty) {m m' v} (h : PR (C2 S) m.input m'.input)
    (f : m'.formed (symEnv accts roles lt') w' = true) (e : step (symEnv accts roles lt) w m = some v) :
    (step (symEnv accts roles lt') w' m').isSome = true := by
  have k := t.can h (input_can e)
  cases m' with
  | plan => exact plan_runs f k
  | join =>
    simp only [Move.formed, Bool.and_eq_true] at f
    exact some_bind () (guard_some.2 (by
      simp only [Bool.and_eq_true]; exact ⟨⟨f.1, List.all_eq_true.2 fun a m => rfl⟩, f.2⟩)) rfl
  | pressX =>
    refine some_bind () (guard_some.2 (Bool.and_eq_true_iff.2 ⟨can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.head _))), f⟩)) ?_
    split <;> rfl
  | deliver =>
    have f := Bool.and_eq_true_iff.1 f
    exact some_bind () (guard_some.2 (by
      simp only [Bool.and_eq_true]; exact ⟨⟨can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.head _))), f.1⟩, f.2⟩)) rfl
  | forge =>
    cases m with
    | forge =>
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      obtain ⟨_, e, -⟩ := bind_some e
      have .cons _ (.cons _ (.cons _ (.cons s _))) := h
      obtain ⟨tb, a, -⟩ := t.steps hv s t.kf t.b.good e
      exact some_bind () (guard_some.2 (can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.head _))))) (some_bind _ a rfl)
    | _ => cases h.mtag
  | offer k1 =>
    cases m with
    | offer k0 =>
      obtain ⟨_, _⟩ := k0; obtain ⟨_, _⟩ := k1
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      obtain ⟨_, e, -⟩ := bind_some e
      obtain ⟨_, e, re⟩ := Option.bind_eq_some_iff.1 e
      have .cons _ (.cons (.cons p _) (.cons s _)) := h
      obtain ⟨tb, a, r⟩ := t.steps hv s t.kf t.b.good e
      obtain ⟨y, rfl, rfl⟩ := lift_pack t.u p
      obtain ⟨cl, b⟩ := r.restrict ((congrArg (restrict _) (pfacts_nat (oh_l t.u lt) y)).symm.trans re)
      exact some_bind () (guard_some.2 (Bool.and_eq_true_iff.2 ⟨can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.head _)), rfl⟩))
        (some_bind cl (Option.bind_eq_some_iff.2 ⟨_, a, (congrArg (restrict _) (pfacts_nat (oh_r t.u t.o) y)).trans b⟩) rfl)
    | _ => cases h.mtag
  | answer =>
    cases m with
    | answer =>
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      replace e := bind_some e; obtain ⟨⟨_, _⟩, -, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      obtain ⟨_, e, -⟩ := bind_some e
      obtain ⟨_, e, re⟩ := Option.bind_eq_some_iff.1 e
      have .cons _ (.cons _ (.cons s (.cons p _))) := h
      obtain ⟨tb, a, r⟩ := t.steps hv s t.kf t.b.good e
      have k := cl_map.1 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.tail _ (.head _))))
      obtain ⟨y, rfl, rfl⟩ := lift_facts t.u p
      obtain ⟨cl, b⟩ := r.restrict re
      obtain ⟨f1, f2⟩ := Bool.and_eq_true_iff.1 f
      obtain ⟨s, f1⟩ := Option.isSome_iff_exists.1 f1
      obtain ⟨_, _, q, -⟩ := List.lookup_eq_some_iff.1 f1
      exact some_bind s f1 (some_bind () (guard_some.2 (List.all_eq_true.2 fun f m => can_cl.2 (k f m)))
        (some_bind _ (List.getElem?_eq_getElem (t.b.read.heard (_, s) (q ▸ List.mem_append_right _ (.head _))))
          (some_bind _ (List.getElem?_eq_getElem (of_decide_eq_true f2)) (some_bind cl (Option.bind_eq_some_iff.2 ⟨_, a, b⟩) rfl))))
    | _ => cases h.mtag
  | _ => exact f
theorem tw_of (a : Sane accts roles w) (b : Sane accts roles w') (u : BiU S) (o : OrdPair lt lt' (C2 S))
    (h : PR (C2 S) (.list (w.view.map (·.wire lt))) (.list (w'.view.map (·.wire lt')))) : Tw accts roles S w w' := by
  rw [← wire_list, ← wire_list] at h
  have x := (unwire h).mem; have y := (unwire (h.flip.mono fun _ _ _ _ => Cl.flip)).mem
  rw [toList_list, toList_list] at x y
  exact ⟨a, b, u, o, x, y⟩
theorem PR.last {α β} {R : α → β → Prop} {l l' a b} (h : PR R (.list (l ++ [a])) (.list (l' ++ [b]))) : PR R a b := by
  obtain ⟨z, q, e1, e2⟩ := h.unlist
  have e1 := congrArg List.getLast? e1; have e2 := congrArg List.getLast? (dlist_inj e2)
  rw [List.getLast?_concat, List.getLast?_map] at e1 e2
  obtain ⟨y, m, rfl⟩ := Option.map_eq_some_iff.1 e1.symm
  rw [m] at e2; cases e2; exact q y (List.mem_of_getLast? m)
/-- equal recipes are admissible in both plays or in neither -/
theorem admit_K (hv : P.vt = .empty) : Admit (designQ P two R) := by
  intro accts roles p q np nq m0 m1 _ f0 f1 e
  obtain ⟨_, u, o⟩ := oeq_iff.1 e
  have .cons i h := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  have t := tw_of (sane (hv ▸ rfl) p.ok np) (sane (hv ▸ rfl) q.ok nq) u o h
  refine Bool.eq_iff_iff.2 ⟨fun s => ?_, fun s => ?_⟩ <;> obtain ⟨v, s⟩ := Option.isSome_iff_exists.1 s
  · exact t.admit hv i.last f1 s
  · exact t.symm.admit hv (i.last.flip.mono fun _ _ _ _ => Cl.flip) f0 s
end DevicePrivacy.LedgerRules.Criterion
#print axioms LedgerRules.Criterion.admit_K
