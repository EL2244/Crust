import Consensus.Witness.Wide.Runs
import Consensus.Kept.Statement
/-! # Runs under a duty that reads bodies

Four members on the toy suite in which the digest of a header differs from that of its body, and epochs of six heights.
The state after a block is the first of the 49 bytes of its body, which the toy digest leaves out, so the headers do not
show it. Each block must raise it by one. -/
noncomputable section
namespace Consensus.Kept.Witness.Bodies
open Common Finset Consensus.Witness Consensus.Witness.Wide

/-- The bodies of a block and of its parent. -/
abbrev Data := Bytes × Bytes
def body (x : Bytes) : Bytes × Bytes := (ascii "simplex-lists/body", x)
/-- The data are the bodies that the two headers name. -/
def Named (S : Suite) (g : Grounds) (a : Data) : Prop :=
  S.hash (body a.1).1 a.1 = g.block.body ∧ S.hash (body a.2).1 a.2 = g.parent.body
/-- And the block raises the state by one. -/
def Valid (S : Suite) (g : Grounds) (a : Data) : Prop := Named S g a ∧ a.1.headD 0 = a.2.headD 0 + 1
/-- The journal and, if test is set, the test of each new block on its body and on the state under it. -/
def duty (S : Suite) (test : Bool) : Duty Data where
  keeps log
    | (.vote i T j s g, a) => (∀ s' g' e, Did (view log) (.vote i T j s' g') → ¬ Conflict e s' s) ∧
        (test → ∀ p, s = .notarize p → g.block = g.parent ∨ Valid S g a)
    | _ => True
  reads
    | (.vote _ _ _ (.notarize _) _, a) => [body a.1, body a.2]
    | _ => []
theorem duty_fits (S test) : (duty S test).Journal := fun _ _ _ _ _ _ _ h => h.1

/-! ## Tests that the kernel can run -/

def ruleK (G : Setting) (log : Log) (T : Term) (g : Grounds) : Subject → Bool
  | .notarize p =>
    decide (p.payload = (digest (S G) g.block).1 ∧ epochOf G.length g.block.height = p.epoch ∧ p.parent < p.view ∧
    (∀ w, p.parent < w → w < p.view → .nullify p.epoch w ∈ g.lists.map (·.1)) ∧
    (if p.parent = 0 then Origin G log T p.epoch g.parent else ∃ u,
      let r : Proposal := ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩
      .notarize r ∈ g.lists.map (·.1) ∨ .finalize r ∈ g.lists.map (·.1)) ∧ Link G g.parent g.block)
  | .finalize p => decide (.notarize p ∈ g.lists.map (·.1))
  | _ => false
def allowedK (G : Setting) (log : Log) : Call → Bool
  | .draw => true
  | .launch g => decide (g.height = 0) && !launchedB log
  | .vote i T j s g => decide (Live log i ∧ T.Fits (S G) ∧ Holds log T j i ∧
      ∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) && ruleK G log T g s
  | .corrupt i => decide (Live log i)
  | .accept T h why => decide (T.Fits (S G) ∧ (Did log (.launch T.turn) ∨ ∃ T', Accepted log T' T.turn) ∧
      (∀ l ∈ why.lists G h, Passes (S G) T l.1 l.2) ∧ why.Enough G log T h)
  | _ => false
theorem allowed {G log c} (h : allowedK G log c = true) : Allowed G log c := by
  cases c with
  | draw => trivial
  | launch g =>
    simp only [allowedK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨h.1, (launchedB_iff _).1 h.2⟩
  | vote i T j s g =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, a2, a3, a4⟩ := of_decide_eq_true a
    refine ⟨a1, a2, a3, a4, ?_⟩
    cases s with
    | notarize p =>
      obtain ⟨a, b, c, d, e, f⟩ := of_decide_eq_true b
      refine ⟨a, b, c, d, ?_, .inl f⟩
      split_ifs at e ⊢ <;> exact e
    | finalize p => simp only [ruleK] at b; have := of_decide_eq_true b; exact this
    | _ => cases b
  | corrupt => simp only [allowedK] at h; have := of_decide_eq_true h; exact this
  | accept => simp only [allowedK] at h; have := of_decide_eq_true h; exact this
  | _ => cases h
instance (S : Suite) (g : Grounds) (a : Data) : Decidable (Named S g a) := by unfold Named; infer_instance
instance (S : Suite) (g : Grounds) (a : Data) : Decidable (Valid S g a) := by unfold Valid; infer_instance
def keepsK (test : Bool) (log : Moves Data) : Call × Data → Bool
  | (.vote i T j s g, a) => ((votesB (view log) T j i).all fun s' => !conflictB s' s) &&
      (!test || match s with | .notarize _ => decide (Valid toy₂ g a) | _ => true)
  | _ => true
theorem kept {test log m} (h : keepsK test log m = true) : (duty toy₂ test).keeps log m := by
  obtain ⟨c, a⟩ := m
  cases c with
  | vote i T j s g =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨?_, ?_⟩
    · rintro s' g' e ⟨r, m⟩ hx
      have := List.all_eq_true.1 h1 s' (List.mem_filterMap.2 ⟨_, m, by simp⟩)
      simp [(conflictB_iff s' s).2 ⟨e, hx⟩] at this
    · rintro rfl p rfl
      exact .inr (by simpa using h2)
  | _ => trivial
/-- Each move met the rule and the duty, and got a reply that the toy store can give. -/
def passB (test : Bool) (n : ℕ) : Moves Data → Bool
  | [] => true
  | (m, r) :: early => allowedK (chain₂ 6) (view early) m.1 && keepsK test early m && replyB n (view early) (m.1, r) &&
      passB test n early
theorem pass_tail {test n} : ∀ (l done : Moves Data), passB test n (l ++ done) = true → passB test n done = true
  | [], _, h => h
  | _ :: l, done, h => pass_tail l done (Bool.and_eq_true_iff.1 h).2
def script : List (Call × Data) → Adversary Data
  | [] => .ret ()
  | m :: ms => .ask m fun _ => script ms
theorem can_script {test n} (todo done : Moves Data) (h : passB test n (todo.reverse ++ done) = true) (tr) :
    ∃ st, Can (((script (todo.map (·.1))).serve (answer (duty toy₂ test) (chain₂ 6)) done).serve (store toy n)
      ((keys (view done)).map fun k => (k, k), tr)) (((), todo.reverse ++ done), st) := by
  induction todo generalizing done tr with
  | nil => exact ⟨_, rfl⟩
  | cons x todo ih =>
    obtain ⟨m, r⟩ := x
    rw [List.reverse_cons, List.append_assoc] at h ⊢
    have one := pass_tail _ _ h
    simp only [List.singleton_append, passB, Bool.and_eq_true] at one
    have ok : Allows (duty toy₂ test) (chain₂ 6) done m := ⟨allowed one.1.1.1, kept one.1.1.2⟩
    obtain ⟨t1, h1⟩ := can_shows (n := n) (m.1.shows (chain₂ 6)) (by
      rw [← shows_real, shows_eq]; simp only [List.mem_map]; rintro k ⟨x, _, rfl⟩; exact ⟨_, _, _, rfl⟩)
      ((keys (view done)).map fun k => (k, k)) tr
    obtain ⟨t2, h2⟩ := can_act₂ (L := 6) (view done) m.1 r one.1.2 t1
    obtain ⟨st, h3⟩ := ih ((m, r) :: done) h t2
    refine ⟨st, ?_⟩
    simp only [List.map_cons, script, Prog.serve, answer, ok, if_true]
    exact can_serve_bind (a := (r, (m, r) :: done)) (can_serve_bind h1 (can_serve_bind h2 rfl)) h3
theorem supported {test n} (steps : Moves Data) (h : passB test n steps.reverse = true) :
    steps.reverse ∈ (Env.closed.law (play (duty toy₂ test) (chain₂ 6) n (script (steps.map (·.1))))).support := by
  obtain ⟨st, h⟩ := can_script (test := test) (n := n) steps [] (by simpa using h) []
  rw [List.append_nil] at h
  exact can_law _ _ (can_bind (can_serve_bind h rfl) rfl)
theorem unforged {G log} (h : eachB (cleanB real G · (keys log)) log = true) : Clean G log := clean_real _ _ ▸ clean h
theorem apart {D : Duty Data} {G log} (us : List (Bytes × Bytes))
    (h : ((inputs D log).all (· ∈ us) && decide (us.map fun x => (G.hash x.1 x.2).1).Nodup) = true) :
    ¬ Collides D G log := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rintro ⟨x, hx, y, hy, ne, e⟩
  exact ne (List.inj_on_of_nodup_map h.2 (h.1 x hx) (h.1 y hy) (congrArg (·.1) e))

/-! ## The runs -/

def plain (l : Log) : Moves Data := l.map fun x => ((x.1, ([], [])), x.2)
/-- Three members notarize x on y with the two bodies in hand, which hold the states m and k, and finalize it, and x is
accepted. -/
def round (w u : U64) (y x : Header) (k m : Fin 256) (l : List (Subject × Cert) := []) : Moves Data :=
  (votes T4 0 [0, 1, 2] (.notarize (pr w u x)) ⟨x, y, l⟩).map (fun v => ((v.1, (m :: x.body.1, k :: y.body.1)), v.2)) ++
    plain (votes T4 0 [0, 1, 2] (.finalize (pr w u x)) ⟨x, y, [(.notarize (pr w u x), cert T4 [0, 1, 2])]⟩ ++
      accepts T4 x (.finalized 0 w u (cert T4 [0, 1, 2])))
def begin : Moves Data := plain (draws 4 ++ [(.launch b0, none)] ++ leaks [3])
def steps : Moves Data := begin ++ round 1 0 b0 b1 10 11 ++ round 2 1 b1 b2 11 12 [(.notarize (pr 1 0 b1), cert T4 [0, 1, 2])]
/-- The body of b1 takes the state from 10 to 16. -/
def jump : Moves Data := begin ++ round 1 0 b0 b1 10 16
def known (l : List (Fin 256 × Header)) := us T4 ++ l.map fun x => body (x.1 :: x.2.body.1)

/-- Under the test on bodies, a run with no forgery and no collision on headers, committees or bodies makes a header of
height 2 trusted, and an honest party has tested it on its body. In the run shown one key leaks. -/
theorem run : ∃ (G : Setting) (n : ℕ) (A : Adversary Data) (log : Moves Data) (h : Header), 2 ≤ G.length ∧
    log ∈ (Env.closed.law (play (duty (S G) true) G n A)).support ∧ Clean G (view log) ∧
    ¬ Collides (duty (S G) true) G log ∧ Trusted (view log) h ∧ h.height = 2 ∧ Tested (duty (S G) true) G log h := by
  refine ⟨chain₂ 6, 4, _, steps.reverse, b2, by decide, supported steps (by decide +kernel),
    unforged (by decide +kernel), apart (known [(10, b0), (11, b1), (12, b2)]) (by decide +kernel),
    taken (T := T4) (.genesis (by decide +kernel)) (by decide +kernel), rfl,
    2, T4, 2, pr 2 1 b2, ⟨b2, b1, [(.notarize (pr 1 0 b1), cert T4 [0, 1, 2])]⟩, (12 :: b2.body.1, 11 :: b1.body.1), some [2],
    steps.reverse.drop 5, ?_, rfl, by decide +kernel, kept (by decide +kernel)⟩
  refine List.IsSuffix.trans (List.suffix_iff_eq_drop.2 ?_) (List.drop_suffix 4 _)
  decide +kernel

/-- Control: under the journal alone, a run with no forgery and no collision, in which each notarize vote comes with the
bodies that its headers name, makes a header trusted on which no honest party kept the test on bodies. -/
theorem unread : ∃ (G : Setting) (n : ℕ) (A : Adversary Data) (log : Moves Data) (h : Header), 2 ≤ G.length ∧
    log ∈ (Env.closed.law (play (duty (S G) false) G n A)).support ∧ Clean G (view log) ∧
    ¬ Collides (duty (S G) false) G log ∧ Trusted (view log) h ∧ ¬ Did (view log) (.launch h) ∧
    (∀ i T j p g a r, ((.vote i T j (.notarize p) g, a), r) ∈ log → Named (S G) g a) ∧
    ¬ Tested (duty (S G) true) G log h := by
  refine ⟨chain₂ 6, 4, _, jump.reverse, b1, by decide, supported jump (by decide +kernel),
    unforged (by decide +kernel), apart (known [(10, b0), (16, b1)]) (by decide +kernel),
    taken (T := T4) (.genesis (by decide +kernel)) (by decide +kernel), by decide +kernel, fun i T j p g a r m => ?_, ?_⟩
  · have all : jump.reverse.all (fun x => match x.1 with
        | (.vote _ _ _ (.notarize _) g, a) => decide (Named toy₂ g a)
        | _ => true) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.1 all _ m)
  rintro ⟨i, T, j, p, g, a, r, early, he, -, -, -, keep⟩
  have none : jump.reverse.all (fun x => match x.1 with
      | (.vote _ _ _ (.notarize _) g, a) => !decide (g.block = g.parent ∨ Valid toy₂ g a)
      | _ => true) = true := by decide +kernel
  have := List.all_eq_true.1 none _ (he.subset List.mem_cons_self)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact this (keep rfl p rfl)

end Consensus.Kept.Witness.Bodies
