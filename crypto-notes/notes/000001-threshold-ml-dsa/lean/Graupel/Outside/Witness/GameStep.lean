import Graupel.Outside.Witness.GamePlay
/-! The steps of a light signer on the answers of honest evaluators -/
noncomputable section
namespace Graupel.Outside.Control
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Graupel.Control hiding round asks Plays Conf Shape Player breaker
open Common.Hop (eval eval_bind eval_map eval_pure eval_call)
variable {Λ : Form} {D : Finset Member} {α : Type} {f : (z : Oracle) → z.Ans} {x₀ : Λ.W.Entries} {keys : Party → Key}
  {test : Λ.Test → Prop} {u : Λ.State} {r : ℕ} {i : Party} {y : Λ.Added}

variable (f) in
/-- The output of the evaluation. -/
def out (table : Table) (x : Query) : Option (Λ.Block ⊕ Ciphertext) :=
  eval f (Λ.blocks table x >>= fun l => Λ.output table l x.step)
variable (f) in
def Tidy (table : Table) (i : Party) (u : Λ.State) : Prop := ∀ x ∈ u.took, Λ.Matches i x.1.t x.2 (out f table x.1)
theorem sure_up {p : Graupel.Code Λ.E α} {P} (h : Sure (answers (Λ.named x₀) f keys) p P) : Sure (ψ f x₀ keys test) (up p) P :=
  h.via fun c => by rw [← phi_eq]; exact rfl
/-- The step leaves the added fields of the state as they are. -/
def Keeps (u u' : Λ.State) : Prop := u'.entries = u.entries ∧ u'.source = u.source ∧ u'.took = u.took
theorem sure_asBase {x Q} (h : Sure (answers (Λ.named x₀) f keys) (Graupel.step u.base r x) Q) :
    Sure (ψ f x₀ keys test) (asBase u r x) fun z => Q (z.1, z.2.base) ∧ Keeps u z.2 :=
  sure_map.2 ((sure_up h).mono fun _ q => ⟨q, rfl, rfl, rfl⟩)
theorem move_command {c x} (h : input u.base.secrets (.inl c) = some x) : Λ.move i r (.inl c) u = asBase u r x := by
  unfold move; rw [Sum.map_inl, id, h]; rfl
theorem move_message {x} (h : input u.base.secrets (.inr x) = some x) :
    Λ.move i r (.inr (x, y)) u = if i ∈ Λ.light then Form.step u r x y else asBase u r x := by
  unfold move; rw [Sum.map_inr, h]; rfl
theorem move_plain {x} (h : input u.base.secrets (.inr x) = some x) (h' : i ∈ Λ.light → ¬ Departs Λ (u.base.run r) x) :
    Λ.move i r (.inr (x, y)) u = asBase u r x := by
  rw [move_message h]
  split_ifs with l
  exacts [light_other (h' l), rfl]
variable {t : Task} {string : Seed} {tid rid view : Digest} {o : Opener} {L : ByParty Digest} {b : Bodies} {table : Table}
variable (f) in
def coinOf (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) : Digest :=
  f (.coin tid L (t.signers.sort.map fun j => (streamsOf t.signers (fun j o => f (.coinCommit tid j o)) o j).getD 0))
theorem sure_toss {o' : ByParty Opener} (fit : ∀ j ∈ t.signers, L j = some (f (.coinCommit tid j ((o' j).getD 0))).1) :
    Sure (answers (Λ.named x₀) f keys) (toss t tid L o') (· = some (coinOf f t tid L o')) := by
  unfold toss
  with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) fit) ?_
  exact Sure.image (sure_oracle _)
theorem out_block (coin) (b : Fin (t.extra + 1)) : out (Λ := Λ) f table ⟨t, L, coin, .block (b.castLE t.extra.2)⟩ =
    some (.inl (trueBlock f table coin (b.castLE t.extra.2))) := by
  unfold out; rw [eval_bind, eval_blocks]
  exact congrArg (Option.map Sum.inl) (List.getElem?_ofFn.trans (dif_pos b.2))
theorem light_openers {o' : ByParty Opener} (run : u.base.run r = .coinOpened t string tid o L)
    (id : u.base.secrets.id = i) (ok : On (· ∈ t.signers) o' ∧ o' i = some o)
    (fit : ∀ j ∈ t.signers, L j = some (f (.coinCommit tid j ((o' j).getD 0))).1)
    (passes : ∀ α, Λ.V.fits (Λ.V.eval table α).2.2) (new : ∀ d, u.base.batch d = none)
    (given : ∀ b : Fin (t.extra + 1), let coin := coinOf f t tid L o'; let B := trueBlock f table coin (b.castLE t.extra.2)
      ∃ words, givenOf t y b = whole B words ∧
        Vouches test (.block ((Λ.named x₀).hash (.batch tid L coin)) (b.castLE t.extra.2) (Λ.digests B)) words)
    (e : rid = batchId (Λ.named x₀) f table t tid L o') :
    Sure (ψ f x₀ keys test) (Form.step u r (.coinOpeners o') y) fun z => (∃ k : ByAttempt (Kept Λ.E × Digest × Rounded),
      (z.1, z.2.base) = (.commitments rid fun a => (k a).map (·.2),
        (u.base.put r (.bound rid)).store rid (.committed t fun a => (k a).map fun v => (v.1, v.2.1))) ∧
      ∀ a, ((k a).isSome ↔ t.Has a) ∧ ∀ v ∈ k a, v.2.1 = (f (.wCommit rid a u.base.secrets.id v.1.opener)).1) ∧
      z.2.entries = u.entries ∧ z.2.source rid = Query.mk t L (coinOf f t tid L o') ∧ (Tidy f table i u → Tidy f table i z.2) ∧
      z.2.took ≠ [] := by
  choose words same vouches using given
  rw [light_coin run, if_neg (not_not.2 (id ▸ ok))]
  refine Sure.next (sure_up (sure_toss fit)) ?_
  dsimp only
  refine Sure.next (sure_up (sure_hash _)) (Sure.next (sure_eval (quiet_blocksPass ..)) ?_)
  rw [eval_blocksPass, if_neg (not_not.2 (show BlocksPass _ _ _ _ _ from fun b => by
    rw [same b]; exact ⟨vouches b, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩))]
  refine Sure.next (v := rid) (sure_up ((sure_hash _).mono fun _ h => h.trans ?_)) ?_
  · rw [e]; unfold batchId
    simp only [same, List.map_ofFn]; rfl
  rw [if_neg (not_not.2 ⟨fun b => by rw [same b]; exact passes _, new _⟩)]
  refine (sure_up (forEach_some fun a b => sure_commitW _ _ _ _ a b)).bind fun k h =>
    ⟨⟨k, rfl, fun a => ⟨?_, (h a).2⟩⟩, rfl, update_self .., fun tidy x m => ?_, by simp [noted]⟩
  · rw [(h a).1, Task.Has, isSome_getElem?, List.length_ofFn]
    omega
  · rcases List.mem_append.1 m with m | m
    · exact tidy x m
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 m
      dsimp only
      rw [out_block, same b]
      exact ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem tidy_lines {u' : Λ.State} {step : ByAttempt Step} {q : Step → Query} (src : u.source rid = q) (e : u'.took = u.took ++ lines u rid step y)
    (h : ∀ a, ∀ s ∈ step a, out (Λ := Λ) f table (q s) = some (.inr (y.cts a).ct)) (tidy : Tidy f table i u) : Tidy f table i u' := by
  intro x m
  rcases List.mem_append.1 (e ▸ m) with m | m
  · exact tidy x m
  · obtain ⟨a, -, m⟩ := List.mem_filterMap.1 m
    obtain ⟨s, m', rfl⟩ := Option.map_eq_some_iff.1 m
    dsimp only
    rw [src, h a s m']
    exact rfl
/-- What a step after the batch leaves of the added fields. -/
def Grows (f : (z : Oracle) → z.Ans) (table : Table) (i : Party) (u u' : Λ.State) : Prop :=
  u'.entries = u.entries ∧ u'.source = u.source ∧ (Tidy f table i u → Tidy f table i u') ∧ (u.took ≠ [] → u'.took ≠ [])
theorem Keeps.grows {u' : Λ.State} (h : Keeps u u') : Grows f table i u u' :=
  ⟨h.1, h.2.1, fun v => by unfold Tidy; rw [h.2.2]; exact v, fun v => by rw [h.2.2]; exact v⟩
theorem light_opened {μ kept q} {o : Attempt → ByParty Opener} {c : ByAttempt Pick} (run : u.base.run r = .opened t rid view μ b kept)
    (late : ¬ Λ.lists.ahead) (alive : u.base.Alive rid) (ok : Opened u.base.secrets t kept o) (src : u.source rid = q)
    (picked : Sure (answers (Λ.named x₀) f keys) (picks u.base.secrets.table.A t.signers rid μ b kept o)
      (· = fun a => (kept a).map fun _ => some (c a)))
    (given : ∀ a, (kept a).isSome → ∀ k ∈ c a, out (Λ := Λ) f table (q (.value a k.1)) = some (.inr (y.cts a).ct) ∧
      Vouches test (.value rid a k.1 (Λ.both (y.cts a).ct)) (y.cts a).words) :
    Sure (ψ f x₀ keys test) (Form.step u r (.openers o) y) fun z => (∃ view' live, z.2.base = u.base.put r (.told t rid view' live) ∧
      ∀ a, (live a).map (·.2) = (kept a).bind fun _ => c a) ∧ Grows f table i u z.2 := by
  have live {a k} (m : liveOf kept (fun a => (kept a).map fun _ => some (c a)) a = some k) : (kept a).isSome ∧ c a = some k.2 := by
    cases e : kept a <;> cases e' : c a <;> simp [liveOf, e, e'] at m ⊢
    rw [← m]
  rw [light_open run late, if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  refine Sure.next (sure_up picked) ?_
  rw [if_neg (by rintro ⟨a, e⟩; cases h : kept a <;> simp [h] at e)]
  refine Sure.next (sure_eval (quiet_ctsPass ..)) ?_
  rw [eval_ctsPass, if_neg (not_not.2 (show CtsPass _ _ _ from fun a s m => by
    obtain ⟨k, m', rfl⟩ := Option.map_eq_some_iff.1 m
    exact (given a (live m').1 _ (live m').2).2))]
  refine sure_skip fun view' => sure_skip fun _ => ⟨⟨view', _, rfl, fun a => ?_⟩, rfl, rfl, tidy_lines src rfl fun a s m => ?_, by simp +contextual⟩
  · cases e : kept a <;> cases e' : c a <;> simp [liveOf, e, e']
  · obtain ⟨k, m', rfl⟩ := Option.map_eq_some_iff.1 m
    exact (given a (live m').1 _ (live m').2).1
theorem light_told {live q} {v : ByAttempt (Fin P4)} (run : u.base.run r = .told t rid view live) (late : ¬ Λ.lists.ahead)
    (alive : u.base.Alive rid) (ok : On (fun a => (live a).isSome) v) (src : u.source rid = q)
    (given : ∀ a, ∀ k ∈ live a, ∀ l ∈ v a, out (Λ := Λ) f table (q (.verdict a k.2.1 l)) = some (.inr (y.cts a).ct) ∧
      Vouches test (.verdict rid a k.2.1 l (Λ.both (y.cts a).ct)) (y.cts a).words) :
    Sure (ψ f x₀ keys test) (Form.step u r (.values v) y) fun z =>
      (∃ s, z.1 = .responseShares s ∧ On (fun a => (v a).isSome) s) ∧ z.2.base.secrets = u.base.secrets ∧ Grows f table i u z.2 := by
  have now {a k} (m : nowOf live v a = some k) : live a = some k.1 ∧ v a = some k.2 := by
    cases e : live a <;> cases e' : v a <;> simp [nowOf, e, e'] at m ⊢
    simp [← m]
  rw [light_tell run late, if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  refine Sure.next (sure_eval (quiet_ctsPass ..)) ?_
  rw [eval_ctsPass, if_neg (not_not.2 (show CtsPass _ _ _ from fun a s m => by
    obtain ⟨k, m', rfl⟩ := Option.map_eq_some_iff.1 m
    exact (given a _ (now m').1 _ (now m').2).2))]
  refine sure_skip fun view' => (sure_up (forEach_some (P := fun _ _ => True) fun _ _ => sure_all _ fun _ => trivial)).bind
    fun s h => ⟨⟨s, rfl, fun a => ?_⟩, rfl, rfl, rfl, tidy_lines src rfl fun a s m => ?_, by simp +contextual⟩
  · have := ok a
    rw [(h a).1]
    cases e : live a <;> cases e' : v a <;> simp [nowOf, e, e'] at this ⊢
  · obtain ⟨k, m', rfl⟩ := Option.map_eq_some_iff.1 m
    exact (given a _ (now m').1 _ (now m').2).1

/-! ## What honest evaluators answer -/
variable {g : (z : Oracle ⊕ G) → Form.Ans z} {k : Λ.W.Dealt} {K : Dealt}
variable (Λ k K) in
abbrev own : Group Λ.W.Entries := ⟨K.table.toPublished, Λ.T, Λ.N, Λ.lists, k.1⟩
theorem evaluate_own (fair : Fair g k K) (x : Query) : (eval (left g) (Λ.evaluate (own Λ k K) x)).2 =
    let F := Λ.named k.1; let sid := F.hash (.batch (F.hash (.task K.handle x.t)) x.L x.coin)
    (out (left g) K.table x).bind fun y => (Λ.string sid (F.hash (.blocks sid
      ((eval (left g) (Λ.blocks K.table x)).map fun B => F.hash (.block B)))) x.step y).map (y, ·) := by
  unfold evaluate out
  rw [eval_bind, fair.loads, eval_bind, eval_bind, eval_bind, eval_pure, fair.handle]
  rfl
theorem heard_true (fair : Fair g k K) (pos : 0 < Λ.lists.n₁ + Λ.lists.n₂) {γ x z s}
    (many : Λ.lists.n₁ ≤ #{e ∈ Λ.lists.outside | e ∉ D ∧ Serves Λ.W e i} ∧ Λ.lists.n₂ ≤ #{e ∈ Λ.lists.inside | e ∉ D ∧ Serves Λ.W e i})
    (h : (eval (left g) (Λ.evaluate γ x)).2 = some (z, s)) : (heard D g k γ x).bytes = some z ∧
      Vouches (fun c => Λ.W.test k.1 (k.2.2 i) c.1 i c.2.1 c.2.2) s ((heard D g k γ x).words i) := by
  have good {e} (m : e ∈ Λ.lists.members) (n : e ∉ D) : heard D g k γ x e = some (z, Λ.W.vouch (k.2.1 e) e s) := by
    rw [heard, if_pos ⟨m, n⟩, h]; rfl
  constructor
  · obtain ⟨e, m, n⟩ : ∃ e ∈ Λ.lists.members, e ∉ D := by
      rcases Nat.add_pos_iff_pos_or_pos.1 pos with p | p
      · obtain ⟨e, m⟩ := card_pos.1 (p.trans_le many.1)
        exact ⟨e, mem_union_left _ (mem_filter.1 m).1, (mem_filter.1 m).2.1⟩
      · obtain ⟨e, m⟩ := card_pos.1 (p.trans_le many.2)
        exact ⟨e, mem_union_right _ (mem_filter.1 m).1, (mem_filter.1 m).2.1⟩
    unfold Answers.bytes
    cases a : (List.finRange 256).findSome? fun e => (heard D g k γ x e).map (·.1) with
    | none => simpa [good m n] using List.findSome?_eq_none_iff.1 a e (List.mem_finRange e)
    | some z' =>
      obtain ⟨e', -, a⟩ := List.exists_of_findSome?_eq_some a
      by_cases c : e' ∈ Λ.lists.members ∧ e' ∉ D
      · rw [good c.1 c.2] at a; exact a.symm
      · rw [heard, if_neg c] at a; cases a
  · have sub {S : Finset Member} (s' : S ⊆ Λ.lists.members) : #{e ∈ S | e ∉ D ∧ Serves Λ.W e i} ≤ #{e ∈ S | e ∈ Λ.lists.members ∧
        ∃ w ∈ (heard D g k γ x).words i e, Λ.W.test k.1 (k.2.2 i) e i s w} := card_le_card fun e m => by
      obtain ⟨a, n, serves⟩ := mem_filter.1 m
      refine mem_filter.2 ⟨a, s' a, ?_⟩
      rw [Answers.words, good (s' a) n]
      exact serves k fair.law s
    exact ⟨many.1.trans (sub subset_union_left), many.2.trans (sub subset_union_right)⟩
end Graupel.Outside.Control
