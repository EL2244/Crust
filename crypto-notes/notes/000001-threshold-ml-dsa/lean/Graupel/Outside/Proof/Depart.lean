import Graupel.Outside.Proof.Plain
/-! The three steps in which a light signer takes bytes -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Common.Hop (eval eval_pure eval_bind eval_map eval_call eval_each eval_via fixed_eval noDraw_pure noDraw_bind noDraw_map noDraw_via noDraw_call)
variable {Λ : Form} {g : (z : Oracle) → z.Ans} {x : Λ.W.Entries} {p : Secrets} {u : Λ.State} {v : Seen} {r : ℕ}
  {keys keys' : Party → Key} {test : Λ.Test → Prop}

variable (g p) in
def TrueLine (l : Query × (Λ.GivenBlock ⊕ Ciphertext)) : Prop :=
  Λ.Matches p.id l.1.t l.2 (eval g (Λ.blocks p.table l.1 >>= fun b => Λ.output p.table b l.1.step))
variable (g p) in
def Took (u : Λ.State) : Prop := ∃ l ∈ u.took, ¬ TrueLine g p l
theorem get_blocks {t L coin step} {n : ℕ} {B} (h : (eval g (Λ.blocks p.table ⟨t, L, coin, step⟩))[n]? = some B) :
    ∃ l : n < 8, B = trueBlock g p.table coin ⟨n, l⟩ := by
  rw [eval_blocks, List.getElem?_ofFn] at h
  split_ifs at h with l
  exact ⟨_, (Option.some.inj h).symm⟩
theorem true_block {t L coin} {b : Fin (t.extra + 1)} {G : Λ.GivenBlock}
    (h : TrueLine g p (⟨t, L, coin, .block (b.castLE t.extra.2)⟩, .inl G)) :
    Λ.Matches p.id t (.inl G) (some (.inl (trueBlock g p.table coin (b.castLE t.extra.2)))) := by
  unfold TrueLine at h
  rw [eval_bind] at h
  simp only [Form.output, eval_pure] at h
  rcases e : (eval g (Λ.blocks p.table ⟨t, L, coin, .block (b.castLE t.extra.2)⟩))[(b.castLE t.extra.2).val]? with _ | B <;>
    rw [e] at h
  · exact h.elim
  · obtain ⟨_, rfl⟩ := get_blocks e; exact h
theorem true_value {rid a c ct} (s : ∃ t L coin, u.source rid = Query.mk t L coin)
    (h : TrueLine g p (u.source rid (.value a c), (.inr ct : Λ.GivenBlock ⊕ _))) :
    ct = Λ.V.value p.table (trueAt g p u rid a).2.1 a.position (sampleInBall (g (.H (List.ofFn c)))) := by
  obtain ⟨t, L, coin, s⟩ := s
  unfold TrueLine at h; unfold trueAt
  rw [s] at h ⊢
  rw [eval_bind] at h
  simp only [Form.output, eval_map, eval_call] at h
  rcases e : (eval g (Λ.blocks p.table ⟨t, L, coin, .value a c⟩))[a.val / 7]? with _ | B <;> rw [e] at h
  · exact h.elim
  · obtain ⟨_, rfl⟩ := get_blocks e; exact h
theorem true_verdict {rid a c l ct} (s : ∃ t L coin, u.source rid = Query.mk t L coin)
    (h : TrueLine g p (u.source rid (.verdict a c l), (.inr ct : Λ.GivenBlock ⊕ _))) :
    ct = Λ.V.reject p.table (trueAt g p u rid a).2.1 a.position (rangeOf l) := by
  obtain ⟨t, L, coin, s⟩ := s
  unfold TrueLine at h; unfold trueAt
  rw [s] at h ⊢
  rw [eval_bind] at h
  simp only [Form.output, eval_pure] at h
  rcases e : (eval g (Λ.blocks p.table ⟨t, L, coin, .verdict a c l⟩))[a.val / 7]? with _ | B <;> rw [e] at h
  · exact h.elim
  · obtain ⟨_, rfl⟩ := get_blocks e; exact h
theorem mem_lines {rid} {step : ByAttempt Step} {z : Λ.Added} {a s} (h : s ∈ step a) :
    (u.source rid s, .inr (z.cts a).ct) ∈ lines u rid step z :=
  List.mem_filterMap.2 ⟨a, List.mem_finRange a, by rw [h]; rfl⟩
theorem eval_commitW (f : (c : Call Λ.E) → c.Ans) (S s rid a) {b b' : Λ.Block}
    (h : (fun j => phaseShare p S (b.1 j)) = fun j => phaseShare p S (b'.1 j)) :
    eval f (commitW p S s rid a b') = (keptWith b' (eval f (commitW p S s rid a b)).1, (eval f (commitW p S s rid a b)).2) := by
  unfold commitW keptWith
  simp only [eval_bind, eval_pure]
  rw [h]
theorem kept_block (f : (c : Call Λ.E) → c.Ans) (S s rid a) (b : Λ.Block) : (eval f (commitW p S s rid a b)).1.block = b := by
  unfold commitW
  simp only [eval_bind, eval_pure]
theorem eval_ite {Z α : Type} {V : Z → Type} (f : (z : Z) → V z) (c : Prop) [Decidable c] (a b : Prog Z V α) :
    eval f (if c then a else b) = if c then eval f a else eval f b := by split_ifs <;> rfl

/-- The encryptions of 1 - b that a last step read are the true ones. -/
def ReadTrue (g : (z : Oracle) → z.Ans) (p : Secrets) (u : Λ.State) (r : ℕ) : Input → Λ.Added → Output → Prop
  | .values v', z, .responseShares _ => ∀ t rid view live, u.base.run r = .told t rid view live →
      ∀ a, ∀ k ∈ nowOf live v' a, (z.cts a).ct = Λ.V.reject p.table (trueAt g p u rid a).2.1 a.position (rangeOf k.2)
  | _, _, _ => True
/-- What a step on the message y gives, where B hands on c. -/
def Follows (g : (z : Oracle) → z.Ans) (x : Λ.W.Entries) (p : Secrets) (u : Λ.State) (v : Seen) (r : ℕ) (y : Input) (z : Λ.Added)
    (c : Input × ByAttempt Pick) (a : Output × Λ.State) (b : Output × Graupel.State Λ.E) : Prop :=
  Took g p a.2 ∨ Tied g x p v r c.2 c.1 a b ∧ (c.1 = y ∨ a.1 = .dropped ∨ a.1 = .refused) ∧ ReadTrue g p u r y z a.1
theorem tied_stop (h : Good g x p u v) {live y} (took) : Tied g x p v r live y
    (.dropped, { u with base := u.base.put r .idle, took := took }) (.dropped, (mend (trueAt g p u) u.base).put r .idle) :=
  ⟨rfl, (mend_put (trueAt g p u) u.base r .idle).symm, by rw [afterOn_dropped]; exact h.stop _⟩
theorem tied_drop (h : Good g x p u v) {live y} (rid) : Tied g x p v r live y
    (.dropped, { u with base := (u.base.put r .idle).store rid .dropped })
    (.dropped, ((mend (trueAt g p u) u.base).put r .idle).store rid .dropped) :=
  ⟨rfl, by rw [mend_store, mend_put]; rfl, by rw [afterOn_dropped]; exact h.drop⟩
theorem tied_refuse (h : Good g x p u v) {live y} : Tied g x p v r live y (.refused, u) (.refused, mend (trueAt g p u) u.base) :=
  ⟨rfl, rfl, by rw [afterOn_refused]; exact h⟩

theorem coin_follows (hp : p.handle = (Λ.named x).hash (.sharing p.table.toPublished Λ.T Λ.N)) (h : Good g x p u v)
    {t string tid own L o} (e : u.base.run r = .coinOpened t string tid own L) (z : Λ.Added) :
    let c := eval (ψ g x keys' test) (check p.table p.id v r (.coinOpeners o) z)
    Follows g x p u v r (.coinOpeners o) z c (eval (ψ g x keys test) (Form.step u r (.coinOpeners o) z))
      (eval (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r c.1)) := by
  have run := h.runs r
  have m := mend_run (trueAt g p u) u.base r
  rw [e] at run m
  obtain ⟨e1, e2, e3⟩ := run
  have spoilt : eval (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r (.coinOpeners fun _ => none)) =
      (.dropped, (mend (trueAt g p u) u.base).put r .idle) := by rw [at_coin m, if_pos fun c => nomatch c.2]; rfl
  have hc : eval (ψ g x keys' test) (check p.table p.id v r (.coinOpeners o) z) = ((tossed g t tid L o).elim (.coinOpeners o)
      fun coin => if BlocksPass test p.id t ((Λ.named x).hash (.batch tid L coin)) z then .coinOpeners o
        else .coinOpeners fun _ => none, fun _ => none) := by
    simp only [check, eval_bind, eval_up, eval_hash, eval_toss, e2, e3, ← hp, ← e1]
    cases tossed g t tid L o
    · rfl
    · simp only [eval_bind, eval_up, eval_hash, eval_blocksPass, eval_pure, Option.elim]
  intro c
  rw [show c = _ from hc, light_coin e, h.secrets]
  by_cases on : On (· ∈ t.signers) o ∧ o p.id = some own
  swap
  · rw [if_pos on]
    refine .inr ⟨?_, .inr (.inl rfl), trivial⟩
    have plain : eval (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r (.coinOpeners o)) =
      (.dropped, (mend (trueAt g p u) u.base).put r .idle) := by rw [at_coin m, mend_secrets, h.secrets, if_pos on]; rfl
    cases tossed g t tid L o <;> simp only [Option.elim]
    · rw [plain]; exact tied_stop h _
    · split_ifs <;> simp only [plain, spoilt] <;> exact tied_stop h _
  rw [if_neg (not_not.2 on), eval_bind, eval_up, eval_toss]
  have base := congrArg (eval (φ g x keys)) (at_coin (o := o) m)
  rw [mend_secrets, h.secrets, if_neg (not_not.2 on), eval_bind, eval_toss] at base
  rcases et : tossed g t tid L o with _ | coin <;> rw [et] at base <;> simp only [Option.elim]
  · rw [base]; exact .inr ⟨tied_stop h _, .inl rfl, trivial⟩
  simp only [eval_bind, eval_up, eval_hash, eval_blocksPass, eval_ite] at base ⊢
  by_cases ok : BlocksPass test p.id t ((Λ.named x).hash (.batch tid L coin)) z
  swap
  · rw [if_pos ok, if_neg ok, spoilt]; exact .inr ⟨tied_stop h _, .inr (.inl rfl), trivial⟩
  rw [if_neg (not_not.2 ok), if_pos ok, base]
  by_cases all : ∀ b : Fin (t.extra + 1), TrueLine g p (⟨t, L, coin, .block (b.castLE t.extra.2)⟩, .inl (givenOf t z b))
  swap
  · obtain ⟨b, hb⟩ := not_forall.1 all
    have mem : (_, _) ∈ (noted u t L coin z).took := List.mem_append_right _ (List.mem_ofFn.2 ⟨b, rfl⟩)
    split_ifs <;> exact .inl ⟨_, mem, hb⟩
  have mt b := true_block (all b)
  have el : eval (φ g x keys) ((Λ.blocks p.table ⟨t, L, coin, .block 0⟩).via oracle) =
      List.ofFn fun b : Fin (t.extra + 1) => trueBlock g p.table coin (b.castLE t.extra.2) := by
    rw [eval_via]; exact eval_blocks ..
  have ed : eval (φ g x keys) ((List.ofFn fun b : Fin (t.extra + 1) => trueBlock g p.table coin (b.castLE t.extra.2)).mapM
      fun b => Graupel.hash (.block b)) = List.ofFn fun b => Λ.hash (.block (givenOf t z b).digests) := by
    rw [eval_mapM, List.map_ofFn]; exact congrArg _ (funext fun b => by rw [(mt b).1]; rfl)
  rw [el, ed]
  have ef (rid) : ((∀ b ∈ List.ofFn fun b : Fin (t.extra + 1) => trueBlock g p.table coin (b.castLE t.extra.2), Λ.E.passes b) ∧
      (mend (trueAt g p u) u.base).batch rid = none) ↔
      (∀ b, Λ.V.fits (givenOf t z b).digests.bounds) ∧ u.base.batch rid = none := by
    rw [List.forall_mem_ofFn_iff, mend_batch, Option.map_eq_none_iff]
    exact and_congr_left' (forall_congr' fun b => by rw [(mt b).1]; rfl)
  by_cases fit : (∀ b, Λ.V.fits (givenOf t z b).digests.bounds) ∧ u.base.batch ((Λ.named x).hash (.blocks
    ((Λ.named x).hash (.batch tid L coin)) (List.ofFn fun b => Λ.hash (.block (givenOf t z b).digests)))) = none
  swap
  · rw [if_pos fit]; erw [if_neg ((ef _).not.2 fit)]; exact .inr ⟨tied_stop h _, .inl rfl, trivial⟩
  rw [if_neg (not_not.2 fit)]
  erw [if_pos ((ef _).2 fit)]
  rw [eval_bind, eval_pure, eval_pure, eval_forEach, eval_forEach]
  generalize (Λ.named x).hash (.blocks _ _) = rid at fit ⊢
  refine .inr ⟨?_, .inl rfl, trivial⟩
  have shares (b) : (fun j => phaseShare p t.signers ((givenOf t z b).block.1 j)) =
      fun j => phaseShare p t.signers ((trueBlock (Λ := Λ) g p.table coin (b.castLE t.extra.2)).1 j) := by
    funext j
    unfold phaseShare GivenBlock.block
    rw [(mt b).2.1 j]
    split_ifs with l
    · rw [(mt b).2.2.1 l j]
    · rfl
  have each (a : Attempt) : ((List.ofFn fun b : Fin (t.extra + 1) => trueBlock g p.table coin (b.castLE t.extra.2))[a.val / 7]?.map
      fun b => eval (φ g x keys) (commitW p t.signers string rid a b)) =
      ((List.ofFn fun b => (givenOf t z b).block)[a.val / 7]?.map fun b => eval (φ g x keys) (commitW p t.signers string rid a b)).map
        fun y => (keptWith (trueBlock g p.table coin (blockOf a)) y.1, y.2) := by
    simp only [List.getElem?_ofFn]
    split_ifs with l
    · exact congrArg some (eval_commitW _ _ _ _ _ (shares ⟨_, l⟩))
    · rfl
  have off (rid') (n : u.base.batch rid' ≠ none) : rid' ≠ rid := fun c => n (c ▸ fit.2)
  refine ⟨?_, ?_, ?_⟩
  · simp only [each, Option.map_map]; rfl
  · symm
    rw [mend_store, mend_put, mend_congr u.base (tb' := trueAt g p u) (fun rid' n => ?_) h.named]
    · simp only [each, Option.map_map, mendBatch, trueAt, update_self]; rfl
    · funext a; simp only [trueAt, update_of_ne (off rid' n), noted]
  · refine h.next (r := r) rfl rfl (fun rid' => ?_) (fun _ n => ⟨rfl, rfl, update_of_ne n .., rfl, rfl⟩)
      (fun r' n => ⟨update_of_ne n .., rfl⟩) (fun rid' n => ⟨?_, update_of_ne (off rid' n) ..⟩) (fun rid' n => ⟨?_, rfl⟩) ?_
      fun rid' b' n => ?_
    · by_cases c : rid' = rid
      · subst c; exact ⟨_, _, _, update_self ..⟩
      · exact (h.source rid').imp fun _ => .imp fun _ => .imp fun _ s => (update_of_ne c ..).trans s
    · simpa only [State.store, State.put, update_of_ne (off rid' n)] using n
    · simpa only [Past, State.store, State.put, update_of_ne (off rid' n.ne)] using n
    · simp only [State.put, State.store, update_self]
      exact ⟨update_self .., by simp⟩
    · by_cases c : rid' = rid
      · subst c; simp only [State.store, update_self, Option.mem_def, Option.some.injEq] at n; subst n
        refine .inr fun a k hk ah => ?_
        simp only [List.getElem?_ofFn, Option.map_map, Option.mem_def, Option.map_eq_some_iff] at hk
        obtain ⟨B, hB, rfl⟩ := hk
        split_ifs at hB with l
        cases hB
        simp only [Function.comp, kept_block, trueAt, update_self]
        exact (mt ⟨_, l⟩).2.2.2 ah
      · exact .inl (by simpa only [State.store, State.put, update_of_ne c, Option.mem_def] using n)
theorem not_opened {t} {kept : ByAttempt (Kept Λ.E)} {a} (h : (kept a).isSome) : ¬ Opened p t kept fun _ _ => none := fun c => by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h
  exact nomatch (c a).2 k e
theorem open_follows (h : Good g x p u v) (ah : ¬ Λ.lists.ahead) {t rid view μ b kept o}
    (e : u.base.run r = .opened t rid view μ b kept) (z : Λ.Added) :
    let c := eval (ψ g x keys' test) (check p.table p.id v r (.openers o) z)
    Follows g x p u v r (.openers o) z c (eval (ψ g x keys test) (Form.step u r (.openers o) z))
      (eval (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r c.1)) := by
  have run := h.runs r
  have m := mend_run (trueAt g p u) u.base r
  rw [e] at run m
  obtain ⟨past, e1, rest, I, msg, e2, e3, e4⟩ := run
  obtain ⟨cc, hcc⟩ : ∃ cc : ByAttempt (Option (Option Pick)), cc = fun a => (kept a).map fun _ =>
    picked g p.table.A t.signers rid μ b o a := ⟨_, rfl⟩
  have ec : (fun a => (if a ∈ I then some () else none).map fun _ => picked g p.table.A t.signers rid μ b o a) = cc := by
    rw [hcc]; funext a
    have := e4 a
    revert this; cases kept a <;> split_ifs with c <;> simp [c]
  have el : (fun a => (liveOf kept cc a).map (·.2)) = fun a => (cc a).join.join := by
    funext a; unfold liveOf; rw [hcc]; dsimp only
    cases kept a
    · rfl
    · rcases picked g p.table.A t.signers rid μ b o a with _ | _ | _ <;> rfl
  have es : (fun a => (cc a).join.join.map fun k => Vouched.value (V := Λ.V) rid a k.1) =
      fun a => (liveOf kept cc a).map fun k => .value rid a k.2.1 := by
    funext a; rw [← congrFun el a, Option.map_map]; rfl
  have hc : eval (ψ g x keys' test) (check p.table p.id v r (.openers o) z) =
      (if CtsPass test (fun a => (liveOf kept cc a).map fun k => .value rid a k.2.1) z then .openers o else .openers fun _ _ => none,
        fun a => (liveOf kept cc a).map (·.2)) := by
    simp only [check, if_neg ah, e2, eval_bind, eval_up, eval_digest, eval_picks, eval_ctsPass, eval_pure, e1, ← e3, fun a => congrFun ec a, el, es]
  have base (o') := congrArg (eval (φ g x keys)) (at_open (o := o') m)
  simp only [eval_ite, mend_alive, mend_secrets, h.secrets, opened_map, picks_map, eval_pure] at base
  intro c
  rw [show c = _ from hc, light_open e ah, h.secrets]
  by_cases alive : u.base.Alive rid
  swap
  · rw [if_pos alive]
    refine .inr ⟨?_, .inr (.inr rfl), trivial⟩
    split_ifs <;> rw [base, if_pos alive] <;> exact tied_refuse h
  have spoilt (no : ¬ CtsPass test (fun a => (liveOf kept cc a).map fun k => .value rid a k.2.1) z) :
      eval (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r (.openers fun _ _ => none)) =
        (.dropped, ((mend (trueAt g p u) u.base).put r .idle).store rid .dropped) := by
    simp only [CtsPass, not_forall] at no
    obtain ⟨a, s, hs, -⟩ := no
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hs
    rw [base, if_neg (not_not.2 alive), if_pos (not_opened (a := a) (by rw [(mem_liveOf hk).1]; rfl))]
  rw [if_neg (not_not.2 alive)]
  by_cases on : Opened p t kept o
  swap
  · rw [if_pos on]
    refine .inr ⟨?_, .inr (.inl rfl), trivial⟩
    split_ifs with ok
    · rw [base, if_neg (not_not.2 alive), if_pos on]; exact tied_drop h _
    · rw [spoilt ok]; exact tied_drop h _
  have base := base o
  rw [if_neg (not_not.2 alive), if_neg (not_not.2 on), eval_bind, eval_picks, ← hcc] at base
  rw [if_neg (not_not.2 on), eval_bind, eval_up, eval_picks, ← hcc]
  by_cases shut : ∃ a, cc a = some none
  · rw [if_pos shut] at base ⊢
    refine .inr ⟨?_, .inr (.inl rfl), trivial⟩
    split_ifs with ok
    · rw [base]; exact tied_drop h _
    · rw [spoilt ok]; exact tied_drop h _
  rw [if_neg shut] at base ⊢
  rw [eval_bind, eval_ctsPass]
  by_cases ok : CtsPass test (fun a => (liveOf kept cc a).map fun k => .value rid a k.2.1) z
  swap
  · rw [if_pos ok, if_neg ok, spoilt ok]; exact .inr ⟨tied_drop h _, .inr (.inl rfl), trivial⟩
  rw [if_neg (not_not.2 ok), if_pos ok, base]
  simp only [eval_bind, eval_up, eval_hash, eval_pure, eval_map, liveOf_map]
  by_cases all : ∀ a, ∀ k ∈ liveOf kept cc a, TrueLine g p (u.source rid (.value a k.2.1), (.inr (z.cts a).ct : Λ.GivenBlock ⊕ _))
  swap
  · simp only [not_forall] at all
    obtain ⟨a, k, hk, no⟩ := all
    exact .inl ⟨_, List.mem_append_right _ (mem_lines (by rw [hk]; rfl)), no⟩
  have good (a k) (hk : k ∈ liveOf kept cc a) : (z.cts a).ct = Λ.V.value p.table (trueAt g p u rid a).2.1 a.position k.2.2 := by
    have pick := (mem_liveOf hk).2
    rw [hcc] at pick; dsimp only at pick; rw [(mem_liveOf hk).1] at pick
    have pick : k.2 ∈ (picked g p.table.A t.signers rid μ b o a).join := pick
    obtain ⟨_, -, pick⟩ := Option.map_eq_some_iff.1 (Option.join_eq_some_iff.1 pick)
    rw [pick_challenge g pick]; exact true_value (h.source rid) (all a k hk)
  refine .inr ⟨⟨?_, ?_, ?_⟩, .inl rfl, trivial⟩
  · rw [forEach_map (f' := fun a k => shareValueOn p t.signers _ a k.1.string (z.cts a).ct) _ _ fun a k hk => by
      rw [value_eq, good a k hk]; rfl]
  · exact (mend_put (trueAt g p u) u.base r (.told t rid _ (liveOf kept cc))).symm
  · exact h.put (fun _ n => ⟨rfl, rfl, rfl, rfl, update_of_ne n ..⟩) rfl (fun _ n => update_of_ne n ..)
      ⟨past, fun a k hk => rest a _ (mem_liveOf hk).1, fun _ => ⟨congrArg (·.2.1) e2, update_self .., fun a k hk =>
        (congrFun (update_self ..) a).trans (good a k hk)⟩⟩
theorem tell_follows (h : Good g x p u v) (ah : ¬ Λ.lists.ahead) {t rid view live v'}
    (e : u.base.run r = .told t rid view live) (z : Λ.Added) :
    let c := eval (ψ g x keys' test) (check p.table p.id v r (.values v') z)
    Follows g x p u v r (.values v') z c (eval (ψ g x keys test) (Form.step u r (.values v') z))
      (eval (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r c.1)) := by
  have run := h.runs r
  have m := mend_run (trueAt g p u) u.base r
  rw [e] at run m
  obtain ⟨past, rest, run⟩ := run
  obtain ⟨e1, e2, e3⟩ := run ah
  have es : (fun a => (nowOf (v.live r) v' a).map fun k => Vouched.verdict (V := Λ.V) rid a k.1.1 k.2) =
      fun a => (nowOf live v' a).map fun k => .verdict rid a k.1.2.1 k.2 := by
    rw [e2, nowOf_map]; funext a; rw [Option.map_map]; rfl
  have hc : eval (ψ g x keys' test) (check p.table p.id v r (.values v') z) =
      (if CtsPass test (fun a => (nowOf live v' a).map fun k => .verdict rid a k.1.2.1 k.2) z then .values v'
        else .values fun _ => none, fun _ => none) := by
    simp only [check, if_neg ah, e1, eval_bind, eval_ctsPass, eval_pure, ← es]; rfl
  have base (o') := congrArg (eval (φ g x keys)) (at_tell (v' := o') m)
  simp only [eval_ite, mend_alive, mend_secrets, h.secrets, Option.isSome_map, eval_pure] at base
  intro c
  rw [show c = _ from hc, light_tell e ah, h.secrets]
  by_cases alive : u.base.Alive rid
  swap
  · rw [if_pos alive]
    refine .inr ⟨?_, .inr (.inr rfl), trivial⟩
    split_ifs <;> rw [base, if_pos alive] <;> exact tied_refuse h
  have spoilt (no : ¬ CtsPass test (fun a => (nowOf live v' a).map fun k => .verdict rid a k.1.2.1 k.2) z) :
      eval (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r (.values fun _ => none)) =
        (.dropped, ((mend (trueAt g p u) u.base).put r .idle).store rid .dropped) := by
    simp only [CtsPass, not_forall] at no
    obtain ⟨a, s, hs, -⟩ := no
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hs
    rw [base, if_neg (not_not.2 alive), if_pos fun c => nomatch (c a).2 (by dsimp only; rw [(mem_nowOf hk).1]; rfl)]
  rw [if_neg (not_not.2 alive)]
  by_cases on : On (fun a => (live a).isSome) v'
  swap
  · rw [if_pos on]
    refine .inr ⟨?_, .inr (.inl rfl), trivial⟩
    split_ifs with ok
    · rw [base, if_neg (not_not.2 alive), if_pos on]; exact tied_drop h _
    · rw [spoilt ok]; exact tied_drop h _
  have base := base v'
  rw [if_neg (not_not.2 alive), if_neg (not_not.2 on)] at base
  rw [if_neg (not_not.2 on), eval_bind, eval_ctsPass]
  by_cases ok : CtsPass test (fun a => (nowOf live v' a).map fun k => .verdict rid a k.1.2.1 k.2) z
  swap
  · rw [if_pos ok, if_neg ok, spoilt ok]; exact .inr ⟨tied_drop h _, .inr (.inl rfl), trivial⟩
  rw [if_neg (not_not.2 ok), if_pos ok, base]
  simp only [eval_bind, eval_up, eval_hash, eval_pure, eval_map, nowOf_map]
  by_cases all : ∀ a, ∀ k ∈ nowOf live v' a,
    TrueLine g p (u.source rid (.verdict a k.1.2.1 k.2), (.inr (z.cts a).ct : Λ.GivenBlock ⊕ _))
  swap
  · simp only [not_forall] at all
    obtain ⟨a, k, hk, no⟩ := all
    exact .inl ⟨_, List.mem_append_right _ (mem_lines (by rw [hk]; rfl)), no⟩
  have good (a k) (hk : k ∈ nowOf live v' a) := true_verdict (h.source rid) (all a k hk)
  refine .inr ⟨⟨?_, ?_, ?_⟩, .inl rfl, fun _ _ _ _ e' => ?_⟩
  · rw [forEach_map (f' := fun a k => shareResponseOn p t.signers rid _ a k (u.kept r a) (z.cts a).ct) _ _ fun a k hk => by
      rw [response_eq, good a k hk, e3 a _ (mem_nowOf hk).1]; rfl]
  · exact (mend_put (trueAt g p u) u.base r .idle).symm
  · exact h.stop _
  · rw [e] at e'; cases e'; exact good
end Graupel.Outside
