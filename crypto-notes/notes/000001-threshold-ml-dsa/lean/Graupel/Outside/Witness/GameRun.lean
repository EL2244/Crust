import Graupel.Outside.Witness.GameToss
/-! An honest run with light signers -/
noncomputable section
namespace Graupel.Outside.Control
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Graupel.Control hiding round asks Plays Conf Shape Player breaker round_all shape_start runs Runs signing Opened digestOf
open Common.Hop (eval eval_bind eval_map eval_pure eval_call eval_each noDraw_bind noDraw_map noDraw_each)
variable {Λ : Form} {D : Finset Member} {C : Finset Party} {g : (z : Oracle ⊕ G) → Form.Ans z} {k : Λ.W.Dealt} {K : Dealt} {t : Task}
  {f : (z : Oracle) → z.Ans} {β : Type}

theorem eval_untrue (state : Party → Λ.State) : Sure f (Λ.Untrue state)
    (· = ∃ i, ¬ Tidy f (state i).base.secrets.table i (state i)) := by
  refine (sure_eval (noDraw_map _ (noDraw_each fun _ => quiet_mapM (fun _ => noDraw_map _ (noDraw_bind (quiet_blocks _ _)
    fun _ => quiet_output _ _ _)) _))).mono fun _ e => e.trans ?_
  rw [eval_map, eval_each]
  simp only [eval_mapM, eval_map, Tidy, out, List.mem_map, not_forall]
  exact propext (exists_congr fun i => ⟨fun ⟨_, ⟨x, m, e⟩, n⟩ => ⟨x, m, e ▸ n⟩, fun ⟨x, m, n⟩ => ⟨_, ⟨x, m, rfl⟩, n⟩⟩)
theorem sure_picks {x keys A S rid μ} {b : Bodies} {taken : ByAttempt β} {o : Attempt → ByParty Opener}
    (fit : ∀ a, (taken a).isSome → ∀ j ∈ S, (b a).2 j = some (f (.wCommit rid a j ((o a j).getD 0))).1) :
    Sure (answers (Λ.named x) f keys) (picks A S rid μ b taken o) (· = fun a => (taken a).map fun _ => some (chosen f A μ S rid b o a)) := by
  unfold picks
  with_reducible refine (forEach_eq (φ := fun a _ => some (chosen f A μ S rid b o a))
    fun a v m => Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a (Option.isSome_of_mem m))) ?_)
  delta chosen
  dsimp only
  with_reducible exact Sure.image (sure_pick ..)
theorem sure_unmask' {E : Evaluator} {F : Primitives E} {T N view keys} {r : ByParty Output} {op : Party → ByAttempt Opener}
    (no : ∀ j ∉ t.signers, r j = none) (h : ∀ j ∈ t.signers, let keys := (K.state E T N j).secrets.keys
      r j = some (.openers view (fun a => (op j a).map (xor · (maskOf F f keys j t.signers view a))) (gates F keys j t.signers view id)))
    (j a) : Sure (answers F f keys) (unmask r j a) (· = if j ∈ t.signers then op j a else none) := by
  unfold unmask
  split_ifs with m
  · have key : (fun i => (openersIn (r i)).2.2 j) = gates F (K.state E T N j).secrets.keys j t.signers view fun _ => j := by
      funext i
      by_cases n : i ∈ t.signers
      · rw [h i n]
        dsimp only [openersIn, gates, Dealt.state, id]
        rw [min_comm i j, max_comm i j]
        simp [m, n, eq_comm]
      · simp [no i n, openersIn, gates, n]
    rw [key, h j m]
    dsimp only [openersIn]
    cases op j a
    exacts [rfl, congrArg some (xor_xor ..)]
  · rw [no j m]; rfl
variable (g k K) in
/-- The added fields of a signer's state after step P3. -/
def Side (rid : Digest) (q : Step → Query) (j : Party) (u : Λ.State) : Prop :=
  u.entries = k.1 ∧ Tidy (left g) K.table j u ∧ (j ∈ Λ.light → u.source rid = q ∧ u.took ≠ [])
theorem Side.grows {rid q j} {u u' : Λ.State} (h : Side g k K rid q j u) (h' : Grows (left g) K.table j u u') : Side g k K rid q j u' :=
  ⟨h'.1.trans h.1, h'.2.2.1 h.2.1, fun l => ⟨h'.2.1 ▸ (h.2.2 l).1, h'.2.2.2 (h.2.2 l).2⟩⟩
variable (fair : Fair g k K) (pos : 0 < Λ.lists.n₁ + Λ.lists.n₂) {j : Party} {L : ByParty Digest} {o : ByParty Opener}
  (serves : Λ.lists.n₁ ≤ #{e ∈ Λ.lists.outside | e ∉ D ∧ Serves Λ.W e j} ∧ Λ.lists.n₂ ≤ #{e ∈ Λ.lists.inside | e ∉ D ∧ Serves Λ.W e j})
include fair pos serves
theorem heard_ct {s : Step} {a : Attempt} (has : t.Has a) {string : Digest → Digest × Digest → Vouched Λ.V}
    (hs : ∀ sid bid ct, Λ.string sid bid s (.inr ct) = some (string bid (Λ.both ct)))
    (ho : ∀ (l : List Λ.Block) B, l[a.val / 7]? = some B → ∃ ct, eval (left g) (Λ.output K.table l s) = some (.inr ct)) :
    let x : Query := ⟨t, L, coinOf (left g) t (tidOf k K t) L o, s⟩; let r := heard D g k (own Λ k K) x
    let ct := (r.bytes.bind Sum.getRight?).getD 0
    out (Λ := Λ) (left g) K.table x = some (.inr ct) ∧
      Vouches (testOf k j) (string (batchId (Λ.named k.1) (left g) K.table t (tidOf k K t) L o) (Λ.both ct)) (r.words j) := by
  intro x r ct
  obtain ⟨B, hB⟩ : ∃ B, (eval (left g) (Λ.blocks K.table x))[a.val / 7]? = some B := by
    rw [eval_blocks, List.getElem?_ofFn, dif_pos (by have : a.val < 7 * (t.extra + 1) := has; show _ < t.extra.val + 1; omega)]
    exact ⟨_, rfl⟩
  obtain ⟨ct', e⟩ := ho _ B hB
  have e' : out (Λ := Λ) (left g) K.table x = some (.inr ct') := (eval_bind ..).trans e
  have h := heard_true (D := D) fair pos (γ := own Λ k K) (x := x) (z := .inr ct')
    (s := string (batchId (Λ.named k.1) (left g) K.table t (tidOf k K t) L o) (Λ.both ct')) serves (by
      rw [evaluate_own fair, e', eval_blocks]
      exact congrArg (Option.map _) (hs ..))
  have : ct = ct' := by simp only [ct, r, h.1]; rfl
  exact this ▸ ⟨e', h.2⟩
theorem heard_block (b : Fin (t.extra + 1)) (w) : let coin := coinOf (left g) t (tidOf k K t) L o
    let B := trueBlock (left g) K.table coin (b.castLE t.extra.2)
    ∃ words, givenOf t (added K.table (fun b => heard D g k (own Λ k K) ⟨t, L, coin, .block b⟩) w j) b = whole B words ∧
      Vouches (testOf k j) (.block ((Λ.named k.1).hash (.batch (tidOf k K t) L coin)) (b.castLE t.extra.2) (Λ.digests B)) words := by
  intro coin B
  have h := heard_true (D := D) fair pos (γ := own Λ k K) (x := ⟨t, L, coin, .block (b.castLE t.extra.2)⟩) (z := .inl B) serves (by
    rw [evaluate_own fair, out_block]; rfl)
  exact ⟨_, by simp only [givenOf, added, h.1]; rfl, h.2⟩
omit fair pos serves

set_option maxHeartbeats 400000 in
theorem runsTrue : Runs := fun Λ D C t I msg few many good any has passes pos serves => by
  refine chance_one _ fun g => sure_bind.2 (sure_play fun k K _ fair => plays_shown ?_)
  show Plays g (signing Λ D K.table k.1 t I msg) _ _
  have bad j m := (good j m).2
  obtain ⟨j₀, m₀, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => simp [toList_eq_nil.1 e] at many; omega
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  unfold signing
  refine (plays_tossing fair many good).bind ?_
  rintro ⟨⟨L, o, coin⟩, w₀⟩ ⟨sh, shared, rest, ono, fit, ecoin, tossed⟩
  dsimp only at sh shared rest ono fit ecoin tossed ⊢
  subst ecoin
  replace shared : w₀.1.shared.1 = k := congrArg (·.1) shared
  refine (plays_each (w := w₀) (fun b _ s => plays_asked _ _ s) ⟨rfl, rfl, rfl⟩).bind ?_
  rintro ⟨_, w⟩ ⟨rfl, log, state, keys⟩
  dsimp only at log state keys ⊢
  rw [shared] at keys ⊢
  rw [← log] at sh; rw [← state] at rest tossed
  clear shared log state w₀
  -- P3
  generalize erid : batchId (Λ.named k.1) (left g) K.table t (tidOf k K t) L o = rid
  generalize eq : Query.mk t L (coinOf (left g) t (tidOf k K t) L o) = q
  refine Plays.bind (round_all (m' := 1) (Q := fun j z => (∃ y : ByAttempt (Kept Λ.E × Digest × Rounded),
      (z.1, z.2.base) = (.commitments rid fun a => (y a).map (·.2), ((w.1.state j : Λ.State).base.put 0 (.bound rid)).store rid
        (.committed t fun a => (y a).map fun v => (v.1, v.2.1))) ∧ ∀ a, ((y a).isSome ↔ t.Has a) ∧
        ∀ v ∈ y a, v.2.1 = (left g (.wCommit rid a (w.1.state j : Λ.State).base.secrets.id v.1.opener)).1) ∧ Side g k K rid q j z.2)
    sh (by omega) bad le_rfl (by omega) (fun _ u => by cases u) fun j m => ?_) ?_
  · have h := tossed j m
    subst eq
    obtain ⟨string, own, run, e⟩ := h.run
    have tidy : Tidy (left g) K.table j (w.1.state j) := fun x u => by rw [h.took] at u; cases u
    by_cases l : j ∈ Λ.light
    · refine sure_light keys h.entries rfl l ((light_openers (f := left g) (x₀ := k.1) (i := j) (table := K.table) run (by rw [h.secrets]; rfl) ⟨ono, e⟩ fit (passes _) h.new
        (fun b => heard_block fair pos (serves j m) b _) erid.symm).mono fun z u => ⟨u.1, u.2.1.trans h.entries, u.2.2.2.1 tidy,
          fun _ => ⟨u.2.2.1, u.2.2.2.2⟩⟩)
    · exact (sure_plain keys h.entries rfl (fun u => (l u).elim) (step_openers (g := left g) (rid := rid) run ⟨ono, by rw [h.secrets]; exact e⟩ fit
        (fun _ => passes _ _) h.new (by rw [h.secrets]; exact erid.symm))).mono fun z u =>
          ⟨u.1, u.2.1.trans h.entries, (u.2.grows (i := j)).2.2.1 tidy, fun u => (l u).elim⟩
  rintro ⟨r, w₁⟩ ⟨sh, keys₁, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ y : ByAttempt (Kept Λ.E × Digest × Rounded),
      r j = some (.commitments rid fun a => (y a).map (·.2)) ∧ (w₁.1.state j : Λ.State).base =
        ((w.1.state j : Λ.State).base.put 0 (.bound rid)).store rid (.committed t fun a => (y a).map fun v => (v.1, v.2.1)) ∧
      (∀ a, ((y a).isSome ↔ t.Has a) ∧ ∀ v ∈ y a, v.2.1 = (left g (.wCommit rid a j v.1.opener)).1) ∧ Side g k K rid q j (w₁.1.state j) :=
    (yes j m).elim fun _ u => u.2.1.1.imp fun _ e => ⟨u.1.trans (congrArg (some ·.1) e.1), congrArg (·.2) e.1,
      by have := e.2; rw [(tossed j m).secrets] at this; exact this, u.2.1.2⟩
  choose! y hr hw hy side using one
  dsimp only at no sh keys₁ ⊢
  replace keys : w₁.1.shared.1 = k := keys₁ ▸ keys
  replace rest j (m : j ∉ t.signers) : (w₁.1.state j : Λ.State).took = [] := (no j m).2 ▸ rest j m
  have hb j (m : j ∈ t.signers) : batchIn (r j) = (rid, fun a => (y j a).map (·.2)) := congrArg batchIn (hr j m)
  have hn j (m : j ∉ t.signers) : batchIn (r j) = (0, fun _ => none) := congrArg batchIn (no j m).1
  rw [head, Option.bind_some, hb j₀ m₀]
  dsimp only
  generalize ex : (fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1)) : Bodies) = x
  have hx a j (m : j ∈ t.signers) : (x a).2 j = (y j a).map (·.2.1) := by simp [← ex, hb j m, Function.comp_def]
  have same j (m : j ∈ t.signers) : (w₁.1.state j : Λ.State).base.secrets = (K.state Λ.E Λ.T Λ.N j).secrets := by
    rw [hw j m]; exact (tossed j m).secrets
  clear yes no keys₁
  -- End
  refine Plays.bind (round_all (m' := 1) sh (by omega) bad le_rfl (by omega) (fun _ u => by cases u) fun j m =>
    sure_plain keys (side j m).1 rfl (fun _ => by rw [hw j m]; exact id) (step_bodies (t := t) (rid := rid)
      (kept := fun a => (y j a).map fun v => (v.1, v.2.1)) (by rw [hw j m]; rfl) (by rw [hw j m]; exact update_self ..)
      fun a => ⟨fun i => ?_, ?_⟩)) ?_
  · by_cases n : i ∈ t.signers
    · simp [hx a i n, (hy i n a).1, n]
    · simp [← ex, hn i n, n]
  · rw [same j m]
    cases e : y j a with
    | some v => exact (hx a j m).trans (by rw [e]; rfl)
    | none =>
      have out : ¬ t.Has a := fun h => by simpa [e] using (hy j m a).1.2 h
      show (x a).1 = 0
      rw [← ex]
      dsimp only
      refine sum_eq_zero fun i _ => ?_
      by_cases n : i ∈ t.signers
      · simp [hb i n, Option.not_isSome_iff_eq_none.1 (mt (hy i n a).1.1 out)]
      · simp [hn i n]
  rintro ⟨_, w₂⟩ ⟨sh, keys₂, yes, no, -⟩
  dsimp only at no sh keys₂ ⊢
  replace keys : w₂.1.shared.1 = k := keys₂ ▸ keys
  replace rest j (m : j ∉ t.signers) : (w₂.1.state j : Λ.State).took = [] := (no j m).2 ▸ rest j m
  have hw₂ j (m : j ∈ t.signers) : (w₂.1.state j : Λ.State).base = ((w₁.1.state j : Λ.State).base.put 0 .idle).store rid
      (.ready t ((Λ.named k.1).hash (.bodies rid x)) x fun a => (y j a).map (·.1)) :=
    (yes j m).elim fun _ u => (congrArg (·.2) u.2.1.1).trans (by simp [Function.comp_def])
  replace side j (m : j ∈ t.signers) : Side g k K rid q j (w₂.1.state j) := (yes j m).elim fun _ u => (side j m).grows u.2.1.2.grows
  replace same j (m : j ∈ t.signers) : (w₂.1.state j : Λ.State).base.secrets = (K.state Λ.E Λ.T Λ.N j).secrets := by
    rw [hw₂ j m]; exact same j m
  clear yes no keys₂
  -- R1
  generalize eμ : Graupel.Control.digestOf (left g) K.table.pk msg = μ
  generalize eview : (Λ.named k.1).hash (.request ((Λ.named k.1).hash (.bodies rid x)) I μ) = view
  refine Plays.bind (round_all (m' := 2) sh (by omega) bad (by omega) (by omega) (fun _ _ => le_rfl) fun j m =>
    sure_command keys (side j m).1 (x := .sign t.signers rid I msg) (by rw [same j m]; exact if_pos rfl)
      (step_sign (μ := μ) (view' := view) (kept := fun a => (y j a).map (·.1)) (by rw [hw₂ j m, hw j m]; exact (tossed j m).idle)
        (by rw [hw₂ j m]; exact update_self ..) ⟨any, fun a u => by simpa using (hy j m a).1.2 (has a u)⟩
        (by rw [same j m]; exact eμ.symm) eview.symm)) ?_
  rintro ⟨r, w₃⟩ ⟨sh, keys₃, yes, no, -⟩
  dsimp only at no sh keys₃ ⊢
  replace keys : w₃.1.shared.1 = k := keys₃ ▸ keys
  replace rest j (m : j ∉ t.signers) : (w₃.1.state j : Λ.State).took = [] := (no j m).2 ▸ rest j m
  generalize ekept : (fun j a => if a ∈ I then (y j a).map (·.1) else none : Party → ByAttempt (Kept Λ.E)) = kept
  have hk j a : (if a ∈ I then (y j a).map (·.1) else none) = kept j a := congrFun₂ ekept j a
  have some_ j (m : j ∈ t.signers) a : (kept j a).isSome ↔ a ∈ I := by
    rw [← hk]; by_cases u : a ∈ I <;> simp [u, (hy j m a).1, has a]
  have fits j (m : j ∈ t.signers) a v (u : kept j a = some v) : (x a).2 j = some (left g (.wCommit rid a j v.opener)).1 := by
    rw [← hk] at u
    split_ifs at u
    obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 u
    rw [hx a j m, mz]
    exact congrArg some ((hy j m a).2 z mz)
  have third j (m : j ∈ t.signers) : let u : Λ.State := w₃.1.state j; let keys := (K.state Λ.E Λ.T Λ.N j).secrets.keys
      u.base.secrets = (K.state Λ.E Λ.T Λ.N j).secrets ∧ u.base.Alive rid ∧ u.base.run 1 = .opened t rid view μ x (kept j) ∧
      r j = some (.openers view (fun a => ((kept j a).map (·.opener)).map (xor · (maskOf (Λ.named k.1) (left g) keys j t.signers view a)))
        (gates (Λ.named k.1) keys j t.signers view id)) ∧ Side g k K rid q j u ∧
      w₃.1.log.Released view j (request Λ.T Λ.N K.table.pk t rid I msg) := by
    obtain ⟨_, e, ⟨z, keeps⟩, ev⟩ := yes j m
    obtain ⟨rfl, z⟩ := Prod.mk.inj z
    dsimp only at z e ev ⊢
    simp only [hk] at z e
    exact ⟨by rw [z]; exact same j m, by rw [z]; exact ⟨_, _, _, _, update_self ..⟩, by rw [z]; rfl, by rw [same j m] at e; exact e,
      (side j m).grows keeps.grows, j, rfl, 1, ⟨_, _, ev⟩, _, _, _, ev, .head _⟩
  replace no j m := (no j m).1
  clear yes keys₃ side same hw₂ hw
  refine (plays_runs (sure_each_eq fun a => sure_each_eq fun j =>
    sure_unmask' (K := K) no (fun j m => (third j m).2.2.2.1) j a) w₃).bind ?_
  rintro ⟨o', _⟩ ⟨eo, rfl⟩
  dsimp only at eo ⊢
  have ho a j (m : j ∈ t.signers) : o' a j = (kept j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o' a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have fit' a (u : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (left g (.wCommit rid a j ((o' a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 ((some_ j m a).2 u)
    rw [ho a j m, e]; exact fits j m a v e
  clear eo
  refine (plays_runs (sure_digest ..) _).bind ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  dsimp only
  rw [eμ]
  refine (plays_runs (sure_picks fun a u => fit' a (by by_contra n; simp [n] at u)) _).bind ?_
  rintro ⟨_, w₃⟩ ⟨rfl, rfl⟩
  dsimp only at *
  generalize echosen : chosen (left g) K.table.A μ t.signers rid x o' = p
  generalize ec : (fun a => ((if a ∈ I then some () else none).map fun _ => some (p a)).join.join) = c
  have hc a : ((if a ∈ I then some () else none).map fun _ => some (p a)).join.join = c a := congrFun ec a
  have hc' a : c a = if a ∈ I then p a else none := by rw [← hc]; split_ifs <;> rfl
  simp only [hc]
  -- R2
  refine (plays_each (w := w₃) (v := fun a => (c a).elim (fun _ => none) fun z => heard D g k (own Λ k K) (q (.value a z.1)))
    (fun a _ s => ?_) ⟨rfl, rfl, rfl⟩).bind ?_
  · cases c a
    exacts [⟨rfl, s⟩, keys ▸ plays_asked _ _ s]
  rintro ⟨_, w₄⟩ ⟨rfl, log, state, keys₄⟩
  dsimp only at log state keys₄ ⊢
  rw [keys] at keys₄
  rw [← log] at sh; rw [← state] at rest; rw [← state, ← log] at third
  clear keys log state w₃
  have opened j (m : j ∈ t.signers) : Opened (w₄.1.state j : Λ.State).base.secrets t (kept j) o' := fun a => ⟨fun i => by
    by_cases n : i ∈ t.signers
    · simp [ho a i n, some_ i n, some_ j m, n]
    · simp [ho' a i n, n], fun v e => by rw [(third j m).1]; exact (ho a j m).trans (by rw [e]; rfl)⟩
  refine Plays.bind (round_all (m' := 2) (Q := fun j z => (∃ view' live, z.2.base = (w₄.1.state j : Λ.State).base.put 1 (.told t rid view' live) ∧
      (∀ a, (live a).isSome ↔ (c a).isSome) ∧ (j ∈ Λ.light → ¬ Λ.lists.ahead → ∀ a, ∀ v ∈ live a, c a = some v.2)) ∧
      Grows (left g) K.table j (w₄.1.state j) z.2) sh (by omega) bad le_rfl (by omega) (fun _ u => by cases u) fun j m => ?_) ?_
  · obtain ⟨secrets, alive, run, -, side, -⟩ := third j m
    by_cases l : j ∈ Λ.light ∧ ¬ Λ.lists.ahead
    · refine sure_light keys₄ side.1 rfl l.1 ((light_opened (f := left g) (x₀ := k.1) (table := K.table) (i := j) (c := p) (q := q) run l.2 alive (opened j m) (side.2.2 l.1).1
        (by rw [secrets, ← echosen]; exact sure_picks fun a u => fit' a ((some_ j m a).1 u)) fun a u z mz => ?_).mono ?_)
      · have i := (some_ j m a).1 u
        have e : c a = some z := by rw [hc', if_pos i]; exact mz
        simp only [added, e, Option.elim]
        rw [← eq, ← erid]
        exact heard_ct fair pos (serves j m) (string := fun bid => .value bid a z.1) (has a i) (fun _ _ _ => rfl)
          fun l B e => ⟨_, by rw [output, eval_map, e]; rfl⟩
      · rintro z ⟨⟨view', live, e, u⟩, grows⟩
        have v a : (live a).map (·.2) = c a := by
          rw [u, hc']
          have := some_ j m a
          cases e : kept j a <;> by_cases n : a ∈ I <;> simp_all
        exact ⟨⟨view', live, e, fun a => by rw [← v]; simp, fun _ _ a z mz => by rw [← v, mz]; rfl⟩, grows⟩
    · refine (sure_plain keys₄ side.1 rfl (fun u => by rw [run]; exact fun n => l ⟨u, n⟩)
        (step_opened (g := left g) run alive (opened j m) fun a u => fit' a ((some_ j m a).1 u))).mono ?_
      rintro z ⟨⟨view', live, e, u⟩, keeps⟩
      refine ⟨⟨view', live, e, fun a => ?_, fun a b => (l ⟨a, b⟩).elim⟩, keeps.grows⟩
      rw [u a, some_ j m, secrets, hc', ← echosen]
      by_cases n : a ∈ I <;> simp [n, Dealt.state]
  rintro ⟨r', w₅⟩ ⟨sh, keys₅, yes, no', grows⟩
  dsimp only at no' sh keys₅ grows ⊢
  replace keys₅ : w₅.1.shared.1 = k := keys₅ ▸ keys₄
  replace rest j (m : j ∉ t.signers) : (w₅.1.state j : Λ.State).took = [] := (no' j m).2 ▸ rest j m
  have fifth j (m : j ∈ t.signers) : let u : Λ.State := w₅.1.state j
      ∃ view' live, u.base.secrets = (K.state Λ.E Λ.T Λ.N j).secrets ∧ u.base.Alive rid ∧ u.base.run 1 = .told t rid view' live ∧
      (∀ a, (live a).isSome ↔ (c a).isSome) ∧ (j ∈ Λ.light → ¬ Λ.lists.ahead → ∀ a, ∀ v ∈ live a, c a = some v.2) ∧ Side g k K rid q j u := by
    obtain ⟨_, -, ⟨⟨view', live, e, a, b⟩, more⟩, -⟩ := yes j m
    dsimp only at e more ⊢
    exact ⟨view', live, by rw [e]; exact (third j m).1, by rw [e]; exact (third j m).2.1, by rw [e]; rfl, a, b,
      (third j m).2.2.2.2.1.grows more⟩
  -- R3
  refine (plays_each (w := w₅) (v := fun a => (c a).elim (fun _ => none) fun z => heard D g k (own Λ k K) (q (.verdict a z.1
    (Fin.ofNat P4 (((∑ j, (sharesIn (r' j) a).getD 0 : ValueShare).val + 2 ^ 7) / 2 ^ 8))))) (fun a _ s => ?_) ⟨rfl, rfl, rfl⟩).bind ?_
  · cases c a
    exacts [⟨rfl, s⟩, keys₅ ▸ plays_asked _ _ s]
  rintro ⟨_, w₆⟩ ⟨rfl, log, state, keys₆⟩
  dsimp only at log state keys₆ ⊢
  rw [keys₅] at keys₆
  rw [← log] at sh grows; rw [← state] at rest fifth
  refine Plays.map (Sure.mono (round_all (m' := 2) (Q := fun j z => (∃ s, z.1 = .responseShares s ∧ On (fun a => (c a).isSome) s) ∧
      z.2.base.secrets = (K.state Λ.E Λ.T Λ.N j).secrets ∧ Side g k K rid q j z.2)
    sh (by omega) bad le_rfl (by omega) (fun _ u => by cases u) fun j m => ?_) ?_)
  · obtain ⟨view', live, secrets, alive, run, some', same, side⟩ := fifth j m
    by_cases l : j ∈ Λ.light ∧ ¬ Λ.lists.ahead
    · refine sure_light keys₆ side.1 rfl l.1 ((light_told (f := left g) (x₀ := k.1) (table := K.table) (i := j) (q := q) run l.2 alive (fun a => by simp [some']) (side.2.2 l.1).1
        fun a z mz v mv => ?_).mono fun z u => ⟨u.1.imp fun s v => ⟨v.1, fun a => by simpa using v.2 a⟩, u.2.1.trans secrets, side.grows u.2.2⟩)
      have e := same l.1 l.2 a z mz
      have i : a ∈ I := by by_contra n; simp [hc', n] at e
      simp only [e, Option.map_some, Option.mem_def, Option.some.injEq] at mv
      simp only [added, e, Option.elim, mv]
      rw [← eq, ← erid]
      exact heard_ct fair pos (serves j m) (string := fun bid => .verdict bid a z.2.1 v) (has a i) (fun _ _ _ => rfl)
        fun l B e => ⟨_, by rw [output, eval_pure, e]; rfl⟩
    · refine (sure_plain keys₆ side.1 rfl (fun u => by rw [run]; exact fun n => l ⟨u, n⟩) ((step_told run alive fun a => by simp [some']).and
        (P' := fun z => z.2.secrets = (w₆.1.state j : Λ.State).base.secrets) ?_)).mono
          fun z u => ⟨u.1.1.imp fun s v => ⟨v.1, fun a => by simpa using v.2 a⟩, u.1.2.trans secrets, side.grows u.2.grows⟩
      rw [at_tell run]
      split_ifs
      exacts [sure_skip fun _ => sure_map.2 (sure_all _ fun _ => rfl), rfl]
  rintro ⟨r'', v⟩ ⟨sh, -, yes, no'', grows'⟩
  dsimp only at sh no'' grows' ⊢
  refine Sure.next (Sure.via (g := left g) (fun _ => rfl) (eval_untrue _)) ⟨fun ⟨i, n⟩ => n ?_, view, fun j m => ?_⟩
  · by_cases m : i ∈ t.signers
    · obtain ⟨_, -, ⟨-, a, b⟩, -⟩ := yes i m
      dsimp only at a
      rw [a]; exact b.2.1
    · intro x u
      rw [(no'' i m).2, rest i m] at u; cases u
  · obtain ⟨i, e, n, ⟨_, _, s⟩, _, _, _, u, u'⟩ := (third j m).2.2.2.2.2
    obtain ⟨_, e', ⟨⟨z, rfl, b⟩, -, side⟩, -⟩ := yes j m
    rw [sh.pub]
    exact ⟨⟨i, e, n, ⟨_, _, grows' (grows s)⟩, _, _, _, grows' (grows u), u'⟩, fun l => (side.2.2 l).2, z, e', b⟩
end Graupel.Outside.Control
