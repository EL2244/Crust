import Selection.Proof.Seeds.Ideal
import Selection.Proof.Sdith.Calls
import Selection.Proof.Sdith.Distinct
/-! The mean number of distinct calls of the reductions. -/
namespace Selection.Sdith
open Faest Seeds Ratio
open Faest.Prog hiding pure bind
open Eval (ev)
variable {P : Params} {H : Hashes P} {f : Fns P} {α : Type} {M : List (Selection.Call 128 128)}

theorem fresh_costs {p : Prog (O P) α} {m : Nat} (h : Costs p m) : fresh (cipherIn H) f M p ≤ m :=
  fresh_atMost (fun q c h => by cases q <;> first | rfl | cases h) h

theorem fresh_free {p : Prog (O P) α} (h : Costs p 0) : fresh (cipherIn H) f M p ≤ 0 := fresh_costs h

def logOf (H : Hashes P) (f : Fns P) (p : Prog (O P) α) : List (Selection.Call 128 128) :=
  (ev (S := O P) f ((cipherIn H).logged p)).2

theorem logged_det {p : Prog (O P) α} (h : Deterministic p) : ∃ a, withFns f ((cipherIn H).logged p) =
    .pure (a, logOf H f p) := ⟨_, withFns_det (det_loggedFrom h [])⟩

abbrev matrixLog (H : Hashes P) (f : Fns P) (seed : Block) := logOf H f (matrix seed)

theorem fresh_matrix (seed) : fresh (cipherIn H) f (matrixLog H f seed) (matrix seed) ≤ 0 := by
  obtain ⟨_, h⟩ := logged_det (H := H) (f := f) (det_matrix seed)
  rw [fresh, h, expect_pure, outside_self]; exact Rat.le_refl

theorem gen_log : All (fun r => ∀ c ∈ matrixLog H f r.1.1.seed, c ∈ r.2) (withFns f ((cipherIn H).logged gen)) := by
  let M (r : PK × Vector K 5) := matrixLog H f r.1.seed
  have h (n) : All (fun r => ∀ c ∈ M r.1, c ∈ r.2) (withFns f ((cipherIn H).logged ((bits 128).bind fun seed =>
      (bits 128).bind fun s => (acceptedWords s n []).bind fun words => keyPair seed fun c => words.getD c 0 % 185))) :=
    all_log_bind fun seed => all_log_bind fun _ => all_log_bind fun _ => 
      (logged_det (det_matrix seed)).elim fun _ h => all_log_map h _ rfl
  exact h _

theorem fresh_prove (pk w salt l) : fresh (cipherIn H) f (matrixLog H f pk.seed) (prove pk w salt l) ≤ 0 := by
  have hc (x) : fresh (cipherIn H) f (matrixLog H f pk.seed) (constraints pk x) ≤ 0 + 0 :=
    fresh_bind_le' (fresh_matrix _) fun _ => fresh_map (fresh_free (hash_calls _ _)) _
  have hp : fresh (cipherIn H) f (matrixLog H f pk.seed) (prove pk w salt l) ≤ 0 + (0 + (0 + (0 + 0))) :=
    fresh_bind_le' (fresh_free (auxDigest_calls _ _ _)) fun _ =>
      fresh_bind_le' (fresh_free ((hash_calls _ _).map _)) fun _ =>
        fresh_bind_le' (fresh_free (hash_calls _ _)) fun _ => fresh_map (hc _) _
  simpa only [Rat.add_zero] using hp

abbrev Signer (P : Params) :=
  PK → Vector K 5 → Option (scheme P).Ch → Block × Opening 128 11 → Prog (O P) (scheme P).Triple

def treeWith (sg : Signer P) : OneTree (scheme P) 128 128 11 := { tree P with signer := sg }

/-- The signer calls the cipher on the nodes of one tree, and to expand the matrix. -/
def Cheap (H : Hashes P) (sg : Signer P) : Prop := ∀ f pk w ch (i : Indices P) o, Seeds.TreeFits i.paths o →
  fresh (cipherIn H) f (matrixLog H f pk.seed) (sg pk w ch o) ≤ P.treeCalls

theorem cheap_signer : Cheap H (tree P).signer := fun f pk w ch i o h => by
  have := fresh_bind_le' (fresh_costs (H := H) (f := f) (expand_calls o.1 i h.1)) fun r => fresh_prove pk w o.1 r.2
  rw [Rat.add_zero] at this
  exact fresh_map this _

def selFresh (H : Hashes P) (f : Fns P) : Rat := fresh (cipherIn H) f [] ((bits 256).bind sampleChallenge)

theorem fresh_challenge : fresh (cipherIn H) f M (tree P).challenge ≤ selFresh H f := by
  have h (ch) : Costs (coinsOnly (index (P := P) ch) : Prog (O P) _) 0 :=
    atMost_lift_zero (S := Sig.empty) (fun (q : Empty) => nomatch q) _
  have e : (tree P).challenge = ((bits 256).bind fun R => (sampleChallenge R).bind fun ch => .pure (R, ch)).bind
      fun r => (coinsOnly (index r.2)).bind fun i => .pure (#v[r.1], r.2, i) := by
    simp only [bind_assoc', pure_bind']; rfl
  have h1 : fresh (cipherIn H) f M ((bits 256).bind fun R => (sampleChallenge R).bind fun ch => .pure (R, ch)) ≤
      selFresh H f := by
    refine Rat.le_trans (fresh_le_all _) (le_of_eq' ?_)
    simp only [selFresh, fresh, logged_bind, withFns_bind, expect_bind, logged_pure, withFns_pure, expect_pure,
      List.nil_append]
  have := fresh_bind_le' h1 fun r => fresh_map (fresh_free (h r.2)) fun i => (#v[r.1], r.2, i)
  rw [Rat.add_zero] at this
  rw [e]; exact this

/-- Answers in the right format, for at most `c` calls each. -/
def Answers (P : Params) (c : Nat) (ans : List Paths → Prog (O P) (List (Block × Opening 128 11))) : Prop :=
  ∀ is : List (Indices P), let ts := is.map (·.paths)
    Costs (ans ts) (is.length * c) ∧ All (fun os => os.length = ts.length ∧ ∀ x ∈ ts.zip os, Seeds.TreeFits x.1 x.2) (ans ts)

@[irreducible] def selLog (H : Hashes P) (f : Fns P) (R : Vector (BitVec 256) 1) := logOf H f (sampleChallenge R[0])

theorem logged_sel (R : Vector (BitVec 256) 1) :
    ∃ a, withFns f ((cipherIn H).logged (sampleChallenge R[0])) = .pure (a, selLog H f R) := by
  unfold selLog; exact logged_det ((scheme P).sel_det R)

theorem challenge_log : All (fun r => ∀ c ∈ selLog H f r.1.1, c ∈ r.2) (withFns f ((cipherIn H).logged (tree P).challenge)) := by
  have e : (tree P).challenge = (bits 256).bind fun R => (sampleChallenge R).bind fun ch =>
      (coinsOnly (index ch)).bind fun i => .pure (#v[R], ch, i) := by
    simp only [OneTree.challenge, bind_eq, vec, bind_assoc', pure_bind']; rfl
  rw [e]
  refine all_log_bind (M := fun r : _ × _ => selLog H f r.1) fun R => ?_
  obtain ⟨a, h⟩ := logged_sel (H := H) (f := f) #v[R]
  exact all_log_first (M := fun r : _ × _ => selLog H f r.1) h (all_any fun _ => rfl)

/-- The distinguisher makes at most `q` calls besides those that `sel` makes on the rows of its sessions. -/
def Spends (H : Hashes P) (qp : Nat) (D : (scheme P).Distinguisher) (q : Nat) : Prop := ∀ f pk l M, l.length = qp →
  (∀ t ∈ l, ∀ c ∈ selLog H f t.1, c ∈ M) → fresh (cipherIn H) f M (D pk l) ≤ q

theorem spends_of {qp q} {D : (scheme P).Distinguisher} (hD : ∀ pk l, l.length = qp → (D pk l).AtMost Call.isCipher q) :
    Spends H qp D q := fun _ _ _ _ h _ => fresh_costs (hD _ _ h)

theorem fresh_treeAdv {sg} (hs : Cheap H sg) {c q : Nat} {ans} (ha : Answers P c ans) (qp : Nat) {D : (scheme P).Distinguisher}
    (hD : Spends H qp D q) :
    fresh (cipherIn H) f [] (((treeWith sg).treeAdv qp D).bind fun r => (ans r.1).bind r.2) ≤
      fresh (cipherIn H) f [] gen + (qp * selFresh H f + ((qp * c : Nat) + (qp * P.treeCalls + q))) := by
  have e : (((treeWith sg).treeAdv qp D).bind fun r => (ans r.1).bind r.2) = gen.bind fun r : PK × Vector K 5 =>
      (vec (tree P).challenge qp).bind fun (cs : Vector ((scheme P).Row × Option (scheme P).Ch × Indices P) qp) =>
        (ans ((cs.toList.map (·.2.2)).map (·.paths))).bind fun os =>
        (mapList (fun x => (sg r.1 r.2 x.1.2.1 x.2).bind fun t => .pure (x.1.1, t))
          (cs.toList.zip os)).bind (D r.1) := by
    simp only [OneTree.treeAdv, bind_eq, pure_eq, bind_assoc', pure_bind', List.map_map]; rfl
  rw [e]
  refine fresh_after (M := fun r => matrixLog H f r.1.seed) gen_log fun r =>
    Rat.le_trans (fresh_after (M := fun cs => cs.toList.flatMap fun x : _ × _ => selLog H f x.1) (all_log_vec (M := fun x : _ × _ => selLog H f x.1) challenge_log qp)
      fun (cs : Vector ((scheme P).Row × Option (scheme P).Ch × Indices P) qp) => ?_)
      (Rat.add_le_add_right.2 (fresh_vec fresh_challenge qp))
  have ⟨h1, h2⟩ := ha (cs.toList.map (·.2.2))
  have hl : (cs.toList.map (·.2.2)).length = qp := List.length_map .. |>.trans Vector.length_toList
  rw [hl] at h1
  refine fresh_bind_le (fresh_costs h1) h2 fun os ho => fresh_bind_le ?_
    (all_mapList (P := fun t => ∃ x ∈ cs.toList, t.1 = x.1) fun x hx => all_any fun _ => ⟨x.1, (List.of_mem_zip hx).1, rfl⟩)
    fun _ h => hD _ _ _ _ (h.1.trans (List.length_zip.trans (by
      have : os.length = qp := by simpa using ho.1
      rw [Vector.length_toList, this, Nat.min_self]))) fun t ht c hc => (h.2 t ht).elim fun x hx =>
        List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hx.1, hx.2 ▸ hc⟩)
  rw [List.map_map] at ho
  refine Rat.le_trans (fresh_mapList (a := P.treeCalls) fun x hx =>
    fresh_map (Rat.le_trans (fresh_mono (by simp +contextual) _) (hs _ _ _ _ _ _ (fits_of_zip ho.2 x hx))) _) (Rat.mul_le_mul_of_nonneg_right ?_ Rat.natCast_nonneg)
  rw [List.length_zip, Vector.length_toList]
  exact_mod_cast Nat.min_le_left ..

theorem mean_treeAdv {sg} (hg : Cheap H sg) {c q : Nat} {ans} (ha : Answers P c ans) (qp : Nat) {D : (scheme P).Distinguisher}
    (hD : Spends H qp D q) :
    meanCalls (cipherIn H) (((treeWith sg).treeAdv qp D).bind fun r => (ans r.1).bind r.2) ≤
      q + meanCalls (cipherIn H) gen + qp * (selCalls H + (P.treeCalls + c : Nat)) := by
  have hs : selCalls H = icm fun E => selFresh H ((cipherIn H).fns E) := meanCalls_eq _ _
  rw [meanCalls_eq, meanCalls_eq, hs]
  refine Rat.le_trans (expect_mono _ fun E => fresh_treeAdv hg ha qp hD) (le_of_eq' ?_)
  simp only [expect_add, expect_mul_left, expect_const, icm]
  push_cast; grind

theorem selCalls_hash (h : P.cipher = false) : selCalls H ≤ 0 := by
  rw [selCalls, meanCalls_eq]
  refine expect_le _ fun E => fresh_free ((atMost_bits 256 0).bind (m := 0) fun R => ?_)
  have := sel_calls (P := P) R
  rwa [h] at this

theorem answers_mapList {c : Nat} {w : Paths → Prog (O P) (Block × Opening 128 11)}
    (h : ∀ i : Indices P, Costs (w i.paths) c ∧ All (Seeds.TreeFits i.paths) (w i.paths)) : Answers P c (mapList w) := by
  intro is ts
  have hi : ∀ t ∈ ts, Costs (w t) c ∧ All (Seeds.TreeFits t) (w t) := by
    simp only [ts, List.mem_map]; rintro _ ⟨i, _, rfl⟩; exact h i
  exact ⟨by simpa [ts] using atMost_mapList fun t ht => (hi t ht).1, all_mapList_zip fun t ht => (hi t ht).2⟩

theorem answers_lists {Q A : Type} {c c' : Nat} {ask : Paths → Q} {W : List Q → Prog (O P) (List A)} {fits : Q → A → Prop}
    {ans : Paths → A → Prog (O P) (Block × Opening 128 11)}
    (hW : ∀ is : List (Indices P), let qs := (is.map (·.paths)).map ask
      Costs (W qs) (is.length * c') ∧ All (fun as => as.length = qs.length ∧ ∀ x ∈ qs.zip as, fits x.1 x.2) (W qs))
    (h : ∀ (i : Indices P) a, fits (ask i.paths) a → Costs (ans i.paths a) c ∧ All (Seeds.TreeFits i.paths) (ans i.paths a)) :
    Answers P (c + c') fun ts => (W (ts.map ask)).bind fun as => mapList (fun x => ans x.1 x.2) (ts.zip as) := by
  intro is ts
  have h1 : All (fun as => as.length = (ts.map ask).length ∧ _) (W (ts.map ask)) := (hW is).2
  have hx {as} (ha : as.length = (ts.map ask).length ∧ ∀ x ∈ (ts.map ask).zip as, fits x.1 x.2) :
      ∀ x ∈ ts.zip as, Costs (ans x.1 x.2) c ∧ All (Seeds.TreeFits x.1) (ans x.1 x.2) := fun x hx => by
    have := ha.2 (ask x.1, x.2) (by rw [List.zip_map_left]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
    obtain ⟨i, _, e⟩ := List.mem_map.1 (List.of_mem_zip hx).1
    rw [← e] at this ⊢; exact h i _ this
  refine ⟨((hW is).1.bind_on (m := is.length * c) h1 fun as ha =>
    (atMost_mapList fun x h => (hx ha x h).1).mono (Nat.mul_le_mul_right _ ?_)).mono (by rw [Nat.mul_add]; omega),
    h1.bind fun as ha => (all_mapList_zip (fits := fun x => Seeds.TreeFits x.1) fun x h => (hx ha x h).2).mono
      fun os ho => ⟨?_, fun x hx => ?_⟩⟩
  · simp [ts]; omega
  · have := ha.1; simp at this; simp [ho.1, this]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := ha.1
    simp only [List.length_zip, List.length_map] at hj this
    have := ho.2 (((ts.zip as).zip os)[j]'(by simp; omega)) (List.getElem_mem _)
    simpa using this

theorem answers_via {Q A : Type} {c : Nat} {ask : Paths → Q} {w : Q → Prog (O P) A} {fits : Q → A → Prop}
    {ans : Paths → A → Prog (O P) (Block × Opening 128 11)} (hw : ∀ x, Costs (w x) 0 ∧ All (fits x) (w x))
    (h : ∀ (i : Indices P) a, fits (ask i.paths) a → Costs (ans i.paths a) c ∧ All (Seeds.TreeFits i.paths) (ans i.paths a)) :
    Answers P c fun ts => (mapList w (ts.map ask)).bind fun as => mapList (fun x => ans x.1 x.2) (ts.zip as) :=
  answers_lists (c' := 0) (fun _ => ⟨atMost_mapList (n := 0) fun x _ => (hw x).1, all_mapList_zip fun x _ => (hw x).2⟩) h

theorem uniformOpening_fits (t : Paths) : Costs (treeIdeal t : Prog (O P) (Block × Opening 128 11)) 0 ∧
    All (Seeds.TreeFits t) (treeIdeal t : Prog (O P) (Block × Opening 128 11)) := by
  constructor
  · rw [coinsOnly_treeIdeal]; exact atMost_lift_zero (S := Sig.empty) (fun (q : Empty) => nomatch q) _
  · have h (l : List Nat) : All (fun z => z.map (·.1) = l)
        (mapList (S := O P) (fun v => (vec (bits 128) 11).bind fun k => .pure (v, k)) l) := by
      induction l with
      | nil => exact rfl
      | cons v l ih => exact all_bind.2 (all_any fun _ => ih.bind fun z hz => by simp [hz])
    exact all_any fun _ => all_bind.2 ((all_tags _).bind fun _ h1 => (h _).bind fun _ h2 => ⟨h1, h2⟩)

variable {q : Nat} (qp : Nat) {D : (scheme P).Distinguisher} (hD : Spends H qp D q)
include hD

theorem mean_ideal {sg} (hg : Cheap H sg) : meanCalls (cipherIn H) (((treeWith sg).treeAdv qp D).play treeIdeal) ≤
    q + meanCalls (cipherIn H) gen + qp * (selCalls H + (P.treeCalls + 0 : Nat)) :=
  mean_treeAdv hg (answers_mapList fun _ => uniformOpening_fits _) qp hD

theorem mean_via {Q A : Type} {c : Nat} {ask : Paths → Q} {w : Q → Prog (O P) A} {fits : Q → A → Prop}
    {ans : Paths → A → Prog (O P) (Block × Opening 128 11)} (hw : ∀ x, Costs (w x) 0 ∧ All (fits x) (w x))
    (h : ∀ (i : Indices P) a, fits (ask i.paths) a → Costs (ans i.paths a) c ∧ All (Seeds.TreeFits i.paths) (ans i.paths a)) :
    meanCalls (cipherIn H) ((((tree P).treeAdv qp D).via ask ans).play w) ≤
      q + meanCalls (cipherIn H) gen + qp * (selCalls H + (P.treeCalls + c : Nat)) := by
  have := mean_treeAdv (H := H) cheap_signer (answers_via hw h) qp hD
  rw [show treeWith (tree P).signer = tree P from rfl] at this
  simp only [bind_assoc'] at this
  simp only [Adv.play, Adv.via, bind_eq, bind_assoc', pure_bind']
  exact this

theorem mean_place {n b c : Nat} {F : Keyed (O P) 128 128 n} (hF : ∀ k salt v, Costs (F k salt v) b) {ask : Paths → List Nat}
    {ans : Paths → Block × List (Blocks 128 n) → Prog (O P) (Block × Opening 128 11)}
    (hask : ∀ i : Indices P, (ask i.paths).length ≤ P.tau)
    (h : ∀ (i : Indices P) a, PrfFits (ask i.paths) a →
      Costs (ans i.paths a) c ∧ All (Seeds.TreeFits i.paths) (ans i.paths a)) (i j : Nat) :
    meanCalls (cipherIn H) ((placeAdv F (((tree P).treeAdv qp D).via ask ans) i j).play (prfWorld .uniform)) ≤
      q + meanCalls (cipherIn H) gen + qp * (selCalls H + (P.treeCalls + (c + P.tau * b) : Nat)) := by
  have := mean_treeAdv (H := H) cheap_signer (answers_lists (c' := P.tau * b)
    (W := fun qs => (prfWorld .uniform (((qs.getD i []).drop j).take 1)).bind (around F qs i j)) (fun is => ⟨?_,
      (prfWorld_fits _ _).bind fun _ => around_fits⟩) h) qp hD
  · rw [show treeWith (tree P).signer = tree P from rfl] at this
    simp only [bind_assoc'] at this
    simp only [placeAdv_eq, Adv.play, Adv.via, mapList, bind_eq, bind_assoc', pure_bind', List.headD_cons]
    exact this
  · refine ((prfWorld_calls (b := 0) (fun _ _ _ => atMost_blocks _) (Nat.le_refl _)).bind fun a =>
      around_calls hF (x := P.tau) (fun l hl => ?_) i j a).mono (by simp [Nat.mul_assoc])
    simp only [List.map_map, List.mem_map] at hl
    obtain ⟨i, -, rfl⟩ := hl
    exact hask i

end Selection.Sdith
