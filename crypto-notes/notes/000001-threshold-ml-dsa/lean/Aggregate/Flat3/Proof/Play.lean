import Aggregate.Flat3.Proof.Walk
import Aggregate.Outer.Proof.Reader.SoundCore

/-! # A run of the interpreter is a run that the listing accepts -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Outer
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut cut_at cut_whole NoSend single_tail lookup_mem treeCost Rising)
variable [F : Frame]

variable {A : Type}

theorem andThen_after {Row B : Type} (k : A → Iop Row B) :
    ∀ p : Prot A, andThen (Iop.after p fun a => .done (some a)) k = Iop.after p k
  | .done none => rfl
  | .done (some _) => rfl
  | .send M c => congrArg (Iop.send M) (funext fun m => andThen_after k (c m))
  | .chal C μ c => congrArg (Iop.chal C μ) (funext fun m => andThen_after k (c m))
theorem andThen_done {Row : Type} : ∀ q : Iop Row A, andThen q (fun a => .done (some a)) = q
  | .done none => rfl
  | .done (some _) => rfl
  | .send M c => congrArg (Iop.send M) (funext fun m => andThen_done (c m))
  | .commit i M c => congrArg (Iop.commit i M) (funext fun m => andThen_done (c m))
  | .chal C μ c => congrArg (Iop.chal C μ) (funext fun m => andThen_done (c m))
  | .read i t xs c => congrArg (Iop.read i t xs) (funext fun m => andThen_done (c m))

/-! ## Checks that follow their steps -/

section
variable {Row : Type}
theorem fq_send {M : Type} {k : M → Iop Row A} {ss : List Step} (h : FollowsQ (.send M k) ss) :
    ∃ (d : Decode M) (ss' : List Step), ss = .msg d :: ss' ∧ Function.Surjective d.run ∧ ∀ m, FollowsQ (k m) ss' := by
  rcases ss with _ | ⟨d | d, ss⟩
  · exact h.elim
  · obtain ⟨rfl, h1, h2⟩ := h
    exact ⟨d, ss, rfl, h1, h2⟩
  · exact h.elim
theorem fq_commit {i} {M : Type} {k : M → Iop Row A} {ss : List Step} (h : FollowsQ (.commit i M k) ss) :
    ∃ (d : Decode M) (ss' : List Step), ss = .msg d :: ss' ∧ Function.Surjective d.run ∧ F.hw ≤ d.w ∧
      ∀ m, FollowsQ (k m) ss' := by
  rcases ss with _ | ⟨d | d, ss⟩
  · exact h.elim
  · obtain ⟨rfl, h1, h2⟩ := h
    exact ⟨d, ss, rfl, h1, h2⟩
  · exact h.elim
theorem fq_chal {C : Type} {μ : PMF C} {k : C → Iop Row A} {ss : List Step} (h : FollowsQ (.chal C μ k) ss) :
    ∃ (d : Decode C) (ss' : List Step), ss = .draw d :: ss' ∧
      (PMF.uniformOfFintype (Fin d.w → Word)).map d.run = μ ∧ ∀ c, FollowsQ (k c) ss' := by
  rcases ss with _ | ⟨d | d, ss⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨d, ss, rfl, h1, h2⟩
theorem fq_read {i t xs} {k : (Fin t → Row) → Iop Row A} {ss : List Step} (h : FollowsQ (.read i t xs k) ss) :
    ∀ rows, FollowsQ (k rows) ss := by
  cases ss <;> exact h

theorem fq_after {B : Type} {k : B → Iop Row A} {rest : List Step} (hk : ∀ b, FollowsQ (k b) rest) :
    ∀ {p : Prot B} {ss : List Step}, Follows p ss → FollowsQ (Iop.after p k) (ss ++ rest)
  | .done none, _, _ => by rw [Iop.after]; cases (_ ++ rest : List Step) <;> trivial
  | .done (some s), _, h => by obtain rfl : _ = [] := h; exact hk s
  | .send _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := follows_send_inv h
    exact ⟨rfl, h1, fun m => fq_after hk (h2 m)⟩
  | .chal _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := follows_chal_inv h
    exact ⟨⟨rfl, h1⟩, fun c => fq_after hk (h2 c)⟩
theorem keeps_then {B : Type} {k : B → Iop Row A} {pl : Plan} {c o : ℕ} :
    ∀ {p : Prot B} {ss : List Step} {r : ℕ}, Follows p ss → (∀ b, pl.Keeps (k b) (r + rounds ss) c o) →
      pl.Keeps (Iop.after p k) r c o
  | .done none, _, _, _, _ => trivial
  | .done (some s), _, _, h, hk => by obtain rfl : _ = [] := h; exact hk s
  | .send _ _, _, _, h, hk => by
    obtain ⟨d, ss, rfl, -, h2⟩ := follows_send_inv h
    exact fun m => keeps_then (h2 m) hk
  | .chal _ _ _, _, r, h, hk => by
    obtain ⟨d, ss, rfl, -, h2⟩ := follows_chal_inv h
    exact fun x => keeps_then (h2 x) fun b => by rw [Nat.add_assoc, Nat.add_comm 1]; exact hk b
theorem good_of {L W : ℕ} : ∀ {q : Iop Row A} {ss : List Step}, FollowsQ q ss → AllFit L W ss → WordReading.Good L W q ss
  | .done o, _, _, _ => good_done o _
  | .send _ _, _, h, ha => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := fq_send h
    exact good_send (allFit_cons.1 ha).1 (fun m => (h1 m).imp fun _ e => by rw [e]) fun m =>
      good_of (h2 m) (allFit_cons.1 ha).2
  | .commit _ _ _, _, h, ha => by
    obtain ⟨d, ss, rfl, h1, -, h2⟩ := fq_commit h
    exact good_commit (allFit_cons.1 ha).1 (fun m => (h1 m).imp fun _ e => by rw [e]) fun m =>
      good_of (h2 m) (allFit_cons.1 ha).2
  | .chal _ _ _, _, h, ha => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := fq_chal h
    exact good_chal (allFit_cons.1 ha).1 h1 fun m => good_of (h2 m) (allFit_cons.1 ha).2
  | .read _ _ _ _, _, h, ha => good_read fun rows => good_of (fq_read h rows) ha
theorem rounds_tree : ∀ {q : Iop Row A} {ss : List Step} (ws), FollowsQ q ss → Rounds (q.tree ws) (rounds ss)
  | .done none, _, _, _ => trivial
  | .done (some _), ss, _, h => by
    obtain rfl : ss = [] := by cases ss <;> exact h
    rfl
  | .send _ _, _, ws, h => by
    obtain ⟨d, ss, rfl, -, h2⟩ := fq_send h
    exact fun m => rounds_tree (ss := ss) ws (h2 m)
  | .commit _ _ _, _, ws, h => by
    obtain ⟨d, ss, rfl, -, -, h2⟩ := fq_commit h
    exact fun m => rounds_tree (ss := ss) _ (h2 m.2)
  | .chal _ _ _, _, ws, h => by
    obtain ⟨d, ss, rfl, -, h2⟩ := fq_chal h
    exact ⟨Nat.succ_pos _, fun c => rounds_tree (ss := ss) ws (h2 c)⟩
  | .read i _ xs k, _, ws, h => rounds_tree (q := k fun j => ws i (xs j)) ws (fq_read h _)
theorem ordered_of {pl : Plan} : ∀ {q : Iop Row A} {r c o : ℕ}, pl.Keeps q r c o → q.Ordered c
  | .done _, _, _, _, _ => trivial
  | .send _ _, _, _, _, h => fun m => ordered_of (h m)
  | .commit _ _ _, _, _, _, h => ⟨h.1, fun m => ordered_of (h.2.2.2 m)⟩
  | .chal _ _ _, _, _, _, h => fun m => ordered_of (h m)
  | .read _ _ _ _, _, _, _, h => ⟨h.2.1, fun m => ordered_of (h.2.2.2.2 m)⟩
theorem tree_after {B : Type} (k : B → Iop Row A) (ws) :
    ∀ p : Prot B, (Iop.after p k).tree ws = p.bind fun b => (k b).tree ws
  | .done none => rfl
  | .done (some _) => rfl
  | .send M c => congrArg (Prot.send M) (funext fun m => tree_after k ws (c m))
  | .chal C μ c => congrArg (Prot.chal C μ) (funext fun m => tree_after k ws (c m))
end

/-! ## The run -/

def wsOf (T : Tx) (i x : ℕ) : F.Row := F.row i ((T.rows (F.tree i) (leaf x)).getD (cut [])).1
def placesOf (T : Tx) : Set (ℕ × ℕ) := {p | T.rows (F.tree p.1) (leaf p.2) ≠ none}
/-- The sizes that the proofs read. -/
def Plan.Small (p : Plan) : Prop := p.trees ≤ 241 ∧ ∀ i < p.trees, p.depth i ≤ 32 ∧ p.width i ≤ Nw

variable {D : Log} {p : Plan}
variable {B : Type} {next : A → (ℕ → Dig) → Act B}
theorem on_read {i t xs} (k : (Fin t → F.Row) → Iop F.Row A) (ss gs roots) : playOn p next (.read i t xs k) ss gs roots =
    (((univ.image xs).sort (· ≤ ·)).mapM fun x => hint (p.width i) >>= fun w => pure (x, w)) >>= fun rows =>
    climb (F.tree i) (p.depth i) rows (roots i) >>= fun _ =>
    playOn p next (k fun h => F.row i ((rows.lookup (xs h)).getD [])) ss gs roots := by
  rw [playOn]
theorem on_send {M} (k : M → Iop F.Row A) (d : Decode M) (ss gs roots) : playOn p next (.send M k) (.msg d :: ss) gs roots =
    recv d.w >>= fun w => playOn p next (k (d.run fun i => w.getD i 0)) ss gs roots := by
  rw [playOn, dif_pos rfl]; rfl
theorem on_commit {i M} (k : M → Iop F.Row A) (d : Decode M) (ss gs roots) :
    playOn p next (.commit i M k) (.msg d :: ss) gs roots = recv d.w >>= fun w =>
      playOn p next (k (d.run fun i => w.getD i 0)) ss gs (Function.update roots i fun j => w.getD j 0) := by
  rw [playOn, dif_pos rfl]; rfl
theorem on_chal {C μ} (k : C → Iop F.Row A) (d : Decode C) (ss g gs roots) :
    playOn p next (.chal C μ k) (.draw d :: ss) (g :: gs) roots =
      draws g d >>= fun c => playOn p next (k c) ss gs roots := by
  rw [playOn, dif_pos rfl]; rfl
theorem on_none {C μ} (k : C → Iop F.Row A) (d : Decode C) (ss roots) :
    playOn p next (.chal C μ k) (.draw d :: ss) [] roots = refuse := by
  rw [playOn.eq_def]

theorem play_done (o : Option A) (ss gs roots) : play p (.done o) ss gs roots = o.elim refuse pure := by
  rw [play, playOn]
theorem play_read {i t xs} (k : (Fin t → F.Row) → Iop F.Row A) (ss gs roots) : play p (.read i t xs k) ss gs roots =
    (((univ.image xs).sort (· ≤ ·)).mapM fun x => hint (p.width i) >>= fun w => pure (x, w)) >>= fun rows =>
    climb (F.tree i) (p.depth i) rows (roots i) >>= fun _ =>
    play p (k fun h => F.row i ((rows.lookup (xs h)).getD [])) ss gs roots := on_read ..
theorem play_send {M} (k : M → Iop F.Row A) (d : Decode M) (ss gs roots) : play p (.send M k) (.msg d :: ss) gs roots =
    recv d.w >>= fun w => play p (k (d.run fun i => w.getD i 0)) ss gs roots := on_send ..
theorem play_commit {i M} (k : M → Iop F.Row A) (d : Decode M) (ss gs roots) :
    play p (.commit i M k) (.msg d :: ss) gs roots = recv d.w >>= fun w =>
      play p (k (d.run fun i => w.getD i 0)) ss gs (Function.update roots i fun j => w.getD j 0) := on_commit ..
theorem play_chal {C μ} (k : C → Iop F.Row A) (d : Decode C) (ss g gs roots) :
    play p (.chal C μ k) (.draw d :: ss) (g :: gs) roots = draws g d >>= fun c => play p (k c) ss gs roots := on_chal ..
theorem play_none {C μ} (k : C → Iop F.Row A) (d : Decode C) (ss roots) :
    play p (.chal C μ k) (.draw d :: ss) [] roots = refuse := on_none ..

theorem rising_sort {t depth : ℕ} {xs : Fin t → ℕ} {n : ℕ} (h : ∀ j, xs j < 2 ^ depth) (ht : t ≤ n) :
    Rising n depth 0 ((univ.image xs).sort (· ≤ ·)) := by
  refine ⟨(Finset.sortedLT_sort _).pairwise, fun i hi => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 ((mem_sort _).1 hi)
    exact h j
  · rw [length_sort]
    exact card_image_le.trans (by simpa using ht)

section
variable {last : B → Iop F.Row Unit} {rest r' : List Step} {x : B} {t' T : Tx}
variable (D p last rest r' x t' T) in
/-- A run of the step a that gives x and ends in t' is a part of the listing's reading, and each tree that it opens is
planted under a root that it was given, or that opens the message of the tree's round. -/
def RunsTo (a : Act B) (q : Iop F.Row B) (ss : List Step) (roots : ℕ → Dig) : Prop :=
  ∀ (t : Tx) (c o : ℕ), (NoSend (ss ++ r') ∨ t.link.msg = []) → p.Keeps q (hist D t.link).length c o → c ≤ p.trees →
    (∀ i, o ≤ i → i < p.trees → Bare t (F.tree i)) → Yields D a t x t' →
    Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (andThen q last) (ss ++ rest)) t.link ∧
      Grows D t.link t'.link (rounds ss) ∧ (∀ tree, (∀ i, o ≤ i → i < p.trees → tree ≠ F.tree i) → Same t t' tree) ∧
      ∀ i, o ≤ i → i < p.trees → Bare t' (F.tree i) ∨ ∃ rt, Planted D t' (F.tree i) (p.depth i) (p.width i) rt ∧
        (i < c → rt = roots i) ∧ (c ≤ i → p.round i < (hist D T.link).length →
          ∃ a ∈ (hist D T.link)[p.round i]?, ∀ j : Fin F.hw, a.1.at j = rt j)

theorem runs_to (hp : p.Small) (hT : ∀ tree j w, t'.rows tree j = some w → T.rows tree j = some w)
    {k : A → Iop F.Row B} {mid : List Step} (hk : ∀ a roots, RunsTo D p last rest r' x t' T (next a roots) (k a) mid roots) :
    ∀ {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {roots : ℕ → Dig}, FollowsQ q ss → AllFit 8192 208 ss →
      Single (ss ++ mid ++ r') → RunsTo D p last rest r' x t' T (playOn p next q ss gs roots) (andThen q k) (ss ++ mid) roots
  | .done none, _, _, _, _, _, _ => fun _ _ _ _ _ _ _ h => by
    rw [playOn] at h
    exact (yields_refuse h).elim
  | .done (some s), ss, _, _, hf, _, _ => by
    obtain rfl : ss = [] := by cases ss <;> exact hf
    rw [playOn]
    exact hk s _
  | .send M c, _, gs, roots, hf, ha, hs => fun t _ _ hq hK hc hb h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_send hf
    rw [on_send] at h
    obtain ⟨w, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨hw, e1, e2, e3, -⟩ := yields_recv h1
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    have sm := Same.of_eq e2 e3
    obtain ⟨a1, a2, a3, a4⟩ := runs_to hp hT hk (hf _) ha (single_tail hs).1 _ _ _ (.inl (single_tail hs).2)
      (by rw [e1]; exact hK _) hc (fun i h1 h2 => (hb i h1 h2).same (sm _)) h2
    rw [e1] at a1 a2
    refine ⟨?_, by simpa [rounds] using (grows_msg _ _).trans a2, fun tr e => (sm tr).trans (a3 tr e), a4⟩
    rw [andThen, andThen, List.cons_append, List.cons_append, readQ_send _ _ _ hd]
    exact ok_send hd hw (hq.resolve_left id) a1
  | .commit i M c, _, gs, roots, hf, ha, hs => fun t _ _ hq hK hc hb h => by
    obtain ⟨d, ss, rfl, -, h6, hf⟩ := fq_commit hf
    obtain ⟨rfl, k1, k2, hK⟩ := hK
    rw [on_commit] at h
    obtain ⟨w, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨hw, e1, e2, e3, -⟩ := yields_recv h1
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    have sm := Same.of_eq e2 e3
    obtain ⟨a1, a2, a3, a4⟩ := runs_to hp hT hk (hf _) ha (single_tail hs).1 _ _ _ (.inl (single_tail hs).2)
      (by rw [e1]; exact hK _) k1 (fun i h1 h2 => (hb i h1 h2).same (sm _)) h2
    rw [e1] at a1 a2
    have hm := hq.resolve_left id
    refine ⟨?_, by simpa [rounds] using (grows_msg _ _).trans a2, fun tr e => (sm tr).trans (a3 tr e),
      fun j j1 j2 => (a4 j j1 j2).imp_right fun ⟨rt, b1, b2, b3⟩ => ⟨rt, b1, fun hj => ?_, fun hj hl => ?_⟩⟩
    · rw [andThen, andThen, List.cons_append, List.cons_append, readQ_commit _ _ _ _ hd]
      exact ok_commit hd hw hm a1
    · rw [b2 (by omega), Function.update_of_ne hj.ne]
    · rcases hj.eq_or_lt with rfl | hj
      · obtain ⟨new, n1, n2, -⟩ := a1
        have n1' : hist D T.link = hist D t.link ++ new := n1
        rw [b2 (by omega), Function.update_self, k2, n1', List.getElem?_append_right le_rfl, Nat.sub_self]
        rcases new with _ | ⟨a, new⟩
        · rw [n1', List.append_nil, k2] at hl; omega
        · refine ⟨a, rfl, fun j => ?_⟩
          have := j.2
          have := F.small
          simpa [hm] using n2 j (by simp [hm]; omega) (by unfold Nw; omega)
      · exact b3 hj hl
  | .chal C μ c, _, gs, roots, hf, ha, hs => fun t _ _ hq hK hc hb h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_chal hf
    rcases gs with _ | ⟨g, gs⟩
    · rw [on_none] at h
      exact (yields_refuse h).elim
    rw [on_chal] at h
    obtain ⟨m, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨w, u, hd, -, hu, rfl, e1, e2, e3⟩ := yields_draws h1
    have g1 := (grows_msg t.link _).trans (grows_closed hu)
    have sm := Same.of_eq e2 e3
    obtain ⟨a1, a2, a3, a4⟩ := runs_to hp hT hk (hf _) (allFit_cons.1 ha).2 hs _ _ _ (.inr (by rw [e1]; rfl))
      (by rw [e1, g1.2.2]; exact hK _) hc (fun i h1 h2 => (hb i h1 h2).same (sm _)) h2
    rw [e1] at a1 a2
    refine ⟨?_, ?_, fun tr e => (sm tr).trans (a3 tr e), a4⟩
    · rw [andThen, andThen, List.cons_append, List.cons_append, readQ_chal _ _ _ _ hd]
      exact ok_chal hu a1
    · have := g1.trans a2
      rwa [show 0 + 1 + rounds (ss ++ mid) = rounds (.draw d :: ss ++ mid) by simp [rounds, Nat.add_comm]] at this
  | .read i n xs c, ss, gs, roots, hf, ha, hs => fun t cc _ hq hK hc hb h => by
    obtain ⟨rfl, k1, k2, k3, hK⟩ := hK
    have hi : i < p.trees := by omega
    rw [on_read] at h
    obtain ⟨rows, s, h1, h⟩ := yields_bind.1 h
    obtain ⟨_, s', h2, h3⟩ := yields_bind.1 h
    obtain ⟨r1, r2, e1, e2, e3⟩ := rows_mapM (R := fun y => y.2.length = p.width i) (fun x t y t' hy => by
      obtain ⟨w, s, y1, y2⟩ := yields_bind.1 hy
      obtain ⟨rfl, rfl⟩ := yields_pure.1 y2
      exact ⟨rfl, hint_still y1⟩) h1
    have ri := rising_sort k3 k2
    have sm := Same.of_eq e2 e3
    obtain ⟨c1, c2, c3, c4⟩ := climb_sound h2 (hp.2 i hi).1 (hp.2 i hi).2 (r1 ▸ ri.1)
      (fun y hy => ⟨ri.2.1 _ (r1 ▸ List.mem_map_of_mem hy), r2 y hy⟩) ((hb i le_rfl hi).same (sm _))
    have ne : ∀ j, i + 1 ≤ j → j < p.trees → F.tree i ≠ F.tree j := fun j j1 j2 e => by
      have := F.apart (by have := hp.1; omega) (by have := hp.1; omega) e; omega
    have el : s'.link = t.link := c3.trans e1
    obtain ⟨a1, a2, a3, a4⟩ := runs_to hp hT hk (fq_read hf _) ha hs _ _ _ (el ▸ hq) (by rw [el]; exact hK _) hc
      (fun j j1 j2 => ((hb j (by omega) j2).same (sm _)).same (c4 _ (ne j j1 j2).symm)) h3
    rw [el] at a1 a2
    have kept := a3 _ ne
    have row : ∀ h, T.rows (F.tree i) (leaf (xs h)) = some (cut ((rows.lookup (xs h)).getD [])) ∧
        ((rows.lookup (xs h)).getD []).length = p.width i := fun h => by
      have m := lookup_mem (x := xs h) (rows := rows) (r1 ▸ (mem_sort _).2 (mem_image_of_mem _ (mem_univ h)))
      exact ⟨hT _ _ _ (by rw [kept.1]; exact c2 _ m), r2 _ m⟩
    refine ⟨?_, a2, fun tr e => ((sm tr).trans (c4 tr (e i le_rfl hi))).trans (a3 tr fun j j1 j2 => e j (by omega) j2),
      fun j j1 j2 => ?_⟩
    · rw [andThen, andThen, readQ_read]
      refine ok_read (fun h => by show T.rows _ _ ≠ none; rw [(row h).1]; simp) ?_
      have : (fun h => wsOf T i (xs h)) = fun h => F.row i ((rows.lookup (xs h)).getD []) := funext fun h => by
        rw [wsOf, (row h).1, Option.getD_some, cut_whole ((row h).2.trans_le (hp.2 i hi).2)]
      rw [this]
      exact a1
    · rcases j1.eq_or_lt with rfl | j1
      · exact .inr ⟨_, c1.same kept, fun _ => rfl, fun h => by omega⟩
      · exact a4 j j1 j2

/-- A run that opens with draws and no nonce ends its first round on the words absorbed so far. -/
theorem first_to (hp : p.Small) (hT : ∀ tree j w, t'.rows tree j = some w → T.rows tree j = some w)
    {k : A → Iop F.Row B} {mid : List Step} (hk : ∀ a roots, RunsTo D p last rest r' x t' T (next a roots) (k a) mid roots)
    {C μ} {q : C → Iop F.Row A} {ss gs roots t c o}
    (hf : FollowsQ (.chal C μ q) ss) (ha : AllFit 8192 208 ss) (hs : Single (ss ++ mid ++ r'))
    (hK : p.Keeps (andThen (.chal C μ q) k) (hist D t.link).length c o) (hc : c ≤ p.trees)
    (hb : ∀ i, o ≤ i → i < p.trees → Bare t (F.tree i)) (h : Yields D (playOn p next (.chal C μ q) ss (0 :: gs) roots) t x t') :
    ∃ y, (hist D T.link)[(hist D t.link).length]? = some (cut t.link.msg, y) := by
  obtain ⟨d, ss, rfl, -, hf⟩ := fq_chal hf
  rw [on_chal] at h
  obtain ⟨m, s, h1, h2⟩ := yields_bind.1 h
  obtain ⟨w, u, hd, hw, hu, rfl, e1, e2, e3⟩ := yields_draws h1
  obtain rfl := hw rfl
  have g1 := (grows_msg t.link _).trans (grows_closed hu)
  obtain ⟨⟨new, a1, -⟩, -⟩ := runs_to hp hT hk (hf _) (allFit_cons.1 ha).2 hs _ _ _ (.inr (by rw [e1]; rfl))
    (by rw [e1, g1.2.2]; exact hK _) hc (fun i h1 h2 => (hb i h1 h2).same (Same.of_eq e2 e3 _)) h2
  refine ⟨stream u, ?_⟩
  rw [a1, e1, hist_closed hu, List.append_assoc]
  exact (List.getElem?_append_right le_rfl).trans (by simp)

theorem runs_pure (hk : Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (last x) rest) t'.link) (a : B) (roots) :
    RunsTo D p last rest r' x t' T (pure a) (.done (some a)) [] roots := fun _ _ _ _ _ _ hb h => by
  obtain ⟨rfl, rfl⟩ := yields_pure.1 h
  exact ⟨hk, Grows.refl _, fun _ _ => Same.of_eq rfl rfl _, fun i h1 h2 => .inl (hb i h1 h2)⟩
end

theorem play_sound (hp : p.Small) {k : A → Iop F.Row Unit} {rest r' : List Step} {x : A} {t' T : Tx}
    (hT : ∀ tree j w, t'.rows tree j = some w → T.rows tree j = some w)
    (hk : Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (k x) rest) t'.link) :
    ∀ {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {roots : ℕ → Dig} {t : Tx} {c o : ℕ}, FollowsQ q ss →
      AllFit 8192 208 ss → Single (ss ++ r') → (NoSend (ss ++ r') ∨ t.link.msg = []) →
      p.Keeps q (hist D t.link).length c o → c ≤ p.trees → (∀ i, o ≤ i → i < p.trees → Bare t (F.tree i)) →
      Yields D (play p q ss gs roots) t x t' →
      Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (andThen q k) (ss ++ rest)) t.link ∧
        Grows D t.link t'.link (rounds ss) ∧ (∀ tree, (∀ i, o ≤ i → i < p.trees → tree ≠ F.tree i) → Same t t' tree) ∧
        ∀ i, o ≤ i → i < p.trees → Bare t' (F.tree i) ∨ ∃ rt, Planted D t' (F.tree i) (p.depth i) (p.width i) rt ∧
          (i < c → rt = roots i) ∧ (c ≤ i → p.round i < (hist D T.link).length →
            ∃ a ∈ (hist D T.link)[p.round i]?, ∀ j : Fin F.hw, a.1.at j = rt j) := by
  intro q ss gs roots t c o hf ha hs hq hK hc hb h
  have := runs_to (gs := gs) (roots := roots) hp hT (runs_pure (r' := r') hk) hf ha (by rwa [List.append_nil])
  rw [andThen_done, List.append_nil] at this
  exact this t c o hq hK hc hb h

theorem play_first (hp : p.Small) {k : A → Iop F.Row Unit} {rest r' : List Step} {x : A} {t' T : Tx}
    (hT : ∀ tree j w, t'.rows tree j = some w → T.rows tree j = some w)
    (hk : Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (k x) rest) t'.link) {C μ} {c : C → Iop F.Row A}
    {ss gs roots t n o} (hf : FollowsQ (.chal C μ c) ss) (ha : AllFit 8192 208 ss) (hs : Single (ss ++ r'))
    (hK : p.Keeps (.chal C μ c) (hist D t.link).length n o) (hc : n ≤ p.trees)
    (hb : ∀ i, o ≤ i → i < p.trees → Bare t (F.tree i)) (h : Yields D (play p (.chal C μ c) ss (0 :: gs) roots) t x t') :
    ∃ y, (hist D T.link)[(hist D t.link).length]? = some (cut t.link.msg, y) :=
  first_to hp hT (runs_pure (r' := r') hk) hf ha (by rwa [List.append_nil]) (by rwa [andThen_done]) hc hb h

theorem ok_absorb {L l : Link} {ws P q w} (h : Ok D L ws P q { l with msg := l.msg ++ w }) : Ok D L ws P q l := by
  obtain ⟨new, h1, h2, h3⟩ := h
  exact ⟨new, h1, fun j hj hN => (h2 j (by simp; omega) hN).trans (List.getD_append _ _ _ _ hj), h3⟩

/-- A tree with no opening, words that are absorbed, and then a check with openings. -/
theorem two_parts (hp : p.Small) (h1 : 1 ≤ p.trees) {C μ} {c : C → Prot A} {k : A → Iop F.Row Unit} {ss ss' gs gs'}
    (hf : Follows (.chal C μ c) ss) (hf' : ∀ a, FollowsQ (k a) ss') (hK : ∀ a, p.Keeps (k a) (rounds ss) 1 0)
    (ha : AllFit 8192 208 (ss ++ ss')) (hs : Single (ss ++ ss')) (hq : NoSend ss') {roots} {t t' T : Tx} {a : A} {w}
    (h0 : t.link.past = none) (hb : ∀ tree, Bare t tree)
    (h : Yields D (play p (.after (.chal C μ c) fun a => .done (some a)) ss (0 :: gs) roots) t a t')
    (h' : Yields D (play p (k a) ss' gs' roots) { t' with link.msg := t'.link.msg ++ w } () T) :
    (∃ y, (hist D T.link)[0]? = some (cut t.link.msg, y)) ∧
    Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (.after (.chal C μ c) k) (ss ++ ss')) t.link ∧
    Grows D t.link T.link (rounds (ss ++ ss')) ∧ (∀ tree, (∀ i < p.trees, tree ≠ F.tree i) → Bare T tree) ∧
    ∀ i < p.trees, Bare T (F.tree i) ∨ ∃ rt, Planted D T (F.tree i) (p.depth i) (p.width i) rt ∧
      (i < 1 → rt = roots i) ∧ (1 ≤ i → p.round i < (hist D T.link).length →
        ∃ a ∈ (hist D T.link)[p.round i]?, ∀ j : Fin F.hw, a.1.at j = rt j) := by
  obtain ⟨f1, f2⟩ := allFit_append.1 ha
  have z : (hist D t.link).length = 0 := by rw [hist, h0]; rfl
  have k1 : ∀ o, p.Keeps (Row := F.Row) (.after (.chal C μ c) fun a => .done (some a)) (hist D t.link).length 1 o :=
    fun o => keeps_then (k := fun a => (.done (some a) : Iop F.Row A)) hf fun _ => trivial
  have fq : FollowsQ (Row := F.Row) (.after (.chal C μ c) fun a => .done (some a)) ss := by
    simpa using fq_after (rest := []) (k := fun a => (.done (some a) : Iop F.Row A)) (fun _ => rfl) hf
  have loud : NoSend (ss ++ ss') := by obtain ⟨d, _, rfl, -⟩ := follows_chal_inv hf; trivial
  obtain ⟨-, g2, s2, -⟩ := play_sound (T := t') (k := fun _ => .done (some ())) (rest := []) hp
    (fun _ _ _ h => h) (by rw [readQ_done]; exact ok_done) fq f1 hs (.inl loud) (k1 p.trees) h1 (fun _ _ _ => hb _) h
  have b2 : ∀ tree, Bare t' tree := fun tr => (hb tr).same (s2 tr fun i h h' => by omega)
  have len : (hist D t'.link).length = rounds ss := by rw [g2.2.2, z, Nat.zero_add]
  obtain ⟨a1, g4, s4, p4⟩ := play_sound (T := T) (k := fun a => .done (some a)) (rest := []) (r' := [])
    (t := { t' with link.msg := t'.link.msg ++ w }) hp (fun _ _ _ h => h) (by rw [readQ_done]; exact ok_done) (hf' a) f2 (by rw [List.append_nil]; exact Reader.single_right hs)
    (.inl (by rwa [List.append_nil])) (by have := hK a; rwa [← len] at this) h1 (fun _ _ _ => b2 _) h'
  rw [andThen_done, List.append_nil] at a1
  have hT : ∀ tree j w, t'.rows tree j = some w → T.rows tree j = some w := fun tr j w h => by
    rw [(b2 tr).1] at h; cases h
  obtain ⟨a2, -⟩ := play_sound (k := k) hp hT (ok_absorb a1) fq f1 hs (.inl loud) (k1 0) h1 (fun _ _ _ => hb _) h
  have a0 := play_first (k := k) hp hT (ok_absorb a1) fq f1 hs (k1 0) h1 (fun _ _ _ => hb _) h
  rw [andThen_after] at a2
  exact ⟨z ▸ a0, a2, rounds_append _ _ ▸ (g2.trans (grows_msg _ _)).trans g4,
    fun tree e => (b2 tree).same (s4 tree fun i _ hi => e i hi), fun i hi => p4 i (Nat.zero_le _) hi⟩

/-- The calls of a run: one for each run of draws, and the rows and nodes of the trees from `o` on. -/
def Plan.cost (p : Plan) (o : ℕ) : ℕ := ∑ i ∈ Ico o p.trees, treeCost (p.queries i) (p.depth i) 0 (p.depth i + 1)

/-- The calls of a run in parts. -/
theorem spends_on {k : A → Iop F.Row B} {n : ℕ}
    (hk : ∀ a roots r c o, p.Keeps (k a) r c o → c ≤ p.trees → Spends (next a roots) (n + p.cost o)) :
    ∀ {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {roots : ℕ → Dig} {r c o : ℕ},
    p.Keeps (andThen q k) r c o → c ≤ p.trees → Spends (playOn p next q ss gs roots) (gs.length + (n + p.cost o))
  | .done none, _, _, _, _, _, _, _, _ => by rw [playOn]; exact spends_refuse
  | .done (some a), _, _, _, _, _, _, hK, hc => by
    rw [playOn]; exact (hk a _ _ _ _ hK hc).mono (Nat.le_add_left _ _) fun _ x => x
  | .send M k, ss, gs, _, _, _, _, hK, hc => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [playOn.eq_def]; exact spends_refuse
    · rw [playOn]
      split
      · exact (spends_recv _).bind0 fun _ _ => spends_on hk (hK _) hc
      · exact spends_refuse
    · rw [playOn.eq_def]; exact spends_refuse
  | .commit i M k, ss, gs, _, _, _, _, hK, hc => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [playOn.eq_def]; exact spends_refuse
    · rw [playOn]
      split
      · exact (spends_recv _).bind0 fun _ _ => spends_on hk (hK.2.2.2 _) (hK.1 ▸ hK.2.1)
      · exact spends_refuse
    · rw [playOn.eq_def]; exact spends_refuse
  | .chal C μ k, ss, gs, _, _, _, _, hK, hc => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [playOn.eq_def]; exact spends_refuse
    · rw [playOn.eq_def]; exact spends_refuse
    · rcases gs with _ | ⟨g, gs⟩
      · rw [playOn.eq_def]; exact spends_refuse
      · rw [playOn]
        split
        · exact ((spends_draws g d).bind fun _ _ => spends_on hk (hK _) hc).mono
            (by rw [List.length_cons]; omega) fun _ x => x
        · exact spends_refuse
  | .read i n xs k, ss, gs, roots, _, c, _, ⟨e, k1, k2, k3, hK⟩, hc => by
    subst e
    rw [on_read]
    refine Spends.bind0 (P := fun rows => Rising (p.queries i) (p.depth i) 0 (rows.map Prod.fst))
      ((spends_mapM (key := fun i => i) (c := 0) (fun _ => (spends_hint _).bind0 fun _ _ => spends_pure rfl) _).mono
        (Nat.zero_mul _).le fun rows e => by rw [e, List.map_id']; exact rising_sort k3 k2) fun rows hr => ?_
    refine ((spends_climb _ _ hr).bind fun _ _ => spends_on hk (hK _) hc).mono (le_of_eq ?_) fun _ x => x
    rw [Plan.cost, Plan.cost, sum_eq_sum_Ico_succ_bot (show i < p.trees by omega)]
    omega

theorem spends_play {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {roots : ℕ → Dig} {r c o : ℕ}
    (hK : p.Keeps q r c o) (hc : c ≤ p.trees) : Spends (play p q ss gs roots) (gs.length + p.cost o) := by
  have := spends_on (n := 0) (k := fun a => .done (some a)) (next := fun a _ => pure a) (ss := ss) (gs := gs) (roots := roots)
    (fun _ _ _ _ _ _ _ => spends_pure trivial) (by rwa [andThen_done]) hc
  rwa [Nat.zero_add] at this

end Aggregate.Flat3
