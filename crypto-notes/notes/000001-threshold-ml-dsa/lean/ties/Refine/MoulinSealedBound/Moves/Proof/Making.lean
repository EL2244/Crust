import Refine.MoulinSealedBound.Moves.Proof.MakingTurn
import Refine.MoulinSealedBound.Moves.Proof.RepliesFirst
import Refine.MoulinSealedBound.Keys.Inner.Claim
/-! # Key generation: the first call, and the whole claim -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here afterFirst keyIn ChannelIs placeOf blockAt partyList CommitteeIs)
open Refine.Moulin.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Moulin.Shut (bareCh)
open Refine.Moulin.Key (keepAt moveSent passed after24 after28)
open MoulinMajority.Sealed.OnBytes (taggers unframe Listing Mark)
open Aeneas.Std.WP
open Refine.MoulinSealed (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets)
open Refine.MoulinSealedBound.Keys (Fails outer getD_nats points_of isStored blocks_of zip_map pointsOf)
open Refine.MoulinSealedBound.Keys.Machine (piece_at list_all ofFn_blockAt lookup_self)
open Refine.Moulin (taskParts TaskIs greeted)
variable {G : Setup} {α : Type}

theorem shape_made {ρ : ℕ} {ps : List Bytes} {t nm} (h : shape (G := G) ps ρ ρ = some (t, nm)) (k : ps.getD 1 [] = [1]) :
    t = .keygen ρ ∧ ps = making (G := G) ρ (ps.getD 3 []) := by
  unfold shape at h
  split at h
  swap; · cases h
  next version kind K c listed nb more =>
  obtain rfl : kind = 1 := by simpa using k
  dsimp only at h
  rw [if_neg (show ¬ (1 : Fin 256).val = 3 by decide)] at h
  split at h
  swap; · cases h
  next u =>
  split at h
  · split at h
    swap; · cases h
    next v =>
    cases h
    obtain ⟨rfl, rfl, e, rfl⟩ := v
    rw [e] at u
    exact ⟨rfl, by rw [u.1, making, ← u.2]; rfl⟩
  all_goals first | cases h | (exfalso; simp_all)
theorem shape_making (ρ : ℕ) (cx : Bytes) : shape (G := G) (making (G := G) ρ cx) ρ ρ = some (.keygen ρ, []) := by
  have es : (G.members ρ).filter (fun i => (counted (((G.members ρ).sort (· ≤ ·)).map G.point)).tail.contains (.ofNat 256 (G.point i))) = G.members ρ := by
    refine filter_true_of_mem fun i m => ?_
    simp only [MoulinMajority.counted, le_one', List.singleton_append, List.tail_cons, List.contains_iff_mem, List.mem_flatMap, List.mem_map, mem_sort, List.mem_singleton]
    exact ⟨_, ⟨i, m, rfl⟩, rfl⟩
  simp only [making, shape, es]
  rw [if_pos ⟨trivial, (if_neg (by decide)).symm⟩]; rfl
theorem made_brief {task : Bytes} {ps} (hl : task.length < 2 ^ 60) (h : decodeParts task = some ps) : Brief ps ∧ Brief [encode ps] := by
  have e := Byte.decode_sound _ _ h
  have l : ∀ qs : List Bytes, qs.length ≤ (encode qs).length ∧ ∀ q ∈ qs, q.length ≤ (encode qs).length := fun qs => by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have : 1 + q.length + (encode qs).length ≤ (encode (q :: qs)).length := by
        simp only [encode_form, List.flatMap_cons, List.length_append, List.length_cons]; omega
      exact ⟨by rw [List.length_cons]; omega, List.forall_mem_cons.2 ⟨by omega, fun x m => by have := ih.2 x m; omega⟩⟩
  have := l ps
  rw [e] at this
  exact ⟨⟨by omega, fun q m => by have := this.2 q m; omega⟩, by simp, by simp only [List.mem_singleton, forall_eq, e]; omega⟩
namespace Machine
variable {M : Machine G} {b b' : Wallet G} {d : Bench G} {d' : Desk G} {p : ℕ} {task : Bytes} {period : Fin (2 ^ 64)} {u : Dig}
theorem mirrors_grown {At Mv} (la : Lasts At) (lm : Lasts Mv) (g : Grows b b') (h : M.Mirrors b At Mv d d') : M.Mirrors b' At Mv d d' := by
  have W (κ) := (wishes G M b).2.2.2.1 b' κ g
  refine ⟨h.armed, h.shares.imp fun x y s => ?_, fun q => ?_⟩
  · obtain ⟨o, -, un⟩ := W _ s.owns
    exact ⟨s.key, s.named, s.points, o, un _ _ ▸ s.good, s.inside, un _ _ ▸ s.share⟩
  · have := h.procs q
    generalize d.procs q = x at this; generalize d'.procs q = y at this
    cases this with
    | none => exact .none
    | @some s a v =>
      refine .some ?_
      cases s with
      | making x st rid age => exact ⟨v.1, v.2.1, v.2.2.1, la _ _ _ _ _ g v.2.2.2⟩
      | moving x t st rid age => exact ⟨v.1, v.2.1, v.2.2.1, lm _ _ _ _ _ g v.2.2.2⟩
      | «using» z kept =>
        refine v.imp id fun ⟨S, key, K, nm, t, o, pl, r⟩ => ?_
        obtain ⟨o', -, un⟩ := W _ o
        exact ⟨S, key, K, nm, t, o', pl, un _ _ ▸ r⟩
theorem order_make (hl : task.length < 2 ^ 60) (n1 : part task 1 = [1]) : M.order d' (.open p task period u none) =
    if task = encode (making (G := G) M.home (part task 3)) ∧ Set.InjOn M.pk (G.members M.home) then
      .start p (.keygen M.home) (period + 2 ^ 64, u) (making (G := G) M.home (part task 3)) else .copy p p := by
  rcases a : decodeParts task with _ | ps
  · rw [Moulin.part, a] at n1; cases n1
  have pt (n) : part task n = ps.getD n [] := by rw [Moulin.part, a]; rfl
  have k : ((ps.getD 1 []).headD 0).val = 1 := by rw [← pt, n1]; rfl
  have br := made_brief hl a
  simp only [order, Making.order, a, Option.getD_some, k, if_true, ne_eq, show ¬ (1 = 3) by decide, not_false_eq_true, Option.isSome_none, Bool.toNat_false, Nat.mul_zero,
    Nat.add_zero, Nat.mul_one, startOn, union_idempotent, Bool.false_eq_true, false_imp_iff, br.1, br.2, and_true]
  by_cases inj : Set.InjOn M.pk (G.members M.home)
  swap; · rw [if_neg inj, if_neg fun v => inj v.2]; rfl
  rw [if_pos inj]
  rcases e : shape (G := G) ps M.home M.home with _ | ⟨t, nm⟩
  · rw [if_neg fun v => ?_]; · rfl
    have dc : decodeParts task = some (making (G := G) M.home (part task 3)) := by
      conv_lhs => rw [v.1]
      exact Byte.decode_encode _ (v.1 ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [Option.some.inj (a.symm.trans dc), shape_making] at e; cases e
  obtain ⟨rfl, ep⟩ := shape_made e (pt 1 ▸ n1)
  rw [pt 3, ← ep, if_pos ⟨(Byte.decode_sound _ _ a).symm, inj⟩]; rfl
/-- The ciphertext to j on the draw s, and its secret. -/
def sentTo (M : Machine G) (s : Source) (j : Party G) : Ct × Sealed.OnBytes.Moves.Short :=
  encaps M.X.K (M.pk j) (M.more [] (.coins (Move.secretOf M s) ⟨.keygen M.home, making (G := G) M.home (M.cx M.home)⟩ M.i j))
theorem runs_sends (s : Source) : ∀ (l : List (Party G)) (b : Wallet G), b.pk = M.pk →
    M.runs b (l.mapM fun j => wish (.send s ⟨.keygen M.home, making (G := G) M.home (M.cx M.home)⟩ j)) =
    (l.map fun j => (M.sentTo s j).1, { b with made := b.made ++ l.map fun j => ((j, (M.sentTo s j).1), (M.sentTo s j).2) })
  | [], b, _ => by simp only [List.map_nil, List.append_nil]; rfl
  | j :: l, b, h => by
    have e : M.runs b (wish (.send s ⟨.keygen M.home, making (G := G) M.home (M.cx M.home)⟩ j)) =
        ((M.sentTo s j).1, { b with made := b.made ++ [((j, (M.sentTo s j).1), (M.sentTo s j).2)] }) := by
      rw [(further G M b).2.2.2.1, h]; rfl
    rw [List.mapM_cons, runs_bind, e, runs_bind, runs_sends s l _ (by exact h)]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]; rfl
theorem runs_make (hS : Suits M.T G M.X.K) (kp : M.Keeps b) (s : Source) (y : Bytes) : let t : MoulinMajority.Task G := .keygen M.home; let l := (mates M.i t).sort (· ≤ ·)
    M.runs b (d'.step M.i (wire G) (.inr (.start p t s (making (G := G) M.home y)))) =
    if d'.procs p = none ∧ t.Ok ∧ y = M.cx M.home then let n := (M.under b bare' [] []).asks (.nonce s); let c := l.map fun j => (M.sentTo s j).1
      (({ word := .nonce n, cts := c }, { d' with procs := update d'.procs p (some ⟨{ t := t, source := s, nonce := n, parts := making (G := G) M.home y }, bare', 0,
        fun j => ((l.zip c).lookup j).getD 0⟩) }), { b with made := b.made ++ l.map fun j => ((j, (M.sentTo s j).1), (M.sentTo s j).2) })
    else (({}, d'), b) := by
  intro t l
  have e : d'.holds M.i (wire G) t (making (G := G) M.home y) = some (0, bare') := by
    unfold Desk.holds; rw [show (wire G).shape (making (G := G) M.home y) t.committee (target t) = _ from shape_making M.home y]; exact if_pos rfl
  have ev : M.i ∈ everyone t := mem_union_left _ M.at_home
  have ne : (G.members M.home).Nonempty := ⟨_, M.at_home⟩
  simp only [Desk.step, e, ev, and_true]
  by_cases c : d'.procs p = none ∧ t.Ok
  swap; · rw [if_neg c, if_neg fun v => c ⟨v.1, v.2.1⟩]; rfl
  rw [if_pos c, runs_bind, (wishes G M b).1 _ _ (admits_plain ..).1 (admits_plain ..).2, eval_admits further hS b t _ _ ne ne]
  by_cases z : y = M.cx M.home
  swap
  · rw [decide_eq_false fun v => z v.1]
    exact Eq.trans rfl (if_neg fun v => z v.2.2).symm
  subst z
  have n : M.runs b (wish (.old bare' (.nonce s))) = ((M.under b bare' [] []).asks (.nonce s), b) :=
    ((wishes G M b).1 _ (wish (.old bare' (.nonce s))) (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩).trans (Prod.ext (asks_old hS rfl (.nonce s) rfl) rfl)
  rw [decide_eq_true ⟨rfl, (if_neg nofun).mpr (show ([1] : Bytes) ≠ [3] by decide)⟩]
  refine Eq.trans ?_ (if_pos ⟨c.1, c.2, rfl⟩).symm
  dsimp only
  rw [if_neg (by simp), runs_bind, n, runs_bind, placed_key (t := t) rfl, show bare t = t from rfl, runs_sends s _ b kp.2, if_pos (show M.i ∈ t.parties from M.at_home)]; rfl
theorem coins_eq (hS : Suits M.T G M.X.K) (hl : (encode (making (G := G) M.home (M.cx M.home))).length < 2 ^ 60) {j} (hj : j ∈ G.members M.home) (sv : Dig) : M.more [] (.coins sv ⟨.keygen M.home, making (G := G) M.home (M.cx M.home)⟩ M.i j) =
    Moulin.ShutKey.coins M.X (.keygen M.home) (making (G := G) M.home (M.cx M.home)) (List.ofFn sv) (keyIn (M.T.bytes M.pk M.home)) M.i j := by
  have ne : (G.members M.home).Nonempty := ⟨_, M.at_home⟩
  have br := made_brief hl (Byte.decode_encode _ (hl.trans (Nat.pow_lt_pow_right (by decide) (by decide))))
  have new : (MoulinMajority.Task.keygen M.home : MoulinMajority.Task G).receivers = ∅ := rfl
  rw [made_of (x := .coins sv ⟨.keygen M.home, making (G := G) M.home (M.cx M.home)⟩ M.i j) (if_pos ⟨⟨br.1, br.2, congrArg (Option.map _) (shape_making ..), ne, ne, rfl, nofun⟩,
    mem_union_left _ M.at_home, mem_union_left _ hj, by simp, by simp [pk, hS.sized.key]⟩), Moulin.ShutKey.coins, number_plain new, number_plain new, ← Fixed.ofFn_first, key_in hS hj]
  funext k
  simp only [Rust.fix]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl
theorem greeted_eq (ρ : ℕ) (i : Party G) : greeted (.keygen ρ : MoulinMajority.Task G) i = (mates i (.keygen ρ)).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((Finset.pairwise_sort ..).sublist List.erase_sublist) (Finset.pairwise_sort ..) ?_
  refine (List.perm_ext_iff_of_nodup ((sort_nodup ..).erase _) (sort_nodup ..)).2 fun j => ?_
  show j ∈ ((G.members ρ).sort (· ≤ ·)).erase i ↔ j ∈ ((G.members ρ).erase i).sort (· ≤ ·)
  rw [(sort_nodup ..).mem_erase_iff, mem_sort, mem_sort, mem_erase]
variable {Beside : Wallet G → Held G → Here G → Place G → Prop}
theorem making_opens (hS : Suits M.T G M.X.K) (I : Moulin.ShutKey.InnerClaim G M.X) (B : M.Besides Beside) {Mv} (lm : Lasts Mv) : M.Opens (M.MakingAt Beside) Mv 1 := by
  intro b d d' p task period u joins sh kd kp mi
  have hl : task.length < 2 ^ 60 := sh.1
  obtain ⟨rfl, n1⟩ : joins = none ∧ part task 1 = [1] := by
    unfold kindOf at kd
    split_ifs at kd with c₁ c₂
    · cases kd
    · exact ⟨Option.not_isSome_iff_eq_none.1 fun v => c₁ (.inl v), c₂⟩
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  dsimp only
  rw [order_make hl n1]
  have no (h : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none = some ({}, d))
      (c : task = encode (making (G := G) M.home (M.cx M.home)) → Set.InjOn M.pk (G.members M.home) → d.procs p ≠ none) :
      let z := M.runs b (d'.step M.i (wire G) (.inr (if task = encode (making (G := G) M.home (part task 3)) ∧ Set.InjOn M.pk (G.members M.home) then
        .start p (.keygen M.home) (period + 2 ^ 64, u) (making (G := G) M.home (part task 3)) else .copy p p)))
      ∃ w, opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 (M.MakingAt Beside) Mv w.2 z.1.2 := by
    split_ifs with s
    · rw [runs_make hS kp, if_neg fun v : _ ∧ _ ∧ part task 3 = M.cx M.home => c (v.2.2 ▸ s.1) s.2 (fr.1 v.1)]; exact ⟨_, h, rfl, mi⟩
    · rw [Desk.step, update_eq_self, ite_self]; exact ⟨_, h, rfl, mi⟩
  by_cases c₀ : d.procs p ≠ none
  · exact no (by simp only [opens, if_pos c₀]) fun _ _ => c₀
  have hi : M.i ∈ G.members M.home := M.at_home
  have ep : d.procs p = none := not_not.1 c₀
  have rd {β : Type} (refused : Option β) (f) := reading_cases hS M.home refused f
  by_cases inj : Set.InjOn M.pk (G.members M.home)
  swap
  · refine no ?_ fun _ s => (inj s).elim
    simp only [opens, if_neg c₀]
    exact ((rd _ _).resolve_left fun ⟨_, _, v, _⟩ => inj v).2
  obtain ⟨c, hc, er⟩ : ∃ c, CommitteeIs (G := G) c M.home (M.T.bytes M.pk M.home) ∧ ∀ {β : Type} (refused : Option β) f, reading M.T M.pk M.home refused f = f c := by
    obtain ⟨c, hc, -, e⟩ := (rd (β := committee.Committee) none some).resolve_right fun v => v.1 ⟨⟨_, hi⟩, inj⟩
    refine ⟨c, hc, fun refused f => ?_⟩
    obtain ⟨c', -, -, e'⟩ := (rd refused f).resolve_right fun v => v.1 ⟨⟨_, hi⟩, inj⟩
    by_cases v : ∃ x, committee.Committee.read (slice (M.T.bytes M.pk M.home)) = .ok x
    · obtain ⟨x, hx⟩ := v
      rw [reading, after_ok hx] at e ⊢
      cases x with
      | none => dsimp only at e; split at e <;> cases e
      | some x => cases e; rfl
    · rw [reading, after, dif_neg v] at e; cases e
  let F := M.under b bare' [] []
  have C := claims hS (F.reading [.ofNat 256 1, 0] (fun _ => []) (fun _ _ => []) []) M.i 0 M.hedge
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (C.layer.source (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
  rw [show MoulinSealed.digest (arr 64#usize u) = u from fixed_arr 64#usize _, show MoulinSealed.digest (arr 64#usize M.hedge) = M.hedge from fixed_arr 64#usize _] at hx
  have hb := slice_bytes hl hS.wide
  have own : MoulinSealed.Own c := by have := (MoulinSealed.own_eq _).symm.trans hc.own; simpa using Result.ok_injective this
  obtain ⟨tk, etk, htk⟩ := spec_imp_exists (Moulin.keygen_spec M.X hS.wide hS.laid hc)
  obtain ⟨c', ec', h1, h2⟩ := spec_imp_exists (C.layer.marks tk (by
    have := congrArg List.length htk.bytes; have := htk.count.2; simp only [owned, List.length_map] at *; omega))
  have ps : taskParts M.X (M.T.bytes M.pk M.home) [] [] (.keygen M.home : MoulinMajority.Task G) ++ [text "sealed"] = making (G := G) M.home (M.cx M.home) := by
    rw [M.cx_at M.i]; simp only [taskParts, Task.attempts, le_one']; rfl
  rw [htk.bytes, ps] at h2
  have hc' : TaskIs { c' with sealed := false } (.keygen M.home : MoulinMajority.Task G) (making (G := G) M.home (M.cx M.home)) := by
    rw [h1]
    refine ⟨htk.group, htk.attempts, htk.extra, htk.audits, htk.params, htk.row, h2, by simp [making], fun q m => ?_, rfl⟩
    rcases List.mem_append.1 (ps ▸ m) with m | m
    · exact htk.short q m
    · rw [List.mem_singleton.1 m]; decide
  obtain ⟨w, ew, bw⟩ := spec_imp_exists (Moulin.task_write hc')
  have K := (C.starts.key c (arr _ (M.seeds M.i)) (slice task) x (period, u) tk c' w).2 own etk ec' ew
  have code {r} (q : sealed.party.KeyGen.start (X := M.X.ext) c (arr _ (M.seeds M.i)) (slice task) x = .ok r) :
      opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none = match r with
      | .Ok (s, m) => if (decodeParts task).bind (shape (G := G) · M.home M.home) = some (.keygen M.home, []) ∧ m.val.length = 64 + 1568 * #(mates M.i (.keygen M.home)) then
          some (greets m, { d with procs := update d.procs p (some (.making s false none 0)) }) else none
      | .Err _ => some ({}, d) := by
    simp only [opens, if_neg c₀]; rw [er, after_ok ex, if_pos n1, after_ok q]; rcases r with ⟨_, _⟩ | _ <;> rfl
  by_cases same : w.val = (slice task).val
  swap
  · obtain ⟨r, q, rfl⟩ := spec_imp_exists (K.1 same)
    exact no (code q) fun e _ _ => same (bytes_injective (by rw [bw, hb, e]))
  have et : task = encode (making (G := G) M.home (M.cx M.home)) := by rw [← bw, same, hb]
  let s : Source := (period + 2 ^ 64, u)
  have dr : MoulinSealed.drawnBytes (F.reading [.ofNat 256 1, 0] (fun _ => []) (fun _ _ => []) []) M.i 0 M.hedge (period, u) =
      List.ofFn (F.asks (.nonce s)) ++ List.ofFn (F.secret s) := Fixed.read_drawn (F := F) (k := 1) hi period.2 (by decide)
  have big := usize_big
  let drawn : Octets := .from (unbytes (List.ofFn (F.asks (.nonce s)) ++ List.ofFn (F.secret s))) (by rw [unbytes_length]; simp; omega)
  have ed : bytes drawn.val = List.ofFn (F.asks (.nonce s)) ++ List.ofFn (F.secret s) := by rw [alloc.vec.Vec.from_val, bytes_unbytes]
  have fx : Rust.fixed 64 (arr 64#usize (M.seeds M.i)).val = M.seeds M.i := fixed_arr 64#usize _
  have ok : Moulin.ownKey M.X (arr _ (M.seeds M.i)) = M.pk M.i := by rw [Moulin.ownKey, fx]; rfl
  have gs (j) (m : j ∈ greeted (.keygen M.home : MoulinMajority.Task G) M.i) : j ∈ G.members M.home := (mem_sort _).1 (List.mem_of_mem_erase m)
  obtain ⟨q, eq, cq⟩ := spec_imp_exists ((I.start c _ _ (arr _ (M.seeds M.i)) tk c' drawn.deref _ _ hc etk (by rw [h1]) (h2.trans ps.symm) ed (by simp) (by simp)).2 M.i hi
    ((key_in hS hi).trans ok.symm))
  obtain ⟨ch, g, m, rfl, nw⟩ := (if_pos fun j m => by rw [key_in hS (gs j m)]; exact hS.valid _).mp cq
  obtain ⟨⟨z, y⟩, ez, ey, n⟩ := spec_imp_exists nw
  obtain ⟨r, q, v, rfl, ev', wt, sec⟩ := spec_imp_exists (K.2 drawn _ same hS.sized hx ((key_in hS hi).trans ok.symm) (by rw [h1, htk.group.kind]; rfl) (ed.trans dr.symm) eq z y ez)
  rw [ps, fx] at n; rw [ps] at ey
  generalize eH : greeting M.X M.i (.keygen M.home : MoulinMajority.Task G) (making (G := G) M.home (M.cx M.home)) (List.ofFn (F.asks (.nonce s))) (List.ofFn (F.secret s))
    (keyIn (M.T.bytes M.pk M.home)) (fun _ => []) = H at n ey
  have sv : F.secret s = Move.secretOf M s := secret_spot hS _ _ _ s
  have st (j) (m : j ∈ greeted (.keygen M.home : MoulinMajority.Task G) M.i) : (H.sent j).1.length = 1568 ∧ M.sentTo s j = (block 1568 (H.sent j).1 0, (H.sent j).2) := by
    have : H.sent j = M.X.K.enc (M.pk j) (M.more [] (.coins (Move.secretOf M s) ⟨.keygen M.home, making (G := G) M.home (M.cx M.home)⟩ M.i j)) := by
      rw [← eH, coins_eq hS (et ▸ hl) (gs j m), ← sv, ← key_in hS (gs j m)]; exact if_pos m
    rw [this]
    exact ⟨hS.sized.made _ _ (hS.valid _), Prod.ext (funext fun k => by simp [sentTo, encaps, RealKem.asCt, Sealed.OnBytes.block]) rfl⟩
  have dc : decodeParts task = some (making (G := G) M.home (M.cx M.home)) := by
    rw [et]; exact Byte.decode_encode _ (et ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have p3 : part task 3 = M.cx M.home := by rw [Moulin.part, dc]; rfl
  rw [code q, p3, if_pos ⟨et, inj⟩, runs_make hS kp, if_pos ⟨fr.2 ep, htk.group.sound.task, rfl⟩]
  dsimp only at ey ⊢
  have ly : y.val.length = 64 + 1568 * #(mates M.i (.keygen M.home)) := by
    rw [← Rust.bytes_length, ey, List.length_append, List.length_ofFn, List.length_flatMap, List.map_congr_left fun j m => (st j m).1, List.map_const', List.sum_replicate,
      smul_eq_mul, greeted_eq, length_sort, Nat.mul_comm]
  rw [dc, Option.bind_some, if_pos ⟨shape_making .., ly⟩, ← greeted_eq]
  refine ⟨_, rfl, ?_, mi.armed, (mirrors_grown (lasts B) lm (by exact ⟨rfl, List.prefix_append .., List.prefix_rfl⟩) mi).shares, fun p' => ?_⟩
  · have l64 : (List.ofFn (F.asks (.nonce s))).length = 64 := List.length_ofFn
    rw [greets, ey, List.drop_left' l64, List.length_append, l64, Nat.add_sub_cancel_left, blocks_of _ (by decide) _ fun j m => (st j m).1]
    have hd (z : Dig) (l : Bytes) : block 64 (List.ofFn z ++ l) 0 = z := funext fun k => by
      simp only [Sealed.OnBytes.block, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [hd, List.map_congr_left fun j m => show block 1568 (H.sent j).1 0 = (M.sentTo s j).1 by rw [(st j m).2]]
  by_cases e : p' = p
  swap; · simp only [update_of_ne e]; exact (mirrors_grown (lasts B) lm (by exact ⟨rfl, List.prefix_append .., List.prefix_rfl⟩) mi).procs p'
  subst e
  simp only [update_self]
  refine .some ⟨rfl, rfl, rfl, H, _, ev' ▸ n, eH ▸ B.first _ period u _ hi hc.2.1 fun j m => ?_, rfl, wt, fun _ => sec.trans (by rw [ed]; exact List.drop_left' List.length_ofFn)⟩
  have m' : j ∈ greeted (.keygen M.home : MoulinMajority.Task G) M.i := by rw [greeted_eq]; exact (mem_sort _).2 m
  have lk : (((greeted (.keygen M.home : MoulinMajority.Task G) M.i).zip ((greeted (.keygen M.home : MoulinMajority.Task G) M.i).map fun j => (M.sentTo s j).1)).lookup j).getD 0 = (M.sentTo s j).1 := by
    rw [zip_map, lookup_self _ m']; rfl
  rw [lk]
  subst eH
  show List.ofFn (M.sentTo s j).1 = _ ∧ ((j, (M.sentTo s j).1), _) ∈ _
  rw [(st j m').2]
  exact ⟨ofFn_block (st j m').1, List.mem_append_right _ (List.mem_map.2 ⟨j, m', by rw [(st j m').2]; rfl⟩)⟩
end Machine
/-- Key generation, from the claims on the inner session and on replies. -/
theorem makingPart (I : Moulin.ShutKey.Inner) (R : RepliesPart) : MakingPart := fun G M hS =>
  let ⟨_, B⟩ := R G M hS; have I := I G M.X hS.laid hS.sized hS.wide
  ⟨_, Machine.lasts B, fun _ lm => ⟨Machine.making_opens hS I B lm, Machine.making_feeds I B hS, nofun⟩⟩
theorem making_of (R : RepliesPart) : MakingPart := makingPart Moulin.ShutKey.inner_holds R
end Refine.MoulinSealedBound.Moves
