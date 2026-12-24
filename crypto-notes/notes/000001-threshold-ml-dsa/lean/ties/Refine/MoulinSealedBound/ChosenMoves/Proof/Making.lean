import Refine.MoulinSealedBound.ChosenMoves.Proof.MakingTurn
import Refine.MoulinSealedBound.ChosenMoves.Proof.RepliesFirst
import Refine.MoulinSealedBound.Keys.Inner.Claim
/-! # Key generation: the first call, and the whole claim -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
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
    exact ⟨s.key, s.named, s.points, o, s.listed, un _ _ _ ▸ s.good, s.inside, un _ _ _ ▸ s.share⟩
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
        refine v.imp id fun ⟨S, key, K, nm, y, t, o, pl, hy, r⟩ => ?_
        obtain ⟨o', -, un⟩ := W _ o
        exact ⟨S, key, K, nm, y, t, o', pl, hy, un _ _ _ ▸ r⟩
variable {l : Making.Kept} {y : Bytes}
theorem takes_iff (hS : M.Ok) : Takes M.pk M.X.K M.i (.keygen M.home) (y, y) ↔ M.Listed y M.home ∧ ∀ j ∈ (G.members M.home).erase M.i, M.X.K.key (Making.keyAt y j) := by
  rw [listed_iff hS.laid]
  simp only [Making.Takes, ite_self, listing_key (t := (.keygen M.home : MoulinMajority.Task G)) rfl]
  exact ⟨fun ⟨a, _, c, e⟩ => ⟨⟨a, c.mono (by simp [target, Task.committee])⟩, e⟩, fun ⟨⟨a, c⟩, e⟩ => ⟨a, a, c.mono (by simp [target, Task.committee]), e⟩⟩
theorem order_make (hl : task.length < 2 ^ 60) (n1 : part task 1 = [1]) (y') : M.order l (.open p task period u none y y') =
    if task = encode (making (G := G) M.home (M.cx y)) ∧ Takes M.pk M.X.K M.i (.keygen M.home) (y, y) then
      .start p (.keygen M.home) (period + 2 ^ 64, u) (making (G := G) M.home (M.cx y)) (y, y) else .copy p p := by
  rcases a : decodeParts task with _ | ps
  · rw [Moulin.part, a] at n1; cases n1
  have pt (n) : part task n = ps.getD n [] := by rw [Moulin.part, a]; rfl
  have k : ((ps.getD 1 []).headD 0).val = 1 := by rw [← pt, n1]; rfl
  have br := made_brief hl a
  have dc (v : task = encode (making (G := G) M.home (M.cx y))) : ps = making (G := G) M.home (M.cx y) := by
    have : decodeParts task = some (making (G := G) M.home (M.cx y)) := by
      conv_lhs => rw [v]
      exact Byte.decode_encode _ (v ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
    exact Option.some.inj (a.symm.trans this)
  obtain ⟨key, e₀⟩ : ∃ key, Making.order M.pk M.X.K M.i l (.open p task period u none y y') = startOn M.pk M.X.K M.i p ps (period + 2 ^ 64, u) key false M.home M.home (y, y) :=
    ⟨_, by simp only [Making.order, a, Option.getD_some, k, if_true, ne_eq, show ¬ (1 = 3) by decide, not_false_eq_true, Option.isSome_none, Bool.toNat_false, Nat.mul_zero,
      Nat.add_zero, Nat.mul_one, true_or, if_false]; rfl⟩
  rw [order, e₀, startOn, Hop.eval_bind, Hop.eval_bind]
  dsimp only
  by_cases c : ps.getD 3 [] = M.cx y
  swap; · rw [if_neg fun v => c v.1, if_neg fun v => c (by rw [dc v.1]; rfl)]; rfl
  rw [if_pos ⟨c, nofun, br⟩]
  rcases e : shape (G := G) ps M.home M.home with _ | ⟨t, nm⟩
  · refine Eq.trans rfl (if_neg fun v => ?_).symm
    rw [dc v.1, shape_making] at e; cases e
  obtain ⟨rfl, ep⟩ := shape_made e (pt 1 ▸ n1)
  rw [c] at ep
  rw [← ep]
  by_cases k : Takes M.pk M.X.K M.i (.keygen M.home) (y, y)
  · exact (if_pos ⟨trivial, k⟩).trans (if_pos ⟨(Byte.decode_sound _ _ a).symm, k⟩).symm
  · exact (if_neg fun v => k v.2).trans (if_neg fun v => k v.2).symm
/-- The coins for j on the draw s under the first bytes o, the answer to the call of send, and what the wallet gains. -/
def coinsTo (M : Machine G) (o : Tops) (s : Source) (y : Bytes) (j : Party G) : Sealed.OnBytes.ChosenMoves.Short :=
  M.more o (.coins (Move.secretOf M s) ⟨.keygen M.home, making (G := G) M.home (M.cx y), M.W.keyIn y j⟩ M.i j)
def sentTo (M : Machine G) (o : Tops) (s : Source) (y : Bytes) (j : Party G) : Ct :=
  if j ∈ G.corrupt then pad (M.coinsTo o s y j) else (encaps M.X.K (M.pk j) (M.coinsTo o s y j)).1
def gained (M : Machine G) (o : Tops) (s : Source) (y : Bytes) (j : Party G) : List ((Party G × Ct) × Sealed.OnBytes.ChosenMoves.Short) :=
  if j ∈ G.corrupt then [] else [((j, M.sentTo o s y j), (encaps M.X.K (M.pk j) (M.coinsTo o s y j)).2)]
theorem runs_sends (s : Source) (y) : ∀ (l : List (Party G)) (b : Wallet G), b.pk = M.pk →
    M.runs b (l.mapM fun j => wish (.send s ⟨.keygen M.home, making (G := G) M.home (M.cx y), M.W.keyIn y j⟩ j)) =
    (l.map (M.sentTo b.tops s y), { b with made := b.made ++ l.flatMap (M.gained b.tops s y) })
  | [], b, _ => by simp only [List.map_nil, List.flatMap_nil, List.append_nil]; rfl
  | j :: l, b, h => by
    have e : M.runs b (wish (.send s ⟨.keygen M.home, making (G := G) M.home (M.cx y), M.W.keyIn y j⟩ j)) =
        (M.sentTo b.tops s y j, { b with made := b.made ++ M.gained b.tops s y j }) := by
      rw [(further G M b).2.2.2.1, gained, sentTo]; dsimp only; split
      · rw [List.append_nil]; rfl
      · rw [h]; rfl
    rw [List.mapM_cons, runs_bind, e, runs_bind, runs_sends s y l _ (by exact h)]
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc]; rfl
theorem runs_make (hS : M.Ok) (kp : M.Keeps b) (s : Source) (hy : M.Listed y M.home) :
    let t : MoulinMajority.Task G := .keygen M.home; let l := (mates M.i t).sort (· ≤ ·); let ps := making (G := G) M.home (M.cx y); let b₁ := M.learnt b y y M.home M.home
    M.runs b (d'.step M.i M.W (.inr (.start p t s ps (y, y)))) =
    if d'.procs p = none ∧ t.Ok then let n := (M.under b y bare' [] []).asks (.nonce s); let c := l.map (M.sentTo b₁.tops s y)
      (({ word := .nonce n, cts := (l.zip c).map fun x => (M.W.sealed y x.1 x.2).1 }, { d' with procs := update d'.procs p (some ⟨{ t := t, source := s, nonce := n, parts := ps }, bare', 0,
        fun j => ((l.zip c).lookup j).getD 0, (y, y)⟩) }), { b₁ with made := b.made ++ l.flatMap (M.gained b₁.tops s y) })
    else (({}, d'), b) := by
  intro t l ps b₁
  have e : d'.holds M.i M.W t ps = some (0, bare') := by
    unfold Desk.holds; rw [show M.W.shape ps t.committee (target t) = _ from shape_making M.home (M.cx y)]; exact if_pos rfl
  have ev : M.i ∈ everyone t := mem_union_left _ M.at_home
  simp only [Desk.step, e, ev, and_true]
  by_cases c : d'.procs p = none ∧ t.Ok
  swap; · rw [if_neg c, if_neg c]; rfl
  rw [if_pos c, if_pos c, runs_bind, runs_admits b t y y ps (hy.lists hS.laid) (hy.lists hS.laid)]
  have n : M.runs b₁ (wish (.old bare' (.nonce s))) = ((M.under b y bare' [] []).asks (.nonce s), b₁) :=
    ((wishes G M b₁).1 _ (wish (.old bare' (.nonce s))) (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩).trans (Prod.ext (asks_old (nm := []) (l := []) hS hy rfl (.nonce s) rfl) rfl)
  rw [decide_eq_true ⟨rfl, (if_neg nofun).mpr (show ([1] : Bytes) ≠ [3] by decide)⟩]
  dsimp only
  rw [if_neg (by simp), runs_bind, show M.learnt b y y t.committee (target t) = b₁ from rfl, n, runs_bind, placed_key (t := t) rfl, show bare t = t from rfl,
    show listing t (y, y) = fun _ => y from funext (listing_key (t := t) rfl (y, y)), runs_sends s y _ b₁ kp.2,
    if_pos (show M.i ∈ t.parties from M.at_home)]; rfl
theorem coins_eq (hS : M.Ok) (hy : M.Listed y M.home) (kn : M.Knows b y M.home) (hl : (encode (making (G := G) M.home (M.cx y))).length < 2 ^ 60) {j} (hj : j ∈ G.members M.home) (sv : Dig) :
    M.more b.tops (.coins sv ⟨.keygen M.home, making (G := G) M.home (M.cx y), M.W.keyIn y j⟩ M.i j) =
    Moulin.ShutKey.coins M.X (.keygen M.home) (making (G := G) M.home (M.cx y)) (List.ofFn sv) (keyIn y) M.i j := by
  have br := made_brief hl (Byte.decode_encode _ (hl.trans (Nat.pow_lt_pow_right (by decide) (by decide))))
  have new : (MoulinMajority.Task.keygen M.home : MoulinMajority.Task G).receivers = ∅ := rfl
  have kl : (M.W.keyIn y j).length = 1568 := key_length hS.laid hy.formed.2.1 hj
  rw [made_of (x := .coins sv ⟨.keygen M.home, making (G := G) M.home (M.cx y), M.W.keyIn y j⟩ M.i j) (if_pos ⟨⟨br.1, br.2, congrArg (Option.map _) (shape_making ..), kn.tells hy.manned, nofun⟩,
    mem_union_left _ M.at_home, mem_union_left _ hj, by simp, by simp [kl]⟩), Moulin.ShutKey.coins, number_plain new, number_plain new, ← Fixed.ofFn_first]
  funext k
  simp only [Rust.fix]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl
theorem head_pad (m : Sealed.OnBytes.ChosenMoves.Short) : head (pad m) = m := funext fun n => dif_pos n.2
theorem greeted_eq (ρ : ℕ) (i : Party G) : greeted (.keygen ρ : MoulinMajority.Task G) i = (mates i (.keygen ρ)).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((Finset.pairwise_sort ..).sublist List.erase_sublist) (Finset.pairwise_sort ..) ?_
  refine (List.perm_ext_iff_of_nodup ((sort_nodup ..).erase _) (sort_nodup ..)).2 fun j => ?_
  show j ∈ ((G.members ρ).sort (· ≤ ·)).erase i ↔ j ∈ ((G.members ρ).erase i).sort (· ≤ ·)
  rw [(sort_nodup ..).mem_erase_iff, mem_sort, mem_sort, mem_erase]
variable {Beside : Wallet G → Held G → Here G → Place G → Prop}
theorem making_opens (hS : M.Ok) (I : Moulin.ShutKey.InnerClaim G M.X) (B : M.Besides Beside) {Mv} (lm : Lasts Mv) : M.Opens (M.MakingAt Beside) Mv 1 := by
  intro b d d' p task period u joins z z' sh kd kp mi
  have hz : z.length < 2 ^ 60 := sh.2.2.1
  have hl : task.length < 2 ^ 60 := sh.1
  obtain ⟨rfl, n1⟩ : joins = none ∧ part task 1 = [1] := by
    unfold kindOf at kd
    split_ifs at kd with c₁ c₂
    · cases kd
    · exact ⟨Option.not_isSome_iff_eq_none.1 fun v => c₁ (.inl v), c₂⟩
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  dsimp only
  rw [order_make hl n1]
  have no (h : opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none z z' = some ({}, d))
      (c : task = encode (making (G := G) M.home (M.cx z)) → Takes M.pk M.X.K M.i (.keygen M.home) (z, z) → d.procs p ≠ none) :
      let v := M.runs b (d'.step M.i M.W (.inr (if task = encode (making (G := G) M.home (M.cx z)) ∧ Takes M.pk M.X.K M.i (.keygen M.home) (z, z) then
        .start p (.keygen M.home) (period + 2 ^ 64, u) (making (G := G) M.home (M.cx z)) (z, z) else .copy p p)))
      Once v.2 → ∃ w, opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none z z' = some w ∧ w.1 = v.1.1 ∧ M.Mirrors v.2 (M.MakingAt Beside) Mv w.2 v.1.2 ∧
        w.2.shares = d.shares ∧ w.1.stored = none := by
    split_ifs with s
    · rw [runs_make hS kp _ ((takes_iff hS).1 s.2).1, if_neg fun v => c s.1 s.2 (fr.1 v.1)]; exact fun _ => ⟨_, h, rfl, mi, rfl, rfl⟩
    · rw [Desk.step, update_eq_self, ite_self]; exact fun _ => ⟨_, h, rfl, mi, rfl, rfl⟩
  by_cases c₀ : d.procs p ≠ none
  · exact no (by simp only [opens, if_pos c₀]) fun _ _ => c₀
  have hi : M.i ∈ G.members M.home := M.at_home
  have ep : d.procs p = none := not_not.1 c₀
  have rd {β : Type} (refused : Option β) (f) := reading_cases hS hz M.home refused f
  let F := M.under b z bare' [] []
  have C := claims hS (F.reading [.ofNat 256 1, 0] (fun _ => []) (fun _ _ => []) []) M.i 0 M.hedge
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (C.layer.source (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
  rw [show MoulinSealed.digest (arr 64#usize u) = u from fixed_arr 64#usize _, show MoulinSealed.digest (arr 64#usize M.hedge) = M.hedge from fixed_arr 64#usize _] at hx
  by_cases ls : M.Listed z M.home
  swap
  · refine no ?_ fun _ s => (ls ((takes_iff hS).1 s).1).elim
    simp only [opens, if_neg c₀]
    rw [after_ok ex, if_pos n1]
    exact ((rd _ _).resolve_left fun ⟨_, _, v, _⟩ => ls v).2
  obtain ⟨c, hc, er⟩ : ∃ c, CommitteeIs (G := G) c M.home z ∧ ∀ {β : Type} (refused : Option β) f, reading M.pk z M.home refused f = f c := by
    obtain ⟨c, hc, -, e⟩ := (rd (β := committee.Committee) none some).resolve_right fun v => v.1 ls
    refine ⟨c, hc, fun refused f => ?_⟩
    have ap := not_not.2 (approved_of (ls.lists hS.laid))
    by_cases v : ∃ x, committee.Committee.read (slice z) = .ok x
    · obtain ⟨x, hx⟩ := v
      rw [reading, if_neg ap, after_ok hx] at e ⊢
      cases x with
      | none => dsimp only at e; split at e <;> cases e
      | some x => cases e; rfl
    · rw [reading, if_neg ap, after, dif_neg v] at e; cases e
  have hb := slice_bytes hl hS.wide
  have own : MoulinSealed.Own c := by have := (MoulinSealed.own_eq _).symm.trans hc.own; simpa using Result.ok_injective this
  obtain ⟨tk, etk, htk⟩ := spec_imp_exists (Moulin.keygen_spec M.X hS.wide hS.laid hc)
  obtain ⟨c', ec', h1, h2⟩ := spec_imp_exists (C.layer.marks tk (by
    have := congrArg List.length htk.bytes; have := htk.count.2; simp only [owned, List.length_map] at *; omega))
  have ps : taskParts M.X z [] [] (.keygen M.home : MoulinMajority.Task G) ++ [text "sealed"] = making (G := G) M.home (M.cx z) := by
    simp only [taskParts, Task.attempts, le_one']; rfl
  rw [htk.bytes, ps] at h2
  have hc' : TaskIs { c' with sealed := false } (.keygen M.home : MoulinMajority.Task G) (making (G := G) M.home (M.cx z)) := by
    rw [h1]
    refine ⟨htk.group, htk.attempts, htk.extra, htk.audits, htk.params, htk.row, h2, by simp [making], fun q m => ?_, rfl⟩
    rcases List.mem_append.1 (ps ▸ m) with m | m
    · exact htk.short q m
    · rw [List.mem_singleton.1 m]; decide
  obtain ⟨w, ew, bw⟩ := spec_imp_exists (Moulin.task_write hc')
  have K := (C.starts.key c (arr _ (M.seeds M.i)) (slice task) x (period, u) tk c' w).2 own etk ec' ew
  have code {r} (q : sealed.party.KeyGen.start (X := M.X.ext) c (arr _ (M.seeds M.i)) (slice task) x = .ok r) :
      opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none z z' = match r with
      | .Ok (s, m) => if (decodeParts task).bind (shape (G := G) · M.home M.home) = some (.keygen M.home, []) ∧ m.val.length = 64 + 1568 * #(mates M.i (.keygen M.home)) then
          some (greets m, { d with procs := update d.procs p (some (.making s false none 0)) }) else none
      | .Err _ => some ({}, d) := by
    simp only [opens, if_neg c₀]; rw [after_ok ex, if_pos n1, er, after_ok q]; rcases r with ⟨_, _⟩ | _ <;> rfl
  by_cases same : w.val = (slice task).val
  swap
  · obtain ⟨r, q, rfl⟩ := spec_imp_exists (K.1 same)
    exact no (code q) fun e _ _ => same (bytes_injective (by rw [bw, hb, e]))
  have et : task = encode (making (G := G) M.home (M.cx z)) := by rw [← bw, same, hb]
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
    ((ls.own hS).trans ok.symm))
  have K₂ := K.2 drawn q same hS.sized hx ((ls.own hS).trans ok.symm) (by rw [h1, htk.group.kind]; rfl) (ed.trans dr.symm) eq
  have gm (j) : j ∈ greeted (.keygen M.home : MoulinMajority.Task G) M.i ↔ j ∈ (G.members M.home).erase M.i := by rw [greeted_eq, mem_sort]; rfl
  by_cases vl : ∀ j ∈ greeted (.keygen M.home : MoulinMajority.Task G) M.i, M.X.K.key (keyIn z j)
  swap
  · obtain rfl := (if_neg vl).mp cq
    obtain ⟨r, q, rfl⟩ := spec_imp_exists K₂
    exact no (code q) fun _ s _ => vl fun j m => ((takes_iff hS).1 s).2 j ((gm j).1 m)
  obtain ⟨ch, g, m, rfl, nw⟩ := (if_pos vl).mp cq
  obtain ⟨⟨z₁, y⟩, ez, ey, n⟩ := spec_imp_exists nw
  obtain ⟨r, q, v, rfl, ev', wt, sec⟩ := spec_imp_exists (K₂ z₁ y ez)
  rw [ps, fx] at n; rw [ps] at ey
  generalize eH : greeting M.X M.i (.keygen M.home : MoulinMajority.Task G) (making (G := G) M.home (M.cx z)) (List.ofFn (F.asks (.nonce s))) (List.ofFn (F.secret s))
    (keyIn z) (fun _ => []) = H at n ey
  have sv : F.secret s = Move.secretOf M s := secret_spot hS ls _ _ _ s
  rw [code q, if_pos ⟨et, (takes_iff hS).2 ⟨ls, fun j m => vl j ((gm j).2 m)⟩⟩, runs_make hS kp _ ls, if_pos ⟨fr.2 ep, htk.group.sound.task⟩]
  intro one
  let b₁ := M.learnt b z z M.home M.home
  have kn : M.Knows b₁ z M.home := (knows_learnt (b := b) (y' := z) (ρ' := M.home) (by exact ⟨rfl, List.prefix_append .., List.prefix_rfl⟩) one).1
  have st (j) (m : j ∈ greeted (.keygen M.home : MoulinMajority.Task G) M.i) : (H.sent j).1.length = 1568 ∧ (M.W.sealed z j (M.sentTo b₁.tops s z j)).1 = block 1568 (H.sent j).1 0 ∧
      if j ∈ G.corrupt then (M.W.sealed z j (M.sentTo b₁.tops s z j)).2 = (H.sent j).2 else (encaps M.X.K (M.pk j) (M.coinsTo b₁.tops s z j)).2 = (H.sent j).2 := by
    have : H.sent j = M.X.K.enc (keyIn z j) (M.coinsTo b₁.tops s z j) := by
      rw [← eH, coinsTo, coins_eq hS ls kn (et ▸ hl) (gs j m), ← sv]; exact if_pos m
    have bl (w : Bytes) : RealKem.asCt w = block 1568 w 0 := funext fun k => by simp [RealKem.asCt, Sealed.OnBytes.block]
    rw [this, Wire.sealed, sentTo]
    refine ⟨hS.sized.made _ _ (vl j m), ?_⟩
    split
    · rw [head_pad]; exact ⟨bl _, rfl⟩
    · next n => rw [show keyIn z j = M.pk j from ls.keys j (mem_sdiff.2 ⟨gs j m, n⟩)]; exact ⟨bl _, rfl⟩
  have dc : decodeParts task = some (making (G := G) M.home (M.cx z)) := by
    rw [et]; exact Byte.decode_encode _ (et ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have gr (l) : Grows b { b₁ with made := b.made ++ l } := ⟨rfl, List.prefix_append .., (grows_learnt b z z M.home M.home).2.2⟩
  dsimp only at ey ⊢
  have ly : y.val.length = 64 + 1568 * #(mates M.i (.keygen M.home)) := by
    rw [← Rust.bytes_length, ey, List.length_append, List.length_ofFn, List.length_flatMap, List.map_congr_left fun j m => (st j m).1, List.map_const', List.sum_replicate,
      smul_eq_mul, greeted_eq, length_sort, Nat.mul_comm]
  rw [dc, Option.bind_some, if_pos ⟨shape_making .., ly⟩, ← greeted_eq]
  refine ⟨_, rfl, ?_, ⟨mi.armed, (mirrors_grown (lasts B) lm (gr _) mi).shares, fun p' => ?_⟩, rfl, rfl⟩
  · have l64 : (List.ofFn (F.asks (.nonce s))).length = 64 := List.length_ofFn
    rw [greets, ey, List.drop_left' l64, List.length_append, l64, Nat.add_sub_cancel_left, blocks_of _ (by decide) _ fun j m => (st j m).1]
    have hd (z : Dig) (l : Bytes) : block 64 (List.ofFn z ++ l) 0 = z := funext fun k => by
      simp only [Sealed.OnBytes.block, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [hd, zip_map, List.map_map, List.map_congr_left fun j m => (st j m).2.1.symm]; rfl
  by_cases e : p' = p
  swap; · simp only [update_of_ne e]; exact (mirrors_grown (lasts B) lm (gr _) mi).procs p'
  subst e
  simp only [update_self]
  refine .some ⟨rfl, rfl, rfl, H, _, ev' ▸ n, eH ▸ B.first _ period u _ z z ls (by exact kn) fun j m => ?_, rfl, wt, fun _ => sec.trans (by rw [ed]; exact List.drop_left' List.length_ofFn)⟩
  have m' : j ∈ greeted (.keygen M.home : MoulinMajority.Task G) M.i := by rw [greeted_eq]; exact (mem_sort _).2 m
  have lk : (((greeted (.keygen M.home : MoulinMajority.Task G) M.i).zip ((greeted (.keygen M.home : MoulinMajority.Task G) M.i).map (M.sentTo b₁.tops s z))).lookup j).getD 0 = M.sentTo b₁.tops s z j := by
    rw [zip_map, lookup_self _ m']; rfl
  rw [lk]
  obtain ⟨s₁, s₂, s₃⟩ := st j m'
  subst eH
  refine ⟨(congrArg List.ofFn s₂).trans (ofFn_block s₁), ?_⟩
  by_cases c : j ∈ G.corrupt
  · exact (if_pos c).mpr ((if_pos c).mp s₃)
  · exact (if_neg c).mpr (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, m', by
      rw [gained, if_neg c]; exact List.mem_singleton.2 (Prod.ext rfl ((if_neg c).mp s₃).symm)⟩))
end Machine
/-- Key generation, from the claims on the inner session and on replies. -/
theorem makingPart (I : Moulin.ShutKey.Inner) (R : RepliesPart) : MakingPart := fun G M hS =>
  let ⟨_, B⟩ := R G M hS; have I := I G M.X hS.laid hS.sized hS.wide
  ⟨_, Machine.lasts B, fun _ lm => ⟨Machine.making_opens hS I B lm, Machine.making_feeds I B hS, nofun⟩⟩
theorem making_of (R : RepliesPart) : MakingPart := makingPart Moulin.ShutKey.inner_holds R
end Refine.MoulinSealedBound.ChosenMoves
