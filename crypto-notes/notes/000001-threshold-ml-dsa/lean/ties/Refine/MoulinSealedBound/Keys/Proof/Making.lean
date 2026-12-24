import Refine.MoulinSealedBound.Keys.Proof.MakingTurn
import Refine.MoulinSealedBound.Keys.Proof.Using
import Refine.MoulinSealedBound.Keys.Inner.Claim
/-! # Key generation: the first call, and the whole claim -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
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
open Refine.Moulin (taskParts TaskIs greeted)
variable {G : Setup} {α : Type}

theorem shape_made {T : Site} {ps : List Bytes} {t nm} (h : T.shape (G := G) ps = some (t, nm)) (k : ps.getD 1 [] = [1]) :
    t = .keygen T.home ∧ ps = T.making (G := G) (ps.getD 3 []) := by
  unfold Site.shape at h
  split at h
  swap; · cases h
  next version kind K c listed nb more =>
  obtain rfl : kind = 1 := by simpa using k
  dsimp only at h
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
    exact ⟨rfl, by rw [u.1, Site.making, ← u.2]; rfl⟩
  all_goals first | cases h | (exfalso; simp_all)
theorem shape_making (T : Site) (cx : Bytes) : T.shape (G := G) (T.making (G := G) cx) = some (.keygen T.home, []) := by
  have es : (G.members T.home).filter (fun i => (counted (((G.members T.home).sort (· ≤ ·)).map G.point)).tail.contains (.ofNat 256 (G.point i))) = G.members T.home := by
    refine filter_true_of_mem fun i m => ?_
    simp only [MoulinMajority.counted, le_one', List.singleton_append, List.tail_cons, List.contains_iff_mem, List.mem_flatMap, List.mem_map, mem_sort, List.mem_singleton]
    exact ⟨_, ⟨i, m, rfl⟩, rfl⟩
  simp only [Site.making, Site.shape, es, and_self, if_true]; rfl
theorem blocks_of {A : Type} (f : A → Bytes) {n : ℕ} (hn : n ≠ 0) : ∀ (l : List A), (∀ j ∈ l, (f j).length = n) →
    (List.range ((l.flatMap f).length / n)).map (block n (l.flatMap f)) = l.map fun j => block n (f j) 0
  | [], _ => by simp
  | x :: l, h => by
    have hx := h x (by simp)
    have e (p : ℕ) : block n (f x ++ l.flatMap f) (p + 1) = block n (l.flatMap f) p := funext fun k => by
      simp only [Sealed.OnBytes.block]; rw [List.getD_append_right _ _ _ _ (by rw [hx]; nlinarith)]; congr 1; rw [hx, Nat.mul_succ]; omega
    rw [List.flatMap_cons, List.length_append, hx, Nat.add_comm, Nat.add_div_right _ (Nat.pos_of_ne_zero hn), List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons,
      ← blocks_of f hn l fun j m => h j (by simp [m])]
    congr 1
    · funext k; simp only [Sealed.OnBytes.block]; rw [List.getD_append _ _ _ _ (by rw [hx]; simp)]
    · exact List.map_congr_left fun p _ => e p
theorem zip_map {A B : Type} (f : A → B) (l : List A) : l.zip (l.map f) = l.map fun j => (j, f j) := by induction l <;> simp_all
namespace Machine
variable {M : Machine G} {b b' : Purse G} {d : Bench G} {d' : Desk G} {p : ℕ} {task : Bytes} {period : Fin (2 ^ 64)} {u : Dig}
theorem mirrors_grown {At} (la : Lasts At) (e : b'.seed = b.seed) (g : b.made <+: b'.made) (h : M.Mirrors b At d d') : M.Mirrors b' At d d' := by
  have W := (wishes G M b).2.2.2 b'
  refine ⟨h.armed, h.shares.imp fun x y s => ?_, h.records, fun q => ?_⟩
  · obtain ⟨o, un⟩ := W _ e g s.owns
    exact ⟨s.key, s.named, s.points, o, un _ _ ▸ s.good, un _ _ ▸ s.share⟩
  · have := h.procs q
    generalize d.procs q = x at this; generalize d'.procs q = y at this
    cases this with
    | none => exact .none
    | @some s a v =>
      refine .some ?_
      cases s with
      | making x st rid age => exact ⟨v.1, v.2.1, v.2.2.1, la _ _ _ _ _ e g v.2.2.2⟩
      | «using» z =>
        refine v.imp id fun ⟨S, key, K, nm, t, o, r⟩ => ?_
        obtain ⟨o', un⟩ := W _ e g o
        exact ⟨S, key, K, nm, t, o', un _ _ ▸ r⟩
theorem order_make (hl : task.length < 2 ^ 60) (n1 : part task 1 = [1]) : M.order d' (.open p task period u) =
    if task = encode (M.T.making (G := G) M.cx) ∧ (M.T.setting M.pk).Apart then .start p (.keygen M.T.home) (period + 2 ^ 64, u) (M.T.making (G := G) M.cx) else .copy p p := by
  rw [order, eval_raised (b := ⟨0, fun _ => [], []⟩) (nm := []) _ (fun _ => none) [], Site.order]
  split_ifs with c
  · have dc : decodeParts task = some (M.T.making (G := G) M.cx) := by
      rw [c.1]; exact Byte.decode_encode _ (c.1 ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
    simp only [dc, Option.bind_some, shape_making M.T M.cx, Option.map_some]
    rw [if_pos ⟨c.2, rfl⟩]; rfl
  rcases a : decodeParts task with _ | ps
  · rfl
  rw [Option.bind_some]
  rcases e : M.T.shape (G := G) ps with _ | ⟨t, nm⟩
  · rfl
  obtain ⟨rfl, ep⟩ := shape_made e (by rwa [Moulin.part, a] at n1)
  exact (congrArg _ (if_neg fun v => c ⟨by rw [← v.2, ← ep]; exact (Byte.decode_sound _ _ a).symm, v.1⟩)).trans rfl
/-- The ciphertext to j on the draw s, and its secret. -/
def sentTo (M : Machine G) (s : Source) (j : Party G) : Ct × Sealed.OnBytes.Keys.Short :=
  encaps M.X.K (M.pk j) (M.more (.coins ((M.under ⟨0, fun _ => [], []⟩ (fun _ => none) [] []).secret s) (.keygen M.T.home) M.i j))
theorem runs_sends (s : Source) : ∀ (l : List (Party G)) (b : Purse G), b.pk = M.pk → M.runs b (l.mapM fun j => wish (.send s (.keygen M.T.home) j)) =
    (l.map fun j => (M.sentTo s j).1, { b with made := b.made ++ l.map fun j => ((j, (M.sentTo s j).1), (M.sentTo s j).2) })
  | [], b, _ => by simp only [List.map_nil, List.append_nil]; rfl
  | j :: l, b, h => by
    have e : M.runs b (wish (.send s (.keygen M.T.home) j)) = ((M.sentTo s j).1, { b with made := b.made ++ [((j, (M.sentTo s j).1), (M.sentTo s j).2)] }) := by
      rw [(further G M b).2.2.2, h]; rfl
    rw [List.mapM_cons, runs_bind, e, runs_bind, runs_sends s l _ (by exact h)]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]; rfl
theorem runs_make (kp : M.Keeps b) (s : Source) : let t : MoulinMajority.Task G := .keygen M.T.home; let l := (mates M.i t).sort (· ≤ ·)
    M.runs b (d'.step M.i M.W (.inr (.start p t s (M.T.making (G := G) M.cx)))) =
    if d'.procs p = none ∧ t.Ok ∧ M.i ∈ everyone t then let n := (M.under b (fun _ => none) [] []).asks (.nonce s); let c := l.map fun j => (M.sentTo s j).1
      (({ word := .nonce n, cts := c }, { d' with procs := update d'.procs p (some ⟨{ t := t, source := s, nonce := n, parts := M.T.making (G := G) M.cx }, fun _ => none, 0,
        fun j => ((l.zip c).lookup j).getD 0⟩) }), { b with made := b.made ++ l.map fun j => ((j, (M.sentTo s j).1), (M.sentTo s j).2) })
    else (({}, d'), b) := by
  intro t l
  have e : d'.holds M.W t (M.T.making (G := G) M.cx) = some (0, fun _ => none) := by
    unfold Desk.holds; rw [show M.W.shape (M.T.making (G := G) M.cx) = _ from shape_making M.T M.cx]; exact if_pos rfl
  simp only [Desk.step, e]
  split
  swap; · rfl
  rw [runs_bind, runs_wish, M.low_old b _ [] [], runs_bind, runs_sends s _ b kp.2]; rfl
theorem coins_eq (hi : M.i ∈ G.members M.T.home) {j} (hj : j ∈ G.members M.T.home) (sv : Dig) : M.more (.coins sv (.keygen M.T.home) M.i j) =
    Moulin.ShutKey.coins M.X (.keygen M.T.home) (M.T.making (G := G) M.cx) (List.ofFn sv) (keyIn (M.T.bytes M.pk)) M.i j := by
  have nm : (M.T.setting M.pk).Names [M.i, j] := ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> assumption, by simp, nofun⟩
  have e : M.T.input M.pk M.cx (.coins sv (.keygen M.T.home) M.i j) = some _ := if_pos ⟨rfl, nm⟩
  have new : (MoulinMajority.Task.keygen M.T.home : MoulinMajority.Task G).receivers = ∅ := rfl
  show Hop.eval M.octet ((M.T.input M.pk M.cx (.coins sv (.keygen M.T.home) M.i j)).elim _ _) = _
  rw [e, Moulin.ShutKey.coins, number_plain new, number_plain new, ← Fixed.ofFn_first]
  funext k
  simp only [Rust.fix]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
theorem greeted_eq (ρ : ℕ) (i : Party G) : greeted (.keygen ρ : MoulinMajority.Task G) i = (mates i (.keygen ρ)).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((Finset.pairwise_sort ..).sublist List.erase_sublist) (Finset.pairwise_sort ..) ?_
  refine (List.perm_ext_iff_of_nodup ((sort_nodup ..).erase _) (sort_nodup ..)).2 fun j => ?_
  show j ∈ ((G.members ρ).sort (· ≤ ·)).erase i ↔ j ∈ ((G.members ρ).erase i).sort (· ≤ ·)
  rw [(sort_nodup ..).mem_erase_iff, mem_sort, mem_sort, mem_erase]
variable {Beside : Purse G → Held G → Here G → Place G → Prop}
theorem making_opens (hS : Suits M.T G M.X.K) (I : Moulin.ShutKey.InnerClaim G M.X) (B : M.Besides Beside) : M.Opens (M.MakingAt Beside) true := by
  intro b d d' p task period u hl n1 kp mi
  replace n1 : part task 1 = [1] := of_decide_eq_true n1
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  have ev : everyone (.keygen M.T.home : MoulinMajority.Task G) = G.members M.T.home := union_empty _
  dsimp only
  rw [order_make hl n1]
  have no (h : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u = some ({}, d))
      (c : task = encode (M.T.making (G := G) M.cx) → (M.T.setting M.pk).Apart → ¬ (d.procs p = none ∧ M.i ∈ G.members M.T.home)) :
      let z := M.runs b (d'.step M.i M.W (.inr (if task = encode (M.T.making (G := G) M.cx) ∧ (M.T.setting M.pk).Apart then
        .start p (.keygen M.T.home) (period + 2 ^ 64, u) (M.T.making (G := G) M.cx) else .copy p p)))
      ∃ w, opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 (M.MakingAt Beside) w.2 z.1.2 := by
    split_ifs with s
    · rw [runs_make kp, if_neg fun v => c s.1 s.2 ⟨fr.1 v.1, ev ▸ v.2.2⟩]; exact ⟨_, h, rfl, mi⟩
    · rw [runs_self]; exact ⟨_, h, rfl, mi⟩
  by_cases c₀ : d.procs p ≠ none ∨ M.i ∉ G.members M.T.home
  · exact no (by simp only [opens, if_pos c₀]) fun _ _ v => c₀.elim (· v.1) (· v.2)
  have hi : M.i ∈ G.members M.T.home := not_not.1 fun n => c₀ (.inr n)
  have ep : d.procs p = none := not_not.1 fun n => c₀ (.inl n)
  obtain ⟨r, er, ⟨rfl, na⟩ | ⟨c, rfl, hc⟩⟩ := read_committee hS hi
  · exact no (by simp only [opens, if_neg c₀]; rw [after_ok er]; exact if_neg na) fun _ s _ => na s
  let F := M.under b (fun _ => none) [] []
  have C := claims hS (F.reading [.ofNat 256 1, 0] (fun _ => []) (fun _ _ => []) []) M.i 0 M.hedge
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (C.layer.source (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
  rw [show MoulinSealed.digest (arr 64#usize u) = u from fixed_arr 64#usize _, show MoulinSealed.digest (arr 64#usize M.hedge) = M.hedge from fixed_arr 64#usize _] at hx
  have hb := slice_bytes hl hS.wide
  have own : MoulinSealed.Own c := by have := (MoulinSealed.own_eq _).symm.trans hc.own; simpa using Result.ok_injective this
  obtain ⟨tk, etk, htk⟩ := spec_imp_exists (Moulin.keygen_spec M.X hS.wide hS.laid hc)
  obtain ⟨c', ec', h1, h2⟩ := spec_imp_exists (C.layer.marks tk (by
    have := congrArg List.length htk.bytes; have := htk.count.2; simp only [owned, List.length_map] at *; omega))
  have ps : taskParts M.X (M.T.bytes M.pk) [] [] (.keygen M.T.home : MoulinMajority.Task G) ++ [text "sealed"] = M.T.making (G := G) M.cx := by
    simp only [taskParts, Task.attempts, le_one']; rfl
  rw [htk.bytes, ps] at h2
  have hc' : TaskIs { c' with sealed := false } (.keygen M.T.home : MoulinMajority.Task G) (M.T.making (G := G) M.cx) := by
    rw [h1]
    refine ⟨htk.group, htk.attempts, htk.extra, htk.audits, htk.params, htk.row, h2, by simp [Site.making], fun q m => ?_, rfl⟩
    rcases List.mem_append.1 (ps ▸ m) with m | m
    · exact htk.short q m
    · rw [List.mem_singleton.1 m]; decide
  obtain ⟨w, ew, bw⟩ := spec_imp_exists (Moulin.task_write hc')
  have K := (C.starts.key c (arr _ (M.seeds M.i)) (slice task) x (period, u) tk c' w).2 own etk ec' ew
  have code {r} (q : sealed.party.KeyGen.start (X := M.X.ext) c (arr _ (M.seeds M.i)) (slice task) x = .ok r) :
      opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u = match r with
      | .Ok (s, m) => let y := bytes m.val
        if (decodeParts task).bind (M.T.shape (G := G)) = some (.keygen M.T.home, []) ∧ y.length + 1568 = 64 + 1568 * #(G.members M.T.home) then
          some ({ word := .nonce (block 64 y 0), cts := (List.range ((y.length - 64) / 1568)).map (block 1568 (y.drop 64)) },
            { d with procs := update d.procs p (some (.making s false none 0)) }) else none
      | .Err _ => some ({}, d) := by
    simp only [opens, if_neg c₀]; rw [after_ok er]; dsimp only; rw [after_ok ex, if_pos n1, after_ok q]; rcases r with ⟨_, _⟩ | _ <;> rfl
  by_cases same : w.val = (slice task).val
  swap
  · obtain ⟨r, q, rfl⟩ := spec_imp_exists (K.1 same)
    exact no (code q) fun e _ _ => same (bytes_injective (by rw [bw, hb, e]))
  have et : task = encode (M.T.making (G := G) M.cx) := by rw [← bw, same, hb]
  let s : Source := (period + 2 ^ 64, u)
  have dr : MoulinSealed.drawnBytes (F.reading [.ofNat 256 1, 0] (fun _ => []) (fun _ _ => []) []) M.i 0 M.hedge (period, u) =
      List.ofFn (F.asks (.nonce s)) ++ List.ofFn (F.secret s) := Fixed.read_drawn (F := F) (k := 1) hi period.2 (by decide)
  have big := usize_big
  let drawn : Octets := .from (unbytes (List.ofFn (F.asks (.nonce s)) ++ List.ofFn (F.secret s))) (by rw [unbytes_length]; simp; omega)
  have ed : bytes drawn.val = List.ofFn (F.asks (.nonce s)) ++ List.ofFn (F.secret s) := by rw [alloc.vec.Vec.from_val, bytes_unbytes]
  have fx : Rust.fixed 64 (arr 64#usize (M.seeds M.i)).val = M.seeds M.i := fixed_arr 64#usize _
  have ok : Moulin.ownKey M.X (arr _ (M.seeds M.i)) = M.pk M.i := by rw [Moulin.ownKey, fx]; rfl
  have gs (j) (m : j ∈ greeted (.keygen M.T.home : MoulinMajority.Task G) M.i) : j ∈ G.members M.T.home := (mem_sort _).1 (List.mem_of_mem_erase m)
  obtain ⟨q, eq, cq⟩ := spec_imp_exists ((I.start c _ _ (arr _ (M.seeds M.i)) tk c' drawn.deref _ _ hc etk (by rw [h1]) (h2.trans ps.symm) ed (by simp) (by simp)).2 M.i hi
    ((key_member hS hi).trans ok.symm))
  obtain ⟨ch, g, m, rfl, nw⟩ := (if_pos fun j m => by rw [key_member hS (gs j m)]; exact hS.valid _).mp cq
  obtain ⟨⟨z, y⟩, ez, ey, n⟩ := spec_imp_exists nw
  obtain ⟨r, q, v, rfl, ev', wt, sec⟩ := spec_imp_exists (K.2 drawn _ same hS.sized hx ((key_member hS hi).trans ok.symm) (by rw [h1, htk.group.kind]; rfl) (ed.trans dr.symm) eq z y ez)
  rw [ps, fx] at n; rw [ps] at ey
  generalize eH : greeting M.X M.i (.keygen M.T.home : MoulinMajority.Task G) (M.T.making (G := G) M.cx) (List.ofFn (F.asks (.nonce s))) (List.ofFn (F.secret s))
    (keyIn (M.T.bytes M.pk)) (fun _ => []) = H at n ey
  have st (j) (m : j ∈ greeted (.keygen M.T.home : MoulinMajority.Task G) M.i) : (H.sent j).1.length = 1568 ∧ M.sentTo s j = (block 1568 (H.sent j).1 0, (H.sent j).2) := by
    have : H.sent j = M.X.K.enc (M.pk j) (M.more (.coins (F.secret s) (.keygen M.T.home) M.i j)) := by
      rw [← eH, coins_eq hi (gs j m), ← key_member hS (gs j m)]; exact if_pos m
    rw [this]
    exact ⟨hS.sized.made _ _ (hS.valid _), Prod.ext (funext fun k => by simp [sentTo, encaps, RealKem.asCt, Sealed.OnBytes.block]; rfl) rfl⟩
  have dc : decodeParts task = some (M.T.making (G := G) M.cx) := by
    rw [et]; exact Byte.decode_encode _ (et ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  rw [code q, if_pos ⟨et, apart_of hS hc.2.1⟩, runs_make kp, if_pos ⟨fr.2 ep, htk.group.sound.task, ev ▸ hi⟩]
  dsimp only at ey ⊢
  have ly : (bytes y.val).length + 1568 = 64 + 1568 * #(G.members M.T.home) := by
    have c : (greeted (.keygen M.T.home : MoulinMajority.Task G) M.i).length + 1 = #(G.members M.T.home) := by rw [greeted_eq, length_sort]; exact card_erase_add_one hi
    rw [ey, List.length_append, List.length_ofFn, List.length_flatMap, List.map_congr_left fun j m => (st j m).1, List.map_const', List.sum_replicate, smul_eq_mul, ← c]; omega
  rw [dc, Option.bind_some, if_pos ⟨shape_making M.T M.cx, ly⟩, ← greeted_eq]
  refine ⟨_, rfl, ?_, mi.armed, (mirrors_grown (lasts B) (by exact rfl) (by exact List.prefix_append ..) mi).shares, mi.records, fun p' => ?_⟩
  · have l64 : (List.ofFn (F.asks (.nonce s))).length = 64 := List.length_ofFn
    rw [ey, List.drop_left' l64, List.length_append, l64, Nat.add_sub_cancel_left, blocks_of _ (by decide) _ fun j m => (st j m).1]
    have hd (z : Dig) (l : Bytes) : block 64 (List.ofFn z ++ l) 0 = z := funext fun k => by
      simp only [Sealed.OnBytes.block, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [hd, List.map_congr_left fun j m => show block 1568 (H.sent j).1 0 = (M.sentTo s j).1 by rw [(st j m).2]]
  by_cases e : p' = p
  swap; · simp only [update_of_ne e]; exact (mirrors_grown (lasts B) (by exact rfl) (by exact List.prefix_append ..) mi).procs p'
  subst e
  simp only [update_self]
  refine .some ⟨rfl, rfl, rfl, H, _, ev' ▸ n, eH ▸ B.first _ period u _ hi hc.2.1 fun j m => ?_, rfl, wt, fun _ => sec.trans (by rw [ed]; exact List.drop_left' List.length_ofFn)⟩
  have m' : j ∈ greeted (.keygen M.T.home : MoulinMajority.Task G) M.i := by rw [greeted_eq]; exact (mem_sort _).2 m
  have lk : (((greeted (.keygen M.T.home : MoulinMajority.Task G) M.i).zip ((greeted (.keygen M.T.home : MoulinMajority.Task G) M.i).map fun j => (M.sentTo s j).1)).lookup j).getD 0 = (M.sentTo s j).1 := by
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
  ⟨_, Machine.lasts B, Machine.making_opens hS I B, Machine.making_feeds I B hS⟩
theorem making_of (R : RepliesPart) : MakingPart := makingPart Moulin.ShutKey.inner_holds R
end Refine.MoulinSealedBound.Keys
