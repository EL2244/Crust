import Refine.MoulinSealedBound.Chosen.Proof.UsingFeeds
import Refine.MoulinSealedBound.Chosen.Proof.Committee
import Refine.MoulinSealedBound.Chosen.Proof.Wishes
/-! # The first call of a batch on a share that key generation made -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Aeneas.Std.WP
open Refine.Moulin (taskParts keyHashAt)
open Refine.MoulinSealed (digest)
variable {G : Setup} {α : Type}
variable {T : Site} {ps : List Bytes} {S : Finset (Party G)} {key k₀ : KeyInfo} {K : Size} {nm : Bytes}
/-- What the shape of a task shows. -/
theorem shape_kind {t : MoulinMajority.Task G} (h : T.shape ps = some (t, nm)) : ps.getD 1 [] = [1] ∧ t = .keygen T.home ∨ ps.getD 5 [] = nm ∧ ∃ S K, t = .batch S ⟨0, 0, 0, 0, 0⟩ K ∧
    ∀ (N : Setting G Unit) key, N.home = T.home → N.name key = nm → N.task [key] ps = some (.batch S key K) := by
  unfold Site.shape at h
  split at h
  swap; · cases h
  next version kind K c listed nb more =>
  dsimp only at h
  split at h
  swap; · cases h
  next u =>
  have f (N : Setting G Unit) (key) (e : N.name key = nb) : [key].find? (N.name · = nb) = some key := by simp [e]
  split at h
  · split at h
    swap; · cases h
    cases h; exact .inl ⟨congrArg (· :: []) (Fin.ext ‹_›), rfl⟩
  · split at h
    swap; · cases h
    next e v =>
    cases h
    exact .inr ⟨rfl, _, _, rfl, fun N key hm hn => by simp only [Setting.task, f N key hn, Option.bind_some, hm, if_pos u, e, if_pos v]⟩
  · split at h
    swap; · cases h
    next e v =>
    cases h
    exact .inr ⟨rfl, _, _, rfl, fun N key hm hn => by simp only [Setting.task, f N key hn, Option.bind_some, hm, if_pos u, e, if_pos v]⟩
  · cases h
theorem shape_of {N : Setting G Unit} (hm : N.home = T.home) (h : N.task [key] ps = some (.batch S key K)) :
    T.shape ps = some ((.batch S ⟨0, 0, 0, 0, 0⟩ K : MoulinMajority.Task G), N.name key) := by
  unfold Setting.task at h
  split at h
  swap; · cases h
  next version kind K c listed nb more =>
  obtain ⟨key', hk, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl : key' = key := List.mem_singleton.1 (List.mem_of_find?_eq_some hk)
  have e : N.name key' = nb := by simpa using List.find?_some hk
  rw [hm] at h
  split at h
  swap; · cases h
  next u =>
  split at h
  · split at h
    swap; · cases h
    next k _ v => cases h; simp only [Site.shape, if_pos u, k, if_pos v, e]
  · split at h
    swap; · cases h
    next k _ v => cases h; simp only [Site.shape, if_pos u, k, if_pos v, e]
  · cases h
theorem find_named {A B : Type} {R : A → Bytes × B → Prop} {f : A → Bytes} (h : ∀ x y, R x y → y.1 = f x) (n : Bytes) :
    ∀ {l l'}, List.Forall₂ R l l' → Option.Rel (fun x r => R x (n, r)) (l.find? fun x => f x = n) (l'.lookup n)
  | _, _, .nil => .none
  | _, _, @List.Forall₂.cons _ _ _ x (m, r) _ _ u v => by
    obtain rfl : m = f x := h _ _ u
    by_cases c : f x = n
    · subst c; simp only [List.find?_cons, decide_true, List.lookup_cons, beq_self_eq_true]; exact .some u
    · rw [List.find?_cons_of_neg (by simpa using c), List.lookup_cons, beq_false_of_ne (Ne.symm c)]; exact find_named h n v
theorem lookup_map {A B C : Type} [BEq A] (f : B → C) (n : A) : ∀ l : List (A × B), (l.map fun y => (y.1, f y.2)).lookup n = (l.lookup n).map f
  | [] => rfl
  | (m, r) :: l => by simp only [List.map_cons, List.lookup_cons]; cases n == m; exacts [lookup_map f n l, rfl]
namespace Machine
variable {M : Machine G} {b : Purse G} {MakingAt} {d' : Desk G} {p : ℕ} {task : Bytes} {period : Fin (2 ^ 64)} {u : Dig}
theorem eval_raised (q : Sealed.OnBytes.Octets G α) (κ l) : Hop.eval M.octet (Making.lifted q) = Hop.eval (M.under b κ nm l).octet q := by
  rw [Making.lifted, Hop.eval_via]
  exact congrArg (Hop.eval · q) (funext fun z => by rcases z with z | z | z <;> rfl)
theorem runs_self (M : Machine G) (b) (d' : Desk G) (p) : M.runs b (d'.step M.i M.W (.inr (.copy p p))) = (({}, d'), b) := by
  rw [Desk.step, update_eq_self, ite_self]; rfl
theorem more_cohort (M : Machine G) {y : Bytes} (h : y.length < 2 ^ 64) : List.ofFn (M.more (.cohort y)) = M.cx y := by
  have e : M.T.input M.pk (.cohort y) = some (Sealed.OnBytes.hashIn "cohort" [y]) := if_pos ⟨nofun, by simp, by simpa using h⟩
  show List.ofFn (Hop.eval M.octet ((M.T.input M.pk (.cohort y)).elim _ _)) = _
  rw [e]; rfl
/-- The game starts a batch on the sharing of the name in the task, with the key and the hash of the committee in y. -/
def Starts (M : Machine G) (l : Making.Kept) (task : Bytes) (ps : List Bytes) (S : Finset (Party G)) (K : Size) (y : KeyInfo × Bytes) : Prop :=
  decodeParts task = some ps ∧ M.T.shape ps = some ((.batch S ⟨0, 0, 0, 0, 0⟩ K : MoulinMajority.Task G), part task 5) ∧ M.T.Labelled M.pk ∧ ps.getD 3 [] = y.2 ∧
    l.lookup (part task 5) = some y ∧ ps.getD (ps.length - 2) [] = keyHashAt M.X y.1
variable {l : Making.Kept} {z : Bytes}
theorem order_start {y} (h : M.Starts l task ps S K y) :
    M.order l (.open p task period u z) = .start p (.batch S y.1 K) (period + 2 ^ 64 * (if K.slots = 0 then 2 else 4), u) ps [] := by
  obtain ⟨a, c, e, f, g, k⟩ := h
  rw [order, eval_raised (b := ⟨0, fun _ => [], []⟩) (nm := []) _ (fun _ => none) [], Site.order]
  simp only [a, Option.bind_some, c, Option.map_some, if_pos e, g, Hop.eval_map, Fixed.eval_keyHash]
  exact if_pos ⟨f, k⟩
theorem order_copy (n1 : part task 1 ≠ [1]) (no : ∀ ps S K y, ¬ M.Starts l task ps S K y) : M.order l (.open p task period u z) = .copy p p := by
  rw [order, eval_raised (b := ⟨0, fun _ => [], []⟩) (nm := []) _ (fun _ => none) [], Site.order]
  rcases a : decodeParts task with _ | ps
  · rfl
  rw [Option.bind_some]
  rcases c : M.T.shape (G := G) ps with _ | ⟨t, nm⟩
  · rfl
  simp only [Option.map_some]
  by_cases e : M.T.Labelled M.pk
  swap; · rw [if_neg e]; rfl
  rw [if_pos e]
  have pt (n) : part task n = ps.getD n [] := by rw [Moulin.part, a]; rfl
  obtain ⟨k, -⟩ | ⟨k, S, K, rfl, -⟩ := shape_kind c
  · exact (n1 ((pt 1).trans k)).elim
  rw [← pt] at k; subst k
  rcases g : l.lookup (part task 5) with _ | y
  · rfl
  simp only [Hop.eval_map, Fixed.eval_keyHash]
  exact if_neg fun k => no ps S K y ⟨a, c, e, k.1, g, k.2⟩
theorem runs_start (w : WishPart) {y : Record G} (h : M.T.shape ps = some ((.batch S ⟨0, 0, 0, 0, 0⟩ K : MoulinMajority.Task G), nm)) (g : d'.named.lookup nm = some y) (s) :
    M.runs b (d'.step M.i M.W (.inr (.start p (.batch S y.1 K) s ps []))) =
    if d'.procs p = none ∧ (Task.batch S y.1 K : MoulinMajority.Task G).Ok ∧ M.i ∈ S then let n := M.asks b (.old y.2.2 (.nonce s))
      (({ word := .nonce n }, { d' with procs := update d'.procs p (some ⟨{ t := .batch S y.1 K, source := s, nonce := n, parts := ps }, y.2.2, y.2.1, fun _ => 0, []⟩) }), b)
    else (({}, d'), b) := by
  have e : d'.holds M.W (.batch S y.1 K) ps = some y.2 := by
    unfold Desk.holds; rw [show M.W.shape ps = _ from h]; simp only [g, Option.bind_some, and_self, if_true]
  have ev : everyone (.batch S y.1 K : MoulinMajority.Task G) = S := union_empty _
  simp only [Desk.step, e, ev, not_true, false_and, if_false]
  split_ifs
  swap; · rfl
  rw [show mates M.i (.batch S y.1 K : MoulinMajority.Task G) = ∅ from rfl, sort_empty]
  refine ((w G M b).1 _ _ ?_ ?_).trans rfl
  exacts [fun _ _ => trivial, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
theorem kept_lookup (M : Machine G) (n : Bytes) : ∀ l : List (KeyInfo × committee.Share), (l.map fun x => (bytes x.2.public.name.val, x.1, cohortOf M.X x.2)).lookup n =
    (l.find? fun x => bytes x.2.public.name.val = n).map fun x => (x.1, cohortOf M.X x.2)
  | [] => rfl
  | x :: l => by
    by_cases c : bytes x.2.public.name.val = n
    · subst c; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne (Ne.symm c), List.find?_cons_of_neg (by simpa using c)]; exact kept_lookup M n l
theorem using_opens (w : WishPart) (hM : Suits M.T G M.X.K) : M.Opens MakingAt false := by
  intro b d d' p task period u z hl _ n1 _ mi
  replace n1 : part task 1 ≠ [1] := of_decide_eq_false n1
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  have fd := find_named (f := fun x : KeyInfo × committee.Share => bytes x.2.public.name.val) (fun _ _ h => Holds.named h) (part task 5) mi.shares
  have held {y} (e : (M.kept d).lookup (part task 5) = some y) : ∃ x r, d.shares.find? (fun x => bytes x.2.public.name.val = part task 5) = some x ∧ y = (x.1, cohortOf M.X x.2) ∧
      d'.named.lookup (part task 5) = some r ∧ M.Holds b x (part task 5, r) := by
    rw [kept, kept_lookup] at e
    generalize List.find? _ _ = o at fd e; generalize List.lookup (part task 5) d'.named = o' at fd ⊢
    cases fd <;> cases e
    exact ⟨_, _, rfl, rfl, rfl, ‹_›⟩
  have no (h : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u z = some ({}, d))
      (c : ∀ ps S K y, M.Starts (M.kept d) task ps S K y → ¬ (d'.procs p = none ∧ (Task.batch S y.1 K : MoulinMajority.Task G).Ok ∧ M.i ∈ S)) :
      let v := M.runs b (d'.step M.i M.W (.inr (M.order (M.kept d) (.open p task period u z))))
      ∃ w, opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u z = some w ∧ w.1 = v.1.1 ∧ M.Mirrors v.2 MakingAt w.2 v.1.2 ∧ w.2.shares = d.shares ∧ w.1.stored = none := by
    by_cases s : ∃ ps S K y, M.Starts (M.kept d) task ps S K y
    · obtain ⟨ps, S, K, y, s⟩ := s
      obtain ⟨x, r, -, rfl, er, hx⟩ := held s.2.2.2.2.1
      have := c _ _ _ _ s
      rw [order_start s]; dsimp only at this ⊢
      rw [← hx.key] at this ⊢
      rw [runs_start w s.2.1 er, if_neg this]; exact ⟨_, h, rfl, mi, rfl, rfl⟩
    · rw [order_copy n1 fun ps S K y t => s ⟨ps, S, K, y, t⟩, runs_self]; exact ⟨_, h, rfl, mi, rfl, rfl⟩
  by_cases c₀ : d.procs p ≠ none ∨ M.i ∉ G.members M.T.home
  · refine no (by simp only [opens, if_pos c₀]) fun ps S K y s v => c₀.elim (· (fr.1 v.1)) fun n => ?_
    obtain ⟨x, r, -, -, -, hx⟩ := held s.2.2.2.2.1
    exact n (mem_sdiff.1 hx.lists.member).1
  have hi : M.i ∈ G.members M.T.home := not_not.1 fun n => c₀ (.inr n)
  have ep : d.procs p = none := not_not.1 fun n => c₀ (.inl n)
  obtain ⟨x, ex, hx⟩ := spec_imp_exists ((((MoulinSealed.refines hM.wide G).1 ((M.under b (fun _ => none) [] []).reading [] (fun _ => []) (fun _ _ => []) [])).1
    M.i 0 M.hedge).layer.source (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
  rw [show digest (arr 64#usize u) = u from fixed_arr 64#usize _, show digest (arr 64#usize M.hedge) = M.hedge from fixed_arr 64#usize _] at hx
  rcases ek : d.shares.find? (fun x => bytes x.2.public.name.val = part task 5) with _ | ⟨key, share⟩
  · refine no (by simp only [opens, if_neg c₀]; rw [after_ok ex, if_neg n1, ek]) fun ps S K y s _ => ?_
    obtain ⟨_, _, e, -⟩ := held s.2.2.2.2.1
    rw [ek] at e; cases e
  rcases ey : d'.named.lookup (part task 5) with _ | ⟨key', v, κ⟩ <;> rw [ek, ey] at fd <;> cases fd
  rename_i h
  obtain rfl : key' = key := h.key
  have kl : (M.kept d).lookup (part task 5) = some (key', cohortOf M.X share) := by rw [kept, kept_lookup, ek]; rfl
  let F := M.inside b (bytes share.public.committee.bytes.val) κ (part task 5) [(M.i, key', v)]
  have g : F.Good := h.good
  have hs : ShareIs F.X share F.i key' F.N.committee (record F.N F.i F.store key' v) := h.share
  have m : (F.i, key', v) ∈ F.store.1 := List.mem_singleton_self _
  have I := Refine.Moulin.Shut.inner_holds G F.X g.suits.laid g.suits.wide
  have hb := slice_bytes hl hM.wide
  have own : MoulinSealed.Own share.public.committee := by
    have := (MoulinSealed.own_eq _).symm.trans hs.shared.2.1.own; simpa using Result.ok_injective this
  have code {r} (q : sealed.party.PrepareEither.start (X := M.X.ext) share (slice task) x = .ok r) : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u z =
      match r with
      | .Ok (s, m) => (match (decodeParts task).bind (M.T.shape (G := G)) with
          | some (.batch S _ K, _) => if m.val.length = 64 then some ({ word := .nonce (block 64 (bytes m.val) 0) },
              { d with procs := update d.procs p (some (.using ⟨.batch S key' K, none, 0, .batch s⟩)) }) else none
          | _ => none)
      | .Err _ => some ({}, d) := by
    simp only [opens, if_neg c₀]
    rw [after_ok ex, if_neg n1, ek]; dsimp only; rw [after_ok q]; rcases r with ⟨_, _⟩ | _ <;> rfl
  have takes {ps S K y} (s : M.Starts (M.kept d) task ps S K y) (ok : (Task.batch S y.1 K : MoulinMajority.Task G).Ok) : F.Takes task S key' K := by
    obtain ⟨a, c, -, f, e, k⟩ := s
    rw [kl] at e; cases e
    obtain ⟨k₁, e₁⟩ | ⟨-, _, _, e₁, tk⟩ := shape_kind c <;> cases e₁
    obtain ⟨_, _, _, e₂, -, hp⟩ := parts_of (X := F.X) (tk F.N key' rfl rfl)
    cases e₂
    exact ⟨ok, (Byte.decode_sound _ _ a).symm.trans (congrArg encode (hp f k))⟩
  have C := Fixed.claims g (F.reading [] (fun _ => []) (fun _ _ => []) []) F.i F.listedKey F.store.2.2
  have B := C.starts.batch share (slice task) x
  by_cases sf : encode [text "sealed"] <:+ task
  swap
  · obtain ⟨r, q, rfl⟩ := spec_imp_exists (B.1 (.inr (by rwa [hb])))
    exact no (code q) fun _ _ _ _ s t => (sf ⟨_, ((takes s t.2.1).2.trans (encode_append ..)).symm⟩).elim
  obtain ⟨inner, ei⟩ := sf
  have li : inner.length < 2 ^ 60 := by rw [← ei, List.length_append] at hl; omega
  have hn := slice_bytes li hM.wide
  obtain ⟨o, eo, yes, some'⟩ := spec_imp_exists (Moulin.read_batch_spec F.X g.suits.wide g.suits.laid hs.shared (slice inner))
  have q := B.2 (slice inner) o own (by rw [hb, hn, ei]) eo
  rw [hn] at yes some'
  have back {S K} (t : F.Takes task S key' K) : inner = encode (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinMajority.Task G)) :=
    List.append_cancel_right (ei.trans (t.2.trans (encode_append ..)))
  cases o with
  | none => exact no (code q) fun _ S K _ s t => by have t := takes s t.2.1; obtain ⟨_, c, -⟩ := yes S K ⟨t.1, back t⟩; cases c
  | some c =>
    obtain ⟨S, K, ok, e⟩ := some' rfl
    obtain ⟨_, ⟨⟩, hc⟩ := yes S K ⟨ok, e⟩
    have t : F.Takes task S key' K := ⟨ok, by rw [encode_append, ← ei]; exact congrArg (· ++ _) e⟩
    have fk : (F.store.1.map (·.2.1)).find? (F.N.name · = part task 5) = some key' := by simp [F, inside, under]
    obtain ⟨dc, tk, -⟩ := t.order g hl fk p period u
    have pub : F.store.1.map (·.2.1) = [key'] := rfl
    rw [pub] at tk
    obtain ⟨-, -, h3, h2⟩ := task_of (X := F.X) (N := F.N) (pub := [key']) (S := S) (K := K) hM.laid (by simp) (g.home _ m) ok
    have sp := shape_of (T := M.T) rfl tk
    have st : M.Starts (M.kept d) task _ S K (key', cohortOf M.X share) := ⟨dc, sp, h.lists.labels hM, h3, kl, h2⟩
    have hx' : MoulinSealed.SourceIs x F.store.2.2 (period, u) := hx
    by_cases mem : F.i ∈ S
    · have sh : Sessions.share F.store.1 (.batch S key' K) F.i = some v := by
        simp only [Sessions.share, State.share]; exact (if_pos mem).trans (by simp [F, inside, under])
      obtain ⟨r, er, cr⟩ := spec_imp_exists (Fixed.starts g I m hs hc hx' fun _ => sh)
      have en := ey
      obtain ⟨s, y, rfl, ey, at'⟩ := (if_pos mem).mp cr
      dsimp only
      rw [code (q.trans er), order_start st, runs_start (y := (key', v, κ)) w sp en, if_pos ⟨fr.2 ep, ok, mem⟩]
      dsimp only
      rw [dc, Option.bind_some, sp, (w G M b).2.2.1 κ (part task 5) [(M.i, key', v)], inside_asks hM h.lists κ _ _ (.nonce _) trivial]
      dsimp only
      rw [if_pos (by simpa [bytes] using congrArg List.length ey)]
      refine ⟨_, rfl, congrArg (fun u => ({ word := .nonce u } : Said G)) (List.ofFn_injective ((ofFn_block (by rw [ey]; simp)).trans ey)),
        ⟨mi.armed, mi.shares, mi.records, fun p' => ?_⟩, rfl, rfl⟩
      by_cases c : p' = p
      · subst c; simp only [update_self]; exact .some (.inr ⟨S, key', K, _, _, rfl, h.owns, h.lists, g, rfl, rfl, rfl, at'⟩)
      · simp only [update_of_ne c]; exact mi.procs p'
    · obtain ⟨r, er, cr⟩ := spec_imp_exists (Fixed.starts g I m hs hc hx' fun c => (mem c).elim)
      obtain rfl := (if_neg mem).mp cr
      refine no (code (q.trans er)) fun ps S' K' _ s t' => ?_
      have e₁ := s.1.symm.trans dc
      cases e₁
      have e₂ := s.2.1.symm.trans st.2.1
      cases e₂
      exact mem t'.2.2
end Machine
theorem usingPart (w : WishPart) : UsingPart := fun _ _ h _ => ⟨Machine.using_opens w h, Machine.using_feeds w h⟩
theorem using_holds : UsingPart := usingPart wishes
end Refine.MoulinSealedBound.Chosen
