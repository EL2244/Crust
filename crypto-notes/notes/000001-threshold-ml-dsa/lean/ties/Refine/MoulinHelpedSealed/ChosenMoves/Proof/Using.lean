import Refine.MoulinHelpedSealed.ChosenMoves.Proof.UsingFiles
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Committee
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.TransferStep
import Refine.MoulinHelpedSealed.Keys.Proof.Using
/-! # The first call of a batch -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Aeneas.Std.WP
open Refine.Helped (taskParts keyHashAt)
open Refine.HelpedLayer (digest)
open Refine.MoulinHelpedSealed.Keys (find_named lookup_map)
variable {G : Setup} {α : Type}
variable {ps : List Bytes} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {nm : Bytes} {ρ ρ' : ℕ}
/-- What the shape of a task shows. -/
theorem using_kind {t : MoulinHelped.Task G} (h : shape ps ρ ρ' = some (t, nm)) : ps.getD 1 [] = [1] ∧ t = .keygen ρ ∨
    ps.getD 1 [] = [3] ∧ (∃ S, t = .reshare S ⟨0, 0, ρ, 0, 0⟩ ρ') ∨ ps.getD 5 [] = nm ∧ ∃ S K, t = .batch S ⟨0, 0, ρ, 0, 0⟩ K ∧
    ((ps.getD 1 []).headD 0).val = (if K.slots = 0 then 2 else 4) ∧ ∀ (N : Setting G Unit) key, N.home = ρ → N.name key = nm → N.task [key] ps = some (.batch S key K) := by
  unfold shape at h
  split at h
  swap; · cases h
  next version kind K c listed nb more =>
  replace h := Option.ite_none_right_eq_some.1 h
  obtain ⟨u, h⟩ := h
  have f (N : Setting G Unit) (key) (e : N.name key = nb) : [key].find? (N.name · = nb) = some key := by simp [e]
  split at h
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; exact .inl ⟨congrArg (· :: []) (Fin.ext ‹_›), rfl⟩
  · dsimp only at h
    split at h
    swap; · cases h
    next e v =>
    cases h
    rw [if_neg (by omega)] at u
    exact .inr (.inr ⟨rfl, _, _, rfl, e, fun N key hm hn => by
      simp only [Setting.task, f N key hn, Option.bind_some, hm, if_pos (show _ ∧ _ ∧ _ from ⟨u.1, u.2, v.1⟩), e, if_pos v.2]⟩)
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; exact .inr (.inl ⟨congrArg (· :: []) (Fin.ext ‹_›), _, rfl⟩)
  · dsimp only at h
    split at h
    swap; · cases h
    next e v =>
    cases h
    rw [if_neg (by omega)] at u
    exact .inr (.inr ⟨rfl, _, _, rfl, e.trans (if_neg fun z => v.2.1 (Fin.ext z)).symm,
      fun N key hm hn => by
      simp only [Setting.task, f N key hn, Option.bind_some, hm, if_pos (show _ ∧ _ ∧ _ from ⟨u.1, u.2, v.1⟩), e, if_pos v.2]⟩)
  · cases h
theorem using_shape {N : Setting G Unit} (hm : N.home = ρ) (h : N.task [key] ps = some (.batch S key K)) :
    shape ps ρ ρ' = some ((.batch S ⟨0, 0, ρ, 0, 0⟩ K : MoulinHelped.Task G), N.name key) := by
  unfold Setting.task at h
  split at h
  swap; · cases h
  next version kind K c listed nb sg more =>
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
    next k _ v => cases h; simp only [shape, k, if_neg (show ¬ (2 : ℕ) = 3 by decide), if_pos (show _ ∧ _ from ⟨u.1, u.2.1⟩), if_pos (show _ ∧ _ from ⟨u.2.2, v⟩), e]
  · split at h
    swap; · cases h
    next k _ v => cases h; simp only [shape, k, if_neg (show ¬ (4 : ℕ) = 3 by decide), if_pos (show _ ∧ _ from ⟨u.1, u.2.1⟩), if_pos (show _ ∧ _ from ⟨u.2.2, v⟩), e]
  · cases h
namespace Machine
variable {M : Machine G} {b : Wallet G} {MakingAt MovingAt} {d' : Desk G} {p : ℕ} {task : Bytes} {period : Fin (2 ^ 64)} {u : Dig}
theorem eval_keyHash (M : Machine G) (key : KeyInfo) : Hop.eval M.octet (Making.keyHash key) = keyHashAt M.X key := by
  unfold Making.keyHash
  simp only [Hop.eval_bind]; rfl
theorem runs_self (M : Machine G) (b) (d' : Desk G) (p) : M.runs b (d'.step M.i M.W (.inr (.copy p p))) = (({}, d'), b) := by
  rw [Desk.step, update_eq_self, ite_self]; rfl
/-- The game orders a batch on the record y of the name in the task, whose committee has the bytes z. -/
def Starts (M : Machine G) (l : Making.Kept) (d' : Desk G) (task : Bytes) (ps : List Bytes) (S : Finset (Party G)) (K : Size) (y : Record G) (z : Bytes) : Prop :=
  decodeParts task = some ps ∧ shape ps M.home M.home = some ((.batch S ⟨0, 0, M.home, 0, 0⟩ K : MoulinHelped.Task G), part task 5) ∧ (M.Listed z M.home ∧ ps.getD 3 [] = M.cx z) ∧
    (Brief ps ∧ Brief [encode ps]) ∧ (d'.named.lookup (part task 5) = some y ∧ l.lookup (part task 5) = some (y.1, z)) ∧ ps.getD (ps.length - 2) [] = keyHashAt M.X y.1 ∧ y.1.committee = M.home
variable {l : Making.Kept} {old new z : Bytes}
theorem order_start (hM : M.Ok) {y} (h : M.Starts l d' task ps S K y z) :
    M.order l (.open p task period u none old new) = .start p (.batch S y.1 K) (period + 2 ^ 64 * (if K.slots = 0 then 2 else 4), u) ps (z, z) := by
  obtain ⟨a, c, e, f, ⟨-, g⟩, k, hm⟩ := h
  have pt (n) : part task n = ps.getD n [] := by rw [Helped.part, a]; rfl
  have kd : ((ps.getD 1 []).headD 0).val = if K.slots = 0 then 2 else 4 := by
    obtain ⟨-, e₁⟩ | ⟨-, _, e₁⟩ | ⟨-, _, _, e₁, k₁, -⟩ := using_kind c <;> cases e₁
    exact k₁
  have k1 : ((ps.getD 1 []).headD 0).val ≠ 1 := by rw [kd]; split <;> omega
  have k3 : ((ps.getD 1 []).headD 0).val ≠ 3 := by rw [kd]; split <;> omega
  have tk : Takes M.pk M.X.K M.i (.batch S y.1 K) (z, z) := by
    have ls := (listed_iff hM.laid).1 e.1
    rw [← hm] at ls
    exact ⟨ls.1, ls.1, by simp only [target, Task.committee, union_self]; exact fun a u c v e => ls.2 u v (((congrArg (Making.keyAt · a) (ite_self z)).symm.trans e).trans (congrArg (Making.keyAt · c) (ite_self z))), nofun⟩
  rw [order, Making.order]
  simp only [a, Option.getD_some, Option.none_or, ← pt 5, g, Option.map_some, Option.elim_some, if_neg k1, if_pos k3, if_neg k3, hm,
    Option.isSome_none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Bool.false_eq_true, or_false]
  unfold startOn
  rw [Hop.eval_bind, Hop.eval_bind]
  dsimp only
  rw [if_pos ⟨e.2, nofun, f⟩, c, kd]
  exact (Hop.eval_map ..).trans (by rw [eval_keyHash]; exact if_pos ⟨k, tk⟩)
theorem order_copy (n1 : part task 1 ≠ [1]) (n3 : part task 1 ≠ [3])
    (hk : ∀ x, l.lookup (part task 5) = some x → ∃ y, d'.named.lookup (part task 5) = some y ∧ x.1 = y.1 ∧ y.1.committee = M.home ∧ M.Listed x.2 M.home)
    (no : ∀ ps S K y z, ¬ M.Starts l d' task ps S K y z) : M.order l (.open p task period u none old new) = .copy p p := by
  rw [order, Making.order]
  generalize eρ : (if ((((decodeParts task).getD []).getD 1 []).headD 0).val = 1 then _ else _ : ℕ) = ρ
  generalize eρ' : (if ((((decodeParts task).getD []).getD 1 []).headD 0).val ≠ 3 then _ else _ : ℕ) = ρ'
  generalize ey : (if ((((decodeParts task).getD []).getD 1 []).headD 0).val = 1 ∨ (none : Option KeyInfo).isSome = true then _ else _ : Bytes) = y₁
  generalize (if ((((decodeParts task).getD []).getD 1 []).headD 0).val = 3 then _ else _ : Bytes) = y₂
  unfold startOn
  rw [Hop.eval_bind, Hop.eval_bind]
  dsimp only
  split_ifs with e
  swap; · rfl
  rcases a : decodeParts task with _ | ps
  · rfl
  have pt (n) : part task n = ps.getD n [] := by rw [Helped.part, a]; rfl
  rw [a] at e eρ eρ' ey
  simp only [Option.getD_some, Option.none_or, ← pt 5] at e eρ eρ' ey ⊢
  rcases c : shape (G := G) ps ρ ρ' with _ | ⟨t, nm⟩
  · rfl
  obtain ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, S, K, rfl, kd, -⟩ := using_kind c
  · exact (n1 ((pt 1).trans k)).elim
  · exact (n3 ((pt 1).trans k)).elim
  rw [← pt] at k; subst k
  rcases g : l.lookup (part task 5) with _ | x
  · rfl
  obtain ⟨y, g', ex, hm, ls⟩ := hk x g
  rw [g, if_neg (by rw [kd]; split <;> omega), Option.map_some, Option.elim_some, ex, hm] at eρ
  rw [if_pos (by rw [kd]; split <;> omega)] at eρ'
  rw [g, if_neg (by rw [kd]; split <;> simp), Option.elim_some] at ey
  subst eρ eρ' ey
  refine (Hop.eval_map ..).trans ?_
  rw [eval_keyHash]
  exact if_neg fun k => no ps S K y x.2 ⟨a, c, ⟨ls, e.1⟩, e.2.2, ⟨g', by rw [g, ← ex]⟩, ex ▸ k.1, hm⟩
theorem runs_start (hM : M.Ok) {y} (h : M.Starts l d' task ps S K y z) (s) :
    M.runs b (d'.step M.i M.W (.inr (.start p (.batch S y.1 K) s ps (z, z)))) =
    if d'.procs p = none ∧ (Task.batch S y.1 K : MoulinHelped.Task G).Ok ∧ M.i ∈ S then
      let κ : Ring G := ⟨y.2.2, ∅⟩; let b' := M.learnt b z z M.home M.home; let n := M.asks b' (.old κ (.nonce s))
      (({ word := .nonce n }, { d' with procs := update d'.procs p (some ⟨{ t := .batch S y.1 K, source := s, nonce := n, parts := ps }, κ, y.2.1, fun _ => 0, (z, z)⟩) }), b')
    else (({}, d'), b) := by
  obtain ⟨a, c, ⟨ls, cz⟩, -, ⟨g, -⟩, -, hm⟩ := h
  have c' : M.W.shape ps (Task.batch S y.1 K : MoulinHelped.Task G).committee (target (.batch S y.1 K : MoulinHelped.Task G)) = some (bare (.batch S y.1 K), part task 5) := by
    show shape ps y.1.committee y.1.committee = some (.batch S ⟨0, 0, y.1.committee, 0, 0⟩ K, _)
    rw [hm]; exact c
  have ev : everyone (.batch S y.1 K : MoulinHelped.Task G) = S := union_empty _
  by_cases mem : M.i ∈ S
  swap
  · have e : d'.holds M.i M.W (.batch S y.1 K) ps = some (0, ⟨fun _ => none, ∅⟩) := by
      unfold Desk.holds; rw [c', Option.bind_some, if_pos rfl]; exact if_neg mem
    rw [Desk.step, e]; dsimp only
    rw [ev, if_neg fun v => mem v.2.2, if_neg fun v => mem v.2.2]; rfl
  have e : d'.holds M.i M.W (.batch S y.1 K) ps = some (y.2.1, ⟨y.2.2, ∅⟩) := by
    unfold Desk.holds; rw [c', Option.bind_some, if_pos rfl]
    refine (if_pos mem).trans ?_
    rw [g]; exact if_pos rfl
  rw [Desk.step, e]; dsimp only
  rw [ev]
  by_cases v : d'.procs p = none ∧ (Task.batch S y.1 K : MoulinHelped.Task G).Ok ∧ M.i ∈ S
  swap; · rw [if_neg v, if_neg v]; rfl
  have n3 : ps.getD 1 [] ≠ [3] := fun k => by
    obtain ⟨-, e₁⟩ | ⟨-, _, e₁⟩ | ⟨-, _, _, e₁, k₁, -⟩ := using_kind c <;> cases e₁
    rw [k] at k₁; split at k₁ <;> cases k₁
  have ll : Making.Lists M.pk z y.1.committee := hm ▸ ls.lists hM.laid
  have ad := runs_admits b (.batch S y.1 K) z z ps ll ll
  have pl : Sealed.OnBytes.ChosenMoves.placed (.batch S y.1 K : MoulinHelped.Task G) (mates M.i (.batch S y.1 K)) = [] := by
    rw [show mates M.i (.batch S y.1 K : MoulinHelped.Task G) = ∅ from rfl, Sealed.OnBytes.ChosenMoves.placed, empty_sdiff, empty_inter, sort_empty]; rfl
  rw [if_pos v, if_pos v, pl, runs_bind, ad]
  dsimp only
  rw [if_neg (not_not.2 (decide_eq_true ⟨congrArg _ cz, n3⟩)), runs_bind, show M.learnt b z z (Task.batch S y.1 K : MoulinHelped.Task G).committee (target (.batch S y.1 K : MoulinHelped.Task G)) =
    M.learnt b z z M.home M.home by rw [← hm]; rfl]
  have q (b : Wallet G) (x : Wish G) (n : noted x = false) : M.runs b (wish x) = (M.asks b x, b) := Prod.ext rfl (by rw [runs_wish]; exact M.low_keeps b x n)
  rw [q _ _ rfl]
  simp only [List.mapM_nil, show M.i ∈ (Task.batch S y.1 K : MoulinHelped.Task G).parties from mem, if_true]; rfl
theorem using_opens (w : WishPart) (hM : M.Ok) (l₁ : Lasts MakingAt) (l₂ : Lasts MovingAt) : M.Opens MakingAt MovingAt 0 := by
  intro b d d' p task period u joins old new hl n0 _ mi
  refine fun _ => ?_
  have n3 : ¬ (joins.isSome ∨ part task 1 = [3]) := fun c => by rw [kindOf, if_pos c] at n0; cases n0
  have n1 : part task 1 ≠ [1] := fun c => by rw [kindOf, if_neg n3, if_pos c] at n0; cases n0
  obtain rfl : joins = none := by cases joins; exacts [rfl, (n3 (.inl rfl)).elim]
  replace n3 : part task 1 ≠ [3] := fun c => n3 (.inr c)
  replace hl : task.length < 2 ^ 60 := hl.1
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  have fd := find_named (f := fun x : KeyInfo × committee.Share => bytes x.2.public.name.val) (fun _ _ h => Holds.named h) (part task 5) mi.shares
  have lk : (shelf d).lookup (part task 5) = (d.shares.find? fun x => bytes x.2.public.name.val = part task 5).map fun x => (x.1, bytes x.2.public.committee.bytes.val) := by
    rw [shelf]
    induction d.shares with
    | nil => rfl
    | cons x r ih =>
      rw [List.map_cons, List.lookup_cons, List.find?_cons]
      by_cases c : bytes x.2.public.name.val = part task 5
      · simp [c]
      · rw [show (part task 5 == bytes x.2.public.name.val) = false by simpa using Ne.symm c, decide_eq_false c]; exact ih
  have hk (x) (e : (shelf d).lookup (part task 5) = some x) : ∃ y, d'.named.lookup (part task 5) = some y ∧ x.1 = y.1 ∧ y.1.committee = M.home ∧ M.Listed x.2 M.home := by
    rw [lk] at e
    generalize List.find? _ _ = o at fd e; generalize List.lookup (part task 5) d'.named = o' at fd ⊢
    rcases fd with @⟨x', y, hx⟩ | _
    swap; · cases e
    cases e
    exact ⟨y, rfl, hx.key.symm, (congrArg (·.committee) hx.key).trans (hx.good.home _ (List.mem_singleton_self _)), hx.listed⟩
  have no (h : opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none old new = some ({}, d))
      (c : ∀ ps S K y z, M.Starts (shelf d) d' task ps S K y z → ¬ (d'.procs p = none ∧ (Task.batch S y.1 K : MoulinHelped.Task G).Ok ∧ M.i ∈ S)) :
      let z := M.runs b (d'.step M.i M.W (.inr (M.order (shelf d) (.open p task period u none old new))))
      ∃ w, opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none old new = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 MakingAt MovingAt w.2 z.1.2 ∧ w.2.shares = d.shares ∧ w.1.stored = none := by
    by_cases s : ∃ ps S K y z, M.Starts (shelf d) d' task ps S K y z
    · obtain ⟨ps, S, K, y, z, s⟩ := s
      rw [order_start hM s, runs_start hM s, if_neg (c _ _ _ _ _ s)]; exact ⟨_, h, rfl, mi, rfl, rfl⟩
    · rw [order_copy n1 n3 hk fun ps S K y z t => s ⟨ps, S, K, y, z, t⟩, runs_self]; exact ⟨_, h, rfl, mi, rfl, rfl⟩
  by_cases c₀ : d.procs p ≠ none
  · exact no (by simp only [opens, if_pos c₀]) fun ps S K y z s v => c₀ (fr.1 v.1)
  have ep : d.procs p = none := not_not.1 c₀
  obtain ⟨x, ex, hx⟩ := spec_imp_exists ((HelpedLayer.party_claim hM.wide ((M.under b [] bare' [] []).reading [] (fun _ => []) (fun _ _ => []) [])
    M.i 0 M.hedge).layer.source (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
  rw [show digest (arr 64#usize u) = u from fixed_arr 64#usize _, show digest (arr 64#usize M.hedge) = M.hedge from fixed_arr 64#usize _] at hx
  rcases ek : d.shares.find? (fun x => bytes x.2.public.name.val = part task 5) with _ | ⟨key, share⟩
  · refine no (by simp only [opens, if_neg c₀]; rw [after_ok ex, if_neg n1, ek]) fun ps S K y z s _ => ?_
    rw [ek, s.2.2.2.2.1.1] at fd; cases fd
  rcases ey : d'.named.lookup (part task 5) with _ | ⟨key', v, κ⟩ <;> rw [ek, ey] at fd <;> cases fd
  rename_i h
  obtain rfl : key' = key := h.key
  let cm := bytes share.public.committee.bytes.val
  rw [ek, Option.map_some] at lk
  let F := M.under b cm κ (part task 5) [(M.i, key', v)]
  have g : F.Good := h.good
  have hs : ShareIs F.X share F.i key' F.N.committee (record F.N F.i F.store key' v) := h.share
  have m : (F.i, key', v) ∈ F.store.1 := List.mem_singleton_self _
  have I := Refine.Helped.Shut.inner_holds G F.X g.suits.laid g.suits.wide
  have hb := slice_bytes hl hM.wide
  obtain ⟨_, ew, hw⟩ := spec_imp_exists (Helped.Own.whole_spec share (Helped.Own.ShareIs.whole F.X g.suits.laid hs).2)
  obtain rfl := hw.2 (Helped.Own.ShareIs.whole F.X g.suits.laid hs).1
  have code {r} (q : moulin_helped.sealed.Prepare.start (X := M.X.ext) share (slice task) x = .ok r) : opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none old new =
      match r with
      | .Ok (s, m) => (match (decodeParts task).bind (shape (G := G) · M.home M.home) with
          | some (.batch S _ K, _) => if m.val.length = 64 then some ({ word := .nonce (block 64 (bytes m.val) 0) },
              { d with procs := update d.procs p (some (.using ⟨.batch S key' K, none, 0, .batch s⟩ (some share))) }) else none
          | _ => none)
      | .Err _ => some ({}, d) := by
    simp only [opens, if_neg c₀]
    rw [after_ok ex, if_neg n1, ek]; dsimp only; rw [if_neg n3, after_ok q]; rcases r with ⟨_, _⟩ | _ <;> rfl
  have takes {ps S K y z} (s : M.Starts (shelf d) d' task ps S K y z) (ok : (Task.batch S y.1 K : MoulinHelped.Task G).Ok) : F.Takes task S key' K := by
    obtain ⟨a, c, ⟨-, f⟩, -, ⟨e, e'⟩, k, -⟩ := s
    rw [ey] at e; cases e
    rw [lk] at e'; cases e'
    obtain ⟨-, e₁⟩ | ⟨-, _, e₁⟩ | ⟨-, _, _, e₁, -, tk⟩ := using_kind c <;> cases e₁
    obtain ⟨_, _, _, e₂, -, hp⟩ := parts_of (X := F.X) (tk F.N key' rfl rfl)
    cases e₂
    exact ⟨ok, (Byte.decode_sound _ _ a).symm.trans (congrArg encode (hp f k))⟩
  have C := Fixed.claims g (F.reading [] (fun _ => []) (fun _ _ => []) []) F.i F.listedKey F.store.2.2
  by_cases sf : encode [text "sealed"] <:+ task
  swap
  · have q : moulin_helped.sealed.Prepare.start (X := F.X.ext) share (slice task) x = .ok (.Err .Task) := by
      unfold moulin_helped.sealed.Prepare.start; rw [ew, HelpedLayer.task_err C.layer (by rwa [hb])]
      simp only [bind_tc_ok, HelpedLayer.alive, HelpedLayer.go_on, HelpedLayer.go_off, HelpedLayer.go_back]
    exact no (code q) fun _ _ _ _ _ s t => (sf ⟨_, ((takes s t.2.1).2.trans (encode_append ..)).symm⟩).elim
  obtain ⟨inner, ei⟩ := sf
  have li : inner.length < 2 ^ 60 := by rw [← ei, List.length_append] at hl; omega
  have hn := slice_bytes li hM.wide
  obtain ⟨o, eo, yes, some'⟩ := spec_imp_exists (Helped.Own.read_batch_spec F.X g.suits.wide g.suits.laid hs.shared (slice inner))
  have q {r} (u : o.elim (.ok (.Err .Task)) (fun t => sealed.party.Prepare.start_on (X := F.X.ext) (Helped.either F.X) share t x) = .ok r) :
      moulin_helped.sealed.Prepare.start (X := F.X.ext) share (slice task) x = .ok r := by
    unfold moulin_helped.sealed.Prepare.start
    rw [ew, HelpedLayer.task_ok C.layer (inner := slice inner) (by rw [hb, hn, ei])]
    simp only [bind_tc_ok, HelpedLayer.alive, HelpedLayer.go_on, eo]
    cases o with
    | none => exact u
    | some t =>
      dsimp only [Option.elim] at u ⊢
      rw [u]; rcases r with ⟨_, _⟩ | _ <;> simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, HelpedLayer.go_on, HelpedLayer.go_off, HelpedLayer.go_back]
  rw [hn] at yes some'
  have back {S K} (t : F.Takes task S key' K) : inner = encode (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinHelped.Task G)) :=
    List.append_cancel_right (ei.trans (t.2.trans (encode_append ..)))
  cases o with
  | none => exact no (code (q rfl)) fun _ S K _ _ s t => by have t := takes s t.2.1; obtain ⟨_, c, -⟩ := yes S K ⟨t.1, back t⟩; cases c
  | some c =>
    obtain ⟨S, K, ok, e⟩ := some' rfl
    obtain ⟨_, ⟨⟩, hc⟩ := yes S K ⟨ok, e⟩
    have t : F.Takes task S key' K := ⟨ok, by rw [encode_append, ← ei]; exact congrArg (· ++ _) e⟩
    have fk : (F.store.1.map (·.2.1)).find? (F.N.name · = part task 5) = some key' := by simp [F, under]
    obtain ⟨dc, tk, -⟩ := t.order g hl fk p period u
    have pub : F.store.1.map (·.2.1) = [key'] := rfl
    rw [pub] at tk
    obtain ⟨-, -, h3, h2⟩ := task_of (X := F.X) (N := F.N) (pub := [key']) (S := S) (K := K) hM.laid (by simp) (g.home _ m) ok
    have sp := using_shape (ρ' := M.home) (show F.N.home = M.home from rfl) tk
    have st : M.Starts (shelf d) d' task (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinHelped.Task G) ++ [text "sealed"]) S K (key', v, κ) cm := by
      have le := Byte.decode_sound _ _ dc
      refine ⟨dc, sp, ⟨h.listed, h3⟩, ⟨⟨?_, fun q m => ?_⟩, by simp, fun q m => by rw [List.mem_singleton.1 m, le]; omega⟩, ⟨ey, lk⟩, h2, g.home _ m⟩
      · have : (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinHelped.Task G)).length ≤ 9 := hc.count.2
        simp only [List.length_append, List.length_singleton]; omega
      · rcases List.mem_append.1 m with m | m
        · have := hc.short q m; omega
        · rw [List.mem_singleton.1 m]; decide
    have hx' : HelpedLayer.SourceIs x F.store.2.2 (period, u) := hx
    by_cases mem : F.i ∈ S
    · have sh : Sessions.share F.store.1 (.batch S key' K) F.i = some v := by
        simp only [Sessions.share, State.share]; exact (if_pos mem).trans (by simp [F, under])
      obtain ⟨r, er, cr⟩ := spec_imp_exists (Fixed.starts g I m hs hc hx' fun _ => sh)
      obtain ⟨s, y, rfl, ey, at'⟩ := (if_pos mem).mp cr
      have nn : Naming (M.cx cm, part task 5) (.batch s) := by
        obtain ⟨c', ec', e'⟩ := Refine.Helped.Shut.on_keeps (E := F.X.ext) _ _ _ _ _ er _ _ rfl
        obtain ⟨_, ec, -, h₂⟩ := spec_imp_exists (C.layer.marks c (by
          have := congrArg List.length hc.bytes; have := hc.count.2; simp only [owned, List.length_map] at *; omega))
        cases Result.ok_injective (ec.symm.trans ec')
        simp only [Naming]
        rw [show s.inner.early.task.parts = _ from e', h₂, hc.bytes]
        exact Prod.ext h3 (by simp only [taskParts]; split <;> rfl)
      rw [code (q er), order_start hM st, runs_start hM st, if_pos ⟨fr.2 ep, ok, mem⟩]
      dsimp only
      have gr := grows_learnt (M := M) b cm cm M.home M.home
      obtain ⟨ow, -, un⟩ := (w G M b).2.2.2.1 _ ⟨κ, ∅⟩ gr h.owns
      have mi' := mi.lasts w l₁ l₂ gr
      rw [dc, Option.bind_some, sp, (w G M _).2.2.1 hM cm ⟨κ, ∅⟩ (part task 5) [(M.i, key', v)] _ h.listed rfl rfl, un]
      simp only []
      rw [if_pos (by rw [← Rust.bytes_length, ey, List.length_ofFn])]
      refine ⟨_, rfl, congrArg (fun u => ({ word := .nonce u } : Said G)) (List.ofFn_injective ((ofFn_block (by rw [ey]; simp)).trans ey)),
        ⟨mi.armed, mi'.shares, fun p' => ?_⟩, rfl, rfl⟩
      by_cases c : p' = p
      · subst c; simp only [update_self]; refine .some (.inr ⟨S, key', K, part task 5, cm, rfl, ow, rfl, h.listed, ?_⟩); dsimp only; rw [un]; exact ⟨g, ⟨rfl, rfl, rfl, at'⟩, ⟨share, rfl, hs⟩, h3,
          by simp only [taskParts]; split <;> rfl, by simp only [taskParts]; split <;> rfl, nofun, nn⟩
      · simp only [update_of_ne c]; exact mi'.procs p'
    · obtain ⟨r, er, cr⟩ := spec_imp_exists (Fixed.starts g I m hs hc hx' fun c => (mem c).elim)
      obtain rfl := (if_neg mem).mp cr
      refine no (code (q er)) fun ps S' K' _ _ s t' => ?_
      have e₁ := s.1.symm.trans dc
      cases e₁
      have e₂ := s.2.1.symm.trans st.2.1
      cases e₂
      exact mem t'.2.2
end Machine
theorem usingPart (w : WishPart) : UsingPart := fun _ _ h _ _ l₁ l₂ => ⟨Machine.using_opens w h l₁ l₂, Machine.using_feeds w h, fun _ => Machine.using_files w h⟩
theorem using_holds : UsingPart := usingPart wishes
end Refine.MoulinHelpedSealed.ChosenMoves
