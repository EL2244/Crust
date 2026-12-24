import Refine.MoulinSealedBound.Moves.Proof.UsingFiles
import Refine.MoulinSealedBound.Moves.Proof.Committee
import Refine.MoulinSealedBound.Keys.Proof.Using
/-! # The first call of a batch -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Aeneas.Std.WP
open Refine.Moulin (taskParts keyHashAt)
open Refine.MoulinSealed (digest)
open Refine.MoulinSealedBound.Keys (find_named lookup_map)
variable {G : Setup} {α : Type}
variable {ps : List Bytes} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {nm : Bytes} {ρ ρ' : ℕ}
/-- What the shape of a task shows. -/
theorem using_kind {t : MoulinMajority.Task G} (h : shape ps ρ ρ' = some (t, nm)) : ps.getD 1 [] = [1] ∧ t = .keygen ρ ∨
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
  · split at h
    swap; · cases h
    next e v =>
    cases h
    rw [if_neg (by omega)] at u
    exact .inr (.inr ⟨rfl, _, _, rfl, e, fun N key hm hn => by simp only [Setting.task, f N key hn, Option.bind_some, hm, if_pos u, e, if_pos v]⟩)
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; exact .inr (.inl ⟨congrArg (· :: []) (Fin.ext ‹_›), _, rfl⟩)
  · split at h
    swap; · cases h
    next e v =>
    cases h
    rw [if_neg (by omega)] at u
    exact .inr (.inr ⟨rfl, _, _, rfl, e.trans (if_neg fun z => v.1 (Fin.ext z)).symm,
      fun N key hm hn => by simp only [Setting.task, f N key hn, Option.bind_some, hm, if_pos u, e, if_pos v]⟩)
  · cases h
theorem using_shape {N : Setting G Unit} (hm : N.home = ρ) (h : N.task [key] ps = some (.batch S key K)) :
    shape ps ρ ρ' = some ((.batch S ⟨0, 0, ρ, 0, 0⟩ K : MoulinMajority.Task G), N.name key) := by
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
    next k _ v => cases h; simp only [shape, k, if_neg (show ¬ (2 : ℕ) = 3 by decide), if_pos u, if_pos v, e]
  · split at h
    swap; · cases h
    next k _ v => cases h; simp only [shape, k, if_neg (show ¬ (4 : ℕ) = 3 by decide), if_pos u, if_pos v, e]
  · cases h
namespace Machine
variable {M : Machine G} {b : Wallet G} {MakingAt MovingAt} {d' : Desk G} {p : ℕ} {task : Bytes} {period : Fin (2 ^ 64)} {u : Dig}
theorem eval_keyHash (M : Machine G) (key : KeyInfo) : Hop.eval M.octet (Making.keyHash key) = keyHashAt M.X key := by
  unfold Making.keyHash
  simp only [Hop.eval_bind]; rfl
theorem runs_self (M : Machine G) (b) (d' : Desk G) (p) : M.runs b (d'.step M.i (wire G) (.inr (.copy p p))) = (({}, d'), b) := by
  rw [Desk.step, update_eq_self, ite_self]; rfl
/-- The game orders a batch on the record y of the name in the task. -/
def Starts (M : Machine G) (d' : Desk G) (task : Bytes) (ps : List Bytes) (S : Finset (Party G)) (K : Size) (y : Record G) : Prop :=
  decodeParts task = some ps ∧ shape ps M.home M.home = some ((.batch S ⟨0, 0, M.home, 0, 0⟩ K : MoulinMajority.Task G), part task 5) ∧ Set.InjOn M.pk (G.members M.home) ∧
    (Brief ps ∧ Brief [encode ps]) ∧ d'.named.lookup (part task 5) = some y ∧ ps.getD (ps.length - 2) [] = keyHashAt M.X y.1 ∧ y.1.committee = M.home
theorem order_start {y} (h : M.Starts d' task ps S K y) :
    M.order d' (.open p task period u none) = .start p (.batch S y.1 K) (period + 2 ^ 64 * (if K.slots = 0 then 2 else 4), u) ps := by
  obtain ⟨a, c, e, f, g, k, hm⟩ := h
  have pt (n) : part task n = ps.getD n [] := by rw [Moulin.part, a]; rfl
  have kd : ((ps.getD 1 []).headD 0).val = if K.slots = 0 then 2 else 4 := by
    obtain ⟨-, e₁⟩ | ⟨-, _, e₁⟩ | ⟨-, _, _, e₁, k₁, -⟩ := using_kind c <;> cases e₁
    exact k₁
  have k1 : ((ps.getD 1 []).headD 0).val ≠ 1 := by rw [kd]; split <;> omega
  have k3 : ((ps.getD 1 []).headD 0).val ≠ 3 := by rw [kd]; split <;> omega
  rw [order, Making.order]
  simp only [a, Option.getD_some, Option.none_or, ← pt 5, lookup_map (fun y : Record G => y.1), g, Option.map_some, Option.elim_some, if_neg k1, if_pos k3, hm,
    Option.isSome_none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
  unfold startOn
  rw [if_pos ⟨by rwa [union_self], nofun, f⟩, c, kd]
  exact (Hop.eval_map ..).trans (by rw [eval_keyHash]; exact if_pos k)
theorem order_copy (n1 : part task 1 ≠ [1]) (n3 : part task 1 ≠ [3]) (hk : ∀ y, d'.named.lookup (part task 5) = some y → y.1.committee = M.home)
    (no : ∀ ps S K y, ¬ M.Starts d' task ps S K y) : M.order d' (.open p task period u none) = .copy p p := by
  rw [order, Making.order]
  generalize eρ : (if ((((decodeParts task).getD []).getD 1 []).headD 0).val = 1 then _ else _ : ℕ) = ρ
  generalize eρ' : (if ((((decodeParts task).getD []).getD 1 []).headD 0).val ≠ 3 then _ else _ : ℕ) = ρ'
  unfold startOn
  split_ifs with e
  swap; · rfl
  rcases a : decodeParts task with _ | ps
  · rfl
  have pt (n) : part task n = ps.getD n [] := by rw [Moulin.part, a]; rfl
  rw [a] at e eρ eρ'
  simp only [Option.getD_some, Option.none_or, ← pt 5, lookup_map (fun y : Record G => y.1)] at e eρ eρ' ⊢
  rcases c : shape (G := G) ps ρ ρ' with _ | ⟨t, nm⟩
  · rfl
  obtain ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, S, K, rfl, kd, -⟩ := using_kind c
  · exact (n1 ((pt 1).trans k)).elim
  · exact (n3 ((pt 1).trans k)).elim
  rw [← pt] at k; subst k
  rcases g : d'.named.lookup (part task 5) with _ | y
  · rfl
  rw [g, if_neg (by rw [kd]; split <;> omega), Option.map_some, Option.elim_some, hk y g] at eρ
  rw [if_pos (by rw [kd]; split <;> omega)] at eρ'
  subst eρ eρ'
  refine (Hop.eval_map ..).trans ?_
  rw [eval_keyHash]
  exact if_neg fun k => no ps S K y ⟨a, c, by simpa only [union_self] using e.1, e.2.2, g, k, hk y g⟩
theorem runs_start (w : WishPart) (Fp : FurtherPart) (hM : Suits M.T G M.X.K) {y} (h : M.Starts d' task ps S K y) (s) :
    M.runs b (d'.step M.i (wire G) (.inr (.start p (.batch S y.1 K) s ps))) =
    if d'.procs p = none ∧ (Task.batch S y.1 K : MoulinMajority.Task G).Ok ∧ M.i ∈ S ∧ ps.getD 3 [] = M.cx M.home then
      let κ : Ring G := ⟨y.2.2, ∅⟩; let n := M.asks b (.old κ (.nonce s))
      (({ word := .nonce n }, { d' with procs := update d'.procs p (some ⟨{ t := .batch S y.1 K, source := s, nonce := n, parts := ps }, κ, y.2.1, fun _ => 0⟩) }), b)
    else (({}, d'), b) := by
  obtain ⟨a, c, -, -, g, -, hm⟩ := h
  have c' : (wire G).shape ps (Task.batch S y.1 K : MoulinMajority.Task G).committee (target (.batch S y.1 K : MoulinMajority.Task G)) = some (bare (.batch S y.1 K), part task 5) := by
    show shape ps y.1.committee y.1.committee = some (.batch S ⟨0, 0, y.1.committee, 0, 0⟩ K, _)
    rw [hm]; exact c
  have ev : everyone (.batch S y.1 K : MoulinMajority.Task G) = S := union_empty _
  by_cases mem : M.i ∈ S
  swap
  · have e : d'.holds M.i (wire G) (.batch S y.1 K) ps = some (0, ⟨fun _ => none, ∅⟩) := by
      unfold Desk.holds; rw [c', Option.bind_some, if_pos rfl]; exact if_neg mem
    rw [Desk.step, e]; dsimp only
    rw [ev, if_neg fun v => mem v.2.2, if_neg fun v => mem v.2.2.1]; rfl
  have e : d'.holds M.i (wire G) (.batch S y.1 K) ps = some (y.2.1, ⟨y.2.2, ∅⟩) := by
    unfold Desk.holds; rw [c', Option.bind_some, if_pos rfl]
    refine (if_pos mem).trans ?_
    rw [g]; exact if_pos rfl
  rw [Desk.step, e]; dsimp only
  rw [ev]
  by_cases v : d'.procs p = none ∧ (Task.batch S y.1 K : MoulinMajority.Task G).Ok ∧ M.i ∈ S
  swap; · rw [if_neg v, if_neg fun z => v ⟨z.1, z.2.1, z.2.2.1⟩]; rfl
  have n3 : ps.getD 1 [] ≠ [3] := fun k => by
    obtain ⟨-, e₁⟩ | ⟨-, _, e₁⟩ | ⟨-, _, _, e₁, k₁, -⟩ := using_kind c <;> cases e₁
    rw [k] at k₁; split at k₁ <;> cases k₁
  have ne : (G.members (Task.batch S y.1 K : MoulinMajority.Task G).committee).Nonempty := ⟨M.i, by show M.i ∈ G.members y.1.committee; rw [hm]; exact M.at_home⟩
  have ad := eval_admits Fp hM b (.batch S y.1 K) ⟨y.2.2, ∅⟩ ps ne ne
  have pl : Sealed.OnBytes.Moves.placed (.batch S y.1 K : MoulinMajority.Task G) (mates M.i (.batch S y.1 K)) = [] := by
    rw [show mates M.i (.batch S y.1 K : MoulinMajority.Task G) = ∅ from rfl, Sealed.OnBytes.Moves.placed, empty_sdiff, empty_inter, sort_empty]; rfl
  rw [if_pos v, pl, (w G M b).1 _ _ ?_ ?_, Hop.eval_bind, ad]
  · have cm : M.cx (Task.batch S y.1 K : MoulinMajority.Task G).committee = M.cx M.home := congrArg M.cx hm
    by_cases z : ps.getD 3 [] = M.cx M.home
    · refine Eq.trans ?_ (if_pos ⟨v.1, v.2.1, v.2.2, z⟩).symm
      rw [if_neg (not_not.2 (decide_eq_true ⟨z.trans cm.symm, n3⟩))]
      simp only [Hop.eval_bind, List.mapM_nil, Hop.eval_pure, show M.i ∈ (Task.batch S y.1 K : MoulinMajority.Task G).parties from mem, if_true]; rfl
    · refine Eq.trans ?_ (if_neg fun k => z k.2.2.2).symm
      rw [if_pos fun k => z ((of_decide_eq_true k).1.trans cm)]; rfl
  · refine Hop.noDraw_bind (admits_plain ..).1 fun o => ?_
    cases o
    exacts [trivial, fun _ => trivial]
  · refine ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ?_⟩⟩
    have two {β : Type} (c : Prop) [Decidable c] (q q' : Acts G β) (h : Law.Calls noted q 0) (h' : Law.Calls noted q' 0) : Law.Calls noted (if c then q else q') 0 := by
      split <;> assumption
    exact two _ _ _ trivial ⟨le_rfl, fun _ => trivial⟩
theorem using_opens (w : WishPart) (Fp : FurtherPart) (hM : Suits M.T G M.X.K) : M.Opens MakingAt MovingAt 0 := by
  intro b d d' p task period u joins hl n0 _ mi
  have n3 : ¬ (joins.isSome ∨ part task 1 = [3]) := fun c => by rw [kindOf, if_pos c] at n0; cases n0
  have n1 : part task 1 ≠ [1] := fun c => by rw [kindOf, if_neg n3, if_pos c] at n0; cases n0
  obtain rfl : joins = none := by cases joins; exacts [rfl, (n3 (.inl rfl)).elim]
  replace n3 : part task 1 ≠ [3] := fun c => n3 (.inr c)
  replace hl : task.length < 2 ^ 60 := hl.1
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  have fd := find_named (f := fun x : KeyInfo × committee.Share => bytes x.2.public.name.val) (fun _ _ h => Holds.named h) (part task 5) mi.shares
  have held {y} (e : d'.named.lookup (part task 5) = some y) : ∃ x, M.Holds b x (part task 5, y) := by
    rw [e] at fd; generalize List.find? _ _ = o at fd; cases fd; exact ⟨_, ‹_›⟩
  have hk (y) (e : d'.named.lookup (part task 5) = some y) : y.1.committee = M.home := by
    obtain ⟨x, hx⟩ := held e
    exact (congrArg (·.committee) hx.key).trans (hx.good.home _ (List.mem_singleton_self _))
  have no (h : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none = some ({}, d))
      (c : ∀ ps S K y, M.Starts d' task ps S K y → ¬ (d'.procs p = none ∧ (Task.batch S y.1 K : MoulinMajority.Task G).Ok ∧ M.i ∈ S ∧ ps.getD 3 [] = M.cx M.home)) :
      let z := M.runs b (d'.step M.i (wire G) (.inr (M.order d' (.open p task period u none))))
      ∃ w, opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 MakingAt MovingAt w.2 z.1.2 := by
    by_cases s : ∃ ps S K y, M.Starts d' task ps S K y
    · obtain ⟨ps, S, K, y, s⟩ := s
      rw [order_start s, runs_start w Fp hM s, if_neg (c _ _ _ _ s)]; exact ⟨_, h, rfl, mi⟩
    · rw [order_copy n1 n3 hk fun ps S K y t => s ⟨ps, S, K, y, t⟩, runs_self]; exact ⟨_, h, rfl, mi⟩
  by_cases c₀ : d.procs p ≠ none
  · exact no (by simp only [opens, if_pos c₀]) fun ps S K y s v => c₀ (fr.1 v.1)
  have ep : d.procs p = none := not_not.1 c₀
  have rd {β : Type} (refused : Option β) (f) := reading_cases hM M.home refused f
  by_cases ap : Set.InjOn M.pk (G.members M.home)
  swap
  · refine no ?_ fun ps S K y s _ => ap s.2.2.1
    simp only [opens, if_neg c₀]
    exact ((rd _ _).resolve_left fun ⟨_, _, v, _⟩ => ap v).2
  replace rd {β : Type} (refused : Option β) (f) : ∃ c, reading M.T M.pk (G.committee M.i) refused f = f c := by
    obtain ⟨c, -, -, e⟩ := (rd refused f).resolve_right fun v => v.1 ⟨⟨_, M.at_home⟩, ap⟩
    exact ⟨c, e⟩
  obtain ⟨x, ex, hx⟩ := spec_imp_exists ((((MoulinSealed.refines hM.wide G).1 ((M.under b bare' [] []).reading [] (fun _ => []) (fun _ _ => []) [])).1
    M.i 0 M.hedge).layer.source (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
  rw [show digest (arr 64#usize u) = u from fixed_arr 64#usize _, show digest (arr 64#usize M.hedge) = M.hedge from fixed_arr 64#usize _] at hx
  rcases ek : d.shares.find? (fun x => bytes x.2.public.name.val = part task 5) with _ | ⟨key, share⟩
  · refine no (by simp only [opens, if_neg c₀]; refine (rd _ _).choose_spec.trans ?_; rw [after_ok ex, if_neg n1, ek]) fun ps S K y s _ => ?_
    rw [ek, s.2.2.2.2.1] at fd; cases fd
  rcases ey : d'.named.lookup (part task 5) with _ | ⟨key', v, κ⟩ <;> rw [ek, ey] at fd <;> cases fd
  rename_i h
  obtain rfl : key' = key := h.key
  let F := M.under b κ (part task 5) [(M.i, key', v)]
  have g : F.Good := h.good
  have hs : ShareIs F.X share F.i key' F.N.committee (record F.N F.i F.store key' v) := h.share
  have m : (F.i, key', v) ∈ F.store.1 := List.mem_singleton_self _
  have I := Refine.Moulin.Shut.inner_holds G F.X g.suits.laid g.suits.wide
  have hb := slice_bytes hl hM.wide
  have own : MoulinSealed.Own share.public.committee := by
    have := (MoulinSealed.own_eq _).symm.trans hs.shared.2.1.own; simpa using Result.ok_injective this
  have code {r} (q : sealed.party.PrepareEither.start (X := M.X.ext) share (slice task) x = .ok r) : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none =
      match r with
      | .Ok (s, m) => (match (decodeParts task).bind (shape (G := G) · M.home M.home) with
          | some (.batch S _ K, _) => if m.val.length = 64 then some ({ word := .nonce (block 64 (bytes m.val) 0) },
              { d with procs := update d.procs p (some (.using ⟨.batch S key' K, none, 0, .batch s⟩ (some share))) }) else none
          | _ => none)
      | .Err _ => some ({}, d) := by
    simp only [opens, if_neg c₀]
    refine (rd _ _).choose_spec.trans ?_
    rw [after_ok ex, if_neg n1, ek]; dsimp only; rw [if_neg n3, after_ok q]; rcases r with ⟨_, _⟩ | _ <;> rfl
  have takes {ps S K y} (s : M.Starts d' task ps S K y) (ok : (Task.batch S y.1 K : MoulinMajority.Task G).Ok)
      (f : ps.getD 3 [] = M.cx M.home) : F.Takes task S key' K := by
    obtain ⟨a, c, -, -, e, k, -⟩ := s
    rw [ey] at e; cases e
    obtain ⟨-, e₁⟩ | ⟨-, _, e₁⟩ | ⟨-, _, _, e₁, -, tk⟩ := using_kind c <;> cases e₁
    obtain ⟨_, _, _, e₂, -, hp⟩ := parts_of (X := F.X) (tk F.N key' rfl rfl)
    cases e₂
    exact ⟨ok, (Byte.decode_sound _ _ a).symm.trans (congrArg encode (hp (f.trans (M.cx_at M.i)) k))⟩
  have C := Fixed.claims g (F.reading [] (fun _ => []) (fun _ _ => []) []) F.i F.listedKey F.store.2.2
  have B := C.starts.batch share (slice task) x
  by_cases sf : encode [text "sealed"] <:+ task
  swap
  · obtain ⟨r, q, rfl⟩ := spec_imp_exists (B.1 (.inr (by rwa [hb])))
    exact no (code q) fun _ _ _ _ s t => (sf ⟨_, ((takes s t.2.1 t.2.2.2).2.trans (encode_append ..)).symm⟩).elim
  obtain ⟨inner, ei⟩ := sf
  have li : inner.length < 2 ^ 60 := by rw [← ei, List.length_append] at hl; omega
  have hn := slice_bytes li hM.wide
  obtain ⟨o, eo, yes, some'⟩ := spec_imp_exists (Moulin.read_batch_spec F.X g.suits.wide g.suits.laid hs.shared (slice inner))
  have q := B.2 (slice inner) o own (by rw [hb, hn, ei]) eo
  rw [hn] at yes some'
  have back {S K} (t : F.Takes task S key' K) : inner = encode (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinMajority.Task G)) :=
    List.append_cancel_right (ei.trans (t.2.trans (encode_append ..)))
  cases o with
  | none => exact no (code q) fun _ S K _ s t => by have t := takes s t.2.1 t.2.2.2; obtain ⟨_, c, -⟩ := yes S K ⟨t.1, back t⟩; cases c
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
    have st : M.Starts d' task (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinMajority.Task G) ++ [text "sealed"]) S K (key', v, κ) := by
      have le := Byte.decode_sound _ _ dc
      refine ⟨dc, sp, ap, ⟨⟨?_, fun q m => ?_⟩, by simp, fun q m => by rw [List.mem_singleton.1 m, le]; omega⟩, ey, h2, g.home _ m⟩
      · have : (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinMajority.Task G)).length ≤ 8 := hc.count.2
        simp only [List.length_append, List.length_singleton]; omega
      · rcases List.mem_append.1 m with m | m
        · have := hc.short q m; omega
        · rw [List.mem_singleton.1 m]; decide
    have hx' : MoulinSealed.SourceIs x F.store.2.2 (period, u) := hx
    by_cases mem : F.i ∈ S
    · have sh : Sessions.share F.store.1 (.batch S key' K) F.i = some v := by
        simp only [Sessions.share, State.share]; exact (if_pos mem).trans (by simp [F, under])
      obtain ⟨r, er, cr⟩ := spec_imp_exists (Fixed.starts g I m hs hc hx' fun _ => sh)
      obtain ⟨s, y, rfl, ey, at'⟩ := (if_pos mem).mp cr
      dsimp only
      rw [code (q.trans er), order_start st, runs_start w Fp hM st, if_pos ⟨fr.2 ep, ok, mem, h3.trans (M.cx_at M.i).symm⟩]
      dsimp only
      rw [dc, Option.bind_some, sp, (w G M b).2.2.1 hM ⟨κ, ∅⟩ (part task 5) [(M.i, key', v)] _ rfl rfl]
      dsimp only
      rw [if_pos (by rw [← Rust.bytes_length, ey, List.length_ofFn])]
      refine ⟨_, rfl, congrArg (fun u => ({ word := .nonce u } : Said G)) (List.ofFn_injective ((ofFn_block (by rw [ey]; simp)).trans ey)),
        mi.armed, mi.shares, fun p' => ?_⟩
      by_cases c : p' = p
      · subst c; simp only [update_self]; exact .some (.inr ⟨S, key', K, _, rfl, h.owns, rfl, g, ⟨rfl, rfl, rfl, at'⟩, ⟨share, rfl, hs⟩, h3.trans (M.cx_at M.i).symm,
          by simp only [taskParts]; split <;> rfl, by simp only [taskParts]; split <;> rfl⟩)
      · simp only [update_of_ne c]; exact mi.procs p'
    · obtain ⟨r, er, cr⟩ := spec_imp_exists (Fixed.starts g I m hs hc hx' fun c => (mem c).elim)
      obtain rfl := (if_neg mem).mp cr
      refine no (code (q.trans er)) fun ps S' K' _ s t' => ?_
      have e₁ := s.1.symm.trans dc
      cases e₁
      have e₂ := s.2.1.symm.trans st.2.1
      cases e₂
      exact mem t'.2.2.1
end Machine
theorem usingPart (w : WishPart) (Fp : FurtherPart) : UsingPart := fun _ _ h _ _ _ _ => ⟨Machine.using_opens w Fp h, Machine.using_feeds w h, fun _ => Machine.using_files w h⟩
theorem using_holds : UsingPart := usingPart wishes further
end Refine.MoulinSealedBound.Moves
