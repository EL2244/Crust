import HostLayer.GamesHost
import HostLayer.StateIsCache
import HostLayer.ArchiveAccept
import LedgerRules.Derivability
import LedgerRules.DesignLaws
/-! The cached hosts meet Cached.Law; their disk documents are injective. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits List LedgerRules.ChainCircuits.Laws
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
variable {N : Type} {nid : N → Doc W} {hit : (Acct → PK W) → Blk W → N → Bool} {k : Acct → PK W}
theorem idOf_inj : Inj (idOf (W := W)) := dl_iff (dl_iff pack)
def idsOf : List (Blk W) → List (Doc W) | [] => [] | b :: ch => idsOf ch ++ [idOf (b :: ch)]
theorem ids_len : ∀ ch : List (Blk W), (idsOf ch).length = ch.length | [] => rfl | _ :: ch => by simp [idsOf, ids_len ch]
theorem ids_take (f) : ∀ ch : List (Blk W), (idsOf ch).take f = idsOf (ch.drop (ch.length - f))
  | [] => by simp [idsOf]
  | b :: ch => by
    by_cases h : f ≤ ch.length
    · rw [length_cons, Nat.succ_sub h, drop_succ_cons, ← ids_take f ch, idsOf, take_append_of_le_length (by rw [ids_len]; exact h)]
    · rw [show (b :: ch).length - f = 0 by simp; omega, drop_zero, take_of_length_le (by rw [ids_len]; simp; omega)]
theorem ids_get {j x} : ∀ {ch : List (Blk W)}, (idsOf ch)[j]? = some x → x = idOf (ch.drop (ch.length - (j + 1)))
  | b :: ch, h => by
    rw [idsOf, getElem?_append, ids_len] at h; split at h
    · rw [length_cons, Nat.succ_sub (by omega), drop_succ_cons]; exact ids_get h
    · rw [show (b :: ch).length - (j + 1) = 0 by simp; omega]; exact (mem_singleton.1 (mem_of_getElem? h))
theorem words_dl (f : α → Doc W) (l) : (dl f l).words = l.flatMap fun a => (f a).words := by simp [dl, words_list, flatMap_map]
theorem mem_doc {d : Dk o P Hs nid hit} {x} : x ∈ d.doc.words ↔ x ∈ d.v.tag.words ∨ (∃ i ∈ d.v.ids.toList, x ∈ i.words) ∨ (∃ i ∈ d.v.ancs.toList, x ∈ i.words) ∨
    x ∈ (idOf d.v.chain).words ∨ (∃ e ∈ d.v.box, x ∈ (nid e.x).words) ∨ (∃ y ∈ d.v.mined, x ∈ y.1.words) ∨
    ∃ y ∈ d.kept, x ∈ (dPlan y.1).words ∨ x ∈ (dPack y.2).words := by
  simp [Dk.doc, words_list, words_dl, Doc.words]
theorem cut_v (d : Dk o P Hs nid hit) (f) : (d.cut f).v = d.v.cut f ∧ (d.cut f).kept = d.kept := by unfold Dk.cut; split <;> exact ⟨rfl, rfl⟩
theorem id_sub {a b : List (Blk W)} (h : a ⊆ b) : (idOf a).words ⊆ (idOf b).words := fun x => by
  simp only [idOf, words_dl (dl dPack), mem_flatMap]; exact fun ⟨y, m, u⟩ => ⟨y, h m, u⟩
theorem ent_sub {ch : List (Blk W)} {b y} (m : b ∈ ch) (u : y ∈ b.flatten) : (dBody y.1).words ⊆ (idOf ch).words := fun x h => by
  obtain ⟨p, mp, u⟩ := mem_flatten.1 u
  simp only [idOf, words_dl, mem_flatMap, dPack, Doc.bag, Doc.words, words_list, mem_map]
  exact ⟨b, m, p, mp, _, ⟨y, u, rfl⟩, by simp [dEnt, words_list, h]⟩
theorem cut_sub (d : Dk o P Hs nid hit) (f) : (d.cut f).doc.words ⊆ d.doc.words := fun x => by
  simp only [mem_doc, cut_v, View.cut, Array.toList_extract, extract_eq_take_drop, drop_zero, trim, mem_map, mem_filter]
  refine Or.imp_right (Or.imp (fun ⟨i, m, u⟩ => ⟨i, mem_of_mem_take m, u⟩) (Or.imp (fun ⟨i, m, u⟩ => ⟨i, mem_of_mem_take m, u⟩)
    (Or.imp (fun h => id_sub (drop_subset _ _) h) (Or.imp ?_ (Or.imp_left fun ⟨i, m, u⟩ => ⟨i, m.1, u⟩)))))
  rintro ⟨_, ⟨e, m, rfl⟩, u⟩; exact ⟨e, m.1, by split at u <;> exact u⟩
theorem sync_sub (d : Dk o P Hs nid hit) : ∀ ch, (∀ x ∈ (d.sync k ch).doc.words, x ∈ d.doc.words ∨ x ∈ (idOf ch).words)
  | [], x, h => .inl (cut_sub d 0 h)
  | b :: ch, x, h => by
    rw [Dk.sync] at h; split at h
    · exact .inl (cut_sub d _ h)
    have i := fun h => (sync_sub d ch x (mem_doc.2 h)).imp_right fun h => id_sub (subset_cons_self b ch) h
    simp only [mem_doc, View.push, Array.toList_push, mem_append, mem_singleton, grow, foldl_nil, mem_map] at h
    rcases h with h | ⟨j, m | rfl, u⟩ | ⟨j, m | rfl, u⟩ | h | ⟨_, ⟨e, m, rfl⟩, u⟩ | ⟨y, ⟨_, ⟨z, m, rfl⟩, rfl⟩ | m, u⟩ | h
    · exact i (.inl h)
    · exact i (.inr (.inl ⟨j, m, u⟩))
    · exact .inr u
    · exact i (.inr (.inr (.inl ⟨j, m, u⟩)))
    · cases u
    · rw [idOf, words_dl, flatMap_cons, mem_append, ← words_dl] at h; rcases h with h | h
      · exact .inr (by rw [idOf, words_dl, flatMap_cons]; exact mem_append_left _ h)
      · exact i (.inr (.inr (.inr (.inl h))))
    · rw [mark_x.1] at u; exact i (.inr (.inr (.inr (.inr (.inl ⟨e, m, u⟩)))))
    · exact .inr (ent_sub mem_cons_self m (by simp only [dBody, words_list, flatMap_cons]; exact mem_append_left _ u))
    · exact i (.inr (.inr (.inr (.inr (.inr (.inl ⟨y, m, u⟩))))))
    · exact i (.inr (.inr (.inr (.inr (.inr (.inr h))))))
/-- an invariant of entries that trim and mark keep -/
structure Keeps (J : (Acct → PK W) → List (Blk W) → Ent (sysG N nid hit) → Prop) : Prop where
  trim : ∀ {k ch f box}, (∀ e ∈ box, J k ch e) → ∀ e ∈ trim f box, J k (ch.drop (ch.length - f)) e
  mark : ∀ {k ch b e}, J k ch e → J k (b :: ch) (e.mark k b (ch.length + 1))
variable {J : (Acct → PK W) → List (Blk W) → Ent (sysG N nid hit) → Prop}
def InvG (J : (Acct → PK W) → List (Blk W) → Ent (sysG N nid hit) → Prop) (k : Acct → PK W) (d : Dk o P Hs nid hit) : Prop :=
  d.v.ids.toList = idsOf d.v.chain ∧ ∀ e ∈ d.v.box, J k d.v.chain e
theorem InvG.cut (j : Keeps J) {d : Dk o P Hs nid hit} (h : InvG J k d) (f) : InvG J k (d.cut f) := by
  rw [InvG, (cut_v d f).1]; exact ⟨by simp [View.cut, h.1, ids_take], j.trim h.2⟩
/-- after Sync the disk's chain is the chain -/
theorem InvG.sync (j : Keeps J) {d : Dk o P Hs nid hit} (h : InvG J k d) : ∀ ch, InvG J k (d.sync k ch) ∧ (d.sync k ch).v.chain = ch
  | [] => ⟨h.cut j 0, by rw [Dk.sync, (cut_v d 0).1]; simp [View.cut]⟩
  | b :: ch => by
    rw [Dk.sync]; split
    · next e => exact ⟨h.cut j _, by rw [(cut_v d _).1]; rw [← Array.getElem?_toList, h.1] at e; exact ((idOf_inj _ _).1 (ids_get e)).symm⟩
    · obtain ⟨⟨a, c⟩, e⟩ := h.sync j ch
      refine ⟨⟨by simp [View.push, a, e, idsOf], fun y m => ?_⟩, by simp [View.push, e]⟩
      obtain ⟨z, m', rfl⟩ := mem_map.1 m; exact j.mark (c z m')
theorem alt_valid {a : Alt W} {ch s} (v : Valid (a.core o P Hs) ch s) : Valid (core o P Hs fun _ => 0) ch s := by
  induction v with | nil => exact .nil | cons _ e i => exact .cons i e
structure Alt.Wide (a : Alt W) : Prop where
  p : ∀ x, (dPack x).words ⊆ (a.dP x).words
  b : ∀ x, (dl dPack x).words ⊆ (a.dB x).words
/-- what acc owes on a synced disk -/
def AccOk (J : (Acct → PK W) → List (Blk W) → Ent (sysG N nid hit) → Prop) (priv : Bool) (acc : (Acct → PK W) → Dk o P Hs nid hit → Acct × Note W → Bool × Dk o P Hs nid hit) : Prop :=
  ∀ k d x, InvG J k d → (acc k d x).1 = (mine o P k d.v.chain x && d.v.chain.all (!hit1 o P Hs k · x)) ∧ InvG J k (acc k d x).2 ∧
    ∀ y ∈ (acc k d x).2.doc.words, y ∈ d.doc.words ∨ (priv = true ∧ y ∈ (dNote x.2).words)
theorem lawG (ok : P.Ok) {a : Alt W} (w : a.Wide) (j : Keeps J) {priv acc} (h : AccOk (o := o) (P := P) (Hs := Hs) J priv acc) :
    (cachedG a priv acc).Law priv (InvG J) := by
  have sub {k} {d : Dk o P Hs nid hit} {ch : List (Blk W)} : (d.sync k ch).doc.words ⊆ d.doc.words ++ blkW (a.core o P Hs) ch := fun x m =>
    mem_append.2 ((sync_sub d ch x m).imp_right fun u => by
      rw [idOf, words_dl] at u; obtain ⟨b, mb, u⟩ := mem_flatMap.1 u; exact mem_flatMap.2 ⟨b, mb, w.b b u⟩)
  have ar {k} {d : Dk o P Hs nid hit} (i : InvG J k d) (ch) : (d.sync k ch).ar = arch o P Hs ch := by rw [Dk.eq, (i.sync j ch).2]
  have gen {β : Type} {k} {d : Dk o P Hs nid hit} (i : InvG J k d) (ch) (F : Arch W (Hs.S W) → List (Blk W) → β) :
      F (d.sync k ch).ar (d.sync k ch).v.chain = F (arch o P Hs ch) ch := by rw [ar i, (i.sync j ch).2]
  have an {k} {d : Dk o P Hs nid hit} {ch : List (Blk W)} {s} (x) (i : InvG J k d) (v : Valid (a.core o P Hs) ch s) :
      (acc k (d.sync k ch) x).1 = accept o P Hs (arch o P Hs ch) (k x.1) x.2 := by
    rw [(h k _ x (i.sync j ch).1).1, (i.sync j ch).2, accept_valid ok (alt_valid v)]; rfl
  refine ⟨fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ => ⟨rfl, nofun⟩, fun {k d ch s} b x i v m => ⟨an x i v, (h k _ x (i.sync j ch).1).2.1, fun y u => ?_⟩,
    fun b x i v => an x i v, fun {k d ch s} q co i v => ?_, fun {k d ch s} p sg hs fee dp co i v => ?_, fun {k d ch s} x pol e co i v => ?_,
    fun {k d ch s} _ i v => ⟨(i.sync j ch).1, sub⟩⟩
  · rcases (h k _ x (i.sync j ch).1).2.2 y u with u' | ⟨rfl, u'⟩
    · exact mem_append_left _ (sub u')
    · exact mem_append_right _ (mem_flatMap.2 ⟨x, m, u'⟩)
  · exact ⟨(Option.map_map ..).trans (gen i ch fun A c => ((coreAt o P Hs (fun _ => 0) fun _ => A).part k () c q co).map fun r => (r.1, r.2.1)), fun r m => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨(i.sync j ch).1, sub⟩⟩
  · have fd (l : List (Pack W)) (x : Pack W) : (l.find? (· = x)).getD x = x := by
      cases e : l.find? (· = x) with | none => rfl | some y => simpa using find?_some e
    refine ⟨(Option.map_map ..).trans (.trans (Option.map_congr fun r _ => congrArg (·, r.2.1) (fd _ r.1))
      (gen (β := Option (Pack W × List (Stp W))) i ch fun A c => ((coreAt o P Hs (fun _ => 0) fun _ => A).prove k () c p sg hs fee dp co).map fun r => (r.1, r.2.1))), fun r m => ?_⟩
    obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.1 m
    cases priv
    · exact ⟨(i.sync j ch).1, fun _ u => mem_append_left _ (sub u)⟩
    · refine ⟨(i.sync j ch).1, fun y u => ?_⟩
      have : y ∈ (d.sync k ch).doc.words ∨ y ∈ (dPlan p).words ∨ y ∈ (dPack r.1).words := by
        have := mem_doc.1 u; simp only [mem_doc, ite_true, mem_cons, exists_eq_or_imp] at this ⊢; grind
      rcases this with u | u | u
      · exact mem_append_left _ (sub u)
      · exact mem_append_right _ (mem_append_left _ u)
      · exact mem_append_right _ (mem_append_right _ (w.p _ ((fd _ _).symm ▸ u)))
  · exact ⟨(Option.map_map ..).trans (gen i ch fun A c => ((coreAt o P Hs (fun _ => 0) fun _ => A).ask k () c x pol e co).map fun r => r.1), fun r m => by cases m; exact ⟨(i.sync j ch).1, sub⟩⟩
theorem list_inj : Inj (Doc.list (W := W)) := fun a b => by simpa [dl] using dl_iff (f := id) (fun _ _ => Iff.rfl) a b
theorem doc_inj (n : Inj nid) (a b : Dk o P Hs nid hit) (e : a.doc = b.doc) : a = b := by
  obtain ⟨⟨t, ⟨i⟩, ⟨c⟩, ch, bx, m, cs, ⟨u⟩⟩, _, rfl, kp⟩ := a; obtain ⟨⟨t', ⟨i'⟩, ⟨c'⟩, ch', bx', m', cs', ⟨u'⟩⟩, _, rfl, kp'⟩ := b
  simp only [Dk.doc, list_inj _ _, cons.injEq, idOf_inj _ _, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, e1, e2, e3, e4, e5⟩ := e
  cases (dl_iff (fun (.mk ..) (.mk ..) => by simp [list_inj _ _, n _ _, Int.natCast_inj]) _ _).1 e1
  cases (dl_iff (fun (_, _) (_, _) => by simp [Int.natCast_inj]) _ _).1 e2
  cases (dl_iff (fun (_, _) (_, _) => by simp [Int.natCast_inj]) _ _).1 e3
  cases (dl_iff (fun (_, _) (_, _) => by simp [plan _ _, pack _ _]) _ _).1 e4
  cases (dl_iff (fun _ _ => by simp [Int.natCast_inj]) _ _).1 e5
  rfl
theorem nid1_inj : Inj (nid1 (W := W)) := fun ((_, _), _) ((_, _), _) => by simp [nid1, list_inj _ _, note _ _, Int.natCast_inj, and_assoc]
theorem nid2_inj : Inj (nid2 (W := W)) := fun ((_, _), _) ((_, _), _) => by simp [nid2, list_inj _ _, Int.natCast_inj, and_assoc]
def J1 (k : Acct → PK W) (ch : List (Blk W)) (e : Ent (sysG _ nid1 (hit1 o P Hs))) : Prop := Flag k ch e ∧ mine o P k (ch.drop (ch.length - e.born)) e.x = true
theorem drop_drop' {α} {l : List α} {a f} (h : a ≤ f) : (l.drop (l.length - f)).drop ((l.drop (l.length - f)).length - a) = l.drop (l.length - a) := by
  rw [drop_drop, length_drop]; congr 1; omega
theorem drop_cons' {α} {l : List α} {a b} (h : a ≤ l.length) : (b :: l).drop ((b :: l).length - a) = l.drop (l.length - a) := by
  rw [length_cons, Nat.succ_sub h, drop_succ_cons]
theorem keeps1 : Keeps (J1 (o := o) (P := P) (Hs := Hs)) where
  trim h e m := by
    obtain ⟨f, e', m', x, b, l⟩ := flag_trim (fun e m => (h e m).1) e m
    exact ⟨f, by rw [drop_drop' l, ← x, ← b]; exact (h e' m').2⟩
  mark h := ⟨h.1.mark, by rw [mark_x.1, mark_x.2, drop_cons' h.1.2]; exact h.2⟩
theorem mine_up {ch n x} (h : mine o P k (drop n ch) x = true) : mine o P k ch x = true := by
  simp only [mine, Bool.and_eq_true, any_eq_true] at h ⊢; exact ⟨h.1, h.2.imp fun b u => ⟨mem_of_mem_drop u.1, u.2⟩⟩
theorem box_sub {d : Dk o P Hs nid hit} {box y} (h : y ∈ (d.setBox box).doc.words) : y ∈ d.doc.words ∨ ∃ e ∈ box, y ∈ (nid e.x).words := by
  simp only [mem_doc, Dk.setBox] at h ⊢; grind
theorem hasGap {d : D1 o P Hs} (i : InvG J1 k d) (x) : d.v.has (nid1 x) = true ↔ (∃ e ∈ d.v.box, e.x = x) ∧ ∀ b ∈ d.v.chain, hit1 o P Hs k b x = false := by
  simp only [View.has, View.held, any_eq_true, mem_filter, decide_eq_true_eq, nid1_inj _ _]
  exact ⟨fun ⟨e, ⟨m, z⟩, u⟩ => ⟨⟨e, m, u⟩, u ▸ first_zero.1 ((i.2 e m).1.1 ▸ z)⟩, fun ⟨⟨e, m, u⟩, z⟩ => ⟨e, ⟨m, (i.2 e m).1.1.trans (first_zero.2 (u ▸ z))⟩, u⟩⟩
theorem acc1_ok : AccOk (o := o) (P := P) (Hs := Hs) J1 true acc1 := fun k d x i => by
  unfold acc1; simp only []; rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, all_eq_true, Bool.not_eq_true']
  split <;> rename_i c <;> simp only [Bool.or_eq_true, any_eq_true, decide_eq_true_eq, nid1_inj _ _, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
  · refine ⟨(hasGap i x).trans (and_congr_left fun _ => ⟨fun ⟨e, m, u⟩ => u ▸ mine_up (i.2 e m).2, fun u => c.resolve_right (by simp [u])⟩), i, fun _ => .inl⟩
  · have l : learn k d.v.chain d.v.box x = d.v.box ++ [⟨x, d.v.chain.length, first k x d.v.chain⟩] :=
      ite_eq_right (by simpa only [any_eq_true, decide_eq_true_eq, nid1_inj _ _] using c.1)
    have i' : InvG J1 k (d.setBox (learn k d.v.chain d.v.box x)) := ⟨i.1, fun e m => by
      rw [Dk.setBox, l] at m; rcases mem_append.1 m with m | m
      · exact i.2 e m
      · cases mem_singleton.1 m; exact ⟨⟨rfl, Nat.le_refl _⟩, by simpa [Dk.setBox] using c.2⟩⟩
    refine ⟨(hasGap i' x).trans (and_congr_left fun _ => ⟨fun _ => c.2, fun _ => ⟨_, by rw [Dk.setBox, l]; exact mem_append_right _ mem_cons_self, rfl⟩⟩), i', fun y u => ?_⟩
    rcases box_sub u with u | ⟨e, m, u⟩
    · exact .inl u
    · rw [l] at m; rcases mem_append.1 m with m | m
      · exact .inl (mem_doc.2 (.inr (.inr (.inr (.inr (.inl ⟨e, m, u⟩))))))
      · cases mem_singleton.1 m; exact .inr ⟨trivial, by simpa [nid1, words_list, Doc.words] using u⟩
variable (o P Hs) in
def J2 (tr : Bool) (k : Acct → PK W) (ch : List (Blk W)) (e : Ent (sysG _ (nid2 (W := W)) fun _ _ _ => false)) : Prop :=
  e.dead ≤ e.born ∧ e.born ≤ ch.length ∧ (tr = true → e.dead = 0 → ∀ m : Note W, m.cm o = e.x.2 → ∀ b ∈ ch.drop (ch.length - e.born), hit1 o P Hs k b (e.x.1, m) = false)
theorem keeps2 {tr} : Keeps (J2 o P Hs tr) where
  trim h e m := by
    simp only [HostCore.trim, mem_map, mem_filter, decide_eq_true_eq] at m; obtain ⟨e, ⟨m, l⟩, rfl⟩ := m
    obtain ⟨a, b, c⟩ := h e m; rw [ite_eq_right (by omega)]
    exact ⟨a, by rw [length_drop]; omega, by rw [drop_drop' l]; exact c⟩
  mark h := by rw [Ent.mark, ite_eq_right (by simp)]; exact ⟨h.1, Nat.le_succ_of_le h.2.1, by rw [drop_cons' h.2.1]; exact h.2.2⟩
theorem leaf_sub {ch x} (h : mine o P k ch x = true) : x.2.cm o ∈ (idOf ch).words := by
  simp only [mine, Bool.and_eq_true, any_eq_true, contains_iff_mem, Blk.leaves, mem_flatMap, Body.leaves, mem_append, mem_map, mem_singleton] at h
  obtain ⟨-, b, m, y, u, g⟩ := h; refine ent_sub m u ?_
  simp only [dBody, words_list, words_dl, words_ws, flatMap_cons, mem_append, Doc.words, mem_flatMap, mem_cons]; grind
theorem acc2_ok {tr} (inj : tr = true → ∀ a b : Note W, a.cm o = b.cm o → a = b) : AccOk (o := o) (P := P) (Hs := Hs) (J2 o P Hs tr) false (acc2 tr) := fun k d x i => by
  unfold acc2; simp only []; split <;> rename_i c
  · refine ⟨?_, i, fun _ => .inl⟩
    simp only [Bool.or_eq_true, Option.any_eq_true, Bool.not_eq_true'] at c
    rcases c with ⟨e, -, b, u, c⟩ | c
    · exact ((Bool.and_eq_false_iff.2 (.inr (all_eq_false.2 ⟨b, mem_of_getElem? u, by simp [c]⟩)))).symm
    · simp [c]
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at c
  generalize g : (Option.map _ _).getD 0 = lo
  have lo' : lo ≤ d.v.chain.length ∧ ∀ b ∈ d.v.chain.drop (d.v.chain.length - lo), hit1 o P Hs k b x = false := by
    subst g; cases q : Option.filter _ _ with
    | none => simp
    | some e =>
      obtain ⟨q, t⟩ := Option.filter_eq_some_iff.1 q; have u : e.x = (x.1, x.2.cm o) := by simpa using find?_some q
      obtain ⟨-, a, b⟩ := i.2 e (mem_of_find?_eq_some q)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at t
      exact ⟨a, by have := b t.1 t.2 x.2 (by rw [u]); rw [u] at this; exact this⟩
  generalize q : first _ _ _ = h
  have hl := first_le (S := sysG _ nid1 (hit1 o P Hs)) (k := k) (x := x) (d.v.chain.take (d.v.chain.length - lo)); rw [q, length_take] at hl
  have z : h = 0 ↔ ∀ b ∈ d.v.chain, hit1 o P Hs k b x = false := by
    rw [← q, first_zero]; exact ⟨fun a b m => (mem_append.1 (by rw [take_append_drop]; exact m)).elim (a b) (lo'.2 b), fun a b m => a b (mem_of_mem_take m)⟩
  refine ⟨by rw [c.2, Bool.eq_iff_iff]; simp [z], ⟨i.1, fun e m => ?_⟩, fun y u => .inl ?_⟩
  · rcases mem_cons.1 m with rfl | m'
    · refine ⟨by simp only []; split <;> omega, Nat.le_refl _, fun t e n u b mb => ?_⟩
      cases inj t _ _ u; exact z.1 (by simp only [] at e; split at e <;> omega) b (mem_of_mem_drop mb)
    · exact i.2 e (mem_filter.1 m').1
  · rcases box_sub u with u | ⟨e, m, u⟩
    · exact u
    · rcases mem_cons.1 m with rfl | m'
      · exact mem_doc.2 (.inr (.inr (.inr (.inl (by simp [nid2, words_list, Doc.words] at u; exact u ▸ leaf_sub c.2)))))
      · exact mem_doc.2 (.inr (.inr (.inr (.inr (.inl ⟨e, (mem_filter.1 m').1, u⟩)))))
theorem wideG : (altG o P Hs).Wide := ⟨fun _ _ => id, fun _ _ => id⟩
theorem wideS : (altS o P Hs).Wide := by
  have p (x : Pack W) : (dPack x).words ⊆ (dPackS o P x).words := fun y => by
    simp only [dPack, dPackS, Doc.bag, Doc.words, words_list, flatMap_map, mem_flatMap, mem_append]; exact fun ⟨e, m, u⟩ => ⟨e, m, .inr u⟩
  refine ⟨p, fun x y u => ?_⟩
  show y ∈ (Doc.list (map (dPackS o P) x)).words
  rw [words_dl] at u; obtain ⟨e, m, u⟩ := mem_flatMap.1 u; rw [words_list, flatMap_map]; exact mem_flatMap.2 ⟨e, m, p e u⟩
end LedgerRules.HostCore
