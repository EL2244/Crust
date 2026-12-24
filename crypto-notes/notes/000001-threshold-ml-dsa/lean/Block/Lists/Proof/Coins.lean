import Block.Lists.Proof.Signer
import Block.Lists.Proof.Facts
import Common.Hops.Main
/-! # From the game that writes at each closing to the ideal signer behind the reduction -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function Finset BlockSigner
open IdealSigner (Oracle Output Fresh)
open Common.Hop (val play fixed_bind fixed_map fixed_pure chance_on comp_on under second)
open Moulin.Proof.OneKey (fixed_play fixed_second' fixed_via')
open scoped ENNReal
variable (F : Form) (D : KeySet) (R : Rule) (C : Caps)

abbrev Swapped := (z : Cell ⊕ Oracle) → Two (fun _ => Signs) Oracle.Answer z
def flip (G : Swapped) : Table | .inl z => G (.inr z) | .inr x => G (.inl x)
def Named (τ : Toss) (W : Written) (cs : List (Name × Signs)) : Prop := ∀ k x, cs.lookup (nameOf k x) = if τ.set x.1 = some k then W x else none
variable (G : Swapped)
def below (y : BlockSigner.Call ⊕ Cell) (u : Whole) : PMF (Two BlockSigner.Call.Reply (fun _ => Signs) y × Whole) :=
  fixed G (under (fun _ : Cell => Signs) (booked D R C) y u)
theorem below_sign (x u) : below D R C G (.inl x) u = sig D C R (fun z => flip G (.inl z)) x u :=
  (fixed_second' ..).trans (fixed_map ..)
attribute [local irreducible] sig
/-- No more inputs are written than coins were drawn. -/
def Few (W : Written) (cs : List (Name × Signs)) : Prop := {y | W y ≠ none}.encard ≤ (∑ k ∈ D.sets, cs.countP (·.1.2 = k) : ℕ)
variable {D R C G} in
theorem coins_le {τ : Toss} {k} {u : Whole} (key : u.2.1.key.isSome) (hk : k ∈ D.sets) (l : List Cell) (hl : ∀ x ∈ l, τ.set x.1 = some k)
    (Φ : Written → ℝ≥0∞) (Φ' : Written × Whole → ℝ≥0∞) : ∀ W cs (U : Finset Cell), Named τ W cs → Few D W cs → (∀ x ∈ l, W x = none → x ∈ U) →
    (∀ k', cs.countP (·.1.2 = k') + (if k' = k then #U else 0) ≤ C.coins k') →
    (∀ W' cs', Named τ W' cs' → Few D W' cs' → (∀ x, W' x = none ↔ W x = none ∧ x ∉ l) →
      (∀ k', cs'.countP (·.1.2 = k') ≤ cs.countP (·.1.2 = k') + if k' = k then #U else 0) → Φ W' ≤ Φ' (W', wc u cs')) →
    mean (fixed (flip G) (fill true l W)) Φ ≤ mean (lawWith (below D R C G) (coins (C.blocks D) k l W) (wc u cs)) Φ' := by
  induction l with
  | nil => intro W cs U n f _ _ H; exact (mean_pure ..).trans_le ((H W cs n f (by simp) fun _ => Nat.le_add_right ..).trans_eq (mean_pure ..).symm)
  | cons x l ih =>
    intro W cs U n f hU room H
    have hx := hl x List.mem_cons_self
    have ih := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [fill, coins]
    by_cases c : W x = none
    · have free : cs.lookup (nameOf k x) = none := by rw [n, if_pos hx, c]
      have pos := card_erase_add_one (hU x List.mem_cons_self c)
      have lt : cs.countP (·.1.2 = k) < C.coins k := by have := room k; rw [if_pos rfl] at this; omega
      have more (p : Signs) (k') : (cs ++ [(nameOf k x, p)]).countP (·.1.2 = k') = cs.countP (·.1.2 = k') + if k' = k then 1 else 0 := by
        simp only [List.countP_append, List.countP_singleton, nameOf, decide_eq_true_eq, eq_comm (a := k)]
      have few : {y | W y ≠ none}.encard < C.blocks D :=
        f.trans_lt (Nat.cast_lt.2 (sum_lt_sum (fun k' _ => le_self_add.trans (room k')) ⟨k, hk, lt⟩))
      rw [if_pos c, if_pos (And.intro c few), if_pos rfl, mean_lawWith_call_seq, below_sign, sig_coin D R C _ (nameOf k x) (wc u cs) ⟨key, free, hk, lt⟩,
        mean_map, fixed_bind, mean_bind]
      refine (congrArg (mean · _) (PMF.bind_pure _)).trans_le (mean_mono _ fun p _ => ih _ (cs ++ [(nameOf k x, p)]) (U.erase x) (fun k' y => ?_) ?_
        (fun y hy e => ?_) (fun k' => ?_) fun W' cs' a f' b d => H W' cs' a f' (fun y => ?_) fun k' => (d k').trans ?_)
      · rw [List.lookup_append, n]
        by_cases e : nameOf k' y = nameOf k x
        · obtain ⟨rfl, rfl⟩ := nameOf_inj e; simp [hx, c]
        · have : y = x → τ.set y.1 ≠ some k' := fun d s => e (by rw [d, hx] at s; cases s; rw [d])
          rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]
          by_cases d : y = x
          · simp [this d]
          · simp [update_of_ne d]
      · refine (Set.encard_le_encard (t := insert x {y | W y ≠ none}) fun y hy => (Classical.em (y = x)).imp_right fun d => by
          rwa [Set.mem_setOf_eq, update_of_ne d] at hy).trans ((Set.encard_insert_le ..).trans ((add_le_add f le_rfl).trans_eq ?_))
        simp only [more, sum_add_distrib, sum_ite_eq', if_pos hk]; push_cast; rfl
      · have d : y ≠ x := fun d => by rw [d, update_self] at e; cases e
        exact mem_erase.2 ⟨d, hU y (List.mem_cons_of_mem _ hy) ((update_of_ne d ..).symm.trans e)⟩
      · have := room k'; rw [more]; split_ifs at this ⊢ <;> omega
      · rw [b]; by_cases d : y = x
        · subst d; simp
        · simp [update_of_ne d, d]
      · rw [more]; split_ifs <;> omega
    · rw [if_neg c, if_neg fun d => c d.1]
      refine ih W cs U n f (fun y hy => hU y (List.mem_cons_of_mem _ hy)) room fun W' cs' a f' b d => H W' cs' a f' (fun y => ?_) d
      rw [b]; by_cases d : y = x
      · subst d; simp [c]
      · simp [d]

structure Inv (τ : Toss) (W : Written) (cs : List (Name × Signs)) : Prop where
  sets : ∀ sid, ∀ k ∈ τ.set sid, τ.kept ∧ k ∈ D.sets
  vowed : ∀ sid j, (τ.vowed sid j).isSome → (τ.set sid).isSome
  written : ∀ x, W x ≠ none → (τ.set x.1).isSome
  names : Named τ W cs
  few : Few D W cs
  closed : ∀ sid i, ∀ L ∈ τ.held sid i, ∀ m ∈ τ.total sid L, W (sid, m) ≠ none
  room : ∃ O : Finset (ℕ × Entries), (∀ a ∈ O, (τ.set a.1).isSome) ∧ (∀ sid i, ∀ L ∈ τ.held sid i, τ.total sid L = none → (sid, L) ∈ O) ∧
    ∀ k, cs.countP (·.1.2 = k) + #(O.filter fun a => τ.kind a.1 = k) ≤ τ.count k
  cap : ∀ k, τ.count k ≤ C.coins k
variable {D C} {τ : Toss} {W : Written} {cs : List (Name × Signs)} {sid : ℕ} {j : Party}
theorem set_kind (h : (τ.set sid).isSome) : τ.set sid = some (τ.kind sid) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h; rw [Toss.kind, e]; rfl
theorem Inv.vow (I : Inv D C τ W cs) {k c} (h : τ.Vows sid j D k) (b : ¬ Bad (.vow sid k j) (some c) τ) : Inv D C (τ.vow sid j k c) W cs := by
  have same (s) (e : (τ.set s).isSome) : (τ.vow sid j k c).set s = τ.set s := by
    by_cases d : s = sid
    · subst d; rw [set_kind e, h.2.2.1 _ (set_kind e)]; exact update_self ..
    · exact update_of_ne d ..
  have tot (s i L) (hL : L ∈ τ.held s i) : (τ.vow sid j k c).total s L = τ.total s L := Toss.total_vow h.2.2.2 fun e d => b ⟨i, L, e ▸ hL, d⟩
  obtain ⟨O, o1, o2, o3⟩ := I.room
  refine ⟨fun s κ e => ?_, fun s i e => ?_, fun x e => by rw [same _ (I.written x e)]; exact I.written x e, fun κ x => ?_, I.few,
    fun s i L hL m e => I.closed s i L hL m (tot s i L hL ▸ e), ⟨O, fun a ha => by rw [same _ (o1 a ha)]; exact o1 a ha,
      fun s i L hL e => o2 s i L hL (tot s i L hL ▸ e), fun κ => ?_⟩, I.cap⟩
  · by_cases d : s = sid
    · subst d; obtain rfl : k = κ := Option.some.inj ((update_self s _ τ.set).symm.trans e); exact ⟨h.1, h.2.1⟩
    · exact I.sets s κ ((update_of_ne d ..).symm.trans e)
  · by_cases d : s = sid
    · subst d; exact Option.isSome_iff_exists.2 ⟨k, update_self ..⟩
    · simp only [Toss.vow, update_of_ne d] at e ⊢; exact I.vowed s i e
  · rw [I.names]
    by_cases e : W x = none
    · simp only [e, ite_self]
    · rw [same _ (I.written x e)]
  · rw [filter_congr (q := fun a => τ.kind a.1 = κ) fun a ha => by rw [Toss.kind, same _ (o1 a ha)]; rfl]; exact o3 κ
theorem Inv.hold (I : Inv D C τ W cs) {L} (h : τ.Holds sid j L C) : Inv D C (τ.hold sid j L) W cs := by
  have cases {s i L'} (e : L' ∈ (τ.hold sid j L).held s i) : (s = sid ∧ i = j ∧ L' = L) ∨ L' ∈ τ.held s i := by
    by_cases d : s = sid
    · subst d
      by_cases c : i = j
      · subst c; simp only [Toss.hold, update_self, Option.mem_def, Option.some.injEq] at e; exact .inl ⟨rfl, rfl, e.symm⟩
      · simp only [Toss.hold, update_self, update_of_ne c] at e; exact .inr e
    · simp only [Toss.hold, update_of_ne d] at e; exact .inr e
  obtain ⟨O, o1, o2, o3⟩ := I.room
  refine ⟨I.sets, I.vowed, I.written, I.names, I.few, fun s i L' e m t => ?_, ⟨insert (sid, L) O, fun a ha => ?_, fun s i L' e t => ?_, fun κ => ?_⟩, fun κ => ?_⟩
  · rcases cases e with ⟨rfl, rfl, rfl⟩ | e
    · exact nomatch (Toss.total_open h.2.1 h.1.2).symm.trans t
    · exact I.closed s i L' e m t
  · rcases mem_insert.1 ha with rfl | ha
    exacts [I.vowed _ _ h.1.1, o1 a ha]
  · rcases cases e with ⟨rfl, rfl, rfl⟩ | e
    exacts [mem_insert_self .., mem_insert_of_mem (o2 s i L' e t)]
  · have := o3 κ
    change _ + #((insert (sid, L) O).filter fun a => τ.kind a.1 = κ) ≤ update τ.count _ _ κ
    rw [update_apply]
    by_cases c : τ.Held sid L
    · obtain ⟨i, hi⟩ := id c
      rw [insert_eq_of_mem (o2 _ i L hi (Toss.total_open h.2.1 h.1.2)), if_pos c]
      split_ifs with e
      exacts [e ▸ this, this]
    rw [filter_insert, if_neg c]
    by_cases e : τ.kind sid = κ
    · subst e; have := card_insert_le (sid, L) (O.filter fun a => τ.kind a.1 = τ.kind sid); simp only [if_true]; omega
    · rwa [if_neg e, if_neg (Ne.symm e)]
  · change update τ.count _ _ κ ≤ _
    rw [update_apply]; split_ifs with e c
    exacts [e ▸ I.cap _, e ▸ h.2.2.resolve_left c, I.cap κ]
abbrev left : Back (Whole × Written) := fun y z => fixed (flip G) (mid D C R true y z)
abbrev right : Back (Written × Whole) := fun y z => fixed G (Law.nest (simulated (C.blocks D)) (under (fun _ : Cell => Signs) (booked D R C)) y z)
theorem mean_right (y W u) (Φ) : mean (right (D := D) (C := C) R G y (W, u)) Φ =
    mean (lawWith (below D R C G) (simulated (C.blocks D) y W) u) fun r => Φ (r.1.1, r.1.2, r.2) := by
  simp only [right, Law.nest, fixed_map, fixed_serve, mean_map]; rfl
def Tied (z : (Toss × Whole × Written) × Prop) (z' : (Toss × Written × Whole) × Prop) : Prop := ¬ z.2 ∧ ∃ cs,
  z'.1 = (z.1.1, z.1.2.2, wc z.1.2.1 cs) ∧ Inv D C z.1.1 z.1.2.2 cs ∧ Keyed z.1.1 z.1.2.1.2.1
variable {R G} in
theorem shows_le (I : Inv D C τ W cs) {u : Whole} (K : Keyed τ u.2.1) (h : τ.Hides sid j) {m m' : Prop} (l : ¬ m) (Φ Φ')
    (H : ∀ r z z', Tied (D := D) (C := C) z z' → Φ (r, z) ≤ Φ' (r, z')) :
    shows (left (D := D) (C := C) R G) (u, W) m τ sid j Φ ≤ shows (right (D := D) (C := C) R G) (W, wc u cs) m' τ sid j Φ' := by
  have st := set_kind (I.vowed _ _ h.1)
  obtain ⟨kept, adm⟩ := I.sets _ _ st
  obtain ⟨O, o1, o2, o3⟩ := I.room
  refine mean_mono _ fun x _ => ?_
  let N := (τ.closers sid j).image fun i => (sid, (τ.held sid i).getD fun _ => none)
  have mem {a} : a ∈ N ↔ a.1 = sid ∧ ∃ i, a.2 ∈ τ.held sid i ∧ τ.Reads sid j a.2 ∧ ((τ.reveal sid j x).total sid a.2).isSome := by
    refine mem_image.trans ⟨fun ⟨i, hi, e⟩ => ?_, fun ⟨e, i, a, r⟩ => ⟨i, (Toss.mem_closers x).2 ⟨_, a, r⟩, by rw [Option.mem_def.1 a, ← e]; rfl⟩⟩
    obtain ⟨L, a, r⟩ := (Toss.mem_closers x).1 hi
    rw [Option.mem_def.1 a] at e; subst e; exact ⟨rfl, i, a, r⟩
  have sub : N ⊆ O.filter fun a => τ.kind a.1 = τ.kind sid := fun ⟨_, L⟩ ha => by
    obtain ⟨rfl, i, a, r, -⟩ := mem.1 ha
    exact mem_filter.2 ⟨o2 _ i L a (Toss.total_open r h.2), rfl⟩
  let U := N.image fun a => (sid, ((τ.reveal sid j x).total sid a.2).getD 0)
  have len : #U ≤ #N := card_image_le
  rw [mean_right]
  simp only [left, mid, simulated, fixed_map, mean_map, mean_lawWith_map]
  refine coins_le (τ := τ) (K kept).1 adm _ (fun y hy => (Toss.mem_closing.1 hy).1 ▸ st) _ _ W cs U I.names I.few (fun y hy _ => by
      obtain ⟨e, i, L, a, r, t⟩ := Toss.mem_closing.1 hy
      exact mem_image.2 ⟨(sid, L), mem.2 ⟨rfl, i, a, r, by rw [t]; rfl⟩, by rw [t, ← e]; rfl⟩) (fun κ => by
      have := card_le_card sub; have := o3 κ; have := I.cap κ
      change _ + (if κ = τ.kind sid then _ else _) ≤ _
      split_ifs with e
      · subst e; omega
      · omega) fun W' cs' a f b d => H _ _ _ ⟨l, cs', rfl,
      ⟨I.sets, I.vowed, fun y e => ?_, a, f, fun s i L hL t e => ?_, ⟨O \ N, fun a ha => o1 a (mem_sdiff.1 ha).1, fun s i L hL e => ?_, fun κ => ?_⟩, I.cap⟩, K⟩
  · by_cases c : W y = none
    · have : y ∈ _ := by_contra fun n => e ((b y).2 ⟨c, n⟩)
      rw [(Toss.mem_closing.1 this).1]; exact I.vowed _ _ h.1
    · exact I.written y c
  · intro c
    obtain ⟨c1, c2⟩ := (b _).1 c
    by_cases r : s = sid ∧ τ.Reads sid j L
    · obtain ⟨rfl, r⟩ := r; exact c2 (Toss.mem_closing.2 ⟨rfl, i, L, hL, r, e⟩)
    · exact I.closed s i L hL t ((Toss.total_off (fun d c => r ⟨d, c⟩) x).symm.trans e) c1
  · refine mem_sdiff.2 ⟨?_, fun c => ?_⟩
    · by_cases r : s = sid ∧ τ.Reads sid j L
      · obtain ⟨rfl, r⟩ := r; exact o2 _ _ L hL (Toss.total_open r h.2)
      · exact o2 _ _ L hL ((Toss.total_off (fun d c => r ⟨d, c⟩) x).symm.trans e)
    · obtain ⟨rfl, -, -, -, t⟩ := mem.1 c
      rw [e] at t; cases t
  · have := d κ; have := o3 κ
    change _ + #((O \ N).filter fun a => τ.kind a.1 = κ) ≤ τ.count κ
    by_cases e : κ = τ.kind sid
    · subst e
      have : (O \ N).filter (fun a => τ.kind a.1 = τ.kind sid) = (O.filter fun a => τ.kind a.1 = τ.kind sid) \ N := by
        ext a; simp only [mem_filter, mem_sdiff]; tauto
      rw [this, card_sdiff_of_subset sub]
      have := card_le_card sub
      simp only [if_true] at *; omega
    · have := card_le_card (filter_subset_filter (fun a => τ.kind a.1 = κ) (sdiff_subset (s := O) (t := N)))
      simp only [e, if_false] at *; omega
theorem peek_at (g : Table) (W x) : fixed g (peek W x) = .pure ((W x).getD (g (.inr x))) := by unfold peek; cases W x <;> rfl
theorem tied_step (x : Call) (z z') (Φ : _ → ℝ≥0∞) (Φ' : _ → ℝ≥0∞) (dead : ∀ r z, z.2 → Φ (r, z) = 0) (T : Tied (D := D) (C := C) z z')
    (H : ∀ r z z', Tied (D := D) (C := C) z z' → Φ (r, z) ≤ Φ' (r, z')) :
    mean (top D C (left (D := D) (C := C) R G) x z) Φ ≤ mean (top D C (right (D := D) (C := C) R G) x z') Φ' := by
  obtain ⟨⟨τ, u, W⟩, m⟩ := z
  obtain ⟨_, m'⟩ := z'
  obtain ⟨l, cs, rfl, I, K⟩ := T
  dsimp only at l I K ⊢
  have same (r) := H r ((τ, u, W), m) ((τ, W, wc u cs), m') ⟨l, cs, rfl, I, K⟩
  cases x with
  | sign x =>
    by_cases hx : Passed x
    swap; · obtain ⟨r, e⟩ := top_refused (D := D) (C := C) hx; rw [e, e]; exact same r
    rw [top_sign _ _ _ _ hx, top_sign _ _ _ _ hx, mean_right]
    simp only [left, mid, simulated, fixed_map, mean_map, mean_lawWith_map, lawWith_call, fixed_signer, below_sign,
      sig_coins D R C _ x u cs hx.1 fun _ _ _ e => (hx.2 _ _ _ e).elim]
    refine mean_mono _ fun r hr => H _ _ _ ⟨l, cs, rfl, ?_, sig_keyed D R C _ x K r hr⟩
    cases x <;> first | exact I | exact { I with sets := fun s k e => ⟨.inl (I.sets s k e).1, (I.sets s k e).2⟩ }
  | G x =>
    rw [top_G, top_G, mean_right]
    simp only [left, mid, simulated, fixed_map, mean_map, mean_lawWith_map, peek_at, mean_pure]
    refine (same _).trans_eq ?_
    cases W x
    · simp only [Option.elim, lawWith_call]; exact (mean_pure (G (.inl x), wc u cs) fun r => Φ' (r.1, (τ, W, r.2), m')).symm
    · simp only [Option.elim, lawWith_pure, mean_pure]; rfl
  | vow sid k j =>
    rw [top_vow, top_vow]; split_ifs with h
    swap; · exact same _
    refine mean_mono _ fun c _ => ?_
    by_cases b : Bad (.vow sid k j) (some c) τ
    · rw [dead _ _ (Or.inr b)]; exact zero_le
    · exact H _ _ _ ⟨fun d => d.elim l b, cs, rfl, I.vow h b, K⟩
  | hold sid j L =>
    rw [top_hold, top_hold]; split_ifs with h
    exacts [shows_le (I.hold h) K h.1 l _ _ H, same _]
  | fall sid j =>
    rw [top_fall, top_fall]; split_ifs with h
    exacts [shows_le I K h l _ _ H, same _]
  | block sid j file a =>
    rw [top_block, top_block]
    rcases e : τ.ready sid j with _ | t
    · exact same _
    obtain ⟨L, hL, tot⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_left_eq_some.1 e).2
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (I.closed sid j L hL t tot)
    have look : cs.lookup (nameOf (τ.kind sid) (sid, t)) = some p := by
      rw [I.names, if_pos (set_kind (I.written (sid, t) (by rw [hp]; nofun))), hp]
    simp only [Option.elim]
    rw [mean_right, make_mid]
    simp only [simulated, mean_lawWith_map, lawWith_call, below_sign, peek_at, mean_pure, hp, Option.getD_some]
    rw [show wc u cs = wc (wc u [(nameOf (τ.kind sid) (sid, t), p)]) cs from rfl, sig_coins D R C _ _ _ cs (fun _ e => by cases e) fun _ _ _ e => by
      cases e; rw [look]; simp [wc], mean_map]
    refine mean_mono _ fun r hr => ?_
    refine H _ (({ τ with used := insert sid τ.used }, r.2, W), m) (({ τ with used := insert sid τ.used }, W, wc r.2 cs), m') ⟨l, cs, rfl, ?_, ?_⟩
    · exact ⟨I.sets, I.vowed, I.written, I.names, I.few, I.closed, I.room, I.cap⟩
    exact sig_keyed D R C _ (.block _ file a) (τ := τ) (u := wc u [(nameOf (τ.kind sid) (sid, t), p)]) K r hr
theorem inv_empty : Inv D C .empty (fun _ => none) [] :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (h rfl).elim, fun _ _ => (ite_self _).symm, by simp [Few], fun _ _ _ h => (nomatch h),
    ⟨∅, fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => le_rfl⟩, fun _ => Nat.zero_le _⟩
variable (D C) in
theorem coins_step (new) (A : Adversary) : (midGame D C F R true new).chance A ≤ (F.game D R C new).chance ((reduction D C).run A) := by
  refine le_trans ?_ (booked_le F D R C new _)
  rw [comp_on, midGame, chance_on, chance_on, ← Hop.tables.1 _ _ _ _ _ both (laws (fun _ : Cell => unif Signs) Oracle.law) Sum.swap
    (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective fun z => by cases z <;> exact PMF.map_id _]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_add _ (d := 0) fun G => ?_).trans_eq (add_zero _))
  rw [fixed_via' G (flip G) fun z => by cases z <;> rfl, mid_val, add_zero]
  refine le_of_le_of_eq ?_ ((fixed_play ..).trans (fixed_key G (fun s => ((), (Toss.empty, fun _ => none), s, State.empty, Book.empty)) _)).symm
  refine mean_mono _ fun s _ => ?_
  have e := lawWith_abs (h := top D C (right (D := D) (C := C) R G))
    (h' := fun x z => fixed G (Law.nest (stacked D C (simulated (C.blocks D))) (under (fun _ : Cell => Signs) (booked D R C)) x z))
    (fun z => ((z.1.1, z.1.2.1), z.1.2.2)) (fun x z => by
      rw [← fixed_marked, marked, stacked, Law.nest, stacked, serve_map, serve_serve_pair]
      simp only [fixed_map, PMF.map_comp]; rfl) (A ()) ((.empty, fun _ => none, s, .empty, .empty), False)
  refine le_of_le_of_eq ?_ ((mean_map ..).symm.trans (congrArg (mean · fun r => fixed G (second (judged F new r.1 r.2.2)) true) e))
  refine (val_count (c := fun _ => false) (fin' := fun o z => fixed (fun z => flip G (.inl z)) (judged F new o z.1.2.2) true)
    (fun _ z z' e => Tied (D := D) (C := C) z z' ∧ e = 0) (·.2) (fun _ _ => PMF.coe_le_one _ _) (top_stays D C _) (fun _ _ => midLast_lost F _ new _)
    ?_ (fun x _ z z' _ Φ Φ' _ dead ⟨T, e⟩ H => le_add_right (tied_step R G x z z' Φ Φ' dead T fun r a b t => (H r a b 0 ⟨t, rfl⟩).trans_eq (add_zero _)))
    _ 0 ((.empty, (s, .empty, .empty), fun _ => none), False) ((.empty, fun _ => none, s, .empty, .empty), False) 0 (calls_none _) ⟨⟨id, [], rfl, inv_empty, False.elim⟩, rfl⟩).trans
      ((add_zero _).trans_le (le_of_eq ?_))
  · rintro o - z ⟨_, m⟩ _ ⟨⟨l, cs, rfl, -⟩, -⟩
    rw [midLast_live F _ new o l]; refine le_add_right (le_of_eq ?_)
    cases F <;> rfl
  · exact congrArg (mean _) (funext fun r => congrArg (· true) (fixed_second' ..).symm)
end BlockLists
