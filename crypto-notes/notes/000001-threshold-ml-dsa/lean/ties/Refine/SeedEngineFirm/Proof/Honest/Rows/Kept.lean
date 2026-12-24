import Refine.SeedEngineFirm.Proof.Honest.Rows.Same
import Refine.SeedEngineFirm.Proof.Mirror.Keeps
/-! # Honest runs: the steps keep points as functions of the memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing now_eq)
variable {aes : Cipher} {k : keys.Keys} {names : List Bytes} {P Q : Plan} {d : ℕ} {m : Mem} {S : ℕ → Prop} {x y : Member}

theorem Single.old (F : FirmOk Q) (E : Extends P Q d) (hd : d ≤ rounds Q) (F' : FirmOk P) (O : Single P) : Single Q := by
  have le {p} (h : p < Q.steps.val.length) := h.trans_le E.earlier.2.1.length_le
  have D := older_grow F F' E hd
  refine ⟨fun p hp q hq o ho e => O.kept p (le hp) q (le hq) o (Safe.step_old E hp ▸ ho) (Safe.step_old E hq ▸ e),
    fun p hp q hq o ho e => O.replies p (le hp) q (le hq) o (Safe.step_old E hp ▸ ho) (Safe.step_old E hq ▸ e),
    fun p hp u hu => Safe.shown_old E ((place_wires F.toFramed hp).2.2 u hu).1 ▸ O.given p (le hp) u (Safe.step_old E hp ▸ hu),
    fun z z' r r' p a b => O.checks z z' (D.ring r) (D.ring r') p (D.test r.1 _ ▸ a) (D.test r'.1 _ ▸ b)⟩
theorem held_old (F : FirmOk Q) (F' : FirmOk P) (E : Extends P Q d) {w} (hw : w < Q.nodes.val.length) : heldBits P w = heldBits Q w := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 F'.kind.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 F.kind.1
  have small {R : Plan} (F : FirmOk R) (hw : w < R.nodes.val.length) : ¬ FromSmall R w := fun ⟨r, a, c, u⟩ => by
    simpa [Probed, u] using (firmMirrored_holds R F).draws.2 w r a hw c
  have ring := F.rings.2 _ (node_eq hw ▸ List.getElem_mem hw)
  unfold heldBits
  rw [Safe.node_old E hw]
  split
  · rename_i n e
    rw [if_neg (small F' (hw.trans_le E.earlier.1.length_le)), if_neg (small F hw)]
    rcases (E.kinds.1.fixed a ha b hb).2.1 with c | c
    · simp [held, checkBits, F.kind.2.2.2.1, F'.kind.2.2.2.1, ha, hb, c, E.runs.2.2.2.1]
    · simp [e, FirmRing, PlainRing, ShortRing, firmBits, hb, c] at ring
      omega
  all_goals rfl
/-- The memory in the room of a later plan. -/
def roomOf (Q : Plan) (m : Mem) : Mem :=
  let upTo (n : ℕ) (v : ℕ → Vec) (i : ℕ) : Vec := if i < n then v i else .none
  ⟨upTo Q.nodes.val.length m.points, upTo Q.nodes.val.length m.values, upTo Q.publics.val.length m.publics, upTo Q.steps.val.length m.handed, []⟩
theorem le_room : Le Q m (roomOf Q m) := ⟨fun _ h _ => if_pos h, fun _ h _ => if_pos h⟩
theorem Func.room (F : FirmOk Q) (F' : FirmOk P) (E : Extends P Q d) (O : Single P) (h : Func aes k names Q m fun p => (step Q p).round.val ≤ d) :
    Func aes k names P (roomOf Q m) fun p => (step P p).round.val ≤ d := by
  have old {w} (t : ((roomOf Q m).points w).There) : w < Q.nodes.val.length := by_contra fun c => t (if_neg c)
  have old' {u} (t : ((roomOf Q m).publics u).There) : u < Q.publics.val.length := by_contra fun c => t (if_neg c)
  have pt {w} (h : w < Q.nodes.val.length) : (roomOf Q m).points w = m.points w := if_pos h
  have pu {w} (h : w < Q.publics.val.length) : (roomOf Q m).publics w = m.publics w := if_pos h
  have h' := h.more F.toFramed (S' := fun p => (step Q p).round.val ≤ d) le_room (fun _ => id) (fun w hw _ _ _ n t => absurd (pt hw ▸ t) n)
    (fun p hp _ _ o ho _ _ n t => absurd (pt (old t) ▸ t) n) (fun w hw _ n t => absurd (pt hw ▸ t) n)
    (fun p hp u hu _ => pu ((place_wires F.toFramed hp).2.2 u hu).1 ▸ h.replies p hp u hu) fun u hu _ => .inl (pu hu)
  have le {p} (h : p < Q.steps.val.length) := h.trans_le E.earlier.2.1.length_le
  refine ⟨fun w _ r a e t => ?_, fun p hp a ha o ho u hu t => ?_, fun w _ l t => ?_, fun p hp u hu => ⟨fun t => ?_, fun r => ?_⟩, fun u _ t g => ?_⟩
  · have n := Safe.node_old E (old t)
    have N := (F.nodes w (old t)).2.2.2.2
    rw [← n, e] at N
    rw [h'.drawn w (old t) r a (n ▸ e) t, drawnAt, drawnAt, n, Safe.region_old E N.1, held_old F F' E (old t), E.runs.2.2.1]
  · obtain ⟨s, hs, e⟩ := (online_of F E.runs.2.1).shown _ (old t) (Safe.node_old E (old t) ▸ ((place_wires F'.toFramed hp).2.1 o ho).2)
    obtain ⟨q, hq, rfl⟩ := exists_step hs
    obtain ⟨o', e', e⟩ := Option.map_eq_some_iff.1 e
    obtain rfl := O.kept p hp q (le hq) o ho (Safe.step_old E hq ▸ UScalar.eq_of_val_eq e ▸ e')
    rw [Safe.step_old E hq] at ha ho hu ⊢
    exact h'.kept p hq a ha o ho u hu t
  · rw [Safe.node_old E (old t)] at l ⊢
    exact h'.sums w (old t) l t
  · obtain ⟨q, hq, v, hv, e⟩ := h'.others _ (old' t) t (Safe.shown_old E (old' t) ▸ O.given p hp u hu)
    obtain rfl := O.replies p hp q (le hq) u hu (Safe.step_old E hq ▸ UScalar.eq_of_val_eq e ▸ hv)
    rw [Safe.step_old E hq] at hu ⊢
    exact (h'.replies p hq u hu).1 t
  · have hq := Safe.step_new E hp r
    rw [Safe.step_old E hq] at hu r
    exact (h'.replies p hq u hu).2 r
  · obtain ⟨q, hq, v, hv, e⟩ := h'.others _ (old' t) t (Safe.shown_old E (old' t) ▸ g)
    exact ⟨q, le hq, v, Safe.step_old E hq ▸ hv, e⟩
theorem func_foldl {α : Type} (f : Mem → α → Mem) (l : List α) (h : ∀ m, ∀ a ∈ l, Func aes k names P m S → Func aes k names P (f m a) S ∧ Le P m (f m a))
    (m : Mem) (h0 : Func aes k names P m S) : Func aes k names P (l.foldl f m) S ∧ Le P m (l.foldl f m) :=
  List.foldlRecOn (motive := fun a => Func aes k names P a S ∧ Le P m a) l f ⟨h0, .refl⟩ fun a q b hb => (h a b hb q.1).imp_right q.2.trans
theorem Func.masks (F : FirmOk P) (h : Func aes k names P m S) (a) :
    Func aes k names P (masksOn aes k names P a m) S ∧ Le P m (masksOn aes k names P a m) :=
  func_foldl _ _ (fun _ _ _ h => h.drawnOn F fun _ h => h.2.2.2) m h
theorem masks_handed (a) : (masksOn aes k names P a m).handed = m.handed :=
  List.foldlRecOn (motive := fun a : Mem => a.handed = m.handed) _ _ rfl fun _ h _ _ => h

/-- What holds in all states of a run. -/
structure Live (k : keys.Keys) (x : Member) : Prop extends Base k x where
  phase : x.phase = .Working ∨ x.phase = .Closed
  stage : x.stage = .Ready ∧ x.sent.length = x.done + 1 ∨ x.stage = .Sent ∧ x.sent.length = x.done + 2 ∧ x.done < rounds x.plan
  views : x.views.length = x.done + 1 ∧ x.done ≤ rounds x.plan
  waits : ∀ l ∈ x.waiting, ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op
  handed : ∀ p, x.mem.handed p = .none
  rings : ∀ u ∈ x.works, IsRing x.plan (u.check, u.ring)
  names : ∃ s : Slice (Array U8 64#usize), s.val.map (bytes ·.val) = x.names
/-- The points of x are functions of its memory. -/
abbrev Pure (aes : Cipher) (k : keys.Keys) (x : Member) (m : Mem) : Prop := Func aes k x.names x.plan m fun p => (step x.plan p).round.val ≤ x.done
theorem no_set (B : Base k x) {w} (hw : w < x.plan.nodes.val.length) : ∀ U, (node x.plan w).op ≠ .OfSet U :=
  ((online_of B.firm B.run).wires _ (node_eq hw ▸ List.getElem_mem hw)).2.1
theorem form_func (L : Live k x) (h : Pure aes k x x.mem) : Pure aes k x x.form.mem ∧ Le x.plan x.mem x.form.mem := by
  refine List.foldlRecOn (motive := fun a : Mem × List ℕ => Pure aes k x a.1 ∧ Le x.plan x.mem a.1) _ _ ⟨h, .refl⟩ fun a q w hw => ?_
  obtain ⟨a1, a2⟩ := L.waits _ (Safe.bang_sub hw).2 w hw
  split
  · exact (q.1.formed L.firm.toFramed a1 a2 (no_set L.toBase a1) ‹_›).imp_right q.2.trans
  · exact q
theorem form_waits (L : Live k x) : ∀ l ∈ x.form.waiting, ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op := by
  intro l hl w hw
  rcases List.mem_or_eq_of_mem_set hl with c | rfl
  · exact L.waits l c w hw
  · revert w
    refine List.foldlRecOn (motive := fun a : Mem × List ℕ => ∀ w ∈ a.2, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op) _ _ nofun fun a q w hw => ?_
    split
    · exact q
    · exact fun u hu => (List.mem_append.1 hu).elim (q u) fun c => List.mem_singleton.1 c ▸ L.waits _ (Safe.bang_sub hw).2 w hw
theorem after_func (L : Live k x) (O : Single x.plan) (hd : x.done < rounds x.plan) (h : Pure aes k x x.mem) {reply}
    (ok : ∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome) :
    (Func aes k x.names x.plan (x.afterPlaces reply) fun p => (step x.plan p).round.val ≤ x.done + 1) ∧ Le x.plan x.mem (x.afterPlaces reply) ∧
      (x.afterPlaces reply).handed = x.mem.handed := by
  have mem {p : ℕ} := L.firm.mem_places (r := x.done + 1) (by omega) hd (p := p)
  have so := L.firm.places_sorted (r := x.done + 1) (by omega) hd
  rw [Member.afterPlaces, List.takeWhile_eq_self_iff.2 fun i hi => ok i (List.mem_range.1 hi)]
  have eq (i) : ∃ b, x.openedAt reply i = Party.opened (step x.plan (places x.plan (x.done + 1))[i]!) x.me b := ⟨_, rfl⟩
  generalize places x.plan (x.done + 1) = l at *
  suffices ∀ n ≤ l.length, let m := (List.range n).foldl (fun m i => shows x.plan l[i]! ((x.openedAt reply i).getD default).1 m) x.mem
      (Func aes k x.names x.plan m fun p => (step x.plan p).round.val ≤ x.done ∨ p ∈ l.take n) ∧ Le x.plan x.mem m ∧ m.handed = x.mem.handed from
    (this _ le_rfl).imp_left (·.congr fun p hp => by rw [List.take_length, mem]; omega)
  intro n hn
  induction n with
  | zero => exact ⟨h.congr (by simp), .refl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih (by omega)
    have at' := mem.1 (bang_mem hn)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (ok n hn)
    obtain ⟨a', b', c'⟩ := a.shows L.firm L.run O at'.1 (e := e.1) (fun q => q.elim (by omega) fun q => by
      obtain ⟨i, hi, q⟩ := List.getElem_of_mem q
      rw [List.length_take] at hi
      rw [List.getElem_take, bang hn] at q
      exact (List.pairwise_iff_getElem.1 so i n _ _ (by omega)).ne q)
      ((Batch.Proof.Safe.opened_facts (L.firm.steps _ at'.1) ((eq n).choose_spec ▸ he)).1 (Safe.has_public L.firm at'.1)).there
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, he]
    exact ⟨a'.congr fun p _ => by rw [List.take_add_one, List.getElem?_eq_getElem hn, bang hn, or_assoc, List.mem_append]; simp, b.trans b', c'.trans c⟩
/-- The places of a test. -/
theorem whole_place (F : FirmOk P) (r : P.run = true) {z} (R : IsRing P z) {p} (hp : p ∈ wholeIn (testAt P z.1 z.2)) : let s := step P p
    p < P.steps.val.length ∧ s.form = none ∧ s.senders = P.parties.preparers ∧ s.ring = (testAt P z.1 z.2).ring ∧ s.packed = none ∧
      ¬ IsList s ∧ ¬ IsBare P p ∧ s.ring ≠ .Bit ∧ s.round.val < (tallies P)[z.1]!.commit.val := by
  have T := R.test F
  have O := online_of F r
  obtain ⟨a, b, c, e, f⟩ : p < P.steps.val.length ∧ (step P p).form = none ∧ (step P p).senders = P.parties.preparers ∧
      (step P p).ring = (testAt P z.1 z.2).ring ∧ (step P p).round.val < (tallies P)[z.1]!.commit.val := by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hp
      have len : l < (testAt P z.1 z.2).blocks.val.length := by simpa [(Safe.test_facts T).2.1] using hl
      obtain ⟨⟨a, b, c, -⟩, e⟩ := T.levels l len
      have := T.weighed.1
      rw [bang hl] at a b c e
      exact ⟨a.1, c, b, a.2.2.1, by omega⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨⟨a, b, c, -⟩, -, e, -⟩ := T.lasts a ha
      exact ⟨a.1, c, b.trans O.unlinked.2.2.2.2.2, a.2.2.1, e⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pk, _, S⟩ := F.steps p a
  have kind := (O.places p a).1.1
  refine ⟨a, b, c, e, Option.eq_none_iff_forall_not_mem.2 fun u hu => by simpa [b] using (pk u hu).2.2.2.1,
    fun ⟨j, h⟩ => by rcases kind with q | q <;> simp [q] at h, fun h => ?_, ?_, f⟩
  · obtain ⟨-, -, -, -, -, -, -, w, q⟩ := O.bare p h
    simp [b] at q
  · rcases kind with q | q <;> rw [q] at S <;> exact S.2 b
theorem hands_whole {u p v} (h : Hands x u p v) : p ∈ wholeIn (testAt x.plan u.check u.ring) :=
  List.mem_append.2 (h.imp (fun ⟨_, a, b, _⟩ => b ▸ bang_mem (by simpa using a)) fun ⟨a, ha, e, _⟩ => e ▸ List.mem_map_of_mem ha)
theorem hands_parted (B : Base k x) (hd : x.done < rounds x.plan) {u p v} (R : IsRing x.plan (u.check, u.ring)) (h : Hands x u p v) : p ∈ x.parted := by
  obtain ⟨a, -, c, -, e, f, g, i, -⟩ := whole_place B.firm B.run R (hands_whole h)
  refine List.mem_filter.2 ⟨(B.firm.mem_places (by omega) hd).2 ⟨a, ?_⟩, decide_eq_true ⟨by rw [Sends, c]; exact B.me.2.2, e, by simp [f, g, i]⟩⟩
  rcases h with ⟨a, b, rfl, -⟩ | ⟨_, _, _, e, _⟩
  · have T := R.test B.firm
    rw [(T.levels _ ((Safe.test_facts T).2.1 ▸ b)).2]; dsimp only at *; omega
  · exact e
theorem fold_keys {r b} (e : x.fold r = .ok b) : ∀ u ∈ b.2, ∃ v ∈ x.works, u.check = v.check ∧ u.ring = v.ring := by
  refine halts_loop _ _ (fun b : Bool × List Work => ∀ u ∈ b.2, ∃ v ∈ x.works, u.check = v.check ∧ u.ring = v.ring) (by simp) (fun a c hc a' I e => ?_) e
  have snoc {b} {c' : Work} (q : c'.check = c.check ∧ c'.ring = c.ring) (e : (pure (b, a.2 ++ [c']) : Halts _) = .ok a') :
      ∀ u ∈ a'.2, ∃ v ∈ x.works, u.check = v.check ∧ u.ring = v.ring := halts_pure.1 e ▸ fun u hu =>
    (List.mem_append.1 hu).elim (I u) fun t => ⟨c, hc, List.mem_singleton.1 t ▸ q⟩
  dsimp only at e
  split at e
  swap
  · exact snoc ⟨rfl, rfl⟩ e
  replace e := (need_bind.1 e).2
  split at e
  swap
  · exact snoc ⟨rfl, rfl⟩ e
  obtain ⟨σ, -, e⟩ := draws_bind.1 (need_bind.1 e).2
  exact snoc (by cases σ <;> exact ⟨rfl, rfl⟩) e
theorem poured_other {g : Prop} {pairs : List (Usize × Usize)} {src into : ℕ → Vec} {w} (h : ∀ a ∈ pairs, a.2.val ≠ w) :
    pouredOn g pairs src into w = into w :=
  List.foldlRecOn (motive := fun v : ℕ → Vec => v w = into w) _ _ rfl fun _ q a ha => (update_of_ne (h a ha).symm ..).trans q
theorem pour_run {t u} (e : x.pour t x.me u = (.ok (), y)) : y = { x with mem := pourInto t u x.mem } := by
  unfold Member.pour at e
  split at e
  swap
  · cases e
  split at e <;> cases e
  rfl
/-- A gift changes given wires, given public vectors and values alone. -/
theorem gift_run (B : Base k x) {z} (g : Gift x.toParty z) : ∃ m, x.on z = { x with mem := m } ∧ m.handed = x.mem.handed ∧
    (∀ w, (node x.plan w).op ≠ .Given → m.points w = x.mem.points w) ∧ ∀ u, (shown x.plan u).given = false → m.publics u = x.mem.publics u := by
  cases g with
  | give w ring c d v h => exact ⟨_, rfl, rfl, fun u n => update_of_ne (fun e : u = w => n (e ▸ h.2.1)) .., fun _ _ => rfl⟩
  | «show» p c d v h => exact ⟨_, rfl, rfl, fun _ _ => rfl, fun u n => update_of_ne (fun e : u = p => by simp [e, h.2.1] at n) ..⟩
  | picks p l h => exact ⟨_, rfl, rfl, fun _ _ => rfl, fun u n => update_of_ne (fun e : u = p => by simp [e, h.2.1.1] at n) ..⟩
  | enter => exact ⟨_, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | hand p ring c d v h =>
    have := h.2.2.2.2
    rcases ((online_of B.firm B.run).places p h.1).1.1 with q | q <;> simp [q] at this
  | factors i l h => obtain ⟨-, ⟨l, hl, -⟩, -⟩ := h; simp [(online_of B.firm B.run).unlinked.1] at hl
theorem Within.le {m' : Mem} (h : Within m m') : Le P m m' := ⟨fun w _ => h.1 w, fun u _ => h.2 u⟩
theorem close_eq (x : Member) : x.close = x ∨ x.close = { x with phase := .Closed, tally := none, works := [] } := by
  unfold Member.close; split
  exacts [.inr rfl, .inl rfl]
theorem Live.close (L : Live k x) : Live k x.close := by
  rcases close_eq x with e | e <;> rw [e]
  exacts [L, ⟨⟨L.firm, L.run, L.empty, L.me⟩, .inr rfl, L.stage, L.views, L.waits, L.handed, nofun, L.names⟩]
theorem Live.prepared (L : Live k x) : x.stage ≠ .Prepared := by rcases L.stage with c | c <;> simp [c.1]
theorem open_run {id P coins} (e : Member.open aes k id names P coins = .ok x) : P.run = true ∧ P.terms = k.terms ∧ (preparers P).testBit k.me.val ∧
    ∃ z : Online, z.done = 0 ∧ z.plan.nodes.val = [] ∧ z.waiting = [] ∧ z.stage = .Ready ∧ z.link = none ∧ z.claims = [] ∧ z.coins = none ∧ z.me = k.me.val ∧
      z.names = names ∧ z.mem = ⟨noVecs, noVecs, noVecs, noVecs, []⟩ ∧
      x = .fresh { z.room P with mem := masksOn aes k names P 0 (z.room P).mem } none .Working coins := by
  unfold Member.open Online.start at e
  split at e
  swap
  · cases e
  rename_i c
  dsimp only at e
  generalize ha : Online.masks aes k _ 0 = a at e
  obtain ⟨_ | u, y⟩ := a <;> cases e
  exact ⟨c.2.1, c.2.2.1, c.2.2.2.1, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [masks_run ha]; rfl⟩
theorem room_waits {z : Online} (h : ∀ l ∈ z.waiting, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) :
    ∀ l ∈ (z.room P).waiting, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op := by
  intro l hl w hw
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
  rcases List.mem_append.1 hw with hw | hw
  · by_cases c : r < z.waiting.length
    · exact h _ (List.getElem_mem c) w (by rwa [List.getD_eq_getElem _ _ c] at hw)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt c)] at hw; cases hw
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
    have := List.mem_range'_1.1 h1
    exact ⟨by omega, (of_decide_eq_true h2).1⟩
theorem ran_live (h : Ran aes k x) : Live k x := by
  induction h with
  | «open» id coins names P x F e =>
    obtain ⟨r, t, p, z, e1, -, e3, e4, e5, e6, e7, e8, e9, e10, rfl⟩ := open_run e
    exact ⟨⟨F, r, ⟨e5, rfl, e6, e7⟩, e8, t.symm, (show (preparers P).testBit z.me from e8 ▸ p)⟩, .inl rfl, .inl ⟨e4, by simp [Member.fresh, Online.room, e1]⟩,
      ⟨by simp [Member.fresh, Online.room, e1], e1.trans_le (Nat.zero_le _)⟩, room_waits (by simp [e3]),
      fun p => (congrFun (masks_handed _) p).trans (by simp [Online.room, e10, noVecs]), nofun, names, e9.symm⟩
  | grow x P y _ F e L =>
    obtain ⟨ph, s, E, rfl⟩ := grow_run e
    have D := older_grow L.firm F E L.views.2
    exact ⟨⟨F, E.runs.1, L.empty, L.me.1, L.me.2.1.trans E.runs.2.2.1.symm, (show (preparers P).testBit x.me from D.prep ▸ L.me.2.2)⟩, .inl ph,
      .inl ⟨s, (L.stage.resolve_right fun c => by simp [s] at c).2⟩, ⟨L.views.1, L.views.2.trans E.runs.2.2.2.2⟩,
      room_waits fun l hl w hw => let ⟨a, b⟩ := L.waits l hl w hw; ⟨a.trans_le E.earlier.1.length_le, Safe.node_old E a ▸ b⟩,
      fun p => (congrFun (masks_handed _) p).trans (by simp [Online.room, L.handed]), fun u hu => D.ring (L.rings u hu), L.names⟩
  | send x out y _ e L =>
    obtain ⟨ph, hd, a, b, c, u, vec, rest, e1, e2, e3, q⟩ := send_run L.phase L.prepared e
    obtain ⟨s, l, hand, rfl, W, H⟩ := prepare_run L.toBase e1
    have B : Base k (ready x l hand) := ⟨L.firm, L.run, L.empty, L.me⟩
    obtain ⟨-, -, li, st, rfl⟩ := vectors_run e2
    obtain ⟨m, l', t, rfl, em, sub, -⟩ := tail_run (by exact ⟨L.firm, L.run, L.empty, L.me⟩) e3
    have R (u) (hu : u ∈ l) : IsRing x.plan (u.check, u.ring) := (W u hu).elim (L.rings u) (·.1)
    have L' : Live k _ := show Live k { (ready x l hand) with mem := m, lists := li, works := l', tally := t, stage := .Sent, sent := x.sent ++ [vec ++ rest] } from
      ⟨⟨L.firm, L.run, L.empty, L.me⟩, L.phase, .inr ⟨rfl, by simp [ready, Party.form, (L.stage.resolve_right fun c => by simp [s] at c).2], hd⟩, L.views,
        form_waits L, fun p => by
          have : m.handed p = if p ∈ (ready x l hand).parted then .none else hand p := by rcases em with rfl | ⟨_, _, _, rfl⟩ <;> rfl
          refine this.trans (ite_eq_left_iff.2 fun n => ?_)
          exact ((H p).resolve_right fun ⟨u, hu, h⟩ => n (hands_parted B hd (R u hu) h)).trans (L.handed p), fun u hu => R u (sub hu), L.names⟩
    rcases q with rfl | rfl
    exacts [L', L'.close]
  | take x reply a _ e n L =>
    rcases take_run L.toBase L.phase e n with q | ⟨ph, s, -, ok, g, more, t, p, f, l, q, -, hf⟩ <;> rw [q]
    · exact L
    obtain ⟨-, len, hd⟩ := L.stage.resolve_left fun c => by simp [s] at c
    refine ⟨⟨L.firm, L.run, L.empty, L.me⟩, hf.symm.imp (·.1) (·.1), .inl ⟨rfl, len⟩, ⟨by simp [replied, L.views.1], hd⟩, L.waits, fun p => ?_, fun u hu => ?_, L.names⟩
    · refine Eq.trans (congrFun ?_ p) (L.handed p)
      exact List.foldlRecOn (motive := fun m : Mem => m.handed = x.mem.handed) _ _ rfl fun m q i _ => q ▸
        List.foldlRecOn (motive := fun a : Mem => a.handed = m.handed) _ _ rfl fun _ q _ _ => q
    · rcases hf with ⟨-, rfl⟩ | ⟨-, e⟩
      · exact L.rings u hu
      · obtain ⟨v, hv, a, b⟩ := fold_keys e u hu
        exact a ▸ b ▸ L.rings v hv
  | settle x y _ e L =>
    unfold Member.settle at e
    split at e <;> cases e
    exact ⟨⟨L.firm, L.run, L.empty, L.me⟩, L.phase, L.stage, L.views, form_waits L, fun p => (congrFun (form_handed _) p).trans (L.handed p), L.rings, L.names⟩
  | close x _ L => exact L.close
  | gift x y _ g _ L =>
    obtain ⟨m, e, h, -⟩ := gift_run L.toBase g
    rw [e]
    exact ⟨⟨L.firm, L.run, L.empty, L.me⟩, L.phase, L.stage, L.views, L.waits, h ▸ L.handed, L.rings, L.names⟩
  | pour x t Q s u y _ _ _ e _ _ _ L =>
    rw [pour_run e]
    exact ⟨⟨L.firm, L.run, L.empty, L.me⟩, L.phase, L.stage, L.views, L.waits, L.handed, L.rings, L.names⟩

end Refine.SeedEngineFirm.Honest.Rows
