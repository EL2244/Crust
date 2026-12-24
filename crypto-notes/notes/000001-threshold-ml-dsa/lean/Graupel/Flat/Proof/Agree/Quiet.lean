import Graupel.Flat.Proof.Agree.Lots
import Graupel.Proof.UpJoinRun
/-! # Flat Graupel, from pads to sums: the start, and the requests that send no masked value -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Commit
variable {E : Evaluator} {G : Ground E} {w w' : World E} {h : Commit.Handle seals} {n : ℕ} {j : Party} {t : Task}
  {L : ByParty Digest} {tid : Digest}

theorem inv_start : G.Inv start :=
  ⟨⟨nofun, nofun⟩, .start,
    ⟨⟨nofun, nofun⟩, nofun, nofun, fun _ _ _ => rfl, nofun, nofun, Nat.zero_le _, le_rfl, rfl,
      fun _ _ ⟨⟨k, m⟩, a⟩ => (nomatch a k m), fun _ _ _ _ _ _ ⟨⟨k, m⟩, a⟩ => (nomatch a k m)⟩,
    ⟨fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun⟩,
    ⟨nofun, fun _ e => (e rfl).elim, nofun, Nat.zero_le _, nofun, .nil, nofun⟩⟩
/-- A step that leaves the attempts alone. -/
structure Still (G : Ground E) (w w' : World E) : Prop where
  (grows : w.log.Grows w'.log) (phase : w'.log.phase = w.log.phase) (named : w'.log.named = w.log.named)
  bound : ∀ n j t L rid, w.log.lot n = .bound j t L rid → w'.log.lot n = w.log.lot n
  (story : w'.story = w.story) (sent : w'.sent = w.sent) (memo : w'.memo = w.memo) (closed : w'.closed = w.closed)
  (read : w'.read = w.read) (stage : w'.t.stage = w.t.stage) (used : w'.t.used = w.t.used) (marks : w'.t.closed = w.t.closed)
  (shown : w.shown ⊆ w'.shown) (base : ∀ t L, G.Agreed w t L → w'.base t L = w.base t L)
theorem Inv.still (z : G.Inv w) (u : G.Still w w') (a : G.Alive w') (s : w'.log.Sound G.F G.T G.N G.C G.top G.table)
    (b : G.Sealed w') : G.Inv w' := by
  have full (m c P) : G.Full w' m c P ↔ G.Full w m c P := by unfold Full; rw [u.sent]
  have staged (k S x) : G.Staged w' k S x ↔ G.Staged w k S x := by cases x <;> simp only [Staged, Matches, full]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := z.padded
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := z.boxed
  refine ⟨a, s, b, ⟨?_, fun k τ S e => ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, fun y m => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rwa [u.phase, u.story]
  · have g := p2 k τ S (u.story ▸ e)
    exact ⟨g.1, g.2.mono u.grows (u.bound _ _ _ _ _ g.2.lot)⟩
  · rwa [u.story, u.sent]
  · rwa [u.story, u.sent, u.memo]
  · rwa [u.sent, u.memo]
  · rwa [u.story, u.closed]
  · simpa only [u.story, u.stage, staged] using b1
  · rwa [u.story, u.stage]
  · obtain ⟨k, τ, S, e1, e2, e3, e4⟩ := b3 y (u.used ▸ m)
    exact ⟨k, τ, S, u.story ▸ e1, u.stage ▸ e2, ⟨e3.1, fun k m => u.shown (e3.2 k m)⟩, by rw [u.base _ _ e3, e4]⟩
  · rwa [u.used, u.named, u.stage]
  · rwa [u.marks, u.closed]
  · rwa [u.read]
  · simpa only [u.read, u.story, full] using b7
/-- The facts on blocks last if no batch is added. -/
theorem Sealed.based (z : G.Sealed w) (g : G.Keeps w.lots w'.lots) (base : w'.base = w.base) (blocks : w'.t.blocks = w.t.blocks)
    (old : ∀ t L, G.Agreed w' t L → G.Agreed w t L) :
    (∀ t L, G.Agreed w' t L → ∀ b : Fin 8, b ≤ t.extra → w'.t.blocks[w'.base t L + b]? = some (G.named (G.coin w'.lots t L) b)) ∧
    ∀ t L t' L' (b b' : ℕ), G.Agreed w' t L → G.Agreed w' t' L' → b ≤ t.extra → b' ≤ t'.extra →
      w'.base t L + b = w'.base t' L' + b' → t = t' ∧ L = L' :=
  ⟨fun t L a b l => by rw [base, blocks, g.coin (z.firm (old t L a))]; exact z.base t L (old t L a) b l,
    fun t L t' L' b b' a a' => base ▸ z.bases t L t' L' b b' (old _ _ a) (old _ _ a')⟩
theorem Sealed.passes (z : G.Sealed w) {ℓ} (g : G.Keeps w.lots ℓ) {st c y} (m : (st, c, y) ∈ w.log.passed) :
    G.Firm ℓ st c ∧ y = G.look ℓ st c :=
  let a := z.passed st c y m; ⟨(g.firm _ _ a.1).1, a.2.trans (g.firm _ _ a.1).2.symm⟩
theorem Holds.of {l} (a : G.Holds w h l) (e : w'.lots.stage h = w.lots.stage h) (u : w.shown ⊆ w'.shown) : G.Holds w' h l := by
  cases l <;> simp only [Holds, e] at a ⊢
  exacts [a, a, ⟨u a.1, a.2⟩, ⟨u a.1, a.2⟩]
/-- The pieces of the request for a batch, with the last one put in, are the pieces of the coin. -/
theorem made_batch {ℓ ℓ' : Commit.State seals} {u} (m : j ∈ t.signers) (e : G.look ℓ' (G.tid t, j) ((L j).getD 0) = u)
    (o : ∀ k ∈ t.signers.erase j, G.look ℓ' (G.tid t, k) ((L k).getD 0) = G.look ℓ (G.tid t, k) ((L k).getD 0)) :
    G.made (G.batch ℓ j t (G.tid t) L) u = List.ofFn fun b : Fin (t.extra + 1) => G.named (G.coin ℓ' t L) (b.castLE t.extra.2) := by
  have part (p : Party → Prop) [DecidablePred p] (n : ¬ p j) : (t.signers.sort.filter fun k => p k).map
      (fun k => if k ∈ t.signers.erase j then G.look ℓ (G.tid t, k) ((L k).getD 0) else 0) =
      (t.signers.sort.filter fun k => p k).map fun k => G.look ℓ' (G.tid t, k) ((L k).getD 0) :=
    List.map_congr_left fun k u => by
      have u : k ∈ t.signers ∧ p k := by simpa using u
      have v := mem_erase.2 ⟨fun v : k = j => n (v ▸ u.2), u.1⟩
      rw [if_pos v, o k v]
  have pieces : (G.batch ℓ j t (G.tid t) L).pre ++ u :: (G.batch ℓ j t (G.tid t) L).post =
      t.signers.sort.map fun k => G.look ℓ' (G.tid t, k) ((L k).getD 0) := by
    simp only [batch, part (· < j) (lt_irrefl j), part (j < ·) (lt_irrefl j)]
    conv_rhs => rw [Up.Ground.sort_split m]
    simp only [List.map_append, List.map_cons, e]
  rw [made, pieces]; rfl

variable (z : G.Inv w)
include z
theorem kept_ora {y} : G.Kept w (.ora y) := ⟨trivial, fun r w' s _ => by
  rcases y with y | y
  exacts [s.2 ▸ z, (show w' = w from s) ▸ z]⟩
theorem kept_hash {y} : G.Kept w (.hash y) := ⟨trivial, by
  rintro r _ ⟨-, rfl⟩ a
  have ok : G.Allows w (.hash y) := trivial
  have b := z.sealed
  exact z.still ⟨Record.grows_note ok r, rfl, rfl, fun _ _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id,
    fun _ _ _ => rfl⟩ a (z.sound.note ok r) ⟨b.1, b.2, b.3, b.4, b.5, b.6, b.7, b.8, b.9, b.10, b.11⟩⟩
theorem kept_test {c o} : G.Kept w (.test tid j c o) := ⟨trivial, by
  rintro r _ ⟨ℓ, m, rfl⟩ a
  have ok : G.Allows w (.test tid j c o) := trivial
  have b := z.sealed
  have t : G.Tested w.lots (tid, j) c r ℓ := tested b.apart o _ m
  refine z.still ⟨Record.grows_note ok r, rfl, rfl, fun _ _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id,
    fun _ _ _ => rfl⟩ a (z.sound.note ok r) ?_
  refine ⟨?_, fun h st c e => b.sealed h st c (t.stage ▸ e), fun h st y e => b.opened h st y (t.stage ▸ e), fun n h u => ?_,
    fun _ _ _ m => ?_, fun st c' y m => ?_, b.cap, b.room, b.made, (b.based (w' := { G.noted w _ r with lots := ℓ }) t.keeps rfl rfl
      fun _ _ => id).1, b.bases⟩
  · show Commit.Apart ℓ
    unfold Commit.Apart; rw [t.stage, t.drawn]; exact b.apart
  · exact (b.lots n h u).of (congrFun t.stage h) fun _ => id
  · exact let ⟨h, c, y, v, o⟩ := b.shown _ _ _ m; ⟨h, c, y, v, t.keeps.opened _ _ _ o⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨x, u, e⟩ := List.mem_map.1 m
      cases e
      exact t.passed _ (by simpa using u)
    · exact b.passes t.keeps m⟩
theorem kept_coin (ok : G.Allows w (.coin n j t tid)) : G.Kept w (.coin n j t tid) := by
  have b := z.sealed
  obtain ⟨hon, -, next, cap, task⟩ := id ok
  obtain rfl : tid = G.tid t := task.2
  have free := z.free next
  have new {h} (u : handle n = some h) : w.lots.stage h = .new := by have := b.lots n h u; rwa [free] at this
  refine ⟨let ⟨h, u⟩ := handle_some (n := n) (by omega); ⟨h, u, new u⟩, ?_⟩
  rintro _ _ ⟨h, c, u, rfl, rfl⟩ a
  obtain ⟨g, ap⟩ := keeps_seal (G := G) b.apart (new u) a.2
  have other {n' h'} (u' : handle n' = some h') (d : n' ≠ n) : h' ≠ h := fun e => d (handle_inj u' (e ▸ u))
  refine z.still ⟨Record.grows_note ok _, rfl, rfl, fun n' _ _ _ _ e => update_of_ne (fun d => by simp [d, free] at e) .., rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, fun _ => id, fun _ _ _ => rfl⟩ a (z.sound.note ok _) ?_
  refine ⟨ap, fun h' st c' e => ?_, fun h' st y e => ?_, fun n' h' u' => ?_, fun _ _ _ m => ?_, fun _ _ _ m => b.passes g m,
    show n + t.extra + 1 ≤ _ by omega, ?_, b.made,
    (b.based (w' := { G.noted w (.coin n j t (G.tid t)) (some c) with lots := _ }) g rfl rfl fun _ _ => id).1, b.bases⟩
  · by_cases d : h' = h
    · obtain ⟨rfl, -⟩ : (G.tid t, j) = st ∧ c = c' := by simpa [d, Commit.State.sealAt] using e
      exact (mem_sdiff.1 hon).2
    · exact b.sealed h' st c' (by simpa [d, Commit.State.sealAt] using e)
  · by_cases d : h' = h
    · simp [d, Commit.State.sealAt] at e
    · exact b.opened h' st y (by simpa [d, Commit.State.sealAt] using e)
  · change G.Holds _ h' (update w.log.lot n (.sealed j t c) n')
    by_cases d : n' = n
    · subst d
      obtain rfl : h = h' := Option.some.inj (u.symm.trans u')
      simp [Holds, Commit.State.sealAt]
    · have := b.lots n' h' u'
      rw [update_of_ne d]
      exact this.of (by simp [Commit.State.sealAt, other u' d]) fun _ => id
  · exact let ⟨h, c, y, v, o⟩ := b.shown _ _ _ m; ⟨h, c, y, v, g.opened _ _ _ o⟩
  · change w.made + ∑ i ∈ range (n + t.extra + 1), (update w.log.lot n (.sealed j t c) i).size ≤ n + t.extra + 1
    have s1 : ∑ i ∈ range (n + t.extra + 1), (update w.log.lot n (.sealed j t c) i).size =
        t.extra + 1 + ∑ i ∈ range (n + t.extra + 1) \ {n}, (w.log.lot i).size := by
      rw [← sum_update_of_mem (mem_range.2 (by omega)) (fun i => (w.log.lot i).size) (t.extra + 1)]
      exact sum_congr rfl fun i _ => apply_update (fun _ => Lot.size) ..
    have s2 : ∑ i ∈ range (n + t.extra + 1) \ {n}, (w.log.lot i).size ≤ ∑ i ∈ range w.log.next, (w.log.lot i).size :=
      sum_le_sum_of_ne_zero fun i _ e => mem_range.2 (not_le.1 fun l => e (by rw [z.free l]; rfl))
    have := b.room
    omega
theorem kept_reveal (ok : G.Allows w (.reveal n j t tid L)) : G.Kept w (.reveal n j t tid L) := by
  have b := z.sealed
  have begun := z.sound.begun ok
  obtain ⟨⟨c, lot, own⟩, -, rfl⟩ := id ok
  have below := begun.below
  have cap := begun.cap
  have at' {h} (u : handle n = some h) : w.lots.stage h = .sealed (G.tid t, j) c := by have := b.lots n h u; rwa [lot] at this
  have mem : n ∈ range w.log.next := mem_range.2 (by omega)
  have s1 : ∑ i ∈ range w.log.next, (w.log.lot i).size = t.extra + 1 + ∑ i ∈ range w.log.next \ {n}, (w.log.lot i).size := by
    rw [← sum_update_of_mem mem (fun i => (w.log.lot i).size) (t.extra + 1), update_eq_self_iff.2 (by rw [lot]; rfl)]
  have s2 : ∑ i ∈ range w.log.next, (update w.log.lot n (.shown j t L) i).size =
      ∑ i ∈ range w.log.next \ {n}, (w.log.lot i).size := by
    rw [← zero_add (∑ i ∈ _ \ _, _), ← sum_update_of_mem mem (fun i => (w.log.lot i).size) 0]
    exact sum_congr rfl fun i _ => apply_update (fun _ => Lot.size) ..
  have room := b.room
  have made := b.made
  refine ⟨⟨let ⟨h, u⟩ := handle_some (n := n) (by omega); ⟨h, _, _, u, at' u⟩, by have := b.cap; omega⟩, ?_⟩
  rintro _ w' ⟨h, st, c', x, o, u, e, rfl, hw⟩ a
  obtain ⟨rfl, rfl⟩ : (G.tid t, j) = st ∧ c = c' := by simpa [e, eq_comm] using at' u
  have new : (t, L, j) ∉ w.shown := fun m => by
    obtain ⟨h', c', y, v, o⟩ := b.shown _ _ _ m
    obtain rfl : c = c' := Option.some.inj (own.symm.trans v)
    obtain rfl := b.apart.2 h h' c (by rw [e]; rfl) (by rw [o]; rfl)
    simp [e] at o
  have old {t' L'} (v : G.Agreed w t' L') : ¬ (t' = t ∧ L' = L) := fun d => new (d.1 ▸ d.2 ▸ v.2 j (d.1 ▸ begun.mem))
  have f : w'.lots = w.lots.openAt h (G.tid t, j) (c, x) o ∧ w'.shown = (t, L, j) :: w.shown ∧
      w'.log = w.log.note G.top G.table (.reveal n j t (G.tid t) L) (some o) ∧ w'.made ≤ w.made + (t.extra + 1) ∧ G.Still w w' := by
    have lot' (n' j' t' L' rid) (e : w.log.lot n' = .bound j' t' L' rid) : update w.log.lot n (.shown j t L) n' = w.log.lot n' :=
      update_of_ne (fun d => by simp [d, lot] at e) ..
    rw [hw, revealed]; split_ifs
    · refine ⟨rfl, rfl, rfl, le_rfl, Record.grows_note ok (some o), rfl, rfl, lot', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        List.subset_cons_self .., fun t' L' v => ?_⟩
      by_cases d : t' = t
      · subst d; simp [noted, show L' ≠ L from fun d => old v ⟨rfl, d⟩]
      · simp [noted, d]
    · exact ⟨rfl, rfl, rfl, Nat.le_add_right .., Record.grows_note ok (some o), rfl, rfl, lot', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        List.subset_cons_self .., fun _ _ _ => rfl⟩
  obtain ⟨f1, f2, f3, f4, still⟩ := f
  have mine : w'.lots.stage h = .opened (G.tid t, j) (c, x) := by simp [f1, Commit.State.openAt]
  have rest {h'} (d : h' ≠ h) : w'.lots.stage h' = w.lots.stage h' := by simp [f1, Commit.State.openAt, d]
  have g : G.Keeps w.lots w'.lots := f1 ▸ keeps_open e (mem_sdiff.1 begun.mem).2 x o
  have ap : Commit.Apart w'.lots := f1 ▸ b.apart.openAt e x o
  have split {t' L'} (v : G.Agreed w' t' L') :
      G.Agreed w t' L' ∨ (t' = t ∧ L' = L) ∧ ∀ k ∈ (t.signers \ G.C).erase j, (t, L, k) ∈ w.shown := by
    by_cases d : t' = t ∧ L' = L
    · obtain ⟨rfl, rfl⟩ := d
      exact .inr ⟨⟨rfl, rfl⟩, fun k o => by simpa [f2, ne_of_mem_erase o] using v.2 k (mem_of_mem_erase o)⟩
    · exact .inl ⟨v.1, fun k o => (List.mem_cons.1 (f2 ▸ v.2 k o)).resolve_left fun x => d (by cases x; exact ⟨rfl, rfl⟩)⟩
  have based : w'.made = w'.t.blocks.length ∧ (∀ t L, G.Agreed w' t L → ∀ b : Fin 8, b ≤ t.extra →
      w'.t.blocks[w'.base t L + b]? = some (G.named (G.coin w'.lots t L) b)) ∧
      ∀ t L t' L' (b b' : ℕ), G.Agreed w' t L → G.Agreed w' t' L' → b ≤ t.extra → b' ≤ t'.extra →
        w'.base t L + b = w'.base t' L' + b' → t = t' ∧ L = L' := by
    rw [revealed] at hw
    split_ifs at hw with last
    swap
    · exact ⟨hw ▸ made, b.based g (hw ▸ rfl) (hw ▸ rfl) fun _ _ v => (split v).resolve_right fun v => last v.2⟩
    have under {t' L'} (v : G.Agreed w t' L') {i : ℕ} (l : i ≤ t'.extra) : w.base t' L' + i < w.made :=
      made ▸ (List.getElem?_eq_some_iff.1 (b.base _ _ v ⟨i, l.trans_lt t'.extra.2⟩ l)).1
    have base : w'.base t L = w.made := by simp [hw, noted]
    have blocks : w'.t.blocks = w.t.blocks ++
        List.ofFn fun i : Fin (t.extra + 1) => G.named (G.coin w'.lots t L) (i.castLE t.extra.2) := by
      rw [← made_batch (ℓ := w.lots) (u := x) (mem_sdiff.1 begun.mem).1 (by rw [own]; exact look_opened ap mine) fun k o => ?_, hw]
      · rfl
      refine (g.firm _ _ ?_).2
      by_cases d : k ∈ G.C
      exacts [.inl d, b.firm_shown (last k (by simpa [d] using o))]
    refine ⟨by rw [blocks, hw]; simp [noted, made]; omega, fun t' L' v i l => ?_, fun t₁ L₁ t₂ L₂ i i' v v' l l' => ?_⟩
    · rcases split v with v | ⟨⟨rfl, rfl⟩, -⟩
      · rw [blocks, still.base _ _ v, g.coin (b.firm v), List.getElem?_append_left (made ▸ under v l)]
        exact b.base _ _ v i l
      · rw [blocks, base, made, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_ofFn,
          dif_pos (Nat.lt_succ_of_le l)]
        rfl
    · rcases split v with v | ⟨⟨rfl, rfl⟩, -⟩ <;> rcases split v' with v' | ⟨⟨rfl, rfl⟩, -⟩
      · rw [still.base _ _ v, still.base _ _ v']; exact b.bases _ _ _ _ _ _ v v' l l'
      · rw [still.base _ _ v, base]; have := under v l; omega
      · rw [still.base _ _ v', base]; have := under v' l'; omega
      · exact fun _ => ⟨rfl, rfl⟩
  refine z.still still a (f3 ▸ z.sound.note ok _) ⟨ap, fun h' st c' e' => ?_, fun h' st y e' => ?_, fun n' h' u' => ?_,
    fun t' L' k m => ?_, fun _ _ _ m => b.passes g (by rw [f3] at m; exact m), f3 ▸ b.cap, ?_, based.1, based.2.1, based.2.2⟩
  · by_cases d : h' = h
    · simp [d, mine] at e'
    · exact b.sealed h' st c' (rest d ▸ e')
  · by_cases d : h' = h
    · obtain ⟨rfl, -⟩ : (G.tid t, j) = st ∧ (c, x) = y := by simpa [d, mine] using e'
      exact (mem_sdiff.1 begun.mem).2
    · exact b.opened h' st y (rest d ▸ e')
  · rw [f3]
    change G.Holds _ h' (update w.log.lot n (.shown j t L) n')
    by_cases d : n' = n
    · subst d
      obtain rfl : h = h' := Option.some.inj (u.symm.trans u')
      rw [update_self]
      exact ⟨f2 ▸ List.mem_cons_self, c, x, own, mine⟩
    · rw [update_of_ne d]
      exact (b.lots n' h' u').of (rest fun e => d (handle_inj u' (e ▸ u))) still.shown
  · rcases List.mem_cons.1 (f2 ▸ m) with m | m
    · cases m; exact ⟨h, c, x, own, mine⟩
    · exact let ⟨h, c, y, v, o⟩ := b.shown _ _ _ m; ⟨h, c, y, v, g.opened _ _ _ o⟩
  · rw [f3]
    change w'.made + ∑ i ∈ range w.log.next, (update w.log.lot n (.shown j t L) i).size ≤ w.log.next
    omega
end Graupel.Flat.Agree.Ground
