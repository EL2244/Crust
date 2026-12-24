import Graupel.Proof.Top.MirBatchCoin
import Graupel.Turns.Whole.Proof.MirBatchBase
import Graupel.Turns.Whole.Proof.MirBatchCommit
open Graupel.Proof
/-! Graupel with tokens: step P3 keeps the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
export Graupel.Mirror (filterMap_first)
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
theorem yields_hashes {δ X : Type} {ev : Graupel.Code E δ → X} (h : ∀ x, Yields ev (hash x) (F.hash (.inl x))) (bs : List E.Block) :
    Yields ev (bs.mapM fun b => hash (.block b)) (bs.map fun b => F.hash (.inl (.block b))) := by
  induction bs with
  | nil => exact .pure _
  | cons b bs ih => rw [List.mapM_cons]; exact (h _).bind (ih.bind (.pure _))
namespace Ground
variable {G : Ground F Z C} {w : Under E Z C} {l : Seen E} {i : Party} {t : Task} {n : ℕ} {p : Secrets}
/-- The left side hashes a list of blocks. -/
theorem Sim.hashes {α β : Type} {b : Mixed (E := E) Z C β} {P : α → Seen E → β → Under E Z C → Prop} (bs : List E.Block) :
    ∀ {k : List Digest → Code E α} {l : Seen E}, (∀ l', l ⊆ l' → G.Sim p (k (bs.map fun b => F.hash (.inl (.block b)))) b l' w P) →
      G.Sim p (old (bs.mapM fun b => Graupel.hash (.block b)) >>= k) b l w P := by
  induction bs with
  | nil => exact fun h => h _ (List.Subset.refl _)
  | cons x bs ih =>
    intro k l h
    rw [List.mapM_cons, old_bind, LawfulMonad.bind_assoc]
    refine .hash fun _ => ?_
    rw [old_bind, LawfulMonad.bind_assoc]
    exact ih fun l' s => h l' (List.Subset.trans (List.subset_cons_self ..) s)
theorem Reads.streams {δ X : Type} {ev : Graupel.Code E δ → X} (h : G.Reads ev) (coin : Digest) (nb : Fin 8) :
    Yields ev (each (nb + 1) fun b => Graupel.oracle (.blockId coin (b.castLE nb.2)) >>= fun id => Graupel.oracle (.streams id))
      (Up.streamsOf G.low.top coin nb) := .each fun _ => (h.oracle _).bind (h.oracle _)
theorem coin_eq (tid : Digest) (S : Finset Party) (L : ByParty Digest) (y : Party → Digest × Rounded) :
    G.ora (.inl (.coin tid L (S.sort.map fun j => (if j ∈ S then some (y j).1 else none).getD 0))) = G.low.tau tid S L y := by
  rw [List.map_congr_left (g := fun j => (y j).1) fun j m => by rw [if_pos ((mem_sort _).1 m)]; rfl]
  exact congrArg (fun x => G.low.top (.inl (.inr (.tau (coinPrefix tid L ++ x))))) (List.flatMap_map ..)
theorem batch_blocks (L coin) : (G.batch t L coin).blocks = G.low.blocks coin t.extra := funext fun k => by
  show (if _ then _ else _) = _
  split_ifs with c
  · rfl
  · unfold Low.blocks
    rw [dif_neg fun b : k.val < t.extra + 1 => c ⟨⟨7 * k, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩]
    · show 7 * k.val < 7 * (t.extra + 1); omega
    · show 7 * k.val / 7 = k; omega
theorem batch_ridIn (L coin) : hashed F Z C ((G.batch t L coin).ridIn (links F Z C)) =
    .inl (.blocks (F.hash (.inl (.batch (F.hash (.inl (.task G.name t))) L coin)))
      ((List.ofFn fun b => E.eval G.table (Up.streamsOf G.low.top coin t.extra b)).map fun b => F.hash (.inl (.block b)))) := by
  rw [← filterMap_first t.extra, Wide.Tokens.Fixed.ridIn, batch_blocks]; rfl
/-- B4 on all attempts of a batch. -/
theorem sim_commits {st L coin rid} (hi : i ∉ C) (start : G.Started l w i t n) (run : w.mem.run n = .fixed i (G.batch t L coin))
    (bat : G.Batched l t rid (G.batch t L coin)) (room : n + t.extra < 2 ^ 64) (un : Unused w t n) :
    let blocks := List.ofFn fun b => E.eval G.table (Up.streamsOf G.low.top coin t.extra b)
    G.Sim (G.secrets i) (old (forEach (fun a : Attempt => blocks[a.val / 7]?) (commitW (G.secrets i) t.signers st rid)))
      (along (fun a => blocks[a.val / 7]?) fun a b => Option.map (b, ·) <$> wide (.b4 n a)) l w fun x l' y u =>
      l' = l ∧ Touch w u n ∧ u.mem.run n = w.mem.run n ∧ u.mem.toward n = w.mem.toward n ∧ u.mem.log = w.mem.log ∧
      (∀ z ∈ u.inputs, z ∈ w.inputs ∨ G.Fit l z) ∧ ∀ a, ((x a).isSome ↔ t.Has a) ∧
        (y a).map (fun v => (v.1, v.2.1, lowBits (drop #t.signers) v.2.2)) = (x a).map (fun c => (c.1.block, c.2)) ∧
        ∀ c ∈ x a, G.Waits u i t n a c.1 c.2.1 := by
  intro blocks
  rw [forEach, old_each]
  refine (Sim.each (fun k l' u => l' = l ∧ Touch w u n ∧ u.mem.run n = w.mem.run n ∧ u.mem.toward n = w.mem.toward n ∧
      u.mem.log = w.mem.log ∧ (∀ z ∈ u.inputs, z ∈ w.inputs ∨ G.Fit l z) ∧ ∀ a : Attempt, k ≤ a → t.Has a → Unspent u n a)
    (fun a x y _ u => (x.isSome ↔ t.Has a) ∧ y.map (fun v : E.Block × Digest × Rounded =>
      (v.1, v.2.1, lowBits (drop #t.signers) v.2.2)) = x.map (fun c : Kept E × Digest × Rounded => (c.1.block, c.2)) ∧
      ∀ c ∈ x, G.Waits u i t n a c.1 c.2.1) 0
    ⟨rfl, .refl .., rfl, rfl, rfl, fun _ => .inl, fun a _ has => ⟨un.1 a, un.2.1 a, un.2.2 a has⟩⟩ ?_).mono
    fun x l' y u ⟨h, r⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, r⟩
  rintro a _ u ⟨rfl, h1, h2, h3, h4, h5, h6⟩
  rw [Nat.zero_add] at h6 ⊢
  dsimp only
  by_cases has : t.Has a
  swap
  · have : blocks[a.val / 7]? = none := List.getElem?_eq_none (by rw [List.length_ofFn]; unfold Task.Has at has; omega)
    rw [this]
    exact .pure ⟨⟨rfl, h1, h2, h3, h4, h5, fun b le => h6 b (by omega)⟩, ⟨by simp [has], rfl, nofun⟩, fun _ _ _ _ => id⟩
  have le := has_le has
  have lt : a.val / 7 < t.extra + 1 := by omega
  have e : blocks[a.val / 7]? = some (E.eval G.table (Up.streamsOf G.low.top coin t.extra ⟨_, lt⟩)) := by
    rw [List.getElem?_ofFn]; exact dif_pos lt
  rw [e]
  have nb := t.extra.2
  have small : (Fin.ofNat 8 (a.val / 7)).val = a.val / 7 := Nat.mod_eq_of_lt (by omega)
  have block : (G.batch t L coin).blocks (.ofNat 8 (a / 7)) =
      some (E.eval G.table (Up.streamsOf G.low.top coin t.extra ⟨_, lt⟩)) := by
    rw [batch_blocks]
    unfold Low.blocks
    rw [dif_pos (small.trans_lt lt)]
    exact (congrArg (fun k => some (E.eval G.table (Up.streamsOf G.low.top coin t.extra k))) (Fin.ext small))
  refine old_map some _ ▸ (sim_commit hi (start.keep (List.Subset.refl _) h3) (h2.trans run) bat has block room (h6 a le_rfl has)).map ?_
  rintro c _ c' u' ⟨rfl, cut, b, wt, mv, inp⟩
  refine ⟨⟨rfl, h1.trans mv.touch, mv.run.trans h2, mv.toward.trans h3, mv.log.trans h4, fun z m => ?_, fun b le hb => ?_⟩,
    ⟨by simp [has], by
      rw [← b]; cases c' <;> [cases cut; exact congrArg (Option.map (c.1.block, ·)) cut], fun _ m => Option.some.inj m ▸ wt⟩, fun j x y lt r => ⟨r.1, r.2.1, fun c m => ?_⟩⟩
  · rw [inp] at m
    rcases List.mem_cons.1 m with rfl | m
    · refine .inr ⟨⟨t, L, coin, rfl⟩, fun h m => ?_⟩
      simp only [Wide.Tokens.Input.hashed, Wide.Tokens.Input.batch, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      exacts [bat.2.2.1, bat.2.2.2.1, bat.2.2.2.2]
    · exact h5 z m
  · have o := mv.other b (by rintro rfl; omega); have v := h6 b (by omega) hb
    exact ⟨o.1.1.trans v.1, fun c => (o.1.2 c).trans (v.2.1 c), fun x m => (o.2 x m).trans (v.2.2 x m)⟩
  · have o := mv.other j lt.ne
    exact (r.2.2 c m).keep o.1 o.2
variable (G) {s : State E} {r : ℕ}
theorem batch_coin {t st tid o L} (h : s.run r = .coinOpened t st tid o L) (x) : G.Keeps s r (.coinOpeners x) := by
  intro i g l w sound hi all m cap
  have early : (s.run r).Early := by rw [h]; trivial
  have tie := m.runs r
  unfold step thin
  rw [show (s.bare G.offset).run r = .coinOpened t 0 tid o L from congrArg Run.bare h, h]
  dsimp only
  rw [show (s.bare G.offset).secrets = { G.secrets i with share := 0 } by rw [← m.secrets]; rfl, m.secrets]
  dsimp only
  by_cases b : ¬ (On (· ∈ t.signers) x ∧ x (G.secrets i).id = some o)
  · rw [if_pos b, if_pos b]; exact .pure (.stop all m early (.refl ..) (List.Subset.refl _) rfl rfl)
  rw [if_neg b, if_neg b]
  rw [h] at tie
  obtain ⟨h1, rfl, h3, h4, h5⟩ := tie
  refine .left (gives_old (gives_openAll (.coin (F.hash (.inl (.task G.name t)))) Prod.fst (fun _ _ => gives_oracle _)
    (fun j u => (h5 j).2 u) x)) ?_
  have b3 := Low.val_b3 (G := G.low) x all.e h3
  rcases op : G.low.opening t.signers (.coin (F.hash (.inl (.task G.name t)))) L x with _ | y
  · refine .ask (y := none) (w' := w) (fun Y => (b3 Y).trans ?_) (.pure (.stop all m early (.refl ..) (List.Subset.refl _) rfl rfl))
    exact congrArg (Option.elim · _ _) op
  obtain ⟨coin, hc, w₁, ask, tch, inp, log, held⟩ : ∃ coin, G.low.tau (F.hash (.inl (.task G.name t))) t.signers L y = coin ∧ ∃ w₁,
      (∀ Y, G.low.ask (.b3 (g.run r) x) Y w = Y (some coin) (G.low.up w₁)) ∧ Touch w w₁ (g.run r) ∧ w₁.inputs = w.inputs ∧
      w₁.mem.log = w.mem.log ∧ ((∀ k, E.passes (E.eval G.table (Up.streamsOf G.low.top coin t.extra k))) →
        w₁ = w.running (g.run r) (.held i (G.task t) L coin (G.low.blocks coin t.extra))) := by
    refine ⟨_, rfl, ?_⟩
    by_cases p : ∀ k, E.passes (E.eval G.table
      (Up.streamsOf G.low.top (G.low.tau (F.hash (.inl (.task G.name t))) t.signers L y) t.extra k))
    · exact ⟨_, fun Y => (b3 Y).trans ((congrArg (Option.elim · _ _) op).trans (congrArg (fun u => Y _ (G.low.up u)) (if_pos p))),
        touch_running (by rw [h3]; rfl), rfl, rfl, fun _ => rfl⟩
    · exact ⟨w, fun Y => (b3 Y).trans ((congrArg (Option.elim · _ _) op).trans (congrArg (fun u => Y _ (G.low.up u)) (if_neg p))),
        .refl .., rfl, rfl, fun q => (p q).elim⟩
  refine .ask ask ?_
  show G.Sim _ (old _) _ _ _ _
  simp only [old_bind, old_ite, old_pure]
  refine .left (gives_old (gives_oracle _)) ?_
  rw [coin_eq, hc]
  refine .left (gives_old fun _ X => (reads_plain X).streams coin t.extra) (.right (own_old (reads_basic.streams coin t.extra)) ?_)
  have call (z : HashInput E) {δ} : Yields (fixed (G.basic (G.secrets i)) : Graupel.Code E δ → _) (hash z) (F.hash (.inl z)) :=
    Yields.call (G.basic _) (.hash z)
  refine .hash fun _ => .hashes _ fun l₁ sub₁ => .hash fun _ =>
    .right (gives_own ((yields_old (call _)).bind ((yields_old (yields_hashes (fun z => call z) _)).bind (yields_old (call _))))) ?_
  generalize hr : F.hash (.inl (.blocks (F.hash (.inl (.batch (F.hash (.inl (.task G.name t))) L coin))) ((List.ofFn fun b =>
    E.eval (G.secrets i).table (Up.streamsOf G.low.top coin t.extra b)).map fun b => F.hash (.inl (.block b))))) = rid
  generalize hl : (.inl (.blocks (F.hash (.inl (.batch (F.hash (.inl (.task G.name t))) L coin))) ((List.ofFn fun b =>
    E.eval (G.secrets i).table (Up.streamsOf G.low.top coin t.extra b)).map fun b => F.hash (.inl (.block b)))) :: l₁ : Seen E) = l₂
  have sub₂ : l₁ ⊆ l₂ := hl ▸ List.subset_cons_self ..
  have sub : l ⊆ l₂ := List.Subset.trans (List.Subset.trans (List.subset_cons_self ..) sub₁) sub₂
  have none' : (s.bare G.offset).batch rid = none ↔ s.batch rid = none := Option.map_eq_none_iff
  by_cases c : (∀ b ∈ List.ofFn fun b => E.eval (G.secrets i).table (Up.streamsOf G.low.top coin t.extra b), E.passes b) ∧
    s.batch rid = none
  swap; · rw [if_neg c, if_neg fun u => c ⟨u.1, none'.1 u.2⟩]; exact .pure (.stop all m early tch sub inp log)
  rw [if_pos c, if_pos ⟨c.1, none'.2 c.2⟩]
  obtain rfl := held fun k => c.1 _ (List.mem_ofFn.2 ⟨k, rfl⟩)
  have bat : G.Batched l₂ t rid (G.batch t L coin) := ⟨⟨L, coin, rfl⟩, hr.symm.trans (congrArg F.hash (batch_ridIn L coin).symm),
    sub h1.2.2.2, sub₂ (sub₁ (List.mem_cons_self ..)), by rw [batch_ridIn, ← hl]; exact List.mem_cons_self ..⟩
  refine .ask (Low.val_binding (G := G.low) (j := i) (U := G.task t) (by simp only [Floor.running, update_self]; rfl)
    ⟨⟨0, mem_filter.2 ⟨mem_univ _, Nat.succ_pos _⟩⟩, fun a u => (mem_filter.1 u).2⟩) ?_
  generalize hw : Floor.running (w.running (g.run r) (.held i (G.task t) L coin (G.low.blocks coin t.extra))) (g.run r)
    (.fixed i (G.low.bound (G.task t) L coin (G.low.blocks coin t.extra) 0 {a | t.Has a})) = w₂
  have run : w₂.mem.run (g.run r) = .fixed i (G.batch t L coin) := by rw [← hw]; simp only [Floor.running, update_self]; rfl
  have tch₂ : Touch w w₂ (g.run r) := tch.trans (hw ▸ touch_running (by simp only [Floor.running, update_self]; rfl))
  have room : g.run r + t.extra < 2 ^ 64 := ((all.spaced _ (G.task t) (by rw [h3]; rfl)).1).trans_le all.cap
  have start : G.Started l₂ w₂ i t (g.run r) := h1.keep sub (by rw [← hw]; rfl)
  refine (sim_commits hi start run bat room (by rw [← hw]; exact h4)).bind ?_
  rintro y _ y' u ⟨rfl, k1, k2, k3, k4, k5, k6⟩
  have a := tch₂.trans k1
  have o := m.offRun all early a sub
  have free := m.free (rid := rid) (by rw [c.2]; nofun) (by rintro ⟨_, _, _, _, v⟩; rw [c.2] at v; cases v)
  refine .pure ⟨congrArg _ (funext fun b => ?_), ?_, all.touch a (by rw [h3]; rfl) sub fun z v => (k5 z v).imp_left fun v => by rwa [← hw] at v,
    m.store (g' := ⟨g.run, update g.batch rid (g.run r)⟩) free o.1 (fun k _ => o.2 k) rfl (fun _ ne => update_of_ne ne ..) (.inr rfl) ?_,
    all.frame a (m.seat_early early), a.next.trans_le (Nat.le_add_right ..), .same (k4.trans (by rw [← hw]; rfl))⟩
  · exact (Option.map_map ..).symm.trans ((congrArg (Option.map Prod.snd) (k6 b).2.1).trans (Option.map_map ..))
  · rw [bare_store, bare_put]
    refine congrArg (fun k => State.store _ rid (.committed t k)) (funext fun b => ?_)
    have := congrArg (Option.map fun u : E.Block × Digest × Rounded => ((⟨0, u.1, 0, 0⟩ : Kept E), u.2.1)) (k6 b).2.1
    simp only [Option.map_map] at this ⊢
    exact this
  · simp only [update_self]
    refine ⟨start.keep (List.Subset.refl _) k3, _, k2.trans run, bat, fun b => Option.isSome_map.symm ▸ (k6 b).1, fun b v z => ?_⟩
    obtain ⟨q, z', rfl⟩ := Option.map_eq_some_iff.1 z
    exact (k6 b).2.2 q z'
end Ground
end Graupel.Turns.Whole.Mirror
