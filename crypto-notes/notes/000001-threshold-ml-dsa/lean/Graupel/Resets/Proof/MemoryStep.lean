import Graupel.Resets.Proof.Memory
/-! # Each request is a step of the rules' memory, and a step keeps what the memory holds -/
noncomputable section
namespace Graupel.Resets.Wide
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (leaves_elim opened_up)
variable {Z σ : Type} {R : Z → Type} {E : Evaluator}

/-! ## Tables with one new entry -/
section
variable {α β : Type} {inst : DecidableEq α} {f : α → Option β} {z z' : α} {v w : β}
theorem upd_cases (h : update f z (some v) z' = some w) : (z' = z ∧ w = v) ∨ (z' ≠ z ∧ f z' = some w) := by
  by_cases e : z' = z
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [update_of_ne e] at h; exact .inr ⟨e, h⟩
theorem upd_isSome : (update f z (some v) z').isSome ↔ z' = z ∨ (f z').isSome := by
  by_cases e : z' = z
  · subst e; simp
  · simp [e]
theorem stands_upd (h : ∀ w ∈ f z, w = v) : Stands f (update f z (some v)) := fun z' w e => by
  by_cases q : z' = z
  · subst q; rw [h w e]; exact update_self ..
  · rwa [update_of_ne q]
theorem stands_new (h : f z = none) : Stands f (update f z (some v)) := stands_upd fun _ e => nomatch h.symm.trans e
theorem Stands.isSome {f' : α → Option β} (s : Stands f f') (h : (f z).isSome) : (f' z).isSome :=
  let ⟨v, e⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (s z v e)
end

theorem note_eq (P : Setting E) (c : Code R E σ) (m : Memory E) (z l') : ∃ f, m.freed ⊆ f ∧ c.note P m z l' = { m with freed := f } := by
  unfold Code.note; split_ifs
  exacts [⟨_, List.subset_cons_self .., rfl⟩, ⟨_, List.Subset.refl _, rfl⟩]
theorem serve_step (P : Setting E) (c : Code R E σ) (x : Call E) (m : Memory E) (s : σ) :
    Leaves (fun r => Step P m r.2.1) (c.serve P x (m, s)) := by
  have same {ρ : Type} (r : ρ) (s : σ) : Leaves (fun r : ρ × Memory E × σ => Step P m r.2.1) (pure (r, m, s) : Prog Z R _) := Step.same
  have spoil {ρ : Type} (r : ρ) (s : σ) : Leaves (fun r : ρ × Memory E × σ => Step P m r.2.1) (pure (r, m.spoil, s) : Prog Z R _) :=
    Step.spoil
  have any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
    leaves_bind (leaves_true _) fun a _ => h a
  cases x with
  | ora z => exact leaves_map _ fun _ => .same
  | coin x =>
    simp only [Code.serve]; split_ifs with g q
    · split
      exacts [same .., spoil .., spoil ..]
    · split
      exacts [same .., leaves_map _ fun r => .coin r.1 g.1 g.2 ‹_› ‹_› q, spoil ..]
    · exact same ..
  | reveal x L =>
    simp only [Code.serve]; split
    · rename_i y h e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨y, e1, h, e2, rfl, rfl⟩ := e
      by_cases g : On (· ∈ x.task.signers) L ∧ L x.party = some y.c
      swap; · rw [if_neg g]; exact same ..
      rw [if_pos g]
      by_cases k : (m.kept (x, L)).isSome
      · rw [if_pos k]; exact same ..
      rw [if_neg k]
      by_cases cap : m.next + x.task.extra < caps.blocks
      swap; · rw [if_pos cap]; exact spoil ..
      rw [if_neg (not_not.2 cap)]
      have k := Option.not_isSome_iff_eq_none.1 k
      by_cases o : m.opened h
      · rw [if_pos o]; exact Step.keep e1 e2 g.1 g.2 k cap o
      · rw [if_neg o]; exact any fun _ => any fun r => .reveal r.1 e1 e2 g.1 g.2 k cap o
    · exact same ..
  | toss x L o =>
    simp only [Code.serve]; split
    · refine any fun r => ?_
      split_ifs
      · refine any fun _ => any fun _ => ?_
        show Step P m (Prod.fst (Prod.snd (ite _ _ _)))
        split_ifs with q
        exacts [.spoil, .toss _ _ ‹_› (List.length_ofFn ..) q]
      · exact same ..
    · exact same ..
  | fix j B a =>
    simp only [Code.serve]; split
    · exact same ..
    · rename_i u n e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨b, e1, block, e2, h, e3, rfl⟩ := e
      exact leaves_map _ fun r => .fix r.1 n e1 e2 e3
    · exact same ..
  | ask j B x I msg =>
    simp only [Code.serve]; split_ifs with g
    · refine leaves_map _ fun μ => ?_
      split_ifs with q
      exacts [.spoil, .ask (W := ⟨B, x, I, μ⟩) msg g.1 g.2 q]
    · exact same ..
  | settle W a =>
    simp only [Code.serve]; split_ifs with g q
    exacts [leaves_map _ fun _ => .settle g.1 g.2.1 g.2.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2, spoil .., same ..]
  | «unseal» j W a =>
    simp only [Code.serve]; split
    · rename_i u h _ e
      split_ifs with g
      exacts [leaves_bind (leaves_elim _ _) fun r l => any fun _ => .unseal r.1 e g.1 g.2 l, same ..]
    · exact same ..
  | emit j W =>
    simp only [Code.serve]; split
    · exact same ..
    · rename_i b n e
      by_cases g : (m.asked (j, W)).isSome ∧ ((∀ k ∈ (P.honest W.t.signers).erase j, (m.sent (k, W)).isSome) → m.Shown P W)
      · rw [if_pos g]; exact leaves_map _ fun _ => .emit _ n (Option.isSome_of_mem e) g.1 g.2
      · rw [if_neg g]; exact same ..
    · exact same ..
  | steer z =>
    simp only [Code.serve]; split
    · exact same ..
    · rename_i u h own n e
      split_ifs with g
      · refine any fun t => ?_
        split_ifs
        · refine leaves_bind (leaves_elim _ _) fun r l => ?_
          split_ifs with q
          exacts [leaves_map _ fun p => .steer r.1 p n e g.1 g.2 l q, Step.fetch r.1 e l]
        · exact same ..
      · exact same ..
    · exact same ..
  | tell z =>
    simp only [Code.serve]; split
    · exact same ..
    · split_ifs with g
      exacts [spoil .., leaves_map _ fun r => .tell r.1 ‹_› ‹_› g]
    · exact same ..
  | close z v' =>
    simp only [Code.serve]; split
    · exact same ..
    · rename_i y l' n e e'
      by_cases g : (m.told z).isSome
      swap; · rw [if_neg g]; exact same ..
      rw [if_pos g]
      by_cases b : m.Bars P (y.onResponse P v') z.j ∨ m.Bars P (y.onLock P v' l') z.j
      · rw [if_pos b]; exact spoil ..
      rw [if_neg b]
      refine leaves_map _ fun r => ?_
      dsimp only
      split_ifs
      · obtain ⟨f, h, q⟩ := note_eq P c { (m.send P (y.onResponse P v') z.j).send P (y.onLock P v' l') z.j with
          closed := update m.closed (z, v') (some r.1) } z l'
        rw [q]; exact .close r.1 f n e e' g (fun q => b (.inl q)) (fun q => b (.inr q)) h
      · exact .close r.1 _ n e e' g (fun q => b (.inl q)) (fun q => b (.inr q)) (List.Subset.refl _)
    · exact same ..

variable {P : Setting E} {m m' : Memory E}
/-- The flag stays set, also where the invariants are not known. -/
theorem Step.bad (s : Step P m m') : m.bad → m'.bad := by
  cases s with
  | spoil => exact fun _ => rfl
  | _ => exact id
theorem Grows.refl (m : Memory E) : Grows m m :=
  ⟨fun _ _ => id, fun _ y h => ⟨y, h, rfl, fun _ => id⟩, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id,
    fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ => id, .refl _, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, id, le_rfl, le_rfl, le_rfl⟩
theorem Grows.trans {m'' : Memory E} (g : Grows m m') (g' : Grows m' m'') : Grows m m'' :=
  have t {α β : Type} {f f' f'' : α → Option β} (a : Stands f f') (b : Stands f' f'') : Stands f f'' := fun z v e => b z v (a z v e)
  ⟨t g.slot g'.slot, fun z y h => let ⟨y', a, b, c⟩ := g.kept z y h; let ⟨y'', a', b', c'⟩ := g'.kept z y' a
    ⟨y'', a', b'.trans b, fun B u => c' B (c B u)⟩, t g.bound g'.bound, t g.fixed g'.fixed, t g.asked g'.asked, t g.sent g'.sent,
    t g.steered g'.steered, t g.told g'.told, t g.closed g'.closed, t g.settled g'.settled, t g.opener g'.opener,
    fun h o => g'.opened h (g.opened h o), g.book.trans g'.book, List.Subset.trans g.tasks g'.tasks, List.Subset.trans g.listed g'.listed,
    List.Subset.trans g.born g'.born, List.Subset.trans g.views g'.views, List.Subset.trans g.mus g'.mus,
    List.Subset.trans g.freed g'.freed, g'.bad ∘ g.bad, g.starts.trans g'.starts, g.next.trans g'.next, g.count.trans g'.count⟩
theorem Grows.keeps (g : Grows m m') {z} (h : (m.kept z).isSome) : (m'.kept z).isSome :=
  let ⟨y, e⟩ := Option.isSome_iff_exists.1 h; let ⟨_, e', _⟩ := g.kept z y e; Option.isSome_of_mem e'
/-- An input on w is in use only once w is fixed. -/
theorem Padded.fresh (g : Padded P m) {B a} (h : .w B a ∈ m.book.seen) : (m.settled (B, a)).isSome :=
  let ⟨j, l⟩ := g.used _ h; (g.sent _ j l).2
theorem Good.grows (G : Good P m) (s : Step P m m') : Grows m m' := by
  have r := Grows.refl m
  have keep {z : Start × ByParty Digest} {k} (n : m.kept z = none) : ∀ z', ∀ y ∈ m.kept z', ∃ y' ∈ update m.kept z (some k) z',
      y'.no = y.no ∧ ∀ B ∈ y.B, B ∈ y'.B := fun z' y h => ⟨y, stands_new n z' y h, rfl, fun _ => id⟩
  cases s with
  | same => exact r
  | spoil => exact { r with bad := fun _ => rfl }
  | coin c _ _ e => exact { r with slot := stands_new e, tasks := List.subset_cons_self .., starts := Nat.le_succ _ }
  | keep _ _ _ _ n => exact { r with kept := keep n, next := by simp only [Memory.keep]; omega }
  | reveal o _ q _ _ n _ no =>
    exact { r with
      kept := keep n, next := by simp only [Memory.keep, Memory.opens]; omega, opened := fun _ => opened_up
      listed := List.subset_cons_self .., opener := stands_upd fun w e => absurd
        (G.seals.coin _ (Falls.Wide.handle_eq q).1 (Option.isSome_of_mem e)) no }
  | @toss x L y coin blocks e _ n =>
    simp only [Memory.Twice, not_or, not_exists, not_and, not_not] at n
    refine { r with kept := fun z k h => ?_, born := ?_, bound := ?_ }
    · by_cases q : z = (x, L)
      · subst q; obtain rfl : y = k := Option.some.inj (e.symm.trans h)
        exact ⟨_, update_self .., rfl, fun B u => congrArg some (n.1 B u).symm⟩
      · exact ⟨k, (update_of_ne q ..).trans h, rfl, fun _ => id⟩
    · simp only [Memory.toss]; split_ifs
      · refine stands_upd fun b u => ?_
        have k := (G.slots.bound u).1
        rw [n.2.1 b u] at k
        exact Prod.ext (n.2.1 b u) (congrArg Held.no (Option.some.inj (k.symm.trans e)))
      · exact r.bound
    · simp only [Memory.toss]; split_ifs; exacts [List.subset_cons_self .., List.Subset.refl _]
  | fix c n => exact { r with fixed := stands_new n }
  | ask msg => exact { r with asked := stands_upd fun w e => by rw [Option.mem_def.1 e]; rfl, views := List.subset_cons_self .. }
  | settle _ _ _ n =>
    exact { r with
      settled := stands_new n, count := Nat.le_succ _, mus := List.subset_cons_self ..
      book := Book.grows_all _ _ fun c => by simpa [n] using G.pads.fresh c }
  | «unseal» o _ _ _ l => exact { r with opener := stands_upd fun w e => (l w e).symm, opened := fun _ => opened_up }
  | emit y n => exact { r with sent := stands_new n }
  | fetch _ _ l => exact { r with opener := stands_upd fun w e => (l w e).symm }
  | steer _ _ n _ _ _ l => exact { r with opener := stands_upd fun w e => (l w e).symm, steered := stands_new n }
  | tell v n => exact { r with told := stands_new n, book := Book.grows_send .. }
  | close v f n _ _ _ _ _ l => exact { r with closed := stands_new n, book := (Book.grows_send ..).trans (Book.grows_send ..), freed := l }
end Graupel.Resets.Wide
