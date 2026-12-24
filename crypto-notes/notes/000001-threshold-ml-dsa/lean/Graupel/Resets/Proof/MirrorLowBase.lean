import Graupel.Resets.Proof.MirrorReply
/-! # Graupel under copies: a rule for one step of the memory below front -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (HasTask HasBatch HasView HasInput task_inj batch_inj view_inj name_inj)
open Graupel.Falls.Wide (handle_eq)
open Graupel.Resets.Wide (Memory Step Grows Stands Live Content Fixed Handle Held handle plain upd_cases upd_isSome at'_kind at'_data live_data)
variable {E : Evaluator}

/-- An entry of a table with one new entry is old, or it is the new one. -/
theorem upd_or {α β : Type} {inst : DecidableEq α} {f : α → Option β} {z : α} {v : β} {Q : α → β → Prop} (n : Q z v) (z' : α) :
    ∀ w ∈ update f z (some v) z', w ∈ f z' ∨ Q z' w := fun _ u =>
  (upd_cases u).elim (fun e => .inr (e.1 ▸ e.2 ▸ n)) fun e => .inl e.2
theorem stands_eq {α β : Type} {f f' : α → Option β} (g : Stands f f') {z v v'} (a : f z = some v) (b : f' z = some v') : v = v' :=
  Option.some.inj ((g z v a).symm.trans b)
namespace Scene
variable {G : Scene E} {s : Real E} {m m' : Memory E}
/-- o is the opener of the commitment with the handle k. -/
def Item (G : Scene E) (m : Memory E) (k : Handle) (o : Opener) : Prop :=
  (∃ x y, m.slot x = some y ∧ handle none y.no = some k ∧ o = G.opC x) ∨
    ∃ j B a u, m.at' j B a = some u ∧ u.2.1 = k ∧ o = G.opW j u.1.s (B.rid G.P) a
theorem Low.item (h : G.Low s m) {k o} (e : m.opener k = some o) : G.Item m k o :=
  (h.good.seals.owns k (Option.isSome_of_mem e)).imp (fun ⟨x, y, a, b⟩ => ⟨x, y, a, b, (h.slot x y a).2.2 k b o e⟩)
    fun ⟨j, B, a, u, b, c⟩ => ⟨j, B, a, u, b, c, h.opener j B a u b o (c ▸ e)⟩
theorem Of.up (w : Grows m m') {p j B} (o : Of s m p j B) : Of s m' p j B := let ⟨a, b, c, d⟩ := o; ⟨a, b, w.bound _ _ c, d⟩
theorem Low.took (h : G.Low s m) {j W} (e : (m.asked (j, W)).isSome) :
    HasView G.P s.notes.hashed W ∧ ∃ p r msg, Of s m p j W.toFixed ∧ G.Took s p r W msg :=
  let ⟨msg, q⟩ := Option.isSome_iff_exists.1 e; let ⟨a, p, r, b⟩ := h.asked j W msg q; ⟨a, p, r, msg, b⟩
theorem Low.tied (h : G.Low s m) {j W} (e : (m.asked (j, W)).isSome) : ∃ b, m.bound (j, W.toFixed) = some b :=
  let ⟨_, _, _, _, ⟨_, b, q, _⟩, _⟩ := h.took e; ⟨b, q⟩
/-- The invariant after a step, from what is new. -/
theorem Low.of (h : G.Low s m) (st : Step G.P m m') (calm : ¬ m'.bad)
    (tasks : ∀ t ∈ m'.tasks, t ∈ m.tasks ∨ HasTask G.P s.notes.hashed t := by exact fun _ => .inl)
    (slot : ∀ x, ∀ y ∈ m'.slot x, y ∈ m.slot x ∨ y.c = G.commit x ∧ ∃ p ∈ s.world.procs, p.start = x := by exact fun _ _ => .inl)
    (kept : ∀ z, ∀ k ∈ m'.kept z, k ∈ m.kept z ∨ s.world.Keeps z.1 z.2 ∧ ∀ B ∈ k.B,
      (∃ o, G.tossed z.1.task z.2 o = some B ∧ G.Tested s z.1.task o) ∧ (B ∈ m'.born ∨ ∃ L', L' ≠ z.2 ∧ (m.kept (z.1, L')).isSome) := by
      exact fun _ _ => .inl)
    (bound : ∀ z, (m'.bound z).isSome → (m.bound z).isSome ∨ HasBatch G.P s.notes.hashed z.2 := by exact fun _ => .inl)
    (fixed : ∀ z, ∀ f ∈ m'.fixed z, f ∈ m.fixed z ∨ ∃ b ∈ m.bound (z.1, z.2.1), f.2 = G.fixes ⟨z.1, b.1, z.2.1, z.2.2, f.1⟩ := by
      exact fun _ _ => .inl)
    (opener : ∀ k, ∀ o ∈ m'.opener k, o ∈ m.opener k ∨ G.Item m k o := by exact fun _ _ => .inl)
    (asked : ∀ z, ∀ msg ∈ m'.asked z, msg ∈ m.asked z ∨ HasView G.P s.notes.hashed z.2 ∧
      ∃ p r, Of s m p z.1 z.2.toFixed ∧ G.Took s p r z.2 msg := by exact fun _ _ => .inl)
    (sent : ∀ z, ∀ y ∈ m'.sent z, y ∈ m.sent z ∨ ∃ b ∈ m.bound (z.1, z.2.toFixed), y = G.message z.1 b.1 z.2 := by exact fun _ _ => .inl)
    (steered : ∀ z, ∀ p ∈ m'.steered z, p ∈ m.steered z ∨
      ∃ b ∈ m.bound (z.j, z.W.toFixed), G.steered z (G.opW z.j b.1 (z.W.rid G.P) z.a) = some p := by exact fun _ _ => .inl)
    (told : ∀ z, ∀ v ∈ m'.told z, v ∈ m.told z ∨ ∃ y ∈ m.live z, v = G.told y ∧
      ∃ p r msg, Of s m p z.j z.W.toFixed ∧ G.Took s p r z.W msg ∧ Told p r z.o := by exact fun _ _ => .inl)
    (closed : ∀ z, ∀ v ∈ m'.closed z, v ∈ m.closed z ∨ ∃ y ∈ m.live z.1, (∀ l' ∈ z.2 z.1.a, v = G.closed y z.2 l') ∧
      ∃ p r msg, Of s m p z.1.j z.1.W.toFixed ∧ G.Took s p r z.1.W msg ∧ Told p r z.1.o ∧ G.Shut p r y z.2 := by exact fun _ _ => .inl)
    (seen : ∀ x ∈ m'.book.seen, x ∈ m.book.seen ∨ HasInput G.P s.notes.hashed x := by exact fun _ => .inl)
    (starts : m'.starts = m.starts ∨ ∃ x, m.slot x = none ∧ (m'.slot x).isSome ∧ m'.starts = m.starts + 1 := by exact .inl rfl)
    (next : m'.next = m.next ∨ ∃ z, m.kept z = none ∧ (m'.kept z).isSome ∧ m'.next = m.next + z.1.task.extra + 1 := by exact .inl rfl)
    (mus : ∀ μ ∈ m'.mus, μ ∈ m.mus ∨ ∃ W : Content E, ∃ a, m'.settled (W.toFixed, a) = some W ∧ μ = W.μ := by exact fun _ => .inl)
    (freed : ∀ μ ∈ m'.freed, μ ∈ m.freed ∨ ∃ W o v' a ct halves, ∃ l' ∈ v' a, μ = W.μ ∧ m'.Closed G.P (.lock W o v' a ct halves) ∧
      ∀ k ∈ G.P.honest W.t.signers, ∃ y ∈ m'.live ⟨k, W, o, a⟩, Wide.frees G.P G.κ y l' := by exact fun _ => .inl) :
    G.Low s m' := by
  have g := h.good.step st; have w := h.good.grows st
  have item {k o} (e : o ∈ m'.opener k) : G.Item m k o := (opener k o e).elim h.item id
  have tied {j W} (e : (m.asked (j, W)).isSome) {b} (q : b ∈ m'.bound (j, W.toFixed)) : b ∈ m.bound (j, W.toFixed) :=
    let ⟨_, d⟩ := h.tied e; d.trans (congrArg some (stands_eq w.bound d q))
  refine ⟨g, calm, fun t u => (tasks t u).elim (h.tasks t) id, fun x y u => ?_, fun x L k u => ?_,
    fun j B u => (bound _ u).elim (h.bound j B) id, fun j B a f u b q => ?_, fun j B a u q o e => ?_, fun j W msg u => ?_,
    fun j W y u b q => ?_, fun z p u b q => ?_, fun z v u => ?_, fun z v' v u y q => ?_, fun x u => (seen x u).elim (h.seen x) id,
    ?_, ?_, fun μ u => ?_, fun μ u => ?_⟩
  · have := (slot x y u).elim (fun u => ⟨(h.slot x y u).1, (h.slot x y u).2.1⟩) id
    refine ⟨this.1, this.2, fun k q o e => ?_⟩
    rcases item e with ⟨x', y', a, b, c⟩ | ⟨_, _, _, _, a, b, -⟩
    · exact g.slots.one (w.slot _ _ a) u ((handle_eq b).2.symm.trans (handle_eq q).2) ▸ c
    · exact absurd b (at'_kind a q)
  · rcases kept _ k u with u | u
    · exact (h.kept x L k u).imp_right fun c B e => (c B e).imp_right (.imp (w.born ·) (.imp fun _ => .imp_right w.keeps))
    · exact u.imp_right fun c B e => (c B e).imp_right (.imp_right (.imp fun _ => .imp_right w.keeps))
  · rcases fixed _ f u with u | ⟨b', d, e⟩
    · obtain ⟨b', d⟩ := Option.isSome_iff_exists.1 (h.good.chain.fixed u).1
      exact stands_eq w.bound d q ▸ h.fixed j B a f u b' d
    · exact stands_eq w.bound d q ▸ e
  · rcases item e with ⟨_, _, -, b, -⟩ | ⟨j', B', a', u', a, b, c⟩
    · exact absurd rfl (at'_kind q b)
    · obtain ⟨rfl, rfl, rfl⟩ := Wide.at'_inj g (w.at' a) q b
      obtain rfl : u' = u := Option.some.inj ((w.at' a).symm.trans q)
      exact c
  · exact ((asked _ msg u).elim (h.asked j W msg) id).imp_right (.imp fun _ => .imp fun _ => .imp_left (Of.up w))
  · rcases sent _ y u with u | ⟨b', d, e⟩
    · exact h.sent j W y u b (tied (h.good.chain.sent (Option.isSome_of_mem u)) q)
    · exact stands_eq w.bound d q ▸ e
  · rcases steered z p u with u | ⟨b', d, e⟩
    · exact h.steered z p u b (tied (h.good.chain.sent (h.good.chain.steered (Option.isSome_of_mem u)).1) q)
    · exact stands_eq w.bound d q ▸ e
  · rcases told z v u with u | ⟨y', d, e, p, r, msg, f, i⟩
    · obtain ⟨e, p, r, msg, f, i⟩ := h.told z v u
      exact ⟨fun y q => e y (Wide.live_back h.good w (Option.isSome_of_mem u) q), p, r, msg, f.up w, i⟩
    · exact ⟨fun y q => Option.some.inj ((w.live d).symm.trans q) ▸ e, p, r, msg, f.up w, i⟩
  · rcases closed _ v u with u | ⟨y', d, e, p, r, msg, f, i⟩
    · obtain ⟨e, p, r, msg, f, i⟩ := h.closed z v' v u y (Wide.live_back h.good w (h.good.chain.closed (Option.isSome_of_mem u)).1 q)
      exact ⟨e, p, r, msg, f.up w, i⟩
    · obtain rfl : y' = y := Option.some.inj ((w.live d).symm.trans q)
      exact ⟨e, p, r, msg, f.up w, i⟩
  · obtain ⟨U, a, b⟩ := h.starts
    rcases starts with e | ⟨x, n, c, e⟩
    · exact ⟨U, a.trans e.symm, fun x u => w.slot.isSome (b x u)⟩
    · exact ⟨insert x U, by rw [card_insert_of_notMem fun u => by simpa [n] using b x u, a, e],
        forall_mem_insert .. |>.2 ⟨c, fun x u => w.slot.isSome (b x u)⟩⟩
  · obtain ⟨U, a, b⟩ := h.next
    rcases next with e | ⟨z, n, c, e⟩
    · exact ⟨U, e.trans a, fun x u => w.keeps (b x u)⟩
    · exact ⟨insert z U, by rw [sum_insert fun u => by simpa [n] using b z u, ← a, e]; omega,
        forall_mem_insert .. |>.2 ⟨c, fun x u => w.keeps (b x u)⟩⟩
  · exact (mus μ u).elim (fun u => let ⟨W, a, b, c⟩ := h.mus μ u; ⟨W, a, w.settled _ _ b, c⟩) id
  · refine (freed μ u).elim (fun u => ?_) id
    obtain ⟨W, o, v', a, ct, hv, l', b, c, d, e⟩ := h.freed μ u
    exact ⟨W, o, v', a, ct, hv, l', b, c, ⟨w.book.seen d.1, d.2.trans (w.book.sent _ d.1)⟩, fun k q =>
      let ⟨y, f, f'⟩ := e k q; ⟨y, w.live f, f'⟩⟩
end Scene
end Graupel.Resets.Mirror
