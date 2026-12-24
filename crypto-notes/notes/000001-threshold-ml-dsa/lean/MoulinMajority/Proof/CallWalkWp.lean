import MoulinMajority.Proof.CallSteps
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Common.Hop (eval)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' z'' : St G}

section
theorem Steady.free {I : St G → Prop} {c} (hI : Steady k g I) (h : Free k g c z z') (hz : I z) : I z' := by
  induction h with
  | refl => exact hz
  | tail _ h ih => obtain ⟨x, -, y, hy⟩ := h; exact hI x _ y _ ih hy
end

variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz

omit F ok law hz in
theorem Grown.refl (z : St G) : Grown g z z :=
  ⟨⟨List.prefix_rfl, List.prefix_rfl, fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩, fun _ h => h, le_rfl, fun _ h => h,
    fun a h => ⟨a, h, rfl, rfl, List.suffix_rfl, rfl⟩⟩
omit F ok law hz in
theorem Grown.trans (h : Grown g z z') (h' : Grown g z' z'') : Grown g z z'' :=
  ⟨⟨h.later.names.trans h'.later.names, h.later.pairs.trans h'.later.pairs, List.Subset.trans h.later.tagged h'.later.tagged,
    fun _ _ u => h'.later.shows _ _ (h.later.shows _ _ u), fun _ _ _ _ u => h'.later.stands _ _ _ _ (h.later.stands _ _ _ _ u)⟩,
    List.Subset.trans h.hashes h'.hashes, h.links.trans h'.links, List.Subset.trans h.recs h'.recs, fun a u => by
      obtain ⟨b, m1, e1, e2, e3, e4⟩ := h.runs a u; obtain ⟨c, m2, f1, f2, f3, f4⟩ := h'.runs b m1
      exact ⟨c, m2, f1.trans e1, f2.trans e2, e3.trans f3, f4.trans e4⟩⟩
omit F ok law hz in
theorem Spared.trans {c} (h : Spared c z z') (h' : Spared c z' z'') : Spared c z z'' := fun l u => by
  obtain ⟨a, b⟩ := h l u; obtain ⟨a', b'⟩ := h' l a
  refine ⟨a', ?_⟩
  revert b b'; rcases l.runBelow with e | e <;> exact fun b b' => b'.trans b
theorem free_frame {c} (h : Free k g c z z') : Good k g z' ∧ Grown g z z' ∧ ∀ e ∈ c, Spared e z z' := by
  induction h with
  | refl => exact ⟨hz, .refl _, fun _ _ l u => ⟨u, by rcases l.runBelow with e | e <;> rfl⟩⟩
  | tail _ h ih =>
    obtain ⟨x, n, y, hy⟩ := h
    obtain ⟨a, b⟩ := F.frames G k g ok law x _ y _ ih.1 hy
    refine ⟨(F.goods G k g ok law).1 x _ y _ ih.1 hy, ih.2.1.trans a, fun e he => (ih.2.2 e he).trans (b e fun u => n ?_)⟩
    cases x <;> first | exact u.elim | exact List.mem_singleton.1 u ▸ he
omit hz in
theorem good_steady : Steady k g (Good k g) := (F.goods G k g ok law).1
omit F ok law hz in
theorem Bad.grown {key} (h : Bad g key z) (e : Grown g z z') : Bad g key z' := by
  refine h.imp (fun ⟨x, u, v⟩ => ⟨x, e.hashes u, v⟩) fun ⟨x, ⟨S, K, past, o, d, f, n⟩, a, ha, u1, u2, u3⟩ =>
    ⟨x, ⟨S, K, past, o, d, fun j hj => ?_, n⟩, ?_⟩
  · obtain ⟨y, m1, f1, f2, f3, f4⟩ := f j hj; obtain ⟨y', m2, e1, e2, e3, e4⟩ := e.runs y m1
    exact ⟨y', m2, e1.trans f1, e2.trans f2, f3.trans e3, e4 ▸ f4⟩
  · obtain ⟨a', m2, -, e2, ⟨x, e3⟩, -⟩ := e.runs a ha
    refine ⟨a', m2, by simp [← e3, u1], ?_, e2 ▸ u3⟩
    rwa [Transcript.reply, ← e3, List.reverse_append, List.getD_append _ _ _ _ (by simpa [List.length_pos_iff] using u1)]
omit F ok law hz in
theorem Bad.more {key R R'} (h : Bad g (key, R) z) (e : R ⊆ R') : Bad g (key, R') z :=
  h.imp_right fun ⟨x, u, a, ha, u1, u2, u3⟩ => ⟨x, u, a, ha, u1, e u2, u3⟩
end MoulinMajority.ByteBlame.Road
