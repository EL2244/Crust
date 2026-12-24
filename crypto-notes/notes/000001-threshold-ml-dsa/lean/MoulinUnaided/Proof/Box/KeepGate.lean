import MoulinUnaided.Proof.Box.AlgSpec
import MoulinUnaided.Proof.Box.KeepGateState
open Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {s : State G} {h : Party G}

namespace Keep
theorem canMake_some {N o} (e : s.canKeygen N = some (h, o)) : lead (G.on N.ρ) = some h ∧ s.made < G.R := by
  simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, e1, _, -, e3⟩ := e
  split_ifs at e3 with c
  cases e3
  exact ⟨e1, c.1⟩
theorem canBatch_some {P key nb x o} (e : s.canBatch P key nb x = some (h, o)) : lead P = some h ∧
    x.out (batch (G.cls key.home).row nb) = some o ∧ s.batches < G.B ∧ s.Takes P key := by
  simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, e1, _, e2, e3⟩ := e
  split_ifs at e3 with c
  cases e3
  exact ⟨e1, e2, c.1, c.2.1⟩
theorem canHand_some {P key N o} (e : s.canReshare P key N = some (h, o)) : lead P = some h ∧ s.reshares < G.Rh ∧ s.Takes P key ∧
    N.ρ ≠ key.home ∧ G.cls N.ρ = G.cls key.home := by
  simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, e1, _, -, e3⟩ := e
  split_ifs at e3 with c
  cases e3
  exact ⟨e1, c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
theorem set_same {α : Type} {l : List α} {i a} (e : l[i]? = some a) : l.set i a = l := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact List.set_getElem_self lt

theorem keeps_make (hR : Reads) (hT : Reduces) (F : D.Facts O) (N : Named G) : Keeps O D (.keygen N) := by
  refine keeps_of_all ?_
  rw [fixed_both]
  refine All.map ?_
  show All (onBox G O (D.1.make N) D.2) fun y => Duo.Facts O (y.1.2, y.2)
  unfold Sim.make
  cases hc : D.1.s.canKeygen N with
  | none => exact All.pure F
  | some x =>
    obtain ⟨h, o⟩ := x
    obtain ⟨hl, cap⟩ := canMake_some hc
    have c : D.2.length = D.1.s.made := F.counts.1
    dsimp only
    rw [onBox_bind, onBox_key, if_pos (c ▸ cap)]
    refine All.bind (R := fun y => ∃ e, y.2 = D.2 ++ [⟨G.cls N.ρ, keyOf e, [], none, none, ⟨[], []⟩⟩])
      (All.map (All.map (All.any fun e => ⟨e, rfl⟩))) ?_
    rintro ⟨_, _⟩ ⟨e, he⟩
    dsimp only at he ⊢; subst he
    have hk (k : KeyState) : (D.2 ++ [k])[D.1.s.made]? = some k := c ▸ List.getElem?_concat_length
    have put (k k' : KeyState) : (D.2 ++ [k]).set D.1.s.made k' = D.2 ++ [k'] := by simp [← c]
    rw [onBox_bind]
    refine All.bind (moveIn_all (hk _) rfl zero_le (.inl rfl)) ?_
    rintro ⟨v, _⟩ he
    dsimp only at he ⊢; subst he
    rw [onBox_bind, put]
    refine All.bind (opens_all (hk _) rfl rfl rfl _) ?_
    rintro _ ⟨qm, rfl⟩
    refine All.called (All.drawn fun ⟨u, ψ⟩ => All.pure ?_)
    rw [put]
    refine F.made hl cap rfl ⟨e, rfl⟩ (fun x hx => ?_) ⟨_, rfl⟩ rfl ⟨rfl, ⟨qm, rfl, rfl⟩, rfl, rfl⟩
    dsimp only at hx
    split_ifs at hx with lives
    · cases hx; exact (hT _ _ _ (hR.2.1 e) lives.2).symm
    · cases hx

theorem keeps_hand (F : D.Facts O) (P key) (N : Named G) : Keeps O D (.reshare P key N) := by
  refine keeps_of_all ?_
  rw [fixed_both]
  refine All.map ?_
  show All (onBox G O (D.1.reshare P key N) D.2) fun y => Duo.Facts O (y.1.2, y.2)
  unfold Sim.reshare
  cases hc : D.1.s.canReshare P key N with
  | none => exact All.pure F
  | some x =>
    obtain ⟨h, o⟩ := x
    obtain ⟨hl, cap, tk, ne, cls⟩ := canHand_some hc
    have has := F.takes tk hl
    obtain ⟨-, -, y3, y4, -⟩ := F.keys _ (holder_mem has.lt)
    dsimp only
    rw [onBox_bind]
    refine All.bind (moveIn_all (Duo.holder_at has.lt) (lookup_none fun y hy => by have := y3 y hy; omega) (by omega)
      (.inr (by rw [has.live]; rfl))) ?_
    rintro ⟨v, _⟩ he
    dsimp only at he ⊢; subst he
    exact All.drawn fun π => All.drawn fun ⟨d, u, ψ⟩ => All.pure (F.handed hl cap tk ne cls)

theorem blocks_all {l : List KeyState} {of r nb : ℕ} {k : KeyState} (hk : l[of]? = some k) (live : k.live.isSome)
    (old : ∀ x ∈ k.tries.blocks, x.1 < 8 * r) (room : k.tries.blocks.length + 8 ≤ 8 * G.B) (a : Fin 8 → Fin 4 → Both Moulin.Fp) :
    All (onBox G O (each 8 fun b => if b.val < nb then under of (.use (.block (blockNo r (b, 0)) (a b))) 0 else pure 0) l)
      fun y => ∃ bs, y.2 = l.set of { k with tries := { k.tries with blocks := k.tries.blocks ++ bs } } ∧ bs.length ≤ 8 ∧
        (∀ x ∈ bs, 8 * r ≤ x.1 ∧ x.1 < 8 * r + 8 ∧ ∀ i, (x.2 i).stage = .made) ∧
        ∀ c < 8, c < nb → (bs.lookup (8 * r + c)).isSome := by
  refine All.each 8 _ (fun b l' => ∃ bs, l' = l.set of { k with tries := { k.tries with blocks := k.tries.blocks ++ bs } } ∧
    bs.length ≤ b ∧ (∀ x ∈ bs, 8 * r ≤ x.1 ∧ x.1 < 8 * r + b ∧ ∀ i, (x.2 i).stage = .made) ∧
    ∀ c < b, c < nb → (bs.lookup (8 * r + c)).isSome) ?_ l ⟨[], by simp [set_same hk], le_rfl, nofun, nofun⟩
  rintro b _ ⟨bs, rfl, few, new, made⟩
  have lt := b.2
  rw [onBox_ite]
  split_ifs with c
  · have none : bs.lookup (8 * r + b) = none := lookup_none fun y hy => by have := new y hy; omega
    refine (block_all (set_at hk { k with tries := { k.tries with blocks := k.tries.blocks ++ bs } }) live
      (lookup_none fun y hy => ?_) ?_ _ _).mono ?_
    · rcases List.mem_append.1 hy with hy | hy
      · have := old y hy; unfold blockNo; omega
      · have := new y hy; unfold blockNo; dsimp only; omega
    · simp only [List.length_append]; omega
    rintro ⟨_, _⟩ ⟨τ, hτ, rfl⟩
    refine ⟨bs ++ [(8 * r + b, τ)], by rw [List.set_set, List.append_assoc]; rfl, by simpa using few, fun x hx => ?_,
      fun c lt lt' => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · have := new x hx
        exact ⟨this.1, by omega, this.2.2⟩
      · cases List.mem_singleton.1 hx
        exact ⟨by simp, by simp, hτ⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
      · simp [List.lookup_append, made c lt lt']
      · rw [lookup_last none]; rfl
  · exact All.pure ⟨bs, rfl, by omega, fun x hx => ⟨(new x hx).1, by have := new x hx; omega, (new x hx).2.2⟩,
      fun c' lt lt' => made c' (by omega) lt'⟩

theorem keeps_batch (hU : Untied) (F : D.Facts O) (P key nb) (x : Script G) : Keeps O D (.batch P key nb x) := by
  refine keeps_of_all ?_
  rw [fixed_both]
  refine All.map ?_
  show All (onBox G O (D.1.batch P key nb x) D.2) fun y => Duo.Facts O (y.1.2, y.2)
  unfold Sim.batch
  cases hc : D.1.s.canBatch P key nb x with
  | none => exact All.pure F
  | some y =>
    obtain ⟨h, o⟩ := y
    obtain ⟨hl, out, cap, tk⟩ := canBatch_some hc
    have has := F.takes tk hl
    obtain ⟨-, -, -, -, y5, y6, -⟩ := F.keys _ (holder_mem has.lt)
    dsimp only
    rw [onBox_bind]
    refine All.bind (blocks_all (Duo.holder_at has.lt) (by rw [has.live]; rfl) y5 (by omega) _) ?_
    rintro ⟨e, _⟩ ⟨bs, he, few, new, made⟩
    dsimp only at he ⊢; subst he
    refine All.called (All.drawn fun ⟨π, π'⟩ => All.drawn fun dth => All.drawn fun ⟨d, u⟩ => All.pure ?_)
    refine F.batched hl cap tk few new fun i y hy => ?_
    rw [if_pos rfl] at hy
    obtain ⟨y1, h1, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨y0, h0, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨z1, -, z3⟩ := ((hU G x).1 _ _ _ out).2 i y0 h0
    exact ⟨made _ i.1.2 z1, by rw [h1]; rfl, z3⟩
end Keep

theorem keepsGate : Reads → Reduces → Untied → KeepsGate := fun hR hT hU => ⟨Duo.init_facts, fun G O D _ F => by
  refine ⟨fun z => keeps_of_all ?_, fun ρ v => keeps_of_all ?_, keeps_of_all ?_, keeps_make hR hT F, keeps_batch hU F,
    keeps_hand F⟩ <;> rw [both_play O rfl]
  · simp only [answer, fixed_map]
    exact All.map (All.map (All.any fun _ => F))
  · simp only [answer, State.toss, fixed_ite]
    split_ifs
    · rw [fixed_map]
      exact All.map (All.map (All.any fun _ => F.of_same
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩ rfl rfl rfl))
    · exact All.map (All.pure F)
  · exact All.map (All.pure F)⟩
end MoulinUnaided.Box
