import Refine.Frazil.Proof.Round.Base
/-! # One body of an honest list -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.SeedEngine hiding Fp unpackP pointP
open Refine.Frazil.Proof.Lists (pure_some pure_ok must_ok must_error drawn_some drawn_ok throw_some)
open Common (Bytes Vec)
open seed_engine (Abort)
open Refine.SeedEngine.Large (P Fp unpackP pointP)

instance : Inhabited items.Kit := ⟨⟨0#usize, 0#u64, .new _⟩⟩
theorem must_some {α : Type} (e : Abort) (a : α) : must e (some a) = pure a := rfl
namespace Scene
variable (x : Scene)
/-- The position that waits at signer j, and the body that it sends there. -/
def wait (m : Store) (j : ℕ) (c : Chosen × ℕ) : Waiting :=
  ⟨((m.kit x.positions[c.2]!.2).map (·.1.1)).getD default, ofBatch x.aes (x.s j).keys (x.shared c.2).rid, x.positions[c.2]!.2.2, x.number c.2 c.1⟩
def body (m : Store) (j : ℕ) (o : Opened) (c : Chosen × ℕ) : Try (Opened × Bytes) :=
  if Three x.p then o.bodyThree (x.s j) m (x.wait m j c) else o.bodyTwo (x.s j) m
/-- The signers stand before the body of position i. -/
structure Mid (d : Bytes) (ps : List Chosen) (i : ℕ) (o : ℕ → Opened) : Prop where
  team : Team x.g x.all x.S x.s d o
  lists : ∀ j ∈ members x.S, (o j).positions = x.positions ∧ (o j).picks = ps.map (·.taken) ∧ (o j).accept.length = i
  numbers : ∀ k, ∀ y ∈ ps[k]?, SharesM (m₀ x.p) x.p.f.val x.S (fun j => (o j).numbers[k]!) (x.number k y)
/-- The list after a body. -/
def after (m : Store) (j i : ℕ) (o : Opened) : Opened :=
  { o with chain := chainRejected o.chain (x.key i m j 0), accept := o.accept ++ [x.key i m j 1 ++ List.replicate (64 - (x.key i m j 1).length) 0] }
variable {x}
theorem challenge_eq {o : Opened} {ps : List Chosen} {i : ℕ} {y : Chosen} (h : o.picks = ps.map (·.taken)) (hy : y ∈ ps[i]?) :
    o.challenge i = y.pick.c := by
  funext k
  simp only [Opened.challenge, h, List.getElem?_map, Option.mem_def.1 hy, Option.map_some, Option.getD_some, Chosen.taken]
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn]
theorem Mid.next {d ps i o} {m : ℕ → Store} (h : x.Mid d ps i o) {o' : ℕ → Opened} (e : ∀ j ∈ members x.S, o' j = x.after (m j) j i (o j)) :
    x.Mid d ps (i + 1) o' :=
  ⟨⟨h.team.row, h.team.keys, h.team.signers, fun j hj => by rw [e j hj]; exact h.team.own j hj, fun j hj => by rw [e j hj]; exact h.team.plain j hj, h.team.alone⟩,
    fun j hj => by rw [e j hj]; exact ⟨(h.lists j hj).1, (h.lists j hj).2.1, by simp [after, (h.lists j hj).2.2]⟩,
    fun k y hy => (h.numbers k y hy).congr (fun j hj => by simp only [e j hj, after]) rfl⟩

variable {d : Bytes} {ps : List Chosen} {i : ℕ} {o : ℕ → Opened} {m : ℕ → Store} {y : Chosen}
theorem sealed_eq (h : x.Mid d ps i o) (hy : y ∈ ps[i]?) {j : ℕ} (hj : j ∈ members x.S) {a : stock.Ready × stock.Held}
    (e : (m j).attempt x.positions[i]!.1 = some a) (terms : Bytes) :
    (o j).sealed (x.s j) a.1.data terms (x.key i (m j) j 0) (x.key i (m j) j 1) = (x.after (m j) j i (o j),
      wrapped d i (o j).chain (terms ++ locked d i j (x.key i (m j) j 1) (x.points i y (m j) j))) := by
  obtain ⟨g1, g2, -, g4⟩ := h.team.own j hj
  simp only [Opened.sealed, after, points, e, Option.map_some, Option.getD_some, working_none (h.team.alone j hj), g1, g2, g4, (h.lists j hj).2.2,
    challenge_eq (h.lists j hj).2.1 hy, h.team.plain j hj, Bool.false_eq_true, if_false, List.nil_append, lockKey, h.team.row.1.bare.guarded]
theorem response_eq (h : x.Mid d ps i o) (hm : x.Holds m i)
    (key : ∀ l < lanes x.p, ∀ i, Shares pointQ (-(l + 1 : ℕ)) x.p.f.val x.S (fun j => lanePoints (x.s j).share l i) (x.s₁ i)) :
    response x.p x.S ((rising x.S).map fun j => x.points i y (m j) j) (x.shared i).held.e =
      if Common.size (Common.centred (x.z i y)) < 2 ^ 21 then some (x.z i y) else none := by
  obtain ⟨a, k, st, μ, h1, -, -, -, h5, -⟩ := hm
  refine Eq.trans ?_ (response_holds h.team μ _ _ _ y.pick.c h5 key)
  refine congrArg (response x.p x.S · _) (List.map_congr_left fun j hj => ?_)
  obtain ⟨H, e, -⟩ := found (h1 j (mem_iff.1 hj)).1
  simp only [points, e, Option.map_some, Option.getD_some]
  refine congrArg (pack 23) (List.map_congr_left fun t ht => ?_)
  simp only [respond, (h1 j (mem_iff.1 hj)).2.2 t (List.mem_range.1 ht)]

theorem body_cases (h : x.Mid d ps i o) (hm : x.Holds m i) (hi : i < x.positions.length) (hy : y ∈ ps[i]?) {j : ℕ} (hj : j ∈ members x.S) {r}
    (e : x.body (m j) j (o j) (y, i) = some r) : ∃ terms,
      r = .ok (x.after (m j) j i (o j), wrapped d i (o j).chain (terms ++ locked d i j (x.key i (m j) j 1) (x.points i y (m j) j))) ∧
      terms.length = termsBytes x.p ∧ (x.key i (m j) j 1).length = keyBytes x.p ∧ (¬ Three x.p → ∀ a, (m j).attempt x.positions[i]!.1 = some a → bodyTerms x.p j x.S
        (garblers x.p a.2.turn.val x.positions[i]!.1.2) (o j).numbers[i]! (nats a.1.data.labels.val) (nats a.2.steps.val.val) ((o j).pads (x.s j) 3 i) = some terms) := by
  obtain ⟨a, -, ea, -, -⟩ := hm.kit hj
  obtain ⟨g1, g2, g3, g4⟩ := h.team.own j hj
  obtain ⟨l1, l2, l3⟩ := h.lists j hj
  have a1 := (at_eq (o j) l1 hi).1
  unfold body at e
  split at e
  · rename_i c
    let w := x.wait (m j) j (y, i)
    let terms := paddedK ((o j).pads (x.s j) 3 i) ((rising (o j).signers).map fun l => (w.σ.pointK (seedAt w.index l + 2 * 0) w.kit.slot.val (2 ^ l) +
      inE (deg (x.s j).share.group.profile) (nats w.kit.bits.val)[firstCell (x.s j).share.group.profile w.told]! *
        w.σ.pointK (seedAt w.index l + 2 * 1) w.kit.slot.val (2 ^ l)) * (o j).weightK (x.s j) w.kit.slot.val)
    simp only [Opened.bodyThree, l3, a1, ea] at e
    refine ⟨terms, ?_, ?_, by simp [key, keyBytes, c, kBytes_len], fun n => absurd c n⟩
    · rw [← sealed_eq h hy hj ea, ← Option.some.inj e]
      simp only [key, if_pos c, wait, g2, h.team.ownK x.aes _ _ hj, Nat.mul_zero, Nat.mul_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
        terms, w]
    · rw [padded_length, List.length_map, g3, h.team.signers.1, termsBytes, if_pos c]
  · rename_i c
    simp only [Opened.bodyTwo, l3, a1, ea, g1, g2, g3, must_some, pure_bind] at e
    rcases Lists.bind_some.1 e with ⟨_, e, -⟩ | ⟨terms, et, e⟩
    · obtain ⟨_, -, e⟩ := drawn_some.1 e; cases e
    have et := drawn_ok.1 et
    have len : (x.key i (m j) j 1).length = keyBytes x.p := by
      simp only [key, keyBytes, if_neg c, ea, Option.map_some, Option.getD_some]; simp
    refine ⟨terms, ?_, Lists.kp_bodyTerms_len ⟨h.team.row.1.served, c⟩ (garblers_facts h.team.row.1.served _ _).2.1 et, len,
      fun _ a' e' => by rw [ea] at e'; cases e'; exact et⟩
    rw [pure_some.1 e, ← sealed_eq h hy hj ea]
    simp only [key, if_neg c, ea, Option.map_some, Option.getD_some]

/-- The keys that the coordinator reads from the terms. -/
theorem keys_eq (h : x.Mid d ps i o) (hm : x.Holds m i) (hi : i < x.positions.length) (hy : y ∈ ps[i]?) {r : ℕ → Opened × Bytes}
    (e : ∀ j ∈ members x.S, x.body (m j) j (o j) (y, i) = some (.ok (r j))) : ∃ k₀ k₁ : ℕ → Bytes,
    Board.keysOf x.g x.S x.positions[i]!.1 (x.shared i).held (Desk.cutAt ((rising x.S).map fun j => wrapped d i (o j).chain (r j).2) 0 (termsBytes x.p)) =
      some (some ((rising x.S).map k₀, (rising x.S).map k₁)) ∧
    ∀ j ∈ members x.S, if x.verdict i y then k₁ j = x.key i (m j) j 1 else k₀ j = x.key i (m j) j 0 ∧ k₁ j = x.tried i y (m j) j := by
  have hm' := hm
  obtain ⟨a, k, st, μ, h1, -, -, -, -, h6⟩ := hm
  split at h6
  · rename_i c
    obtain ⟨t1, t2, t3, t4⟩ := h6
    have cell : firstCell x.p (x.number i y) < cells x.p := Nat.mod_lt _ (by rcases cells_mem x.p with e | e | e <;> omega)
    have kit : ∀ j ∈ members x.S, (x.wait (m j) j (y, i)).kit = k j := fun j hj => by
      obtain ⟨t, H, e', -⟩ := foundKit (t3 j hj).2.2
      simp only [wait, e', Option.map_some, Option.getD_some]
    have := (three_holds h.team c x.aes m (fun j => x.wait (m j) j (y, i)) r (x.shared i).rid i x.positions[i]!.2.2 (x.shared i).slot
      (x.number i y) _ x.positions[i]!.1 (x.shared i).held t2 t1 (fun j hj => ⟨(h.lists j hj).2.2, rfl, rfl, rfl, by rw [kit j hj]; exact (t3 j hj).2.1,
        by have := e j hj; rwa [body, if_pos c] at this⟩) ((t4 _ cell).congr (fun j hj => by rw [kit j hj]) rfl)).1
    refine ⟨_, _, this, fun j hj => ?_⟩
    simp only [verdict, tried, key, if_pos c]
    split <;> rename_i b <;> simp [b]
  · rename_i c
    obtain ⟨t1, t2, L, hL, t3⟩ := h6
    choose! terms e2 e3 e4 e5 using fun j hj => body_cases h hm' hi hy (j := j) hj (e j hj)
    have cut : Desk.cutAt ((rising x.S).map fun j => wrapped d i (o j).chain (r j).2) 0 (termsBytes x.p) = (rising x.S).map terms := by
      rw [Desk.cutAt, List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hj := mem_iff.1 hj
      simp only [Function.comp_apply, Except.ok.inj (e2 j hj), wrapped, under_under, List.drop_zero]
      exact List.take_left' (e3 j hj)
    have m0 : m₀ x.p = M₀ x.p := if_neg c
    have hv := h.numbers i y hy
    rw [m0] at hv
    have lt : x.number i y < M₀ x.p := m0 ▸ number_lt i y
    have sums := two_holds h.team c (garblers x.p (x.shared i).turn x.positions[i]!.1.2) i _ (fun j => nats (a j).data.labels.val) st _ _ _
      ((rising x.S).map terms) (length_garblers h.team.row.1.toLoose _ _).1 hv t2 (mapM_map _ _ fun j hj => by
        obtain ⟨H, e', q1, q2⟩ := found (h1 j (mem_iff.1 hj)).1
        have := e5 j (mem_iff.1 hj) c _ e'
        rwa [q1, q2] at this)
    rw [ZMod.val_natCast_of_lt lt] at sums
    obtain ⟨q1, q2⟩ := t3 _ _ sums
    refine ⟨fun j => ((x.shared i).read (x.number i y)).1[j]!, fun j => ((x.shared i).read (x.number i y)).2[j]!,
      by rw [cut, Board.keysOf, Option.mem_def.1 hL]; simp only [q1, Option.map_some], fun j hj => ?_⟩
    have := q2 j hj
    obtain ⟨H, e', -⟩ := found (h1 j hj).1
    simp only [verdict, tried, key, if_neg c, e', Option.map_some, Option.getD_some]
    split <;> rename_i b <;> simpa [b] using this
end Scene

end Refine.Frazil.Honest
