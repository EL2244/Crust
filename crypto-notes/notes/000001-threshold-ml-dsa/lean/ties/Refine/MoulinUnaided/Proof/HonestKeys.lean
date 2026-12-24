import Refine.MoulinUnaided.Proof.HonestTakes
import Refine.MoulinUnaided.Proof.Plays
/-! # Pair keys agree, and the coordinator's last step is the model's -/
namespace Refine.MoulinUnaided.Wire.Run
open Common _root_.Moulin _root_.MoulinUnaided Classical

theorem xor_comm' (a b : Bytes) : xor a b = xor b a := by
  unfold xor; rw [List.zipWith_comm]; simp only [Nat.xor_comm]
theorem mapM_ok {α β ε} {f : α → Except ε β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (by simp), mapM_ok fun b hb => h b (by simp [hb])]; rfl
theorem of_mapM {α β ε} [Inhabited β] [DecidableEq α] {f : α → Except ε β} : ∀ {l : List α} {r}, l.mapM f = .ok r →
    ∃ g : α → β, r = l.map g ∧ ∀ a ∈ l, f a = .ok (g a) := fun {l r} h => by
  refine ⟨fun a => match f a with | .ok b => b | .error _ => default, ?_⟩
  induction l generalizing r with
  | nil => cases h; simp
  | cons a l ih =>
    rw [List.mapM_cons] at h
    rcases e : f a with _ | b <;> rw [e] at h
    · cases h
    rcases e' : l.mapM f with _ | t <;> rw [e'] at h <;> cases h
    obtain ⟨h1, h2⟩ := ih e'
    exact ⟨by simp [e, h1], List.forall_mem_cons.2 ⟨by simp [e], h2⟩⟩
theorem mem_keyed {ps : Parties} {i j} : j ∈ ps.keyed i ↔ j ≠ i ∧ j ∈ ps.places .all ∧ (¬ ps.reshare ∨ ps.IsNew i ∨ ps.IsNew j) := by
  simp [Parties.keyed, mem_others', and_assoc]
theorem lookup_map {β} (g : ℕ → β) {j} : ∀ {l : List ℕ}, j ∈ l → (l.map fun a => (a, g a)).lookup j = some (g j)
  | a :: l, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : j = a
    · simp [e]
    · rw [show (j == a) = false by simpa using e]; exact lookup_map g ((List.mem_cons.1 h).resolve_left e)

theorem paired : Paired := by
  intro O K ps ch coins old new seed ctx mine x h
  have ex i (hi : i ∈ ps.places .all) : mine i = (ps.keyed i).map (x i) := by
    obtain ⟨e1, e2, e, -⟩ := h i hi
    obtain ⟨y, ey, -⟩ := of_mapM e
    rw [e1, e2] at ey
    refine ey.trans (List.map_congr_left fun j hj => ?_)
    have lt := List.idxOf_lt_length_of_mem hj
    simp only [x]
    rw [ey, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  have hx i (hi : i ∈ ps.places .all) := (h i hi).2.2.2
  have back {i j} (hi : i ∈ ps.places .all) (hj : j ∈ ps.keyed i) : i ∈ ps.keyed j := by
    obtain ⟨a, -, c⟩ := mem_keyed.1 hj; exact mem_keyed.2 ⟨a.symm, hi, by tauto⟩
  let key (i j : ℕ) : Bytes := let cts := if j < i then [(x j i).1, (x i j).1] else [(x i j).1, (x j i).1]
    xor ((O.prf (x i j).2 (purpose "pair") ([ps.number i, ps.number j, ctx] ++ cts)).first 32)
      ((O.prf (x j i).2 (purpose "pair") ([ps.number j, ps.number i, ctx] ++ cts)).first 32)
  refine ⟨fun i => { ch i with key := fun j => (((ps.keyed i).map fun a => (a, key i a)).lookup j).getD ((ch i).key j) }, fun i hi => ⟨?_, fun j hj => ?_⟩⟩
  · obtain ⟨e1, e2, -⟩ := h i hi
    have parts : cut ((mine i).map fun _ => 1568) ((ps.keyed i).flatMap fun k => (x k i).1) = (ps.keyed i).map fun k => (x k i).1 := by
      rw [ex i hi, List.map_map]
      exact cut_map' _ _ _ fun k hk => (hx k (mem_keyed.1 hk).2.1 i (back hi hk)).2
    rw [setKeys, parts, e1, e2, ex i hi, List.zip_map', show (ps.keyed i).zip ((ps.keyed i).map fun k => (x i k, (x k i).1)) =
      (ps.keyed i).map fun k => (k, x i k, (x k i).1) by
        conv_lhs => rw [← List.map_id (ps.keyed i), List.map_map, List.zip_map']
        rfl, List.mapM_map, mapM_ok (g := fun a => (a, key i a)) fun k hk => ?_]
    · dsimp only; rw [e1, e2]; rfl
    · simp only [Function.comp, (hx k (mem_keyed.1 hk).2.1 i (back hi hk)).1]; rfl
  · have ne := (mem_keyed.1 hj).1
    simp only [lookup_map _ hj, lookup_map _ (back hi hj), Option.getD_some, key]
    rw [xor_comm']
    by_cases c : j < i
    · rw [if_pos c, if_neg (by omega)]
    · rw [if_neg c, if_pos (by omega)]

variable {g : (z : IdealSigner.Oracle) → z.Answer}
theorem both_pick (A mu w) : ∃ x, Both g (pick (fun y => ora (.hash y)) A mu w) (pick call A mu w) x :=
  ⟨_, (Both.each 16 fun _ => (Both.hash _).map _).bind ((Both.each 16 fun _ => (Both.hash _).map _).bind (.pure _))⟩
theorem both_accepts (pk msg s) : ∃ x, Both g (accepts (fun y => ora (.hash y)) 55 pk msg s) (accepts call 55 pk msg s) x :=
  ⟨_, Both.bind (Both.bind (Both.bind ((Both.hash _).bind ((Both.hash _).bind (.pure _))) ((Both.hash _).bind (.pure _)))
    ((Both.hash _).bind (.pure _))) (.pure _)⟩
theorem _root_.Refine.MoulinUnaided.Wire.Both.then {α β : Type} {p p'} {a : α} (h : Both g p p' a) (F : α → β) :
    Both g (p >>= fun y => Pure.pure (F y)) (p' >>= fun y => Pure.pure (F y)) (F a) := h.bind (.pure _)
/-- The share of v goes with the pick, which reads the key, the message and public values alone. -/
theorem shareV_eq (f : Fixed) (msg t W') {mu x} (hm : Both g (digest (fun y => ora (.hash y)) f.pk msg) (digest call f.pk msg) mu)
    (hx : Both g (pick (fun y => ora (.hash y)) f.pk.A mu (Moulin.unpack W' + t.a.pub)) (pick call f.pk.A mu (Moulin.unpack W' + t.a.pub)) x) :
    ∃ v : Moulin.Pick → Fp, f.shareV (fun y => g (.hash y)) msg t W' = x.map fun p => (p, v p) := by
  unfold Fixed.shareV Fixed.mu Attempt.openV
  rw [value_eq hm.2]
  exact ⟨_, value_eq (hx.then _).2⟩
theorem both_assemble (pk msg p W' pub ypub Z) : ∃ s, Both g (assemble (fun y => ora (.hash y)) pk msg p W' pub ypub Z)
    (assemble call pk msg p W' pub ypub Z) s ∧ ∀ x ∈ s, Gives (fun y => g (.hash y)) (accepts call 55 pk msg x) True := by
  unfold assemble
  dsimp only
  generalize (⟨p.ct, _, _⟩ : Sig) = s
  obtain ⟨c, hc⟩ := both_accepts (g := g) pk msg s
  refine ⟨_, hc.then fun ok => if ok then some s else none, fun x hx => ?_⟩
  split_ifs at hx with ok
  · cases hx; exact eq_true ok ▸ hc.2
  · cases hx
theorem gathers : Gathers := by
  intro g ok n m key msg k pub W' Z f t H A e1 e2 e3
  obtain ⟨mu, hm⟩ := both_digest (g := g) f.pk msg
  obtain ⟨x, hx⟩ := both_pick (g := g) f.pk.A mu (Moulin.unpack W' + t.a.pub)
  obtain ⟨v, e⟩ := shareV_eq f msg t W' hm hx
  rw [e, Machine.gather, play_ora]
  dsimp only
  rw [← e1, hm.play, ← e2, show g (.expandA key.1) = f.pk.A by rw [e1], hx.play]
  rcases x with _ | p
  · rfl
  obtain ⟨s, ha, -⟩ := both_assemble (g := g) f.pk msg p W' t.a.pub t.ypub Z
  dsimp only [Option.map]
  rw [show liftVec k.lift₁ pub.1 0 = t.ypub from e3.symm, ha.play, Fixed.signature, value_eq ha.2]; rfl
end Refine.MoulinUnaided.Wire.Run
