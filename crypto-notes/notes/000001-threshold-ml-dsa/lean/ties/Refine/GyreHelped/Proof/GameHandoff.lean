import Refine.GyreHelped.Proof.GameRounds
import Refine.GyreHelped.Proof.Exists
import Refine.GyreHelped.Proof.SignParts
/-! # The hand-off and the calls of G, on both sides -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

variable {P : Setting} {O : Oracles} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes}
  {share : Fin P.N → Layer.KeyShare lock P.N} {p : gyre_helped.key.Public} {sk : Pair} {st : State P.N} {u : Joint P}

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {u v a b} (h : List.Forall₂ R u v) (r : R a b) :
    List.Forall₂ R (u ++ [a]) (v ++ [b]) := List.rel_append h (.cons r .nil)
theorem val_low (x : Fq) : (((x.val % 1024 : ℕ) : Fq)).val = x.val % 1024 :=
  ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem store_spec [Wide] {x} {s : Signer P} (hx : IsSigner O x s) (few : Small s.held) {a : Attempt P} (ha : a.Formed) (me : s.key.me ∈ a.S) :
    ∃ x', store P x a = some x' ∧ IsSigner O x' { s with held := s.held ++ [(a, .held)] } := by
  obtain ⟨v, h1, h2⟩ := some?_exists (exists_vec (R := IsShare) (l := [a]) (by simp [Small]) fun y hy => by
    rw [List.mem_singleton.1 hy]; exact exists_share a ha)
  have len := hx.held.length_eq
  have one : v.val.length = 1 := h2.length_eq
  obtain ⟨l, h3, w, h4, h5, h6⟩ := WP.spec_imp_exists (take_loop_spec x.attempts v 1#usize (by simp [one]) (by unfold Small at few; omega))
  refine ⟨{ x with attempts := l }, by simp only [store, h1, Option.bind_eq_bind, Option.bind_some, some?_ok h3]; rfl, hx.key, hx.nonces, ?_, hx.issued⟩
  obtain ⟨sh, t, r1, r2, e⟩ := List.forall₂_cons_right_iff.1 h2
  rw [e, List.forall₂_nil_right_iff.1 r2] at h5
  obtain ⟨b, rfl, rfl⟩ := List.map_eq_singleton_iff.1 h5
  rw [h4]
  exact forall₂_snoc hx.held ⟨r1, me, h6 b (by simp)⟩

theorem model_handoff {m : Layer.State lock P.N} {d S named coord} (c : ¬ Finset.card S ≠ P.T) :
    model sk C K share (.inr (.handoff d S named coord)) m =
      sample (unif (Vec 5 Fq)) >>= fun xi => sample (unif (Vec 6 (ZMod 16))) >>= fun w => sample maskKey >>= fun e =>
        let x := scaled P.a.2 xi (image P.a.2 e) w
        let E := Layer.packE (digits d (rounded d x w))
        let total : Share P.N := (xi, x, E, packMask (modq e.1), fun i => Layer.dot lock (K i) (pack (E, xi, x)))
        sample (Layer.fill (S \ C) (total - (∑ c ∈ S ∩ C, named c) - coord)) >>= fun sh =>
          pure (true, { m with nonces := m.nonces ++ [⟨d, S, sh, fun _ => none, fun _ => none, fun _ => none⟩] }) := if_neg c
theorem model_oracle {m : Layer.State lock P.N} {d j g} : model sk C K share (.inr (.oracle d j g)) m =
    Layer.oracleAt m.table (d, j, g) >>= fun x => pure (x.1, { m with table := x.2 }) := rfl

theorem step_handoff [Wide] (h : Good O C K key share st u) (id d S named coord) : Sim (Next O C K key share)
    (holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K key (.inr (.handoff id d S named coord)) st)
    (joined sk C K share (shim O P C (.inr (.handoff id d S named coord)) u.1) u.2) := by
  have iff : Takes P.T st.logs id S ↔ S.Nodup ∧ S.length = P.T ∧ id ∉ u.1.2 ∧ Small u.1.2 := by
    simp only [Takes, h.ids, Small, List.length_map, List.mem_map, not_exists, not_and, ne_eq]
  simp only [holders, shim, joined]
  by_cases c : Takes P.T st.logs id S
  swap
  · rw [if_pos c, if_pos (mt iff.2 c)]
    exact .pure ⟨rfl, h⟩
  rw [if_neg (not_not.2 c), if_neg (not_not.2 (iff.1 c))]
  obtain ⟨nd, hT, new, few⟩ := c
  have card : ¬ S.toFinset.card ≠ P.T := by rw [List.toFinset_card_of_nodup nd, hT]; simp
  simp only [serve_seq, serve_call, serve_pure]
  rw [model_handoff card]
  simp only [_root_.map_bind, LawfulMonad.bind_assoc]
  refine Sim.same _ fun xi => Sim.same _ fun w => Sim.same _ fun e => Sim.same _ fun sh => ?_
  simp only [pure_bind, map_pure]
  have len := h.logs.length_eq
  have fresh : placeOf (st.logs ++ [⟨id, S, fun _ => none, fun _ => none⟩]) id = st.logs.length := by
    have : st.logs.findIdx (·.id = id) = st.logs.length := List.findIdx_eq_length.2 fun r hr => by simpa using new r hr
    simp [placeOf, List.findIdx_append, this, List.findIdx_cons]
  have step : ∀ j ∈ S.toFinset \ C, ∃ x', store P (st.signer j) ⟨id, S, fun k => ((d k).val % 1024 : ℕ), sh j⟩ = some x' ∧ ∃ s,
      Keeps O K key share (st.logs ++ [⟨id, S, fun _ => none, fun _ => none⟩])
        (u.2.nonces ++ [⟨d, S.toFinset, sh, fun _ => none, fun _ => none, fun _ => none⟩]) j x'
        { u.1.1 j with held := (u.1.1 j).held ++ [(⟨id, S, fun k => ((d k).val % 1024 : ℕ), 0⟩, .held)] } s := fun j hj => by
    obtain ⟨s, k⟩ := h.signer j (mem_sdiff.1 hj).2
    obtain ⟨x', e1, e2⟩ := store_spec (a := ⟨id, S, fun k => ((d k).val % 1024 : ℕ), sh j⟩) k.is (lt_of_le_of_lt k.few few)
      ⟨nd, hT, fun c => by rw [val_low]; exact Nat.mod_lt _ (by decide)⟩ (by rw [k.keys.1]; exact List.mem_toFinset.1 (mem_sdiff.1 hj).1)
    refine ⟨x', e1, _, e2, k.keys, by simp only [k.held, List.map_append]; rfl, ?_, by simpa using k.few, fun b hb => ?_⟩
    · simp only [List.map_append, List.map_singleton]
      refine List.Nodup.append k.nodup (List.nodup_singleton _) fun n hn hn' => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
      obtain ⟨ρ, -, l1, -⟩ := k.live b hb
      exact new ρ (List.mem_of_getElem? l1) ((placeOf_id l1).trans (List.mem_singleton.1 hn'))
    · rcases List.mem_append.1 hb with hb | hb
      · exact (k.live b hb).append _ _
      · obtain rfl := List.mem_singleton.1 hb
        exact ⟨_, _, by rw [fresh]; exact List.getElem?_concat_length, by rw [fresh, len]; exact List.getElem?_concat_length, rfl, rfl,
          fun k => val_low _, rfl, rfl, rfl⟩
  have more : ∀ n T, signersAt st.logs n = some T → signersAt (st.logs ++ [⟨id, S, fun _ => none, fun _ => none⟩]) n = some T :=
    fun n T e => by
      obtain ⟨ρ, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [signersAt, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e1).1, e1]; rfl
  refine .pure ⟨rfl, ?_, by simp only [h.ids, List.map_append]; rfl, forall₂_snoc h.logs ⟨rfl, rfl, rfl⟩, h.one.mono more, h.two.mono more,
    h.three.mono more, h.table, fun j hj => ?_⟩
  · simp only [h.failed, Bool.false_or, decide_eq_false_iff_not, not_exists]
    intro j
    split_ifs with c
    · obtain ⟨x', e, -⟩ := step j c
      simp [e]
    · simp
  · by_cases c : j ∈ S.toFinset \ C
    · obtain ⟨x', e, k⟩ := step j c
      simpa only [if_pos c, e, Option.getD_some] using k
    · obtain ⟨s, k⟩ := h.signer j hj
      simp only [if_neg c, Option.getD_some]
      exact ⟨s, k.is, k.keys, k.held, k.nodup, by simpa using k.few.trans (Nat.le_succ _), fun b hb => (k.live b hb).append _ _⟩

theorem step_oracle (h : Good O C K key share st u) (d j g) : Sim (Next O C K key share)
    (holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K key (.inr (.oracle d j g)) st)
    (joined sk C K share (shim O P C (.inr (.oracle d j g)) u.1) u.2) := by
  simp only [holders, shim, joined, serve_map, serve_call]
  rw [model_oracle, drawAt_eq, h.table]
  simp only [_root_.map_bind, map_pure]
  refine Sim.same _ fun x => .pure ⟨rfl, h.failed, h.ids, h.logs, h.one, h.two, h.three, rfl, h.signer⟩

theorem step_all [Wide] (hp : IsPublic p P) (ht : P.t = image P.a.2 sk) (x st u) (h : Good O C K key share st u) :
    Sim (Next O C K key share) (holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K key x st)
      (joined sk C K share (shim O P C x u.1) u.2) := by
  rcases x with y | _ | _ | _ | _ | _
  exacts [y.elim, step_handoff h _ _ _ _ _, step_one hp h _ _ _, step_two hp h _ _, step_three hp h ht _ _, step_oracle h _ _ _]
end Refine.GyreHelped
