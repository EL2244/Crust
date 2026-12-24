import MoulinMajority.Proof.CallShutSec
import MoulinMajority.Proof.CallSteps
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Cells
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.Byte
open Moulin.Engine (nth)
variable {G : Setup} {g : Fix'} {s s' s'' : HiddenStore G} {k : Kit G}

structure Wider (s s' : HiddenStore G) : Prop where
  (names : s'.names = s.names) (pairs : s'.pairs = s.pairs) (tagged : s'.tagged = s.tagged) (fixed : s'.fixed = s.fixed)
  (shown : s.disclosed <+: s'.disclosed) (long : ∀ b, .inr b ∈ s'.names → b.length = 64)
  (one : ∀ p ∈ s'.disclosed, p.2.length = 64 ∧ ∀ p' ∈ s'.disclosed, p.1 = p'.1 → p.2 = p'.2)
theorem Wider.refl (C : Clean s) : Wider s s :=
  ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, C.long, fun p m => ⟨(C.shown p m).1, fun p' m' => ((C.shown p m).2 p' m').1⟩⟩
theorem Wider.trans (h : Wider s s') (h' : Wider s' s'') : Wider s s'' :=
  ⟨h'.names.trans h.names, h'.pairs.trans h.pairs, h'.tagged.trans h.tagged, h'.fixed.trans h.fixed, h.shown.trans h'.shown, h'.long, h'.one⟩
theorem Wider.shows (h : Wider s s') {n x} (u : Shows s n x) : Shows s' n x :=
  ⟨u.1, u.2.imp (h.names ▸ ·) fun ⟨c, a, b⟩ => ⟨c, h.names ▸ a, h.shown.subset b⟩⟩
theorem at_show (W : Wider s'' s) (n : ℕ) :
    At (onCells g) (fun r => Wider s r.2 ∧ (n < s.names.length → Shows r.2 n r.1)) (s.answer k (.disclose n [])) := by
  simp only [HiddenStore.answer]
  rcases he : s.names.getD n (.inr []) with c | b
  · have go (x : Bytes) (len : x.length = 64) (same : ∀ p ∈ s.disclosed, p.1 = c → p.2 = x) :
        Wider s { s with disclosed := s.disclosed ++ [(c, x)], fixed := s.fixed ++ [] } ∧ (n < s.names.length →
          Shows { s with disclosed := s.disclosed ++ [(c, x)], fixed := s.fixed ++ [] } n x) := by
      refine ⟨⟨rfl, rfl, rfl, List.append_nil _, List.prefix_append .., W.long, fun p m => ?_⟩,
        fun hn => ⟨len, .inr ⟨c, by rw [← he]; exact getD_of hn, by simp⟩⟩⟩
      rcases List.mem_append.1 m with m | m
      · refine ⟨(W.one p m).1, fun p' m' e => (List.mem_append.1 m').elim (fun m' => (W.one p m).2 p' m' e) fun m' => ?_⟩
        cases List.mem_singleton.1 m'; exact same p m e
      · cases List.mem_singleton.1 m
        refine ⟨len, fun p' m' e => (List.mem_append.1 m').elim (fun m' => (same p' m' e.symm).symm) fun m' => ?_⟩
        cases List.mem_singleton.1 m'; rfl
    refine at_map ?_
    rcases e : s.disclosed.lookup c with _ | x
    · refine at_map (at_any fun v => go _ List.length_ofFn fun p m e' => ?_)
      have := lookup_some (a := p.1) (b := p.2) m
      rw [e', e] at this; cases this
    · have m := lookup_mem e
      exact at_pure (go x (W.one _ m).1 fun p m' e' => (W.one p m').2 _ m e')
  · refine at_pure ⟨⟨rfl, rfl, rfl, rfl, List.prefix_rfl, W.long, W.one⟩, fun hn => ?_⟩
    have := (getD_of hn).trans (congrArg some he)
    exact ⟨W.long b (List.mem_of_getElem? this), .inl this⟩
theorem Wider.later (C : Clean s) (h : Wider s s') (q : Quiet s s') : Clean s' ∧ Later g s s' := by
  have old (p) (m : p ∈ s'.disclosed) (o : p.1 ∈ s.disclosed.map (·.1)) : p ∈ s.disclosed := by
    obtain ⟨p', m', e⟩ := List.mem_map.1 o
    rw [show p = p' from Prod.ext e.symm ((h.one p m).2 p' (h.shown.subset m') e.symm)]; exact m'
  refine ⟨⟨h.long, fun p m => ⟨(h.one p m).1, fun p' m' => ⟨(h.one p m).2 p' m', fun e => ?_⟩⟩, h.fixed ▸ C.fixed⟩,
    h.names ▸ List.prefix_rfl, h.pairs ▸ List.prefix_rfl, h.tagged ▸ List.Subset.refl _, fun _ _ => h.shows, ?_⟩
  · by_cases a : p.1 ∈ s.disclosed.map (·.1)
    · by_cases b : p'.1 ∈ s.disclosed.map (·.1)
      exacts [((C.shown p (old p m a)).2 p' (old p' m' b)).2 e, (q p' m' b).2 p m e]
    · exact ((q p m a).2 p' m' e.symm).symm
  rintro n w y u ⟨e, hn, rfl, hc⟩
  refine ⟨e, h.names ▸ hn, congrArg _ ?_, fun c he => (hc c he).imp_right (·.imp_right (·.imp
    (fun m => List.map_subset _ h.shown.subset m) (h.fixed ▸ ·)))⟩
  rcases e with c | b
  · exact own_congr (by rw [h.fixed])
  · obtain ⟨extra, he⟩ := h.shown
    have mb := List.mem_of_getElem? hn
    have same (P : ℕ × Bytes → Bool) (h1 : ∀ p, P p → encode [p.2] <+: encode (b :: y)) : s'.disclosed.find? P = s.disclosed.find? P := by
      rw [← he, List.find?_append]
      rcases e : s.disclosed.find? P with _ | x
      · refine List.find?_eq_none.2 fun p m u => ?_
        have m' : p ∈ s'.disclosed := he ▸ List.mem_append_right _ m
        by_cases a : p.1 ∈ s.disclosed.map (·.1)
        · exact List.find?_eq_none.1 e p (old p m' a) u
        · exact (q p m' a).1 (prefix_eq (C.long b mb) (h.one p m').1 (h1 p u) ▸ mb)
      · rfl
    simp only [HiddenStore.gAt, Sum.elim_inr, HiddenStore.ask]
    rw [same _ fun p u => (of_decide_eq_true u).2]
    split
    exacts [own_congr (by rw [h.fixed]), rfl]
theorem _root_.MoulinMajority.ByteBlame.Road.seenOf : SeenOf := fun G g s n x w y u C sh ⟨e, hn, hu, _⟩ ne => by
  rw [← hu]
  rcases sh.2 with h | ⟨c, h, m⟩ <;> cases hn.symm.trans h
  · rfl
  · refine congrArg (Hop.eval (onCells g)) ?_
    simp only [HiddenStore.gAt, Sum.elim_inl, HiddenStore.ask]
    have pre : encode [x] <+: encode (x :: y) := encode_append [x] y ▸ List.prefix_append ..
    split
    swap
    · rename_i e
      exact (List.find?_eq_none.1 e _ m (decide_eq_true ⟨ne, pre⟩)).elim
    · rename_i p e
      have mp := List.mem_of_find?_eq_some e
      have e2 : p.2 = x := prefix_eq sh.1 (C.shown p mp).1 (by have := List.find?_some e; exact (of_decide_eq_true this).2)
      have e1 : p.1 = c := ((C.shown p mp).2 _ m).2 e2
      rw [e1, e2, show encode (x :: y) = encode [x] ++ encode y from encode_append [x] y, List.drop_left]
theorem _root_.MoulinMajority.ByteBlame.Road.showsEq : ShowsEq := fun G s n n' x x' C e h h' => by
  rcases h.2 with a | ⟨c, a, m⟩ <;> rcases h'.2 with b | ⟨c', b, m'⟩ <;> cases a.symm.trans (e.trans b)
  · rfl
  · exact ((C.shown _ m).2 _ m').1 rfl
end MoulinMajority.ByteBlame.Road.Cells
