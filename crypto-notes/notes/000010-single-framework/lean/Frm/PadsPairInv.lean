import Frm.PadsPairFill
namespace Frm.Sum
open Skel Skel.Dist Classical Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt K L X O : Type} [CommRing K] [Mod K X] [Mod K O]

theorem mem_pairs {x : GReq Pt L X O} {i : Pt} {l : List Pt} {k} : k ∈ pairs x i l ↔ ∃ j ∈ l, k = (x, i, j) ∨ k = (x, j, i) := by
  simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
theorem part_congr {T T' : Tab Pt L X O} {x i l} (h : ∀ k ∈ pairs x i l, T k = T' k) : part K T x i l = part K T' x i l :=
  msum_congr fun j m => by rw [h _ (mem_pairs.2 ⟨j, m, .inl rfl⟩), h _ (mem_pairs.2 ⟨j, m, .inr rfl⟩)]
/-- **The pairwise pads of a set add up to zero.** -/
theorem part_sum (T : Tab Pt L X O) (x : GReq Pt L X O) (l : List Pt) : msum K l (fun i => part K T x i l) = 0 := by
  simp only [part, msum_add, neg, ← smul_msum]
  rw [msum_swap l l fun i j => (T (x, j, i)).getD 0, add_neg]
theorem part_put (T : Tab Pt L X O) {x i j l} (hn : l.Nodup) (hj : j ∈ l) (ne : j ≠ i) (y : O) :
    part K (put T (x, i, j) (some y)) x i l = part K (put T (x, i, j) (some 0)) x i l + y := by
  have o : ∀ (b : Pt) (z : O), put T (x, i, j) (some z) (x, b, i) = T (x, b, i) := fun b z =>
    put_ne _ _ fun e => ne (congrArg (·.2.2) e).symm
  have p := List.perm_cons_erase hj
  unfold part
  rw [msum_perm p, msum_perm p, msum_cons, msum_cons, put_self, put_self, o, o, Option.getD_some, Option.getD_some,
    Mod.zero_add (K := K), Mod.add_assoc (K := K), Mod.add_comm (K := K) y]
  congr 2
  refine msum_congr fun b m => ?_
  have : (x, i, b) ≠ (x, i, j) := fun e => (hn.mem_erase_iff.1 m).1 (congrArg (·.2.2) e)
  rw [o, o, put_ne _ _ this, put_ne _ _ this]
theorem Filled.put {ι : Type} {l : List ι} {k : ι} (hk : k ∈ l) {T T₀ : ι → Option O} (h : T k = none) {z : O}
    (f : Filled (l.erase k) (put T k (some z)) T₀) (y : O) : Filled l T (put T₀ k (some y)) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · have ne : a ≠ k := fun e => by rw [e, h] at ha; cases ha
    rw [put_ne _ _ ne, f.1 a (by rw [put_ne _ _ ne]; exact ha), put_ne _ _ ne]
  · by_cases e : a = k
    · rw [e, put_self]; rfl
    · rw [put_ne _ _ e]; exact f.2.1 a ((List.mem_erase_of_ne e).2 ha)
  · have ne : a ≠ k := fun e => ha (e ▸ hk)
    rw [put_ne _ _ ne, f.2.2 a fun m => ha (List.mem_of_mem_erase m), put_ne _ _ ne]

def Seen (cor : Pt → Bool) (k : PKey Pt L X O) : Prop := cor k.2.1 = true ∨ cor k.2.2 = true
/-- The pads over the honest members are the parts among honest members, and the simulator holds the values that are seen. -/
structure Paired (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (mk : Pt → Mark Pt L X O) (T : Tab Pt L X O)
    (pd : Msgs Pt L X O) (V : Tab Pt L X O) : Prop where
  ok : ∀ i x, (mk i).asked x = true → cor i = false ∧ i ∈ x.r.W ∧ x.r.W.Nodup
  sent : ∀ i x, i ∈ keys (pd x) → (mk i).sent x = true ∧ cor i = false ∧ i ∈ x.r.W
  nd : ∀ x, (keys (pd x)).Nodup
  seen : ∀ k, Seen cor k → T k = V k
  fresh : ∀ x a b, cor a = false → cor b = false → a ∉ keys (pd x) → b ∉ keys (pd x) → T (x, a, b) = none
  val : ∀ x, ∀ e ∈ pd x, e.2 = part K T x e.1 (honest cor x.r.W) ∧ ∀ k ∈ pairs x e.1 (honest cor x.r.W), (T k).isSome
variable {cor : Pt → Bool} {d : Dist O} {mk : Pt → Mark Pt L X O} {T V : Tab Pt L X O} {pd : Msgs Pt L X O}
theorem hidden {x : GReq Pt L X O} {i} (hi : cor i = false) {k} (m : k ∈ pairs x i (honest cor x.r.W)) : ¬ Seen cor k := by
  obtain ⟨j, hj, e | e⟩ := mem_pairs.1 m <;> subst e <;> have := (List.mem_filter.1 hj).2 <;> simp_all [Seen]
theorem Paired.start : Paired K cor (fun _ => ({} : Mark Pt L X O)) (fun _ => none) (fun _ => []) fun _ => none :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ => List.nodup_nil, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, nofun⟩
theorem Paired.ask (h : Paired K cor mk T pd V) {i x} (o : cor i = false ∧ i ∈ x.r.W ∧ x.r.W.Nodup) :
    Paired K cor (put mk i { mk i with asked := put (mk i).asked x true }) T pd V := by
  refine ⟨fun j y m => ?_, fun j y m => ?_, h.nd, h.seen, h.fresh, h.val⟩
  · by_cases e : j = i
    · subst e; rw [put_self] at m
      by_cases e' : y = x
      · subst e'; exact o
      · simp only [put_ne _ _ e'] at m; exact h.ok j y m
    · rw [put_ne _ _ e] at m; exact h.ok j y m
  · rw [put_keep Mark.sent mk i ?_]
    · exact h.sent j y m
    · rfl
theorem Paired.more (h : Paired K cor mk T pd V) {T' V'} (a : ∀ k, Seen cor k → T' k = V' k) (b : ∀ k, ¬ Seen cor k → T' k = T k) :
    Paired K cor mk T' pd V' :=
  ⟨h.ok, h.sent, h.nd, a, fun x i j hi hj m n => (b _ (by simp [Seen, hi, hj])).trans (h.fresh x i j hi hj m n), fun x e he => by
    have c := (h.sent e.1 x (List.mem_map.2 ⟨e, he, rfl⟩)).2.1
    exact ⟨(h.val x e he).1.trans (part_congr fun k m => (b k (hidden c m)).symm),
      fun k m => by rw [b k (hidden c m)]; exact (h.val x e he).2 k m⟩⟩
theorem Paired.send (h : Paired K cor mk T pd V) {i x} (a : (mk i).asked x = true) (n : i ∉ keys (pd x)) {T'}
    (f : Filled (pairs x i (honest cor x.r.W)) T T') :
    Paired K cor (put mk i { mk i with sent := put (mk i).sent x true }) T'
      (put pd x ((i, part K T' x i (honest cor x.r.W)) :: pd x)) V := by
  have o := h.ok i x a
  have old : ∀ y, ∀ e ∈ pd y, e.2 = part K T' y e.1 (honest cor y.r.W) ∧ ∀ k ∈ pairs y e.1 (honest cor y.r.W), (T' k).isSome := fun y e he =>
    ⟨(h.val y e he).1.trans (part_congr fun k m => (f.1 k ((h.val y e he).2 k m)).symm), fun k m => f.1.some ((h.val y e he).2 k m)⟩
  refine ⟨fun j y => ?_, fun j y k => ?_, fun y => ?_, fun k s => ?_, fun y u v ha hb m n => ?_, fun y e he => ?_⟩
  · rw [put_keep Mark.asked mk i ?_]
    · exact h.ok j y
    · rfl
  · by_cases e' : y = x
    · subst e'; rw [put_self] at k
      by_cases e : j = i
      · subst e; simp only [put_self]; exact ⟨trivial, o.1, o.2.1⟩
      · rw [put_ne _ _ e]; exact h.sent j y ((List.mem_cons.1 k).resolve_left e)
    · rw [put_ne _ _ e'] at k
      by_cases e : j = i
      · subst e; simp only [put_self, put_ne _ _ e']; exact h.sent _ y k
      · rw [put_ne _ _ e]; exact h.sent j y k
  · by_cases e' : y = x
    · subst e'; rw [put_self]; exact List.nodup_cons.2 ⟨n, h.nd _⟩
    · rw [put_ne _ _ e']; exact h.nd y
  · exact (f.2.2 k fun m => hidden o.1 m s).trans (h.seen k s)
  · by_cases e' : y = x
    · subst e'; rw [put_self] at m n
      have m := not_or.1 fun z => m (List.mem_cons.2 z); have n := not_or.1 fun z => n (List.mem_cons.2 z)
      refine (f.2.2 _ fun z => ?_).trans (h.fresh y u v ha hb m.2 n.2)
      obtain ⟨j, -, e | e⟩ := mem_pairs.1 z
      · exact m.1 (congrArg (·.2.1) e)
      · exact n.1 (congrArg (·.2.2) e)
    · rw [put_ne _ _ e'] at m n
      refine (f.2.2 _ fun z => ?_).trans (h.fresh y u v ha hb m n)
      obtain ⟨j, -, e | e⟩ := mem_pairs.1 z <;> exact e' (congrArg (·.1) e)
  · by_cases e' : y = x
    · subst e'; rw [put_self] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, f.2.1⟩
      · exact old y e he
    · rw [put_ne _ _ e'] at he; exact old y e he
theorem Paired.last (h : Paired K cor mk T pd V) {i x} (a : (mk i).asked x = true) (n : i ∉ keys (pd x)) {T'} (f : Ext T T')
    (l : Last cor (pd x) x.r.W i) : part K T' x i (honest cor x.r.W) = neg K (msum K (pd x) (·.2)) := by
  have o := h.ok i x a
  have p : (i :: keys (pd x)).Perm (honest cor x.r.W) :=
    (List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨n, h.nd x⟩) (o.2.2.sublist List.filter_sublist)).2 fun j => by
      simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro (rfl | m)
        · exact ⟨o.2.1, o.1⟩
        · exact ⟨(h.sent j x m).2.2, (h.sent j x m).2.1⟩
      · rintro ⟨m, c⟩
        by_cases e : j = i
        · exact .inl e
        · exact .inr (l j m c e)
  have z := part_sum (K := K) T' x (honest cor x.r.W)
  rw [← msum_perm p, msum_cons, keys, msum_map, msum_congr (g := (·.2)) fun e he =>
    ((h.val x e he).1.trans (part_congr fun k m => (f k ((h.val x e he).2 k m)).symm)).symm] at z
  exact add_cancel (K := K) (z.trans ((add_neg (K := K) _).symm.trans (Mod.add_comm (K := K) _ _)))

noncomputable def ppH (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) :
    Step (Tab Pt L X O) (Pt × GReq Pt L X O) O := (pairPads K cor d).hon
/-- One pad: the pad over the honest members plus the part that is seen is distributed as the pairwise pad. -/
theorem Paired.message (hd : Flat K d) (h : Paired K cor mk T pd V) {i x} (a : (mk i).asked x = true ∧ (mk i).sent x = false)
    (F : O × Tab Pt L X O → Rat) (F' : O × Msgs Pt L X O → Tab Pt L X O → Rat) (h0 : ∀ r V, 0 ≤ F' r V)
    (hF : ∀ p T' pd' V', Paired K cor (put mk i { mk i with sent := put (mk i).sent x true }) T' pd' V' →
      F (p + part K V' x i (x.r.W.filter cor), T') ≤ F' (p, pd') V') :
    (ppH K cor d T (i, x)).E F ≤ (pdH K cor d pd (i, x)).E fun r => (fill d (pairs x i (x.r.W.filter cor)) V).E (F' r) := by
  have n : i ∉ keys (pd x) := fun m => by rw [(h.sent i x m).1] at a; cases a.2
  have o := h.ok i x a.1
  have sn : ∀ k ∈ pairs x i (x.r.W.filter cor), Seen cor k := fun k m => by
    obtain ⟨j, hj, rfl | rfl⟩ := mem_pairs.1 m
    · exact .inr (List.mem_filter.1 hj).2
    · exact .inl (List.mem_filter.1 hj).2
  have p : (pairs x i x.r.W).Perm (pairs x i (honest cor x.r.W) ++ pairs x i (x.r.W.filter cor)) := by
    unfold pairs; rw [← List.flatMap_append]
    exact (List.perm_append_comm.trans (List.filter_append_perm cor x.r.W)).symm.flatMap_right _
  have two : ∀ T', Filled (pairs x i (honest cor x.r.W)) T T' →
      (fill d (pairs x i (x.r.W.filter cor)) T').E (fun U => F (part K U x i x.r.W, U)) ≤
        (fill d (pairs x i (x.r.W.filter cor)) V).E (F' (part K T' x i (honest cor x.r.W),
          put pd x ((i, part K T' x i (honest cor x.r.W)) :: pd x))) := fun T' f => by
    have h' := h.send a.1 n f
    refine fill_both _ sn h'.seen _ _ fun U V' s t => ?_
    rw [show part K U x i x.r.W = part K T' x i (honest cor x.r.W) + part K V' x i (x.r.W.filter cor) from
      (msum_split (K := K) x.r.W cor _).trans (by
        rw [← part_congr fun k m => t k (hidden o.1 m), ← part_congr fun k m => s k (sn k m)]; rfl)]
    exact hF _ _ _ _ (h'.more s t)
  rw [pdH_new n, E_map]
  refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans ((fill_perm p T _).trans (fill_append _ _ T _)))) ?_
  by_cases l : Last cor (pd x) x.r.W i
  · rw [if_pos l, E_pure]
    refine E_le_const _ (E_nonneg _ (h0 _)) fun T' s => ?_
    have f := fill_supp _ s
    rw [← h.last a.1 n f.1 l]; exact two T' f
  · rw [if_neg l]
    obtain ⟨j, hj, cj, ne, nj⟩ : ∃ j, j ∈ x.r.W ∧ cor j = false ∧ j ≠ i ∧ j ∉ keys (pd x) :=
      Classical.byContradiction fun z => l fun j a b c => Classical.byContradiction fun e => z ⟨j, a, b, c, e⟩
    have mj : j ∈ honest cor x.r.W := List.mem_filter.2 ⟨hj, by simp [cj]⟩
    have mk' : (x, i, j) ∈ pairs x i (honest cor x.r.W) := mem_pairs.2 ⟨j, mj, .inl rfl⟩
    have z := h.fresh x i j o.1 cj n nj
    rw [fill_fresh mk' z 0]
    refine E_le_const _ (E_nonneg _ fun _ => E_nonneg _ (h0 _)) fun T₀ s => ?_
    refine Rat.le_trans (E_mono _ fun y => ?_) (le_of_eq' (hd.shift (part K (put T₀ (x, i, j) (some 0)) x i (honest cor x.r.W)) _))
    have e := part_put (K := K) (x := x) T₀ (o.2.2.sublist List.filter_sublist) mj ne y
    have t := two _ ((fill_supp _ s).put mk' z y)
    simp only [honest] at t; rw [e] at t; exact t
theorem Paired.read (h : Paired K cor mk T pd V) (k) (f f' : Option O × Tab Pt L X O → Rat)
    (hf : ∀ a T' V', Paired K cor mk T' pd V' → f (a, T') ≤ f' (a, V')) : (readPair cor d T k).E f ≤ (readPair cor d V k).E f' := by
  unfold readPair; split
  · rename_i s
    have := fill_both (d := d) (p := Seen cor) [k] (fun a m => List.mem_singleton.1 m ▸ s) h.seen (fun T' => f (T' k, T'))
      (fun V' => f' (V' k, V')) fun T' V' a b => by rw [a k s]; exact hf _ _ _ (h.more a b)
    simpa only [fill, E_bind, E_pure, E_map] using this
  · simp only [E_pure]; exact hf _ _ _ h

end Frm.Sum
