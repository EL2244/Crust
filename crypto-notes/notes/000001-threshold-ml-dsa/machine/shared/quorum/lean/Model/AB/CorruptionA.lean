import Model.AB.Frame
import Model.AB.Eng
/-! The corruptions on sharings, and the moves on both sides. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex hk hidK hidB liveOf)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
namespace Fl
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {τ : Tb}

/-- The corruption of place x is that of c on sharing m. -/
def Asked (σ : SE) (x : Nat × Id) (m : Nat) (c : Id) : Prop :=
  σ.ix x.1 = some m ∧ ∃ r, σ.c.runs[x.1]? = some r ∧ Stores r.1.R x.2 ∧ c = down r.1.R x.2
abbrev Got := Nat → Id → (Nat → Sec) × List (Ix → FP)
def on (σ : SE) (C : Nat → List Id) (sh : Nat → Id → Sec) (got : Got) : SE := { σ with C := C, sh := sh, got := got }
def onZ (z : ZF N) (C : Nat → List Id) : ZF N := ({ z.1 with C := C }, z.2)
noncomputable def ans (k : FKey) (z : ZF N) : Got := fun m i => (fun b => match z.1.h.bats[b]?, z.1.rd b with
    | some B, some (m', d, V) => if m' = m then AW.low ((z.1.full k z.2.1 B.f b m d V).out k B i) else .zero
    | _, _ => .zero,
  z.1.h.bats.zipIdx.map fun B => if (z.1.rd B.2).map (·.1) = some m then AW.slice i B.1.lt else fun _ => 0)
theorem Asked.one {σ x m c m' c'} (a : Asked σ x m c) (b : Asked σ x m' c') : m' = m ∧ c' = c := by
  obtain ⟨a1, r, a2, -, rfl⟩ := a; obtain ⟨b1, r', b2, -, rfl⟩ := b
  cases a1.symm.trans b1; cases a2.symm.trans b2; exact ⟨rfl, rfl⟩
theorem upd2_at {β : Type} (g : Nat → Id → β) (m c v m' c') : upd2 g m c v m' c' = if m' = m ∧ c' = c then v else g m' c' := by
  unfold upd2 E2E.upd
  by_cases a : m' = m <;> by_cases b : c' = c <;> simp [a, b]
theorem run_asks (σ : SE) (z : ZF N) (rd : ∀ b, b < z.1.h.bats.length → z.1.rd b ≠ none) (S : Nat → Prop) :
    ∀ (pl : List (Nat × Id)) (C sh got D), (∀ m, S m → C m = D m ∧ (C m).Nodup) →
    (∀ x ∈ pl, ∀ m c, Asked σ x m c → S m ∧ c.val < 128 ∧ c ∉ C m ∧ ∃ F, z.1.shs[m]? = some F ∧
      ∀ l : List Id, l.Nodup → (∀ c' ∈ l, c' ∈ C m ∨ ∃ y ∈ pl, Asked σ y m c') → l.length ≤ F.f) →
    pl.Pairwise (fun x y => ∀ m c, Asked σ x m c → ¬ Asked σ y m c) →
    ∃ C' sh' got' D', (∀ G, exF E k n (SE.asks pl (on σ C sh got)) (onZ z D) τ G = G (on σ C' sh' got') (onZ z D') τ) ∧
      (∀ m, S m → C' m = D' m ∧ (C' m).Nodup) ∧ (∀ m c, c ∈ C' m ↔ c ∈ C m ∨ ∃ y ∈ pl, Asked σ y m c) ∧
      ∀ m c, if ∃ y ∈ pl, Asked σ y m c then sh' m c = tru k z m c ∧ got' m c = ans k z m c else sh' m c = sh m c ∧ got' m c = got m c
  | [], C, sh, got, D, e, _, _ => ⟨C, sh, got, D, fun _ => exF_ret .., e, by simp, by simp⟩
  | x :: pl, C, sh, got, D, e, h, p => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    by_cases q : ∃ m c, Asked σ x m c
    · obtain ⟨m, c, a⟩ := q
      obtain ⟨s, lt, nc, F, hF, len⟩ := h x List.mem_cons_self m c a
      have nd : (c :: C m).Nodup := List.nodup_cons.2 ⟨nc, (e m s).2⟩
      have mem : ∀ m' c', c' ∈ E2E.upd C m (c :: C m) m' ↔ c' ∈ C m' ∨ Asked σ x m' c' := fun m' c' => by
        unfold E2E.upd; split
        · next w => subst w; rw [List.mem_cons, or_comm]; exact or_congr_right ⟨fun v => v ▸ a, fun v => (a.one v).2⟩
        · next w => exact ⟨.inl, fun v => v.resolve_right fun u => w (a.one u).1⟩
      obtain ⟨C', sh', got', D', r1, r2, r3, r4⟩ := run_asks σ z rd S pl (E2E.upd C m (c :: C m)) (upd2 sh m c (tru k z m c))
        (upd2 got m c (ans k z m c)) (E2E.upd D m (c :: D m)) (fun m' s' => by
          unfold E2E.upd; split
          · exact ⟨by rw [(e m s).1], nd⟩
          · exact e m' s') (fun y hy m' c' b => by
          obtain ⟨s', lt', nc', F', hF', len'⟩ := h y (List.mem_cons_of_mem _ hy) m' c' b
          refine ⟨s', lt', fun v => ((mem m' c').1 v).elim nc' fun u => p1 y hy m' c' u b, F', hF', fun l nl hl => len' l nl fun d hd => ?_⟩
          rcases hl d hd with v | ⟨w, v1, v2⟩
          · exact ((mem m' d).1 v).imp_right fun u => ⟨x, List.mem_cons_self, u⟩
          · exact .inr ⟨w, List.mem_cons_of_mem _ v1, v2⟩) p2
      refine ⟨C', sh', got', D', fun G => ?_, r2, fun m' c' => by rw [r3, mem, _root_.or_assoc]; simp only [List.mem_cons, exists_eq_or_imp],
        fun m' c' => ?_⟩
      · have l := len _ nd fun d hd => (List.mem_cons.1 hd).elim (fun v => .inr ⟨x, List.mem_cons_self, v ▸ a⟩) .inl
        obtain ⟨a1, r, a2, a3, rfl⟩ := a
        rw [← r1 G, SE.asks, show (on σ C sh got).ix x.1 = some m from a1, show (on σ C sh got).c.runs[x.1]? = some r from a2]
        dsimp only
        rw [if_neg (not_not_intro a3), exF_ask]
        simp only [funZ, AW.funS, AW.funG, show (onZ z D).1.shs[m]? = some F from hF]
        rw [if_neg (not_not_intro ⟨lt, by show _ ∉ D m; rw [← (e m s).1]; exact nc, by show (D m).length < _; rw [← (e m s).1]; exact l, rd⟩),
          PB.ex_map, PB.ex_ret]
        rfl
      · have v := r4 m' c'
        simp only [upd2_at] at v
        split at v
        · next w => rw [if_pos (let ⟨y, y1, y2⟩ := w; ⟨y, List.mem_cons_of_mem _ y1, y2⟩)]; exact v
        · next w =>
          split at v
          · next u => obtain ⟨rfl, rfl⟩ := u; rw [if_pos ⟨x, List.mem_cons_self, a⟩]; exact v
          · next u =>
            rw [if_neg fun ⟨y, y1, y2⟩ => (List.mem_cons.1 y1).elim (fun t => u (a.one (t ▸ y2))) fun t => w ⟨y, t, y2⟩]; exact v
    · have o : ∀ m c, (∃ y ∈ x :: pl, Asked σ y m c) ↔ ∃ y ∈ pl, Asked σ y m c := fun m c => by
        simp only [List.mem_cons, exists_eq_or_imp]; exact or_iff_right fun v => q ⟨m, c, v⟩
      simp only [o] at h ⊢
      obtain ⟨C', sh', got', D', r1, r⟩ := run_asks σ z rd S pl C sh got D e (fun y hy => h y (List.mem_cons_of_mem _ hy)) p2
      refine ⟨C', sh', got', D', fun G => ?_, r⟩
      rw [← r1 G, SE.asks]
      split
      · next m r a1 a2 => rw [if_pos fun v => q ⟨m, _, a1, r, a2, v, rfl⟩]
      · rfl
theorem fst_get {l l' : List VS} (e : l'.map (·.1) = l.map (·.1)) {n : Nat} {r : VS} (h : l[n]? = some r) : ∃ y, l'[n]? = some (r.1, y) := by
  have := congrArg (·[n]?) e
  simp only [List.getElem?_map, h, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨⟨a, y⟩, b, rfl⟩ := this
  exact ⟨y, b⟩
theorem moves_eq {X : Explain} {T T' : Nat → VS → Id → Sec × (Ix → FP)} : ∀ (pl : List (Nat × Id)) (l l' : List VS), l'.map (·.1) = l.map (·.1) →
    (∀ x ∈ pl, ∀ r r', l[x.1]? = some r → l'[x.1]? = some r' → ∀ b : LR, b.R.kind = r.1.R.kind → b.cs = r.1.cs → b.md = r.1.md →
      b.corruption X x.2 (T' x.1 (b, r'.2) x.2).1 (T' x.1 (b, r'.2) x.2).2 = b.corruption X x.2 (T x.1 (b, r.2) x.2).1 (T x.1 (b, r.2) x.2).2) →
    (moves X T' pl l').1 = (moves X T pl l).1 ∧ (moves X T' pl l').2.map (·.1) = (moves X T pl l).2.map (·.1)
  | [], _, _, e, _ => ⟨rfl, e⟩
  | x :: pl, l, l', e, h => by
    unfold moves
    cases a : l[x.1]? with
    | none =>
      cases a' : l'[x.1]? with
      | none => exact moves_eq pl l l' e fun y hy => h y (List.mem_cons_of_mem _ hy)
      | some r => obtain ⟨y, b⟩ := fst_get e.symm a'; rw [a] at b; cases b
    | some r =>
      obtain ⟨y, a'⟩ := fst_get e a
      have f := h x List.mem_cons_self r _ a a' r.1 rfl rfl rfl
      rw [a']; dsimp only at f ⊢; rw [f]
      have kp := corruption_keeps (X := X) (b := r.1) x.2 (T x.1 r x.2).1 (T x.1 r x.2).2
      generalize r.1.corruption X x.2 (T x.1 r x.2).1 (T x.1 r x.2).2 = w at kp
      have := moves_eq (X := X) (T := T) (T' := T') pl (l.set x.1 (w.2, r.2)) (l'.set x.1 (w.2, y)) (by rw [List.map_set, List.map_set, e])
        fun u hu t t' b1 b2 b c1 c2 c3 => by
          rcases get_set a b1 with ⟨q, rfl⟩ | ⟨q, b1⟩ <;> rcases get_set a' b2 with ⟨q', rfl⟩ | ⟨q', b2⟩
          · exact h u (List.mem_cons_of_mem _ hu) r (r.1, y) (q ▸ a) (q ▸ a') b (c1.trans (by show w.2.R.kind = _; rw [kp.1]; rfl))
              (c2.trans kp.2.1) (c3.trans kp.2.2.1)
          · exact absurd q q'
          · exact absurd q' q
          · exact h u (List.mem_cons_of_mem _ hu) t t' b1 b2 b c1 c2 c3
      exact ⟨congrArg _ this.1, this.2⟩
theorem up_down {R : Par} {i : Id} (h : Stores R i) : (down R i).val < 128 ∧ upS R (down R i) = i := by
  unfold down upS; split
  · next q => have l := h.1 q; exact ⟨by rw [Fin.sub_def]; have := i.isLt; show (256 - 128 + i.val) % 256 < _; omega, by grind⟩
  · next q => exact ⟨Nat.lt_of_not_le fun l => q (h.2 l), rfl⟩
theorem down_up (R : Par) {c : Id} (h : c.val < 128) : Stores R (upS R c) ∧ c = down R (upS R c) := by
  unfold Stores down upS; split
  · next q => exact ⟨iff_of_true q (by rw [Fin.add_def]; show _ ≤ (c.val + 128) % 256; omega), by grind⟩
  · next q => exact ⟨iff_of_false q (by omega), rfl⟩
theorem side_len {R : Par} (ok : R.Ok) {l : List Id} (nd : l.Nodup) (h : ∀ c ∈ l, c.val < 128 ∧ R.C (upS R c) = true) : l.length ≤ deg R := by
  have n2 : (l.map (upS R)).Nodup := List.pairwise_map.2 (nd.imp_of_mem fun {a b} ha hb ne e =>
    ne ((down_up R (h a ha).1).2.trans (e ▸ (down_up R (h b hb).1).2.symm)))
  rw [← List.length_map (upS R)]
  unfold deg; split
  · next q =>
    refine Nat.le_trans (n2.length_le_of_subset fun x hx => ?_) (ok.N_ok q).2.2.2.2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, _root_.decide_eq_true ((down_up R (h c hc).1).1.1 q)⟩, (h c hc).2⟩
  · next q =>
    refine Nat.le_trans (n2.length_le_of_subset fun x hx => ?_) ok.S_cor
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _,
      _root_.decide_eq_true (Nat.lt_of_not_le fun v => q ((down_up R (h c hc).1).1.2 v))⟩, (h c hc).2⟩

end Fl
end E2E.AB
