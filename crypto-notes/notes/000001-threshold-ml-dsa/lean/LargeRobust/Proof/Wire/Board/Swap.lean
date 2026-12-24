import LargeRobust.Proof.Wire.Board.Pads

/-! # Wraps, locks and tags move to cells of their own, until a guess is right -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open LargeTables (Profile Listing)
open MoulinCores (coupled_seq coupled_maps coupled_binds)
open LargeFew.Wire (Fair)
open LargeFew.Wire.Fresh (pin)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {α β τ τ' : Type} {g : Fix R}

def Moved : Table R → Prop | .hash _ | .wrapped .. | .locked .. | .tagged .. => True | _ => False
instance (z : Hash W) : AddCommGroup z.Val := match z with | .wrap .. | .lock .. | .tag .. => inferInstance
instance (z : Hash W) : Fintype z.Val := match z with | .wrap .. | .lock .. | .tag .. => inferInstance
theorem law_hash (z : Hash W) : Table.law (R := R) (.hash z) = unif z.Val := by cases z <;> rfl
variable (R) in
def twinCall : (z : Hash W) → OnCells R z.Val
  | .wrap v j _ => call (R := Table.Val) (.wrapped v j) | .lock v j _ => call (R := Table.Val) (.locked v j) | .tag v j _ => call (R := Table.Val) (.tagged v j)
def twinGet (K : Cells R) : (z : Hash W) → Option z.Val | .wrap v j _ => K (.wrapped v j) | .lock v j _ => K (.locked v j) | .tag v j _ => K (.tagged v j)
def twinPut (K : Cells R) : (z : Hash W) → z.Val → Cells R
  | .wrap v j _, w => update K (.wrapped v j) (some w) | .lock v j _, w => update K (.locked v j) (some w) | .tag v j _, w => update K (.tagged v j) (some w)
def off (m : Mine W) : (z : Hash W) → z.Val | .wrap .. => m.number | .lock .. => m.response | .tag .. => (0 : Tag)
abbrev run (q : OnCells R α) (K : Cells R) := lawWith (ro Table.law) q K
theorem twin_none {K : Cells R} {z : Hash W} (h : twinGet K z = none) : run (twinCall R z) K = (unif z.Val).map fun w => (w, twinPut K z w) := by
  cases z <;> exact (lawWith_call ..).trans (ro_none _ h)
theorem twin_some {K : Cells R} {z : Hash W} {w} (h : twinGet K z = some w) : run (twinCall R z) K = .pure (w, K) := by
  cases z <;> exact (lawWith_call ..).trans (ro_some _ h)
theorem up_self (K : Cells R) (c : Table R) (w : c.Val) : update K c (some w) c = some w := update_self ..
theorem up_ne (K : Cells R) {c c' : Table R} (h : c' ≠ c) (w : c.Val) : update K c (some w) c' = K c' := update_of_ne h ..
theorem get_put (K : Cells R) (z : Hash W) (w) : twinGet (twinPut K z w) z = some w := by cases z <;> exact up_self K _ _
theorem put_hash (K : Cells R) (z : Hash W) (w y) : twinPut K z w (.hash y) = K (.hash y) := by cases z <;> simp only [twinPut] <;> exact up_ne K (by simp) _
variable (C g) in
def Spot (z : Hash W) : Prop := Shape C z ∧ (at' z).2.2 = g (.key (at' z).1 (at' z).2.1)
theorem get_put_ne (K : Cells R) {z y : Hash W} (hz : Spot C g z) (hy : Spot C g y) (ne : y ≠ z) (w) : twinGet (twinPut K z w) y = twinGet K y := by
  cases z <;> cases y <;> simp only [twinGet, twinPut] <;> refine up_ne K (fun e => ?_) _ <;> cases e <;> exact ne (congrArg _ (hy.2.trans hz.2.symm))
variable (C' g) in
abbrev offAt (N : Names W) (x : Values W) (z : Hash W) : z.Val := off (pts R C' (g (.blinds (at' z).1.attempt)) N (at' z).1 x (at' z).2.1) z
abbrev Sets (W : Wires p) := (z : Hash W) → Option z.Val
variable (C C' g) in
structure Sw (Rd : Reading W) (T K : Cells R) (σ : Sets W) : Prop where
  plain : ∀ z, ¬ Spot C g z → T (.hash z) = K (.hash z) ∧ σ z = none
  tie : ∀ z, Spot C g z → T (.hash z) = none ∧ twinGet K z = none ∨ ∃ N x w, ((at' z).1, N, x) ∈ Rd ∧ T (.hash z) = some w ∧ twinGet K z = some (offAt C' g N x z + w)
  set : ∀ z, σ z ≠ none → σ z = T (.hash z)
variable {Rd : Reading W} {T K : Cells R} {σ : Sets W} {M : Notes W} {v : View W} {N N' : Names W} {x x' : Values W} {j : p.Party}
theorem Sw.mono (h : Sw C C' g Rd T K σ) {Rd'} (s : Rd ⊆ Rd') : Sw C C' g Rd' T K σ :=
  ⟨h.plain, fun z hz => (h.tie z hz).imp_right fun ⟨N, x, w, a, b⟩ => ⟨N, x, w, s a, b⟩, h.set⟩
theorem read_spot (h : Sw C C' g Rd T K σ) (pair : ∀ y ∈ Rd, ∀ y' ∈ Rd, Pair y y') {z} (hz : Spot C g z) (m : ((at' z).1, N, x) ∈ Rd) :
    Coupled (fun r r' => r'.1 = offAt C' g N x z + r.1 ∧ Sw C C' g Rd r.2 r'.2 σ ∧ r.2 (.hash z) = some r.1 ∧ ∀ y w, T (.hash y) = some w → r.2 (.hash y) = some w) 1 0
      (run (call (R := Table.Val) (.hash z)) T) (run (twinCall R z) K) := by
  rw [run, lawWith_call]
  rcases h.tie z hz with ⟨a, b⟩ | ⟨N', x', w, m', a, b⟩
  · have sh (o : z.Val) : ((unif z.Val).map fun w => (w, twinPut K z w)) = (unif z.Val).map fun w => (o + w, twinPut K z (o + w)) := by
      conv_lhs => rw [← unif_map_equiv (Equiv.addLeft o), PMF.map_comp]
      rfl
    rw [ro_none _ a, twin_none b, law_hash, sh (offAt C' g N x z)]
    have ne {y} (e : y ≠ z) : (Table.hash y : Table R) ≠ .hash z := fun c => e (by cases c; rfl)
    refine coupled_maps _ fun w _ => ?_
    dsimp only
    refine ⟨rfl, ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩, up_self .., fun y u e => ?_⟩
    · rw [up_ne T (ne (by rintro rfl; exact hy hz)), put_hash]; exact h.plain y hy
    · by_cases c : y = z
      · subst c; exact .inr ⟨N, x, w, m, up_self .., get_put ..⟩
      · rw [up_ne T (ne c), get_put_ne K hz hy c]; exact h.tie y hy
    · rw [up_ne T (ne (by rintro rfl; exact hy ((h.set _ hy).trans a)))]; exact h.set y hy
    · rw [up_ne T (ne (by rintro rfl; cases a.symm.trans e))]; exact e
  · rw [ro_some _ a, twin_some b]
    exact Coupled.pure ⟨by rw [offAt, offAt, pts_same (pair _ m' _ m) hz.1.2.1], h, a, fun _ _ => id⟩
theorem read_junk (h : Sw C C' g Rd T K σ) {c : Table R} (hc : (∃ v j, c = .wrapped v j ∧ v.poly ≠ none) ∨ ∃ v j, c = .locked v j ∧ v.poly = none) {r}
    (hr : r ∈ (run (call (R := Table.Val) c) K).support) : Sw C C' g Rd T r.2 σ := by
  rw [run, lawWith_call] at hr
  have e (y) (ne : y ≠ c) : r.2 y = K y := by rw [(mem_ro _ hr).1, update_of_ne ne]
  refine ⟨fun z hz => by rw [e _ (by rcases hc with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> nofun)]; exact h.plain z hz, fun z hz => ?_, h.set⟩
  rw [show twinGet r.2 z = twinGet K z by
    rcases hc with ⟨_, _, rfl, c⟩ | ⟨_, _, rfl, c⟩ <;> cases z <;> refine e _ fun d => ?_ <;> cases d
    exacts [c hz.1.2.2.2, hz.1.2.2.2 c]]
  exact h.tie z hz
theorem couple_right {γ : Type} {Rel : α → β → Prop} {μ : PMF α} (l : PMF γ) {f : γ → PMF β} (h : ∀ c ∈ l.support, Coupled Rel 1 0 μ (f c)) : Coupled Rel 1 0 μ (l.bind f) :=
  fun F F' a b => by
    rw [one_mul, add_zero, mean_bind, ← mean_const l (mean μ F)]
    exact mean_mono _ fun c hc => by simpa using h c hc F F' a b
theorem moved_hard (z : Table R) (h : ¬ Moved z) : pin Moved g z = pure (g z) := if_neg h
theorem moved_soft (z : Table R) (h : Moved z) : pin Moved g z = call z := if_pos h
/-- The tag and the wrap or the lock of j, in both forms. -/
theorem read_seal (h : Sw C C' g Rd T K σ) (pair : ∀ y ∈ Rd, ∀ y' ∈ Rd, Pair y y') (m : (v, N, x) ∈ Rd) (hj : j ∈ hon C v) (t : v.toss ≠ none) (c : v.chal ≠ none) (m₀ : Mine W) :
    let m₁ := pts R C' (g (.blinds v.attempt)) N v x j; let k := g (.key v j)
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Sw C C' g Rd r.2 r'.2 σ ∧ r.2 (.hash (.tag v j k)) = some r.1.1 ∧ (∀ y w, T (.hash y) = some w → r.2 (.hash y) = some w) ∧
      if v.poly = none then r.1.2 = (m₀.number + (r'.1.2.1 - m₁.number), 0) ∧ r.2 (.hash (.wrap v j k)) = some (r'.1.2.1 - m₁.number)
      else r.1.2 = (0, m₀.response + (r'.1.2.2 - m₁.response)) ∧ r.2 (.hash (.lock v j k)) = some (r'.1.2.2 - m₁.response)) 1 0
      (run (ev (pin Moved g) (sealed v m₀ j)) T) (run (do
        let tag : Tag ← call (R := Table.Val) (.tagged v j); let a : W.F ← call (R := Table.Val) (.wrapped v j); let b : Vec 5 Fq ← call (R := Table.Val) (.locked v j)
        pure (tag, a, b)) K) := by
  intro m₁ k
  rw [sealed, ev_bind, ev_key, moved_hard (.key v j) id, pure_bind, ev_bind, ev_tag, moved_soft (.hash _) trivial, run, run, lawWith_seq, lawWith_seq]
  refine coupled_seq (read_spot (z := .tag v j k) h pair ⟨⟨hj, t, c, trivial⟩, rfl⟩ m) ?_
  rintro ⟨τ, T₁⟩ ⟨_, K₁⟩ ⟨rfl, s₁, a₁, k₁⟩
  rw [ev_ite, lawWith_seq]
  split_ifs with d
  · rw [ev_map, ev_wrap, moved_soft (.hash _) trivial, ← bind_pure_comp, lawWith_seq]
    refine coupled_seq (read_spot (z := .wrap v j k) s₁ pair ⟨⟨hj, t, c, d⟩, rfl⟩ m) ?_
    rintro ⟨w, T₂⟩ ⟨_, K₂⟩ ⟨rfl, s₂, a₂, k₂⟩
    rw [lawWith_seq]
    refine couple_right _ fun r hr => Coupled.pure ⟨(zero_add _).symm, read_junk s₂ (.inr ⟨v, j, rfl, d⟩) hr, k₂ _ _ a₁, fun y u e => k₂ _ _ (k₁ y u e), ?_⟩
    have : offAt C' g N x (.wrap v j k) + w - m₁.number = w := add_sub_cancel_left ..
    exact ⟨by dsimp only; rw [this], a₂.trans (congrArg some this.symm)⟩
  · refine couple_right _ fun r hr => ?_
    rw [ev_map, ev_lock, moved_soft (.hash _) trivial, ← bind_pure_comp, lawWith_seq, lawWith_seq]
    refine coupled_seq (read_spot (z := .lock v j k) (read_junk s₁ (.inl ⟨v, j, rfl, d⟩) hr) pair ⟨⟨hj, t, c, d⟩, rfl⟩ m) ?_
    rintro ⟨w, T₂⟩ ⟨_, K₂⟩ ⟨rfl, s₂, a₂, k₂⟩
    refine Coupled.pure ⟨(zero_add _).symm, s₂, k₂ _ _ a₁, fun y u e => k₂ _ _ (k₁ y u e), ?_⟩
    have : offAt C' g N x (.lock v j k) + w - m₁.response = w := add_sub_cancel_left ..
    exact ⟨by dsimp only; rw [this], a₂.trans (congrArg some this.symm)⟩
def ws (M : Notes W) (σ : Sets W) : Notes W := { M with set := σ }
theorem Sw.put (h : Sw C C' g Rd T K σ) {z w} (hz : Spot C g z) (e : T (.hash z) = some w) : Sw C C' g Rd T K (update σ z (some w)) :=
  ⟨fun y hy => ⟨(h.plain y hy).1, (update_of_ne (by rintro rfl; exact hy hz) ..).trans (h.plain y hy).2⟩, h.tie, fun y hy => by
    by_cases c : y = z
    · subst c; rw [update_self, e]
    · rw [update_of_ne c] at hy ⊢; exact h.set y hy⟩
theorem reveal_swap (h : Sw C C' g Rd T K σ) (pair : ∀ y ∈ Rd, ∀ y' ∈ Rd, Pair y y') (m : (v, N, x) ∈ Rd) (t : v.toss ≠ none) (c : v.chal ≠ none)
    (e : M.names = N) (e' : M.values = fun _ => x) :
    Coupled (fun r r' => r.1 = M ∧ ∃ σ', r'.1 = ws M σ' ∧ Sw C C' g Rd r.2 r'.2 σ' ∧ (∀ z, σ z ≠ none → σ' z ≠ none) ∧ ∀ z, Spot C g z → (at' z).1 = v → σ' z ≠ none) 1 0
      (run (ev (pin Moved g) (touch C M v)) T) (run (ev (pin Moved g) ((ws M σ).reveal C C' v)) K) := by
  rw [touch, Notes.reveal, ev_bind, ev_points C' (moved_hard _ id), pure_bind, ev_foldlM, ev_foldlM]
  refine (LargeFew.Wire.Locks.coupled_fold (fun l r r' => (∀ i ∈ l, i ∈ hon C v) ∧ r.1 = M ∧ ∃ σ', r'.1 = ws M σ' ∧ Sw C C' g Rd r.2 r'.2 σ' ∧ (∀ z, σ z ≠ none → σ' z ≠ none) ∧
    ∀ z, Spot C g z → (at' z).1 = v → (at' z).2.1 ∉ l → σ' z ≠ none) ?_ _
    ⟨fun i => mem_toList.1, rfl, σ, rfl, h, fun _ => id, fun z hz ez n => (n (mem_toList.2 (ez ▸ hz.1.1))).elim⟩).mono
    (fun r r' ⟨_, a, σ', b, d, f, k⟩ => ⟨a, σ', b, d, f, fun z hz ez => k z hz ez (by simp)⟩) le_rfl le_rfl
  rintro i l ⟨M₁, T₁⟩ ⟨_, K₁⟩ ⟨hl, eM, σ₁, rfl, s, up, all⟩
  obtain rfl : M = M₁ := eM.symm
  have hi := hl i (by simp)
  have := read_seal s pair m hi t c {}
  simp -index only [ev_map, ev_bind, ev_look, moved_hard (.key v i) id, moved_soft (.tagged ..) trivial, moved_soft (.wrapped ..) trivial, moved_soft (.locked ..) trivial,
    pure_bind, ev_pure]
  refine LargeFew.Wire.Locks.coupled_congr (Common.lawWith_map ..) ?_ (Coupled.map (g := fun r => (ws M (if v.poly = none then
      update (update σ₁ (.tag v i (g (.key v i))) (some r.1.1)) (.wrap v i (g (.key v i))) (some (r.1.2.1 - (pts R C' (g (.blinds v.attempt)) N v x i).number))
    else update (update σ₁ (.tag v i (g (.key v i))) (some r.1.1)) (.lock v i (g (.key v i))) (some (r.1.2.2 - (pts R C' (g (.blinds v.attempt)) N v x i).response))), r.2))
    (this.mono (fun r r' ⟨a, s', b, _, d⟩ => ⟨fun k hk => hl k (.tail _ hk), rfl, _, rfl, ?_, fun z hz => ?_, fun z hz ez n => ?_⟩) le_rfl le_rfl))
  · subst e; simp only [run, lawWith_seq, PMF.map_bind, lawWith_pure, PMF.pure_map, ws, e']
  · have s₁ := s'.put (z := .tag v i _) ⟨⟨hi, t, c, trivial⟩, rfl⟩ (a ▸ b)
    split_ifs at d ⊢ with u
    exacts [s₁.put (z := .wrap v i _) ⟨⟨hi, t, c, u⟩, rfl⟩ d.2, s₁.put (z := .lock v i _) ⟨⟨hi, t, c, u⟩, rfl⟩ d.2]
  · have keep {σ : Sets W} (y w) (hz : σ z ≠ none) : update σ y (some w) z ≠ none := by
      by_cases q : z = y
      · subst q; simp
      · rwa [update_of_ne q]
    split_ifs <;> exact keep _ _ (keep _ _ (up z hz))
  · have keep {σ : Sets W} (y w) (hz : σ z ≠ none) : update σ y (some w) z ≠ none := by
      by_cases q : z = y
      · subst q; simp
      · rwa [update_of_ne q]
    by_cases q : (at' z).2.1 = i
    swap; · split_ifs <;> exact keep _ _ (keep _ _ (all z hz ez (by simp [q, n])))
    obtain ⟨⟨-, -, -, u⟩, k⟩ := hz
    have self {σ : Sets W} (w) : update σ z (some w) z ≠ none := by simp
    clear d
    split_ifs with d <;> cases z <;> cases ez <;> cases q <;> dsimp only [at'] at k u <;> subst k
    exacts [self _, (u d).elim, keep _ _ (self _), (d u).elim, self _, keep _ _ (self _)]

/-! ## Views whose keys have shown -/
variable {B : Rec W}
theorem same_cond (pair : Pair (v, N, x) (v, N', x')) : (if v.poly = none then Rec.TrueCoin R v x else x.bit) ↔ if v.poly = none then Rec.TrueCoin R v x' else x'.bit := by
  obtain ⟨-, a, -, b⟩ := pair rfl
  split_ifs; exacts [by rw [Rec.TrueCoin, Rec.TrueCoin, show x.coin = x'.coin from a], b rfl]
theorem shown_iff {u : View W} : B.Shown R C u ↔ ((if u.poly = none then .second else .fourth), u) ∈ B.opened ∨
    B.Done C u ∧ ∃ N x, (u, N, x) ∈ B.read ∧ if u.poly = none then Rec.TrueCoin R u x else x.bit := by
  unfold Rec.Shown; split_ifs <;> exact or_congr_right (and_congr_right' ⟨fun ⟨⟨_, N, x⟩, a, rfl, b⟩ => ⟨N, x, a, b⟩, fun ⟨N, x, a, b⟩ => ⟨_, a, rfl, b⟩⟩)
theorem shown_send (h : Good C B) {last} (al : B.Allows R C (.send N v x j last)) {r u} :
    (B.after (.send N v x j last) r).Shown R C u ↔ B.Shown R C u ∨ u = v ∧ last ∧ if v.poly = none then Rec.TrueCoin R v x else x.bit := by
  have pair := pair_insert h al.2.2.2.2.1
  have nd : ¬ B.Done C v := fun d => al.2.2.1 (d.2 al.1)
  have dn : (B.after (.send N v x j last) r).Done C v ↔ last := by
    simp only [Rec.Done, Rec.after, update_self, insert_nonempty, true_and, al.2.2.2.1, subset_insert_iff]
  rw [shown_iff, shown_iff]
  by_cases c : u = v
  · subst c
    simp only [dn, nd, false_and, or_false, true_and]
    exact or_congr_right (and_congr_right' ⟨fun ⟨N', x', a, b⟩ => (same_cond (pair _ a _ (.inl rfl))).1 b, fun b => ⟨N, x, .inl rfl, b⟩⟩)
  · simp [Rec.after, Rec.Done, c]
theorem shown_bare (h : Good C B) {o s} (al : B.Allows R C (.bare o N v x j s)) {r u} :
    (B.after (.bare o N v x j s) r).Shown R C u ↔ B.Shown R C u ∨ u = v ∧ o = if v.poly = none then .second else .fourth := by
  have pair := pair_insert h al.2.2.2.1
  rw [shown_iff, shown_iff]
  have e : (B.Done C u ∧ ∃ N' x', (u, N', x') ∈ insert (v, N, x) B.read ∧ if u.poly = none then Rec.TrueCoin R u x' else x'.bit) ↔
      B.Done C u ∧ ∃ N x, (u, N, x) ∈ B.read ∧ if u.poly = none then Rec.TrueCoin R u x else x.bit := and_congr_right fun d =>
    ⟨fun ⟨N', x', a, b⟩ => let ⟨i, hi⟩ := d.1; let ⟨N₀, x₀, m⟩ := (h.who u i hi).2; ⟨N₀, x₀, m, (same_cond (pair _ a _ (.inr m))).1 b⟩, fun ⟨N', x', a, b⟩ => ⟨N', x', .inr a, b⟩⟩
  refine (or_congr_right e).trans ?_
  simp only [Rec.after, Set.mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro ((⟨a, rfl⟩ | a) | a); exacts [.inr ⟨rfl, a.symm⟩, .inl (.inl a), .inl (.inr a)]
  · rintro ((a | a) | ⟨rfl, a⟩); exacts [.inl (.inr a), .inr a, .inl (.inl ⟨a.symm, rfl⟩)]
def Quiet : Post W → Prop | .send .. | .bare .. => False | _ => True
theorem shown_same {y : Post W} (h : Quiet y) {r u} : (B.after y r).Shown R C u ↔ B.Shown R C u := by
  cases y <;> first | exact h.elim | rfl

/-! ## The step -/
variable (R C C') in
def second := logged C fun x (_ : Rec W) M => lean R C C' x M
def Bad (g : Fix R) (log : List (Guess W)) : Prop := ∃ q ∈ log, q.True g
theorem couple_left {γ : Type} {Rel : α → β → Prop} {μ : PMF β} (l : PMF γ) {f : γ → PMF α} (h : ∀ c ∈ l.support, Coupled Rel 1 0 (f c) μ) : Coupled Rel 1 0 (l.bind f) μ :=
  fun F F' a b => by rw [mean_bind]; exact mean_le _ fun c hc => h c hc F F' a b
theorem left_junk (h : Sw C C' g Rd T K σ) {c : Table R} (hc : ∀ z, .hash z ≠ c) {r} (hr : r ∈ (run (call (R := Table.Val) c) T).support) : Sw C C' g Rd r.2 K σ := by
  rw [run, lawWith_call] at hr
  have e (z) : r.2 (.hash z) = T (.hash z) := by rw [(mem_ro _ hr).1, update_of_ne (hc z)]
  exact ⟨by simpa only [e] using h.plain, by simpa only [e] using h.tie, by simpa only [e] using h.set⟩
theorem terms_moved (e : M.names = N) (e' : M.values = fun _ => x) (u v) : ev (pin Moved g) (M.terms C C' u v) = pure (Board.T C C' g N v x u) := by
  rw [ev_terms C C' (moved_hard _ id) u fun _ j _ => moved_hard (.key v j) id, e, e']
theorem say_both {Z : Type} {V : Z → Type} {h : (z : Z) → τ → PMF (V z × τ)} {h' : (z : Z) → τ' → PMF (V z × τ')} (u last t) (s s') :
    Coupled (fun r r' => r.1 = (r.1.1, noted M u v j r.1.1) ∧ r'.1 = (r.1.1, ws r.1.2 σ) ∧ r.2 = s ∧ r'.2 = s') 1 0
      (lawWith h (sayOn C M u v j last t) s) (lawWith h' (sayOn C (ws M σ) u v j last t) s') := by
  rw [sayOn, sayOn, show (ws M σ).pads = M.pads from rfl, show (ws M σ).sent = M.sent from rfl]
  rcases M.pads u v with _ | π
  · simp only [Option.elim]; split_ifs
    · exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
    · simp only [Functor.map_map, Common.lawWith_map, lawWith_sample, PMF.map_comp]; exact coupled_maps _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
theorem ite_join {Z : Type} {V : Z → Type} (c : Prop) [Decidable c] (a b : Prog Z V α) (k : α → Prog Z V β) : (if c then a >>= k else b >>= k) = (if c then a else b) >>= k := by
  split_ifs <;> rfl
variable (C C' g) in
def Swapped (B : Rec W) (M : Notes W) (T : Cells R) (M' : Notes W) (K : Cells R) : Prop :=
  ∃ σ, M' = ws M σ ∧ Sw C C' g B.read T K σ ∧ ∀ z, Spot C g z → B.Shown R C (at' z).1 → σ z ≠ none
theorem swap_send {last M'} (good : Good C B) (al : B.Allows R C (.send N v x j last)) (h : Swapped C C' g B M T M' K) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Swapped C C' g (B.after (.send N v x j last) r.1.1) r.1.2 r.2 r'.1.2 r'.2) 1 0
      (run ((first R C C' (.send N v x j last) M).via (pin Moved g)) T) (run ((lean R C C' (.send N v x j last) M').via (pin Moved g)) K) := by
  obtain ⟨σ, rfl, sw, sh⟩ := h
  have pair := pair_insert good al.2.2.2.2.1
  replace sw : Sw C C' g (insert (v, N, x) B.read) T K σ := sw.mono (Set.subset_insert ..)
  have fin {M T K σ' r} (s : Sw C C' g (insert (v, N, x) B.read) T K σ') (up : ∀ z, σ z ≠ none → σ' z ≠ none)
      (all : last → (v.poly ≠ none → x.bit) → ∀ z, Spot C g z → (at' z).1 = v → σ' z ≠ none) : Swapped C C' g (B.after (.send N v x j last) r) M T (ws M σ') K :=
    ⟨σ', rfl, s, fun z hz e => ((shown_send good al).1 e).elim (fun e => up z (sh z hz e)) fun e => all e.2.1 (fun c => by simpa [c] using e.2.2) z hz e.1⟩
  have rev {M : Notes W} (e : M.names = N) (e' : M.values = fun _ => x) (t : v.toss ≠ none) (c : v.chal ≠ none) (d : Prop) [Decidable d] (hd : last → (v.poly ≠ none → x.bit) → d) :
      Coupled (fun r r' => r.1 = M ∧ ∃ σ', r'.1 = ws M σ' ∧ Sw C C' g (insert (v, N, x) B.read) r.2 r'.2 σ' ∧ (∀ z, σ z ≠ none → σ' z ≠ none) ∧
        (last → (v.poly ≠ none → x.bit) → ∀ z, Spot C g z → (at' z).1 = v → σ' z ≠ none)) 1 0
      (run (ev (pin Moved g) (if d then touch C M v else pure M)) T) (run (ev (pin Moved g) (if d then (ws M σ).reveal C C' v else pure (ws M σ))) K) := by
    split_ifs with k
    · exact (reveal_swap sw pair (.inl rfl) t c e e').mono (fun r r' ⟨a, σ', b, c, d, f⟩ => ⟨a, σ', b, c, d, fun _ _ => f⟩) le_rfl le_rfl
    · exact Coupled.pure ⟨rfl, σ, rfl, sw, fun _ => id, fun a b => (k (hd a b)).elim⟩
  rw [first, lean, saying_eq, via_onCells, via_onCells, ev_bind, sayingBy, sayingBy, show knowing (ws M σ) N x = ws (knowing M N x) σ from rfl]
  have say {M : Notes W} (e : M.names = N) (e' : M.values = fun _ => x) (u) := ev_say C C' (terms_moved (C := C) (C' := C') (g := g) e e' u v) j last
  by_cases c₁ : v.toss = none
  · simp only [if_pos c₁, if_pos (Or.inl c₁), ev_map, ev_pure, bind_pure, run, Common.lawWith_map]
    rw [say rfl rfl, say rfl rfl]
    refine Coupled.map ((say_both _ _ _ _ _).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨y, M₁⟩, _⟩ ⟨_, _⟩ ⟨-, rfl, rfl, rfl⟩
    exact ⟨rfl, fin sw (fun _ => id) fun _ _ z hz e => (hz.1.2.1 (e ▸ c₁)).elim⟩
  rw [if_neg c₁, if_neg c₁]
  by_cases c₂ : v.chal = none
  · simp only [if_pos c₂, if_pos (Or.inr c₂), ev_pure, pure_bind]
    exact Coupled.pure ⟨rfl, fin sw (fun _ => id) fun _ _ z hz e => (hz.1.2.2.1 (e ▸ c₂)).elim⟩
  rw [if_neg c₂, if_neg c₂]
  simp only [if_neg (not_or.2 ⟨c₁, c₂⟩)]
  have tag : Spot C g (.tag v j (g (.key v j))) := ⟨⟨al.1, c₁, c₂, trivial⟩, rfl⟩
  by_cases c₃ : v.poly = none
  · simp only [if_pos c₃, ite_join, ev_bind, LawfulMonad.bind_assoc, run, lawWith_seq]
    rw [say rfl rfl, say rfl rfl]
    refine coupled_seq (say_both _ _ _ _ _) ?_
    rintro ⟨⟨y, M₁⟩, _⟩ ⟨_, _⟩ ⟨e, rfl, rfl, rfl⟩
    dsimp only at e ⊢
    obtain rfl := (Prod.mk.inj e).2
    refine coupled_seq (rev rfl rfl c₁ c₂ _ fun a _ => a) ?_
    rintro ⟨_, T₁⟩ ⟨_, K₁⟩ ⟨rfl, σ', rfl, s, up, all⟩
    simp -index only [ev_look, ev_bind, ev_map, ev_pure, ev_mine (moved_hard _ id), sealed, if_pos c₃, moved_hard (.key v j) id, moved_soft (.hash _) trivial,
      moved_soft (.tagged ..) trivial, moved_soft (.wrapped ..) trivial, lawWith_pure, lawWith_seq, PMF.pure_bind, Common.lawWith_map, PMF.bind_bind, PMF.bind_map]
    refine couple_left _ fun r₁ h₁ => couple_left _ fun r₂ h₂ => coupled_seq (read_spot (left_junk (c := .wrapped v j) (left_junk (c := .tagged v j) s (by simp) h₁) (by simp) h₂) pair tag (.inl rfl)) ?_
    rintro ⟨τ, T₂⟩ ⟨_, K₂⟩ ⟨rfl, s₂, -⟩
    refine coupled_seq (read_spot (z := .wrap v j _) s₂ pair ⟨⟨al.1, c₁, c₂, c₃⟩, rfl⟩ (.inl rfl)) ?_
    rintro ⟨w, T₃⟩ ⟨_, K₃⟩ ⟨rfl, s₃, -⟩
    exact Coupled.pure ⟨by simp [offAt, off, at'], fin s₃ up all⟩
  · simp only [if_neg c₃, ite_join, ev_bind, LawfulMonad.bind_assoc, run, lawWith_seq]
    rw [say rfl rfl, say rfl rfl]
    refine coupled_seq (say_both _ _ _ _ _) ?_
    rintro ⟨⟨y, M₁⟩, _⟩ ⟨_, _⟩ ⟨e, rfl, rfl, rfl⟩
    dsimp only at e ⊢
    obtain rfl := (Prod.mk.inj e).2
    rw [say rfl rfl, say rfl rfl]
    refine coupled_seq (say_both _ _ _ _ _) ?_
    rintro ⟨⟨y', M₁⟩, _⟩ ⟨_, _⟩ ⟨e, rfl, rfl, rfl⟩
    dsimp only at e ⊢
    obtain rfl := (Prod.mk.inj e).2
    refine coupled_seq (rev (M := noted (noted (knowing M N x) .release v j y) .refusal v j y') rfl rfl c₁ c₂ (last ∧ x.bit) fun a b => ⟨a, b c₃⟩) ?_
    rintro ⟨_, T₁⟩ ⟨_, K₁⟩ ⟨rfl, σ', rfl, s, up, all⟩
    simp -index only [ev_look, ev_bind, ev_map, ev_pure, ev_mine (moved_hard _ id), sealed, if_neg c₃, moved_hard (.key v j) id, moved_soft (.hash _) trivial,
      moved_soft (.tagged ..) trivial, moved_soft (.locked ..) trivial, lawWith_pure, lawWith_seq, PMF.pure_bind, Common.lawWith_map, PMF.bind_bind, PMF.bind_map]
    refine couple_left _ fun r₁ h₁ => couple_left _ fun r₂ h₂ => coupled_seq (read_spot (left_junk (c := .locked v j) (left_junk (c := .tagged v j) s (by simp) h₁) (by simp) h₂) pair tag (.inl rfl)) ?_
    rintro ⟨τ, T₂⟩ ⟨_, K₂⟩ ⟨rfl, s₂, -⟩
    refine coupled_seq (read_spot (z := .lock v j _) s₂ pair ⟨⟨al.1, c₁, c₂, c₃⟩, rfl⟩ (.inl rfl)) ?_
    rintro ⟨w, T₃⟩ ⟨_, K₃⟩ ⟨rfl, s₃, -⟩
    exact Coupled.pure ⟨by simp [offAt, off, at'], fin s₃ up all⟩
variable (C) in
/-- Notes.fix on the terms t and the pads π. -/
def fixG (M : Notes W) (u : Use) (v : View W) (t : p.Party → p.Party → W.E) (π : Pads W) : Notes W :=
  if M.pads u v = none then fixedAt M u v (adj C u v (sentOf C M u v) (fun j => (M.sent u v j).getD 0 - mask u v (t j)) π) else M
theorem ev_fixG {Z : Type} {V : Z → Type} {s : (z : Table R) → Prog Z V z.Val} {u t π} (ht : ev s (M.terms C C' u v) = pure t) (hp : s (.pads u v) = pure π) :
    ev s (M.fix C C' u v) = pure (fixG C M u v t π) := by rw [ev_fix C C' ht, fixG, hp]; split_ifs <;> rfl
theorem fixG_ws (u t π) : fixG C (ws M σ) u v t π = ws (fixG C M u v t π) σ := by unfold fixG; show (if M.pads u v = none then _ else _) = _; split_ifs <;> rfl
theorem fixG_names (u t π) : (fixG C M u v t π).names = M.names ∧ (fixG C M u v t π).values = M.values ∧ (fixG C M u v t π).set = M.set := by
  unfold fixG; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem swap_bare {o signer M'} (good : Good C B) (al : B.Allows R C (.bare o N v x j signer)) (h : Swapped C C' g B M T M' K) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Swapped C C' g (B.after (.bare o N v x j signer) r.1.1) r.1.2 r.2 r'.1.2 r'.2) 1 0
      (run ((first R C C' (.bare o N v x j signer) M).via (pin Moved g)) T) (run ((lean R C C' (.bare o N v x j signer) M').via (pin Moved g)) K) := by
  obtain ⟨σ, rfl, sw, sh⟩ := h
  have pair := pair_insert good al.2.2.2.1
  replace sw : Sw C C' g (insert (v, N, x) B.read) T K σ := sw.mono (Set.subset_insert ..)
  rw [first, lean, showing_eq, via_onCells, via_onCells, showingBy, showingBy,
    show signing C' (knowing (ws M σ) N x) v signer = ws (signing C' (knowing M N x) v signer) σ from rfl]
  generalize hM : signing C' (knowing M N x) v signer = M₀
  have k₀ : M₀.names = N ∧ M₀.values = fun _ => x := by subst hM; exact ⟨rfl, rfl⟩
  have fix {M : Notes W} (k : M.names = N ∧ M.values = fun _ => x) (u w) := ev_fixG (C := C) (terms_moved (C := C) (C' := C') (g := g) k.1 k.2 u w) (moved_hard (.pads u w) id)
  obtain ⟨M₁, k₁, a₁, b₁⟩ : ∃ M₁ : Notes W, (M₁.names = N ∧ M₁.values = fun _ => x) ∧ ev (pin Moved g) ((o.uses v).1.elim (pure M₀) fun u => M₀.fix C C' u.1 u.2) = pure M₁ ∧
      ev (pin Moved g) ((o.uses v).1.elim (pure (ws M₀ σ)) fun u => (ws M₀ σ).fix C C' u.1 u.2) = pure (ws M₁ σ) := by
    rcases (o.uses v).1 with _ | u
    · exact ⟨M₀, k₀, rfl, rfl⟩
    · exact ⟨_, ⟨(fixG_names ..).1.trans k₀.1, (fixG_names ..).2.1.trans k₀.2⟩, fix k₀ _ _, (fix (M := ws M₀ σ) k₀ _ _).trans (by rw [fixG_ws])⟩
  rw [ev_bind, ev_bind, a₁, b₁, pure_bind, pure_bind, ev_bind, ev_bind, run, run, lawWith_seq, lawWith_seq]
  refine coupled_seq (Rel := fun r r' => (r.1.names = N ∧ r.1.values = fun _ => x) ∧ ∃ σ', r'.1 = ws r.1 σ' ∧ Sw C C' g (insert (v, N, x) B.read) r.2 r'.2 σ' ∧
    (∀ z, σ z ≠ none → σ' z ≠ none) ∧ ((o.uses v).2 ≠ none → ∀ z, Spot C g z → (at' z).1 = v → σ' z ≠ none)) ?_ ?_
  · rcases e : (o.uses v).2 with _ | u
    · exact Coupled.pure ⟨k₁, σ, rfl, sw, fun _ => id, fun n => (n rfl).elim⟩
    have c : v.chal ≠ none := by
      cases o <;> simp [Opening.uses] at e
      exacts [e.1, al.2.2.2.2.2.2.1.2.1]
    simp only [Option.elim, ev_bind]
    rw [fix k₁, fix (M := ws M₁ σ) k₁, pure_bind, pure_bind, fixG_ws]
    have k₃ := fixG_names (C := C) (M := M₁) (v := v) u (Board.T C C' g N v x u) (g (.pads u v))
    have k₂ := And.intro (k₃.1.trans k₁.1) (k₃.2.1.trans k₁.2)
    exact (reveal_swap sw pair (.inl rfl) al.2.2.1 c k₂.1 k₂.2).mono (fun r r' ⟨a, σ', b, c, d, f⟩ => ⟨a ▸ k₂, σ', a ▸ b, c, d, fun _ => f⟩) le_rfl le_rfl
  rintro ⟨M₂, T₂⟩ ⟨_, K₂⟩ ⟨k₂, σ', rfl, s, up, all⟩
  have fin (r) : Swapped C C' g (B.after (.bare o N v x j signer) r) M₂ T₂ (ws M₂ σ') K₂ :=
    ⟨σ', rfl, s, fun z hz e => ((shown_bare good al).1 e).elim (fun e => up z (sh z hz e)) fun e => all (by
      have c := e.1 ▸ hz.1.2.2.1
      rw [e.2]; split_ifs <;> simp [Opening.uses, c]) z hz e.1⟩
  have key : ev (pin Moved g) ((o.uses v).2.elim (pure 0) fun _ => (look (.key v j) : Bare R W.E)) = pure ((o.uses v).2.elim 0 fun _ => g (.key v j)) := by
    rcases (o.uses v).2 with _ | y; exacts [rfl, (ev_key ..).trans (moved_hard _ id)]
  dsimp only
  rw [ev_bind, ev_bind, ev_points C' (moved_hard _ id), ev_points C' (moved_hard _ id), pure_bind, pure_bind, ev_ite, ev_ite]
  split_ifs
  · rw [ev_bind, ev_bind, key]; exact Coupled.pure ⟨rfl, fin {}⟩
  · exact Coupled.pure ⟨rfl, fin {}⟩
theorem swap_step {y : Post W} {M' log} (good : Good C B) (al : B.Allows R C y) (h : Swapped C C' g B M T M' K) :
    Coupled (fun r r' => Bad g r'.1.2.2.2 ∨ r.1.1 = r'.1.1 ∧ r'.1.2.2.1 = B.after y r.1.1 ∧ Swapped C C' g (B.after y r.1.1) r.1.2 r.2 r'.1.2.1 r'.2) 1 0
      (run ((first R C C' y M).via (pin Moved g)) T) (run ((second R C C' y (M', B, log)).via (pin Moved g)) K) := by
  rw [second, logged, via_map, run, run, Common.lawWith_map, ← PMF.map_id (lawWith _ _ T)]
  refine Coupled.map ?_
  cases y with
  | send N v x j last => exact (swap_send good al h).mono (fun r r' e => .inr ⟨e.1, rfl, e.2⟩) le_rfl le_rfl
  | bare o N v x j s => exact (swap_bare good al h).mono (fun r r' e => .inr ⟨e.1, rfl, e.2⟩) le_rfl le_rfl
  | vote w j =>
    rw [first, lean, via_onCells, via_onCells, ev_map, ev_map, ev_voting C fun _ _ _ => moved_hard _ id]
    exact Coupled.pure (.inr ⟨rfl, rfl, h⟩)
  | key v j k ok =>
    rw [first, lean, via_onCells, via_onCells, ev_map, ev_map, ev_look, moved_hard (.key v j) id]
    refine Coupled.pure ?_
    by_cases c : k = g (.key v j) ∧ ¬ B.Shown R C v
    · exact .inl ⟨.key v j k, by simp [guesses, c.2], c.1⟩
    · exact .inr ⟨propext ⟨fun e => ⟨e, al.2.2 (by_contra fun n => c ⟨e, n⟩)⟩, And.left⟩, rfl, h⟩
  | count w j G t voted =>
    rw [first, lean, via_onCells, via_onCells, ev_map, ev_map, ev_counted C fun _ _ _ => moved_hard _ id]
    refine Coupled.pure ?_
    by_cases c : ∃ i ∈ G \ C, i ≠ j ∧ i ∉ B.voted w ∧ t i = g (.vote w i j)
    · obtain ⟨i, a, b, c, d⟩ := c
      exact .inl ⟨.vote w i j (t i), List.mem_append_left _ (List.mem_map.2 ⟨i, mem_toList.2 (mem_filter.2 ⟨a, b, c⟩), rfl⟩), d⟩
    · refine .inr ⟨(filter_true_of_mem fun i hi => ?_).symm, rfl, h⟩
      obtain ⟨a, b⟩ := mem_filter.1 hi
      by_contra n; push Not at n
      exact c ⟨i, mem_sdiff.2 ⟨a, n.1⟩, n.2.1, fun z => n.2.2 (al i z), (b.resolve_left n.1).resolve_left n.2.1⟩
  | hash z =>
    obtain ⟨σ, rfl, sw, sh⟩ := h
    rw [first, lean, via_onCells, via_onCells, ev_map, ev_map, ev_look, moved_soft (.hash z) trivial, Common.lawWith_map, Common.lawWith_map, lawWith_call]
    refine Coupled.map ?_
    by_cases c : Spot C g z
    · by_cases d : B.Shown R C (at' z).1
      · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (sh z c d)
        rw [show (ws M σ).set z = some w from hw, ro_some _ ((sw.set z (sh z c d)).symm.trans hw)]
        exact Coupled.pure (.inr ⟨rfl, rfl, σ, rfl, sw, sh⟩)
      · exact Coupled.of_forall _ fun _ _ _ => .inl ⟨.key _ _ _, List.mem_append_left _ (by rw [guesses, if_pos ⟨c.1, d⟩]; exact List.mem_singleton_self _), c.2⟩
    · obtain ⟨a, b⟩ := sw.plain z c
      rw [show (ws M σ).set z = none from b, Option.elim, ev_look, moved_soft (.hash z) trivial, lawWith_call]
      rcases e : T (.hash z) with _ | w
      · rw [ro_none _ e, ro_none _ (a.symm.trans e)]
        have ne {y} (hy : Spot C g y) : (Table.hash y : Table R) ≠ .hash z := fun q => c (by cases q; exact hy)
        refine coupled_maps _ fun w _ => .inr ⟨rfl, rfl, σ, rfl, ⟨fun y hy => ⟨?_, (sw.plain y hy).2⟩, fun y hy => ?_, fun y hy => ?_⟩, sh⟩ <;> dsimp only [id]
        · by_cases q : y = z
          · subst q; rw [up_self, up_self]
          · rw [up_ne T (by rintro ⟨⟩; exact q rfl), up_ne K (by rintro ⟨⟩; exact q rfl)]; exact (sw.plain y hy).1
        · rw [up_ne T (ne hy), show twinGet (update K (.hash z) (some w)) y = twinGet K y by cases y <;> exact up_ne K (by simp) _]; exact sw.tie y hy
        · rw [up_ne T (ne (by_contra fun n => hy (sw.plain y n).2))]; exact sw.set y hy
      · rw [ro_some _ e, ro_some _ (a.symm.trans e)]; exact Coupled.pure (.inr ⟨rfl, rfl, σ, rfl, sw, sh⟩)
theorem bad_stays {σ : Type} {h : (x : Post W) → Rec W → σ → OnCells R (x.Reply × σ)} {k : (z : Table R) → τ → PMF (z.Val × τ)} (f : (z : Table R) → OnCells R z.Val)
    (y : Post W) (t : Logged W σ × τ) (b : Bad g t.1.2.2) : ∀ r ∈ (under k (fun x s => (logged C h x s).via f) y t).support, Bad g r.2.1.2.2 := by
  intro r hr
  rw [under, logged, via_map, Common.lawWith_map, PMF.map_comp, PMF.support_map] at hr
  obtain ⟨_, -, rfl⟩ := hr
  obtain ⟨q, a, b⟩ := b
  exact ⟨q, List.mem_append_right _ a, b⟩
theorem via_lost {Z : Type} {V : Z → Type} {s : (z : Table R) → Prog Z V z.Val} (hk : ∀ v j, s (.key v j) = pure (g (.key v j))) (hv : ∀ w i j, s (.vote w i j) = pure (g (.vote w i j)))
    (l : List (Guess W)) : (lost R l).via s = pure (Bad g l) := by
  induction l with
  | nil => simp [lost, Bad]
  | cons q l ih =>
    have : (q.check R).via s = pure (q.True g) := by cases q <;> simp only [Guess.check, via_map, via_call, hk, hv] <;> rfl
    rw [lost, via_bind, this, pure_bind, via_bind, ih, pure_bind, via_pure]; simp [Bad]
theorem law_mix {F : Table R → Prop} (q : OnCells R α) (T : Cells R) : lawWith (LargeFew.Wire.Locks.mix Table.law F g) q T = run (q.via (pin F g)) T := by
  induction q generalizing T with
  | ret a => rfl
  | draw l k ih => simp only [lawWith, Prog.via, ih]
  | ask z k ih =>
    rw [Prog.via, ← Prog.bind_eq, run, lawWith_seq, lawWith, LargeFew.Wire.Locks.mix, pin]
    split_ifs
    · simp only [lawWith_call, ih]
    · simp only [lawWith_pure, PMF.pure_bind, ih]
theorem swap_le {D : Prog (Post W) Post.Reply Prop} (fair : Fair (Rec.Allows R C) (fun _ _ => True) Rec.after D {}) :
    win (first R C C') {} D ≤ win (lean R C C') {} D + ends R (second R C C') ({}, {}, []) D fun r => lost R r.2.2.2 := by
  have e : win (lean R C C') {} D = ends R (second R C C') ({}, {}, []) D fun r => pure r.1 := by
    have a (s : Logged W (Notes W)) : (fun r => (r.1, r.2.1)) <$> D.serve (second R C C') s = D.serve (lean R C C') s.1 := by
      clear fair
      induction D generalizing s with
      | ret => rfl
      | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
      | ask y k ih => rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind, second, logged, bind_map_left]; exact bind_congr fun r => ih _ _
    rw [win_ends, ends, ends, ← a ({}, {}, []), bind_map_left]
  rw [e, win_ends]
  refine (LargeFew.Wire.Locks.lift_mix (Soft := Moved) _ _ _ 0 fun g => ?_).trans_eq (add_zero _)
  simp only [law_mix, via_bind, via_serve, run, mean_lawWith_seq, via_pure, mean_lawWith_pure, via_lost (fun _ _ => moved_hard _ id) fun _ _ _ => moved_hard _ id,
    mean_lawWith_serve, add_zero]
  rw [← mean_add]
  refine (LargeFew.Wire.Locks.fair_le (Inv := fun B (s : Notes W × Cells R) (t : Logged W (Notes W) × Cells R) => Good C B ∧ t.1.2.1 = B ∧ Swapped C C' g B s.1 s.2 t.1.1 t.2)
    (Bad := fun t => Bad g t.1.2.2) (Ψ := fun _ => 0) (fun B y s t al h => ⟨0, fun _ => by simp, Coupled.map ?_⟩) (bad_stays _) (fun _ => ind_le_one _)
    (fun _ _ _ _ _ => le_self_add) (fun r b => (ind_pos b).ge.trans le_add_self) D fair
    ⟨.first, rfl, _, rfl, ⟨fun _ _ => ⟨rfl, rfl⟩, fun z _ => .inl ⟨rfl, by cases z <;> rfl⟩, fun _ n => (n rfl).elim⟩, fun z _ e => by simp [shown_iff, Rec.Done] at e⟩).trans_eq (add_zero _)
  obtain ⟨⟨M', _, log⟩, K⟩ := t
  obtain ⟨good, rfl, h⟩ := h
  exact (swap_step good al h).mono (fun r r' e => e.imp_right fun e => ⟨e.1, good.after al _, e.2⟩) le_rfl le_rfl

end LargeRobust.Wire.Board
