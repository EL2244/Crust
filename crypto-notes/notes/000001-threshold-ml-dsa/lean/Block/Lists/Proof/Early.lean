import Block.Lists.Proof.Signer
import Block.Lists.Proof.Facts
import Common.Hops.Proof.ExpandA.Exact
/-! # Classical calls: a total that was read before its list closed -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function Finset BlockSigner
open IdealSigner (Oracle Output Fresh)
open Common.Hop (val play fixed_bind fixed_map fixed_pure chance_on bind_true fixed_run)
open scoped ENNReal

/-! ## Closed lists are written, and open lists are counted -/
section
variable {τ : Toss} {W W' : Written} {sid : ℕ} {j : Party}
def Closed (τ : Toss) (W : Written) : Prop := (∀ sid i, ∀ L ∈ τ.held sid i, ∀ m ∈ τ.total sid L, W (sid, m) ≠ none) ∧
  ∀ sid i, τ.shown sid i = none → τ.held sid i = none
def opens (τ : Toss) (sid : ℕ) : Finset Party := univ.filter fun i => (τ.held sid i).bind (τ.total sid) = none
theorem vow_total {D k c} (h : τ.Vows sid j D k) (b : ¬ Bad (.vow sid k j) (some c) τ) (s i L) (hL : L ∈ τ.held s i) :
    (τ.vow sid j k c).total s L = τ.total s L := Toss.total_vow h.2.2.2 fun e d => b ⟨i, L, e ▸ hL, d⟩
theorem opens_vow {D k c} (h : τ.Vows sid j D k) (b : ¬ Bad (.vow sid k j) (some c) τ) : opens (τ.vow sid j k c) = opens τ := by
  funext s; refine filter_congr fun i _ => ?_
  change (τ.held s i).bind _ = none ↔ _
  rcases e : τ.held s i with _ | L
  exacts [Iff.rfl, by rw [Option.bind_some, Option.bind_some, vow_total h b s i L e]]
theorem held_hold {L s i} : (τ.hold sid j L).held s i = if s = sid ∧ i = j then some L else τ.held s i := by
  by_cases d : s = sid
  · subst d; simp only [Toss.hold, update_self, update_apply, true_and]
  · simp only [Toss.hold, update_of_ne d, d, false_and, if_false]
/-- Before the piece of j shows: all but the list of j is as in Closed. -/
def Ready (τ : Toss) (W : Written) (sid : ℕ) (j : Party) : Prop := (∀ s i, ∀ L ∈ τ.held s i, ∀ m ∈ τ.total s L, W (s, m) ≠ none) ∧
  (∀ s i, ¬ (s = sid ∧ i = j) → τ.shown s i = none → τ.held s i = none) ∧ τ.shown sid j = none
theorem Closed.hold {C L} (I : Closed τ W) (h : τ.Holds sid j L C) : Ready (τ.hold sid j L) W sid j ∧ ∀ s, opens (τ.hold sid j L) s ⊆ opens τ s := by
  refine ⟨⟨fun s i L' e m t => ?_, fun s i n e => by rw [held_hold, if_neg n]; exact I.2 s i e, h.1.2⟩, fun s i hi => ?_⟩
  · rw [held_hold] at e; split_ifs at e with c
    · obtain ⟨rfl, rfl⟩ := c; cases e; exact nomatch (Toss.total_open h.2.1 h.1.2).symm.trans t
    · exact I.1 s i L' e m t
  · simp only [opens, mem_filter, mem_univ, true_and, held_hold] at hi ⊢
    split_ifs at hi with c
    · obtain ⟨rfl, rfl⟩ := c; rw [I.2 _ _ h.1.2]; rfl
    · exact hi
theorem Ready.closed (I : Ready τ W sid j) (x) (b : ∀ y, W' y = none ↔ W y = none ∧ y ∉ (τ.reveal sid j x).closing sid j) :
    Closed (τ.reveal sid j x) W' := by
  refine ⟨fun s i L hL t e c => ?_, fun s i e => ?_⟩
  · obtain ⟨c1, c2⟩ := (b _).1 c
    by_cases r : s = sid ∧ τ.Reads sid j L
    · obtain ⟨rfl, r⟩ := r; exact c2 (Toss.mem_closing.2 ⟨rfl, i, L, hL, r, e⟩)
    · exact I.1 s i L hL t ((Toss.total_off (fun d c => r ⟨d, c⟩) x).symm.trans e) c1
  · by_cases c : s = sid ∧ i = j
    · obtain ⟨rfl, rfl⟩ := c; simp [Toss.reveal] at e
    refine I.2.1 s i c ?_
    by_cases d : s = sid
    · subst d; simpa only [Toss.reveal, update_self, update_of_ne fun n : i = j => c ⟨rfl, n⟩] using e
    · simpa only [Toss.reveal, update_of_ne d] using e
theorem closers_sub (h : τ.shown sid j = none) : τ.closers sid j ⊆ opens τ sid := fun i hi => by
  obtain ⟨L, a, r, -⟩ := (Toss.mem_closers 0).1 hi
  exact mem_filter.2 ⟨mem_univ _, by rw [Option.mem_def.1 a]; exact Toss.total_open r h⟩
theorem opens_reveal (h : τ.shown sid j = none) (x s) : opens (τ.reveal sid j x) s ⊆ if s = sid then opens τ s \ τ.closers sid j else opens τ s := by
  intro i hi
  have e : (τ.held s i).bind ((τ.reveal sid j x).total s) = none := (mem_filter.1 hi).2
  have old : i ∈ opens τ s := mem_filter.2 ⟨mem_univ _, by
    rcases c : τ.held s i with _ | L
    · rfl
    rw [c, Option.bind_some] at e
    by_cases r : s = sid ∧ τ.Reads sid j L
    · obtain ⟨rfl, r⟩ := r; exact Toss.total_open r h
    · exact (Toss.total_off (fun d c => r ⟨d, c⟩) x).symm.trans e⟩
  split_ifs with c
  swap; · exact old
  subst c
  refine mem_sdiff.2 ⟨old, fun n => ?_⟩
  obtain ⟨L, a, -, t⟩ := (Toss.mem_closers x).1 n
  rw [Option.mem_def.1 a, Option.bind_some] at e
  rw [e] at t; cases t
/-- The charge that the inputs read so far can still cause. -/
def pot (τ : Toss) (S : Finset Cell) : ℝ≥0∞ := ∑ y ∈ S, (#(opens τ y.1) : ℝ≥0∞) / 2 ^ 512
theorem pot_mono {τ' : Toss} (h : ∀ s, opens τ' s ⊆ opens τ s) (S) : pot τ' S ≤ pot τ S :=
  sum_le_sum fun y _ => ENNReal.div_le_div_right (Nat.cast_le.2 (card_le_card (h _))) _
theorem pot_insert (S x) : pot τ (insert x S) ≤ pot τ S + ε := by
  by_cases h : x ∈ S
  · rw [insert_eq_of_mem h]; exact le_self_add
  · rw [pot, sum_insert h, add_comm]
    exact add_le_add le_rfl (ENNReal.div_le_div_right (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin 128)) _)
end

variable (F : Form) (D : KeySet) (R : Rule) (C : Caps) (h : (z : Oracle) → z.Answer)
abbrev kept : (c : Oracle ⊕ Cell) → Written → Prog Oracle Oracle.Answer (Two Oracle.Answer (fun _ => Signs) c × Written) :=
  keeps fun _ : Cell => unif Signs
theorem lift_serve {β : Type} (p : Prog Oracle Oracle.Answer β) (T) : (lift p).serve kept T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
def cells (c : Oracle ⊕ Cell) (T : Written) := fixed h (kept c T)
abbrev lazily (w : Bool) : Back ((Whole × Written) × Written) := fun y z => fixed h (Law.nest (mid D C R w) kept y z)
theorem mean_lazily (w y z T) (Φ) : mean (lazily D R C h w y (z, T)) Φ = mean (lawWith (cells h) (mid D C R w y z) T) fun r => Φ (r.1.1, r.1.2, r.2) := by
  simp only [lazily, Law.nest, fixed_map, fixed_serve, mean_map]; rfl
theorem law_signer (x u T) : lawWith (cells h) (signer D R C x u) T = (sig D C R h x u).map (·, T) :=
  (fixed_serve h kept _ T).symm.trans ((congrArg (fixed h) (lift_serve _ T)).trans ((fixed_map ..).trans (congrArg _ (fixed_map ..))))
attribute [local irreducible] sig
theorem cells_new {x T} (e : T x = none) : cells h (.inr x) T = (unif Signs).map fun p => (p, update T x (some p)) := by
  simp only [cells, keeps, e, fixed_map]
  exact (congrArg (PMF.map _) (PMF.bind_pure _)).trans (by convert rfl)
theorem cells_old {x T p} (e : T x = some p) : cells h (.inr x) T = .pure (p, T) := by simp only [cells, keeps, e]; rfl
def ends (new : Fresh) (o : Output) (z : (Toss × (Whole × Written) × Written) × Prop) : ℝ≥0∞ := if z.2 then 0 else fixed h (judged F new o z.1.2.1.1) true
theorem aside_play {σ : Type} (f : Pair → σ) (H : (x : Call) → σ → Hashes (x.Reply × σ)) (l : Output → σ → Hashes Bool) (A : Adversary) :
    fixed h (aside (fun _ : Cell => unif Signs) (play ((fun s => ((), f s)) <$> sample Stock.key) H l A)) true = mean Stock.key fun s =>
      val (fun x z => fixed h (Law.nest H kept x z)) (fun o z => fixed h (Prod.fst <$> (l o z.1).serve kept z.2) true) (A ()) (f s, fun _ => none) := by
  simp only [aside, play, bind_map_left, serve_seq, serve_sample, _root_.map_bind, serve_serve_pair]
  rw [fixed_bind, bind_true, show fixed h (sample Stock.key) = Stock.key from PMF.bind_pure _]
  exact mean_congr _ fun s _ => fixed_run h (Law.nest H kept) (fun o z => Prod.fst <$> (l o z.1).serve kept z.2) _ _
theorem aside_val (w new) (A : Adversary) :
    fixed h (aside (fun _ : Cell => unif Signs) (play midStart (marked D C (mid D C R w)) (midLast F new) A)) true =
    mean Stock.key fun s => val (top D C (lazily D R C h w)) (ends F h new) (A ()) ((.empty, ((s, .empty, .empty), fun _ => none), fun _ => none), False) := by
  refine (aside_play h (fun s => ((Toss.empty, (s, State.empty, Book.empty), fun _ => none), False)) ..).trans (mean_congr _ fun s _ => ?_)
  rw [← val_nest]
  refine congrArg (val _ · _ _) (funext fun o => funext fun z => ?_)
  simp only [midLast, serve_map, lift_serve, Functor.map_map, ends, fixed_map]
  split_ifs with c
  · rw [PMF.apply_eq_zero_iff]; intro n; obtain ⟨b, -, e⟩ := (PMF.mem_support_map_iff ..).1 n; simp [c] at e
  · simp only [c, not_false_eq_true, decide_true, Bool.and_true]; exact congrArg (· true) (PMF.map_id _)
variable {h} in
theorem fill_le (l : List Cell) {T' : Written} (free : ∀ x ∈ l, T' x = none) (Φ Φ' : Written × Written → ℝ≥0∞) : ∀ W T,
    (∀ x, W x = none → T x = T' x) → (∀ W' T₁, (∀ x, W' x = none ↔ W x = none ∧ x ∉ l) → (∀ x, W' x = none → T₁ x = T' x) → Φ (W', T₁) ≤ Φ' (W', T')) →
    mean (lawWith (cells h) (fill false l W) T) Φ ≤ mean (lawWith (cells h) (fill true l W) T') Φ' := by
  induction l with
  | nil => intro W T a H; exact (mean_pure ..).trans_le ((H W T (by simp) a).trans_eq (mean_pure ..).symm)
  | cons x l ih =>
    intro W T a H
    have ih := ih fun y hy => free y (List.mem_cons_of_mem _ hy)
    rw [fill, fill]
    by_cases c : W x = none
    · rw [if_pos c, if_pos c, if_pos rfl, if_neg Bool.false_ne_true, mean_lawWith_call_seq, mean_lawWith_sample_seq,
        cells_new h ((a x c).trans (free x List.mem_cons_self)), mean_map]
      refine mean_mono _ fun p _ => ih _ _ (fun y e => ?_) fun W' T₁ b d => H W' T₁ (fun y => ?_) d
      · have n : y ≠ x := fun d => by rw [d, update_self] at e; cases e
        rw [update_of_ne n] at e; exact (update_of_ne n ..).trans (a y e)
      · rw [b]; by_cases d : y = x
        · subst d; simp
        · simp [update_of_ne d, d]
    · rw [if_neg c, if_neg c]
      refine ih W T a fun W' T₁ b d => H W' T₁ (fun y => ?_) d
      rw [b]; by_cases d : y = x
      · subst d; simp [c]
      · simp [d]
abbrev Lazy := (Toss × (Whole × Written) × Written) × Prop
def Apart (k : ℕ) (z z' : Lazy) (e : ℝ≥0∞) : Prop := ¬ z.2 ∧ ¬ z'.2 ∧ z'.1.1 = z.1.1 ∧ z'.1.2.1 = z.1.2.1 ∧
  (∀ x, z.1.2.1.2 x = none → z.1.2.2 x = z'.1.2.2 x) ∧ Closed z.1.1 z.1.2.1.2 ∧
  ∃ S, (∀ x, z'.1.2.2 x ≠ none → x ∈ S) ∧ pot z.1.1 S + k * ε ≤ e
variable {D R C h} in
theorem shows_apart {τ u W T T' sid j k S e} {m m' : Prop} (l : ¬ m) (l' : ¬ m') (I : Ready τ W sid j) (a : ∀ x, W x = none → T x = T' x)
    (hS : ∀ x, T' x ≠ none → x ∈ S) (he : pot τ S + (k : ℕ) * ε ≤ e) (Φ Φ' : _ → ℝ≥0∞) (one : ∀ r, Φ r ≤ 1)
    (H : ∀ r z z' e, Apart k z z' e → Φ (r, z) ≤ Φ' (r, z') + e) :
    shows (lazily D R C h false) ((u, W), T) m τ sid j Φ ≤ shows (lazily D R C h true) ((u, W), T') m' τ sid j Φ' + e := by
  let e₁ : ℝ≥0∞ := ∑ y ∈ S, (#(if y.1 = sid then opens τ y.1 \ τ.closers sid j else opens τ y.1) : ℝ≥0∞) / 2 ^ 512
  refine (mean_le_add_bad _ (g' := fun x => mean (lazily D R C h true (.close (τ.kind sid) ((τ.reveal sid j x).closing sid j)) ((u, W), T'))
      (fun r => Φ' (some x, (τ.reveal sid j x, r.2), m')) + (e₁ + k * ε)) (B := fun x => ∃ y ∈ S, y ∈ (τ.reveal sid j x).closing sid j)
    (fun _ => mean_le_one _ fun _ => one _) fun x _ b => ?_).trans ?_
  · rw [← mean_add_const, mean_lazily, mean_lazily]
    simp only [mid, mean_lawWith_map]
    exact fill_le _ (fun y hy => by_contra fun n => b ⟨y, hS y n, hy⟩) _ _ W T a fun W' T₁ c d => H _ _ _ _ ⟨l, l', rfl, rfl, d, I.closed x c, S, hS,
      add_le_add (sum_le_sum fun y _ => ENNReal.div_le_div_right (Nat.cast_le.2 (card_le_card (opens_reveal I.2.2 x _))) _) le_rfl⟩
  · rw [mean_add_const, add_assoc]
    refine add_le_add le_rfl (le_trans ?_ he)
    rw [add_right_comm]
    refine add_le_add ((add_le_add le_rfl (Toss.closing_rare S)).trans (le_of_eq ?_)) le_rfl
    rw [pot, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with c
    · rw [← ENNReal.add_div, ← Nat.cast_add, c, card_sdiff_add_card_eq_card (closers_sub I.2.2)]
    · exact add_zero _
theorem apart_step (x : Call) (k z z' e) (Φ : _ → ℝ≥0∞) (Φ' : _ → ℝ≥0∞) (one : ∀ r, Φ r ≤ 1) (dead : ∀ r z, z.2 → Φ (r, z) = 0)
    (rel : Apart (k + x.isG.toNat) z z' e) (H : ∀ r z z' e, Apart k z z' e → Φ (r, z) ≤ Φ' (r, z') + e) :
    mean (top D C (lazily D R C h false) x z) Φ ≤ mean (top D C (lazily D R C h true) x z') Φ' + e := by
  obtain ⟨⟨_, ⟨u, W⟩, T⟩, m⟩ := z
  obtain ⟨⟨τ, _, T'⟩, m'⟩ := z'
  dsimp only [Apart] at rel
  obtain ⟨l, l', rfl, rfl, a, I, S, hS, he⟩ := rel
  have he' : pot τ S + k * ε ≤ e := le_trans (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (Nat.le_add_right ..)) _)) he
  have same (r) (v) := H r ((τ, (v, W), T), m) ((τ, (v, W), T'), m') e ⟨l, l', rfl, rfl, a, I, S, hS, he'⟩
  cases x with
  | sign x =>
    by_cases hx : Passed x
    swap; · obtain ⟨r, e⟩ := top_refused (D := D) (C := C) hx; rw [e, e]; exact same r u
    rw [top_sign _ _ _ _ hx, top_sign _ _ _ _ hx, mean_lazily, mean_lazily, ← mean_add_const]
    simp only [mid, mean_lawWith_map, law_signer, mean_map]
    refine mean_mono _ fun r _ => ?_
    cases x <;> exact H _ _ _ _ ⟨l, l', rfl, rfl, a, I, S, hS, he'⟩
  | G x =>
    rw [top_G, top_G, mean_lazily, mean_lazily, ← mean_add_const]
    simp only [mid, mean_lawWith_map, peek]
    rcases c : W x with _ | p
    swap; · simp only [Option.elim, lawWith_pure, mean_pure]; exact same p u
    simp only [Option.elim, lawWith_call]
    rcases d : T' x with _ | p
    swap; · rw [cells_old h d, cells_old h ((a x c).trans d), mean_pure, mean_pure]; exact same p u
    rw [cells_new h d, cells_new h ((a x c).trans d), mean_map, mean_map]
    refine mean_mono _ fun p _ => H _ _ _ _ ⟨l, l', rfl, rfl, fun y n => ?_, I, insert x S, fun y n => ?_, le_trans ?_ he⟩
    · simp only [update_apply, a y n]
    · by_cases b : y = x
      exacts [b ▸ mem_insert_self .., mem_insert_of_mem (hS y fun c => n ((update_of_ne b ..).trans c))]
    · refine (add_le_add (pot_insert S x) le_rfl).trans_eq ?_
      simp only [Call.isG, Bool.toNat_true]; push_cast; ring
  | vow sid κ j =>
    rw [top_vow, top_vow]; split_ifs with c
    swap; · exact same _ u
    rw [← mean_add_const]
    refine mean_mono _ fun v _ => ?_
    by_cases b : Bad (.vow sid κ j) (some v) τ
    · rw [dead _ _ (Or.inr b)]; exact zero_le
    · exact H _ _ _ _ ⟨fun d => d.elim l b, fun d => d.elim l' b, rfl, rfl, a, ⟨fun s i L hL t e => I.1 s i L hL t (vow_total c b s i L hL ▸ e), I.2⟩,
        S, hS, by rwa [pot, opens_vow c b]⟩
  | hold sid j L =>
    rw [top_hold, top_hold]; split_ifs with c
    exacts [shows_apart l l' (I.hold c).1 a hS ((add_le_add (pot_mono (I.hold c).2 S) le_rfl).trans he') _ _ one H, same _ u]
  | fall sid j =>
    rw [top_fall, top_fall]; split_ifs with c
    exacts [shows_apart l l' ⟨I.1, fun s i _ => I.2 s i, c.2⟩ a hS he' _ _ one H, same _ u]
  | block sid j file v =>
    rw [top_block, top_block]
    rcases c : τ.ready sid j with _ | t
    · exact same _ u
    obtain ⟨L, hL, tot⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_left_eq_some.1 c).2
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (I.1 sid j L hL t tot)
    simp only [Option.elim]
    rw [mean_lazily, mean_lazily, ← mean_add_const]
    simp only [mid, peek, hp, Option.elim, pure_bind, mean_lawWith_map]
    erw [law_signer, law_signer]
    rw [mean_map, mean_map]
    refine mean_mono _ fun r _ => ?_
    exact H _ (({ τ with used := insert sid τ.used }, (r.2, W), T), m) (({ τ with used := insert sid τ.used }, (r.2, W), T'), m') _
      ⟨l, l', rfl, rfl, a, I, S, hS, he'⟩
theorem early_le (new) (A : Adversary) (q : ℕ) (hq : Law.Calls Call.isG (A ()) q) :
    (midGame D C F R false new).chance A ≤ (midGame D C F R true new).chance A + (q * ε).toReal := by
  rw [midGame, midGame, chance_on, chance_on, ← ExpandA.Swap.lazy_aside, ← ExpandA.Swap.lazy_aside]
  refine toReal_le_add (PMF.apply_ne_top _ _) (by unfold ε; finiteness) (lazy_add _ fun h => ?_)
  rw [aside_val, aside_val, ← mean_add_const]
  refine mean_mono _ fun s _ => val_count (fin := ends F h new) (fin' := ends F h new) Apart (·.2) (fun _ _ => ?_) (top_stays D C _) (fun _ _ d => if_pos d) ?_
    (fun x k z z' e Φ Φ' => apart_step D R C h x k z z' e Φ Φ') _ q _ _ _ hq
    ⟨id, id, rfl, rfl, fun _ _ => rfl, ⟨nofun, fun _ _ _ => rfl⟩, ∅, fun _ n => (n rfl).elim, (zero_add _).le⟩
  · unfold ends; split_ifs; exacts [zero_le, PMF.coe_le_one _ _]
  · rintro o k z z' e ⟨l, l', -, b, -⟩
    rw [ends, ends, if_neg l, if_neg l', b]; exact le_self_add
end BlockLists
