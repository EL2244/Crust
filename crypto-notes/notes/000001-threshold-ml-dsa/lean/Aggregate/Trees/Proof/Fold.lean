import Aggregate.Circuit.Proof.Fidelity.BuiltPlay
import Aggregate.Circuit.Proof.Fidelity.OneMessageFold
import Aggregate.Inner.Proof.GameBase.Main
import Aggregate.Trees.Proof.Descent
import Aggregate.Trees.Proof.Nodes
import Aggregate.Trees.Statement.Fold
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Fold Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fields Aggregate.Iop.InnerGame Aggregate.Iop.Oracle

/-! # Folds in a tree: proofs -/

noncomputable section
namespace Aggregate.Tree
open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.ClaimFold Aggregate.Tree.Rec Aggregate.Descent Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fidelity.Shown (sorts Lists Agrees wide)
open Aggregate.Iop.Fidelity.Built (asked chainOf)
open Aggregate.Iop.Fidelity.Fold
open Aggregate.Iop.Fields (K E4)

variable {keys : Size → List K} {tables : Size → List (Entry E4)}

theorem order_shape : ClaimFold.Shape order.toFinset (fun _ => none) order ∧ order.length = 45 := by
  have : order.Nodup ∧ (∀ k, k ∈ order) ∧ order.length = 45 := by decide +kernel
  exact ⟨⟨this.1, fun k => by simp [this.2.1], fun k _ => List.mem_toFinset.2 (this.2.1 k)⟩, this.2.2⟩
theorem fill_zero : (fill (fun _ : Fin 45 => none) ClaimFold.bit fun _ => (0 : E4)) = 0 := funext fun _ => dif_pos rfl

theorem opens_unique (hk : Apart keys) {st : Start sorts} {f f' : Folding} (h : f.Opens keys st) (h' : f'.Opens keys st) :
    f = f' := by
  obtain ⟨c, J, P, v⟩ := f
  obtain ⟨c', J', P', v'⟩ := f'
  obtain ⟨a, b, own, l, ls, s, e⟩ := h
  obtain ⟨a', b', own', l', ls', s', e'⟩ := h'
  have q := e.symm.trans e'
  simp only [List.map_cons, List.cons.injEq] at q
  have len : own.length = own'.length := l.trans l'.symm
  have first := List.cons.inj (List.append_inj q.1 (by simp [len, hk.1])).1
  obtain rfl : J = J' := word_injOn (show J < 2 ^ 64 by dsimp only at b; omega)
    (show J' < 2 ^ 64 by dsimp only at b'; omega) first.1
  obtain rfl : c = c' := hk.2 a a' (List.append_inj first.2 len).2
  obtain ⟨rfl, rfl⟩ := pieces_inj s s' q.2
  rfl

theorem lines_of_false {f : Folding} (h : ∃ j, ¬ ClaimFold.Holds (f.table tables) (f.P j, f.v j)) :
    Lines f.J (f.table tables) (afterGamma order.toFinset (fun _ => none) order f.P f.v) := by
  have e : extension (fun y => f.table tables fun x => ClaimFold.bit (y x)) = f.table tables := by
    funext x
    simp only [Folding.table]
    rw [← entrySum_eq_extension (MU := 20) (M := 19)]
  rw [← e] at h ⊢
  exact many_fold _ _ _ _ _ _ _ _ _ order_shape.1 (fun _ _ _ h => by cases h) h

theorem card_E4 : (Fintype.card E4 : ℚ) = 2 ^ 256 := by rw [← Nat.card_eq_fintype_card, Fields.card_E4]; norm_num

theorem fold_rules [Fintype sorts.Val] (hk : Apart keys) : Oracle.Rules (foldGame keys tables) nums where
  digs := (uniform ([] : List (OneMessage.System Unit)) PinsTie.doms).1
  cvs := (uniform ([] : List (OneMessage.System Unit)) PinsTie.doms).2.1
  code st ρ ρ' h1 _ _ := by
    have a := h1.1
    have b : ρ.length ≤ 0 := h1.2.1
    omega
  apart _ _ _ _ hs := by cases hs
  fields := ⟨fun _ => Nat.zero_le _, (uniform ([] : List (OneMessage.System Unit)) PinsTie.doms).2.2.2⟩
  rounds ch := fun ⟨f, hf, hl⟩ => ⟨by show _ ≤ 911; omega, fun pre hp =>
    ⟨f, Chain.start_of_mem_prefixes hp ▸ hf, (Chain.round_le_of_mem_prefixes hp).trans hl⟩⟩
  places ch _ := ⟨by simp [foldGame, Shown.base], fun h => h.elim, fun _ => ⟨Nat.zero_le _, fun _ => rfl⟩⟩
  comFirst _ _ h := h.elim
  doomFirst D st _ hr hx := by
    obtain ⟨f, hf, -⟩ := hr.2.1
    refine ⟨f, hf, le_trans (le_of_eq ?_) ((lines_of_false (tables := tables) (not_forall.1 fun h => hx ⟨f, hf, h⟩)).1.trans ?_)⟩
    · simp only [Folding.Doomed, Game.view, Folding.state, afterGamma, fill_zero]
    · have := hf.2.1
      unfold line
      gcongr
      show f.J - 1 ≤ 7
      omega
  doomKeeps D ch k m u _ _ hu := fun ⟨f, hf, hd⟩ => by
    refine ⟨f, hf, ?_⟩
    simp only [Folding.Doomed, Game.view, Folding.state, Chain.vals, List.tail_cons, List.headD_cons, hu, Option.elim,
      roots] at hd ⊢
    generalize f.state ch (ch.vals D) (reader.draw u) = s at hd ⊢
    obtain ⟨γ, todo, Q, c⟩ := s
    cases todo with
    | nil => simp only at hd ⊢; simp [hd, Pr]
    | cons x xs =>
      have step := hd (reader.pair m)
      simp only [chalE, doomed_chal] at step
      dsimp only
      convert step
  doomRefuses D r u _ _ _ _ := fun ⟨f, hf, hd⟩ ⟨f', hf', ht, v, hv, htrue⟩ => by
    cases opens_unique hk hf hf'
    have hd' : Prot.Doomed _ _ (ClaimFold.rounds _ _ _ (f.state r.chain (r.chain.vals D) (reader.draw u)).todo _ _) := hd
    rw [ht] at hd'
    exact doomed_check.1 (hd' v) hv htrue
  doomLine D ch _ _ := fun ⟨f, hf, hp⟩ _ => by
    refine (chance_mono fun u hu => ?_).trans
      (OneMessageFold.chance_draw (F := reader) (Shown.draw_uniform ([] : List (Shown.System Unit))) _ _ hp)
    exact fun hd => hu ⟨f, hf, hd⟩
  lines ch := ⟨by show (0 : ℚ) ≤ _ / _; positivity, fun _ => by
    show (roots ch : ℚ) / Fintype.card E4 ≤ 1 / 2 ^ 218
    rw [card_E4]
    cases ch <;> norm_num [roots]⟩
  extGives _ _ _ _ _ _ _ _ h := h

/-- The two bounds, with the luck of the calls counted. -/
theorem ideal_bounds {E : Compressed.DB (Cell sorts) sorts.Val → Prop} {Mem : Type} [Fintype Mem] [Fintype (Cell sorts)] [Fintype sorts.Val]
    {k} (A : Prog (Cell sorts) sorts.Val Mem k) (ψ) (q d n : ℕ) (hA : A.Caps q d n) (hψ : mass ψ = 1)
    (h0 : q = 0 → A.prob ψ E ≤ A.lucky ψ (fun _ _ => nums.κ) + (nums.β + 1) * n ^ 2 * nums.r2 / 2)
    (h1 : ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ E ≤ yBound nums q d n (A.lucky ψ fun _ _ => nums.κ) a e ^ 2) :
    (q = 0 → A.prob ψ E ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
      ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ E ≤ yBound nums q d n (n / 2 ^ 218) a e ^ 2 := by
  have pos : (0 : ℚ) ≤ nums.κ := by simp [nums, FoldGame.tableOne]
  have luck : A.lucky ψ (fun _ _ => nums.κ) ≤ n / 2 ^ 218 :=
    (CompileOuter.lucky_le_calls pos (fun _ _ => le_rfl) hA hψ).trans (le_of_eq (by
      simp [nums, FoldGame.tableOne]; ring))
  refine ⟨fun hq => (h0 hq).trans (add_le_add luck (le_of_eq ?_)), fun a e ha he => (h1 a e ha he).trans ?_⟩
  · simp only [nums, FoldGame.tableOne]
    push_cast
    rw [pow_succ (2 : ℝ) 448]
    generalize (2 : ℝ) ^ 448 = x
    ring
  generalize A.lucky ψ (fun _ _ => nums.κ) = x at luck
  generalize nums = N
  have amp0 (κ : ℝ) : 0 ≤ amp N q d n κ := by unfold amp r0; positivity
  have a1 := amp0 N.κ
  have a2 := amp0 0
  unfold yBound r0
  gcongr

/-- The two bounds for each game that meets the rules at these numbers. -/
theorem ideal_of {G : Game sorts} {Mem : Type} [Fintype Mem] [Fintype (Cell sorts)] [Fintype sorts.Val]
    (rules : Oracle.Rules G nums) {k} (A : Prog (Cell sorts) sorts.Val Mem k) (ψ) (q d n : ℕ) (hA : A.Caps q d n)
    (hψ : mass ψ = 1) : (q = 0 → A.prob ψ G.Miss ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
      ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ G.Miss ≤ yBound nums q d n (n / 2 ^ 218) a e ^ 2 := by
  have pos : (0 : ℚ) ≤ nums.κ := by simp [nums, FoldGame.tableOne]
  have ch : Charges G fun _ _ => nums.κ := ⟨fun _ _ => pos, fun _ _ ch _ _ _ hr _ => (rules.lines ch).2 hr.2.1⟩
  exact ideal_bounds A ψ q d n hA hψ (define_define _ Mem k _ _ _ A ψ q d n rules nums_ok ch hA hψ).2
    fun a e ha he => OracleEnd.define_whole _ Mem k _ _ _ A ψ q d n a e rules nums_ok ch hA hψ ha he

theorem Proof.idealFolds : IdealFolds := fun _ _ hk _ _ _ _ _ A ψ q d n => ideal_of (fold_rules hk) A ψ q d n

/-! ## A native run is a chain -/

/-- The state of the check after these cells, the newest first. -/
def played (f : Folding) : List (List K × (Fin 224 → K)) → FoldGame.State (Fin 45) E4
  | [] => ⟨0, [], 0, 0⟩
  | [c] => ⟨el limbs embAlg [c.2 0, c.2 1, c.2 2, c.2 3], order, 0, batch (el limbs embAlg [c.2 0, c.2 1, c.2 2, c.2 3]) f.v⟩
  | c :: d :: older =>
    let s := played f (d :: older)
    let e := el limbs embAlg [c.2 0, c.2 1, c.2 2, c.2 3]
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e,
        ClaimFold.nextClaim s.claim (el limbs embAlg (c.1.take 4)) (el limbs embAlg (c.1.drop 4)) e⟩

theorem runs_later (f : Folding) (iv : List K) (γ : E4) (ks : List (Fin 45)) (Q' c) (m : Mach K) (out m') (hp : m.pend = [])
    (hd : m.drawn = true) (hc : m.cap = cv limbs iv m.log) (hn : m.log ≠ [])
    (hs : played f (cells limbs iv m.log).reverse = ⟨γ, ks, Q', c⟩)
    (h : Runs limbs (ClaimFold.rounds order.toFinset γ f.P ks Q' c) (later limbs embAlg ks.length) m out m') :
    ∃ rs, rs.length = ks.length ∧ (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧ m'.ended = rs ++ m.log ∧
      let s := played f (cells limbs iv m'.ended).reverse
      s.todo = [] ∧ out.1 = s.Q ∧ out.2 * ClaimFold.weight order.toFinset s.γ f.P s.Q = s.claim := by
  induction ks generalizing Q' c m with
  | nil =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 4 := hl
      by_cases t : el limbs embAlg ws * ClaimFold.weight order.toFinset γ f.P Q' = c
      · simp only [Prot.check, if_pos t] at h
        cases h
        have e : (absorbs limbs [.e 1, .boundary] m ws).ended = m.log := by
          have : 0 < ws.length := by omega
          simp [absorbs, Op.run, Op.len, List.take_of_length_le hl.le, element_small ws m hl (by simp [hp]),
            Mach.boundary, hp, this, Mach.call, hd, Mach.ended]
        exact ⟨[], rfl, by simp, e, by rw [e, hs]; exact ⟨rfl, rfl, t⟩⟩
      · simp only [Prot.check, if_neg t] at h
        cases h
  | cons k ks ih =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 8 := hl
      cases h with
      | @draw _ _ _ _ _ _ _ _ er m₁ _ _ hq h =>
        have e : absorbs limbs [.e 2] m ws = { m with pend := ws } := by
          simp [absorbs, Op.run, Op.len, List.range_succ, List.take_of_length_le hl.le,
            element_small (ws.take 4) m (by simp [hl]) (by simp [hp]), hp,
            List.take_of_length_le (show (ws.drop 4).length ≤ 4 by simp [hl])]
          rw [element_small _ _ (by simp [hl]) (by simp [hl])]; simp
        have p : 0 < ws.length := by omega
        simp only [e, squeezes, Mach.squeeze, p, true_or, if_true, Mach.call, hd] at hq
        simp only [show ¬¬(1 ≤ 4 ∧ 4 ≤ 7) by decide, if_false, Option.bind_some, Option.map_some,
          Option.some.injEq, Prod.mk.injEq, List.append_nil, List.drop_zero] at hq
        obtain ⟨rfl, rfl⟩ := hq
        obtain ⟨d, older, eo⟩ : ∃ d older, (cells limbs iv m.log).reverse = d :: older := by
          obtain ⟨a, l, hm⟩ := List.exists_cons_of_ne_nil hn
          simp [hm, cells]
        obtain ⟨rs, a, b, c', d'⟩ := ih _ _ _ rfl rfl (by simp [cv, enter, hc]) (by simp) (by
          rw [eo] at hs
          simp [cells, eo, played, hs, ahead, squeezes, take_buf, stream, enter, hc]
          congr!) h
        exact ⟨rs ++ [[ws]], by simp [a], fun r hr => (List.mem_append.1 hr).elim (b r)
          fun hr => ⟨ws, by simpa using hr, hl⟩, by simpa using c', d'⟩

theorem fold_cells (f : Folding) {salt lv kk out m} (hk : kk.length ≤ 14)
    (h : Core.Folded limbs embAlg salt lv kk f.P f.v out m) :
    ∃ ls rs, Spelled limbs embAlg f.P f.v ls ∧ rs.length = 45 ∧ (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧
      m.ended = rs ++ [((Fields.word f.J :: kk) :: pieces ls).reverse] ∧
      let s := played f (cells limbs (ivFs limbs salt (lv + 1)) m.ended).reverse
      s.todo = [] ∧ out.1 = s.Q ∧ out.2 * ClaimFold.weight order.toFinset s.γ f.P s.Q = s.claim := by
  obtain ⟨-, ls, hs, h⟩ := h
  have e0 := early_block (X := limbs) (iv := ivFs limbs salt (lv + 1)) (limbs.wd f.J :: kk)
    (.init limbs salt (lv + 1)) [] (kk.length + 1) (by simp [Early, Mach.init, enter]) (by simp [Mach.init])
    (by simp [Mach.init])
  obtain ⟨⟨a, -, -, d, e⟩, z⟩ := early_pieces _ (pieces_ok hs) _ _ e0.1 e0.2
  set cs := ((Fields.word f.J :: kk) :: pieces ls).reverse with hcs
  have ec : (pieces ls).reverse ++ ((chunks 16 (kk.length + 1)
      ((Mach.init limbs salt (lv + 1)).pend ++ limbs.wd f.J :: kk)).reverse ++ []) = cs := by
    rw [show (Mach.init limbs salt (lv + 1)).pend = [] from rfl, List.nil_append, chunks, if_neg (by simp),
      List.take_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega), chunks_nil, hcs]
    simp; rfl
  rw [ec] at d e
  obtain ⟨e1, e2, e3, e4⟩ := e (by simp [hcs])
  change (Fold.opened limbs salt lv kk ls).drawn = _ at a
  change (Fold.opened limbs salt lv kk ls).cap = _ at d
  change (Fold.opened limbs salt lv kk ls).called = _ at e1
  change (Fold.opened limbs salt lv kk ls).sq = _ at e2
  change (Fold.opened limbs salt lv kk ls).log = _ at e3
  change (Fold.opened limbs salt lv kk ls).buf = _ at e4
  change (Fold.opened limbs salt lv kk ls).pend = _ at z
  generalize Fold.opened limbs salt lv kk ls = m0 at *
  change Runs limbs (foldTree order.toFinset (fun _ => none) order f.P f.v) (Fold.steps limbs embAlg 45) m0 out m at h
  rw [show Fold.steps limbs embAlg 45 = Fold.steps limbs embAlg order.length by rw [order_shape.2]] at h
  cases h with
  | @draw _ _ _ _ _ _ _ _ g m₁ _ _ hq h =>
    simp only [squeezes, Mach.squeeze, z, e1, e2] at hq
    simp at hq
    obtain ⟨rfl, rfl⟩ := hq
    rw [afterGamma, fill_zero] at h
    obtain ⟨rs, r1, r2, r3, r4⟩ := runs_later f (ivFs limbs salt (lv + 1)) _ _ _ _ _ _ _ rfl rfl
      (by simp [cv, d, e3]) (by simp [e3])
      (by simp [cells, e3, e4, played, ahead, squeezes, take_buf, stream, cv]) h
    exact ⟨ls, rs, hs, r1.trans order_shape.2, r2, by simpa [e3, hcs] using r3, r4⟩

theorem lists_state {D s tag ch rs} (f : Folding) (h : Shown.Lists limbs s tag ch rs)
    (ha : ∀ c ∈ ch.prefixes, Agrees limbs D c.last) (h8 : ∀ r ∈ rs.dropLast, ∃ ws, r = [ws] ∧ ws.length = 8) :
    (foldGame keys tables).Linked D ch ∧ ch.round + 1 = rs.length ∧ ch.start.tag = tag ∧
      (∃ r, rs.getLast? = some r ∧ ch.start.msg.1 = r.map Shown.fill) ∧
      ∃ v, D ch.last = some v ∧ List.ofFn v.1 = cv limbs (ivFs limbs (wide s) tag) rs ∧
        f.state ch (ch.vals D) (reader.draw v) = played f (cells limbs (ivFs limbs (wide s) tag) rs).reverse := by
  have filled := (rounds_chain K Q limbs (wide s) tag).2
  have dr (v : sorts.Val) : reader.draw v = el limbs embAlg [v.2 0, v.2 1, v.2 2, v.2 3] := rfl
  induction h with
  | first m r hm =>
    obtain ⟨v, hv, h1, h2⟩ := ha _ (List.mem_singleton.2 rfl)
    rw [hm] at h1 h2
    refine ⟨trivial, rfl, rfl, ⟨r, rfl, hm⟩, v, hv, h1.trans (filled _ r).1, ?_⟩
    have e : ∀ p, v.2 p = stream limbs (ivFs limbs (wide s) tag) r p := fun p => (h2 p).trans (congrFun (filled _ r).2 p)
    simp only [dr, e, Folding.state, cells, List.nil_append, List.reverse_singleton, played, cv]
  | @next ch older k m r h hk hm ih =>
    have ne : older ≠ [] := by cases h <;> simp
    obtain ⟨o, os, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨i1, i2, i3, i4, w, hw, i5, i6⟩ := ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      fun x hx => h8 x (List.mem_cons_of_mem _ hx)
    obtain ⟨ws, rfl, hws⟩ := h8 r List.mem_cons_self
    obtain ⟨v, hv, h1, h2⟩ := ha _ List.mem_cons_self
    rw [hm, hk] at h1 h2
    refine ⟨⟨i1, w, hw, List.ofFn_injective (i5.trans hk.symm)⟩, congrArg (· + 1) i2, i3, i4, v, hv,
      h1.trans (filled _ _).1, ?_⟩
    have e : ∀ p, v.2 p = stream limbs (cv limbs (ivFs limbs (wide s) tag) (o :: os)) [ws] p :=
      fun p => (h2 p).trans (congrFun (filled _ _).2 p)
    have pr : reader.pair m = (el limbs embAlg (ws.take 4), el limbs embAlg (ws.drop 4)) :=
      pair_fill limbs.U hm hws
    obtain ⟨c, cs, eo⟩ : ∃ c cs, (cells limbs (ivFs limbs (wide s) tag) (o :: os)).reverse = c :: cs := by simp [cells]
    rw [cells, List.reverse_append, List.reverse_singleton, List.singleton_append, eo]
    rw [eo] at i6
    simp only [Folding.state, Chain.vals, played, List.tail_cons, List.headD_cons, hw, Option.elim_some,
      i6, pr, dr v, e, List.reverse_singleton, List.flatten_singleton]
    cases (played f (c :: cs)).todo <;> rfl

theorem fold_short (hk : Apart keys) {pub : Size × List ℕ} {lv own cs out m}
    (hkey : (pub.2.take 7).map Fields.word = keys pub.1) (h8 : cs.length ≤ 8)
    (ho : own.length = if lv = 65535 then 7 else 0) (hf : Folds pub lv own cs out m) : Built.ShortLog m := by
  let f : Folding := ⟨pub.1, cs.length, fun j => cs[j].1, fun j => cs[j].2⟩
  obtain ⟨e0, hf⟩ := hf
  rw [hkey] at hf
  obtain ⟨ls, rs, s1, s2, s3, s4, s5, s6, s7⟩ := fold_cells f (by rw [List.length_append, hk.1, ho]; split_ifs <;> omega) hf
  have np : (pieces ls).length ≤ 12 * 8 := by
    refine (Built.length_flatMap_le _ 12 _ fun l hl => ?_).trans (by simp only [List.length_ofFn, f]; omega)
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hl
    rw [List.length_map, (chunks_spec (by norm_num) _ _ le_rfl).1, (spelled_len s1 j).1]
  rw [Built.ShortLog, s4]
  refine ⟨fun r hr => ?_, by simp, by simp; omega, fun r hr => ?_⟩ <;> rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨ws, rfl, -⟩ := s3 r hr; simp
  · rw [List.mem_singleton.1 hr]; simp
  · obtain ⟨ws, rfl, h⟩ := s3 r hr; simp [h]
  · rw [List.mem_singleton.1 hr]
    refine ⟨by simp; omega, fun b hb => ?_⟩
    rcases List.mem_cons.1 (List.mem_reverse.1 hb) with rfl | hb
    · simp only [List.length_cons, List.length_append, hk.1, ho]; split_ifs <;> omega
    · exact (pieces_ok s1 b hb).2

theorem miss_of (hk : Apart keys) {pub : Size × List ℕ} {lv own cs out m more} (hc : pub.1 ∈ sizes)
    (hkey : (pub.2.take 7).map Fields.word = keys pub.1) (h8 : cs.length ≤ 8) (odd : lv % 2 = 1 ∧ lv < 2 ^ 16)
    (ho : own.length = if lv = 65535 then 7 else 0) (hf : Folds pub lv own cs out m)
    (ht : ClaimFold.Holds (entrySum 20 19 (tables out.1)) out.2) (bad : ∃ e ∈ cs, ¬ ClaimFold.Holds (entrySum 20 19 (tables pub.1)) e) :
    (foldGame keys tables).Miss (asked limbs (foldCalls pub lv m ++ more)) := by
  let f : Folding := ⟨pub.1, cs.length, fun j => cs[j].1, fun j => cs[j].2⟩
  have short := fold_short hk hkey h8 ho hf
  obtain ⟨e0, hf⟩ := hf
  rw [hkey] at hf
  obtain ⟨ls, rs, s1, s2, s3, s4, s5, s6, s7⟩ := fold_cells f (by rw [List.length_append, hk.1, ho]; split_ifs <;> omega) hf
  have tag : Fields.word lv + 1 = Fields.word (lv - 1) := by
    rw [← Nat.xor_one_of_odd (Nat.odd_iff.2 odd.1), word_xor]; exact congrArg _ pinned.one.symm
  let s : sorts.Salt := fun i => saltIn pub i
  have iv : ivFs limbs (saltIn pub) (Fields.word lv + 1) = ivFs limbs (wide s) (Fields.word (lv - 1)) := by
    rw [tag]
    exact congrArg Mach.cap (congrFun (init_salt fun i hi => by simp [wide, s, hi]) _)
  obtain ⟨lk, rd, tg, ⟨r, g1, g2⟩, v, hv, -, hst⟩ := lists_state (keys := keys) (tables := tables)
    (D := asked limbs (foldCalls pub lv m ++ more)) f (Built.lists_chainOf s (lv - 1) short).1
    (fun c hc => Built.agrees_asked (List.mem_append_left _ (List.mem_map_of_mem hc)))
    (by rw [s4, List.dropLast_concat]; exact s3)
  rw [s4, List.getLast?_concat] at g1
  have op : f.Opens keys (chainOf limbs s (lv - 1) m).start := by
    refine ⟨hc, h8, own, ?_, ls, s1, by rw [g2, ← Option.some.inj g1, ← List.map_reverse, List.reverse_reverse]⟩
    rw [ho, tg]
    refine if_congr ⟨fun e => by rw [e], fun e => ?_⟩ rfl rfl
    have := word_injOn (show lv - 1 < 2 ^ 64 by omega) (show 65534 < 2 ^ 64 by norm_num) e
    omega
  rw [iv, ← hst] at s5 s6 s7
  rw [s4, List.length_append, s2] at rd
  refine .inr ⟨⟨chainOf limbs s (lv - 1) m, [], default, fun _ => none⟩, ⟨⟨lk, ⟨f, op, (Nat.succ_injective rd).le⟩,
    ⟨rfl, fun _ _ h => by simp at h⟩, fun h => h.elim, fun _ _ h => by cases h⟩, v, hv, f, op, s5, out.2.2, s7,
      by rw [e0] at ht; rw [← s6]; exact ht⟩, fun ⟨f', op', all⟩ => ?_⟩
  cases opens_unique hk op op'
  obtain ⟨e, he, no⟩ := bad
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  exact no (all ⟨j, hj⟩)

theorem size_mem (n : ℕ) : sizeOf n ∈ sizes := by unfold sizeOf; split_ifs <;> simp [sizes]

theorem checked_size {y} (h : Checked tables y) : y.1.acc.1 = y.1.pub.1 ∧ y.2.2.1 = y.1.pub.1 :=
  ⟨by rw [h.1]; rfl, h.2.2.2.1⟩

theorem four_of {α : Type} {e a b c d : α} (h : e ∈ [a, b, c, d]) : e = a ∨ e = b ∨ e = c ∨ e = d := by simpa using h

theorem Proof.foldsShown : FoldsShown := by
  intro F J f b hk h o n r bad
  have main : (shape f).rel n → (shape f).tied r n → (shape f).accTrue n →
      (∃ e ∈ entering f.entries n, ¬ (parts f.entries).holds e) → bad := by
    rintro ⟨hold, test⟩ ⟨-, pub, -⟩ acc ⟨e, he, no⟩ more
    have key : (n.head.1.2.take 7).map Fields.word = F.names n.head.1.1 := by
      rw [pub]
      simp only [r, run, List.append_assoc, List.map_append]
      rw [List.take_left' (by simp), Fixed.names, List.map_ofFn, List.map_ofFn]
      rfl
    cases n with
    | wrap x u y =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact miss_of hk test.1 key (by simp [InnerRun.claims]) (by norm_num) rfl test.2.2.2.2 acc ⟨c, hc, no⟩
    | join x y z s =>
      obtain ⟨hs, cy, cz, lv, fo⟩ := test
      have py := (hold.1 y.1 (by simp)).2.1
      have pz := (hold.1 z.1 (by simp)).2.1
      refine miss_of hk hs key (by simp) (by omega) (by rw [if_neg (by omega)]; rfl) fo acc ⟨e.2, ?_, ?_⟩
      · exact List.mem_map_of_mem (f := Prod.snd) (l := [y.1.acc, y.2.2, z.1.acc, z.2.2]) he
      · have : e.1 = x.pub.1 := by
          rcases four_of he with rfl | rfl | rfl | rfl
          exacts [py ▸ (checked_size cy).1, py ▸ (checked_size cy).2, pz ▸ (checked_size cz).1, pz ▸ (checked_size cz).2]
        exact this ▸ no
    | outer p s a ys =>
      obtain ⟨hs, cy, four, y, hy, own, ho, fo⟩ := test
      obtain ⟨z, hz, he⟩ := List.mem_flatMap.1 he
      simp only [nodeFold, show ys.head? = some y from hy, Option.elim_some]
      refine miss_of hk hs key ((Built.length_flatMap_le _ 2 _ fun _ _ => le_rfl).trans (by omega)) (by norm_num) ho fo acc
        ⟨e.2, List.mem_flatMap.2 ⟨z, hz, ?_⟩, ?_⟩
      · exact List.mem_map_of_mem (f := Prod.snd) (l := [z.1.acc, z.2.2]) he
      · have : e.1 = p.1 := by
          rcases List.mem_pair.1 he with rfl | rfl
          exacts [(hold z hz).1 ▸ (checked_size (cy z hz)).1, (hold z hz).1 ▸ (checked_size (cy z hz)).2]
        exact this ▸ no
  refine ⟨main, fun j k ⟨⟨a, t, c, kid, _⟩, lv, no⟩ => main a t c ?_⟩
  cases k with
  | inner _ _ => cases lv
  | middle x π s =>
    have : ∃ e ∈ [x.acc, π.2], ¬ (parts f.entries).holds e := by
      by_contra all
      push Not at all
      exact no ⟨all _ (by simp), all _ (by simp)⟩
    obtain ⟨e, he, no⟩ := this
    refine ⟨e, ?_, no⟩
    cases n with
    | wrap _ _ _ => cases List.mem_singleton.1 kid
    | join p y z _ =>
      rcases (List.mem_append.1 kid).imp both_eq both_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [List.mem_append_left [_, _] he, List.mem_append_right [_, _] he]
    | outer _ _ _ ys =>
      obtain ⟨y, hy, m⟩ := List.mem_flatMap.1 kid
      obtain ⟨rfl, rfl⟩ := both_eq m
      exact List.mem_flatMap.2 ⟨y, hy, he⟩

end Aggregate.Tree
