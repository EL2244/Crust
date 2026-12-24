import Rime.Mldsa87.Proof.KeyGeneration.ShellPlainStar
import Rime.Mldsa87.Proof.KeyGeneration.ShellRunOps
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen.Shell.On
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T} {α β γ : Type}
theorem couple' (hk : Keeps) (f : Fit T C' ld w) (hI : Inv g S) {x : Call T} (μ : PMF γ) (a : γ → x.Reply × Kept T)
    (b : γ → PMF (x.Reply × Right T)) (ha : fixed g (left x S) = μ.map a) (hb : fixed g (right C' ld r x t) = μ.bind b)
    (tie : ∀ c, Inv g (a c).2 → Ext S (a c).2 → ∀ y ∈ (b c).support, Tie g C' ld r (a c) y)
    (F : x.Reply × Kept T → ℝ≥0∞) (F' : x.Reply × Right T → ℝ≥0∞) (hF : ∀ y y', Inv g y.2 → Tie g C' ld r y y' → F y ≤ F' y') :
    avg (fixed g (left x S)) F ≤ avg (fixed g (right C' ld r x t)) F' := by
  have k c (hc : c ∈ μ.support) := (hk G T C' ld w g f).2.1 x S hI (a c) (by rw [ha]; exact (PMF.mem_support_map_iff ..).2 ⟨c, hc, rfl⟩)
  rw [ha, hb, avg_map, avg_bind]
  exact avg_le_avg fun c hc => (avg_const (b c) _).symm.le.trans (avg_le_avg fun y hy => hF _ _ (k c hc).1 (tie c (k c hc).1 (k c hc).2 y hy))
theorem apart_eq (hA : Apart mark F.2) {z z'} (a : Logged g F z) (b : Logged g F z') (e : mark z (g z) = mark z' (g z')) : z = z' :=
  hA _ a _ b e
theorem root_logged {z : Root G} (h : Foreign g S z) : Logged g S (.inl (.h (z.elim .description .other))) := by
  cases z <;> exact h.1 _ (.head _) rfl
theorem root_value (z : Root G) (i : Party G) : Hop.eval (reads g i) z.value.run = mark (.inl (.h (z.elim .description .other))) (g _) := by
  cases z <;> rfl
theorem root_ne {z : Root G} {p} (h : Foreign g F z) (hI : Inv g F) (hp : p ∈ F.1.1.description) (l : Logged g F (.inl (.h (.description p))))
    (hA : Apart mark F.2) (i : Party G) : Hop.eval (reads g i) z.value.run ≠ some (at' g (.description p)) := fun e => by
  have := apart_eq hA (root_logged h) l ((root_value z i).symm.trans e)
  cases z with
  | inl p' => cases this; exact (hI.params _ hp).1 (h.2 _ rfl)
  | inr x => cases this
theorem parts_nodup (G : Setting) : (pieceSets G).Nodup := by
  refine List.Pairwise.filterMap _ (fun _ _ r => r) (List.nodup_range.pairwise_of_forall_ne fun a ha b hb e x hx y hy h => e ?_)
  simp only [Option.mem_def] at hx hy
  split_ifs at hx hy
  have k := congrArg Subtype.val ((Option.some.inj hx).trans (h.trans (Option.some.inj hy).symm))
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < G.n
  · have := congrArg ((⟨i, c⟩ : Party G) ∈ ·) k; simpa using this
  · rw [Nat.testBit_lt_two_pow ((List.mem_range.1 ha).trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow ((List.mem_range.1 hb).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem set_slot {ι : Type} [BEq ι] [LawfulBEq ι] {l : List ι} (n : l.Nodup) (c : ι) [∀ x, Decidable (x = c)] (f : ι → Key) :
    (l.map fun x => if x = c then 0 else f x).set (l.idxOf c) (f c) = l.map f := by
  refine List.ext_getElem (by simp) fun k a b => ?_
  have k' : k < l.length := by simpa using b
  rw [List.getElem_set, List.getElem_map, List.getElem_map]
  split_ifs with x y
  · subst x; rw [List.getElem_idxOf]
  · exact absurd (by rw [← y, n.idxOf_getElem]) x
  · rfl
theorem sent_ld (f : Fit T C' ld w) {i j : Party G} (h : C' ∈ sent i j) : i = ld := by
  have := (List.mem_filter.1 (List.mem_filter.1 h).1).2; rw [f.lead] at this; exact (by simpa using this : ld = i).symm
def afterMake (C' : PieceSet G) (pid : Dig) (i : Party G) (m : ℕ) (mine : Bool) (nonce : Key) : W T FirstEntry := do
  let coin ← if mine then OptionT.mk (call Op.coinDig) else text i m do H (.coin pid i (← H (.dealDraw 0 .coin)))
  let deals ← (above i).mapM fun j => do
    let x ← restOf C' i m j; if C' ∈ sent i j then OptionT.mk (call (Op.dealt m j x)) else text i m (H (.dealDigest pid i j x))
  pure ⟨nonce, coin, deals⟩
theorem ite_bind' {c : Prop} [Decidable c] (p q : W T α) (k : α → W T β) :
    (if c then p else q) >>= k = if c then p >>= k else q >>= k := by split_ifs <;> rfl
theorem wr_after (f : Fit T C' ld w) {b : Box' T} {i m σ rs pid} {mine : Bool} (k : Key) (o : Open b) (h : Has g b m σ rs) (hp : b.pid = some pid)
    (hm : if mine then b.mine = some m ∧ i = G.W.h else b.mine ≠ some m) :
    wr g C' ld (afterMake C' pid i m mine k) b = some (⟨k, at' g (.coin pid i (at' g (.dealDraw rs .coin))),
      (above i).map fun j => at' g (.dealDigest pid i j ((sent i j).map fun C => at' g (.dealDraw rs (.seed C))))⟩, b) := by
  have c : wr g C' ld (if mine then OptionT.mk (call Op.coinDig) else text i m do H (.coin pid i (← H (.dealDraw 0 .coin)))) b =
      some (at' g (.coin pid i (at' g (.dealDraw rs .coin))), b) := by
    split_ifs at hm ⊢
    · rw [hm.2]; exact wr_op o .coinDig (by simp [act, hp, hm.1, coinOf, eo_dealOf h, at', base, call]) rfl
    · rw [text_bind, wr_then (text_via (x := .dealDraw 0 .coin) (y := .deal m .coin) (r := (at' g (.dealDraw rs .coin), b)) o
        (by simp [act, eo_must, hm, Late, eo_dealOf h]) (fun v => v.getD 0) rfl)]
      exact text_H trivial
  simp only [afterMake]
  rw [← ite_bind', wr_then c, wr_then (wr_mapM fun j _ => ?_)]; · rfl
  rw [restOf, wr_then (wr_mapM (v := fun C => if C = C' then 0 else at' g (.dealDraw rs (.seed C))) fun C _ => ?_)]
  · split_ifs with x
    · obtain rfl := sent_ld f x
      refine wr_op o (.dealt m j _) ?_ rfl
      simp [act, hp, eo_must, x, eo_dealOf h, base, call, slot]
      exact congrArg (fun l => at' g (.dealDigest pid i j l)) (set_slot (((parts_nodup G).filter _).filter _) C' fun C => at' g (.dealDraw rs (.seed C)))
    · rw [List.map_congr_left fun C a => if_neg fun e : C = C' => x (e ▸ a)]; exact text_H trivial
  · split_ifs with x
    exacts [rfl, text_seed o h _ x]
def made (g : (z : Ora T ⊕ Cell G) → Below T z) (b : Box' T) (m : ℕ) (i : Party G) (pid : Dig) (mine : Bool) (x : Key) : Key × Box' T :=
  let k := at' g (.draw (g (.inr (.seed i (.run pid x)))) pid .nonce)
  (k, { b with pid := pid, made := update b.made m (some (i, x)), mine := if mine then m else b.mine
               watched := k :: b.watched, won := decide (k ∈ b.watched) })
theorem fixed_start {b : Box' T} {p i m} {mine : Bool} (o : Open b) (h : b.made m = none ∧ m < G.W.qRun ∧ at' g (.description p) ∉ b.roots ∧
    (∀ x ∈ b.pid, x = at' g (.description p)) ∧ (mine → b.mine = none ∧ i = G.W.h)) :
    fixed g ((Keygen.start (T := T) C' p i m mine).run.serve (answer C' ld 0) b) = (unif Key).bind fun x =>
      let y := made g b m i (at' g (.description p)) mine x
      fixed g ((afterMake C' (at' g (.description p)) i m mine y.1).run.serve (answer C' ld 0) y.2) := by
  have s {α β : Type} (p : W T α) (f : α → W T β) (b) : fixed g ((p >>= f).run.serve (answer C' ld 0) b) =
      (fixed g (p.run.serve (answer C' ld 0) b)).bind fun y => y.1.elim (.pure (none, y.2)) fun a => fixed g ((f a).run.serve (answer C' ld 0) y.2) := by
    refine (congrArg _ (Law.serve_bind ..)).trans ((fixed_bind ..).trans (congrArg _ (funext fun y => ?_)))
    rcases y with ⟨_ | _, _⟩ <;> rfl
  rw [Keygen.start, s, wr_fixed (text_H (x := .description p) trivial), PMF.pure_bind]
  show fixed g ((_ >>= afterMake C' _ i m mine : W T _).run.serve _ b) = _
  have : fixed g ((OptionT.mk (call (Op.make m i (at' g (.description p)) mine)) : W T Key).run.serve (answer C' ld 0) b) =
      (unif Key).map fun x => let y := made g b m i (at' g (.description p)) mine x; (some y.1, y.2) := by
    show fixed g (refuse C' ld 0 b _ >>= pure) = _
    rw [bind_pure, refuse, if_neg (by simp [o.1, o.2]), fixed_map]
    simp only [act]
    rw [fixed_then (p := must _) (a := ()) (by unfold must; split <;> trivial) (by rw [eval_must, if_pos h])]
    refine (congrArg _ (congrArg (unif Key).bind (funext fun x => ev_fixed g (a := some (made g b m i (at' g (.description p)) mine x)) ?_))).trans ((PMF.map_bind ..).trans
      (congrArg _ (funext fun x => PMF.pure_map ..)))
    simp [made, drawOf, o.2, at', base, cell, call, up, got, OptionT.lift, OptionT.mk, OptionT.run, ev_bind]; rfl
  rw [s, this, PMF.bind_map]; rfl
end Rime.Mldsa87.Keygen.Shell.Pl
