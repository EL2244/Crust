import Refine.GyreHelpedBatch.Witness.CrewPlan
import Refine.GyreHelpedBatch.Proof.RelayDelivers
/-! # Two helpers on one path

Both helpers take the same messages and stand in the same state after each. So each echo is true, and a digest that counts the
broadcasts does not clash. -/
set_option maxRecDepth 100000
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)
open Relay (Fine)
open Pair (pair delivery)

variable {α : Type} (O : Oracles) (w : Fin 2 → Part pair α) (P : Plan 1 Fq α) (γ : ℕ → Ext Fq) (mk : ℕ) (T : Bytes)
@[irreducible] def cnt (d : Bytes) : ℕ := number d / 768
@[irreducible] def Marked (d : Bytes) : Prop := d.length = 64 ∧ number d % 256 = mk
/-- What the oracles and the parts meet. -/
structure Alike : Prop where
  node : ∀ a (y : Helper pair), 1 ≤ takesIn y.view → y.node O (w a) = P.run y.view
  me : ∀ a, (w a).me = a
  mac : ∀ a (y : Helper pair) i j s, y.mac O (w a) i j s = List.replicate 32 0
  coin : ∀ (y : Helper pair) t, Marked mk y.dg → (∀ i, t = .coin i → i < 100) → y.coin O t = γ (spot t)
  next : ∀ d b, Marked mk d → cnt d < 200 → Marked mk (nextDg O d b) ∧ cnt (nextDg O d b) = cnt d + 1
/-- A message that the digest does not take in. -/
def Quiet (d b : Bytes) : Prop := if d = [] then b.length = 32 else b = delivery
def Step (d b d' : Bytes) : Prop := (d = [] → b.length = 32 → b = T) ∧ (Quiet d b ∧ d' = d ∨ cnt d' = cnt d + 1)
/-- Both helpers answer each message and come to one state. -/
inductive Trail : Helper pair → List Bytes → Helper pair → Prop
  | nil (y) : Trail y [] y
  | cons {y b y' l z} : (∀ a, ∃ r, y.round O (w a) b = (.ok r, y')) → Step T y.dg b y'.dg → Trail y' l z → Trail y (b :: l) z
def Ready (y : Helper pair) (c : Plan 1 Fq α) (d : ℕ) : Prop :=
  y.stage = .running ∧ 1 ≤ takesIn y.view ∧ P.run y.view = c ∧ Marked mk y.dg ∧ cnt y.dg + d < 200
def Drives (Φ : α → Prop) (y : Helper pair) (c : Plan 1 Fq α) : Prop := ∃ y' z, (∀ a, ∃ r, (y.toss O (w a)).speak O (w a) = .ok (r, y')) ∧
  y'.dg = y.dg ∧ Trail O w T y' (say γ false c) z ∧ z.stage = .passed ∧ z.view = y.view ++ walk γ c ∧ ∃ a, P.run z.view = .pass a ∧ Φ a
variable {O w P γ mk T} (h : Alike O w P γ mk) {Φ : α → Prop} {bad : List (Input 1) → Finset (Ext Fq)}
theorem marked_ne {d : Bytes} (m : Marked mk d) : d ≠ [] := fun e => by unfold Marked at m; simp [e] at m
theorem heard {y y₁ : Helper pair} {b c e} (st : y.stage = .running) (m : Marked mk y.dg) (hh : ∀ a, y.hear O (w a) b = .ok y₁)
    (hs : b = delivery ∧ y₁.dg = y.dg ∨ cnt y₁.dg = cnt y.dg + 1) (hv : y₁.view = y.view ++ e) (hd : Drives O w P γ T Φ y₁ c) :
    ∃ z, Trail O w T y (b :: say γ false c) z ∧ z.stage = .passed ∧ z.view = y.view ++ (e ++ walk γ c) ∧ ∃ a, P.run z.view = .pass a ∧ Φ a := by
  obtain ⟨y', z, h1, h2, h3, h4, h5, h6⟩ := hd
  refine ⟨z, .cons (fun a => let ⟨r, e⟩ := h1 a; ⟨r, by rw [Helper.round, st]; simp only [hh, Except.bind, e]⟩)
    ⟨fun e => absurd e (marked_ne m), ?_⟩ h3, h4, by rw [h5, hv, List.append_assoc], h6⟩
  rw [h2, Quiet, if_neg (marked_ne m)]
  exact hs
theorem read_list (v : List Fq) (hv : v.length < 2 ^ 32) : readLists 2 v.length (listMsg v) = some fun _ => v := by
  unfold listMsg
  exact Relay.readLists_wire (fun _ => v) (fun _ => rfl) hv
theorem hear_list {p : Part pair α} {y : Helper pair} {v k} (n : y.node O p = .list v k) (hv : v.length < 2 ^ 32) :
    y.hear O p (listMsg (v.map (·.1))) = .ok ((y.absorb O (listMsg (v.map (·.1)))).after [.listed (consts v)]) := by
  have := read_list (v.map (·.1)) (by rwa [List.length_map])
  rw [List.length_map] at this
  generalize listMsg _ = b at this ⊢
  rw [Helper.hear, n]
  dsimp only
  rw [this]
  dsimp only
  rw [if_neg (not_not.2 rfl), if_pos fun i _ => ⟨C ((v.map (·.1)).getD i 0), by simp, fun _ _ => eval_C⟩]
  rfl
theorem takes_more (V U : List (Input 1)) (h : 1 ≤ takesIn V) : 1 ≤ takesIn (V ++ U) := by rw [takes_append]; omega
variable (O w P γ mk T Φ bad) in
def Moves (c : Plan 1 Fq α) : Prop := ∀ s lo d (y : Helper pair), s ≤ 1 → Fine s y.pairs c → Tidy lo d c → Goes Φ c →
  Good γ bad y.view c → Ready P mk y c d → Drives O w P γ T Φ y c
include h in
attribute [local irreducible] listMsg vals consts Pair.delivery in
theorem drive (c : Plan 1 Fq α) : Moves O w P γ mk T Φ bad c ∧ (∀ k, c = .take k → Moves O w P γ mk T Φ bad k) ∧
    ∀ k, c = .echo (.take k) → Moves O w P γ mk T Φ bad k := by
  have same {y : Helper pair} {c d} (r : Ready P mk y c d) (hc : ∀ t k, c ≠ .coin t k) (a) : y.node O (w a) = c ∧ y.toss O (w a) = y :=
    have e := (h.node a y r.2.1).trans r.2.2.1
    ⟨e, (toss_cases y).elim (fun ⟨t, k, e', _⟩ => absurd (e.symm.trans e') (hc t k)) (·.2)⟩
  induction c with
  | stop => exact ⟨fun _ _ _ _ _ _ _ g => g.elim, nofun, nofun⟩
  | sealed => exact ⟨fun _ _ _ _ _ f => f.elim, nofun, nofun⟩
  | take k ih => exact ⟨fun _ _ _ _ hs f => absurd f.1 (by omega), fun _ e => by cases e; exact ih.1, nofun⟩
  | pass x =>
    refine ⟨fun s lo d y _ _ _ g _ r => ⟨{ y with stage := .passed }, _, fun a => ⟨[], ?_⟩, rfl, .nil _, rfl, by simp [walk], x, r.2.2.1, g⟩, nofun, nofun⟩
    rw [(same r nofun a).2, Helper.speak, (same r nofun a).1]
  | coin t k ih =>
    refine ⟨fun s lo d y _ f ti g gd r => ?_, nofun, nofun⟩
    have r' : Ready P mk (y.after [.coin (γ (spot t))]) (k (γ (spot t))) d :=
      ⟨r.1, takes_more _ _ r.2.1, by rw [Helper.after, run_append, r.2.2.1]; rfl, r.2.2.2⟩
    obtain ⟨y', z, h1, h2, h3, h4, h5, h6⟩ := (ih _).1 1 _ d (y.after [.coin (γ (spot t))]) le_rfl (f.2 _) (ti.2.2 _) (g _ gd.1) gd.2.2 r'
    refine ⟨y', z, fun a => ?_, h2, h3, h4, by rw [h5]; simp [Helper.after, walk], h6⟩
    rw [Helper.toss, (h.node a y r.2.1).trans r.2.2.1]
    dsimp only
    rw [h.coin y t r.2.2.2.1 ti.2.1, ← (same r' (fun t' k' e => by have := f.2 (γ (spot t)); rw [e] at this; exact absurd this.1 (by omega)) a).2]
    exact h1 a
  | echo k ih =>
    refine ⟨fun s lo d y hs f ti g gd r => ?_, nofun, fun _ e => by cases e; exact ih.2.1 _ rfl⟩
    have f : Fine 0 y.pairs k := f.elim (fun f => absurd f.1 (by omega)) (·.2)
    have nt : ∀ x, k ≠ .take x := fun x e => by rw [e] at f; exact absurd f.1 (by omega)
    obtain ⟨z, t⟩ := heard (T := T) (b := delivery) (e := [.echoed]) (y₁ := y.after [.echoed]) r.1 r.2.2.2.1 (fun a => by
        unfold Helper.hear
        dsimp only
        rw [(same r nofun a).1]
        cases k <;> first | exact absurd rfl (nt _) | (dsimp only; rw [Pair.read_delivery]; exact if_pos fun i _ => (h.mac ..).symm))
      (.inl ⟨rfl, rfl⟩) rfl (ih.1 0 lo (d - 1) (y.after [.echoed]) (by omega) f ti.2 g gd
        ⟨r.1, takes_more _ _ r.2.1, by rw [Helper.after, run_append, r.2.2.1]; rfl, r.2.2.2.1, by have := r.2.2.2.2; show cnt y.dg + _ < _; omega⟩)
    refine ⟨y, z, fun a => ⟨_, by rw [(same r nofun a).2, Helper.speak, (same r nofun a).1]⟩, rfl, ?_, t.2⟩
    rw [say, show say γ true k = say γ false k by cases k <;> first | rfl | exact absurd rfl (nt _)]
    exact t.1
  | «show» v k ih =>
    refine ⟨fun s lo d y hs f ti g gd r => ?_, nofun, nofun⟩
    have lv : (vals v).length = v.length := by rw [vals, List.length_map]
    obtain ⟨m1, m2⟩ := h.next y.dg (lanesMsg v) r.2.2.2.1 (by have := r.2.2.2.2; omega)
    obtain ⟨z, t⟩ := heard (T := T) (b := lanesMsg v) (e := [.shown (vals v)])
      (y₁ := { (y.absorb O (lanesMsg v)).after [.shown (vals v)] with pairs := y.pairs + (v.map (·.pairs.length)).sum }) r.1 r.2.2.2.1 (fun a => by
        have := Relay.readLanes_wire (vals v) (by rw [lv, one_mul]; exact ti.2.1)
        rw [lv] at this
        simp only [Helper.hear, (same r nofun a).1, lanesMsg, this]) (.inr m2) rfl
      ((ih _).1 0 lo (d - 1) _ (by omega) (f.2 _ lv) (ti.2.2 _) g gd ⟨r.1, takes_more _ _ r.2.1, by
        show P.run (y.view ++ _) = _
        rw [run_append, r.2.2.1]; exact if_pos lv, m1, by have := r.2.2.2.2; have := ti.1; show cnt (nextDg ..) + _ < _; omega⟩)
    exact ⟨y, z, fun a => ⟨_, by rw [(same r nofun a).2, Helper.speak, (same r nofun a).1]⟩, rfl, t⟩
  | list v k ih =>
    refine ⟨fun s lo d y hs f ti g gd r => ?_, nofun, nofun⟩
    obtain ⟨m1, m2⟩ := h.next y.dg (listMsg (v.map (·.1))) r.2.2.2.1 (by have := r.2.2.2.2; omega)
    obtain ⟨z, t⟩ := heard (T := T) (b := listMsg (v.map (·.1))) (e := [.listed (consts v)])
      (y₁ := (y.absorb O (listMsg (v.map (·.1)))).after [.listed (consts v)]) r.1 r.2.2.2.1
      (fun a => hear_list (same r nofun a).1 (f.2.1.trans_lt (by norm_num))) (.inr m2) rfl
      ((ih _).1 0 lo (d - 1) _ (by omega) (f.2.2 _) (ti.2 _) g gd ⟨r.1, takes_more _ _ r.2.1, by
        show P.run (y.view ++ _) = _
        rw [run_append, r.2.2.1]; exact if_pos (consts_length v), m1, by have := r.2.2.2.2; have := ti.1; show cnt (nextDg ..) + _ < _; omega⟩)
    exact ⟨y, z, fun a => ⟨_, by rw [(same r nofun a).2, Helper.speak, (same r nofun a).1]⟩, rfl, t⟩
  | deal x c k ih =>
    refine ⟨fun s lo d y hs f ti g gd r => ?_, nofun, nofun⟩
    let y' : Helper pair := { y.after [.dealt] with counts := y.counts ++ [⟨x, c⟩] }
    have n' (a) : y'.node O (w a) = k := (h.node a y' (takes_more _ _ r.2.1)).trans (by
      show P.run (y.view ++ _) = _
      rw [run_append, r.2.2.1]; rfl)
    have sp (a) : ∃ q, (y.toss O (w a)).speak O (w a) = .ok (q, y') := ⟨_, by
      rw [(same r nofun a).2, Helper.speak, (same r nofun a).1]; exact if_neg (not_lt.2 f.2.1)⟩
    have due (a) : readDelivery (fun i => sentCount (g := pair) (y'.counts.getLastD ⟨0, 0⟩) i (w a).me) delivery =
        some (fun _ => [], fun _ => List.replicate 32 0) := by rw [Pair.due_zero, Pair.read_delivery]
    have big := r.2.2.2.2
    have f := f.2.2.2
    cases k with
    | take k =>
      obtain ⟨z, t⟩ := heard (T := T) (b := delivery) (e := [.taken]) (y := y') (y₁ := { y'.after [.taken] with got := y'.got ++ [fun _ => []] }) r.1 r.2.2.2.1
        (fun a => by simp only [Helper.hear, n', due]) (.inl ⟨rfl, rfl⟩) rfl (ih.2.1 k rfl 0 lo (d - 1) _ (by omega) f.2 ti.2 g gd
          ⟨r.1, takes_more _ _ (takes_more _ _ r.2.1), by
            show P.run (y.view ++ _ ++ _) = _
            rw [run_append, run_append, r.2.2.1]; rfl, r.2.2.2.1, by show cnt y.dg + _ < _; omega⟩)
      exact ⟨y', z, sp, rfl, t.1, t.2.1, t.2.2.1.trans (by simp [y', Helper.after, walk]), t.2.2.2⟩
    | echo k =>
      replace f := f.resolve_right fun f => absurd f.1 (by omega)
      cases k with
      | take k =>
        obtain ⟨z, t⟩ := heard (T := T) (b := delivery) (e := [.echoed, .taken]) (y := y')
          (y₁ := { y'.after [.echoed, .taken] with got := y'.got ++ [fun _ => []] }) r.1 r.2.2.2.1
          (fun a => by simp only [Helper.hear, n', due]; exact if_pos fun i _ => (h.mac ..).symm) (.inl ⟨rfl, rfl⟩) rfl
          (ih.2.2 k rfl 0 lo (d - 1 - 1) _ (by omega) f.2.2 ti.2.2 g (by simpa [y', Helper.after, Good] using gd)
            ⟨r.1, takes_more _ _ (takes_more _ _ r.2.1), by
              show P.run (y.view ++ _ ++ _) = _
              rw [run_append, run_append, r.2.2.1]; rfl, r.2.2.2.1, by show cnt y.dg + _ < _; omega⟩)
        exact ⟨y', z, sp, rfl, t.1, t.2.1, t.2.2.1.trans (by simp [y', Helper.after, walk]), t.2.2.2⟩
      | echo => exact f.2.elim (fun f => absurd f.1 (by omega)) fun f => absurd f.1 (by omega)
      | sealed => exact f.2.elim
      | pass | stop => exact absurd f.2 (show ¬ 3 ≤ 1 by omega)
      | _ => exact absurd f.2.1 (by omega)
    | sealed => exact f.elim
    | pass | stop => exact absurd f (show ¬ 2 ≤ 1 by omega)
    | _ => exact absurd f.1 (by omega)

/-! ## What a trail gives -/
def goOn (O : Oracles) (p : Part pair α) (y : Helper pair) (l : List Bytes) : Helper pair := l.foldl (fun y b => (y.round O p b).2) y
theorem Trail.split {y z} : ∀ {l₀ l₁}, Trail O w T y (l₀ ++ l₁) z → ∃ x, (∀ a, goOn O (w a) y l₀ = x) ∧ Trail O w T x l₁ z ∧
    cnt y.dg ≤ cnt x.dg ∧ (cnt y.dg = cnt x.dg → x.dg = y.dg ∧ ∀ b l, l₀ = b :: l → Quiet y.dg b)
  | [], _, t => ⟨y, fun _ => rfl, t, le_rfl, fun _ => ⟨rfl, nofun⟩⟩
  | b :: l₀, l₁, .cons r s t => by
    obtain ⟨x, e, t', c1, c2⟩ := t.split
    refine ⟨x, fun a => by obtain ⟨_, q⟩ := r a; rw [goOn, List.foldl_cons, q]; exact e a, t', ?_⟩
    rcases s.2 with ⟨q, e⟩ | e
    · rw [e] at c1 c2
      exact ⟨c1, fun c => ⟨(c2 c).1, fun _ _ u => (List.cons.inj u).1 ▸ q⟩⟩
    · exact ⟨by omega, fun c => by omega⟩
theorem Trail.authentic {l z} (t : Trail O w T (.new pair) l z) (early : ∀ y : Helper pair, y.node O (w 0) = y.node O (w 1)) :
    Authentic (g := pair) O ∅ w fun _ => l := by
  intro a _ l₀ b s ⟨u, e⟩ ec _ c _
  dsimp only at e ⊢
  rw [← e, List.append_assoc] at t
  obtain ⟨x, ex, -⟩ := t.split
  refine ⟨l₀, ⟨[b] ++ u, by rw [← e, List.append_assoc]⟩, ?_, by rw [show (w c).after O l₀ = x from ex c, show (w a).after O l₀ = x from ex a]; exact ⟨rfl, rfl⟩⟩
  rw [show (w a).after O l₀ = x from ex a] at ec
  rw [show (w c).after O l₀ = x from ex c]
  have n : x.node O (w c) = x.node O (w a) := by fin_cases a <;> fin_cases c <;> first | rfl | exact early x | exact (early x).symm
  exact ⟨ec.1, n ▸ ec.2⟩
/-- Two messages under digests of one count, both quiet or neither, come with one digest and are equal. -/
theorem Trail.apart {l z} (t : Trail O w T (.new pair) l z) {a a' l₀ b l₁ b'} (p₀ : l₀ ++ [b] <+: l) (p₁ : l₁ ++ [b'] <+: l)
    (hc : cnt ((w a).after O l₀).dg = cnt ((w a').after O l₁).dg) (hq : Quiet ((w a).after O l₀).dg b ↔ Quiet ((w a').after O l₁).dg b') :
    ((w a).after O l₀).dg = ((w a').after O l₁).dg ∧ b = b' := by
  wlog le : l₀.length ≤ l₁.length generalizing a a' l₀ b l₁ b'
  · have := this p₁ p₀ hc.symm hq.symm (by omega); exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨u, e⟩ := List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans p₀) ((List.prefix_append _ _).trans p₁) le
  subst e
  obtain ⟨v, e⟩ := p₁
  rw [← e, List.append_assoc, List.append_assoc] at t
  obtain ⟨x, ex, t, -⟩ := t.split
  obtain ⟨x', ex', t', -, c⟩ := t.split
  have e' : (w a').after O (l₀ ++ u) = x' := by rw [← ex' a', ← ex a']; exact List.foldl_append
  rw [show (w a).after O l₀ = x from ex a, e'] at hc hq ⊢
  have head : ∀ {k : List Bytes}, l₀ ++ [b] <+: l₀ ++ k → ∃ k', k = b :: k' := fun {k} q => by
    obtain ⟨k', e⟩ := (List.prefix_append_right_inj _).1 q; exact ⟨k', e.symm⟩
  rw [← e, List.append_assoc, List.append_assoc] at p₀
  cases u with
  | nil => obtain ⟨k', e⟩ := head p₀; exact ⟨((c hc).1).symm, (List.cons.inj e).1.symm⟩
  | cons u₀ u =>
    obtain ⟨k', e⟩ := head p₀
    obtain rfl : u₀ = b := (List.cons.inj e).1
    obtain ⟨d, q⟩ := c hc
    have q := q _ _ rfl
    have q' := hq.1 q
    refine ⟨d.symm, ?_⟩
    rw [d] at q'
    cases t with | cons _ s _ =>
    cases t' with | cons _ s' _ =>
    unfold Quiet at q q'
    split_ifs at q q' with z
    · exact (s.1 z q).trans (s'.1 (d.trans z) q').symm
    · exact q.trans q'.symm
end Refine.GyreHelpedBatch.Witness.Crew
