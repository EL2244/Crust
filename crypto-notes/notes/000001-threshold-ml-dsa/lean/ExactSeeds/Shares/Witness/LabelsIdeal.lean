import ExactSeeds.Shares.Witness.LabelsPlay
import Common.Tools.Law
/-! # The attempt in the labels of masks: the program against the simulator

The last holder to send Fetch gets its message from uniform draws of the simulator, one for each attempt and place. So the differences
that the program gives fall in a set with no more than the chance of a uniform value, whatever happened before. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open scoped ENNReal

section Tools
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {φ : β → ℝ≥0∞} {ε : ℝ≥0∞}
/-- Under each host the mean of `φ` on the result is at most `ε`. -/
def AtMost (φ : β → ℝ≥0∞) (ε : ℝ≥0∞) (p : Prog Q R β) : Prop :=
  ∀ (τ : Type) (h : (x : Q) → τ → PMF (R x × τ)) (t : τ), mean (lawWith h p t) (fun r => φ r.1) ≤ ε
theorem AtMost.pure {b : β} (h : φ b ≤ ε) : AtMost φ ε (pure b : Prog Q R β) := fun _ _ _ => (mean_lawWith_pure ..).trans_le h
theorem AtMost.bind {P : α → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (l : Leaves P p) (h : ∀ a, P a → AtMost φ ε (k a)) :
    AtMost φ ε (p >>= k) := fun τ g t =>
  (mean_lawWith_seq ..).trans_le (mean_le _ fun r hr => h _ (lawWith_leaves l t r hr) τ g _)
theorem AtMost.after (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, AtMost φ ε (k a)) : AtMost φ ε (p >>= k) :=
  .bind (leaves_all (fun _ => trivial) p) fun a _ => h a
theorem AtMost.map {p : Prog Q R α} {f : α → β} (h : AtMost (fun a => φ (f a)) ε p) : AtMost φ ε (f <$> p) := fun τ g t =>
  (mean_lawWith_map ..).trans_le (h τ g t)
theorem AtMost.serve {p : Prog Q R β} (h : AtMost φ ε p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    AtMost (fun r => φ r.1) ε (p.serve k s) := fun _ g t => (mean_lawWith_serve ..).trans_le (h _ (under g k) (s, t))
theorem AtMost.law {p : Prog Q R β} (h : AtMost φ ε p) (E : Env Q R) : mean (E.law p) φ ≤ ε :=
  (E.mean_law ..).trans_le (mean_le _ fun s _ => h _ _ s)
/-- A program that makes no marked call keeps what unmarked calls keep. -/
theorem leaves_unmarked {o : Q → Bool} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hI : ∀ x s, o x = false → I s → Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (c : p.Calls o 0) {s : σ} (i : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact i
  | draw _ _ ih => exact fun b => ih b (c b) i
  | ask x _ ih =>
    have e : o x = false := by simpa using c.1
    exact leaves_bind (hI x s e i) fun r hr => ih r.1 (by simpa using c.2 r.1) hr
end Tools

section Uniform
variable {Γ : Profile} {G : Engine Γ}
theorem gap_add (e e' : G.Msg) : gap (e + e') = gap e + gap e' := by
  funext j h
  simp only [gap, Msg.on, Pi.add_apply]
  split_ifs <;> simp only [Pi.add_apply, Pi.zero_apply] <;> ring
/-- On uniform messages the differences are uniform. -/
theorem gap_unif (l : 2 ≤ G.most) (k : Rows Γ.σ) : (unif G.Msg).map (fun d => k + gap d) = unif (Rows Γ.σ) := by
  let δ (y : Rows Γ.σ) : G.Msg := fun a z => if a.val = 0 then
    match z with | .plain .short (.fetch ⟨.low, j⟩ h) => y j h | _ => 0 else 0
  refine unif_of_shift _ (fun y => Equiv.addRight (δ y)) fun y d => ?_
  rw [Equiv.coe_addRight, gap_add, ← add_assoc]
  congr 1; funext j h
  simp [gap, Msg.on, δ, show 0 < G.most by omega, show 1 < G.most by omega]
theorem gap_chance (l : 2 ≤ G.most) (k : Rows Γ.σ) (D : Finset (Rows Γ.σ)) :
    mean (unif G.Msg) (fun d => ind (k + gap d ∈ D)) ≤ #D / Fintype.card (Rows Γ.σ) := by
  have := mean_unif_set (D : Set (Rows Γ.σ)) #D (Set.encard_coe_eq_coe_finsetCard D).le
  rwa [← gap_unif l k, mean_map] at this
/-- Messages that agree at the places of Fetch on the first two attempts have the same differences. -/
theorem gap_congr {e e' : G.Msg} (h : ∀ a : Fin G.most, a.val < 2 → ∀ j i, e a (fetchAt j i) = e' a (fetchAt j i)) : gap e = gap e' := by
  have (a) (l : a < 2) (j i) : e.on a (fetchAt j i) = e'.on a (fetchAt j i) := by
    simp only [Msg.on]; split_ifs
    exacts [h _ l j i, rfl]
  funext j i
  simp only [gap, this 0 (by omega), this 1 (by omega)]

variable {ρ Q : _} {R : Q → Type} (C : Finset G.H) (A : Mat) (t : Vec 6 Fq) (ask : Protocol.Ask Γ.N ρ → Prog Q R (Protocol.Answer ρ))
/-- The message of the simulator at Fetch on two attempts: its differences, plus any value fixed before, fall in `D` by chance only. -/
theorem simulator_spreads (l : 2 ≤ G.most) (f : Γ.fast = false) {v : G.Sight} {w} (view : v.view = [.tops w]) (sub : v.sub = 0)
    (two : 2 ≤ v.req.attempts.length) {i : G.H} (mem : i ∈ v.req.O) (m last x) (k : Rows Γ.σ) (D : Finset (Rows Γ.σ)) :
    AtMost (fun y => ind (k + gap y.1.1 ∈ D)) (#D / Fintype.card (Rows Γ.σ)) ((simulator C A t ask).sends m i v last x) := by
  have all (a : Fin G.most) (h : a.val < 2) (j n) : v.senders t a (fetchAt j n) = v.req.O :=
    if_pos (holds_fetch f view sub (h.trans_le two) rfl)
  refine .after _ fun shown τ g s => ?_
  simp only [mean_lawWith_sample_seq, mean_lawWith_pure]
  by_cases c : Others C v.req.O i (x.sent v.g)
  · let rest : G.Msg := fun a y => offset C A t m v a y - ∑ l ∈ (v.senders t a y \ C).erase i, ((x.sent v.g l).map (·.1 a y)).getD 0
    have e (d d' : G.Msg) (d'') : gap (forms C A t m x v i (fun a => truth (shown a) (d a)) d' d'').1.1 = gap rest + gap d := by
      rw [← gap_add]
      refine gap_congr fun a h j n => ?_
      simp only [forms]
      rw [if_pos ⟨(all a h j n).symm ▸ mem, (all a h j n).symm ▸ c⟩, add_sub_assoc, add_comm]
      rfl
    simp only [e, mean_const, ← add_assoc]
    exact gap_chance l _ D
  · have e (d d' : G.Msg) (d'') : gap (forms C A t m x v i (fun a => truth (shown a) (d a)) d' d'').1.1 = gap d' := by
      refine gap_congr fun a h j n => ?_
      simp only [forms]
      rw [if_neg fun b => c (all a h j n ▸ b.2), if_pos ((all a h j n).symm ▸ mem)]
    simp only [e, mean_const]
    exact gap_chance l _ D
end Uniform

namespace Choices
variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule} (x : Choices G ρ)
/-- Each open run of holder 2 is on the request, and has taken no reply. -/
def Early (m : G.Mem ρ) : Prop := ∀ b u, some (b, u) ∈ m.runs 2 → u.view = [] ∧ u.req = x.both
/-- The asks that may change this. -/
def moves {Q₀ : Type} : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ → Bool
  | .inr (.start _ r) => r ≠ x.both
  | .inr (.reply i ..) => i = 2
  | .inr (.approved ..) => true
  | _ => false
variable {x} {m : G.Mem ρ}
theorem Early.put (h : x.Early m) {i n y} (k : ∀ b u, y = some (b, u) → i = 2 → u.view = [] ∧ u.req = x.both) : x.Early (m.put i n y) := by
  intro b u hu
  by_cases c : i = 2
  · subst c
    rw [Mem.put] at hu; dsimp only at hu; rw [update_self] at hu
    exact (List.mem_or_eq_of_mem_set hu).elim (h b u) fun e => k b u e.symm rfl
  · rw [Mem.put] at hu; dsimp only at hu; rw [update_of_ne (Ne.symm c)] at hu
    exact h b u hu

variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) (side : G.Side ρ Q R τ)
theorem leaves_after {α β : Type} {P : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) :=
  leaves_bind (leaves_all (fun _ => trivial) p) fun a _ => h a
theorem Early.speaks (h : x.Early m) {i n u} (k : i = 2 → u.view = [] ∧ u.req = x.both) (last s) :
    Leaves (fun r => x.Early r.2.1) (speaks pk side m i n u last s) :=
  leaves_after _ fun _ => h.put fun b u' e c => by
    split_ifs at e
    obtain ⟨-, rfl⟩ : true = b ∧ u = u' := by simpa using e
    exact k c
theorem Early.closes (h : x.Early m) (i n s) : Leaves (fun r => x.Early r.2.1) (closes side m i n s) :=
  leaves_after _ fun _ => h.put nofun
theorem Early.front (y) (s : G.Mem ρ × τ) (o : x.moves y = false) (h : x.Early s.1) :
    Leaves (fun r => x.Early r.2.1) (front up oracle hash pk side y s) := by
  obtain ⟨m, s⟩ := s
  rcases y with (y | z) | ask
  · exact leaves_after _ fun _ => h
  · exact leaves_after _ fun _ => h
  cases ask with
  | fix known key => simp only [Engine.front]; split_ifs <;> exact h
  | plain ask =>
    cases ask <;> simp only [Engine.front] <;> try first | exact leaves_after _ fun _ => h | exact h
    · exact leaves_after _ fun _ => h.put nofun
    · rename_i i
      refine leaves_after _ fun _ b u hu => h b u ?_
      by_cases c : i = 2
      · subst c; simp at hu
      · simpa [update_of_ne (Ne.symm c)] using hu
  | offer y =>
    simp only [Engine.front]; split_ifs
    exacts [h, fun _ => h]
  | go g =>
    simp only [Engine.front]; split
    · refine leaves_after _ fun r => ?_
      split <;> exact h
    · exact h
  | verdict i b pass points =>
    simp only [Engine.front]
    refine leaves_after _ fun r => ?_
    split
    · split_ifs <;> exact h
    · exact h
  | start i r =>
    obtain rfl : r = x.both := by simpa [moves] using o
    simp only [Engine.front]
    split_ifs with c c'
    · simp at c'
    · refine leaves_after _ fun r => ?_
      split
      · refine leaves_after _ fun g => Early.speaks pk side (fun b u hu => ?_) (fun _ => ⟨rfl, rfl⟩) _ _
        by_cases c : i = 2
        · subst c
          simp only [update_self, List.mem_append, List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with hu | ⟨-, rfl⟩
          exacts [h b u hu, ⟨rfl, rfl⟩]
        · exact h b u (by simpa [update_of_ne (Ne.symm c)] using hu)
      · exact h
    · exact h
  | approved i n y => simp [moves] at o
  | reply i n e y =>
    have ne : i ≠ 2 := by simpa [moves] using o
    rcases front_reply up oracle hash pk side m i n e y s with c | ⟨u, p, -, c⟩ <;> rw [c]
    · exact h
    refine leaves_after _ fun r => ?_
    split_ifs
    swap; · exact h.closes ..
    refine leaves_after _ fun y => ?_
    split_ifs
    · exact h.closes ..
    refine leaves_after _ fun ch => leaves_after _ fun l => ?_
    split_ifs
    exacts [h.put nofun, h.speaks pk side (fun c => absurd c ne) _ _]
/-- The result of the program lies in `D`. -/
def Within (D : Finset (Rows σ)) (y : Option (Rows σ)) : Prop := ∃ z ∈ D, y = some z
/-- The last reply, for any messages of holders 0 and 1. -/
theorem last_spreads (l : 2 ≤ G.most) (C : Finset G.H) (ask : Protocol.Ask 3 ρ → Prog Q R (Protocol.Answer ρ)) (h : x.Early m) (e s)
    (r₀ r₁ : G.Answer ρ) (D : Finset (Rows σ)) :
    AtMost (fun r => ind (Within D ((total r₀ r₁ r.1).map gap))) (#D / Fintype.card (Rows σ))
      (front up oracle hash pk (simulator C pk.1.2 pk.2 ask) (.inr (.reply 2 0 e none)) (m, s)) := by
  have quiet {o : G.Answer ρ} (n : ∀ y, o ≠ .sent y) : ind (Within D ((total r₀ r₁ o).map gap)) ≤ #D / Fintype.card (Rows σ) := by
    have : total r₀ r₁ o = none := by
      unfold total; split
      exacts [absurd rfl (n _), rfl]
    rw [this, ind_neg (by simp [Within])]; exact zero_le
  rcases front_reply up oracle hash pk (simulator C pk.1.2 pk.2 ask) m 2 0 e none s with c | ⟨u, -, r, -⟩
  · rw [c]; exact .pure (quiet nofun)
  obtain ⟨v, q⟩ := h true u (List.mem_of_getElem? r)
  rw [front_top up oracle hash pk _ m 2 0 r v]
  refine .after _ fun y => ?_
  split_ifs
  · exact .after _ fun _ => .pure (quiet nofun)
  refine .after _ fun ch => .after _ fun z => ?_
  split_ifs
  · exact .pure (quiet nofun)
  obtain ⟨-, ⟨w, -, view⟩, sub⟩ := next_top (t := pk.2) v (u.keep pk.2 e) ch y
  refine .map ?_
  by_cases b : ∃ y₀ y₁, r₀ = .sent y₀ ∧ r₁ = .sent y₁
  · obtain ⟨y₀, y₁, rfl, rfl⟩ := b
    have := simulator_spreads C pk.1.2 pk.2 ask l rfl view sub (by change _ ≤ u.req.attempts.length; rw [q]; rfl) (i := 2)
      (by change _ ∈ u.req.O; rw [q]; exact mem_univ _) m z.1 z.2 (gap (y₀.1 + y₁.1)) D
    simpa only [total, Option.map_some, Within, Option.some.injEq, exists_eq_right', gap_add] using this
  · refine fun _ _ _ => mean_le _ fun r _ => ?_
    have : total r₀ r₁ (.sent r.1.1) = none := by
      unfold total; split
      exacts [absurd ⟨_, _, rfl, rfl⟩ b, rfl]
    dsimp only
    rw [this, ind_neg (by simp [Within])]; exact zero_le

variable (x) (W : World)
theorem upToLast_calls : (x.upToLast W).Calls x.moves 0 := by
  simp [upToLast, prepare, asks, call, bind, Prog.bind, pure, Prog.Calls, moves]
/-- The program with the simulator, under each way to answer the calls that are left. -/
theorem twin_front (up : (y : W.Q) → Prog Q R (W.R y)) (l : 2 ≤ G.most) (C : Finset G.H)
    (ask : Protocol.Ask 3 ρ → Prog Q R (Protocol.Answer ρ)) (D : Finset (Rows σ)) :
    AtMost (fun r => ind (Within D r.1)) (#D / Fintype.card (Rows σ))
      ((x.twin W).serve (front up oracle hash pk (simulator C pk.1.2 pk.2 ask)) (Mem.start G ρ, Log.start G)) := by
  rw [twin, serve_seq]
  refine .bind (leaves_unmarked (I := fun s => x.Early s.1) (Early.front _ _ _ _ _) (x.upToLast_calls W) nofun) fun r hr => ?_
  rw [asks, serve_seq, serve_call]
  exact AtMost.map (f := fun z : G.Answer ρ × G.Mem ρ × G.Log => ((total r.1.2.1 r.1.2.2 z.1).map gap, z.2))
    (last_spreads up oracle hash pk l C ask hr r.1.1 r.2.2 r.1.2.1 r.1.2.2 D)
/-- **The ideal side.** In each world, for each key and each corrupt set, the program with the simulator over the ideal engine gives a
result in `D` with at most the chance of a uniform value. -/
theorem twin_ideal (l : 2 ≤ G.most) (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair) (D : Finset (Rows σ)) :
    mean (W.env.law (onValues ρ W C cap a s (G.simulated ρ W C (a, image a.2 s) (x.twin W)))) (fun y => ind (Within D y.1)) ≤
      #D / Fintype.card (Rows σ) := by
  have one : AtMost (fun y => ind (Within D y)) (#D / Fintype.card (Rows σ)) (G.through ρ W C (a, image a.2 s) (x.twin W)) := by
    unfold through; exact .map (x.twin_front _ _ _ W _ l C _ D)
  have two : AtMost (fun y => ind (Within D y)) (#D / Fintype.card (Rows σ)) (G.simulated ρ W C (a, image a.2 s) (x.twin W)) := by
    unfold simulated aside; exact .map (one.serve _ _)
  refine AtMost.law ?_ _
  unfold onValues; exact .map (two.serve _ _)
end Choices
end ExactSeeds.Shares.Witness
