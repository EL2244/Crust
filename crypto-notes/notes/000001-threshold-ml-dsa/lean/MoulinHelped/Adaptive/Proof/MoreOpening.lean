import MoulinHelped.Adaptive.Proof.MoreEntry
import MoulinHelped.Adaptive.Static.Proof.Redraw.Shape
import MoulinHelped.Adaptive.Static.Proof.Redraw.SwapBase
/-! # The calls at a first commit on both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {dep mac : Party G → Vals}
variable {a a' : PrepRun G} {κ : PrepResult G} {k : ℕ} {y : Moved G} {i h h' : Party G} {d : Transcript G} {t : Task G}
  {X : Scene G} {c c' : Coins G} {L R : Party G → PartyState G} {D' : Finset (Party G)} {w' : World G}

theorem both_congr {α : Type} {x x' : ℕ → α} (e : ∀ n < 2816, x n = x' n) : both x = both x' :=
  Prod.ext (funext fun n => e n (by have := n.2; omega)) (funext fun n => e _ (by have := n.2; omega))
theorem after_congr {α : Type} {x x' : ℕ → α} {m : ℕ} (e : ∀ n < 2816, x (m + n) = x' (m + n)) : both (after m x) = both (after m x') := both_congr e
/-- What the calls at a first commit read. -/
theorem opening_congr (tr : a'.transcript = a.transcript) (len : w'.committed.length = w.committed.length)
    (hh : @Task.IsLeader (Bad.of D) G a.transcript.task h) (hh' : @Task.IsLeader (Bad.of D') G a.transcript.task h') (u : c'.u = c.u) (r : c'.R = c.R)
    (tot : a.transcript.task.receivers = ∅ → @World.secrets (Bad.of D') G w' a' κ = @World.secrets (Bad.of D) G w a κ)
    (told : a.transcript.task.receivers = ∅ → ∀ τ, (κ.revealed τ).isSome → τ < a.transcript.task.attempts)
    (live : ∀ τ < a.transcript.task.attempts, let t := a.transcript.task; let e := candidateOf t (a.transcript.reply 3) τ
      let o := @World.holds (Bad.of D) G w a.transcript h; let o' := @World.holds (Bad.of D') G w' a.transcript h'
      (∀ n < 2816, t.plan.additiveShare t h' o' (2816 * e + n) = t.plan.additiveShare t h o (2816 * e + n)) ∧ o'.dither e = o.dither e ∧
        @World.otherDithers (Bad.of D') G w' a.transcript h' e = @World.otherDithers (Bad.of D) G w a.transcript h e) :
    @Sim.opening G (Bad.of D') w' a' κ k c' = @Sim.opening G (Bad.of D) w a κ k c := by
  unfold Task.IsLeader at hh hh'
  unfold Sim.opening
  generalize @World.secrets (Bad.of D') G w' a' κ = x' at tot ⊢
  generalize @World.secrets (Bad.of D) G w a κ = x at tot ⊢
  rw [tr, u, r, len]
  dsimp only
  rw [hh, hh']
  generalize a.transcript = d at *
  obtain ⟨ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩, past⟩ := d
  · rw [tot rfl]
  · rw [tot rfl]
    simp only [World.holds] at told live
    dsimp only
    refine congrArg₂ Prog.bind (congrArg (each _) (funext fun b => congrArg (fun a => (·.isSome) <$> under key.keyNo (.use (.block _ a)))
      (funext fun i => ?_))) (funext fun _ => congrArg (fun a : OutputShares => (pure ⟨k, _, a - x, a - x, a, 0⟩ : OverIdeal (Moved G))) (funext fun o => ?_))
    · have lt : 4 * b.val + i.val < K.attempts := by have := b.2; have := i.2; omega
      obtain ⟨l₁, -, l₃⟩ := live _ lt
      rw [l₃, both_congr fun n hn => by rw [l₁ n hn]]
    · cases o with
      | nonce τ =>
        dsimp only
        refine if_ctx_congr Iff.rfl (fun hτ => ?_) fun _ => rfl
        obtain ⟨l₁, l₂, l₃⟩ := live τ (told rfl τ hτ)
        simp only [Plan.roundedShare, rounded, l₂, l₃]
        rw [after_congr l₁]
      | _ => rfl
  · rfl

theorem holds_form (s : F ⊆ D) (cm) : @World.holds (Bad.of D) G (World.frozen { w with committed := cm } F D) d = @World.holds (Bad.of F) G w d :=
  frozen_holds (w := { w with committed := cm }) s
theorem others_form (s : F ⊆ D) (cm) (e : ℕ) : @World.otherDithers (Bad.of D) G (World.frozen { w with committed := cm } F D) d h e =
    ∑ i ∈ (Patch.firsts d D).toFinset.erase h, (@World.holds (Bad.of F) G w d i).dither e := by
  rw [← holds_form s cm]
  unfold World.otherDithers Task.leastHonest
  rw [corrupt_of]
  refine sum_congr rfl fun i _ => ?_
  unfold World.holds
  cases World.peerRun _ d i <;> rfl
theorem secrets_form (s : F ⊆ D) (cm) (old : a.transcript.task.receivers = ∅) : @World.secrets (Bad.of D) G (World.frozen { w with committed := cm } F D) a κ =
    @secretOf (Bad.of D) G a.transcript.task.holders a.transcript.task.f fun i =>
      if (w.peerRun a.transcript i).isSome then κ.out i (@World.holds (Bad.of F) G w a.transcript i) else 0 := by
  funext x
  simp only [World.secrets, old, ne_eq, not_true, and_false, if_false]
  congr 1; funext i
  rw [← holds_form s cm]
  unfold World.holds
  rw [frozen_mate]
  change (Option.map _ (w.peerRun a.transcript i)).elim _ _ = if _ then κ.out i ((Option.map _ (w.peerRun a.transcript i)).elim _ _) else _
  cases w.peerRun a.transcript i <;> rfl
theorem scene_live [Bad] (ok : G.Ok) (h : X.Ended ∨ X.Packed) (old : X.d.task.receivers = ∅) : (∀ τ, (X.κ.revealed τ).isSome → τ < X.d.task.attempts) ∧
    ∀ τ < X.d.task.attempts, Patch.Live X.d (candidateOf X.d.task (X.d.reply 3) τ) := by
  have live (h3 : #(X.d.reply 3).audited = X.d.task.audits ∧ (X.d.reply 3).audited ⊆ range X.d.task.candidates) (τ) (hτ : τ < X.d.task.attempts) :
      Patch.Live X.d (candidateOf X.d.task (X.d.reply 3) τ) := by
    have len := lives_length h3
    exact mem_lives.1 (by rw [live_eq, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  rcases h with h | h
  · obtain ⟨y, ran⟩ := shapes G X ok h old
    refine ⟨fun τ hτ => (ran.nx τ (ran.told ▸ hτ)).1, live ?_⟩
    have := ran.audited
    rwa [Task.candidates, Task.audits, if_pos h.fits.plain, ← two_mul]
  · refine ⟨fun τ hτ => ?_, live (by simpa [Packed.Test] using h.goes 3 (by omega))⟩
    rw [h.out] at hτ
    by_contra e
    simp [Packed.ended, Packed.outs, Packed.coinOf, e] at hτ
theorem firsts_head (hh : (d.task.holders \ D).min = h) : ∃ l, Patch.firsts d D = h :: l := by
  have m := mem_of_min hh
  rcases e : (d.task.holders \ D).sort (· ≤ ·) with _ | ⟨x, l⟩
  · exact absurd ((mem_sort (· ≤ ·)).2 m) (by simp [e])
  · have hx : x ∈ d.task.holders \ D := (mem_sort (· ≤ ·)).1 (e ▸ List.mem_cons_self)
    have le : x ≤ h := by
      have p := pairwise_sort (d.task.holders \ D) (· ≤ ·)
      rw [e, List.pairwise_cons] at p
      rcases List.mem_cons.1 (e ▸ (mem_sort (· ≤ ·)).2 m) with r | r
      exacts [r.ge, p.1 h r]
    exact ⟨_, by rw [Patch.firsts, e, List.take_succ_cons, le_antisymm le (min_le_of_eq hx hh)]⟩
theorem source_lead (hh : (d.task.holders \ insert j P).min = h) (hh' : (d.task.holders \ P).min = h') : Patch.source P j d h = h' := by
  obtain ⟨l, e⟩ := firsts_head hh
  obtain ⟨l', e'⟩ := firsts_head hh'
  have ne : h ≠ j := fun x => (mem_sdiff.1 (mem_of_min hh)).2 (x ▸ mem_insert_self _ _)
  rw [Patch.source_eq]
  split_ifs with a1 a2
  · simp [e, e']
  · exact absurd (e ▸ List.mem_cons_self) a2
  · have : (d.task.holders \ P).min ≠ j := fun x => a1 (WithTop.coe_inj.1 (hh'.symm.trans x) ▸ e' ▸ List.mem_cons_self)
    exact WithTop.coe_inj.1 ((min_stays hh this).symm.trans hh')
theorem source_firsts (H : Patch.Due P j X) : (Patch.firsts X.d (insert j P)).toFinset.image (Patch.source P j X.d) = (Patch.firsts X.d P).toFinset := by
  have c₁ := List.toFinset_card_of_nodup (Patch.firsts_nodup X.d (insert j P))
  have c₂ := List.toFinset_card_of_nodup (Patch.firsts_nodup X.d P)
  rw [(Patch.firsts_facts H.okE H.ok H.plan.2).1] at c₁
  rw [(Patch.firsts_facts H.okD H.ok H.plan.2).1] at c₂
  by_cases hj : j ∈ Patch.firsts X.d P
  · refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [card_image_of_injective _ (Patch.source_bij H).1, c₁, c₂])
    obtain ⟨i, hi', rfl⟩ := mem_image.1 hi
    replace hi := List.mem_toFinset.1 hi'
    have ne : i ≠ j := fun x => (mem_sdiff.1 (Patch.mem_firsts'.1 hi).1).2 (x ▸ mem_insert_self _ _)
    obtain ⟨lt, q⟩ := Patch.firsts_at H hi
    rw [Patch.source_eq, if_neg (not_not.2 hj), if_neg ne, if_pos hi, q]
    exact List.mem_toFinset.2 (List.getElem_mem lt)
  · have : Patch.source P j X.d = id := funext fun i => by rw [Patch.source_eq, if_pos hj]; rfl
    rw [this, image_id]
    exact (eq_of_subset_of_card_le (fun i hi => List.mem_toFinset.2 (Patch.firsts_step (List.mem_toFinset.1 hi)
      fun x : i = j => hj (x ▸ List.mem_toFinset.1 hi))) (by rw [c₁, c₂])).symm

theorem side_out (S : Side P j X y dep mac c c' d κ L R) : ∃ v v' : ℕ → OutputShares, curve d.task.f v' 0 = curve d.task.f v 0 ∧
    ∀ i ∈ d.task.holders \ P, κ.out i (L i) = curve d.task.f v (G.point i) ∧ κ.out i (R i) = curve d.task.f v' (G.point i) := by
  obtain ⟨v, hv⟩ := S.curve
  have deg := ((@zAt_deg (Bad.of P) G S.due.okD d.task.committee).sub (@zAt_deg (Bad.of (insert j P)) G S.due.okE d.task.committee)).map
    (LinearMap.toSpanSingleton Twin OutputShares y.total)
  obtain ⟨v', hv'⟩ := (Deg.of_curve d.task.f v).sub deg
  simp only [Pi.sub_apply, LinearMap.toSpanSingleton_apply] at hv'
  refine ⟨v, v', by rw [← hv', @zAt_zero (Bad.of P), @zAt_zero (Bad.of (insert j P)), sub_self, zero_smul, sub_zero], fun i hi => ⟨hv i hi, ?_⟩⟩
  have hi' : i ∈ d.task.parties \ P := sdiff_subset_sdiff (@Task.holders_subset (Bad.of P) G _) subset_rfl hi
  have out := S.kept.out i (S.task ▸ hi)
  rw [← S.left i hi', ← S.right i hi', S.out, S.task, hv i hi] at out
  rw [← hv', out]
  exact (add_sub_cancel_right _ _).symm
theorem Side.live (S : Side P j X y dep mac c c' d κ L R) (hh : (d.task.holders \ insert j P).min = h) (hh' : (d.task.holders \ P).min = h')
    {τ : ℕ} (hτ : τ < d.task.attempts) : let t := d.task; let e := candidateOf t (d.reply 3) τ
    (∀ n < 2816, t.plan.additiveShare t h' (R h') (2816 * e + n) = t.plan.additiveShare t h (L h) (2816 * e + n)) ∧ (R h').dither e = (L h).dither e ∧
      ∑ i ∈ (Patch.firsts d P).toFinset.erase h', (R i).dither e = ∑ i ∈ (Patch.firsts d (insert j P)).toFinset.erase h, (L i).dither e := by
  obtain ⟨task, third, -, due, kept, -, left, right, -, -⟩ := S
  have fe (E) : Patch.firsts d E = Patch.firsts X.d E := by simp only [Patch.firsts, task]
  rw [fe, fe, ← third]
  rw [← task] at hh hh' hτ left right ⊢
  intro t e
  have live : Patch.Live X.d e := (@scene_live G X (Bad.of P) due.okD due.ended due.plan.2).2 τ hτ
  have lt : e < 64 := by
    have := live.1; have := @tries_le (Bad.of P) G _ due.ok
    simp only [Task.candidates, Task.audits] at *
    split_ifs at * <;> omega
  have sub {i} (hi : i ∈ X.d.task.rounders \ P) : i ∈ X.d.task.parties \ P := sdiff_subset_sdiff (@rounders_old (Bad.of P) G _) subset_rfl hi
  have dith (i) (hi : i ∈ X.d.task.rounders \ P) : (L i).dither e = (R (Patch.source P j X.d i)).dither e := by
    have hi' := (Patch.source_mem due i).2 hi
    rw [left i (sub hi), right _ (sub hi')]
    simp only [Patch.holds, (mem_sdiff.1 hi).1, (mem_sdiff.1 hi').1, (Nat.zero_lt_of_lt hτ).ne', ne_eq, not_false_iff, and_self, if_true]
    rw [nth_eq, nth_eq, dif_pos lt, dif_pos lt, kept.dith, if_pos live]
  have src := source_lead hh hh'
  have hm := (due.lead_mem hh).2.1
  refine ⟨fun n hn => ?_, by rw [dith h hm, src], ?_⟩
  · have := kept.share h hm (2816 * e + n) (by have := live.1; omega)
    simp only [show (2816 * e + n) / 2816 = e by omega, live, if_true, src, due.plan.1] at this
    rw [left h (sub hm), right h' (sub (src ▸ (Patch.source_mem due h).2 hm)), this]
  · rw [← source_firsts due, ← src, ← image_erase (Patch.source_bij due).1, sum_image fun _ _ _ _ x => (Patch.source_bij due).1 x]
    refine sum_congr rfl fun i hi => (dith i ?_).symm
    exact sdiff_subset_sdiff subset_rfl (subset_insert _ _) ((Patch.firsts_facts due.okE due.ok due.plan.2).2 i (List.mem_toFinset.1 (mem_of_mem_erase hi)))
end MoulinHelped.Adaptive.More
