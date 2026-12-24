import Block.Proof.Tossed.Facts
import Common.Tools.Law
/-! # A step of a toss, with and without the trusted coin -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false
variable [kit : Kit] (Q : Caps) (C : Finset ℕ)

variable {Q C} {st : ℕ → ℕ → Stage} {K : Ledger × Coins} {z : Tosses.State (plan C)} {b : Prep} {i : ℕ}
variable (Q C st K z b i) in
/-- The two runs of a step agree, and the facts last. -/
def Runs (p : Prog (TCall C) (TAns C) (Option (Piece × Piece ⊕ Piece) × (ℕ → Stage))) : Prop :=
  (lawWith (trusting Q C i) p ((K, z), b)).map (fun r => (r.1, r.2.1)) = lawWith (plain Q C i) p (K, z) ∧
    ∀ r ∈ (lawWith (trusting Q C i) p ((K, z), b)).support, r.2.2 = { b with coins := r.2.2.coins } ∧
      Facts C (update st i r.1.2) r.2.1.1 r.2.1.2 b.joined r.2.2.coins
theorem Runs.ret {o x} (F : Facts C (update st i x) K z b.joined b.coins) : Runs Q C st K z b i (pure (o, x)) :=
  ⟨PMF.pure_map .., fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, F⟩⟩
theorem Runs.quiet (F : Facts C st K z b.joined b.coins) : Runs Q C st K z b i (pure (none, st i)) := .ret (by rwa [update_eq_self])
theorem Runs.keep {y k} (h : Runs Q C st (keep Q C i y K).2 z b i (k (keep Q C i y K).1)) : Runs Q C st K z b i (.ask (.inr y) k) := by
  unfold Runs at h ⊢
  simpa only [lawWith, trusting, plain, PMF.pure_bind] using h
theorem Runs.host {x k} (e : trusting Q C i (.inl x) ((K, z), b) = (Tosses.host false x z).map fun r => (r.1, (K, r.2), b))
    (h : ∀ r ∈ (Tosses.host false x z).support, Runs Q C st K r.2 b i (k r.1)) : Runs Q C st K z b i (.ask (.inl x) k) := by
  unfold Runs
  simp only [lawWith, e, plain, PMF.bind_map, PMF.map_bind, comp_def]
  refine ⟨bind_congr_support _ fun r hr => (h r hr).1, fun r hr => ?_⟩
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact (h y hy).2 r hr
omit kit in
theorem late_iff [Kit] {sid S} (mem : i ∈ S ∧ #S ≤ 128) : i ∈ (plan C).late (sid, S) ↔ i = lead C S := by
  simp [mem.1, mem.2]

theorem runs (F : Facts C st K z b.joined b.coins) (hi : i ∉ C) (t : Toss) : Runs Q C st K z b i (toss C i t (st i)) := by
  cases t with
  | commit sid S =>
    simp only [toss]
    split
    · rename_i h
      split_ifs with mem
      swap; · exact .quiet F
      refine .keep ?_
      by_cases ok : ∀ T ∈ K.1.bound sid, T = S
      · simp only [keep, if_pos ok, if_true]
        refine .host rfl fun r hr => .ret ?_
        obtain ⟨d, other, o, new, iff⟩ := commit_new (F.fresh i sid S (.inr h)) hr
        exact F.commit h mem ok d other ⟨o, new, iff.trans (late_iff mem)⟩
      · simp only [keep, if_neg ok, if_false]; exact .quiet F
    · exact .quiet F
  | reveal sid k =>
    simp only [toss]
    split
    swap; · exact .quiet F
    rename_i S c h
    split_ifs with own
    swap; · exact .quiet F
    obtain ⟨bd, mem, few, o, vw, iff⟩ := F.vowed i sid S c h
    refine .keep ?_
    by_cases ld : i = lead C S
    · by_cases room : K.1.opened < Q.blocks
      swap; · simp only [keep, ne_eq, ld, not_true, if_false, if_neg room]; exact ld ▸ .quiet F
      obtain rfl := iff.2 ld
      have none : b.coins.lookup sid = none := F.undrawn (ld ▸ h)
      have may : b.Tosses Q sid := ⟨F.joined i sid (by rw [h]; nofun), none, F.count.trans_lt room⟩
      have e : keep Q C i (.opens S) K = (True, { K.1 with opened := K.1.opened + 1 }, K.2) := by
        simp only [keep, if_neg (not_not.2 ld), if_pos room]
      rw [e, if_pos trivial]
      unfold Runs
      simp only [lawWith, trusting, plain, vw, drawn, if_pos may, reveal_late vw, PMF.bind_map, PMF.map_bind, PMF.bind_bind, comp_def,
        PMF.pure_bind, Prog.pure_eq, PMF.pure_map]
      refine ⟨trivial, fun r hr => ?_⟩
      obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      obtain ⟨other, done, w, now⟩ := opening_facts hy (fun j hj => (mem_filter.1 hj).2.trans ld.symm) own
      refine ⟨rfl, F.past (x := .opened S k) trivial (by rw [h]; nofun) rfl (fun j x T n => other _ fun e => n (by cases e; exact ⟨rfl, rfl⟩))
        (fun x T n => done _ fun e => n (by cases e; exact ⟨ld.symm, rfl⟩)) (fun _ _ => lookup_keeps _)
        (fun x u e => (lookup_cases e).imp_right fun q => ⟨q.1, S, bd, ld.symm⟩)
        (fun T k' e => by cases e; exact ⟨bd, mem, fun _ => ⟨v, w, now, lookup_new none⟩⟩) ?_ (fun x j u e => ?_)
        fun x u e => lookup_keeps _ (F.added x u e)⟩
      · show (b.coins ++ [(sid, v)]).length ≤ K.1.opened + 1
        rw [List.length_append]; exact Nat.add_le_add_right F.count 1
      · exact (F.entered x j u e).imp fun T q => ⟨q.1, fun a => lookup_keeps _ (q.2 a)⟩
    · obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.1 (mt iff.1 ld)
      have e : keep Q C i (.opens S) K = (True, K) := by simp only [keep, if_pos ld]
      rw [e, if_pos trivial]
      refine .host (by simp only [trusting, vw]) fun y hy => .ret ?_
      rw [reveal_again vw] at hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      exact F.past (x := .opened S k) trivial (by rw [h]; nofun) rfl (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => id) (fun _ _ => .inl)
        (fun T k' e => by cases e; exact ⟨bd, mem, fun q => absurd q ld⟩) F.count F.entered F.added
  | read sid r =>
    simp only [toss]
    split
    swap; · exact .quiet F
    rename_i S k h
    obtain ⟨bd, mem, now⟩ := F.opened i sid S k h
    refine .host rfl fun y hy => ?_
    obtain ⟨e1, e2, val⟩ := read_facts hy
    have F' := F.same ⟨e1, e2⟩
    obtain ⟨_ | v, z'⟩ := y
    · exact .quiet F'
    refine .keep (.ret ?_)
    have ent x j u (e : update K.1.entered sid (update (K.1.entered sid) i (some v.1)) x j = some u) :
        ∃ T, K.1.bound x = some T ∧ (j = lead C T → b.coins.lookup x = some u) := by
      by_cases q : x = sid
      · subst q
        rw [update_self] at e
        by_cases q' : j = i
        · subst q'
          rw [update_self] at e; cases e
          refine ⟨S, bd, fun ld => ?_⟩
          obtain ⟨w, u, d, m⟩ := now ld
          rw [val _ _ d rfl]; exact m
        · exact F.entered _ j u ((update_of_ne q' ..).symm.trans e)
      · rw [update_of_ne q] at e; exact F.entered x j u e
    refine F'.past (x := .ended) trivial (by rw [h]; nofun) rfl (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => id) (fun _ _ => .inl) nofun
      F.count ent fun x u e => ?_
    simp only [keep] at e
    split_ifs at e with c
    · rcases lookup_cases e with e | ⟨rfl, rfl⟩
      · exact F.added x u e
      · obtain ⟨T, a, m⟩ := ent _ _ _ (c.2 _ (lead_mem mem hi).1 (lead_mem mem hi).2)
        cases a.symm.trans bd; exact m rfl
    · exact F.added x u e
end Block.Tossed
