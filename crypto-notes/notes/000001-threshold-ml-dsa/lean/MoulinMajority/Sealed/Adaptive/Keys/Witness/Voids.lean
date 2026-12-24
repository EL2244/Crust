import MoulinMajority.Sealed.Adaptive.Keys.Witness.Forks
import MoulinMajority.Sealed.Adaptive.Keys.WitnessVoids
/-! # Five steps at each member void the budget, and a small committee excuses -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (markAt)
open MoulinMajority.Sealed.Keys.Seen (wishes inner)
variable {G : Setup} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K : Party G × Party G → Dig} {h x : Party G → Dig}

theorem void_no_fall (hG : Ready G) (hW : Undoes W dec) (ok : Unfailing W o h x) :
    ∃ z, ((), z) ∈ outcomes o (repeating W dec) (opening W K h x) ∧ fallen z.log = ∅ ∧ ¬ Budget z.log := by
  obtain ⟨g, mg⟩ := hG.2.1
  obtain ⟨z₁, r₁, t₁, c₁, h₁, s₁⟩ := start_born (o := o) (W := W) (K := K) (h := h) (x := x) (M := Only o W K h x) (rid := ridAt o W K h x) hG tidy_opening
    (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩) fun _ => rfl
  obtain ⟨K', hK⟩ := true_keys (K := K) ok
  obtain ⟨y, z₂, r₂, -, t₂, c₂, h₂, now⟩ := greet_born (dec := dec) (K₁ := K) (K' := fun _ => K') t₁ h₁ s₁ (trueCts o W K h x) hK
  let all := everyone (born G)
  have mem {k} : k ∈ all ↔ k ∈ G.members 0 := by rw [show all = _ from everyone_born]
  obtain ⟨z₃, r₃, w₃⟩ := runs_toEach (o := o) (s := all) (x := fun _ => .copy 0 1) (y := fun _ => {})
    (d := fun k => ((z₂.held k).1, { (z₂.held k).2 with procs := update (z₂.held k).2.procs 1 ((z₂.held k).2.procs 0) })) t₂.taken (fun k _ => copy_at ((h₂ k).2.2 1 one_pos)) fun _ _ => rfl
  have t₃ := t₂.went w₃ le_rfl (fun _ _ => nofun) fun k _ => ⟨t₂.armed k, [], (List.append_nil _).symm, rfl⟩
  have s₃ (k) : (z₃.held k).1 = laterStores o W K h x k ∧ (z₃.held k).2.procs 0 = (z₂.held k).2.procs 0 := by
    rw [w₃.held]; split_ifs
    exacts [⟨(h₂ k).1, update_of_ne zero_ne_one ((z₂.held k).2.procs 0) (z₂.held k).2.procs⟩, ⟨(h₂ k).1, rfl⟩]
  obtain ⟨th, r, w, z₄, a, -, r₄, r₅, w₄, -, fin⟩ := third_run (q := 0) hG hW now t₃.taken t₃.armed subset_rfl (fun k _ => (s₃ k).2) (K' := fun _ => K')
    (fun k c => (s₃ k).1 ▸ hK k (mem.1 c)) fun _ v => v
  have t₄ := t₃.third ⟨rfl, rfl⟩ w₄ fun k c => ⟨(fin k c).2.1, (fin k c).2.2.1⟩
  have s₄ (k) (c : k ∈ all) : (z₄.held k).1 = laterStores o W K h x k ∧ (z₄.held k).2.procs 1 = (z₂.held k).2.procs 0 := by
    rw [w₄.held, if_pos c]
    refine ⟨(s₃ k).1, (update_of_ne (β := fun _ : ℕ => Option (Seat G)) one_ne_zero (some (a k).up) (z₃.held k).2.procs).trans ?_⟩
    rw [w₃.held, if_pos c]; exact update_self 1 _ (z₂.held k).2.procs
  obtain ⟨th', r', w', z₅, a', -, r₆, r₇, w₅, off, fin'⟩ := third_run (q := 1) hG hW now t₄.taken t₄.armed subset_rfl (fun k c => (s₄ k c).2)
    (K' := fun _ => K') (fun k c => (s₄ k c).1 ▸ hK k (mem.1 c)) fun _ v => v
  have c₃ (k) : ¬ z₃.w.log.Corrupt k := fun u => nomatch (((c₁.trans (c₂.trans w₃.calmly)).2 k).1.1 u)
  have c₄ (k) : ¬ z₄.w.log.Corrupt k := (w₄.corrupt k).not.2 (c₃ k)
  have clean (k) : ¬ z₅.w.log.Corrupt k := (w₅.corrupt k).not.2 (c₄ k)
  have add {y : MoulinMajority.Sealed.Keys.Said (Old G)} (e : y.mark = some (born₀ G, ridAt o W K h x, 1)) : adds y.up (ridAt o W K h x) = [1] := by
    simp [adds, MoulinMajority.Sealed.Keys.Said.up, e]
  have run : ran o (repeating W dec) (opening W K h x) = ((), z₅.w) := ran_of_runs ((runs_then o r₁).trans ((runs_then o r₂).trans ((runs_then o r₃).trans
    ((runs_then o ((runs_then o r₄).trans ((runs_then o r₅).trans rfl))).trans ((runs_then o r₆).trans
      ((runs_then o r₇).trans rfl)))))) w₅.taken clean
  refine ⟨z₅.w, mem_of_ran o run, fallen_none clean, fun b => ?_⟩
  have ran' : Ran z₅.w.log (born G) (ridAt o W K h x) := ⟨g, _, _, _, 1, _, (w₅.events _).2 (.inl ((w₄.events _).2 (.inr ⟨g, mem.2 mg, c₃ g, rfl⟩))), by
      simp only [MoulinMajority.Sealed.Keys.Said.up, (fin g (mem.2 mg)).2.1]; rfl⟩
  obtain ⟨k, mk, -, nd⟩ := b.2 _ _ ran'
  have c : k ∈ all := mk
  rw [w₅.ages, if_pos ⟨c, c₄ k⟩, add (fin' k c).2.1, w₄.ages, if_pos ⟨c, c₃ k⟩, add (fin k c).2.1] at nd
  simp at nd

/-- A budget that has failed stays failed, whatever comes after: so no goal counts, under any key. -/
theorem stays_void (w : Log (layered W)) (e : Event (layered W)) (b : Budget (w.add e)) : Budget w := by
  have cor {j} (u : w.Corrupt j) : (w.add e).Corrupt j := List.mem_cons_of_mem _ u
  refine ⟨fun ρ => le_trans (card_le_card fun j m => ?_) (b.1 ρ), fun t rid ⟨i, run, x, y, n, notes, m, q⟩ => ?_⟩
  · simp only [mem_inter, mem_filter, mem_univ, true_and] at m ⊢
    exact ⟨m.1, cor m.2⟩
  · obtain ⟨g, mg, up, nd⟩ := b.2 t rid ⟨i, run, x, y, n, notes, List.mem_cons_of_mem _ m, q⟩
    refine ⟨g, mg, fun u => up (cor u), nd.sublist ?_⟩
    unfold ages Log.add
    exact (List.sublist_cons_self _ _).filterMap _

open Common.Hop in
/-- The network takes at most five steps at each member of committee 0, and none elsewhere. -/
theorem five_steps : Common.Sends Threshold.Move.isOracle (fun _ : Unit => repeating W dec) (5 * #(everyone (born G))) := fun _ => by
  have q : ∀ y, (fun x : Threshold.Move (layered W) => !x.isOracle) (.oracle y) = false := fun _ => rfl
  have one (y : Party G → Order G) : Law.Calls (fun x : Threshold.Move (layered W) => !x.isOracle) (toEach W (everyone (born G)) y) #(everyone (born G)) := by
    have := calls_sum (c := fun x : Threshold.Move (layered W) => !x.isOracle) (f := fun i => if i ∈ everyone (born G) then tell W i 0 (.inr (y i)) else pure {})
      (k := fun i => if i ∈ everyone (born G) then 1 else 0) fun i => by
        split_ifs
        exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    have e : (∑ i, if i ∈ everyone (born G) then 1 else 0) = #(everyone (born G)) := by simp
    rw [e] at this; exact this
  refine Law.calls_mono (calls_add (one _) fun _ => calls_add (n := #(everyone (born G))) (Law.calls_mono (calls_add (calls_none fun _ => calls_look q _) fun _ => calls_add (calls_look q _) fun _ =>
    calls_add (calls_look q _) fun _ => calls_add (m := 0) (one _) fun _ => trivial) (by omega)) fun _ => calls_add (one _) fun _ =>
    calls_add (n := #(everyone (born G))) (Law.calls_mono (calls_add (calls_reply q ..) fun _ => calls_add (m := 0) (one _) fun _ => trivial) (by omega)) fun _ =>
    calls_add (calls_reply q ..) fun _ => calls_add (m := 0) (one _) fun _ => trivial) (by omega)

theorem spoils : Spoils := ⟨fun _ hG _ _ => ⟨everyone_born (G := _) ▸ five_steps, fun _ _ _ _ hW ok => void_no_fall hG hW ok⟩, fun _ _ => stays_void⟩

theorem uneven_large : #(uneven.members 0) = 125 := by unfold Setup.members uneven; decide +kernel
theorem uneven_small : #(uneven.members 1) = 3 := by unfold Setup.members uneven; decide +kernel
theorem uneven_fit : uneven.Fit := by
  refine ⟨by unfold uneven; decide +kernel, fun ρ => ⟨?_, by
    have : @Setup.corrupt (Bad.of (G := uneven) ∅) uneven = ∅ := by
      ext j; simp only [Setup.corrupt, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨_, m, -⟩; exact notMem_empty _ m
    rw [this]; simp, ?_⟩⟩
  · intro a ha b hb lt
    have ha' : uneven.committee a = ρ := by simpa [Setup.members] using ha
    have hb' : uneven.committee b = ρ := by simpa [Setup.members] using hb
    have lt' : a.val < b.val := lt
    have e := ha'.trans hb'.symm
    simp only [uneven] at e ⊢
    split_ifs at e ⊢ <;> omega
  · by_cases h0 : ρ = 0
    · subst h0; exact .inr ⟨by decide, by rw [uneven_large]; decide, rfl⟩
    by_cases h1 : ρ = 1
    · subst h1; exact .inr ⟨by decide, by rw [uneven_small]; decide, rfl⟩
    refine .inl (eq_empty_of_forall_notMem fun j m => ?_)
    have : uneven.committee j = ρ := by simpa [Setup.members] using m
    simp only [uneven] at this
    split_ifs at this <;> omega
theorem weakest : Weakest := by
  refine ⟨⟨⟨⟨uneven_fit, card_pos.1 (by rw [uneven_large]; decide), by decide⟩, card_pos.1 (by rw [uneven_small]; decide), by decide⟩, uneven_large, uneven_small, rfl,
    fun W w key key' msg ts st no c i _ fell ap => ⟨key', uneven.members 1, ts, st, no, by rw [c], by rw [c, uneven_small]; decide, fun j m u => ap j (mem_erase.2 ⟨fun e => u (e ▸ fell), m⟩)⟩⟩, fun S key ρ => ?_⟩
  rintro ⟨sub, ⟨j, mj⟩, -, ne, -, k, mk⟩
  have a : (0 : ℕ) = key.committee := (mem_filter.1 (sub mj)).2
  have b : (0 : ℕ) = ρ := (mem_filter.1 mk).2
  exact ne (b.symm.trans a)
end MoulinMajority.Adaptive.Sealed.Keys.Witness
