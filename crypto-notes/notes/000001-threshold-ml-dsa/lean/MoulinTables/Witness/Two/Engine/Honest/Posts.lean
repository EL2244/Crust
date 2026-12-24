import MoulinCores.Witness.Engine.Runs.Post

/-! # One batch of a plan on the messages of the engine, with its results written out -/
noncomputable section
namespace MoulinCores.Run.Post
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View} {a : G.Replies} {o : G.H → G.Sent}
  {hash : (z : G.Hash) → Hash.Ans G z} {α : Type} {n : ℕ} {y : G.Entry}
variable {h : (c : G.Call) → G.Real → PMF (Call.Ans G c × G.Real)} {s₀ s : G.Real}
variable (clean : G.corrupt = ∅) (tb : s₀.table p.prog = hid.mix p.known) (ent : ∀ rid a j k, entryAt p hid rid a j k = y)
variable (ac : Acts X hash h y) (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) {rid : G.Dg}
  (no : ∀ a, ¬ p.Refused ((hid.mix p.known).src rid) a) (off : ∀ r g e, ¬ Hits p.prog r (p.prog.coins r (hash (.chain r g e)).2))
  {Z : ℕ → G.Dg → G.Replies → Prop}
  (keep : ∀ v a o (z : G.H → ℕ → G.K.Λ) e, v.rid = rid → (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) →
    Z v.len v.now a → Z (v.len + 1) (hash (.chain (v.len + 1) v.now e)).1 (more p v a o))
include clean tb ent ac ok hP fits no off keep
/-- `posts`, with the results written out. -/
theorem postsWritten (tight : ∀ x, p.prog.target x = none) {mac : G.H → G.H → G.Mac} (z₀ : Z 0 rid 0)
    (hm : ∀ j ∈ p.prog.targets, ∀ w ∈ p.prog.targets, w ≠ j → mac j w = (s₀.table p.prog).join rid j w)
    (hj : ∀ j ∈ p.prog.targets, s₀.runs j n = .joining (p.live ν j ⟨rid, []⟩)) :
    ∀ r ∈ (lawWith h (post p.prog p.gather p.write n y rid mac) s₀).support, Same s₀ r.2 ∧ Z p.prog.last r.1.1 r.1.2 ∧
      ∃ out : G.H → G.Result, p.Passed ((hid.mix p.known).src rid) rid r.1.2 (fun j => some (out j)) ∧
        (∀ j ∈ p.prog.targets, r.2.runs j n = .passed rid (out j)) ∧
        ∃ v : G.View, v.rid = rid ∧ ∀ j, out j = Live.result (p.live ν j v) (hid.mix p.known) j := by
  intro r hr
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₁, rd⟩ := sends (v := ⟨rid, []⟩) (a := 0) clean tb ent _ (fun j l => l = .joining (p.live ν j ⟨rid, []⟩))
    (fun w hw s hs hu r hr => by
      rw [lawWith_call, (ac s).2.1] at hr
      simp only [engine, hu] at hr
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        rw [hm j (mem_of_mem_erase hj) w hw (ne_of_mem_erase hj).symm, tb, ← hs.table tb]; rfl)] at hr
      obtain ⟨x, hx, hr⟩ := mem_fixed_seq hr
      exact ⟨0, _, x, hx, (PMF.mem_support_pure_iff ..).1 hr⟩) ⟨rfl, rfl, rfl, rfl⟩ hj r₁ h₁
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g₂, v, e, ep, now, al, hz, rd₂⟩ := rounds_support (v := ⟨rid, []⟩) clean tb ent ac ok hP fits no off keep _ (zero_add _) rfl
    (along_first hP.shape _) z₀ g₁ rd r₂ h₂
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have got (w) : gotOf p r₂.1.2.1 w = fun _ => none := funext fun x => if_neg (by simp [tight])
  obtain ⟨g₃, b₃⟩ := all_support (n := n) _ (fun w l => ∃ u, l = .live { p.live ν w v with sent := u })
    (fun w _ l => l = .passed v.rid (Live.result (p.live ν w v) (hid.mix p.known) w)) (fun w hw s hs ⟨u, hu⟩ r hr => by
      have zero := along_verdict (ν := ν) (o := r₂.1.2.2) ok hP fits al e
        (fun l => by_contra fun c => no _ (.inr ⟨ep ▸ follows_depth hP.shape al e, l, ep ▸ c⟩)) hw fun j => by
          have := (rd₂ j).1
          unfold Said at this
          rw [if_neg (show ¬ v.len < p.prog.last by omega)] at this
          split_ifs at this with ht
          · rw [this]; simp only [Sent.toward, hw, true_and]
          · rw [this, if_neg fun c => ht (hP.shape.preparers.1 c.1)]; rfl
      rw [tab_all clean, ← hs.table tb] at zero
      rw [lawWith_call, (ac s).2.2.2] at hr
      simp only [engine, hu] at hr
      rw [if_pos ⟨e, fun x c => (nomatch (tight x).symm.trans c), fun c _ => zero c⟩] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      refine ⟨hs, ?_, fun l ne => put_ne _ ne ..⟩
      rw [← hs.table tb]
      exact put_self ..) g₂ (fun w hw => ((rd₂ w).2 hw).imp fun _ c => c.1) r₃ h₃
  refine ⟨g₃, e ▸ now ▸ hz, fun j => Live.result (p.live ν j v) (hid.mix p.known) j, ?_, fun j hj => ep ▸ (b₃ j).1 hj, v, ep, fun _ => rfl⟩
  exact ep ▸ along_passed (ν := ν) ok hP.shape fits al e fun j _ => by rw [got]; rfl

end MoulinCores.Run.Post
