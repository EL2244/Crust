import ExactSeeds.Robust.Proof.Join.RunFront
import ExactSeeds.Robust.Proof.Join.RunWalk
/-! # A party takes a reply, on both sides and once more at the reduction -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Engine (closes speaks takes parties memory)
open Robust.Proof (chalOf)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat} {a : Rho × Mat}
  {s : Pair} {φ : ℕ → ℕ} {i : G.H} {st : (J a.2).State} {m : G.Mem (rule J h)} {x : Robust.State Γ (Held (rule J h))}
  {Q : Type} {R : Q → Type} {o' : (z : G.Hash) → Prog Q R z.Ans}

theorem Post.imp {q q' T y y'} (d : Post H E a s φ i st m x q T y y')
    (k : ∀ b, Replays (hashes J h (.plain H E)) T (q y'.1) b → Replays (hashes J h (.plain H E)) T (q' y'.1) b) :
    Post H E a s φ i st m x q' T y y' := let ⟨d, z, t, r, S⟩ := d; ⟨d, z, t, k _ r, S⟩
/-- The third program repeats a call that both sides have made. -/
theorem Double.follow {T : Tape G} {z : G.Hash} {y : z.Ans} {q q' p p'} {k : G.Answer (rule J h) → z.Ans → _}
    (d : Double (oracle (J := J a.2)) o' (fun T y y' => Went y'.1 ∧ Post H E a s φ i st m x q T y y') (update T z (some y)) p p')
    (e : ∀ w, Went w → q' w = hashes J h (.plain H E) z >>= k w) (e' : ∀ w, k w y = q w) :
    Double oracle o' (fun T y y' => Went y'.1 ∧ Post H E a s φ i st m x q' T y y') (update T z (some y)) p p' :=
  d.mono fun _ _ _ g r => ⟨r.1, r.2.imp fun _ c => e _ r.1 ▸ .call (g _ _ (update_self ..)) (e' _ ▸ c)⟩

variable {cap : ℕ} {hid : G.Streams} {streams : (J a.2).State → G.H → G.Streams} (hR : RulesRenamed) (F : G.Fits) {μ : G.Mem noRule}
  {μ' : G.Mem (rule J h)} {p : Local Γ} {z : Robust.State Γ (Held (rule J h))} {tl t : G.tallies.State} (e : Near i m μ')
  (v : Views H a s φ i (mem (st.party i).books (st.party i).notes) μ μ')
  (r : Ruled H a s φ ((st.party i).books.map (·.req)) i (st.party i).mind x p z) (S : Seats tl t) (T : Tape G) {u u' : G.Sight}
  (k : Sights φ (mem (st.party i).books (st.party i).notes) u u') (w : Walked H a s u) (w' : Walked H a s u')
  (d : Fed φ (mem (st.party i).books (st.party i).notes) (st.store a s streams i) (ideal a s i hid m x) u)
include hR F e v r S k w w' d
theorem twin_takes (n c root) : Double oracle o' (fun T y y' => Went y'.1 ∧ Post H E a s φ i st m x
      (fun y => takes (hashes J h (.plain H E)) (fun z => pure (H z)) (a, image a.2 s) (relay (.plain H E) y) μ i n u c root t) T y y') T
    (takes oracle (fun z => pure (H z)) (a, image a.2 s) (side H a s streams st i) μ i n u c root (p, tl))
    (takes o' (fun z => pure (H z)) (a, image a.2 s) (parties (rule J h) cap o' (fun y => pure (H y)) a s hid) μ' i n u' c root (z, tl)) := by
  have l := like k
  have ke : u'.keep (image a.2 s) c = u.keep (image a.2 s) c := by rw [l.keep]
  have shut₁ (T au) := twin_closes (E := E) (o' := o') (cap := cap) (hid := hid) (streams := streams) hR F e v r S T au n
  rcases q : u.task with ⟨ρ, L⟩ | ys
  swap
  · have q' : u'.task = .audit _ := l.task.trans (congrArg (onTask φ) q)
    rw [takes_audit q, takes_audit q']
    simp only [ke, l.stops, l.au]
    rw [l.round, l.g, ke]
    refine .call _ fun y _ => ?_
    have k' := sights_next k (image a.2 s) (u.keep (image a.2 s) c) (fun _ => ([], 0)) y
    rw [(like k').reveals, (like k').g]
    split_ifs with c₁ c₂
    · exact (shut₁ _ _).follow (fun _ _ => takes_audit q) fun _ => if_pos c₁
    · exact (shut₁ _ _).follow (fun _ _ => takes_audit q) fun _ => (if_neg c₁).trans (if_pos c₂)
    · exact (twin_speaks hR F e v r S _ k' (grown_audit w q c c₁) (ke ▸ grown_audit w' q' c (l.stops _ ▸ c₁)) (fed_next d ..) n _ _ _
        fun _ => .done).follow (fun _ _ => takes_audit q) fun _ => (if_neg c₁).trans (if_neg c₂)
  have q' : u'.task = .run (onRun φ ρ) L := l.task.trans (congrArg (onTask φ) q)
  obtain ⟨ch, ec⟩ : ∃ ch, ch = chalOf H (a, image a.2 s) ρ (u.view ++ [u.said (image a.2 s) (u.keep (image a.2 s) c)]).head? := ⟨_, rfl⟩
  have ec' : ch = chalOf H (a, image a.2 s) (onRun φ ρ) (u'.view ++ [u'.said (image a.2 s) (u'.keep (image a.2 s) c)]).head? := by
    rw [chalOf_onRun, l.view, l.said, ke, ec]
  obtain ⟨o, p', o₂, z', f, f', r'⟩ := RunReady.replies (J a.2) (Q := Q) (R := R) cap hR F.profile tl tl n
    (u.replies (image a.2 s) (u.keep (image a.2 s) c) ch) r.ready .done .done
  choose last f'' using fun y : G.Answer (rule J h) =>
    relay_replies (i := i) (.plain H E) y n t (u.replies (image a.2 s) (u.keep (image a.2 s) c) ch) .done
  rw [takes_run q ec (x' := (p', tl)) f, takes_run q' ec' (x' := (z', tl)) (last := o₂) (by rw [ke, l.replies]; exact f')]
  simp only [ke, l.stops, l.au]
  rw [l.round, l.g, ke]
  refine .call _ fun y _ => ?_
  have k' := sights_next k (image a.2 s) (u.keep (image a.2 s) c) ch y
  have l' := like k'
  rw [l'.reveals, l'.g, l'.step]
  by_cases c₁ : u.Stops (image a.2 s) y.2
  · rw [if_pos c₁, if_pos c₁]
    exact (shut₁ _ _).follow (fun y _ => takes_run q ec (f'' y)) fun _ => if_pos c₁
  rw [if_neg c₁, if_neg c₁]
  have c₁' : ¬ u'.Stops (image a.2 s) y.2 := l.stops _ ▸ c₁
  have v' : Views H a s φ i (mem (st.party i).books (st.party i).notes)
      (shutting (image a.2 s) μ i ρ u (u.keep (image a.2 s) c) (u.next (image a.2 s) (u.keep (image a.2 s) c) ch y))
      (shutting (image a.2 s) μ' i (onRun φ ρ) u' (u.keep (image a.2 s) c) (u'.next (image a.2 s) (u.keep (image a.2 s) c) ch y)) := by
    have mem {r u e v b} (c : b ∈ shut (G := G) (image a.2 s) r u e v) : b < r.attempts.length ∧ u.Ends (image a.2 s) ∧
        r.Refuses (v.hints (image a.2 s)) u.view (u.said (image a.2 s) e) b := by simpa [shut] using c
    refine v.more ?_ (List.forall_mem_map.2 fun b o => ending_of w q c c₁ (by rw [ec]) (mem o).1 (mem o).2.1 (mem o).2.2)
      (List.forall_mem_map.2 fun b o => ?_)
    · have : shut (image a.2 s) (onRun φ ρ) u' (u.keep (image a.2 s) c) (u'.next (image a.2 s) (u.keep (image a.2 s) c) ch y) =
          shut (image a.2 s) ρ u (u.keep (image a.2 s) c) (u.next (image a.2 s) (u.keep (image a.2 s) c) ch y) := by
        have : (onRun φ ρ).attempts.length = ρ.attempts.length := List.length_map ..
        simp only [shut, this, l.ends, refuses_onRun, l'.hints, l.view, l.said]
      rw [this, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same, l.view, l.said]
      exact fun b o => entries_shut k' q (mem o).1 _
    · rw [← ke] at o ⊢
      exact ending_of w' q' c c₁' (by rw [ec']) (mem o).1 (mem o).2.1 (mem o).2.2
  split_ifs with c₂ c₃
  · exact (shut₁ _ _).follow (fun y _ => takes_run q ec (f'' y)) fun _ => (if_neg c₁).trans (if_pos c₂)
  · refine Double.follow (q := fun _ => pure (.stopped, _, t)) (.pure ⟨trivial, ⟨rfl, (e.shutting ..).put .., v'.close .., r.trans r', rfl⟩,
      _, t, .pure _, S⟩) (fun y _ => takes_run q ec (f'' y)) fun _ => (if_neg c₁).trans ((if_neg c₂).trans (if_pos c₃))
  · exact (twin_speaks hR F (e.shutting ..) v' (r.trans r') S _ k' (ec ▸ grown_run w q c c₁) (ke ▸ ec' ▸ grown_run w' q' c c₁')
      (fed_next d ..) n _ _ _ last).follow (fun y _ => takes_run q ec (f'' y)) fun _ => (if_neg c₁).trans ((if_neg c₂).trans (if_neg c₃))
end ExactSeeds.Robust.Join.Proof.Runs
