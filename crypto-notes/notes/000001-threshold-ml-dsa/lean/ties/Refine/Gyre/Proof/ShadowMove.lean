import Refine.Gyre.Proof.ShadowProg
/-! # The steps of a set, on the fields that follow the program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
variable [gyre.Ext] {k : Core} {p : Node} {s : gyre.task.Sharing}

theorem Core.InSet.ne {γ : Type} {xs : List γ} {R W j} (h : k.InSet p xs R W j) (h1 : 1 ≤ k.task.at_once.val) : xs ≠ [] := by
  have := List.length_pos_iff.2 h.2.2.1
  rw [← List.length_pos_iff, h.2.2.2.2.1, Core.setOf, List.length_take]; omega
theorem Core.set_le (k : Core) : k.setOf.length ≤ k.task.at_once.val := List.length_take_le ..
theorem Core.set_at {i : ℕ} {dv} (h : k.setOf[i]? = some dv) : k.d.val[k.first.val + i]? = some dv := by
  have := (List.getElem?_eq_some_iff.1 h).1.trans_le k.set_le
  rwa [Core.setOf, List.getElem?_take_of_lt this, Core.rest, List.getElem?_drop] at h
theorem zip_get {α β : Type} {l : List α} {m : List β} {i : ℕ} {a : α × β} (h : (l.zip m)[i]? = some a) : l[i]? = some a.1 ∧ m[i]? = some a.2 :=
  List.getElem?_zip_eq_some.1 h
/-- The digits of a set open, and give the challenges. -/
theorem Core.InSet.digits (h : k.InSet p k.setOf (fun key => Begun k.task.form key k.mu) Before308 (suite k.task.form).joint)
    (hs : k.task.sharing = some s) (h1 : 1 ≤ k.task.at_once.val) :
    ∃ v note g, p.plan = .show v note g ∧ v.length = k.setOf.length * 308 ∧ ∀ u : List Fq, u.length = v.length →
      ∃ P : ℕ → finish.Challenge → Prop, (∀ i dv, k.setOf[i]? = some dv → ∀ o : Slice U32, Holds o.val ((u.drop (i * 308)).take 308) →
        finish.challenge k.mu dv.deref o ⦃ P i ⦄) ∧ ∀ chs : alloc.vec.Vec finish.Challenge, chs.val.length = k.setOf.length →
        (∀ i ch, chs.val[i]? = some ch → P i ch) → (∃ v' g', g u = .show v' [] g') ∧
        Core.InSet { k with challenges := chs } { p with plan := g u, shown := 2, set := Party.Lead.feed true p.set u } (k.setOf.zip chs.val)
          (fun key a => Challenged k.task.form key a.1 a.2) (fun a => High a.2) ((suite k.task.form).joint - 1) := by
  have hne := h.ne h1
  obtain ⟨a1, a2, a3, a4, -, A, B, hB, hJ⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, (suite k.task.form).joint = j + 2 := by cases k.task.form; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hJ := hJ s hs
  rw [hj] at hJ
  obtain ⟨v, note, next, e, hv, -, hn⟩ := Joint.round (n := fun _ => 308) hJ hne
  have hv' : v.length = k.setOf.length * 308 := by simp [hv]
  refine ⟨v, note, _, e, hv', fun u hu => ?_⟩
  obtain ⟨l1, hn⟩ := hn u (hu.trans hv)
  obtain ⟨l2, hn⟩ := hn true
  refine ⟨fun i ch => ∃ dv c z, k.setOf[i]? = some dv ∧ (next u)[i]? = some c ∧ (Party.Lead.feed true p.set u)[i]? = some z ∧
    Challenged k.task.form s.key dv ch c ∧ Challenged k.task.form s.key dv ch z.1 ∧ High ch z.2, fun i dv hi o ho => ?_, fun chs hl hP => ?_⟩
  · obtain ⟨le, c, z, w, hc, hz, ⟨D, hD, lD, rfl⟩, ez, hq⟩ := hn i dv hi
    rw [sum_const _ _ _ (List.getElem?_eq_some_iff.1 hi).1.le] at le ez hq
    obtain ⟨q1, q2⟩ := hq o ho
    obtain ⟨ch, ec, q1⟩ := spec_imp_exists q1
    have q3 := challenge_high k.mu hD lD ho (by rw [List.length_drop]; omega)
    rw [ec, spec_ok] at q2 q3 ⊢
    exact ⟨dv, c, z, hi, hc, hz, q1, q2, ez ▸ q3⟩
  have lz : (k.setOf.zip chs.val).length = k.setOf.length := by simp [hl]
  have at' (i : ℕ) (a) (ha : (k.setOf.zip chs.val)[i]? = some a) : ∃ c, (next u)[i]? = some c ∧ ∃ z, (Party.Lead.feed true p.set u)[i]? = some z ∧
      Challenged k.task.form s.key a.1 a.2 c ∧ Challenged k.task.form s.key a.1 a.2 z.1 ∧ High a.2 z.2 := by
    obtain ⟨b1, b2⟩ := zip_get ha
    obtain ⟨dv, c, z, e, h1, h2, h3⟩ := hP i _ b2
    obtain rfl : a.1 = dv := Option.some.inj (b1.symm.trans e)
    exact ⟨c, h1, z, h2, h3⟩
  have f1 : List.Forall₂ (fun a c => Challenged k.task.form s.key a.1 a.2 c) (k.setOf.zip chs.val) (next u) :=
    forall₂_get (lz.trans l1.symm) fun i a ha => let ⟨c, h1, _, _, h2, _⟩ := at' i a ha; ⟨c, h1, h2⟩
  obtain ⟨v', -, e'⟩ := (asked_round (n := fun _ => 2816) f1).1 (by rw [← List.length_pos_iff, lz, List.length_pos_iff]; exact hne)
  refine ⟨⟨_, _, e' _ _ _⟩, a1, a2, a3, a4, lz, A, B, hB, fun s' hs' => ?_⟩
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  rw [hj]
  exact ⟨⟨_, _, rfl, f1⟩, forall₂_get (lz.trans l2.symm) fun i a ha => let ⟨_, _, z, h1, _, h2⟩ := at' i a ha; ⟨z, h1, h2⟩⟩
/-- The responses of a wide set open, and give the bands. -/
theorem Core.InSet.bands (h : k.InSet p (k.setOf.zip k.challenges.val) (fun key a => Challenged .Wide key a.1 a.2) (fun a => High a.2) 2)
    (hc : k.challenges.val.length = k.setOf.length) (hs : k.task.sharing = some s) (h1 : 1 ≤ k.task.at_once.val) :
    ∃ v note g, p.plan = .show v note g ∧ v.length = k.setOf.length * 2816 ∧ ∀ u : List Fq, u.length = v.length →
      ∃ P : ℕ → finish.Doubt → Prop, (∀ i dv ch, k.setOf[i]? = some dv → k.challenges.val[i]? = some ch → ∀ o : Slice U32,
        Holds o.val ((u.drop (i * 2816)).take 2816) → finish.Doubt.new s.key ch dv.deref o ⦃ P i ⦄) ∧
        ∀ ds : alloc.vec.Vec finish.Doubt, ds.val.length = k.setOf.length → (∀ i d, ds.val[i]? = some d → P i d) →
        (∃ v' g', g u = .show v' [] g') ∧
        Core.InSet { k with doubts := ds } { p with plan := g u, shown := 3, set := Party.Lead.feed false p.set u } (k.challenges.val.zip ds.val)
          (fun key a => Banded key a.1 a.2) (fun a => High a.1) 1 := by
  have hne := h.ne h1
  obtain ⟨a1, a2, a3, a4, a5, A, B, hB, hJ⟩ := h
  obtain ⟨v, note, next, e, hv, -, hn⟩ := Joint.round (n := fun _ => 2816) (hJ s hs) hne
  have hv' : v.length = k.setOf.length * 2816 := by simp [hv, hc]
  refine ⟨v, note, _, e, hv', fun u hu => ?_⟩
  obtain ⟨l1, hn⟩ := hn u (hu.trans hv)
  obtain ⟨l2, hn⟩ := hn false
  refine ⟨fun i d => ∃ ch c z, k.challenges.val[i]? = some ch ∧ (next u)[i]? = some c ∧ (Party.Lead.feed false p.set u)[i]? = some z ∧
    Banded s.key ch d c ∧ Banded s.key ch d z.1 ∧ High ch z.2, fun i dv ch hi hi' o ho => ?_, fun ds hl hP => ?_⟩
  · have hz : (k.setOf.zip k.challenges.val)[i]? = some (dv, ch) := List.getElem?_zip_eq_some.2 ⟨hi, hi'⟩
    obtain ⟨le, c, z, w, hc, hz', hw, ez, hq⟩ := hn i _ hz
    rw [sum_const _ _ _ (List.getElem?_eq_some_iff.1 hz).1.le] at hq
    obtain ⟨q1, q2⟩ := hq o ho
    obtain ⟨d, ec, q1⟩ := spec_imp_exists (show finish.Doubt.new s.key ch dv.deref o ⦃ _ ⦄ from q1)
    have q2 : finish.Doubt.new s.key ch dv.deref o ⦃ d => Banded s.key ch d z.1 ⦄ := q2
    rw [ec, spec_ok] at q2 ⊢
    exact ⟨ch, c, z, hi', hc, hz', q1, q2, ez ▸ hw⟩
  have lz : (k.challenges.val.zip ds.val).length = k.setOf.length := by simp [hl, hc]
  have at' (i : ℕ) (a) (ha : (k.challenges.val.zip ds.val)[i]? = some a) : ∃ c, (next u)[i]? = some c ∧
      ∃ z, (Party.Lead.feed false p.set u)[i]? = some z ∧ Banded s.key a.1 a.2 c ∧ Banded s.key a.1 a.2 z.1 ∧ High a.1 z.2 := by
    obtain ⟨b1, b2⟩ := zip_get ha
    obtain ⟨dv, c, z, e, h1, h2, h3⟩ := hP i _ b2
    obtain rfl : a.1 = dv := Option.some.inj (b1.symm.trans e)
    exact ⟨c, h1, z, h2, h3⟩
  have f1 : List.Forall₂ (fun a c => Banded s.key a.1 a.2 c) (k.challenges.val.zip ds.val) (next u) :=
    forall₂_get (lz.trans (l1.trans a5).symm) fun i a ha => let ⟨c, h1, _, _, h2, _⟩ := at' i a ha; ⟨c, h1, h2⟩
  obtain ⟨v', -, e'⟩ := (asked_round (n := fun a => opensOf a.2) (f1.imp fun _ _ h => h.2.2)).1
    (by rw [← List.length_pos_iff, lz, ← a5, List.length_pos_iff]; exact hne)
  refine ⟨⟨_, _, e' _ _ _⟩, a1, a2, a3, a4, lz, A, B, hB, fun s' hs' => ?_⟩
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  exact ⟨⟨_, _, rfl, f1⟩, forall₂_get (lz.trans (l2.trans a5).symm) fun i a ha => let ⟨_, _, z, h1, _, h2⟩ := at' i a ha; ⟨z, h1, h2⟩⟩
/-- After the last joint round, attempt number j tells its mask, or none does. -/
def Chose (k : Core) (p : Node) (key : finish.Key) (j : ℕ) (sig : Slice U32 → Result (Option (alloc.vec.Vec U8))) (n : ℕ) (P : Plan Fq)
    (set : Followed) : Prop := set.length = k.setOf.length ∧ j ≤ k.setOf.length ∧ ∃ A B,
  Beyond k.task.form p.task k.mu (k.rest.drop k.task.at_once.val) A B ∧ if j < k.setOf.length then (∃ v, P = .tell v A ∧ v.length = n) ∧
    ∃ ch, k.challenges.val[j]? = some ch ∧ Settles key ch sig n set else P = B
/-- The last joint round, with a test T of each attempt. -/
theorem Core.InSet.last {γ : Type} {xs : List γ} {n : γ → ℕ} {test : γ → Slice U32 → Result Bool} {ch : γ → finish.Challenge}
    {sig : γ → Slice U32 → Slice U32 → Result (Option (alloc.vec.Vec U8))} {m : ℕ} {R}
    (h : k.InSet p xs R (fun a => High (ch a)) 1)
    (hR : ∀ a c, R s.key a c → Asked c (n a) fun o c => test a o ⦃ Passed s.key (ch a) (sig a o) m c ⦄)
    (hc : ∀ (i : ℕ) a, xs[i]? = some a → k.challenges.val[i]? = some (ch a)) (hs : k.task.sharing = some s) (h1 : 1 ≤ k.task.at_once.val) :
    ∃ v note g, p.plan = .show v note g ∧ v.length = (xs.map n).sum ∧ ∀ u : List Fq, u.length = v.length →
      ∃ T : ℕ → Bool → Prop, (∀ i a, xs[i]? = some a → ∀ o : Slice U32, Holds o.val ((u.drop ((xs.take i).map n).sum).take (n a)) →
        test a o ⦃ T i ⦄) ∧ ∀ j, FirstOf T xs.length j → ∀ sg, (∀ a, xs[j]? = some a → ∀ o : Slice U32,
          Holds o.val ((u.drop ((xs.take j).map n).sum).take (n a)) → sg = sig a o) →
        Chose k p s.key j sg m (g u) (Party.Lead.feed false p.set u) := by
  have hne := h.ne h1
  obtain ⟨a1, a2, a3, a4, a5, A, B, hB, hJ⟩ := h
  obtain ⟨v, note, next, e, hv, -, hn⟩ := Joint.round ((hJ s hs).imp hR) hne
  refine ⟨v, note, _, e, hv, fun u hu => ?_⟩
  obtain ⟨l1, hn⟩ := hn u (hu.trans hv)
  obtain ⟨l2, hn⟩ := hn false
  refine ⟨fun i b => ∃ a o c z, xs[i]? = some a ∧ Holds o.val ((u.drop ((xs.take i).map n).sum).take (n a)) ∧ (next u)[i]? = some c ∧
    (Party.Lead.feed false p.set u)[i]? = some z ∧ High (ch a) z.2 ∧ Passed s.key (ch a) (sig a o) m c b ∧ Passed s.key (ch a) (sig a o) m z.1 b,
    fun i a hi o ho => ?_, fun j hj sg hsg => ⟨l2.trans a5, a5 ▸ hj.1, A, B, hB, ?_⟩⟩
  · obtain ⟨le, c, z, w, hc, hz, hw, ez, hq⟩ := hn i a hi
    obtain ⟨q1, q2⟩ := hq o ho
    obtain ⟨b, eb, q1⟩ := spec_imp_exists q1
    rw [eb, spec_ok] at q2 ⊢
    exact ⟨a, o, c, z, hi, ho, hc, hz, ez ▸ hw, q1, q2⟩
  obtain ⟨a₀, -⟩ := List.exists_mem_of_ne_nil _ hne
  have := settles (key := s.key) (ch := fun i => ch (xs.getD i a₀)) (sig := fun _ => sg) (n := m) A B (cs := next u)
    (set := Party.Lead.feed false p.set u) (j := j) ⟨l1 ▸ hj.1, fun i hi => ?_, fun hi => ?_⟩
  · rw [l1, a5] at this
    rw [shows_done]
    split
    · rename_i c
      rw [if_pos c] at this
      have hx : xs[j]? = some (xs.getD j a₀) := by rw [List.getD_eq_getElem _ _ (a5 ▸ c), List.getElem?_eq_getElem]
      exact ⟨this.1, _, hc j _ hx, this.2⟩
    · rename_i c
      rwa [if_neg c] at this
  · obtain ⟨a, o, c, z, e1, -, e2, e3, h1, h2, h3⟩ := hj.2.1 i hi
    exact ⟨c, z, e2, e3, by rwa [List.getD_eq_getElem?_getD, e1], h2, h3⟩
  · obtain ⟨a, o, c, z, e1, ho, e2, e3, h1, h2, h3⟩ := hj.2.2 (l1 ▸ hi)
    rw [List.getD_eq_getElem?_getD, e1, hsg a e1 o ho]
    exact ⟨c, z, e2, e3, h1, h2, h3⟩
end Refine.Gyre
