import Gyre.Reshare.Proof.ReleaseGift
import Gyre.Reshare.Proof.KeyIs
/-! # A release gets twin answers -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s' t t' : State p} {g N : ℕ}
  {π : Record p} {z : Side p}

variable (G : Γ.Good) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
  (hs : Hopeful Γ H E g N π ω₁ s) (ht : Hopeful Γ H E g N π ω₁ t) (e : Extends s t)
  (h : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z) (ht' : t' = { t with disk := t.disk.map (midDisk Γ H E g ω₂ t) })
include L hs ht e h ht'
/-- After the lock, the hook of the middle game gives the real shares. -/
theorem locked_release (hK : KeyIs) {sid : Sid p} (hnew : sid.1.kind.new = none) {j x} (hx : s.member sid j = some x)
    (hl : (skeleton Γ H E sid x.view).2 = true)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 3 ∨ (skeleton Γ H E sid x.view).1.front.1 = 4)
    (hft : t.first = if ¬ ∃ k, (sid, x.view, k) ∈ s.first then
      (sid, x.view, (skeleton Γ H E sid x.view).1.front.2.2.length) :: s.first else s.first) :
    let y := eagerFn H E G g N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) ω₂ s' sid j x.view
      (skeleton Γ H E sid x.view).1.front.2.2 (node Γ H E ω₂ s' sid j x.view).1.front.2.1 z
    y.1 = (node Γ H E ω₁ s sid j x.view).1.front.2.1 ∧ Beside (Γ := Γ) H E g ω₁ ω₂ t t' y.2 := by
  have B := hs.basic G
  have nl := hs.not_lucky
  obtain ⟨s₁, F⟩ := ht.final G
  obtain ⟨sid₀, c₀, hM₀, kind₀, -, key₀, eB⟩ := F.key_sid
  obtain ⟨xt, hxt, grt⟩ := e.member hx
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans F.ext).member hx
  have hne : x.view ≠ [] := by intro h; rw [h] at hl; simp [skeleton] at hl
  have inf : ∃ k, (sid, x.view, k) ∈ t.first := by
    rw [hft]; split
    · exact ⟨_, List.mem_cons_self⟩
    · rename_i h; exact not_not.1 h
  have keep : ¬ OnLine g t sid ∨ (skeleton Γ H E sid x.view).1.front.2.2 = [] ∨ (∃ k, (sid, x.view, k) ∈ s.first) →
      Beside (Γ := Γ) H E g ω₁ ω₂ t t' z := fun hc => h.still G B nl e ht' (by
    by_cases hf : ∃ k, (sid, x.view, k) ∈ s.first
    · exact .inl (by rw [hft, if_neg (not_not.2 hf)])
    · refine .inr ⟨_, by rw [hft, if_pos hf], ?_⟩
      rcases hc with hc | hc | hc
      exacts [.inr hc, .inl (by rw [hc]; rfl), absurd hc hf])
  have same : s₁.born[g]? ≠ some sid → ¬ OnLine g s sid →
      (node Γ H E ω₂ s' sid j x.view).1.front.2.1 = (node Γ H E ω₁ s sid j x.view).1.front.2.1 := fun a b => by
    rw [outside_node G e F L h.state' (fun u hu eu => ?_) b hx hne]
    rcases F.batch_cases hu with h1 | h1
    · exact a (eu ▸ h1)
    · exact b ((onLine_member G B nl (e.trans F.ext) hx).1 (eu ▸ h1))
  have mv : s₁.born[g]? = some sid ∨ OnLine g s₁ sid →
      moved Γ H E ω₂ s' sid x.view j ((polys Γ H E ω₁ sid x.view).map (eval 0)) = (node Γ H E ω₁ s sid j x.view).1.front.2.1 := by
    intro a
    obtain ⟨k₀, hk₀⟩ := inf
    obtain ⟨b, hb, rfl⟩ := F.first_in_record (F.ext.first.subset hk₀) a
    obtain ⟨⟨a1, -⟩, -, a5⟩ := both_fronts G B nl e F L h.state' hb hx hk
    rw [a1]
    exact moved_eq G B nl h.state' (F.formed.fit b hb).2.1 (on_of_batch G B nl e F hb hx) hx a5 hl hk
  have eb : s'.born = s.born := by rw [h.state]; rfl
  rcases sid with ⟨⟨c | ⟨name, w, b⟩ | ⟨old, new⟩, r⟩, M⟩
  · have rule := born_rule' e.born_prefix (nodup_eraseDups _) (M := (⟨.keygen c, r⟩, M)) (mem_born.2 ⟨⟨c, rfl⟩, _, inf⟩)
      (fun M' hM' => by
        obtain ⟨hc, V, k, hk⟩ := mem_born.1 hM'
        rw [hft] at hk
        split at hk
        · rcases List.mem_cons.1 hk with hk | hk
          · exact .inr (by cases hk; rfl)
          · exact .inl (mem_born.2 ⟨hc, V, k, hk⟩)
        · exact .inl (mem_born.2 ⟨hc, V, k, hk⟩)) g
    refine ⟨?_, keep (.inl fun ⟨_, h, _⟩ => by cases h)⟩
    simp only [eagerFn, eb]
    split
    · rename_i hc
      exact same (fun a => rule.2 (born_earlier F.ext (mem_born.2 ⟨⟨c, rfl⟩, _, inf⟩) a) hc) fun ⟨_, h, _⟩ => by cases h
    · rename_i hc
      have a := F.ext.born_get (rule.1 hc)
      obtain rfl : sid₀ = (⟨.keygen c, r⟩, M) := Option.some.inj (hM₀.symm.trans a)
      have := key_zero G F L key₀ rfl hx₁ gr.2.2.2.1 hl hk
      rw [this]; exact mv (.inl a)
  · simp only [eagerFn, eb]
    split
    · rename_i hc
      have no : ¬ OnLine g s (⟨.sign name w b, r⟩, M) := by
        rintro ⟨n, h1, h2⟩
        cases h1
        exact hc.elim (fun a => a h2.1) fun a => a h2.2
      refine ⟨same (fun a => ?_) no, keep (.inl fun a => no ((onLine_member G B nl e hx).1 a))⟩
      obtain ⟨⟨c, hc⟩, -⟩ := mem_born.1 (List.mem_of_getElem? a)
      cases hc
    · rename_i hc
      have hg : Descends g s name := ⟨not_not.1 fun a => hc (.inl a), not_not.1 fun a => hc (.inr a)⟩
      have sg : OnLine g s (⟨.sign name w b, r⟩, M) := ⟨name, rfl, hg⟩
      have bs : Beside (Γ := Γ) H E g ω₁ ω₂ t t' (sideAfter H E G N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some)
          (⟨.sign name w b, r⟩, M) x.view (skeleton Γ H E (⟨.sign name w b, r⟩, M) x.view).1.front.2.2 z) := by
        by_cases hn : (skeleton Γ H E (⟨.sign name w b, r⟩, M) x.view).1.front.2.2 = []
        · rw [sideAfter, if_pos (.inl hn)]; exact keep (.inr (.inl hn))
        by_cases hf : ∃ k, ((⟨.sign name w b, r⟩, M), x.view, k) ∈ s.first
        · obtain ⟨k₀, hk₀⟩ := hf
          obtain ⟨V₀, k₁, a1, a2, a3⟩ := cached G B (hs.inv G) hg.2 hx List.prefix_rfl hk₀ hk
          rw [sideAfter, if_pos (.inr (.inl ⟨_, (h.cache _).2 ⟨_, V₀, k₁, _, sg, a1, a2, a3, rfl⟩⟩))]
          exact keep (.inr (.inr ⟨k₀, hk₀⟩))
        · exact beside_new G L hs ht e h ht' hK hx hg hn hf (by rw [hft, if_pos hf])
      obtain ⟨k₀, hk₀⟩ := inf
      obtain ⟨V₀, k₁, a1, a2, a3⟩ := cached G (ht.basic G) (ht.inv G) hg.2 hxt grt.2.2.2.1 hk₀ hk
      refine ⟨?_, bs⟩
      rw [bs.lookup G ⟨_, (bs.cache _).2 ⟨_, V₀, k₁, _, e.onLine sg, a1, a2, a3, rfl⟩⟩]
      exact mv (.inr ((e.trans F.ext).onLine sg))
  · cases hnew

omit L hs ht e h ht' in
theorem stepRelease_of (hK : KeyIs) : StepRelease := by
  intro p Γ G H E g N π ω₁ ω₂ k δ L mv hm s s' z hs h
  obtain ⟨n, rfl⟩ : ∃ n, mv = .release n := by cases mv <;> simp at hm ⊢
  unfold hostReal hostMiddle hostPlain
  rw [answer_release Γ H E (F := fun _ _ _ _ _ v z => (v, z)) fun _ _ _ _ _ _ _ => rfl,
    answer_release Γ H E (eager_eq H E G g N k _ ω₂)]
  refine .ret fun ht => ?_
  have B := hs.basic G
  have nl := hs.not_lucky
  have K := skel (p := p) (H := H) (E := E) G
  have ep : s'.procs = s.procs := by rw [h.state]
  unfold releaseOut at ht ⊢
  rw [ep]
  cases hx : s.procs[n]? with
  | none => exact ⟨rfl, h⟩
  | some x =>
    rw [hx] at ht
    dsimp only at ht ⊢
    cases hM : x.members with
    | none => exact ⟨rfl, h⟩
    | some M =>
      rw [hM] at ht
      dsimp only at ht ⊢
      simp only [← K.kind, ← K.note, ← K.locked, ite_self] at ht ⊢
      split
      swap
      · exact ⟨rfl, h⟩
      rename_i hc
      rw [if_pos hc] at ht
      obtain ⟨hh, hk⟩ := hc
      have mem := ((B.honest n x hx).2.2.2.2.2 M hM).1
      have mid : ∀ kind locked k y, s'.released n x (x.task, M) kind locked k y =
          { s.released n x (x.task, M) kind locked k y with disk := ((s.released n x (x.task, M) kind locked k y).disk.map
            (midDisk Γ H E g ω₂ (s.released n x (x.task, M) kind locked k y))) } := fun kind locked k y => by
        rw [h.state', released_map, midDisk_keep G B nl (released_extends hx hh) released_disk]
      cases hnew : (if (skeleton Γ H E (x.task, M) x.view).1.front.1 = 4 then x.task.kind.new else none) with
      | some new =>
        rw [hnew] at ht
        dsimp only at ht ⊢
        have ex := released_extends (sid := (x.task, M)) (kind := 4) (locked := true) (k := 0) (y := []) hx hh
        obtain ⟨s₁, F⟩ := ht.final G
        refine ⟨?_, h.still G B nl ex (mid ..) ?_⟩
        · obtain ⟨j, ⟨kind, r⟩, ms, V, hl, ow⟩ := x
          split at hnew
          · rename_i k4
            cases kind <;> cases hnew
            refine List.flatMap_congr fun a ha => gift_same G B nl ex F L h.state' mem k4 ?_ (mem_toList.1 ha)
            rw [released_first]; split
            · exact ⟨_, List.mem_cons_self⟩
            · rename_i h; simpa using h
          · cases hnew
        · rw [released_first]; split
          · exact .inr ⟨_, rfl, .inl rfl⟩
          · exact .inl rfl
      | none =>
        have hnew' : x.task.kind.new = none := by
          split at hnew
          · exact hnew
          · rename_i k4
            obtain ⟨j, ⟨kind, r⟩, ms, V, hl, ow⟩ := x
            cases kind <;> try rfl
            exact absurd (reshare_place hk).choose_spec.choose_spec.2.2.2 k4
        rw [hnew] at ht
        dsimp only at ht ⊢
        have ex := released_extends (sid := (x.task, M)) (kind := (skeleton Γ H E (x.task, M) x.view).1.front.1)
          (locked := (skeleton Γ H E (x.task, M) x.view).2) (k := (skeleton Γ H E (x.task, M) x.view).1.front.2.2.length)
          (y := (node Γ H E ω₁ s (x.task, M) x.party x.view).1.front.2.1) hx hh
        cases hl : (skeleton Γ H E (x.task, M) x.view).2 with
        | false =>
          rw [hl] at ht ex
          obtain ⟨s₁, F⟩ := ht.final G
          obtain ⟨x₁, hx₁, gr⟩ := (ex.trans F.ext).member mem
          have : (node Γ H E ω₁ s (x.task, M) x.party x.view).1.front.2.1 =
              (node Γ H E ω₂ s' (x.task, M) x.party x.view).1.front.2.1 := by
            by_cases hb : ∀ b ∈ π.batches, b.sid ≠ (x.task, M)
            · have h₀ : x.view ≠ [] := by intro a; rw [a] at hk; simp [skeleton, Plan.front] at hk
              rw [(F.node_apart G L hb hx₁ h₀ (head_of_prefix gr.2.2.2.1 h₀) s s' x.party).2 (by rw [← K.locked]; exact hl)]
            · push Not at hb
              obtain ⟨b, hb, eb⟩ := hb
              rw [← eb] at mem hk hx₁ hl ⊢
              obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := both_fronts G B nl ex F L h.state' hb mem hk
              rw [a1, a3]
              exact evals_eq (F.formed.fit b hb).1.1 (F.formed.fit b hb).2.1.com a2 a4 a5
                (open_zero G F L hb (by rw [eb]; exact hnew') hx₁ gr.2.2.2.1 hl hk) x.party
          simp only [Bool.false_eq_true, if_false]
          rw [← this]
          exact ⟨rfl, h.still G B nl ex (mid ..) (.inl (by rw [released_first]; simp))⟩
        | true =>
          rw [hl] at ht ex
          obtain ⟨a, b⟩ := locked_release G L hs ht ex h (mid ..) hK hnew' mem hl hk (by rw [released_first]; simp)
          simp only [if_true]
          rw [a]
          exact ⟨rfl, b⟩
omit L hs ht e h ht' in
theorem stepRelease : StepRelease := stepRelease_of keyIs
end Gyre.Reshare
