import Gyre.Engine.Proof.ReleaseSign
/-! # A release gets twin answers -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s' t t' : State p} {g N : ℕ}
  {π : Record p} {z : Side p}

/-- The rule by which the hook finds key generation number g, for a batch that the next state has added. -/
theorem born_rule {l l' : List (Members p)} (hp : l <+: l') (nd : l'.Nodup) {M} (hM : M ∈ l') (hall : ∀ x ∈ l', x ∈ l ∨ x = M)
    (g : ℕ) : ¬ ((l ++ [M])[g]? ≠ some M ∨ M ∈ l.take g) ↔ l'[g]? = some M := by
  obtain ⟨X, rfl⟩ := hp
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 nd
  have hX : ∀ x ∈ X, x = M := fun x hx => (hall x (List.mem_append_right _ hx)).resolve_left fun h => n3 x h x hx rfl
  rw [not_or, not_not]
  by_cases h : M ∈ l
  · obtain rfl : X = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => n3 M h x hx (hX x hx).symm
    rw [List.append_nil]
    rcases lt_or_ge g l.length with hg | hg
    · rw [List.getElem?_append_left hg]
      refine ⟨fun a => a.1, fun a => ⟨a, fun b => ?_⟩⟩
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 b
      rw [List.getElem_take] at e
      obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 a
      have := (List.Nodup.getElem_inj_iff n1).1 (e.trans a.symm)
      rw [List.length_take] at hi; omega
    · rw [List.take_of_length_le hg, List.getElem?_eq_none hg]; simp [h]
  · obtain rfl : X = [M] := by
      match X with
      | [] => exact absurd (by simpa using hM) h
      | [x] => rw [hX x (by simp)]
      | x :: y :: X => rw [hX x (by simp), hX y (by simp)] at n2; simp at n2
    exact ⟨fun a => a.1, fun a => ⟨a, fun b => h (List.mem_of_mem_take b)⟩⟩

variable (G : Γ.Good) (hp : p.Ok) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
  (hs : Hopeful (Γ := Γ) H E g N π ω₁ s) (ht : Hopeful (Γ := Γ) H E g N π ω₁ t) (e : Extends s t) (hd : t.disk = s.disk)
  (h : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z)
  (ht' : t' = { t with disk := t.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (point x.1)) })
include hp L hs ht e hd h ht'
/-- After the lock, the hook of the middle game gives the real shares. -/
theorem locked_release {sid j x} (hx : s.member sid j = some x) (hl : (skeleton Γ H E sid x.view).2 = true)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 3 ∨ (skeleton Γ H E sid x.view).1.front.1 = 4)
    (hft : t.first = if ¬ ∃ k, (sid, x.view, k) ∈ s.first then
      (sid, x.view, (skeleton Γ H E sid x.view).1.front.2.2.length) :: s.first else s.first) :
    let y := eagerFn H E G g N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) ω₂ s' sid j x.view
      (skeleton Γ H E sid x.view).1.front.2.2 ((polys Γ H E ω₂ sid x.view).map (eval (point j))) z
    y.1 = (polys Γ H E ω₁ sid x.view).map (eval (point j)) ∧ Beside (Γ := Γ) H E g ω₁ ω₂ t t' y.2 := by
  have B := hs.basic G hp
  obtain ⟨s₁, F⟩ := ht.final G hp
  obtain ⟨M₀, hM₀, eS⟩ := F.key_sid
  obtain ⟨xt, hxt, grt⟩ := e.member hx
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans F.ext).member hx
  have hne : x.view ≠ [] := by intro h; rw [h] at hl; simp [skeleton] at hl
  have inf : ∃ k, (sid, x.view, k) ∈ t.first := by
    rw [hft]; split
    · exact ⟨_, List.mem_cons_self⟩
    · rename_i h; exact not_not.1 h
  have keep : ¬ Signs g t sid ∨ (skeleton Γ H E sid x.view).1.front.2.2 = [] ∨ (∃ k, (sid, x.view, k) ∈ s.first) →
      Beside (Γ := Γ) H E g ω₁ ω₂ t t' z := fun hc => h.keep B e hd ht' (by
    by_cases hf : ∃ k, (sid, x.view, k) ∈ s.first
    · exact .inl (by rw [hft, if_neg (not_not.2 hf)])
    · refine .inr ⟨_, by rw [hft, if_pos hf], ?_⟩
      rcases hc with hc | hc | hc
      exacts [.inr hc, .inl (by rw [hc]; rfl), absurd hc hf])
  have same : (∀ b ∈ π.batches, b.sid ≠ sid) → (∀ name w B, sid.1 = .sign name w B → name.members ≠ π.key.sid.2) →
      (polys Γ H E ω₂ sid x.view).map (eval (point j)) = (polys Γ H E ω₁ sid x.view).map (eval (point j)) := fun a b => by
    unfold polys; rw [F.sharing_same G hp L a b hx₁ hne (head_of_prefix gr.2.2.2.1 hne)]
  have mv := moved_eq G hp hs.1 hs.not_lucky h.state L.padded hx hl hk
  have eb : s'.born = s.born := by rw [h.state]; rfl
  rcases sid with ⟨_ | ⟨name, w, b⟩, M⟩
  · have rule := born_rule e.born_prefix (nodup_eraseDups _) (M := M) (mem_born.2 ⟨_, inf⟩) (fun M' hM' => by
      obtain ⟨V, k, hk⟩ := mem_born.1 hM'
      rw [hft] at hk
      split at hk
      · rcases List.mem_cons.1 hk with hk | hk
        · exact .inr (by cases hk; rfl)
        · exact .inl (mem_born.2 ⟨V, k, hk⟩)
      · exact .inl (mem_born.2 ⟨V, k, hk⟩)) g
    refine ⟨?_, keep (.inl fun ⟨_, _, _, h, _⟩ => by cases h)⟩
    simp only [eagerFn, eb]
    split
    · rename_i hc
      refine same (fun u hu eu => ?_) fun _ _ _ h => by cases h
      rcases List.mem_cons.1 hu with rfl | hu
      · rw [eS] at eu; cases eu
        obtain ⟨a, ha⟩ := List.getElem?_of_mem (mem_born.2 ⟨_, inf⟩)
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 (F.ext.born_get ha)
        obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hM₀
        obtain rfl := (List.Nodup.getElem_inj_iff (nodup_eraseDups _)).1 (h4.trans h6.symm)
        exact rule.2 ha hc
      · obtain ⟨_, _, _, e'⟩ := F.formed.uses u hu
        rw [eu] at e'; cases e'
    · rename_i hc
      have := F.ext.born_get (rule.1 hc)
      rw [hM₀] at this; cases this
      have := key_zero G hp F L (eS ▸ hx₁) gr.2.2.2.1 (eS ▸ hl) (eS ▸ hk)
      rw [this, eS]; exact mv
  · have held : (s.stored j name).isSome := by
      obtain ⟨n, -, hn, rfl, htk, -⟩ := member_spec hx
      exact B.holds x (List.mem_of_getElem? hn) name w b htk
    simp only [eagerFn, eb]
    split
    · rename_i hc
      have no : s₁.born[g]? ≠ some name.members := fun h => hc (born_back B (e.trans F.ext) held h)
      refine ⟨same (fun u hu eu => ?_) fun _ _ _ h hn => ?_, keep (.inl fun a => hc ?_)⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · rw [eS] at eu; cases eu
        · rw [← F.record] at hu
          obtain ⟨sid, h1, rfl⟩ := List.mem_map.1 hu
          obtain ⟨y, h2, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 h1)
          obtain ⟨name', _, _, h3, h4⟩ : Signs g s₁ y.1 := by simpa using (List.mem_filter.1 h2).2
          have : y.1 = _ := eu
          rw [this] at h3; cases h3
          exact no h4
      · cases h
        rw [eS] at hn
        exact no (hM₀.trans (congrArg some hn.symm))
      · obtain ⟨_, _, _, h3, h4⟩ := (signs_member B e hx).1 a
        cases h3; exact h4
    · rename_i hc
      have hg : s.born[g]? = some name.members := not_not.1 hc
      have sg : Signs g s (.sign name w b, M) := ⟨name, w, b, rfl, hg⟩
      have bs : Beside (Γ := Γ) H E g ω₁ ω₂ t t' (sideAfter H E G N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some)
          (.sign name w b, M) x.view (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 z) := by
        by_cases hn : (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 = []
        · rw [sideAfter, if_pos (.inl hn)]; exact keep (.inr (.inl hn))
        by_cases hf : ∃ k, ((.sign name w b, M), x.view, k) ∈ s.first
        · obtain ⟨k₀, hk₀⟩ := hf
          obtain ⟨V₀, k₁, a1, a2, a3⟩ := cached G hp B (hs.inv G hp) hx List.prefix_rfl hk₀ hk
          rw [sideAfter, if_pos (.inr (.inl ⟨_, (h.cache _).2 ⟨_, V₀, k₁, _, sg, a1, a2, a3, rfl⟩⟩))]
          exact keep (.inr (.inr ⟨k₀, hk₀⟩))
        · exact beside_new G hp L hs ht e hd h ht' hx hg hn hf (by rw [hft, if_pos hf])
      obtain ⟨k₀, hk₀⟩ := inf
      obtain ⟨V₀, k₁, a1, a2, a3⟩ := cached G hp (ht.basic G hp) (ht.inv G hp) hxt grt.2.2.2.1 hk₀ hk
      refine ⟨?_, bs⟩
      rw [bs.lookup G ⟨_, (bs.cache _).2 ⟨_, V₀, k₁, _, e.signs sg, a1, a2, a3, rfl⟩⟩]
      exact mv

omit hp L hs ht e hd h ht' in
theorem stepRelease : StepRelease := by
  intro p Γ G H E g N π ω₁ ω₂ k δ hp L mv hm s s' z hs h
  obtain ⟨n, rfl⟩ : ∃ n, mv = .release n := by cases mv <;> simp at hm ⊢
  unfold hostReal hostMiddle
  rw [answer_release Γ H E (F := fun _ _ _ _ _ v z => (v, z)) fun _ _ _ _ _ _ _ => rfl,
    answer_release Γ H E (eager_eq H E G g N k _ ω₂)]
  refine .ret fun ht => ?_
  have B := hs.basic G hp
  have K := skel_of_natural (p := p) (H := H) (E := E) natural G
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
      have mem := ((B.honest n x hx).2.2.2 M hM).1
      obtain ⟨D, hd, W, eV⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := (x.task, M)) (V := x.view) (by omega)
      obtain ⟨n1, n2⟩ := B.onPoly natural G hp hs.not_lucky mem (V := x.view) (by simp [eV]) rfl
      obtain ⟨m1, m2⟩ := mid_front G hp hs.1 hs.not_lucky h.state mem rfl hk
      have v1 : (node Γ H E ω₁ s (x.task, M) x.party x.view).1.front.2.1 =
          (polys Γ H E ω₁ (x.task, M) x.view).map (eval (point x.party)) := by rw [n1, Plan.front_map]
      rw [v1] at ht ⊢
      rw [m1]
      dsimp only at ht ⊢
      have ex := released_extends (sid := (x.task, M)) (kind := (skeleton Γ H E (x.task, M) x.view).1.front.1)
        (locked := (skeleton Γ H E (x.task, M) x.view).2) (k := (skeleton Γ H E (x.task, M) x.view).1.front.2.2.length)
        (y := (polys Γ H E ω₁ (x.task, M) x.view).map (eval (point x.party))) hx hh
      cases hl : (skeleton Γ H E (x.task, M) x.view).2 with
      | false =>
        rw [hl] at ht ex
        obtain ⟨s₁, F⟩ := ht.final G hp
        obtain ⟨x₁, hx₁, gr⟩ := (ex.trans F.ext).member mem
        have := evals_eq hp (n2.front (by rw [← kind_eq natural G ω₁]; exact hk)) m2
          (fun c hc => polys_padded G (fun m t => L.padded m t c hc) _ _) (open_zero G hp F L hx₁ gr.2.2.2.1 hl hk) x.party
        simp only [Bool.false_eq_true, if_false]
        rw [← this]
        exact ⟨rfl, h.keep B ex released_disk (by rw [h.state]; exact released_map _) (.inl (by rw [released_first]; simp))⟩
      | true =>
        rw [hl] at ht ex
        obtain ⟨a, b⟩ := locked_release G hp L hs ht ex released_disk h rfl mem hl hk (by rw [released_first]; simp)
        simp only [if_true]
        rw [a]
        refine ⟨rfl, ?_⟩
        convert b using 1
        rw [h.state]; exact released_map _
end Gyre.Engine
