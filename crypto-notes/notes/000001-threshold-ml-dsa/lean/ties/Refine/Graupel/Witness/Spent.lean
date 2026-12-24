import Refine.Graupel.Witness.Run
/-! # A party reaches a batch with no attempt left -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

theorem spends (hP : Parties) : Spends := by
  intro C k t seed fit
  obtain ⟨hk, ht, h1, h2, h3, pass⟩ := fit
  have hH : t.Has 0 := by show 0 < 7 * (t.extra.val + 1); omega
  let s₀ := first C
  obtain ⟨st₁, m₁, e₁, -, c₁⟩ := start_ok C s₀ 0 hP k t seed rfl rfl hk ht h1 h2 h3
  have y₁ := step_start C s₀ 0 rfl rfl t (fixed 48 seed.val)
  rw [if_pos ⟨h1, h2, h3⟩] at y₁
  rw [y₁] at c₁
  set tid := C.F.hash (.task C.p.handle t)
  set o := C.F.prf (C.p.keys C.p.id) (.coins C.p.id (fixed 48 seed.val) .coinOpener ⟨tid, 0, 0⟩)
  set s₁ := s₀.put 0 (.coinCommitted t (fixed 48 seed.val) tid o (C.O (.coinCommit tid C.p.id o)).1)
  obtain ⟨x₂, st₂, m₂, e₂, -, -, c₂⟩ := open_coin_ok C s₁ 0 hP rfl (t := t) (string := fixed 48 seed.val) (tid := tid)
    (o := o) (by simp [s₁]) h1 st₁ (by simpa [s₁] using c₁)
  have y₂ := step_coinCommitments C s₁ 0 rfl (t := t) (string := fixed 48 seed.val) (tid := tid) (o := o)
    (c := (C.O (.coinCommit tid C.p.id o)).1) (by simp [s₁]) (commitments C t tid o)
  rw [if_pos ⟨on_commitments C t tid o, by simp [commitments, openers, h1]⟩] at y₂
  rw [y₂] at c₂
  set s₂ := s₁.put 0 (.coinOpened t (fixed 48 seed.val) tid o (commitments C t tid o))
  obtain ⟨x₃, st₃, m₃, kept, e₃, y₃, hk₃, hc₃, c₃⟩ := commit_nonces_ok C s₂ 0 hP rfl (t := t) (string := fixed 48 seed.val)
    (tid := tid) (own := o) h1 (by simp [s₂]) pass (fun _ => rfl) st₂ (by simpa [s₂] using c₂)
  set s₃ := (s₂.put 0 (.bound (dig st₃.batch))).store (dig st₃.batch) (.committed t kept)
  obtain ⟨x₄, b₄, e₄, hid, y₄, c₄⟩ := finish_ok C s₃ 0 hP rfl h1 st₃ (by simp [s₃]) (by simp [s₃]) hk₃ c₃
  set B := bodies C t (dig st₃.batch) kept
  set keptR : ByAttempt (Kept C.E) := fun a => (kept a).map (·.1)
  set V := C.F.hash (.bodies (dig st₃.batch) B)
  set s₄ := (s₃.put 0 .idle).store (dig st₃.batch) (.ready t V B keptR)
  have hb₄ : s₄.batch (dig b₄.id) = some (.ready t V B keptR) := by simp [s₄, hid]
  have hs₄ : s₄.secrets = C.p := rfl
  have h0 : (kept 0).isSome := (hk₃ 0).2 hH
  have shows := (hP C s₄ 0 hs₄).2.2.2.2.2.2.2.2.2.1
  have sp₄ : party.Batch.spent C.I b₄ = .ok false := by
    obtain ⟨y, e, hy⟩ := ok_of ((shows b₄).2.2.2 t V B keptR c₄)
    cases y with
    | false => exact e
    | true => have := hy.1 rfl 0; simp [keptR] at this; simp [this] at h0
  let I : Finset Attempt := support keptR
  have hI : ∀ a, a ∈ I ↔ (keptR a).isSome := fun a => by simp [I, support]
  have hne : I.Nonempty := ⟨0, (hI 0).2 (by simpa [keptR] using h0)⟩
  have hIt : ∀ a ∈ I, t.Has a := fun a ha => (hk₃ a).1 (by simpa [keptR] using (hI a).1 ha)
  let x := slice (requestBytes (dig b₄.id) I) (fits (request_length_le _ _))
  have e2 : bytes (approval C t).formatted.val = formatted [] [] := bytes_vec _ (fits (by simp [formatted]))
  have fit : bytes x.val = requestBytes (dig b₄.id) I ∧ dig (approval C t).key = C.p.handle ∧
      bytes (approval C t).signers.val = numbers t.signers ∧
      ((bytes (approval C t).formatted.val).head? = some 255 → bytes (approval C t).formatted.val = C.file) := by
    refine ⟨bytes_slice _ _, fixed_arr 64#usize C.p.handle, bytes_vec _ (fits (numbers_length_le t.signers)), fun e => ?_⟩
    rw [e2] at e
    simp [formatted] at e
  have len : (approval C t).formatted.length + 64 ≤ Usize.max := by simp [approval, Witness.vec, formatted]; exact fits (by norm_num)
  have y₅ := step_sign C s₄ 0 hs₄ (by simp [s₄]) hb₄ t.signers I (formatted [] [])
  rw [if_pos ⟨rfl, hne, fun a ha => (hI a).1 ha⟩] at y₅
  obtain ⟨out, e₅, ho⟩ := ok_of ((hP C s₄ 0 hs₄).2.2.2.2.1 b₄ x (approval C t) t V B keptR (by simp [s₄]) hb₄
    (by rw [hb₄]; exact c₄) len |>.1 t.signers I fit)
  rw [e2] at ho
  rcases out with ⟨st₅, m₅⟩ | e'
  swap
  · exfalso; have := ho.1; rw [y₅] at this; simp at this
  obtain ⟨-, id₅, c₅⟩ := ho
  set s₅ := (C.step s₄ 0 (.sign t.signers (dig b₄.id) I (formatted [] []))).2
  have none₅ : (fun a => if a ∈ I then none else keptR a) = (fun _ => none : ByAttempt (Kept C.E)) := by
    funext a; split
    · rfl
    · rename_i h; simpa [hI] using h
  have hb₅ : s₅.batch (dig b₄.id) = some (.ready t V B fun _ => none) := by
    rw [show s₅ = _ from congrArg Prod.snd y₅, ← none₅]; simp
  have hs₅ : s₅.secrets = C.p := by rw [show s₅ = _ from congrArg Prod.snd y₅]; rfl
  set μ := take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ formatted [] [])))
  set view₅ := C.F.hash (.request V I μ)
  set taken : ByAttempt (Kept C.E) := fun a => if a ∈ I then keptR a else none
  have hr₅ : s₅.run 0 = .opened t (dig b₄.id) view₅ μ B taken := by rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [view₅]
  have hopen : ∀ a ∈ support taken, Share.Opens C (dig st₃.batch) B (wOpeners C t taken) a := by
    intro a ha j v hv
    have haI : a ∈ I := by by_contra h; simp [support, taken, h] at ha
    have hH := hIt a haI
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hk₃ a).2 hH)
    by_cases hj : j = C.p.id
    · subst hj
      simp [wOpeners, taken, keptR, hw, h1, haI] at hv
      subst hv
      simp [B, bodies, h1, hw, hH, hc₃ a w (by simp [hw])]
    · by_cases hjS : j ∈ t.signers
      · simp [wOpeners, taken, keptR, hw, hjS, hj, haI] at hv
        subst hv
        simp [B, bodies, hjS, hj, hH]
      · simp [wOpeners, hjS] at hv
  obtain ⟨x₆, st₆, m₆, e₆, c₆, y₆⟩ := share_ok C s₅ 0 hP hs₅ st₅ hr₅ hb₅ c₅
    (shaped_bodies C t _ kept) (fun a v hv => by
      by_cases ha : a ∈ I
      · exact hIt a ha
      · simp [taken, ha] at hv) h1 (by rw [hid]; exact hopen)
  have lv : C.Lucky → st₆.live.val ≠ [] := fun lucky e => by
    rw [y₆, put_run, put_batch, hb₅] at c₆
    obtain ⟨-, _, -, -, -, hf, -⟩ := c₆
    rw [e, List.forall₂_nil_left_iff, entries, List.filterMap_eq_nil_iff] at hf
    have h := hf 0 (List.mem_finRange _)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h0
    have i0 : (0 : Attempt) ∈ I := (hI 0).2 (by simp [keptR, hw])
    have e0 : taken 0 = some w.1 := by simp [taken, keptR, hw, i0]
    have hopen0 := hopen 0 (by simp [support, e0])
    rw [← hid] at hopen0
    rw [Share.live, e0, Option.bind_some, if_pos hopen0, Share.pickAt, value_pickChallenge] at h
    simp only [Option.map_eq_none_iff, chosen, firstGood, List.find?_eq_none] at h
    exact h 0 (List.mem_finRange _) (decide_eq_true (lucky _))
  set s₆ := (C.step s₅ 0 (.openers (wOpeners C t taken))).2
  have hs₆ : s₆.secrets = C.p := by rw [y₆]; exact hs₅
  have hb₆ : s₆.batch (dig b₄.id) = some (.ready t V B fun _ => none) := by rw [y₆]; exact hb₅
  obtain ⟨vw, live, hr₆⟩ : ∃ vw live, s₆.run 0 = .told t (dig b₄.id) vw live := ⟨_, _, by rw [y₆]; exact put_run ..⟩
  let v : ByAttempt (Fin P4) := fun a => (live a).map fun _ => 0
  have hv : On (fun a => (live a).isSome) v := fun a => by simp [v]
  have whole : C.erased b₄ ≠ b₄ := fun e => by
    obtain ⟨string, b, h, -, eb⟩ := c₄
    rw [if_neg fun all => by simpa [keptR, Option.isSome_iff_ne_none.1 h0] using all 0] at eb
    have l : b.signer.share.slots.val.val.length = 6 * 15360 := h.1.2.2.2.2.2.2.2.1.1
    rw [← eb, ← e] at l
    simp [Setting.erased] at l
  have ended (b : party.Batch C.Eng C.Blk C.Att) (eid : b.id = b₄.id) (c : C.Ready b (some (.ready t V B fun _ => none))) :
      party.Batch.spent C.I b = .ok true ∧ C.erased b = b ∧ (∀ o ∈ b.own.val, o.y.val.val = [] ∧ o.opener.val.val = []) ∧
      @party.Batch.open_w C.X _ _ _ C.I b x (approval C t) = .ok (.Err ⟨b, .AttemptUsed⟩) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨y, e, hy⟩ := ok_of ((shows b).2.2.2 t V B _ c)
      rw [e, hy.2 fun _ => rfl]
    · obtain ⟨_, b', -, -, e⟩ := c
      rw [if_pos fun _ => rfl] at e
      rw [e]; rfl
    · obtain ⟨_, b', h, hc, e⟩ := c
      rw [if_pos fun _ => rfl] at e
      intro o ho
      rw [e] at ho
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (show o ∈ b'.own.val from ho)
      have hn' : n < 7 * (t.extra.val + 1) := h.2.2.2.2.1 ▸ hn
      have h56 : n < 56 := by have := t.extra.2; omega
      obtain ⟨o, ho, e⟩ := hc ⟨n, h56⟩ hn' rfl id
      rw [Option.mem_def, List.getElem?_eq_getElem hn, Option.some_inj] at ho
      exact ho ▸ e
    · let s' := s₅.put 0 .idle
      have hb' : s'.batch (dig b.id) = some (.ready t V B fun _ => none) := by rw [eid]; exact hb₅
      have y' := step_sign C s' 0 hs₅ (by simp [s']) hb' t.signers I (formatted [] [])
      rw [if_neg fun h => by obtain ⟨a, ha⟩ := hne; simpa using h.2.2 a ha] at y'
      obtain ⟨out, e, ho⟩ := ok_of ((hP C s' 0 hs₅).2.2.2.2.1 b x (approval C t) t V B _ (by simp [s']) hb'
        (by rw [hb']; exact c) len |>.1 t.signers I (by rw [eid]; exact fit))
      rw [e2, y'] at ho
      rcases out with ⟨st, m⟩ | ⟨b', a'⟩
      · exfalso; have := ho.1; simp [reply] at this
      obtain ⟨-, g1, g2⟩ := ho
      rw [if_neg (by simp), if_pos ⟨hne, hIt⟩] at g2
      simp only at g1 g2
      rw [e, g1, g2]
  obtain ⟨b₅, f₅, i₅, d₅⟩ := ok_of ((hP C s₅ 0 hs₅).2.2.2.2.2.2.2.1.1 st₅ (dig b₄.id) c₅)
  rw [hb₅] at d₅
  obtain ⟨out, e₇, b₇, m₇, rfl, -, i₇, c₇⟩ := ok_of ((hP C s₆ 0 hs₆).2.2.2.2.2.2.1 st₆
    (slice (valuesBytes v) (fits (values_length_le v))) t _ vw live hr₆ c₆ |>.1 v hv (bytes_slice _ _))
  rw [Respond.step_values C s₆ 0 hs₆ v hr₆ hb₆ hv, put_batch, hb₆] at c₇
  obtain ⟨b₈, e₈, i₈, c₈⟩ := ok_of ((hP C s₆ 0 hs₆).2.2.2.2.2.2.2.1.2 st₆ (dig b₄.id) c₆)
  rw [hb₆] at c₈
  have i₆ : st₆.batch.id = b₄.id := by
    rw [hr₆, hb₆] at c₆
    exact dig_inj.1 c₆.2.choose_spec.2.1
  exact ⟨_, st₁, m₁, bytes_slice _ _, e₁, x₂, st₂, m₂, e₂, x₃, st₃, m₃, e₃, x₄, b₄, e₄, sp₄, whole, x, _, st₅, m₅, e₅,
    ⟨b₅, f₅, ended b₅ (i₅.trans id₅) d₅⟩, x₆, st₆, m₆, e₆, lv, ⟨b₈, e₈, ended b₈ (i₈.trans i₆) c₈⟩,
    _, b₇, m₇, e₇, ended b₇ (dig_inj.1 i₇) c₇⟩
end Refine.Graupel.Witness
