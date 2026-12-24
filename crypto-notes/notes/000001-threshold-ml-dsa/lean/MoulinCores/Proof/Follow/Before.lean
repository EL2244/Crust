import MoulinCores.Proof.Follow.Parts

/-! # The run beside corrupt signers, up to the message -/
noncomputable section
namespace MoulinCores.Follow
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
variable {p : Profile} (v : Choices p) (S : Finset p.Party) (R : Vec 6 Fq) (extra : List (Vec 6 Fq))

/-- The batch of the attempt, with the value `R` and further terms. -/
def tryBy : Adversary p Unit := do
  batch v S 2 .attempts
  (List.finRange p.slots).forM fun b => do let _ ← ask (.act 2 (.block 0 b v.named))
  let _ ← ask (.act 2 (.start 0))
  let d ← S.toList.mapM fun j => (·.getD 0) <$> ask (.act 2 (.enter 0 j R 0))
  let _ ← ask (.act 2 (.round 0 (p.total (extra ++ d)) 0 v.named)); all S 2 (.pass · fun _ => v.points)
def firstBy : Adversary p Unit := do makeKit v S; makeNonce v S; tryBy v S R extra
/-- The calls of the vault up to the first entry. -/
def items : OnVault p Unit := do
  call (Ask.kit (0, 0) v.pool); let _ ← call (Ask.nonce (1, 0) v.cover)
  (List.finRange p.slots).forM fun b => call (Ask.block ((2, 0), b) v.named)
/-- The calls of the vault for the attempt. -/
def roundsBy : OnVault p Unit := do
  call (Ask.start (2, 0) (plan v S))
  let d ← S.toList.mapM fun j => call (Ask.enter (2, 0) j R 0)
  call (Ask.round (2, 0) (p.total (extra ++ d)) 0 v.named)

variable {v S} {k : Public} {H : Bytes → Out} {key : Key} {ans : Answers p} {N : Counts} {C : Finset p.Party}
theorem seg_tryBy (ok : p.Ok) (al : Alike key ans) {B : Book p} (q : Quiet k B) (u : Unstarted B) (hr : B.requests = [req v .kits, req v .nonces])
    (hm : B.made = {.nonce (1, 0), .kit (0, 0)}) (hs : B.splits 1 = some fun _ => v.points)
    (hl : ∀ j ∈ hon v C, ((loc B j).status 2 = .idle ∧ (loc B j).status 3 = .idle) ∧ (loc B j).held (.kit (0, 0)) = some .free ∧
      (loc B j).held (.nonce (1, 0)) = some .free)
    (hu : ∑ j ∈ hon v C, v.points.unit j = 1) (hN : 1 ≤ N.tries) :
    ∃ B', Prepared v k C B' ∧ SegBy H ans N C (tryBy v (hon v C) R extra) B B' (do
      (List.finRange p.slots).forM fun b => call (Ask.block ((2, 0), b) v.named)
      roundsBy v (hon v C) R extra) := by
  let G (B : Book p) : Prop := Quiet k B ∧ B.requests = [req v .kits, req v .nonces, req v .attempts] ∧ B.splits 1 = some fun _ => v.points
  let L (s : Status) (h : Hold) (x : Loc p) : Prop := x.status 2 = s ∧ x.held (.kit (0, 0)) = some .free ∧ x.held (.nonce (1, 0)) = some h
  have at2 {B : Book p} (g : G B) : B.requests[2]? = some (req v .attempts) := by rw [g.2.1]; rfl
  obtain ⟨B₁, i₁, s₁⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ B => G B ∧ Unstarted B ∧ B.made = {.nonce (1, 0), .kit (0, 0)}) (L .idle .free) (L .joined (.locked 2)))
    (f := fun j => ask (.act 2 (.join j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      refine ⟨_, ?_, seg_join (g := .attempts) i.1.1.1.1 (at2 i.1.1) hj this.1 fun y h => ?_⟩
      · refine i.next i.1 ?_ fun l hl => ?_
        · simpa [L, loc, Book.setStatus, Book.mark, carries_iff] using this.2.1
        · rw [loc_setStatus _ hl, loc_mark _ hl]
      · rw [(carries_iff y).1 h]; exact ⟨this.2.2, req v .nonces, by rw [i.1.1.2.1]; rfl, rfl, fun _ _ => rfl⟩)
    (B := { B with requests := B.requests ++ [req v .attempts] }) (.start ⟨⟨q, by simp [hr], hs⟩, u, hm⟩ fun j hj => ⟨(hl j hj).1.1, (hl j hj).2⟩)
  obtain ⟨⟨g₁, u₁, m₁⟩, l₁⟩ := i₁.done
  have go {B : Book p} (l : ∀ j ∈ hon v C, L .joined (.locked 2) (loc B j)) : ∀ j ∈ p.signers (req v .attempts).crew \ C, B.status j 2 ≠ .idle :=
    fun j hj => ne_idle (l j (hj)).1 (by simp)
  obtain ⟨B₂, ⟨g₂, u₂, l₂, m₂⟩, s₂⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := fun d B => G B ∧ Unstarted B ∧ (∀ j ∈ hon v C, L .joined (.locked 2) (loc B j)) ∧ ∀ b, .block ((2, 0), b) ∈ B.made ↔ b ∈ d)
    (f := fun b => ask (.act 2 (.block 0 b v.named)) >>= fun _ => pure ()) (g := fun b => call (Ask.block ((2, 0), b) v.named))
    (List.finRange p.slots) []
    (fun d b rest B e i => by
      have nb : b ∉ d := fun h => by
        have n := List.nodup_finRange p.slots
        rw [← List.nil_append (List.finRange _), e, List.nodup_append] at n
        exact n.2.2 b h b (by simp) rfl
      have s : Seg H key N C (ask (.act 2 (.block 0 b v.named))) B { B with made := insert (.block ((2, 0), b)) B.made }
          (some <$> call (Ask.block ((2, 0), b) v.named)) := by
        refine .one ?_
        rw [step_act i.1.1.1 (at2 i.1), Book.act]
        exact (if_pos ⟨go i.2.2.1, (new_attempts _).2 ⟨b, rfl⟩, fun h => nb ((i.2.2.2 b).1 h)⟩).trans (by simp only [Functor.map_map])
      refine ⟨{ B with made := insert (.block ((2, 0), b)) B.made }, ⟨i.1, i.2.1, i.2.2.1, fun b' => ?_⟩, ?_⟩
      · simp [i.2.2.2 b', or_comm]
      · simpa only [bind_map_left, bind_pure_unit] using s.bind fun _ => Seg.pure () _)
    (B := B₁) ⟨g₁, u₁, l₁, fun b => by simp [m₁]⟩
  replace m₂ (b) : .block ((2, 0), b) ∈ B₂.made := (m₂ b).2 (by simp)
  have s₃ : SegBy H ans N C (ask (.act 2 (.start 0))) B₂ { B₂ with started := insert (2, 0) B₂.started, tries := B₂.tries + 1 }
      (some <$> call (Ask.start (2, 0) (plan v (hon v C)))) := by
    refine .one ?_
    rw [step_act g₂.1.1 (at2 g₂), Book.act]
    refine (if_pos ⟨go l₂, rfl, Nat.one_pos, by simp [u₂.1], by rw [u₂.2.2.2]; exact hN, fun b => m₂ b⟩).trans ?_
    simp only [Functor.map_map]
    refine congrArg (fun π => (fun r : Unit => (some r, _)) <$> vault (p := p) (.start (2, 0) π)) ?_
    simp only [req, g₂.2.2]; rfl
  obtain ⟨B₄, ⟨g₄, l₄, m₄, st₄, ro₄, en₄⟩, s₄⟩ := SegBy.mapM (H := H) (ans := ans) (N := N) (C := C)
    (Inv := fun d B => G B ∧ (∀ j ∈ hon v C, L .joined (.locked 2) (loc B j)) ∧ (∀ b, .block ((2, 0), b) ∈ B.made) ∧ (2, 0) ∈ B.started ∧
      (2, 0) ∉ B.rounded ∧ B.entered (2, 0) = d.toFinset)
    (f := fun j => (·.getD 0) <$> ask (.act 2 (.enter 0 j R 0))) (g := fun j => call (Ask.enter (2, 0) j R 0)) (hon v C).toList []
    (fun d j rest B e ⟨g, l, m, i⟩ => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have s : SegBy H ans N C (ask (.act 2 (.enter 0 j R 0))) B { B with entered := update B.entered (2, 0) (insert j (B.entered (2, 0))) }
          (some <$> call (Ask.enter (2, 0) j R 0)) := by
        refine .one ?_
        rw [step_act g.1.1 (at2 g), Book.act]
        exact (if_pos ⟨ne_idle (l j hj).1 (by simp), i.1, by simpa [i.2.2] using hd⟩).trans (by simp only [Functor.map_map])
      refine ⟨{ B with entered := update B.entered (2, 0) (insert j (B.entered (2, 0))) }, ⟨g, l, m, i.1, i.2.1, by simp [i.2.2]⟩, ?_⟩
      simpa only [Functor.map_map, Option.getD_some, id_map'] using s.map (·.getD 0))
    (B := { B₂ with started := insert (2, 0) B₂.started, tries := B₂.tries + 1 })
    ⟨g₂, l₂, m₂, by simp, by simp [u₂.2.1], by simp [u₂.2.2.1]⟩
  have s₅ (d : List (Vec 6 Fq)) : SegBy H ans N C (ask (.act 2 (.round 0 (p.total d) 0 v.named))) B₄
      { B₄ with rounded := insert (2, 0) B₄.rounded } (some <$> call (Ask.round (2, 0) (p.total d) 0 v.named)) := by
    refine .one ?_
    rw [step_act g₄.1.1 (at2 g₄), Book.act]
    exact (if_pos ⟨st₄, by simpa [req] using en₄, ro₄, (cells p d).1⟩).trans (by simp only [Functor.map_map])
  obtain ⟨B₆, i₆, s₆⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ B => G B ∧ (∀ b, .block ((2, 0), b) ∈ B.made) ∧ (2, 0) ∈ B.rounded) (L .joined (.locked 2))
      fun x => x.status 2 = .passed ∧ x.held (.kit (0, 0)) = some .free ∧ x.held (.nonce (1, 0)) = some (.bound (2, 0)) ∧
        (∀ b, x.held (.block ((2, 0), b)) = some (.bound (2, 0))) ∧ x.phase (2, 0) = some (.ready, { msg := [] }))
    (f := fun j => ask (.act 2 (.pass j fun _ => v.points)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      have g := i.1.1
      have hb : (none : Option Name).getD (2, 0) = (2, 0) := rfl
      refine ⟨_, ?_, seg_pass' (r := reqOn v none) ⟨rfl, rfl⟩ g.1.1 (at2 g) this.1 (fun l hl => ?_) g.1.2.1
        (fun y h => ?_) (fun _ => i.1.2.2) hu⟩
      · refine i.next ⟨⟨g.1, g.2.1, by simpa using g.2.2⟩, i.1.2⟩ ?_ fun l hl => loc_pass _ hl _ _
        have h2 := this.2; simp only [loc] at h2
        have whole : (reqOn v none).program = .attempts ∧ 0 < (reqOn v none).size ∧
            ∀ y, (reqOn v none).Names 2 0 y → (reqOn v none).New 2 y ∨ B.held j y = some (.locked 2) :=
          ⟨rfl, Nat.one_pos, fun y hy => ((names_on hb 0 y).1 hy).2.elim (fun e => .inr (e ▸ h2.2)) fun ⟨b, e⟩ =>
            .inl ((new_on hb y).2 ⟨rfl, b, e⟩)⟩
        have bound (y : Item p) (hy : (reqOn v none).Names 2 0 y) : (B.pass 2 (reqOn v none) j).held j y = some (.bound (2, 0)) := by
          simp only [Book.pass, update_self]
          rw [dif_pos ⟨0, whole, hy⟩]
          congr 3
          exact ((names_on hb _ y).1 (Exists.choose_spec (p := fun i => _ ∧ (reqOn v none).Names 2 i y) _).2).1
        refine ⟨by simp [loc, Book.pass, Book.setStatus], ?_, bound _ ((names_on hb _ _).2 ⟨rfl, .inl rfl⟩),
          fun b => bound _ ((names_on hb _ _).2 ⟨rfl, .inr ⟨b, rfl⟩⟩), ?_⟩
        · simp [loc, Book.pass, names_on hb, new_on hb, h2.1]
        · simp only [loc, Book.pass, update_self]; exact if_pos ⟨trivial, whole⟩
      · exact (i.either l hl).elim (fun h => ne_idle h.1 (by simp)) fun h => ne_idle h.1 (by simp)
      · obtain ⟨-, b, rfl⟩ := (new_on hb y).1 h; exact i.1.2.1 b)
    (B := { B₄ with rounded := insert (2, 0) B₄.rounded }) (.start ⟨g₄, m₄, by simp⟩ l₄)
  obtain ⟨g₆, l₆⟩ := i₆.done
  rw [forM_pure] at s₁ s₆
  refine ⟨B₆, ⟨g₆.1.1, g₆.1.2.1, fun j hj => (l₆ j hj).2⟩, ?_⟩
  have t₁ := SegBy.of ok al ((seg_propose (req v .attempts) B).skip s₁) (calm_batch v (hon v C) 2 .attempts) (.pure _)
  have t₂ := SegBy.of ok al s₂ (.forM (fun b => (calm_ask (x := .act 2 (.block 0 b v.named)) fun h => h).bind fun _ => .pure _) _)
    (.forM (fun b => .call fun h => h) _)
  have t₆ := SegBy.of ok al s₆ (calm_all (hon v C) 2 (x := (.pass · fun _ => v.points)) fun _ h => h) (.pure _)
  have : SegBy H ans N C (tryBy v (hon v C) R extra) B B₆ _ :=
    t₁.bind fun _ => t₂.bind fun _ => s₃.bind fun _ => s₄.bind fun d => (s₅ (extra ++ d)).bind fun _ => t₆
  simpa only [roundsBy, bind_map_left, pure_bind, bind_pure_unit] using this

theorem seg_firstBy (ok : p.Ok) (al : Alike key ans) (hu : ∑ j ∈ hon v C, v.points.unit j = 1) (ne : (hon v C).Nonempty) (hN : 1 ≤ N.tries) :
    ∃ B', Prepared v k C B' ∧ SegBy H ans N C (firstBy v (hon v C) R extra) { key := some k, keyed := True } B'
      (items v >>= fun _ => roundsBy v (hon v C) R extra) := by
  obtain ⟨B₁, s₁, q₁, u₁, r₁, m₁, p₁, l₁⟩ := seg_makeKit (H := H) (key := key) (N := N) (C := C) (k := k) (B := { key := some k, keyed := True })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hu
  obtain ⟨B₂, s₂, q₂, u₂, r₂, m₂, p₂, l₂⟩ := seg_makeNonce (H := H) (key := key) (N := N) (C := C) q₁ u₁ r₁ m₁ p₁ l₁ hu ne
  obtain ⟨B₃, h₃, s₃⟩ := seg_tryBy R extra (H := H) (N := N) ok al q₂ u₂ r₂ m₂ p₂ l₂ hu hN
  refine ⟨B₃, h₃, ?_⟩
  have t₁ := SegBy.of ok al s₁ (by
    unfold makeKit; exact (calm_batch ..).bind fun _ => (calm_ask (x := .act 0 (.kit 0 v.pool)) fun h => h).bind fun _ => calm_all _ _ fun _ h => h) (.call fun h => h)
  have t₂ := SegBy.of ok al s₂ (by
    unfold makeNonce; exact (calm_batch ..).bind fun _ => (calm_ask (x := .act 1 (.nonce 0 v.cover)) fun h => h).bind fun _ => calm_all _ _ fun _ h => h)
    ((All.call fun h => h).bind fun _ => .pure _)
  have : SegBy H ans N C (firstBy v (hon v C) R extra) _ B₃ _ := t₁.bind fun _ => t₂.bind fun _ => s₃
  simpa only [items, LawfulMonad.bind_assoc, pure_bind] using this

end MoulinCores.Follow
