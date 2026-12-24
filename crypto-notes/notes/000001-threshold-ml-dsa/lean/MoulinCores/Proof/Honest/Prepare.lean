import MoulinCores.Proof.Honest.Segments
import MoulinCores.Proof.Honest.Format

/-! # The honest run up to the message -/
noncomputable section
namespace MoulinCores.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} (v : Choices p)

def req (g : Program) : Request p := ⟨g, v.crew, 1, fun _ => (1, 0), fun _ _ => none⟩
def reqOn (carried : Option Name) : Request p := ⟨.attempts, v.crew, 1, fun _ => (1, 0), fun _ _ => carried⟩
/-- A request for one attempt, with the carried block or `none` in each slot. -/
def reqAt (carried : p.Slot → Option Name) : Request p := ⟨.attempts, v.crew, 1, fun _ => (1, 0), fun _ => carried⟩
abbrev crew : Finset p.Party := p.signers v.crew
/-- The honest signers. -/
abbrev hon (C : Finset p.Party) : Finset p.Party := p.signers v.crew \ C
section
variable (S : Finset p.Party)
def all (n : ℕ) (x : p.Party → Act p) : Adversary p Unit := S.toList.forM fun j => do let _ ← ask (.act n (x j))
def batch (n : ℕ) (g : Program) : Adversary p Unit := do ask (.propose (req v g)); all S n .join
def makeKit : Adversary p Unit := do batch v S 0 .kits; let _ ← ask (.act 0 (.kit 0 v.pool)); all S 0 (.pass · fun _ => v.points)
def makeNonce : Adversary p Unit := do batch v S 1 .nonces; let _ ← ask (.act 1 (.nonce 0 v.cover)); all S 1 (.pass · fun _ => v.points)
def roundOn (n : ℕ) : Adversary p (List (Vec 6 Fq)) := do
  let _ ← ask (.act n (.start 0))
  let d ← S.toList.mapM fun j => (·.getD 0) <$> ask (.act n (.enter 0 j 0 0))
  let _ ← ask (.act n (.round 0 (p.total d) 0 v.named)); all S n (.pass · fun _ => v.points)
  pure d
def makeTry : Adversary p (List (Vec 6 Fq)) := do
  batch v S 2 .attempts
  (List.finRange p.slots).forM fun b => do let _ ← ask (.act 2 (.block 0 b v.named))
  roundOn v S 2
end
/-- The plan of the one attempt. -/
def plan (S : Finset p.Party := crew v) (born : p.Slot → Name := fun _ => (2, 0)) : Plan p := ⟨S, (1, 0), v.points, born⟩
/-- The calls of the vault for the attempt of batch `n`. -/
def rounds (n : ℕ) (S : Finset p.Party := crew v) (born : p.Slot → Name := fun _ => (2, 0)) : OnVault p (List (Vec 6 Fq)) := do
  call (Ask.start (n, 0) (plan v S born))
  let d ← S.toList.mapM fun j => call (Ask.enter (n, 0) j 0 0)
  call (Ask.round (n, 0) (p.total d) 0 v.named)
  pure d
/-- The calls of the vault before the message. They give the terms `d_j`. -/
def prepare (S : Finset p.Party := crew v) : OnVault p (List (Vec 6 Fq)) := do
  call (Ask.kit (0, 0) v.pool); let _ ← call (Ask.nonce (1, 0) v.cover)
  (List.finRange p.slots).forM fun b => call (Ask.block ((2, 0), b) v.named)
  call (Ask.start (2, 0) (plan v S))
  let d ← S.toList.mapM fun j => call (Ask.enter (2, 0) j 0 0)
  call (Ask.round (2, 0) (p.total d) 0 v.named)
  pure d

variable (k : Public)
/-- Nothing has happened after a message. -/
def Quiet (B : Book p) : Prop := B.key = some k ∧ B.spoiled = ∅ ∧ B.tops = (fun _ _ => none) ∧ B.opens = (fun _ _ _ => none) ∧
  B.releases = (fun _ _ => none) ∧ B.asked = ∅ ∧ B.tests = 0
/-- No attempt has started. -/
def Unstarted (B : Book p) : Prop := B.started = ∅ ∧ B.rounded = ∅ ∧ B.entered = (fun _ => ∅) ∧ B.tries = 0
/-- The book at the message. -/
def Prepared (C : Finset p.Party) (B : Book p) : Prop := Quiet k B ∧ B.requests = [req v .kits, req v .nonces, req v .attempts] ∧ ∀ j ∈ hon v C,
  (loc B j).held (.kit (0, 0)) = some .free ∧ (loc B j).held (.nonce (1, 0)) = some (.bound (2, 0)) ∧
  (∀ b, (loc B j).held (.block ((2, 0), b)) = some (.bound (2, 0))) ∧ (loc B j).phase (2, 0) = some (.ready, { msg := [] })

variable {v k} {H : Bytes → Out} {key : Key} {N : Counts} {C : Finset p.Party}
theorem seg_propose (r : Request p) (B : Book p) :
    Seg H key N C (ask (.propose r)) B { B with requests := B.requests ++ [r] } (pure ()) := .quiet rfl
/-- A request of size one for the crew. -/
def One (v : Choices p) (r : Request p) : Prop := r.crew = v.crew ∧ r.size = 1
theorem names_one {r : Request p} (o : One v r) {n i i' : ℕ} {y : Item p} (h : r.Names n i y) (h' : r.Names n i' y) : i = i' := by
  have := h.1; have := h'.1; have := o.2; omega
theorem seg_join' {B : Book p} {n : ℕ} {r : Request p} (o : One v r) {j : p.Party} (hk : B.key = some k) (hr : B.requests[n]? = some r)
    (hj : j ∈ hon v C) (hs : B.status j n = .idle) (hc : ∀ y, r.Carries y → B.Free j v.crew y) :
    Seg H key N C (ask (.act n (.join j)) >>= fun _ => pure ()) B ((B.mark j r.Carries (.locked n)).setStatus j n .joined) (pure ()) := by
  refine Seg.skip (a := some ()) (.quiet ?_) (.pure _ _)
  rw [step_act hk hr, Book.act]
  exact if_pos ⟨o.1 ▸ hj, hs, fun _ _ _ => names_one o, o.1 ▸ hc⟩
theorem seg_pass' {B : Book p} {n : ℕ} {r : Request p} (o : One v r) {j : p.Party} (hk : B.key = some k) (hr : B.requests[n]? = some r)
    (hs : B.status j n = .joined) (go : ∀ l ∈ hon v C, B.status l n ≠ .idle) (sp : B.spoiled = ∅) (hm : ∀ y, r.New n y → y ∈ B.made)
    (ro : r.program = .attempts → (n, 0) ∈ B.rounded) (hu : ∑ j ∈ hon v C, v.points.unit j = 1) :
    Seg H key N C (ask (.act n (.pass j fun _ => v.points)) >>= fun _ => pure ()) B
      { B.pass n r j with splits := update B.splits n (some ((B.splits n).getD fun _ => v.points)) } (pure ()) := by
  refine Seg.skip (a := some ()) (.quiet ?_) (.pure _ _)
  rw [step_act hk hr, Book.act]
  refine if_pos ⟨hs, o.1 ▸ go, by simp [sp], hm, fun e i hi => ?_, fun _ _ _ => o.1 ▸ hu⟩
  obtain rfl : i = 0 := by simpa [o.2] using hi
  exact ro e
theorem seg_join {B : Book p} {n : ℕ} {g : Program} {j : p.Party} (hk : B.key = some k) (hr : B.requests[n]? = some (req v g))
    (hj : j ∈ hon v C) (hs : B.status j n = .idle) (hc : ∀ y, (req v g).Carries y → B.Free j v.crew y) :
    Seg H key N C (ask (.act n (.join j)) >>= fun _ => pure ()) B ((B.mark j (req v g).Carries (.locked n)).setStatus j n .joined) (pure ()) :=
  seg_join' ⟨rfl, rfl⟩ hk hr hj hs hc
theorem seg_pass {B : Book p} {n : ℕ} {g : Program} {j : p.Party} (hk : B.key = some k) (hr : B.requests[n]? = some (req v g))
    (hs : B.status j n = .joined) (go : ∀ l ∈ hon v C, B.status l n ≠ .idle) (sp : B.spoiled = ∅) (hm : ∀ y, (req v g).New n y → y ∈ B.made)
    (ro : g = .attempts → (n, 0) ∈ B.rounded) (hu : ∑ j ∈ hon v C, v.points.unit j = 1) :
    Seg H key N C (ask (.act n (.pass j fun _ => v.points)) >>= fun _ => pure ()) B
      { B.pass n (req v g) j with splits := update B.splits n (some ((B.splits n).getD fun _ => v.points)) } (pure ()) :=
  seg_pass' ⟨rfl, rfl⟩ hk hr hs go sp hm ro hu

theorem not_carries {g : Program} (hg : g ≠ .attempts) (y : Item p) : ¬ (req v g).Carries y := fun h => hg h.1
theorem carries_iff (y : Item p) : (req v .attempts).Carries y ↔ y = .nonce (1, 0) := by simp [Request.Carries, req]
theorem new_kits (y : Item p) : (req v .kits).New 0 y ↔ y = .kit (0, 0) := by simp [Request.New, req]
theorem new_nonces (y : Item p) : (req v .nonces).New 1 y ↔ y = .nonce (1, 0) := by simp [Request.New, req]
theorem new_attempts (y : Item p) : (req v .attempts).New 2 y ↔ ∃ b, y = .block ((2, 0), b) := by simp [Request.New, req]

theorem seg_makeKit {B : Book p} (q : Quiet k B) (u : Unstarted B) (hr : B.requests = []) (hm : B.made = ∅) (hs : B.splits = fun _ => none)
    (hl : ∀ j n, B.status j n = .idle) (hh : ∀ j y, B.held j y = none) (hu : ∑ j ∈ hon v C, v.points.unit j = 1) :
    ∃ B', Seg H key N C (makeKit v (hon v C)) B B' (call (Ask.kit (0, 0) v.pool)) ∧ Quiet k B' ∧ Unstarted B' ∧ B'.requests = [req v .kits] ∧
      B'.made = {.kit (0, 0)} ∧ B'.splits 1 = none ∧ ∀ j ∈ hon v C, (loc B' j).status 1 = .idle ∧ ((loc B' j).status 2 = .idle ∧ (loc B' j).status 3 = .idle) ∧
        (loc B' j).held (.kit (0, 0)) = some .free := by
  let G (m : Set (Item p)) (B : Book p) : Prop := Quiet k B ∧ Unstarted B ∧ B.requests = [req v .kits] ∧ B.made = m ∧ B.splits 1 = none
  let L (s : Status) (x : Loc p) : Prop := x.status 0 = s ∧ x.status 1 = .idle ∧ x.status 2 = .idle ∧ x.status 3 = .idle
  obtain ⟨B₁, i₁, s₁⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C) (Inv := Round (hon v C) (fun _ => G ∅) (L .idle) (L .joined))
    (f := fun j => ask (.act 0 (.join j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      refine ⟨_, ?_, seg_join (g := .kits) i.1.1.1 (by rw [i.1.2.2.1]; rfl) hj this.1 fun y h => absurd h (not_carries (by simp) y)⟩
      refine i.next i.1 ?_ fun l hl => ?_
      · simpa [L, loc, Book.setStatus, Book.mark] using this.2
      · rw [loc_setStatus _ hl, loc_mark _ hl])
    (B := { B with requests := B.requests ++ [req v .kits] }) (.start ⟨q, u, by simp [hr], hm, by simp [hs]⟩ fun l _ => ⟨hl _ _, hl _ _, hl _ _, hl _ _⟩)
  obtain ⟨g₁, l₁⟩ := i₁.done
  have s₂ : Seg H key N C (ask (.act 0 (.kit 0 v.pool))) B₁ { B₁ with made := insert (.kit (0, 0)) B₁.made } (some <$> call (Ask.kit (0, 0) v.pool)) := by
    refine .one ?_
    rw [step_act g₁.1.1 (by rw [g₁.2.2.1]; rfl), Book.act]
    refine (if_pos ⟨fun j hj => ?_, (new_kits _).2 rfl, by simp [g₁.2.2.2.1]⟩).trans (by simp only [Functor.map_map])
    have := (l₁ j (hj)).1; simp only [loc] at this; simp [this]
  obtain ⟨B₃, i₃, s₃⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ => G {.kit (0, 0)}) (L .joined) fun x => L .passed x ∧ x.held (.kit (0, 0)) = some .free)
    (f := fun j => ask (.act 0 (.pass j fun _ => v.points)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      refine ⟨_, ?_, seg_pass (g := .kits) i.1.1.1 (by rw [i.1.2.2.1]; rfl) this.1 (fun l hl => ?_) i.1.1.2.1 (fun y h => ?_) (by simp) hu⟩
      · refine i.next ⟨i.1.1, i.1.2.1, i.1.2.2.1, i.1.2.2.2.1, by simpa using i.1.2.2.2.2⟩ ?_ fun l hl => loc_pass _ hl _ _
        refine ⟨by simpa [L, loc, Book.pass, Book.setStatus] using this.2, ?_⟩
        simp [loc, Book.pass, new_kits, show (req v .kits).program = .kits from rfl]
      · rcases i.either l hl with h | h
        · have := h.1; simp only [loc] at this; simp [this]
        · have := h.1.1; simp only [loc] at this; simp [this]
      · rw [i.1.2.2.2.1, (new_kits y).1 h]; rfl)
    (B := { B₁ with made := insert (.kit (0, 0)) B₁.made })
    (.start ⟨g₁.1, g₁.2.1, g₁.2.2.1, by simp [g₁.2.2.2.1], g₁.2.2.2.2⟩ l₁)
  obtain ⟨g₃, l₃⟩ := i₃.done
  rw [forM_pure] at s₁ s₃
  refine ⟨B₃, ?_, g₃.1, g₃.2.1, g₃.2.2.1, g₃.2.2.2.1, g₃.2.2.2.2, fun j hj => ⟨(l₃ j hj).1.2.1, (l₃ j hj).1.2.2, (l₃ j hj).2⟩⟩
  have : Seg H key N C (makeKit v (hon v C)) B B₃ _ := ((seg_propose (req v .kits) B).skip s₁).skip (s₂.bind fun _ => s₃)
  simpa only [bind_map_left, bind_pure_unit] using this

theorem ne_idle {x : Loc p} {n : ℕ} {s : Status} (h : x.status n = s) (hs : s ≠ .idle) : x.status n ≠ .idle := h ▸ hs

theorem seg_makeNonce {B : Book p} (q : Quiet k B) (u : Unstarted B) (hr : B.requests = [req v .kits]) (hm : B.made = {.kit (0, 0)})
    (hs : B.splits 1 = none) (hl : ∀ j ∈ hon v C, (loc B j).status 1 = .idle ∧ ((loc B j).status 2 = .idle ∧ (loc B j).status 3 = .idle) ∧
      (loc B j).held (.kit (0, 0)) = some .free) (hu : ∑ j ∈ hon v C, v.points.unit j = 1) (ne : (hon v C).Nonempty) :
    ∃ B', Seg H key N C (makeNonce v (hon v C)) B B' (call (Ask.nonce (1, 0) v.cover) >>= fun _ => pure ()) ∧ Quiet k B' ∧ Unstarted B' ∧
      B'.requests = [req v .kits, req v .nonces] ∧ B'.made = {.nonce (1, 0), .kit (0, 0)} ∧ B'.splits 1 = some (fun _ => v.points) ∧
      ∀ j ∈ hon v C, ((loc B' j).status 2 = .idle ∧ (loc B' j).status 3 = .idle) ∧ (loc B' j).held (.kit (0, 0)) = some .free ∧
        (loc B' j).held (.nonce (1, 0)) = some .free := by
  let G (m : Set (Item p)) (B : Book p) : Prop := Quiet k B ∧ Unstarted B ∧ B.requests = [req v .kits, req v .nonces] ∧ B.made = m
  let L (s : Status) (x : Loc p) : Prop := x.status 1 = s ∧ (x.status 2 = .idle ∧ x.status 3 = .idle) ∧ x.held (.kit (0, 0)) = some .free
  obtain ⟨B₁, i₁, s₁⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ B => G {.kit (0, 0)} B ∧ B.splits 1 = none) (L .idle) (L .joined))
    (f := fun j => ask (.act 1 (.join j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      refine ⟨_, ?_, seg_join (g := .nonces) i.1.1.1.1 (by rw [i.1.1.2.2.1]; rfl) hj this.1 fun y h => absurd h (not_carries (by simp) y)⟩
      refine i.next i.1 ?_ fun l hl => ?_
      · simpa [L, loc, Book.setStatus, Book.mark, not_carries] using this.2
      · rw [loc_setStatus _ hl, loc_mark _ hl])
    (B := { B with requests := B.requests ++ [req v .nonces] }) (.start ⟨⟨q, u, by simp [hr], hm⟩, hs⟩ hl)
  obtain ⟨⟨g₁, sp₁⟩, l₁⟩ := i₁.done
  have s₂ : Seg H key N C (ask (.act 1 (.nonce 0 v.cover))) B₁ { B₁ with made := insert (.nonce (1, 0)) B₁.made }
      (some <$> call (Ask.nonce (1, 0) v.cover)) := by
    refine .one ?_
    rw [step_act g₁.1.1 (by rw [g₁.2.2.1]; rfl), Book.act]
    refine (if_pos ⟨fun j hj => ?_, (new_nonces _).2 rfl, by simp [g₁.2.2.2]⟩).trans (by simp only [Functor.map_map])
    exact ne_idle (l₁ j (hj)).1 (by simp)
  obtain ⟨B₃, i₃, s₃⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun d B => G {.nonce (1, 0), .kit (0, 0)} B ∧ B.splits 1 = if d = [] then none else some fun _ => v.points)
      (L .joined) fun x => L .passed x ∧ x.held (.nonce (1, 0)) = some .free)
    (f := fun j => ask (.act 1 (.pass j fun _ => v.points)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      refine ⟨_, ?_, seg_pass (g := .nonces) i.1.1.1.1 (by rw [i.1.1.2.2.1]; rfl) this.1 (fun l hl => ?_) i.1.1.1.2.1 (fun y h => ?_) (by simp) hu⟩
      · refine i.next ⟨i.1.1, ?_⟩ ?_ fun l hl => loc_pass _ hl _ _
        · simp only [update_self, i.1.2]; split_ifs <;> simp_all
        · have h2 := this.2; simp only [loc] at h2
          simp [L, loc, Book.pass, Book.setStatus, new_nonces, show (req v .nonces).program = .nonces from rfl, h2.1.1, h2.1.2, h2.2]
      · exact (i.either l hl).elim (fun h => ne_idle h.1 (by simp)) fun h => ne_idle h.1.1 (by simp)
      · rw [i.1.1.2.2.2, (new_nonces y).1 h]; simp)
    (B := { B₁ with made := insert (.nonce (1, 0)) B₁.made })
    (.start ⟨⟨g₁.1, g₁.2.1, g₁.2.2.1, by simp [g₁.2.2.2]⟩, sp₁⟩ l₁)
  obtain ⟨⟨g₃, sp₃⟩, l₃⟩ := i₃.done
  rw [forM_pure] at s₁ s₃
  rw [if_neg (by simpa using ne.ne_empty)] at sp₃
  refine ⟨B₃, ?_, g₃.1, g₃.2.1, g₃.2.2.1, g₃.2.2.2, sp₃, fun j hj => ⟨(l₃ j hj).1.2.1, (l₃ j hj).1.2.2, (l₃ j hj).2⟩⟩
  have : Seg H key N C (makeNonce v (hon v C)) B B₃ _ := ((seg_propose (req v .nonces) B).skip s₁).skip (s₂.bind fun _ => s₃)
  simpa only [bind_map_left] using this

theorem names_on {n : ℕ} {cd : Option Name} (hb : cd.getD (n, 0) = (2, 0)) (i : ℕ) (y : Item p) :
    (reqOn v cd).Names n i y ↔ i = 0 ∧ (y = .nonce (1, 0) ∨ ∃ b, y = .block ((2, 0), b)) := by
  simp only [Request.Names, reqOn, Request.blockAt, Nat.lt_one_iff]
  exact and_congr_right fun h => by rw [h, hb]
theorem new_on {n : ℕ} {cd : Option Name} (hb : cd.getD (n, 0) = (2, 0)) (y : Item p) :
    (reqOn v cd).New n y ↔ cd = none ∧ ∃ b, y = .block ((2, 0), b) := by
  cases cd with
  | none => simp [Request.New, reqOn, show ((n, 0) : Name) = (2, 0) from hb]
  | some a => simp [Request.New, reqOn]

theorem names_at {n : ℕ} {cs : p.Slot → Option Name} (i : ℕ) (y : Item p) :
    (reqAt v cs).Names n i y ↔ i = 0 ∧ (y = .nonce (1, 0) ∨ ∃ b, y = .block ((cs b).getD (n, 0), b)) := by
  simp only [Request.Names, reqAt, Request.blockAt, Nat.lt_one_iff]
  exact and_congr_right fun h => by rw [h]
theorem new_at {n : ℕ} {cs : p.Slot → Option Name} (y : Item p) : (reqAt v cs).New n y ↔ ∃ b, cs b = none ∧ y = .block ((n, 0), b) := by
  simp [Request.New, reqAt]
theorem carries_at {cs : p.Slot → Option Name} (y : Item p) :
    (reqAt v cs).Carries y ↔ y = .nonce (1, 0) ∨ ∃ b a, cs b = some a ∧ y = .block (a, b) := by simp [Request.Carries, reqAt]

/-- The fields that start, entries, rounding and pass of the attempt of batch `n` leave. -/
def Kept (n : ℕ) (B₀ B : Book p) : Prop := (B.key = B₀.key ∧ B.spoiled = B₀.spoiled ∧ B.tops = B₀.tops ∧ B.opens = B₀.opens ∧
  B.releases = B₀.releases ∧ B.asked = B₀.asked ∧ B.tests = B₀.tests) ∧ B.requests = B₀.requests ∧ B.made = B₀.made ∧ B.signed = B₀.signed ∧
  B.splits 1 = B₀.splits 1 ∧ (∀ a, a ≠ (n, 0) → (a ∈ B.started ↔ a ∈ B₀.started) ∧ (a ∈ B.rounded ↔ a ∈ B₀.rounded) ∧ B.entered a = B₀.entered a) ∧
  B.tries ≤ B₀.tries + 1 ∧ ∀ j m, m ≠ n → B.status j m = B₀.status j m

theorem seg_roundAt {n : ℕ} {cs : p.Slot → Option Name} (hn : n ≠ 1) {B₀ : Book p} (hk : B₀.key = some k)
    (hr : B₀.requests[n]? = some (reqAt v cs)) (sp : B₀.spoiled = ∅) (hs : B₀.splits 1 = some fun _ => v.points)
    (hm : ∀ b, .block ((cs b).getD (n, 0), b) ∈ B₀.made) (st : (n, 0) ∉ B₀.started) (ro : (n, 0) ∉ B₀.rounded) (en : B₀.entered (n, 0) = ∅)
    (hN : B₀.tries < N.tries) (hu : ∑ j ∈ hon v C, v.points.unit j = 1)
    (hl : ∀ j ∈ hon v C, (loc B₀ j).status n = .joined ∧ (loc B₀ j).held (.kit (0, 0)) = some .free ∧
      (loc B₀ j).held (.nonce (1, 0)) = some (.locked n) ∧ (∀ b a, cs b = some a → (loc B₀ j).held (.block (a, b)) = some (.locked n))) :
    ∃ B', Seg H key N C (roundOn v (hon v C) n) B₀ B' (rounds v n (hon v C) fun b => (cs b).getD (n, 0)) ∧ Kept n B₀ B' ∧ ∀ j ∈ hon v C,
      (loc B' j).held (.kit (0, 0)) = some .free ∧ (loc B' j).held (.nonce (1, 0)) = some (.bound (n, 0)) ∧
      (∀ b, (loc B' j).held (.block ((cs b).getD (n, 0), b)) = some (.bound (n, 0))) ∧ (loc B' j).phase (n, 0) = some (.ready, { msg := [] }) := by
  let L (x : Loc p) : Prop := x.status n = .joined ∧ x.held (.kit (0, 0)) = some .free ∧ x.held (.nonce (1, 0)) = some (.locked n) ∧
    (∀ b a, cs b = some a → x.held (.block (a, b)) = some (.locked n))
  have go {B : Book p} (l : ∀ j ∈ hon v C, L (loc B j)) : ∀ j ∈ p.signers (reqAt v cs).crew \ C, B.status j n ≠ .idle :=
    fun j hj => ne_idle (l j (hj)).1 (by simp)
  have s₃ : Seg H key N C (ask (.act n (.start 0))) B₀ { B₀ with started := insert (n, 0) B₀.started, tries := B₀.tries + 1 }
      (some <$> call (Ask.start (n, 0) (plan v (hon v C) fun b => (cs b).getD (n, 0)))) := by
    refine .one ?_
    rw [step_act hk hr, Book.act]
    refine (if_pos ⟨go hl, rfl, Nat.one_pos, st, hN, hm⟩).trans ?_
    simp only [Functor.map_map]
    refine congrArg (fun π => (fun r : Unit => (some r, _)) <$> vault (p := p) (.start (n, 0) π)) ?_
    simp only [reqAt, hs]; rfl
  obtain ⟨B₄, ⟨g₄, l₄, st₄, ro₄, en₄⟩, s₄⟩ := Seg.mapM (H := H) (key := key) (N := N) (C := C)
    (Inv := fun d B => Kept n B₀ B ∧ (∀ j ∈ hon v C, L (loc B j)) ∧ (n, 0) ∈ B.started ∧ (n, 0) ∉ B.rounded ∧ B.entered (n, 0) = d.toFinset)
    (f := fun j => (·.getD 0) <$> ask (.act n (.enter 0 j 0 0))) (g := fun j => call (Ask.enter (n, 0) j 0 0)) (hon v C).toList []
    (fun d j rest B e ⟨g, l, i⟩ => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have s : Seg H key N C (ask (.act n (.enter 0 j 0 0))) B { B with entered := update B.entered (n, 0) (insert j (B.entered (n, 0))) }
          (some <$> call (Ask.enter (n, 0) j 0 0)) := by
        refine .one ?_
        rw [step_act (g.1.1.trans hk) (g.2.1 ▸ hr), Book.act]
        exact (if_pos ⟨fun e => Status.noConfusion ((l j hj).1.symm.trans e), i.1, by simpa [i.2.2] using hd⟩).trans (by simp only [Functor.map_map])
      refine ⟨{ B with entered := update B.entered (n, 0) (insert j (B.entered (n, 0))) }, ⟨⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1,
        fun a ha => by simpa only [update_of_ne ha] using g.2.2.2.2.2.1 a ha, g.2.2.2.2.2.2⟩, l, i.1, i.2.1, by simp [i.2.2]⟩, ?_⟩
      simpa only [Functor.map_map, Option.getD_some, id_map'] using s.map (·.getD 0))
    (B := { B₀ with started := insert (n, 0) B₀.started, tries := B₀.tries + 1 })
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, fun a ha => by simp [ha], le_rfl, fun _ _ _ => rfl⟩, hl, by simp, ro, by simp [en]⟩
  have s₅ (d : List (Vec 6 Fq)) : Seg H key N C (ask (.act n (.round 0 (p.total d) 0 v.named))) B₄
      { B₄ with rounded := insert (n, 0) B₄.rounded } (some <$> call (Ask.round (n, 0) (p.total d) 0 v.named)) := by
    refine .one ?_
    rw [step_act (g₄.1.1.trans hk) (g₄.2.1 ▸ hr), Book.act]
    exact (if_pos ⟨st₄, by simpa [reqAt] using en₄, ro₄, (cells p d).1⟩).trans (by simp only [Functor.map_map])
  obtain ⟨B₆, i₆, s₆⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ B => Kept n B₀ B ∧ (n, 0) ∈ B.rounded) L
      fun x => x.status n = .passed ∧ x.held (.kit (0, 0)) = some .free ∧ x.held (.nonce (1, 0)) = some (.bound (n, 0)) ∧
        (∀ b, x.held (.block ((cs b).getD (n, 0), b)) = some (.bound (n, 0))) ∧ x.phase (n, 0) = some (.ready, { msg := [] }))
    (f := fun j => ask (.act n (.pass j fun _ => v.points)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      have g := i.1.1
      refine ⟨_, ?_, seg_pass' (r := reqAt v cs) ⟨rfl, rfl⟩ (g.1.1.trans hk) (g.2.1 ▸ hr) this.1 (fun l hl => ?_) (g.1.2.1.trans sp)
        (fun y h => ?_) (fun _ => i.1.2) hu⟩
      · refine i.next ⟨⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, by simpa [update_of_ne hn.symm] using g.2.2.2.2.1, g.2.2.2.2.2.1, g.2.2.2.2.2.2.1,
          fun l m hm => ?_⟩, i.1.2⟩ ?_ fun l hl => loc_pass _ hl _ _
        · rw [← g.2.2.2.2.2.2.2 l m hm]
          by_cases e : l = j <;> simp [Book.pass, Book.setStatus, e, hm]
        have h2 := this.2; simp only [loc] at h2
        have whole : (reqAt v cs).program = .attempts ∧ 0 < (reqAt v cs).size ∧
            ∀ y, (reqAt v cs).Names n 0 y → (reqAt v cs).New n y ∨ B.held j y = some (.locked n) :=
          ⟨rfl, Nat.one_pos, fun y hy => ((names_at 0 y).1 hy).2.elim (fun e => .inr (e ▸ h2.2.1)) fun ⟨b, e⟩ =>
            (Option.eq_none_or_eq_some (cs b)).elim (fun c => .inl ((new_at y).2 ⟨b, c, by rw [e, c]; rfl⟩))
              fun ⟨a, c⟩ => .inr (by rw [e, c]; exact h2.2.2 b a c)⟩
        have bound (y : Item p) (hy : (reqAt v cs).Names n 0 y) : (B.pass n (reqAt v cs) j).held j y = some (.bound (n, 0)) := by
          simp only [Book.pass, update_self]
          rw [dif_pos ⟨0, whole, hy⟩]
          congr 3
          exact ((names_at _ y).1 (Exists.choose_spec (p := fun i => _ ∧ (reqAt v cs).Names n i y) _).2).1
        refine ⟨by simp [loc, Book.pass, Book.setStatus], ?_, bound _ ((names_at _ _).2 ⟨rfl, .inl rfl⟩),
          fun b => bound _ ((names_at _ _).2 ⟨rfl, .inr ⟨b, rfl⟩⟩), ?_⟩
        · simp [loc, Book.pass, names_at, new_at, h2.1]
        · simp only [loc, Book.pass, update_self]; exact if_pos ⟨trivial, whole⟩
      · exact (i.either l hl).elim (fun h => ne_idle h.1 (by simp)) fun h => ne_idle h.1 (by simp)
      · obtain ⟨b, c, rfl⟩ := (new_at y).1 h; have := hm b; rw [c] at this; exact g.2.2.1 ▸ this)
    (B := { B₄ with rounded := insert (n, 0) B₄.rounded }) (.start ⟨⟨g₄.1, g₄.2.1, g₄.2.2.1, g₄.2.2.2.1, g₄.2.2.2.2.1,
      fun a ha => by simpa [ha] using g₄.2.2.2.2.2.1 a ha, g₄.2.2.2.2.2.2⟩, by simp⟩ l₄)
  obtain ⟨g₆, l₆⟩ := i₆.done
  rw [forM_pure] at s₆
  refine ⟨B₆, ?_, g₆.1, fun j hj => (l₆ j hj).2⟩
  have : Seg H key N C (roundOn v (hon v C) n) B₀ B₆ _ := s₃.bind fun _ => s₄.bind fun d => (s₅ d).bind fun _ => s₆.skip (.pure d _)
  simpa only [rounds, bind_map_left] using this

theorem seg_roundOn {n : ℕ} {cd : Option Name} (hb : cd.getD (n, 0) = (2, 0)) (hn : n ≠ 1) {B₀ : Book p} (hk : B₀.key = some k)
    (hr : B₀.requests[n]? = some (reqOn v cd)) (sp : B₀.spoiled = ∅) (hs : B₀.splits 1 = some fun _ => v.points)
    (hm : ∀ b, .block ((2, 0), b) ∈ B₀.made) (st : (n, 0) ∉ B₀.started) (ro : (n, 0) ∉ B₀.rounded) (en : B₀.entered (n, 0) = ∅)
    (hN : B₀.tries < N.tries) (hu : ∑ j ∈ hon v C, v.points.unit j = 1)
    (hl : ∀ j ∈ hon v C, (loc B₀ j).status n = .joined ∧ (loc B₀ j).held (.kit (0, 0)) = some .free ∧
      (loc B₀ j).held (.nonce (1, 0)) = some (.locked n) ∧ (cd ≠ none → ∀ b, (loc B₀ j).held (.block ((2, 0), b)) = some (.locked n))) :
    ∃ B', Seg H key N C (roundOn v (hon v C) n) B₀ B' (rounds v n (hon v C)) ∧ Kept n B₀ B' ∧ ∀ j ∈ hon v C,
      (loc B' j).held (.kit (0, 0)) = some .free ∧ (loc B' j).held (.nonce (1, 0)) = some (.bound (n, 0)) ∧
      (∀ b, (loc B' j).held (.block ((2, 0), b)) = some (.bound (n, 0))) ∧ (loc B' j).phase (n, 0) = some (.ready, { msg := [] }) := by
  have := seg_roundAt (H := H) (key := key) (cs := fun _ => cd) hn hk hr sp hs (hb ▸ hm) st ro en hN hu fun j hj =>
    ⟨(hl j hj).1, (hl j hj).2.1, (hl j hj).2.2.1, fun b a e => by
      obtain rfl : a = (2, 0) := by rw [← hb, e]; rfl
      exact (hl j hj).2.2.2 (by simp [e]) b⟩
  simpa only [hb] using this

variable (v) in
/-- What a second batch of attempts needs of the book. -/
def Room (C : Finset p.Party) (B : Book p) : Prop := B.splits 1 = (some fun _ => v.points) ∧ (∀ b, .block ((2, 0), b) ∈ B.made) ∧ (3, 0) ∉ B.started ∧
  (3, 0) ∉ B.rounded ∧ B.entered (3, 0) = ∅ ∧ B.tries ≤ 1 ∧ ∀ j ∈ hon v C, B.status j 3 = .idle

theorem seg_makeTry {B : Book p} (q : Quiet k B) (u : Unstarted B) (hr : B.requests = [req v .kits, req v .nonces])
    (hm : B.made = {.nonce (1, 0), .kit (0, 0)}) (hs : B.splits 1 = some fun _ => v.points)
    (hl : ∀ j ∈ hon v C, ((loc B j).status 2 = .idle ∧ (loc B j).status 3 = .idle) ∧ (loc B j).held (.kit (0, 0)) = some .free ∧
      (loc B j).held (.nonce (1, 0)) = some .free)
    (hu : ∑ j ∈ hon v C, v.points.unit j = 1) (hN : 1 ≤ N.tries) :
    ∃ B', (Prepared v k C B' ∧ Room v C B') ∧ Seg H key N C (makeTry v (hon v C)) B B' (do
      (List.finRange p.slots).forM fun b => call (Ask.block ((2, 0), b) v.named)
      rounds v 2 (hon v C)) := by
  let G (B : Book p) : Prop := Quiet k B ∧ B.requests = [req v .kits, req v .nonces, req v .attempts] ∧ B.splits 1 = some fun _ => v.points
  let L (s : Status) (h : Hold) (x : Loc p) : Prop := (x.status 2 = s ∧ x.status 3 = .idle) ∧ x.held (.kit (0, 0)) = some .free ∧
    x.held (.nonce (1, 0)) = some h
  have at2 {B : Book p} (g : G B) : B.requests[2]? = some (req v .attempts) := by rw [g.2.1]; rfl
  obtain ⟨B₁, i₁, s₁⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ B => G B ∧ Unstarted B ∧ B.made = {.nonce (1, 0), .kit (0, 0)}) (L .idle .free) (L .joined (.locked 2)))
    (f := fun j => ask (.act 2 (.join j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      refine ⟨_, ?_, seg_join (g := .attempts) i.1.1.1.1 (at2 i.1.1) hj this.1.1 fun y h => ?_⟩
      · refine i.next i.1 ?_ fun l hl => ?_
        · simpa [L, loc, Book.setStatus, Book.mark, carries_iff] using And.intro this.1.2 this.2.1
        · rw [loc_setStatus _ hl, loc_mark _ hl]
      · rw [(carries_iff y).1 h]; exact ⟨this.2.2, req v .nonces, by rw [i.1.1.2.1]; rfl, rfl, fun _ _ => rfl⟩)
    (B := { B with requests := B.requests ++ [req v .attempts] }) (.start ⟨⟨q, by simp [hr], hs⟩, u, hm⟩ hl)
  obtain ⟨⟨g₁, u₁, m₁⟩, l₁⟩ := i₁.done
  have go {B : Book p} (l : ∀ j ∈ hon v C, L .joined (.locked 2) (loc B j)) : ∀ j ∈ p.signers (req v .attempts).crew \ C, B.status j 2 ≠ .idle :=
    fun j hj => ne_idle (l j (hj)).1.1 (by simp)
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
  obtain ⟨B₃, s₃, g₃, l₃⟩ := seg_roundOn (H := H) (key := key) (N := N) (C := C) (cd := none) rfl (by simp) g₂.1.1 (at2 g₂) g₂.1.2.1 g₂.2.2 m₂
    (by simp [u₂.1]) (by simp [u₂.2.1]) (by simp [u₂.2.2.1]) (by rw [u₂.2.2.2]; exact hN) hu
    fun j hj => ⟨(l₂ j hj).1.1, (l₂ j hj).2.1, (l₂ j hj).2.2, fun h => absurd rfl h⟩
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, k8, k9, -, k10, k11, k12, k13⟩ := g₃
  have k11 := k11 (3, 0) (by simp)
  rw [forM_pure] at s₁
  refine ⟨B₃, ⟨⟨?_, k8.trans g₂.2.1, l₃⟩, k10.trans g₂.2.2, k9 ▸ m₂, by simp [k11.1, u₂.1], by simp [k11.2.1, u₂.2.1], by simp [k11.2.2, u₂.2.2.1],
    by simpa [u₂.2.2.2] using k12, fun j hj => (k13 j 3 (by simp)).trans (l₂ j hj).1.2⟩, ((seg_propose (req v .attempts) B).skip s₁).skip (s₂.bind fun _ => s₃)⟩
  rw [Quiet, k1, k2, k3, k4, k5, k6, k7]; exact g₂.1

/-- The run up to the message. -/
def first (v : Choices p) (S : Finset p.Party) : Adversary p (List (Vec 6 Fq)) := do makeKit v S; makeNonce v S; makeTry v S
theorem seg_first (hu : ∑ j ∈ hon v C, v.points.unit j = 1) (ne : (hon v C).Nonempty) (hN : 1 ≤ N.tries) :
    ∃ B', (Prepared v k C B' ∧ Room v C B') ∧ Seg H key N C (first v (hon v C)) { key := some k, keyed := True } B' (prepare v (hon v C)) := by
  obtain ⟨B₁, s₁, q₁, u₁, r₁, m₁, p₁, l₁⟩ := seg_makeKit (H := H) (key := key) (N := N) (C := C) (k := k) (B := { key := some k, keyed := True })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hu
  obtain ⟨B₂, s₂, q₂, u₂, r₂, m₂, p₂, l₂⟩ := seg_makeNonce (H := H) (key := key) (N := N) (C := C) q₁ u₁ r₁ m₁ p₁ l₁ hu ne
  obtain ⟨B₃, h₃, s₃⟩ := seg_makeTry (H := H) (key := key) (C := C) q₂ u₂ r₂ m₂ p₂ l₂ hu hN
  refine ⟨B₃, h₃, ?_⟩
  have : Seg H key N C (first v (hon v C)) _ B₃ _ := s₁.bind fun _ => s₂.bind fun _ => s₃
  simpa only [prepare, rounds, bind_assoc, pure_bind] using this

end MoulinCores.Honest
