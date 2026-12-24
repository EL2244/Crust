import MoulinUnaided.Proof.Adaptive.Party
/-! # What holds of each real run, in open cells and in closed ones -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
variable {Q : Caps} {g : Table} {bad : ℕ → Prop} {b b₂ b₃ : Board}

/-- What stood on the board still stands. -/
structure Grows (bad : ℕ → Prop) (b b₂ : Board) : Prop where
  keyed : ∀ t x, b.keyed t = some x → b₂.keyed t = some x
  batch : ∀ t x, b.batch t = some x → b₂.batch t = some x
  kept : ∀ t y, b.kept t = some y → b₂.kept t = some y
  listed : ∀ t y, b.listed t = some y → b₂.listed t = some y
  opens : ∀ t y, b.listed t = none → b₂.listed t = some y → y.2 = (b.parties t).filter bad
  stored : b.stored ⊆ b₂.stored
  agreed : b.agreed ⊆ b₂.agreed
  sent : b.sent ⊆ b₂.sent
  count : b.count.1 ≠ 0 → b₂.count.1 ≠ 0
theorem Grows.refl (b : Board) : Grows bad b b :=
  ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ h h' => by simp [h] at h', subset_rfl, subset_rfl, subset_rfl, id⟩
theorem Grows.hold (G : Grows bad b b₂) {o h} (e : b.hold o = some h) : b₂.hold o = some h := by
  obtain ⟨x, y, a1, a2, rfl⟩ := hold_some e; simp [Board.hold, G.keyed o x a1, G.kept o y a2]
theorem Grows.fits (G : Grows bad b b₂) {t x} (e : b.Fits t x) : b₂.Fits t x := ⟨e.1, e.2.1, e.2.2.1, fun o ho => G.hold (e.2.2.2 o ho)⟩
theorem send_eq (i : ℕ) (p : Place) : (b.send bad Q i p).2 = b ∧ ¬ (b.send bad Q i p).1 ∨ (b.send bad Q i p).1 ∧ b.May bad i p ∧
    (b.send bad Q i p).2 = { b with sent := insert (i, p) b.sent, begun := b.begins p } := by
  simp only [Board.send]; split
  · rename_i ok; exact .inr ⟨ok, ok.1, rfl⟩
  · rename_i ok; exact .inl ⟨rfl, ok⟩
/-- The forms of a board after a test: no change, or a pass that may open the lists or keep the key. -/
theorem tested_eq (i : ℕ) (p : Place) (ws : Weights) : tested b bad (some i) p ws = b ∨ (i, p) ∈ b.sent ∧ ∃ L K,
    tested b bad (some i) p ws = { b with passed := insert (i, p) b.passed, listed := L, kept := K } ∧
    (L = b.listed ∨ ∃ t, b.listed t = none ∧ L = update b.listed t (ws, (b.parties t).filter bad)) ∧
    (K = b.kept ∨ ∃ t x y, b.kept t = none ∧ b.keyed t = some x ∧ K = update b.kept t (some y) ∧
      ∀ o, x.old = some o → ∃ y₀, b.kept o = some y₀ ∧ y₀.1 = y.1) := by
  unfold tested; split
  swap
  · exact .inl rfl
  rename_i C
  simp only [Option.elim, Board.pass]; split
  swap
  · exact .inl rfl
  rename_i ok
  refine .inr ⟨C.2.1.2 i ok.1, ?_⟩
  cases p with
  | seedCheck r =>
    simp only [Board.opens]; split
    · rename_i new
      refine ⟨_, _, ?_, .inr ⟨r.sid, new, rfl⟩, .inl rfl⟩
      have : update b.keyed r.sid ((b.keyed r.sid).map (·.raise bad 0)) = b.keyed := by
        simp only [raise_zero, Option.map_id']; exact update_eq_self ..
      simp only [this]; rfl
    · exact ⟨_, _, rfl, .inl rfl, .inl rfl⟩
  | lastCheck r ws' A X bits t =>
    simp only [Board.opens]; split
    · rename_i new
      refine ⟨_, _, rfl, .inl rfl, ?_⟩
      have same : update b.kept r.sid none = b.kept := by rw [← new]; exact update_eq_self ..
      cases ex : b.keyed r.sid with
      | none => exact .inl same
      | some x =>
        cases eo : x.old with
        | none =>
          simp only [Option.bind_some, eo, Option.elim]; split
          · exact .inr ⟨_, x, _, new, ex, rfl, by simp [eo]⟩
          · exact .inl same
        | some o =>
          simp only [Option.bind_some, eo, Option.elim]
          cases ek : b.kept o with
          | none => exact .inl same
          | some y₀ => exact .inr ⟨_, x, _, new, ex, rfl, fun o' e => by cases eo.symm.trans e; exact ⟨y₀, ek, rfl⟩⟩
    · exact ⟨_, _, rfl, .inl rfl, .inl rfl⟩
  | _ => exact ⟨_, _, rfl, .inl rfl, .inl rfl⟩

def unplain (c : Committee τ) : Committee τ' := ⟨c.T, c.parties, c.label⟩
def unhold (h : Holding τ) : Holding τ' := ⟨h.key, unplain h.com⟩
/-- The command behind what a party was told, and the request behind a first round. -/
def Told.cmd (t : Told) (new : Bool) : Command τ' :=
  t.old.elim (.keygen (unplain t.c) (.keygen t.sid)) fun o => .reshare (unhold o.2) (unplain t.c) (.reshare t.sid o.1 t.S new)
def reqOf (h : Holding τ) (S : Finset ℕ) (r : Req) : Request τ' := ⟨unhold h, S, r.msg, .attempt r.sid r.a r.D r.dw⟩
/-- The key session descends from a key generation. -/
inductive Chain (b : Board) : ℕ → Prop
  | gen {t x} : b.keyed t = some x → x.old = none → Chain b t
  | next {t x o} : b.keyed t = some x → x.old = some o → Chain b o → Chain b t
theorem Chain.mono (G : Grows bad b b₂) {t : ℕ} (c : Chain b t) : Chain b₂ t := by
  induction c with
  | gen e z => exact .gen (G.keyed _ _ e) z
  | next e z _ ih => exact .next (G.keyed _ _ e) z ih

structure Known (w : Log (scheme Q)) (b : Board) : Prop where
  once : ∀ i run t t', w.Started i run t → w.Started i run t' → t = t'
  waits : ∀ i run t, b.waits i run = some t → w.Started i run (t.cmd true)
  agreed : ∀ i t, (i, t) ∈ b.agreed → (∃ run, w.Started i run (t.cmd false)) ∧ ∀ o ∈ t.old, (i, o.1) ∈ b.stored
  stored : ∀ i sid, (i, sid) ∈ b.stored → ∃ run t x y, t.sid = sid ∧ w.Started i run (t.cmd true) ∧ w.Noted i run (.key y.1) ∧
    i ∈ t.c.parties ∧ b.keyed sid = some x ∧ b.Fits t x ∧ b.kept sid = some y
  key : ∀ i run k, w.Noted i run (.key k) → ∃ t x y, w.Started i run (t.cmd true) ∧ b.keyed t.sid = some x ∧ b.Fits t x ∧
    b.kept t.sid = some y ∧ y.1 = k
  keyed : ∀ sid x, b.keyed sid = some x → #x.c.parties ≤ 128 ∧ Chain b sid ∧ (x.old = none → b.count.1 ≠ 0) ∧ ∃ t, t.sid = sid ∧
    b.Fits t x ∧ (∀ j ∈ t.S, ¬ w.Corrupt j → (j, t) ∈ b.agreed) ∧ ∀ o ∈ t.old, Board.Acts o.2 t.S
  alone : ∀ s s' x x', b.keyed s = some x → b.keyed s' = some x' → x.old = none → x'.old = none → s = s'
  kept : ∀ t y, b.kept t = some y → ∃ x, b.keyed t = some x ∧ ∀ o, x.old = some o → ∃ y₀, b.kept o = some y₀ ∧ y₀.1 = y.1
  listed : ∀ t y, b.listed t = some y → y.2 ⊆ (b.parties t).filter w.Corrupt ∧ ∀ x, b.keyed t = some x →
    x.c.parties.filter (· ∈ y.2) = y.2
  passed : b.passed ⊆ b.sent
  sign : ∀ j r, (j, Place.one r) ∈ b.sent → ∃ x h run, b.batch r.sid = some x ∧ b.hold x.old = some h ∧
    w.Started j run (.sign (reqOf h x.S r)) ∧ w.Noted j run (.token ())

variable {w w₂ : Log (scheme Q)}
/-- The log only grows. -/
def Later (w w₂ : Log (scheme Q)) : Prop := ∀ e ∈ w.events, e ∈ w₂.events
theorem Later.started (L : Later w w₂) {i run t} (h : w.Started i run t) : w₂.Started i run t := let ⟨o, n, h⟩ := h; ⟨o, n, L _ h⟩
theorem Later.noted (L : Later w w₂) {i run y} (h : w.Noted i run y) : w₂.Noted i run y := let ⟨x, o, n, h, c⟩ := h; ⟨x, o, n, L _ h, c⟩
theorem later_add (w : Log (scheme Q)) (e) : Later w (w.add e) := fun _ h => List.mem_cons_of_mem _ h
/-- The facts on old entries carry over, so only new entries need a proof. -/
theorem Known.step (K : Known w b) (L : Later w w₂) (G : Grows bad b b₂) (hb : ∀ j, bad j → w₂.Corrupt j)
    (once : ∀ i run t t', w₂.Started i run t → w₂.Started i run t' → t = t')
    (waits : ∀ i run t, b₂.waits i run = some t → b.waits i run = some t ∨ w₂.Started i run (t.cmd true))
    (agreed : ∀ i t, (i, t) ∈ b₂.agreed → (i, t) ∈ b.agreed ∨ (∃ run, w₂.Started i run (t.cmd false)) ∧ ∀ o ∈ t.old, (i, o.1) ∈ b.stored)
    (stored : ∀ i sid, (i, sid) ∈ b₂.stored → (i, sid) ∈ b.stored ∨ ∃ run t x y, t.sid = sid ∧ b.waits i run = some t ∧
      w₂.Noted i run (.key y.1) ∧ i ∈ t.c.parties ∧ b.keyed sid = some x ∧ b.Fits t x ∧ b.kept sid = some y)
    (key : ∀ i run k, w₂.Noted i run (.key k) → w.Noted i run (.key k) ∨ ∃ t x y, b.waits i run = some t ∧ b.keyed t.sid = some x ∧
      b.Fits t x ∧ b.kept t.sid = some y ∧ y.1 = k)
    (keyed : ∀ sid x, b₂.keyed sid = some x → b.keyed sid = some x ∨ b.keyed sid = none ∧ b.listed sid = b₂.listed sid ∧
      #x.c.parties ≤ 128 ∧ (x.old = none → b.count.1 = 0 ∧ b₂.count.1 ≠ 0) ∧ (∀ s x', b₂.keyed s = some x' → s = sid ∨ b.keyed s = some x') ∧
      ∃ t, t.sid = sid ∧ b.Fits t x ∧ (∀ j ∈ t.S, ¬ w.Corrupt j → (j, t) ∈ b.agreed) ∧ ∀ o ∈ t.old, Board.Acts o.2 t.S)
    (kept : ∀ t y, b₂.kept t = some y → b.kept t = some y ∨ ∃ x, b.keyed t = some x ∧
      ∀ o, x.old = some o → ∃ y₀, b.kept o = some y₀ ∧ y₀.1 = y.1)
    (passed : ∀ z ∈ b₂.passed, z ∈ b.passed ∨ z ∈ b.sent)
    (sign : ∀ j r, (j, Place.one r) ∈ b₂.sent → (j, Place.one r) ∈ b.sent ∨ ∃ x h run, b.batch r.sid = some x ∧
      b.hold x.old = some h ∧ w₂.Started j run (.sign (reqOf h x.S r)) ∧ w₂.Noted j run (.token ())) : Known w₂ b₂ := by
  have cor {j} (h : ¬ w₂.Corrupt j) : ¬ w.Corrupt j := fun c => h (L _ c)
  have ps {t x} (e : b.keyed t = some x) : b₂.parties t = b.parties t := by simp [Board.parties, e, G.keyed t x e]
  refine ⟨once, fun i run t h => (waits i run t h).elim (fun h => L.started (K.waits i run t h)) id, fun i t h => ?_,
    fun i sid h => ?_, fun i run k h => ?_, fun sid x h => ?_, fun s s' x x' e e' a a' => ?_, fun t y h => ?_, fun t y h => ?_,
    fun z h => G.sent ((passed z h).elim (fun h => K.passed h) id), fun j r h => ?_⟩
  · rcases agreed i t h with h | h
    · obtain ⟨⟨run, a1⟩, a2⟩ := K.agreed i t h; exact ⟨⟨run, L.started a1⟩, fun o ho => G.stored (a2 o ho)⟩
    · exact ⟨h.1, fun o ho => G.stored (h.2 o ho)⟩
  · rcases stored i sid h with h | ⟨run, t, x, y, a1, a2, a3, a4, a5, a6, a7⟩
    · obtain ⟨run, t, x, y, a1, a2, a3, a4, a5, a6, a7⟩ := K.stored i sid h
      exact ⟨run, t, x, y, a1, L.started a2, L.noted a3, a4, G.keyed _ _ a5, G.fits a6, G.kept _ _ a7⟩
    · exact ⟨run, t, x, y, a1, L.started (K.waits _ _ _ a2), a3, a4, G.keyed _ _ a5, G.fits a6, G.kept _ _ a7⟩
  · rcases key i run k h with h | ⟨t, x, y, a1, a2, a3, a4, a5⟩
    · obtain ⟨t, x, y, a1, a2, a3, a4, a5⟩ := K.key i run k h
      exact ⟨t, x, y, L.started a1, G.keyed _ _ a2, G.fits a3, G.kept _ _ a4, a5⟩
    · exact ⟨t, x, y, L.started (K.waits _ _ _ a1), G.keyed _ _ a2, G.fits a3, G.kept _ _ a4, a5⟩
  · rcases keyed sid x h with e | ⟨-, -, a1, a2, -, t, a3, a4, a5, a6⟩
    · obtain ⟨a1, a2, a3, t, a4, a5, a6, a7⟩ := K.keyed sid x e
      exact ⟨a1, a2.mono G, fun c => G.count (a3 c), t, a4, G.fits a5, fun j hj c => G.agreed (a6 j hj (cor c)), a7⟩
    · refine ⟨a1, ?_, fun c => (a2 c).2, t, a3, G.fits a4, fun j hj c => G.agreed (a5 j hj (cor c)), a6⟩
      rcases eo : t.old with _ | o
      · exact .gen h (by simp [a4.1, eo])
      · obtain ⟨z, _, ez, -⟩ := hold_some (a4.2.2.2 o eo)
        exact .next h (by simp [a4.1, eo]) ((K.keyed _ z ez).2.1.mono G)
  · rcases keyed s x e with c | ⟨-, -, -, a2, a3, -⟩
    · rcases keyed s' x' e' with c' | ⟨-, -, -, a2, -⟩
      · exact K.alone s s' x x' c c' a a'
      · exact absurd (a2 a').1 ((K.keyed s x c).2.2.1 a)
    · rcases a3 s' x' e' with c | c
      · exact c.symm
      · exact absurd (a2 a).1 ((K.keyed s' x' c).2.2.1 a')
  · rcases kept t y h with h | ⟨x, e, a⟩
    · obtain ⟨x, e, a⟩ := K.kept t y h
      exact ⟨x, G.keyed _ _ e, fun o c => let ⟨y₀, a1, a2⟩ := a o c; ⟨y₀, G.kept _ _ a1, a2⟩⟩
    · exact ⟨x, G.keyed _ _ e, fun o c => let ⟨y₀, a1, a2⟩ := a o c; ⟨y₀, G.kept _ _ a1, a2⟩⟩
  · have grow : b.parties t ⊆ b₂.parties t := by
      cases e : b.keyed t with
      | none => simp [Board.parties, e]
      | some x => rw [ps e]
    have sub : y.2 ⊆ (b₂.parties t).filter w₂.Corrupt := by
      cases c : b.listed t with
      | none => rw [G.opens t y c h]; exact fun j hj => mem_filter.2 ⟨grow (mem_filter.1 hj).1, hb j (mem_filter.1 hj).2⟩
      | some y' =>
        cases (G.listed t y' c).symm.trans h
        exact fun j hj => let m := mem_filter.1 ((K.listed t y c).1 hj); mem_filter.2 ⟨grow m.1, L _ m.2⟩
    refine ⟨sub, fun x e => ?_⟩
    ext j; simp only [mem_filter]
    exact ⟨And.right, fun hj => ⟨by simpa [Board.parties, e] using (mem_filter.1 (sub hj)).1, hj⟩⟩
  · rcases sign j r h with h | ⟨x, h, run, a1, a2, a3, a4⟩
    · obtain ⟨x, h, run, a1, a2, a3, a4⟩ := K.sign j r h
      exact ⟨x, h, run, G.batch _ _ a1, G.hold a2, L.started a3, L.noted a4⟩
    · exact ⟨x, h, run, G.batch _ _ a1, G.hold a2, a3, a4⟩
end MoulinUnaided.Adaptive
