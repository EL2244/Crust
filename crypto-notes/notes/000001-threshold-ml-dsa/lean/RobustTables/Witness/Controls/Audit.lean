import RobustTables.Witness.Controls.Serve
import RobustTables.Witness.Controls.Stock

/-! # Controls: an attempt is audited or committed, and never both -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (few made fresh Same Steady)
open MoulinTables.Wire.Witness.Controls (fixed_booked)
section Any
variable {p : Profile} {X : Firm p} {β : Type} {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {P : β → X.State → Prop} {F : X.Front}
  {W : X.Held} {V : Vault p} {j l : p.Party} {ε : ℝ}

/-- **Under the true rules an audited attempt is neither held nor committed.** This is one move from any state in which some party `l` may answer (A1) on the
attempt: at each party `j` both requests are refused and change nothing. -/
theorem audited_refused {a : Name} (h : F.Audits l a) (j : p.Party) : Firm.move C C' Q key (.hold j (.attempt a)) (F, W, V) = pure ((), F, W, V) ∧
    Firm.move C C' Q key (.commit j a) (F, W, V) = pure (none, F, W, V) :=
  have n : ¬ F.MayHold j (.attempt a) := fun m => m.2 ⟨m.1, h.2⟩
  ⟨if_neg n, if_neg fun m => n m.1⟩

/-- The points of `μ` at 0 in an answer to (A1). -/
def shownMask : Option (Salt × X.Claimed) → Vec 5 Fq | some c => c.2.μ | none => 0
/-- The key and the three items of batch 0, with zero points. -/
def begin : X.Player Unit := do
  let _ ← plain .key; act (.name none {} 0); let _ ← plain (.kit 0 0); let _ ← plain (.coin 0); let _ ← plain (.nonce 0 0); naming 0
/-- The state after these moves. -/
def begun (key : Key) (s : X.State) : Prop := ∃ n, s.1 = { points := n, names := update (update (update (update (fun _ => none) none (some {}))
    (some (.coin 0)) (some {})) (some (.attempt 0)) (some {})) (some (.kit 0)) (some {}) } ∧
  s.2.1 = { desk := { book := made (.attempt 0) (made (.coin 0) (made (.kit 0) { key := some key.pub, keyed := True })) } }
theorem begin_ends (hk : KeyTest key.2) : Ends r C C' Q G key (fun _ => begun key) begin ({}, {}, {}) := by
  refine ends_seq fun y hy => ?_
  rw [(key_ends hk).1 hy]
  refine on_name (by simp) fun _ => ends_seq fun y hy => ?_
  obtain ⟨_, -, rfl⟩ := (kit_ends (by simp)).1 hy
  refine on_coin (by simp [made]) fun _ _ _ _ => ends_seq fun y hy => ?_
  obtain ⟨_, -, rfl⟩ := (nonce_ends (by simp [made])).1 hy
  rw [← bind_pure (naming 0)]
  simp only [naming, LawfulMonad.bind_assoc]
  iterate 3 refine on_name (by simp [made]) fun _ => ?_
  exact ends_pure ⟨_, rfl, rfl⟩
theorem blank_begun : Blank (X := X) (update (update (update (update (fun _ => none) none (some {})) (some (.coin 0)) (some {})) (some (.attempt 0)) (some {}))
    (some (.kit 0)) (some {})) := (((Blank.update (fun _ => rfl) _).update _).update _).update _
theorem Threes.audits (h : Threes X) (F : X.Front) (j a) : F.Audits j a ↔ F.stage j a = .passed ∧ ∃ K ∈ F.chosen a, a ∈ K := by
  simp only [Front.Audits, h.batch, number]
theorem Threes.mayHold (h : Threes X) (F : X.Front) (j a) : MayHoldBy r F j (.attempt a) ↔ F.stage j a = .passed ∧ (r.audits → ∀ K ∈ F.chosen a, a ∉ K) := by
  simp only [MayHoldBy, h.audits, h.batch, number]; aesop
/-- A call that the book refuses. -/
theorem on_refused {x : Call p} {f} (hx : Leaves (X := X) (.call x fun _ => {}))
    (h : W.desk.Admits x → lawWith (kept G key) (Book.step C C' Q x W.desk.book) V = .pure ((x.refuse, W.desk.book), V))
    (quiet : W.desk.note (fun _ => {}) W.desk.book x x.refuse = (W.desk, none)) (nx : Ends r C C' Q G key P (f (x.refuse, none)) (F, W, V)) :
    Ends r C C' Q G key P (plain x >>= f) (F, W, V) := by
  refine late_gives hx ?_ nx
  have e : {y ∈ W.holds | x ≠ .restart y.1} = W.holds := by cases x <;> first | exact hx.elim | simp
  simp only [stepBy, step]
  split_ifs with c
  · simp only [fixed_bind, rear_lift, fixed_booked, h c.1, PMF.pure_bind, Core.note, quiet, e, Option.isSome_none, Bool.false_eq_true, false_and, if_false]; rfl
  · rfl

end Any

/-! ## An audited attempt is signed -/
variable {X : Firm (few 0)} {G : Fix X} {key : Key} {ε : ℝ} {msg : Bytes} {c : Chal}
def auditedList (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 0, [⟨0, 0, 0⟩]⟩
/-- (A1) on attempt 0, and a list on it. It gives the value under the lock less the mask that was shown. -/
def auditSign (msg : Bytes) : X.Player (Vec 5 Fq) := do
  let a ← act (.audit 0 0); let y ← serveOn 0 (auditedList msg) 1; let b ← openFirst 0 y
  pure (b.2 - shownMask a)
/-- One batch with `K = {0}`, in which the holder is asked to take all items and to send Commit, and then `auditSign`. -/
def auditScript (msg : Bytes) : X.Player (Vec 5 Fq) := do stockUp 0 (fun b => {b}) 1; auditSign msg
theorem auditSign_ends {r : Rules X} {F W V} (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hc : Steady G.H key msg c) (h : Stocked key 0 (fun b => {b}) 1 1 F W) :
    Ends r ∅ ∅ 1 G key (fun z s => Same V s.2.2 ∧ (V.Passes key ⟨0, 0, 0⟩ c → z = modq (scale c key.2.1))) (auditSign msg) (F, W, V) := by
  have nd : (auditedList msg).items.Nodup := by simp [auditedList, Listing.items]
  refine on_audit ⟨by simp [three.audits, h.stage, h.chosen], by simp [members]⟩ ?_
  refine ends_then (on_serve (l := auditedList msg) ok.ok.profile ok.ok.rings rfl hc h.keyed rfl (by simp [auditedList])
    (by simp [Allows, makers, three.crew]) (by simp [auditedList, Listing.items, h.marks, h.took, number])) fun y F₁ W₁ V₁ s => ?_
  obtain ⟨D, hv⟩ := s.view
  have p0 : position y.1 0 = ⟨0, 0, 0⟩ := by rw [hv]; rfl
  by_cases pass : V.Passes key ⟨0, 0, 0⟩ c
  · refine on_open ok.ok.profile ok.ok.rings rfl rfl rfl nd s (by simp [auditedList]) (p0 ▸ pass) (ends_pure ⟨s.same, fun _ => funext fun i => ?_⟩)
    simp [p0, answer, shownMask, claimed, Named.atZero, Points.fill, Points.phi]
  · simp only [openFirst, LawfulMonad.bind_assoc, pure_bind]
    exact on_hash (on_hash (ends_pure ⟨s.same, fun x => absurd x pass⟩))
theorem auditScript_kept (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) :
    Ends {} ∅ ∅ 1 G key (fun _ s => s.2.1.desk.book.committed = ∅ ∧ s.2.1.desk.book.called = fun _ => ∅) (auditScript (X := X) msg) ({}, {}, {}) := by
  have bt (y) : X.batch y = number y := by rw [three.batch]
  have e : auditScript (X := X) msg = (do begin; passing 0 0 {0}; holding 0 0; auditSign msg) := by
    simp only [auditScript, stockUp, kits, batches, settle, begin, LawfulMonad.bind_assoc, pure_bind]
  rw [e]
  refine ends_then (begin_ends hk) ?_
  rintro _ _ _ V ⟨n, rfl, rfl⟩
  simp only [passing, holding, auditSign, serveOn, testOn, releaseOn, openFirst, LawfulMonad.bind_assoc, pure_bind]
  refine on_lock (by simp [Front.MayLock, three.crew, three.items]) fun _ _ => on_ready (by simp [Front.move])
    (on_pass (by simp [Front.move, three.attempts]) ?_)
  refine on_hold (by simp [MayHoldBy, Front.move, bt, number, made]) ⟨blank_begun, fun _ => rfl⟩ fun _ z => ?_
  refine on_hold (by simp [MayHoldBy, Front.move, bt, number, made, Book.setMarks]) ⟨blank_begun, z⟩ fun _ _ => ?_
  refine ends_gives (congrArg _ (if_neg (by simp [three.mayHold, Front.move]))) ?_
  refine ends_gives (congrArg _ (if_neg (by simp [three.mayHold, Front.move]))) ?_
  refine on_refused trivial (fun a => absurd a (by simp [Desk.Admits])) rfl (on_audit ⟨by simp [three.audits, Front.move], by simp [members]⟩ ?_)
  refine on_refused trivial (fun _ => ?_) rfl (on_refused trivial (fun _ => rfl) rfl (on_refused trivial (fun _ => rfl) rfl
    (on_hash (on_hash (ends_pure ⟨rfl, rfl⟩)))))
  rw [step_act (key := key) rfl, Book.act, if_neg (by simp [auditedList, Listing.items, Book.setMarks, made])]; rfl
/-- **Played with no test on audited attempts.** One holder signs alone, and the message has the challenge `c`. If an attempt in `K` may be held and committed,
each run of the script whose test passes gives `c s₁`, and some run has this test pass. In the game the same script gets no Commit and no message on a list. -/
theorem audit_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) :
    let run := fixed G.all (runBy { audits := False } ∅ ∅ 1 key (auditScript msg) ({}, {}, {}))
    (∀ y ∈ run.support, y.2.2.2.Passes key ⟨0, 0, 0⟩ c → y.1 = modq (scale c key.2.1)) ∧ (∃ y ∈ run.support, y.2.2.2.Passes key ⟨0, 0, 0⟩ c) ∧
    ∀ y ∈ (fixed G.all (played ∅ ∅ 1 key (auditScript (X := X) msg))).support, y.2.2.1.desk.book.committed = ∅ ∧ y.2.2.1.desk.book.called = fun _ => ∅ := by
  have hK (b : Name) : ({b} : Finset Name) ⊆ {b} ∧ (({ audits := False } : Rules X).audits → b ∉ ({b} : Finset Name)) := ⟨Subset.rfl, False.elim⟩
  have stock := stockUp_ends (G := G) (K := fun b => {b}) ok three (notMem_empty 0) hk hK (le_refl 1)
  have same {V V' : Vault (few 0)} (h : Same V V') : V'.Passes key ⟨0, 0, 0⟩ c ↔ V.Passes key ⟨0, 0, 0⟩ c := by simp only [Vault.Passes, h.1, h.2.1]
  refine ⟨ends_then (P := fun z s => s.2.2.Passes key ⟨0, 0, 0⟩ c → z = _) stock fun _ F W V h =>
    (auditSign_ends ok three hc h).mono fun _ _ e pass => e.2 ((same e.1).1 pass), ?_, runBy_all ∅ ∅ 1 key _ ▸ auditScript_kept ok three hk⟩
  obtain ⟨y, hy, pass⟩ := stockUp_sure (G := G) (K := fun b => {b}) ok three (notMem_empty 0) hk hK (le_refl 1)
  obtain ⟨z, hz⟩ := (fixed G.all (runBy { audits := False } ∅ ∅ 1 key (auditSign msg) y.2)).support_nonempty
  exact ⟨z, mem_seq.2 ⟨y, hy, hz⟩, (same (auditSign_ends ok three hc (stock y hy) z hz).1).2 (pass _ one_pos c)⟩

end RobustTables.Witness.Controls
