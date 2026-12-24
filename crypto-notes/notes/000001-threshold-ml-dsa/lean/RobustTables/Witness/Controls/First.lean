import RobustTables.Witness.Controls.Stock

/-! # Controls: the first batch up to its lock -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinTables.Witness (made)
variable {p : Profile} {X : Firm p}

/-- The key with zero points, kit 0 and coin 0. -/
def beforeNonce : X.Player Unit := do
  let _ ← plain .key; act (.name none {} 0); let _ ← plain (.kit 0 0); let _ ← plain (.coin 0)
/-- The key and the three items of batch 0, with zero points and zero known pieces. It gives `e_u`. -/
def firstItems : X.Player (Fin 256 → Short) := do
  beforeNonce; let e ← plain (.nonce 0 0); naming 0; pure (e.1.getD 0)
/-- The state in which batch 0 may be locked, and the value `e_u` of its nonce. -/
structure Unlocked (key : Key) (e : Fin 256 → Short) (F : X.Front) (V : Vault p) : Prop where
  names : F.names none ≠ none ∧ ∀ y ∈ [Item.coin 0, .attempt 0, .kit 0], F.names (some y) ≠ none
  zero : Blank F.names
  fresh : F.stage = (fun _ _ => .fresh) ∧ F.spoiled = ∅ ∧ F.chosen = fun _ => none
  table : (V.nonces 0).x ∈ Row.three.table.support
  reply : e = (fun i => (product (V.nonces 0).x key.2 i : Short)) - (V.nonces 0).hidden

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party}
theorem beforeNonce_ends (hk : KeyTest key.2) : Ends r C C' Q G key (fun _ s => ∃ n, s.1 = { names := update (fun _ => none) none (some {}), points := n } ∧
    s.2.1 = { desk := { book := made (.coin 0) (made (.kit 0) { key := some key.pub, keyed := True }) } }) beforeNonce ({}, {}, {}) := by
  refine ends_seq fun y hy => ?_
  rw [(key_ends hk).1 hy]
  refine on_name (by simp) fun n => ends_seq fun y hy => ?_
  obtain ⟨_, -, rfl⟩ := (kit_ends (by simp)).1 hy
  exact on_coin (by simp [made]) fun _ _ _ _ => ends_pure ⟨n, rfl, rfl⟩
theorem naming_ends {n e} (h : (V.nonces 0).x ∈ Row.three.table.support ∧ e = (fun i => (product (V.nonces 0).x key.2 i : Short)) - (V.nonces 0).hidden) :
    Ends r C C' Q G key (fun a s => Unlocked key a s.1 s.2.2 ∧ s.2.2 = V ∧ a = e) (do naming 0; pure e) ({ names := update (fun _ => none) none (some {}), points := n },
      { desk := { book := made (.attempt 0) (made (.coin 0) (made (.kit 0) { key := some key.pub, keyed := True })) } }, V) := by
  simp only [naming, bind_assoc]
  iterate 3 refine on_name (by simp [made]) fun _ => ?_
  have z : Blank (X := X) fun _ => none := fun _ => rfl
  exact ends_pure ⟨⟨by simp, (((z.update _).update _).update _).update _, ⟨rfl, rfl, rfl⟩, h.1, h.2⟩, rfl, rfl⟩
theorem nonce_true {a known} {z} (hz : z ∈ (Vault.answer key (.nonce a known) V).support) : (z.2.nonces a).x ∈ Row.three.table.support ∧
    z.1 = (fun i => (product (z.2.nonces a).x key.2 i : Short)) - ∑ U, known U - (z.2.nonces a).hidden := by
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨x, hx, _, -, _, -, rfl⟩ := hz
  simpa using hx
theorem firstItems_ends (hk : KeyTest key.2) : Ends r C C' Q G key (fun e s => Unlocked key e s.1 s.2.2) firstItems ({}, {}, {}) := by
  refine ends_then (beforeNonce_ends hk) ?_
  rintro _ _ _ V ⟨n, rfl, rfl⟩
  refine ends_seq fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := (nonce_ends (by simp [made])).1 hy
  exact (naming_ends (by simpa using nonce_true hz)).mono fun _ _ h => h.1
/-- Some run gives any nonce that can be made. -/
theorem firstItems_reaches (hk : KeyTest key.2) {x} (hx : CanNonce (p := p) key x) :
    ∃ y ∈ (fixed G.all (runBy r C C' Q key (firstItems (X := X)) ({}, {}, {}))).support, y.2.2.2.nonces 0 = x := by
  obtain ⟨⟨_, F, W, V⟩, hs⟩ := (fixed G.all (runBy r C C' Q key (beforeNonce (X := X)) ({}, {}, {}))).support_nonempty
  obtain ⟨n, rfl, rfl⟩ := beforeNonce_ends hk _ hs
  obtain ⟨e, he⟩ := hx 0 V
  obtain ⟨y, hy⟩ := (fixed G.all (runBy r C C' Q key (do naming 0; pure e : X.Player _) ({ names := update (fun _ => none) none (some {}), points := n },
    { desk := { book := made (.attempt 0) (made (.coin 0) (made (.kit 0) { key := some key.pub, keyed := True })) } },
    { V with nonces := update V.nonces 0 x }))).support_nonempty
  refine ⟨y, mem_seq.2 ⟨_, hs, mem_seq.2 ⟨_, (nonce_ends (by simp [made])).2 ⟨_, he, rfl⟩, hy⟩⟩, ?_⟩
  rw [(naming_ends (by simpa using nonce_true he) y hy).2.1]; simp
theorem Unlocked.mayLock {e} (h : Unlocked key e F V) (three : Threes X) (hj : j ∉ C) : F.MayLock C j 0 :=
  ⟨by simp [three.crew, hj], by rw [h.fresh.1], h.names.1, three.items 0 ▸ h.names.2⟩

end RobustTables.Witness.Controls
