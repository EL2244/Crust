import Refine.RimeOpen.Proof.Confirm
import Refine.Rime.Proof.Top
/-! # The claims on keys of the open form, but for the three on key generation, and the refusal of other descriptions -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}

omit X in
theorem repairable_spec {y : group.Group} (hr : IsLine y.row ℓ) (j : U16) : repair.repairable y j = ok (.Err .Refused) := by
  unfold repair.repairable; rw [hr.seeded]; simp
omit X in
/-- A call that reads a group of this row and then asks whether it has a repair. -/
theorem no_repair {α β : Type} {m : Result (Res β)} (row : β → group.Group) {r : Res β} (e : m = ok r) (hr : ∀ x, r = .Ok x → IsLine (row x).row ℓ) (j : U16)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α)}
    (k : β → core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) Unit → Result (Res α))
    (h1 : ∀ e, f (.Break (.Err e)) = ok (.Err e)) (h2 : ∀ x e, k x (.Break (.Err e)) = ok (.Err e))
    (h3 : ∀ x, f (.Continue x) = repair.repairable (row x) j >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k x) :
    (m >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ After r ⦄ := by
  rw [e, bind_tc_ok]
  cases r with
  | Err e => exact try_err _ _ (by rw [h1]; exact (spec_ok _).2 rfl)
  | Ok x =>
    refine try_ok _ _ ?_
    rw [h3, repairable_spec (hr x rfl), bind_tc_ok]
    exact try_err _ _ (by rw [h2]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
omit X in
theorem OnRecord.ok {α : Type} {p : Description (G φ κ)} {b : Bytes} {x : α} {next} (h : OnRecord p b (.Ok x : Res α) next) : ∃ y, next y := by
  by_contra n
  by_cases c : headBytes p <+: b
  · obtain ⟨_, e, -⟩ := h.2.1 c fun y a => n ⟨y, h.2.2 y a⟩; cases e
  · obtain ⟨_, e, -⟩ := h.1 c; cases e
omit X in
theorem IsLine.apart {row : params.Row} (h : IsLine row ℓ) : Sess.Apart row :=
  ⟨⟨_, h.form, nofun⟩, h.shaped, h.level, h.bases, by have := line_bounds ℓ h.mem; have := h.n; omega⟩
theorem others (hX : Computes φ O) (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) (s b) : group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧
      session.Signer.recover s d b ⦃ r => clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
  refine Sess.others_of s d b (spec_mono (group_spec hX hℓ hp d hd b) ?_) (spec_mono (signer_recover hX hℓ hp d hd s b) ?_)
  · rintro _ h x rfl
    obtain ⟨y, a⟩ := h.ok
    revert a; cases run O () (Rime.check (T := T φ κ) p y) with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k⟩; cases e; exact k.row.apart
  · rintro _ h x rfl
    obtain ⟨y, a, k⟩ := h.ok
    obtain ⟨i, hi⟩ := Classical.not_forall_not.1 fun n => by obtain ⟨_, e, -⟩ := a n; cases e
    have k := k i hi
    revert k; cases (run O () (Rime.recover (T := T φ κ) p (key s) i y)).filter fun z => φ.made z.2.ks with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k, -⟩; cases e; exact k.1.row.apart
theorem repairs (hX : Computes φ O) (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) (s b gid j) :
    confirm.check_confirmed d b ⦃ r => repair.repair_key s d b j ⦃ After r ⦄ ⦄ ∧ group.group d b ⦃ r =>
      (∀ v, repair.Signer.take_parcels s d b gid j v ⦃ After r ⦄) ∧ ∀ c, repair.Signer.recover_repaired s d b j c ⦃ After r ⦄ ⦄ := by
  have chk : group.check_for d b ⦃ r => ∀ x, r = .Ok x → IsLine x.g.row ℓ ⦄ := by
    refine spec_mono (check_for_spec hX hℓ hp d hd b) ?_
    rintro _ ⟨k1, k2, k3⟩ x rfl
    by_cases c : headBytes p <+: bytes b.val; swap; · cases k1 c
    by_cases c' : ∀ y, ¬ IsRecord p (bytes b.val) y; · cases k2 c c'
    obtain ⟨y, a⟩ := Classical.not_forall_not.1 c'
    have k := k3 y a
    split at k
    · obtain ⟨_, e, k⟩ := k; cases e; exact k.key.group.row
    · cases k
  have cnf : confirm.check_confirmed d b ⦃ r => ∀ x, r = .Ok x → IsLine x.row ℓ ⦄ := by
    refine spec_mono (confirmed_spec hX hℓ hp d hd b) ?_
    rintro _ ⟨k1, k2⟩ x rfl
    by_contra n
    obtain ⟨_, e, -⟩ := k1 fun data rest l e => by
      obtain ⟨y, a⟩ := (k2 data rest l e).ok
      revert a; cases run O () (Rime.check (T := T φ κ) p y) with
      | none => rintro ⟨_, e, -⟩; cases e
      | some g =>
        rw [Option.elim_some]; split
        · rintro ⟨_, e, -⟩; cases e
        · generalize unnamed _ _ = o; cases o <;> rintro ⟨_, e, a⟩ <;> cases e
          exact n a.row
    cases e
  obtain ⟨r, e, hr⟩ := spec_imp_exists cnf
  obtain ⟨r', e', hr'⟩ := spec_imp_exists chk
  have both : (∀ v, repair.Signer.take_parcels s d b gid j v ⦃ After r' ⦄) ∧ ∀ c, repair.Signer.recover_repaired s d b j c ⦃ After r' ⦄ := by
    refine ⟨fun v => ?_, fun c => ?_⟩
    · unfold repair.Signer.take_parcels; exact no_repair (·.g) e' hr' j _ Sess.residual (fun _ => Sess.residual) fun _ => rfl
    · unfold repair.Signer.recover_repaired; exact no_repair (·.g) e' hr' j _ Sess.residual (fun _ => Sess.residual) fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [e, spec_ok]; unfold repair.repair_key; exact no_repair id e hr j _ Sess.residual (fun _ => Sess.residual) fun _ => rfl
  · unfold group.group
    rw [e', bind_tc_ok]
    cases r' with
    | Err w => exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 both)
    | Ok x => exact try_ok _ _ ((spec_ok _).2 both)
/-- The relations on groups and signers. -/
def keyLinks (O : Oracles φ κ) (p : Description (G φ κ)) (run : Party (G φ κ) → Key → keygen.KeyGen → Run (G φ κ) → Prop)
    (relay : keygen.Relay → Board φ κ → Prop) : KeyLinks φ κ := ⟨run, IsGroup O p, IsSigner O p, fun x s => key x.seed = s, relay⟩
theorem keys_of (hX : Computes φ O) (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) {run relay}
    (start : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
      Matches r (OpenTie.run O (key fresh) (Rime.start (T := T φ κ) p (key s) i)) .nobody fun x y => bytes x.2.val = messageBytes y.1 ∧ run i (key s) x.1 y.2 ⦄)
    (unlisted : ∀ s fresh, (∀ i, ¬ Lists O p i (key s)) → keygen.KeyGen.start s d fresh ⦃ r => Refuses r .nobody ⦄)
    (reply : ∀ i s a a' b, run i s a a' → SessionMade O a' → keygen.KeyGen.reply a b ⦃ r =>
      ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
        Matches r (OpenTie.run O () (roundZ (T := T φ κ) p s i false a' y)) (roundBlame O p i a' y) fun
          | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ run i s next next'
          | .Certified m, (e, none) => bytes m.val = messageBytes e
          | _, _ => False ⦄)
    (unmade : ∀ i s a a' b, run i s a a' → ¬ SessionMade O a' → keygen.KeyGen.reply a b ⦃ r =>
      ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y → Refuses r (roundBlame O p i a' y) ⦄) :
    Keys O p d (keyLinks O p run relay) where
  start := start
  unlisted := unlisted
  reply := reply
  unmade := unmade
  check := group_spec hX hℓ hp d hd
  shows := fun x g h => ⟨(spec_ok _).2 ((congrArg bytes (deref_val _)).trans h.pk), (spec_ok _).2 h.gid, (spec_ok _).2 h.pid⟩
  recover := signer_recover hX hℓ hp d hd
  acknowledge := fun x g a s fresh h hs => by
    unfold confirm.Signer.acknowledge
    simp only [lift, bind_tc_ok]
    have := sign_as hX "ack" x.seed _ x.g.gid.to_slice fresh (by decide : bytes (Array.to_slice (Array.make 3#usize [97#u8, 99#u8, 107#u8])).val = _)
      (by decide)
    rwa [to_slice_val, ← dig_bytes, h.1.gid, show key x.seed = s from hs] at this
  joins := confirm_spec hX hℓ hp d hd
  confirmed := confirmed_spec hX hℓ hp d hd
  repairs := repairs hX hℓ hp d hd
  others := ⟨others hX hℓ hp d hd, fun x g s v salts h => Sess.batch_refuses h.row.apart s v salts⟩
  stuck := Sess.stuck_spec
  sizes := fun x g h => (spec_ok _).2 ⟨h.row.t, h.row.n, h.row.attempts, by rw [h.row.form]; exact (spec_ok _).2 rfl,
    (spec_ok _).2 h.row.attempts⟩
  holds := fun x g a h => ⟨(spec_ok _).2 h.1, (spec_ok _).2 h.2.i⟩
end Rime.Tie.OpenTie
