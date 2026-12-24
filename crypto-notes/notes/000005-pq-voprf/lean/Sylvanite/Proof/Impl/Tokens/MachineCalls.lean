import Sylvanite.Proof.Impl.Tokens.MachineView
import Sylvanite.Proof.Impl.Tokens.DirRenew
import Sylvanite.Proof.Impl.Tokens.Json
import Sylvanite.Proof.Impl.Tokens.Record
import Sylvanite.Proof.Impl.Tokens.Auth
/-! The functions of the other files, in the form that the proofs about the machine use. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client
abbrev S := Slice U8

@[simp, scalar_tac_simps] theorem k_text : accept.MAX_TEXT.val = 65535 := by unfold accept.MAX_TEXT; rfl
@[simp, scalar_tac_simps] theorem k_keys : directory.MAX_KEYS.val = 1024 := by unfold directory.MAX_KEYS; rfl
@[simp, scalar_tac_simps] theorem k_cells : accept.MAX_CELLS.val = 16 := by unfold accept.MAX_CELLS; rfl
@[simp, scalar_tac_simps] theorem k_batch : kind.MAX_BATCH.val = 16 := by unfold kind.MAX_BATCH; rfl
@[simp, scalar_tac_simps] theorem k_open : record.MAX_OPEN.val = 1024 := by unfold record.MAX_OPEN; rfl
@[simp, scalar_tac_simps] theorem k_held : record.MAX_HELD.val = 1024 := by unfold record.MAX_HELD; rfl

theorem clone_array {n} (x : Array U8 n) : core.array.CloneArray.clone core.clone.CloneU8 x = .ok x := by
  obtain ⟨y, e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 x fun _ _ => rfl)
  exact e

theorem c_eq (a b : S) : bytes.eq a b ⦃ r => r = true ↔ bytesV a.val = bytesV b.val ⦄ :=
  WP.spec_mono (eq_spec a b) fun _ h => by simp [h]
theorem c_listed (l : Slice V) (x : S) : bytes.listed l x ⦃ r => r = true ↔ bytesV x.val ∈ vsV l.val ⦄ :=
  WP.spec_mono (listed_spec l x) fun _ h => by rw [h, decide_eq_true_eq]; rfl
theorem c_starts (a b : S) : bytes.starts_with a b ⦃ r => r = true ↔ bytesV b.val <+: bytesV a.val ⦄ :=
  WP.spec_mono (starts_with_spec a b) fun _ h => by simp [h]
theorem c_join (a b : S) (h : a.length + b.length ≤ 2 ^ 31) :
    bytes.join a b ⦃ r => vV r = bytesV a.val ++ bytesV b.val ⦄ :=
  WP.spec_mono (join_spec a b (by scalar_tac)) fun _ h => by simp [h]
theorem c_put16 (o : V) (x : U16) (h : o.length ≤ 2 ^ 31) : bytes.put16 o x ⦃ r => vV r = vV o ++ be 2 x.val ⦄ :=
  WP.spec_mono (put16_spec o x (by scalar_tac)) fun _ h => h.1
theorem c_put64 (o : V) (x : U64) (h : o.length ≤ 2 ^ 31) : bytes.put64 o x ⦃ r => vV r = vV o ++ be 8 x.val ⦄ :=
  WP.spec_mono (put64_spec o x (by scalar_tac)) fun _ h => h.1
theorem c_kind (v : U16) :
    kind.kind v ⦃ r => r.map kindV = Tok.kind v.val ⦄ :=
  WP.spec_mono (kind_spec v) fun _ h => h.symm
theorem c_parameters (v : U16) : kind.parameters v ⦃ r => (r.val.flatMap fun w => be 8 w.val) = pd v.val ⦄ := by
  have e : U16.ofNatCore (v.val % 65536) (Nat.mod_lt _ (by decide)) = v :=
    UScalar.eq_of_val_eq (Nat.mod_eq_of_lt (by scalar_tac))
  have : ∃ a, kind.parameters v = .ok a := by
    unfold kind.parameters; simp only [lift, bind_tc_ok]; split <;> exact ⟨_, rfl⟩
  obtain ⟨a, h⟩ := this
  simp only [pd, e, h, WP.spec_ok]; rfl
theorem c_form (k : kind.Kind) : kind.form k ⦃ r => r.val = if 1 < k.outputs.val then 1 else 0 ⦄ := by
  unfold kind.form kind.AMORTIZED kind.SINGLE
  split
  · rw [if_pos (by scalar_tac)]; simp
  · rw [if_neg (by scalar_tac)]; simp
theorem c_media (f : U8) : kind.response_media f ⦃ r => vV r = media f.val ⦄ := by
  unfold kind.response_media media
  split
  · simp only [lift, bind_tc_ok]; apply WP.spec_mono (to_vec_spec _); intro r h; rw [vV_eq, h]; decide
  · simp only [lift, bind_tc_ok]; apply WP.spec_mono (to_vec_spec _); intro r h; rw [vV_eq, h]; decide
  · rename_i h0 h1
    rw [if_neg (show ¬ f.val = 0 from fun h => h0 (UScalar.eq_of_val_eq h)),
      if_neg (show ¬ f.val = 1 from fun h => h1 (UScalar.eq_of_val_eq h))]
    simp only [lift, bind_tc_ok]; apply WP.spec_mono (to_vec_spec _); intro r h; rw [vV_eq, h]; decide
theorem c_is_extensions (b : S) :
    message.is_extensions b ⦃ r => r = true ↔ IsExtensions (bytesV b.val) ⦄ :=
  is_extensions_spec b
theorem c_bare (b : S) :
    message.bare b ⦃ r => vV r = bare (bytesV b.val) ⦄ :=
  bare_spec b
theorem c_allows (a b : S) (h : a.length < 2 ^ 16) :
    message.allows_origin a b ⦃ r => r = true ↔ AllowsOrigin (bytesV a.val) (bytesV b.val) ⦄ :=
  allows_origin_spec a b (by scalar_tac)
theorem c_input (t : message.Token) :
    message.token_input t ⦃ r => vV r = (tokenV t).input ⦄ :=
  token_input_spec t
theorem c_request (k : U16) (t : U8) (b e : S) (hb : b.length ≤ 2 ^ 20) (he : e.length ≤ 256) :
    message.write_request k t b e ⦃ r => vV r = be 2 k.val ++ [t.bv] ++ vecVar (bytesV b.val) ++ bytesV e.val ⦄ :=
  write_request_spec k t b e hb he
theorem c_join_requests (l : Slice V) (h : l.length ≤ 16) (hl : ∀ r ∈ l.val, r.length ≤ 2 ^ 18) :
    message.join_requests l ⦃ r => vV r = encRequests (vsV l.val) ⦄ :=
  join_requests_spec l h fun x hx => (hl x hx).trans (by decide)
theorem c_split (b : S) (ks : Slice kind.Kind) :
    message.split_responses b ks ⦃ r => resV (fun l => l.val.map (Option.map vV)) r =
      orElse .malformed (readResponses (ks.val.map kindV) (bytesV b.val)) ⦄ :=
  WP.spec_mono (split_responses_spec b ks) fun r h => by
    cases r with
    | Ok a => rw [h.1]; rfl
    | Err e => rw [h.1, h.2 e rfl]; rfl
theorem c_offers (f : S) :
    auth.read_offers f ⦃ r => r.val.map offerV = L.readOffers (bytesV f.val) ⦄ :=
  WP.spec_mono (read_offers_spec f) fun _ h => by
    rw [show L.readOffers _ = (readOffers _).map offerOf from rfl, ← h, List.map_map]; rfl
theorem c_header (x : auth.Credential) (h : x.extensions.length ≤ 256) :
    auth.write_credential x ⦃ r => vV r = headerOf (tokenV x.token) (vV x.extensions) ⦄ :=
  write_credential_spec x (by scalar_tac)
theorem c_clone_cred (x : record.Held) : record.Held.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [record.Held.Insts.CoreCloneClone.clone, message.Token.Insts.CoreCloneClone.clone, vec_clone core.clone.CloneU8 fun _ => rfl, lift, clone_array]
theorem c_clone_entry (x : directory.Entry) : directory.Entry.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [entry_clone]
theorem c_read_directory (t : S) : json.read_directory t ⦃ r =>
    (match r with | .Ok d => some (dirV d) | .Err _ => none) = readDirectory (bytesV t.val) ⦄ :=
  WP.spec_mono (read_directory_spec t) fun r h => by cases r <;> exact h.1
theorem c_entry_ok (e : directory.Entry) : directory.entry_ok e ⦃ r => r = Dir.entryOk (entryV e) ⦄ :=
  WP.spec_mono (entry_ok_spec e) fun r h => by
    rw [Bool.eq_iff_iff, h, Dir.entryOk_iff (by simp only [entryV]; scalar_tac)]
theorem c_key_id (e : directory.Entry) (h : e.key.length ≤ 128) :
    directory.key_id e ⦃ r => bytesV r.val = sha256 (entryV e).key ⦄ :=
  key_id_spec e (by scalar_tac)
theorem c_key_path (e : directory.Entry) (h : e.key.length ≤ 128) :
    directory.key_path e ⦃ r => vV r = Dir.keyPath hex (entryV e) ⦄ :=
  key_path_spec e h
theorem c_current (c : directory.Consistent) (k : U16) (now : U64) :
    directory.current c k now ⦃ r => r.map entryV = Dir.current (consV c) k.val now.val ⦄ :=
  current_spec c k now
theorem c_list (c : accept.Config) (t : S) (now : U64) :
    machine.list c t now ⦃ r => resV consV r = L.list (bytesV t.val) c.window.val now.val ⦄ := by
  unfold machine.list
  apply WP.spec_bind (get64_spec t)
  rintro (_ | ⟨x, u⟩) g
  · simp only [lib, WP.spec_ok]; rw [if_pos (by simpa [bytesV] using g)]; rfl
  obtain ⟨n, -, g⟩ := g
  have sat : (core.num.U64.saturating_add x c.window).val = min (x.val + c.window.val) top := by
    show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + c.window.val))).toNat = _
    have : UScalar.max .U64 = U64.max := by scalar_tac
    rw [BitVec.toNat_ofNat, this, U64.max_eq, top]; omega
  have e : L.list (bytesV t.val) c.window.val now.val = if min (x.val + c.window.val) top < now.val then .error .directory else
      (readDirectory (bytesV u.val)).elim (.error .malformed) fun d => orElse .directory (Dir.shipped d c.window.val) := by
    simp only [lib, g]
    rw [if_neg (by simp), List.take_left' (by simp), List.drop_left' (by simp), beVal_be _ _ (by scalar_tac)]
  rw [e, ← sat]
  simp only [lift, bind_tc_ok, uncurry, UScalar.lt_equiv]
  split
  · exact (WP.spec_ok _).2 rfl
  apply WP.spec_bind (read_directory_spec u)
  rintro (d | e) ⟨h, he⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ← h, okV, Option.elim]
  · apply WP.spec_mono (shipped_spec d c.window)
    rintro (a | e) g
    · rw [show Dir.shipped _ _ = _ from g]; rfl
    · rw [g.1, g.2]; rfl
  · rw [he e rfl]
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]; rfl
theorem c_read_wallet (b : S) :
    record.read_wallet b ⦃ r => r.map walletV = decWallet (bytesV b.val) ⦄ :=
  WP.spec_mono (Sylvanite.Impl.Tok.read_wallet_spec b) fun r h => by
    rw [decWallet, ← h]; cases r <;> simp [walletV, Sylvanite.Impl.Tok.walletP, credV, Function.comp_def]
theorem c_write_wallet (w : record.Wallet) (h : w.held.length ≤ 1024) (hx : ∀ x ∈ w.held.val, x.extensions.length ≤ 256) :
    record.write_wallet w ⦃ r => vV r = (walletV w).bytes ⦄ :=
  WP.spec_mono (Sylvanite.Impl.Tok.write_wallet_spec w h hx) fun r h => by
    rw [vV_eq, h, Wallet.bytes, walletV, List.map_map]; rfl
theorem c_read_times (b : S) :
    record.read_times b ⦃ r => r.map (fun l => l.val.map (·.val)) = Rec.readTimes (bytesV b.val) ⦄ :=
  Sylvanite.Impl.Tok.read_times_spec b
theorem c_write_times (t : Slice U64) (h : t.length ≤ 1024) :
    record.write_times t ⦃ r => vV r = Rec.encTimes (t.val.map (·.val)) ⦄ :=
  Sylvanite.Impl.Tok.write_times_spec t h

attribute [step] c_eq c_listed c_starts c_join c_put16 c_put64 c_kind c_parameters c_form c_media c_is_extensions c_bare c_allows c_input c_request c_join_requests c_split c_offers c_header c_clone_cred c_clone_entry c_read_directory c_entry_ok c_key_id c_key_path c_current c_list c_read_wallet c_write_wallet c_read_times c_write_times
end Sylvanite.Impl.Tok.Cl
