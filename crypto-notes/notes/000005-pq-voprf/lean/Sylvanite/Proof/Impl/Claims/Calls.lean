import Sylvanite.Spec.Claims.Calls
import Sylvanite.Proof.Leak.Bridge
import Sylvanite.Proof.Leak.ConstantTime
import Sylvanite.Proof.Leak.Holder
import Sylvanite.Proof.Leak.Passwords
import Sylvanite.Proof.Leak.PasswordsLimit
import Sylvanite.Proof.Leak.PasswordsPorter
import Sylvanite.Proof.Leak.PasswordsStrings
import Sylvanite.Proof.Leak.Shake
import Sylvanite.Proof.Leak.Sum
import Sylvanite.Proof.Leak.Tokens
import Sylvanite.Proof.Leak.TokensCoins
import Sylvanite.Proof.Leak.TokensDesk
import Sylvanite.Proof.Leak.TokensOprf
import Sylvanite.Proof.Leak.Said.Bridge
import Sylvanite.Proof.Leak.Said.Passwords
import Sylvanite.Proof.Leak.Said.Tokens
/-! Written by tools/gen/claim_calls.py. -/
namespace Sylvanite.Claim
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem of_trace {X V α : Type} {v : X → V} {f t} {s : X → Leak.Sim α} (h : Leak.Simulates v f t s) :
    Leak.SimulatesTo v (fun _ => ()) f t s := fun x y a e r => (h x y a e r).imp fun _ k => ⟨k, rfl⟩
theorem told {X α : Type} {f : X → Aeneas.Std.Result α} {t : X → Leak.Trace} {w : X → Leak.Tape} (h : ∀ x a, f x = .ok a → Leak.pubs (t x) = w x) :
    ∀ v ∈ some w, ∀ x a, f x = .ok a → Leak.pubs (t x) = v x := fun _ e => Option.some.inj e ▸ h

theorem Leak_Plain_Bridge_calls : ∀ c ∈ Leak.Plain.Bridge.calls, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _, _, _, _] from
    ⟨fun (o, p) => ⟨Sylvanite.Leak.Plain.Bridge.blind o p, told fun (t, r, b) _ returns => by dsimp only; exact Leak.Said.ops_blind ..⟩,
    fun (o) => ⟨Sylvanite.Leak.Plain.Bridge.finalize o, told fun (t, b) _ returns => by dsimp only; exact Leak.Said.ops_finalize ..⟩,
    fun (p) => ⟨Sylvanite.Leak.Plain.Bridge.generate p, told fun (r, b) _ returns => by dsimp only; exact Leak.Said.ops_generate ..⟩,
    fun (o) => ⟨Sylvanite.Leak.Plain.Bridge.server o, told fun (t, b) _ returns => by dsimp only; exact Leak.Said.ops_server ..⟩,
    fun (o) => ⟨Sylvanite.Leak.Plain.Bridge.blind_evaluate o, told fun (t, b) _ returns => by dsimp only; exact Leak.Said.ops_blind_evaluate ..⟩,
    fun (o) => ⟨Sylvanite.Leak.Plain.Bridge.evaluator o, told fun (t, b) _ returns => by dsimp only; exact Leak.Said.ops_evaluator ..⟩,
    fun (o) => ⟨Sylvanite.Leak.Plain.Bridge.evaluate o, told fun (t, b) _ returns => by dsimp only; exact Leak.Said.ops_evaluate ..⟩,
    fun (o) => ⟨Sylvanite.Leak.Plain.Bridge.free o, told fun (t, b) _ returns => by dsimp only; exact Leak.Said.ops_free ..⟩,
    fun (o) => ⟨Sylvanite.Leak.Plain.Bridge.validate o, told fun (t, b) _ returns => by dsimp only; exact Leak.Said.ops_validate ..⟩⟩)

theorem Leak_Api_calls : ∀ c ∈ Leak.Api.calls, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] from
    ⟨fun _ => ⟨Sylvanite.Leak.Api.derive_seed, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.blind, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.finalize, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.finalize_one, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.session_erase, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.generate, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.from_seed, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.load, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.public_key, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.to_bytes, nofun⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Api.key_ref), nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.evaluation_key, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.server_erase, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.check_public_key, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.blind_evaluate, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.evaluate, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.evaluator_load, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.evaluator_evaluate, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.evaluator_verify, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.evaluator_erase, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.from_seed_expecting, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.same_bytes, nofun⟩,
    fun _ => ⟨Sylvanite.Leak.Api.skip_fault_check, nofun⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Api.evaluator_key_ref), nofun⟩⟩)

theorem Leak_Plain_Holder_callsHolder : ∀ c ∈ Leak.Plain.Holder.callsHolder, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _] from
    ⟨fun (p) => ⟨Sylvanite.Leak.Plain.Holder.begin p, told fun (h, b, c, r) _ returns => by dsimp only; exact Leak.Said.holder_begin ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Holder.resume, told fun (h, s) _ returns => by dsimp only; exact Leak.Said.holder_resume ..⟩⟩)

theorem Leak_Pw_calls : ∀ c ∈ Leak.Pw.calls, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _] from
    ⟨fun (p, c, t) => ⟨of_trace (Sylvanite.Leak.Pw.serve p c t), told fun (h, k, ca, r, ten, msg, now, ta) _ returns => by dsimp only; exact Leak.Said.harden_serve ..⟩,
    fun (p) => ⟨Sylvanite.Leak.Pw.enrol p, told fun (h, w, acc, pw, keep) _ returns => by dsimp only; exact Leak.Said.harden_enrol ..⟩,
    fun (p) => ⟨Sylvanite.Leak.Pw.rekey p, told fun (h, w, o) _ returns => by dsimp only; exact Leak.Said.harden_rekey ..⟩,
    fun (p) => ⟨Sylvanite.Leak.Pw.verify p, told fun (h, w, acc, pw, r) _ returns => by dsimp only; exact Leak.Said.harden_verify ..⟩,
    fun (p) => ⟨Sylvanite.Leak.Pw.enrolled p, told fun (h, w, s, resp) _ returns => by dsimp only; exact Leak.Said.harden_enrolled ..⟩,
    fun (p) => ⟨Sylvanite.Leak.Pw.verified p, told fun (h, w, stale, resp) _ returns => by dsimp only; exact Leak.Said.harden_verified ..⟩⟩)

theorem Leak_Pw_callsLimit : ∀ c ∈ Leak.Pw.callsLimit, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _] from
    ⟨fun (p, g) => ⟨of_trace (Sylvanite.Leak.Pw.limit_enrolled p g), told fun (h, l, w, s, resp) _ returns => by dsimp only; exact Leak.Said.limit_enrolled ..⟩,
    fun (p, g) => ⟨of_trace (Sylvanite.Leak.Pw.limit_verified p g), told fun (h, l, w, stale, resp) _ returns => by dsimp only; exact Leak.Said.limit_verified ..⟩⟩)

theorem Leak_Pw_callsPorter : ∀ c ∈ Leak.Pw.callsPorter, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _] from
    ⟨fun (p, g, r) => ⟨of_trace (Sylvanite.Leak.Pw.porter_begin p g r), told fun (h, w, l, s, v) _ returns => by dsimp only; exact Leak.Said.porter_begin ..⟩,
    fun (p, g) => ⟨of_trace (Sylvanite.Leak.Pw.porter_renew p g), told fun (h, w, l, n) _ returns => by dsimp only; exact Leak.Said.porter_renew ..⟩,
    fun (p, g, r) => ⟨of_trace (Sylvanite.Leak.Pw.porter_resume p g r), told fun (h, l, s, e, a) _ returns => by dsimp only; exact Leak.Said.porter_resume ..⟩,
    fun (p, k) => ⟨of_trace (Sylvanite.Leak.Pw.porter_local p k), told fun (h, c) _ returns => by dsimp only; exact Leak.Said.porter_local ..⟩⟩)

theorem Leak_Pw_callsStrings : ∀ c ∈ Leak.Pw.callsStrings, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _] from
    ⟨fun _ => ⟨Sylvanite.Leak.Pw.strings_same, told fun (a, b) _ returns => by dsimp only; exact Leak.Said.strings_same ..⟩,
    fun _ => ⟨Sylvanite.Leak.Pw.frame, told fun a _ returns => by dsimp only; exact Leak.Said.frame ..⟩,
    fun _ => ⟨Sylvanite.Leak.Pw.frame_put, told fun (f, a) _ returns => by dsimp only; exact Leak.Said.frame_put ..⟩,
    fun _ => ⟨Sylvanite.Leak.Pw.frame_hash, told fun (f, n) _ returns => by dsimp only; exact Leak.Said.frame_hash ..⟩⟩)

theorem Leak_Shake_calls : ∀ c ∈ Leak.Shake.calls, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _, _, _, _] from
    ⟨fun _ => ⟨Sylvanite.Leak.Shake.absorb, told fun (h, x) _ returns => by dsimp only; exact Leak.Said.absorb ..⟩,
    fun _ => ⟨Sylvanite.Leak.Shake.absorb_word, told fun (h, x) _ returns => by dsimp only; exact Leak.Said.absorb_word ..⟩,
    fun _ => ⟨Sylvanite.Leak.Shake.finish, told fun h _ returns => by dsimp only; exact Leak.Said.finish ..⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Shake.block), told fun h _ returns => by dsimp only; exact Leak.Said.block ..⟩,
    fun _ => ⟨Sylvanite.Leak.Shake.squeeze, told fun (h, x) _ returns => by dsimp only; exact Leak.Said.squeeze ..⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Shake.hash_block), told fun (t, a, b) _ returns => by dsimp only; exact Leak.Said.hash_block ..⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Shake.hash4), told fun (t, m) _ returns => by dsimp only; exact Leak.Said.hash4 ..⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Shake.block4), told fun (t, s, a, b) _ returns => by dsimp only; exact Leak.Said.block4 ..⟩,
    fun _ => ⟨Sylvanite.Leak.Shake.new, told fun _ _ returns => by dsimp only; exact Leak.Said.new⟩⟩)

theorem Leak_Sum_callsSum : ∀ c ∈ Leak.Sum.callsSum, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _] from
    ⟨fun _ => ⟨of_trace (Sylvanite.Leak.Sum.server), told fun s _ returns => by dsimp only; exact Leak.Said.sum_server ..⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Sum.evaluator), told fun s _ returns => by dsimp only; exact Leak.Said.sum_evaluator ..⟩,
    fun _ => ⟨Sylvanite.Leak.Sum.same, told fun (a, b) _ returns => by dsimp only; exact Leak.Said.sum_same ..⟩⟩)

theorem Leak_Tokens_calls : ∀ c ∈ Leak.Tokens.calls, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] from
    ⟨fun _ => ⟨of_trace (Sylvanite.Leak.Tokens.mac), told fun (k, m) _ returns => by dsimp only; exact Leak.Said.mac_mac ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.check, told fun (k, m, t) _ returns => by dsimp only; exact Leak.Said.mac_check ..⟩,
    fun _ => ⟨of_trace (Sylvanite.Leak.Tokens.sha256), told fun m _ returns => by dsimp only; exact Leak.Said.sha256 ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.encode, told fun m _ returns => by dsimp only; exact Leak.Said.encode ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.decode, told fun m _ returns => by dsimp only; exact Leak.Said.b64_decode ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.offer, told fun (o, now) _ returns => by dsimp only; exact Leak.Said.offer ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.origin_check, told fun (o, c, now) _ returns => by dsimp only; exact Leak.Said.origin_check ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.write_credential, told fun c _ returns => by dsimp only; exact Leak.Said.write_credential ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.write_wallet, told fun w _ returns => by dsimp only; exact Leak.Said.write_wallet ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.read_wallet, told fun b _ returns => by dsimp only; exact Leak.Said.record_read_wallet ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.due_read, told fun (c, m, p, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.listed, told fun (c, m, p, o, n, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.due_swap, told fun (c, m, p, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.take_read, told fun (c, m, p, b) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.take_swap, told fun (c, m, x, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.key_read, told fun (c, m, p, e, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.key_check, told fun (c, m, p, e, o, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.key_old, told fun (c, m, p, e, o, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.key_get, told fun (c, m, p, e, o, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.key_new, told fun (c, m, p, e, o, k, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.key_seal, told fun (c, m, p, e, o, k, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.key_swap, told fun (c, m, p, e, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.begin_read, told fun (c, m, p, e, n, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.begin_swap, told fun (c, m, p, e, n, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.nonces, told fun (c, m, p, e, b) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.blind, told fun (c, m, p, e, ns, rs, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.blind_other, told fun (c, m, p, e, ns, rs, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.post, told fun (c, m, p, e, ns, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.finalize, told fun (c, m, p, e, ns, ys, rs, i, o) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.finalize_other, told fun (c, m, p, e, ns, ys, rs, i, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.add_read, told fun (c, m, p, g, b) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.add_read_other, told fun (c, m, p, g, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.add_swap, told fun (c, m, p, g, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.refund_read, told fun (c, m, t, x, n, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.refund_swap, told fun (c, m, t, x, n, ev) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩,
    fun _ => ⟨Sylvanite.Leak.Tokens.forget_read, told fun (c, m, b) _ returns => by dsimp only; exact Leak.Said.machine_step ..⟩⟩)

theorem Leak_Plain_Tokens_callsCoins : ∀ c ∈ Leak.Plain.Tokens.callsCoins, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_] from
    (fun _ => ⟨Sylvanite.Leak.Plain.Tokens.coins, told fun (c, a) _ returns => by dsimp only; exact Leak.Said.engine_coins ..⟩))

theorem Leak_Plain_Tokens_callsDesk : ∀ c ∈ Leak.Plain.Tokens.callsDesk, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] from
    ⟨fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_open, told fun (c, k, op, s) _ returns => by dsimp only; exact Leak.Said.desk_open ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_answers, told fun (d, st, r, u, n, s) _ returns => by dsimp only; exact Leak.Said.desk_answers ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_start, told fun (d, f, now) _ returns => by dsimp only; exact Leak.Said.desk_start ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_nonces, told fun (c, m, t, e, s, k, p, d, n, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner_nil _ _ _ (fun _ => rfl) fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_blind, told fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_finalize, told fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_key_check, told fun (c, m, t, e, s, k, p, d, l, y, z, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_key_seal, told fun (c, m, t, e, s, k, p, d, l, u, y, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner_nil _ _ _ (fun _ => rfl) fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_key_load, told fun (c, m, t, e, s, k, p, d, l, y, z, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_key_again, told fun (c, m, t, e, s, k, p, d, l, y, z, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_key_new, told fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) _ returns => by dsimp only; exact Leak.Said.desk_inner _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_resume, told fun (d, ev, now) _ returns => by dsimp only; exact Leak.Said.desk_resume ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_take_read, told fun (c, m, t, e, s, k, w, p, b, now) _ returns => by dsimp only; exact Leak.Said.desk_pass ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_add_read, told fun (c, m, t, e, s, k, w, p, g, b, now) _ returns => by dsimp only; exact Leak.Said.desk_pass ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.desk_forget_read, told fun (c, m, t, e, s, k, w, b, now) _ returns => by dsimp only; exact Leak.Said.desk_pass ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.ct_eq, told fun (a, b) _ returns => by dsimp only; exact Leak.Said.bytes_ct_eq ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.token_input, told fun t _ returns => by dsimp only; exact Leak.Said.token_input ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.write_request, told fun (k, i, b, x) _ returns => by dsimp only; exact Leak.Said.write_request ..⟩⟩)

theorem Leak_Plain_Tokens_callsOprf : ∀ c ∈ Leak.Plain.Tokens.callsOprf, c.ConstantTime :=
  List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] from
    ⟨fun _ => ⟨Sylvanite.Leak.Plain.Tokens.answer, told fun (k, p) _ returns => by dsimp only; exact Leak.Said.answer_eq _ _ _ returns⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.admits, told fun (o, k, f, now) _ returns => by dsimp only; exact Leak.Said.serve_admit ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.new, told fun (c, s) _ returns => by dsimp only; exact Leak.Said.engine_new ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.perform, told fun (e, a, x) _ returns => by dsimp only; exact Leak.Said.engine_perform ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.perform_blind, told fun (e, xs, i, x) _ returns => by dsimp only; exact Leak.Said.engine_perform ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.inner_nonces, told fun (c, m, t, e, p, d, n, x, now) _ returns => by dsimp only; exact Leak.Said.inner_nil _ _ _ _ (fun _ => rfl) fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.inner_blind, told fun (c, m, t, e, p, d, ns, rs, xs, i, x, now) _ returns => by dsimp only; exact Leak.Said.inner _ _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.inner_finalize, told fun (c, m, t, e, p, d, ns, ys, rs, i, r, x, now) _ returns => by dsimp only; exact Leak.Said.inner _ _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.begin, told fun (c, op, f, o, now) _ returns => by dsimp only; exact Leak.Said.engine_begin ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.perform_seal, told fun (e, x, k) _ returns => by dsimp only; exact Leak.Said.engine_perform ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.perform_check, told fun (e, x, y, k) _ returns => by dsimp only; exact Leak.Said.engine_perform ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.inner_key_check, told fun (c, m, t, e, p, d, l, x, y, k, now) _ returns => by dsimp only; exact Leak.Said.inner _ _ _ _ fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.inner_key_seal, told fun (c, m, t, e, p, d, l, u, x, k, now) _ returns => by dsimp only; exact Leak.Said.inner_nil _ _ _ _ (fun _ => rfl) fun _ => rfl⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.resume, told fun (c, ev, now) _ returns => by dsimp only; exact Leak.Said.engine_resume ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.resume_take_read, told fun (c, m, t, e, p, b, now) _ returns => by dsimp only; exact Leak.Said.engine_resume ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.resume_add_read, told fun (c, m, t, e, p, g, b, now) _ returns => by dsimp only; exact Leak.Said.engine_resume ..⟩,
    fun _ => ⟨Sylvanite.Leak.Plain.Tokens.resume_forget_read, told fun (c, m, t, e, b, now) _ returns => by dsimp only; exact Leak.Said.engine_resume ..⟩⟩)

theorem secretCalls_ct : ∀ c ∈ secretCalls, c.ConstantTime :=
  List.forall_mem_flatten.2 (List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _, _, _, _, _, _, _, _, _] from
    ⟨Leak_Plain_Bridge_calls, Leak_Api_calls, Leak_Plain_Holder_callsHolder, Leak_Pw_calls, Leak_Pw_callsLimit, Leak_Pw_callsPorter, Leak_Pw_callsStrings, Leak_Shake_calls, Leak_Sum_callsSum, Leak_Tokens_calls, Leak_Plain_Tokens_callsCoins, Leak_Plain_Tokens_callsDesk, Leak_Plain_Tokens_callsOprf⟩))

end Sylvanite.Claim
