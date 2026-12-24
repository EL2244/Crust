# Coverage

Each function, constant and static in code/* is entered here with its class: proved, untranslated, or test or demo. Derived impls and literal constants that no theorem reaches are listed separately. tools/coverage/run.py generates the list from the compiler's MIR for the `build` lines of tools/coverage/base.list, and any item without a class fails the gate. A closure or nested item is counted as part of its parent. Code behind a `cfg` that none of these builds satisfies is pinned by its hash, in the `unbuilt` lines of tools/coverage/api.list. The scanned sources must include every file that a build reads.

*Proved* means that an item is translated to Lean and is either an entry point of a listed theorem or called from one. For an entry point this establishes what the theorem states; for a called function, that its result is correct insofar as the statement depends on it. It does not establish that every branch runs in some suite, or that a result which nothing reads is correct.

The entry points are written into the list by hand, each with what the theorem says about it. The tool verifies that the theorem's conclusion names each of them in an equation, a bound or a postcondition. Naming one under a hypothesis, inside a disjunction or in a bare statement that the call returns does not pass the check. This catches only the most obviously vacuous statements; judging whether a statement is strong enough requires reading it. If a statement names a function that is not listed as one of its entry points, the theorem takes that function as given, and the function needs a separate theorem. A trait method is considered reached if reached code refers to its implementation and selects it.

Code that is *untranslated* is trusted. Its functions are listed individually, but types and constants in files with no functions figure only in the line counts. The kind *logic* marks functions that take decisions no theorem addresses. The tool confirms that direct calls into proved code go to entry points. Calls through generic traits are not visible to it. Reading establishes that calls into proved code satisfy the hypotheses of their theorems. No check covers writes to fields of translated state. The porter.rs and spent.rs rows apply to one count of rejected responses, one store and one disk defined in Lean (Spec/Passwords/WebCode.lean, Spec/Tokens/Disk.lean). That the hosts behave like these objects is trusted (T5 in SOUNDNESS.md) and tested in code/sylvanite/tests/{disk,host_passwords,tokens}.rs.

code/reduce, the reductions written as programs, is in the class *test or demo*. It is translated, the claim `time` is stated about it, and no crate of the library links it. The operations of bridge/ops.rs other than `shape` and `free` count as proved and the oprf_ calls of the browser module as untranslated, although only tests use them.

Proved functions that dispatch on the instruction set call `cpu::avx2` and `cpu::avx512` with a closure that duplicates their portable body. tools/extract.py verifies this and leaves the call out of the translation.

The line counts cover lines with code outside `#[cfg(test)]`. A line outside all functions gets the weakest class in its file.

## Lines of code

| Crate | Proved | Untranslated | Test or demo |
|---|---|---|---|
| bridge | 600 | 0 | 0 |
| core | 7787 | 134 | 0 |
| ct | 60 | 543 | 0 |
| pw | 1168 | 25 | 0 |
| reduce | 0 | 0 | 2502 |
| sylvanite | 0 | 3092 | 0 |
| tokens | 4079 | 18 | 0 |
| wasm | 0 | 344 | 0 |

Builds read:

- x86_64-unknown-linux-gnu --workspace --lib --bins --all-features
- x86_64-unknown-linux-gnu --workspace --lib --no-default-features
- aarch64-unknown-linux-gnu --workspace --lib --all-features
- aarch64-unknown-linux-gnu --workspace --lib --no-default-features
- wasm32-unknown-unknown -p sylvanite-wasm -Zbuild-std=std,panic_abort
- wasm32-unknown-unknown -p sylvanite-wasm --all-features -Zbuild-std=std,panic_abort
- wasm32-unknown-unknown -p sylvanite --features tokens,passwords,vectors -Zbuild-std=std,panic_abort
- aarch64-apple-darwin -p sylvanite -Zbuild-std=core,alloc
- aarch64-unknown-none -p sylvanite -Zbuild-std=core,alloc

## Theorems and their entry points

† marks a theorem that the proof of no claim uses.

| Mark | Theorems | What they say of the entry points | Entry points |
|---|---|---|---|
| B | Impl.Hold.holder_verified† | the client with listed keys, jobs and the limit, as calls of the scheme and changes of the record | holder.new, holder.begin, holder.resume |
| B | Impl.Bridge.bridge_verified | numbers, the table of objects, and each operation as calls of the scheme on its arguments | codec.number, codec.bytes, handles.Table.new, handles.Table.add, handles.Table.get, handles.Table.take, ops.free, ops.shape, ops.validate, ops.blind, ops.finalize, ops.generate, ops.server, ops.blind_evaluate, ops.evaluator, ops.evaluate, scheme.blind_with, scheme.generate_with |
| S | Impl.Scheme.plain_verified | names, lengths, and each method as a call of api.rs | scheme.known, scheme.name, scheme.code_of, scheme.shape, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.validate, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.shorten, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.from_short, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.blind_coins, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.blind, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.finalize, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.generate_coins, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.generate, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.load, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.secret_ref, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.secret_bytes, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.evaluation_key, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.blind_evaluate, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.evaluator, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.eval_ref, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.evaluate, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.verify, scheme.Plain.Insts.Sylvanite_coreSchemeErasePublicKeySessionServerEvaluator.erase_state, scheme.Plain.Insts.Sylvanite_coreSchemeErasePublicKeySessionServerEvaluator.erase_secret, scheme.Plain.Insts.Sylvanite_coreSchemeErasePublicKeySessionServerEvaluator.erase_eval |
| TC | Impl.Tok.Cl.config_ok_spec, Impl.Tok.Cl.secure_spec†, Impl.Tok.Cl.memory_spec, Impl.Tok.Cl.start_spec, Impl.Tok.Cl.step_spec | the client's machine computes the model of Proof/Math/Tokens/Machine; Spec/Tokens/{Client,Unlink,Whole} rest on it | {accept.config_ok,accept.secure,machine.memory,machine.start,machine.step} |
| TS | Impl.Tok.keys_ok_spec, Impl.Tok.limit_spec, Impl.Tok.plan_spec, Impl.Tok.reply_spec, Impl.Tok.origin_ok_spec, Impl.Tok.offer_spec, Impl.Tok.origin_check_spec, Impl.Tok.load_mark_spec, Impl.Tok.load_log_spec, Impl.Tok.insert_spec | issuer, origin, store of spent tokens (Spec/Tokens/{Disk,Forge}, Proof/Defs/Tokens/{Servers,Plans}) | {issuer.keys_ok,issuer.limit,issuer.plan,issuer.reply,origin.origin_ok,origin.offer,origin.check,spent.load_mark,spent.load_log,spent.insert} |
| TD | Impl.Tok.shipped_spec, Impl.Tok.dated_spec, Impl.Tok.valid_spec, Impl.Tok.current_spec, Impl.Tok.first_spec, Impl.Tok.next_spec, Impl.Tok.key_id_spec, Impl.Tok.key_path_spec, Impl.Tok.entry_ok_spec | directory and mirror rules (Spec/Tokens/Directory) | {directory.shipped,lists.dated,directory.valid,directory.current,mirror.first,mirror.next,directory.key_id,directory.key_path,directory.entry_ok} |
| TW | Impl.Tok.read_offers_spec, Impl.Tok.write_offer_spec, Impl.Tok.read_credential_spec, Impl.Tok.write_credential_spec, Impl.Tok.read_directory_spec, Impl.Tok.write_directory_spec, Impl.Tok.write_mirror_spec†, Impl.Tok.read_mirror_spec†, Impl.Tok.read_wallet_spec, Impl.Tok.kind_spec, Impl.Tok.is_extensions_spec | headers, directories, records and messages (Spec/Tokens/{Wire,Text,Record}) | {auth.read_offers,auth.write_offer,auth.read_credential,auth.write_credential,json.read_directory,json.write_directory,record.write_mirror,record.read_mirror,record.read_wallet,kind.kind,message.is_extensions} |
| TH | Impl.Tok.sha256_spec, Impl.Tok.encode_spec, Impl.Tok.decode_spec, Impl.Tok.mac_spec, Impl.Tok.check_spec | SHA-256, base64url and the MAC (Spec/Tokens/{Sha256,Base64,Mac}) | {sha256.sha256,b64.encode,b64.decode,mac.mac,mac.check} |
| TW | Impl.Tok.ct_eq_spec, Impl.Tok.get64_spec, Impl.Tok.hex_spec, Impl.Tok.request_media_val, Impl.Tok.Cl.c_media, Impl.Tok.Cl.clone_entry | comparison, reading and hexadecimal form of bytes, media types, the copy of a directory entry | {bytes.ct_eq,bytes.get64,bytes.hex,kind.request_media,kind.response_media,directory.Entry.Insts.CoreCloneClone.clone} |
| TS | Impl.Tok.spent_once†, Impl.Tok.tbl_new, Impl.Tok.Served.joined | issuer, origin, store of spent tokens (Spec/Tokens/{Disk,Forge}) | {spent.new,table.new,serve.answer} |
| TC | Impl.Tok.Host.answers_spec† | when a 401 is answered | host.answers |
| T | Impl.Tok.Engine.joins | the client object plays the unlinkability game | engine.new, engine.begin, engine.resume, engine.coins, engine.inner |
| T | Impl.Tok.Engine.answers_ok†, Impl.Tok.Engine.admits† | the servers' calls of the OPRF are those of the forging game | serve.{answer,admit} |
| TH | Impl.Tok.parameters_eq†, Impl.Tok.hash_eq† | the suite of a token type; the hash of the table | {kind.parameters,table.hash} |
| TW | Impl.Tok.token_input_spec, Impl.Tok.bare_spec, Impl.Tok.allows_origin_spec, Impl.Tok.challenge_digest_spec, Impl.Tok.write_request_spec, Impl.Tok.Cl.request_url_spec, Impl.Tok.contains_spec, Impl.Tok.spaced_spec | what OnDemand and publish call | {message.token_input,message.bare,message.allows_origin,message.challenge_digest,message.write_request,accept.request_url,directory.contains,directory.spaced} |
| TC | Tok.Desk.plays | the client over a store plays the game of Spec/Tokens/Desk as the clerk of DeskCoarse | desk.{open,start,resume,inner} |
| TC | Tok.Desk.name_spec, Tok.Desk.shelf_spec, Tok.Desk.due_spec, Tok.Desk.opens_spec†, Tok.Desk.answers_spec†, Tok.Desk.emit_eq, Tok.Desk.roomy_spec, Tok.Desk.timely_spec, Tok.Desk.dates | names of records, times of refills, answers, lists; opens: one direction only | desk.{name,shelf,due,opens,answers,emit,roomy,timely,filed} |
| TW | Impl.Tok.callers_constants† | the length of a token | message.TOKEN_LEN |
| TW | Impl.Tok.get_be_spec, Impl.Tok.get_vec_spec, Impl.Tok.get_token_spec, Impl.Tok.Recs.get_count_spec, Impl.Tok.Recs.get_held_spec, Impl.Tok.challenge_at_spec | values in Spec/Traced/Says | {message.get_be,message.get_vec,message.get_token,record.get_count,record.get_held,origin.challenge_at} |
| PW | Impl.Pw.serve_spec, Impl.Pw.enrol_spec, Impl.Pw.rekey_spec, Impl.Pw.verify_spec, Impl.Pw.enrolled_spec, Impl.Pw.verified_spec, Impl.Pw.stretch_new_spec, Impl.Pw.spend_spec | each computes its party of Spec/Passwords | {harden.serve,harden.enrol,harden.rekey,harden.verify,harden.enrolled,harden.verified,stretch.Stretch.new,quota.spend} |
| PW | Impl.Pw.code_spec, Impl.Pw.lengths_spec, Impl.Pw.stored_spec†, Impl.Pw.unstore_spec†, Impl.Pw.unstore_stored† | the scheme of a reference, its lengths, the stored form of a key | {refs.code,refs.lengths,refs.stored,refs.unstore,refs.unstore} |
| PW | Impl.Pw.frame_spec, Impl.Pw.put_spec, Impl.Pw.hash_spec, Impl.Pw.same_spec | framed hashing and equality of strings | {hashing.frame,hashing.Frame.put,hashing.Frame.hash,strings.same} |
| PW | Impl.Pw.limit_enrolled, Impl.Pw.limit_verified | the last steps under the bound on refused answers (Spec/Passwords/Limit) | {limit.enrolled,limit.verified} |
| PW | Impl.Pw.charge_spec | whether a bucket has a unit left | quota.charge |
| PW | Impl.Pw.find_spec, Impl.Pw.stretch_bytes_spec | the place of a key, the bytes of the costs | {gate.find,stretch.Stretch.bytes} |
| PW | Impl.Pw.ready_spec† | whether a step may start | ready.ready |
| PW | Impl.Pw.AccountPlay.begin_spec, Impl.Pw.AccountPlay.renew_spec, Impl.Pw.AccountPlay.resume_spec, Impl.Pw.AccountPlay.local_spec† | the web server's machine, with faults of host, ledger and store (Spec/Passwords/Account) | porter.{begin,renew,resume,local} |
| PW | Impl.Pw.record_parse_spec | reading a hardening record | harden.Record.parse |
| H | SuiteId.apiSecure | the security games of Spec/Final, played by them, obey the bounds | api.derive_seed, api.parse_ref, api.PublicKey.validate, api.PublicKey.validate_any, api.PublicKey.shorten, api.PublicKey.from_short, api.PublicKey.key_ref, api.PublicKey.blind, api.PublicKey.finalize, api.Server.generate, api.Server.from_seed, api.Server.load, api.Server.to_bytes, api.Server.key_ref, api.Server.public_key, api.Server.blind_evaluate, api.Server.evaluate, api.Server.evaluation_key, api.Evaluator.load, api.Evaluator.verify |
| A | Impl.Api.api_verified | each is the entry points of V up to the error map, with the checks of Spec/Code/ApiDefs | api.derive_seed, api.parse_ref, api.PublicKey.validate, api.PublicKey.validate_any, api.PublicKey.shorten, api.PublicKey.from_short, api.PublicKey.key_ref, api.PublicKey.blind, api.PublicKey.finalize, api.Server.generate, api.Server.from_seed, api.Server.load, api.Server.to_bytes, api.Server.key_ref, api.Server.public_key, api.Server.blind_evaluate, api.Server.evaluate, api.Server.evaluation_key, api.Evaluator.load, api.Evaluator.verify, api.same_bytes, api.expecting, api.PublicKey.finalize_one, api.PublicKey.inputs_ok, api.Session.erase, api.Server.from_seed_expecting, api.Server.check_public_key, api.Server.skip_fault_check, api.Server.erase, api.Evaluator.key_ref, api.Evaluator.evaluate, api.Evaluator.erase, sizes.min_public_key, sizes.max_public_key, sizes.short_key, sizes.evaluation_key, sizes.min_request, sizes.max_request, sizes.response |
| V | SuiteId.verified | they compute the programs of Spec/Seeded on all byte strings and the provers and verifiers of Spec/Nizk, for any hash layer | suites.{P192T,V192,V192T,B192}, params_ctx.Ctx.new, keygen.generate, keygen.validate, keygen.shorten, keygen.load_short, server.load_sk, server.put_ek, server.load_ek, server.blind_evaluate, server.evaluate, client.blind, client.finalize, nizk.{key_matrix,client_verify,client_prove,params_pk,pk_prove}, nizk_pk.verify_pk |
| SH | shipped_shake | together they compute the first 136 bytes of SHAKE256, the hash layer that the other theorems take as a parameter | sponge.Shake256.new, sponge.Shake256.absorb, sponge.Shake256.absorb_word, sponge.Shake256.finish, sponge.Shake256.block, sponge.Shake256Reader.squeeze, sponge.hash_block, sponge.hash4, sponge.block4 |
| P | shipped_sponge† | they compute Keccak-f[1600] | keccak.f1600, keccak.f1600x4 |
| X | Impl.Shake.shake256_spec† | it computes SHAKE256 | xof.shake256 |
| C | ct_models_hold† | each is its model in TCB/Model/, which the translated core calls | barrier64, barrier32, barrier8, wasm_barrier64, wasm_barrier32, wasm_barrier8, if_top_bit64, public64, public_bool, public_slice, hide_ref, keep |
| FLD | Impl.chi_all_spec, Impl.order_all_spec, Impl.from_wide_spec, Impl.fp_eq_spec, Impl.Api.Ready.context | what field_ok calls, on a well-formed context | {params_ctx.Ctx.chi_all,params_ctx.Ctx.order_all,fp.FpCtx.from_wide,fp.FpCtx.eq,api.context} |
| SUM | Headline.sums | the check value covers what answers read and changes with any one stored number | sum.{server,evaluator,same} |

## Proved

Each line lists the items of a module by the theorems that reach them. Entry points are in bold.

- sylvanite_bridge::codec. [B] **bytes**, **number**.
- sylvanite_bridge::handles. [B] SERIALS, SLOTS, **Table::add**, **Table::get**, **Table::new**, Table::slot, **Table::take**, first_free.
- sylvanite_bridge::holder. [B] MAX_JOBS, MAX_LIMIT, RECORD, **begin**, blind, check, count, fail, fits, free_at, give_up, is_job, job_at, load, **new**, open, place, read, refusal, renewed, **resume**, spent, start, take, validate, waits, write.
- sylvanite_bridge::ops. [B] answer, **blind**, **blind_evaluate**, **evaluate**, **evaluator**, **finalize**, finish, **free**, **generate**, list, one, **server**, **shape**, store, tail, three, two, **validate**.
- sylvanite_core::api. [A] **Evaluator::erase**, **Evaluator::evaluate**, **PublicKey::finalize_one**, **PublicKey::inputs_ok**, **Server::check_public_key**, **Server::erase**, **Server::from_seed_expecting**, **Server::skip_fault_check**, **expecting**. [H] Server::again, Server::conclude, Server::damaged, agreed, erase_pair, from_pair, same_pair, settle, twice. [H A] DERIVE, **Evaluator::load**, **Evaluator::verify**, **PublicKey::blind**, PublicKey::expect, **PublicKey::finalize**, **PublicKey::from_short**, **PublicKey::key_ref**, PublicKey::outputs, **PublicKey::shorten**, **PublicKey::validate**, **PublicKey::validate_any**, **Server::blind_evaluate**, **Server::evaluate**, **Server::evaluation_key**, **Server::from_seed**, **Server::generate**, **Server::load**, Server::owns, **Server::public_key**, Server::releases, **Server::to_bytes**, **Session::erase**, context_for_key, **derive_seed**, evaluate, finish, gather, generate, **same_bytes**, seed_of, to_outputs, widen. [H A FLD] **context**. [H SUM] gather_words. [S A] **Evaluator::key_ref**. [S H A] **Server::key_ref**, make_ref, **parse_ref**.
- sylvanite_core::client. [H A V] all_in_image, check_ok, expected, **finalize**, outputs, pick, products, same, selected, unblind. [H V] all_short, any_zero, attempt, attempts, beta_block, betas, **blind**, copies, coset_points, encrypt, encrypt_u, encrypt_v, fractions, gaussian_blocks, hedge, inverse_points, main_sources, multipliers, push_flipped, refuse, scaled, sources.
- sylvanite_core::erase. [A] outputs, words. [B H A V] strings. [B T H A V] bytes. [H A] digests, elements, words32.
- sylvanite_core::ext. [H FLD] Ext::new. [H V] Ext::column, Ext::kinv, Ext::kmul, Ext::kpow, Ext::matrow, Ext::mulmat, Ext::spread, K0, K1.
- sylvanite_core::fp. [H A V] FpCtx::fold, FpCtx::from_bytes, FpCtx::is_zero, FpCtx::select, FpCtx::sqr, FpCtx::to_bytes, from_bytes_raw, shr8. [H A V FLD] FpCtx::add, **FpCtx::eq**, **FpCtx::from_wide**, FpCtx::mul, FpCtx::mul_lazy, FpCtx::plain, FpCtx::pow_pub, FpCtx::pow_word, FpCtx::sqr_lazy, FpCtx::table, FpCtx::zero, M29, add_limbs, carry, csub, mont, mont_lazy, mul_add, pick, shift, step, sub_borrow, word. [H V] FpCtx::inv, reduce_cols. [H V FLD] Fp/Clone::clone, FpCtx::neg, FpCtx::new, copy_words, double, from_words_raw.
- sylvanite_core::fp_lanes. [H A V FLD] M29, carry, carry_row, clear, dot3, get32, get64, head, lane, load, low, mac, mul, pow, pow_all, pow_word, set32, set64, set_lane, shift, shift_p, splat, sqr, step, store, table, tail, three, three_p, twice, twice_row.
- sylvanite_core::halves. [H V] dot_halves, dot_parts, split24.
- sylvanite_core::keccak. [P] RC, **f1600**, **f1600x4**, lane, round, round4, set_lane.
- sylvanite_core::keygen. [H V] a_entry, attempt, attempt_seed, cut_key, diagonal, draw, exceeds, expand_a, expand_key, **generate**, k2, lifts, **load_short**, parse, prf_keys, prove_key, **shorten**, small, times_t, **validate**, verify_key.
- sylvanite_core::linalg. [H A V] norm_sq. [H A V FLD] scatter, to_ntt. [H V] from_slots, matmul, norm_sq_q, ntt_of, push_column, slot_base, transpose.
- sylvanite_core::merkle. [H V] at, build, build_level, build_part, gather, heap_ids, heap_leaves, node, node4, open, open_level, paired, paired_ids, parent, push_digest, put_part, root, root_level, sibling.
- sylvanite_core::nizk. [H FLD] params_a, seg. [H V] block_pairs, bounds, **client_prove**, **client_verify**, cos_at, cos_row, cos_rows, **key_matrix**, key_row, offsets, **params_pk**, **pk_prove**, pointwise, push_bit_terms, push_group_terms, short, spectral_len, times_all. [H V FLD] log2_ceil, root.
- sylvanite_core::nizk_a. [H V] all_zero, axpy_planes, axpy_rows, batching, chain, challenge, claim, coins_a, combine, cube_a, cube_dot, cube_units, cube_w, diffs, eq_step, eq_table, final_value, folds, form, kv_dot, layout, leaves_a, link_masks, mix_rows, openings_ok, pick, picks, prove_a, pull_back, read_rounds, read_zs, reserved, reserved_points, rounds, rows_a, slots, spread, sumcheck, target, v_matrix, verify_a, witness_rows, z_words.
- sylvanite_core::nizk_b. [H V] append_products, centre_masks, coins_b, full_column, interp, lagrange, leaves_b, mask_poly, omega_mean, pair_products, pair_value, q_polys, q_sum, row_value, row_values, rows_b, split, split_all, spread, spread_rows, sums_ok, term_values, witness_rows.
- sylvanite_core::nizk_decs. [H V] Commit/Job::put, Commit/Job::run, Commit/Job::scratch, absorb, absorb_root, brv, commit, degree_test, derive_leaf, dtag, encode_row, encode_rows, expand_r, finish, gamma_rows, hash_cosets, open_columns, or_shl, pack_lanes, point_powers, read_opened, read_z, root_ok, shr, start, subtree, uniform_vec.
- sylvanite_core::nizk_pk. [H V] add_off_subring, dot_all, element_weights, embedding_bits, folded, gram, gram_weights, group_forms, link, link_k, link_r, mac_column, pk_form, pk_forms, pk_witness, prove_b, prove_pk, push_all_doubles, push_bits, push_doubles, push_folded, **verify_pk**.
- sylvanite_core::nizk_proj. [H V] add_at, add_rows, add_word, double, exceeds, fill_buckets, gather, halve, lanes_add, lanes_at, lanes_neg, masked, plane, planes, project, project4, rows4, scatter, table, transposed, transposed_w, z_ok, z_shift, z_unshift.
- sylvanite_core::nizk_stmt. [H V] adjoint, column_acc, derived_of, forward, get_lane, interleave, intt_many, key_mul, ntt_many, push_lane, put_lane, row_mul, tag_mul, transpose_mul.
- sylvanite_core::nizk_vec. [H V] column, concat, cut, dots, kacc_finish, kacc_mac, kacc_mac_plane, kacc_new, kinv, kmat, kv_fold, kv_sub, kv_sum, kv_unit, lincomb, packed, placed, reversed, same, to_k, vadd, vscale, vsub, vsum, window.
- sylvanite_core::ntt. [H] Ntt::inv, gs_block, gs_layer, scale_all, trim_all. [H A FLD] Ntt::fwd, canon_all, ct_block, ct_layer. [H V FLD] Ntt::new, prepare, roots, roots_fill.
- sylvanite_core::pack. [H A V] bytes_to_words, word_at. [H V] compress_tw, compress_vec, decompress, decompress_vec, pack, packed_words, unpack, words_to_bytes.
- sylvanite_core::par. [H V] each, first.
- sylvanite_core::params. [B S A] MODE_PLAIN. [B S H A V FLD] FP_BYTES. [B S TC PW H A V SH] HW. [B S TC TS TD TW H A] REF_LEN. [B S TC TW PW H A V] DIGEST_BYTES. [H A V] FP_WORDS, MAX_INPUT_LEN, MAX_TAG_TRIES. [H V] MAX_BLIND_ATTEMPTS, MAX_KEYGEN_ATTEMPTS, MODE_BATCH, SK_BYTES.
- sylvanite_core::params_ctx. [H A V] Ctx::chi, Ctx::chunks, Ctx::fold, Ctx::folds, Ctx::inv_image_all. [H A V FLD] **Ctx::chi_all**, **Ctx::order_all**, embed. [H V] Ctx::a_entries, Ctx::len_beta, Ctx::len_m, Ctx::len_n, Ctx::slots, Ctx::slots_per_ct. [H V FLD] **Ctx::new**, inverses, log2, widen.
- sylvanite_core::params_prf. [H A V FLD] PRF_L. [H V FLD] PRF_G, PRF_P, TP0_256, TP0_64, Y0_256, Y0_64.
- sylvanite_core::phash. [H A V] check, output, point, start, tag_lift, tag_try, tweak, wide. [H V] coins, gaussians, key_id, proof_digest, statement.
- sylvanite_core::ring. [H A V FLD] Ring::ntt_vec. [H V] Ring::inner, Ring::intt_vec, Ring::matvec, Ring::matvec_t, Ring::scale. [H V FLD] Ring::new.
- sylvanite_core::rs. [H V] TwW/Clone::clone, canon_lanes, coset_fill, coset_tw, ct_block_w, ct_lanes, ct_layer_w, encode, first_layer, hold, last_layer, rs_encode, spread, tw_lanes, tw_table.
- sylvanite_core::sample. [H V] POOL_WORDS, base_fill, base_step, bits, cbd2, climb, coset, coset_round, coset_words, eq_mask, fast_mag, fill_pool, gauss, gauss_words, index_below, put_secret, shuffle, slow_mag, swap_secret.
- sylvanite_core::sample_table. [H V] FAST, SLOW.
- sylvanite_core::scheme. [B] **blind_with**, **generate_with**. [B S] **code_of**, equal_upper, **name**, **shape**. [S] **Plain/Erase::erase_eval**, **Plain/Erase::erase_secret**, **Plain/Erase::erase_state**, **Plain/Scheme::blind**, **Plain/Scheme::blind_coins**, **Plain/Scheme::blind_evaluate**, **Plain/Scheme::eval_ref**, **Plain/Scheme::evaluate**, **Plain/Scheme::evaluation_key**, **Plain/Scheme::evaluator**, **Plain/Scheme::finalize**, **Plain/Scheme::from_short**, **Plain/Scheme::generate**, **Plain/Scheme::generate_coins**, **Plain/Scheme::load**, **Plain/Scheme::secret_bytes**, **Plain/Scheme::secret_ref**, **Plain/Scheme::shorten**, **Plain/Scheme::validate**, **Plain/Scheme::verify**, **known**, seed_coins.
- sylvanite_core::server. [H A V] **evaluate**. [H V] **blind_evaluate**, chunk_values, decrypt, **load_ek**, **load_sk**, main_values, phase, phases, **put_ek**, respond, verify_request.
- sylvanite_core::server_check. [H A] raw_point, verify.
- sylvanite_core::sizes. [A] **evaluation_key**. [B S A] **response**. [B S H A] body_len, client_fixed, ct_len, key_fixed, **max_public_key**, **max_request**, **min_public_key**, **min_request**, words. [H A] **short_key**.
- sylvanite_core::slot. [H A V] Slots::centre, Slots::lift_with, Slots::round_lift, fixed, mul_t, round32, shift_add. [H A V FLD] low128. [H V] M24, Slots::pi, cols. [H V FLD] Slots::new, geometric, neg_inv128, plain_all, sum.
- sylvanite_core::sponge. [SH] **Shake256::absorb**, **Shake256::absorb_word**, **Shake256::block**, Shake256::byte, **Shake256::finish**, **Shake256::new**, Shake256Reader::byte, **Shake256Reader::squeeze**, absorb_words, **block4**, digest, **hash4**, **hash_block**, rate, xor4.
- sylvanite_core::suites. [B H FLD] suite. [B H V FLD] **P192T**, P192T_BD1, T256. [B TH H V FLD] **B192**, B192_BD1, NO_BD, T64, **V192**, **V192T**, V192T_BD1, V192_BD1. [H V] COS_T.
- sylvanite_core::sum. [SUM] bytes, client_nizk, context, decs, elements, eval_key, **evaluator**, field, four, group, ladder, matrix, one, pairs, params_a, pk_nizk, proj, ring, rows, **same**, segs, **server**, shape, signed, signed32, sizes, slots, suite, tws, wide, words, words32, zq.
- sylvanite_core::tags. [H A V] CHECK, H1, H2, TAG_HASH, tag. [H V] BLIND_HEDGE, BLIND_SEED, KEYGEN_SEED, KID, N_ABSORB, N_CHAL, N_COINS, N_INIT, N_LEAF, N_NODE, N_QUERY, N_ROOT, RHO, SYS_PK, X_A, X_BETA, X_E, X_GUARD, X_KEY, X_PRF_KEY, X_R, X_SLOTS, X_W, X_Y. [H V FLD] SYS_CLIENT.
- sylvanite_core::transcript. [H A] digest_from_bytes, le64. [H A V] Transcript::block, Transcript::digest, Transcript::field, Transcript::field_digest, Transcript::new. [H V] GRIND_STEP, Grind/Search::find, TRIES, contains, fresh, fs, grind, grind_range, insert_sorted, positions, queries, uniform, uniform_fill. [S H A] digest_to_bytes.
- sylvanite_core::wire. [H A V] differ, digest_at, digest_eq, get_fps, put_fp, put_fps, response_len. [H V] VERSION, body_words, ct_words, cu_words, get_body, get_ct, header, header_ok, put_body, put_ct.
- sylvanite_core::xof. [H V] Stream/Xof::fill, Stream/Xof::word, Stream::at_block, Stream::new, Stream::refill, copy_block, copy_words, hash, hash2. [X] **shake256**.
- sylvanite_core::zq. [H A V FLD] M26, M32, Zq::from_i64, Zq::mul_lazy, Zq::mul_tw, Zq::neg, Zq::redc, Zq::reduce, Zq::trim, Zq::vfrom_i64, csub. [H V] AccVec::axpy, AccVec::finish, AccVec::mac, AccVec::new, Zq::add, Zq::centre, Zq::dot, Zq::powers, Zq::sub, Zq::vadd, Zq::vcentre, Zq::vscale, Zq::vsub, axpy_big, axpy_small, prod_big, prod_small. [H V FLD] ACC0, M24, Tw/Clone::clone, Zq::fin, Zq::inv, Zq::mac, Zq::mul, Zq::new, Zq::pow, Zq::tw, bitlen, inv32, pow2, tw2.
- sylvanite_ct. [C] **barrier32**, **barrier64**, **barrier8**, **hide_ref**, **if_top_bit64**, **keep**, **public64**, **public_bool**, **public_slice**, **wasm_barrier32**, **wasm_barrier64**, **wasm_barrier8**.
- sylvanite_pw::envelope. [PW] ENVELOPE, disclose, enclose, mac, rw.
- sylvanite_pw::fail. [PW] check, need.
- sylvanite_pw::gate. [PW] answer, answers, enter, evaluate, **find**, plan, requests, sized, spend, unseen.
- sylvanite_pw::harden. [PW] Record::bytes, **Record::parse**, blank, **enrol**, **enrolled**, opened, or_decoy, or_random, **rekey**, sealed, **serve**, start, **verified**, **verify**.
- sylvanite_pw::hashing. [PW] **Frame::hash**, Frame::mask, **Frame::put**, Frame::put_all, block, **frame**, input, squeeze, stream, tag.
- sylvanite_pw::limit. [PW] bad, **enrolled**, give_back, reserve, settle, **verified**.
- sylvanite_pw::porter. [PW] again, again_ready, **begin**, checked, ended, enrol, first, heard, known, last, **local**, opened, **renew**, **resume**, set, short, sized, still, stored, taken, test, told.
- sylvanite_pw::quota. [PW] Allowance/Budget::take, bucket, **charge**, **spend**, times.
- sylvanite_pw::ready. [PW] **ready**.
- sylvanite_pw::refs. [PW] **code**, **lengths**, parameters, **stored**, **unstore**.
- sylvanite_pw::session. [PW] agree, all_same, ask, ask_into, ask_n, claim, enrolment, finalize, one.
- sylvanite_pw::stretch. [PW] **Stretch::bytes**, **Stretch::new**, Stretch::read, Stretch::same.
- sylvanite_pw::strings. [PW] end, eq, field32, field8, get32, get8, join, put32, put8, put_u32, **same**, take, xor.
- sylvanite_tokens::accept. [TC] MAX_CELLS, all_cells, among, cell_for, cell_ok, choose, **config_ok**, digest, first, fits, key_url, known, new_cell, same_cell, **secure**, serves, worse. [TC TW] MAX_TEXT, plain, **request_url**.
- sylvanite_tokens::auth. [TC TW] MAX_FIELD, blank, close, decoded, element, elements, extensions, fill, items, no_params, number, offer, param, put, put_extensions, **read_offers**, required, set, span, trim_end, trim_start, unquote, **write_credential**. [TW] **read_credential**, **write_offer**.
- sylvanite_tokens::b64. [TC TW TH] above, **decode**, digit, **encode**, loose, put, value, within.
- sylvanite_tokens::bytes. [TC] put16, put_vec16. [TC TD TW] **hex**. [TC TS TD TW] eq, put64. [TC TS TD TW TH] join. [TC TS TW] listed, lower, take. [TC TS TW TH T] **ct_eq**. [TC TW] add_digit, **get64**, parse_decimal, starts_with. [TW] decimal.
- sylvanite_tokens::desk. [TC] BAR, BARRED, BARRING, CLOSE, DAY, IDLE, LEASE, LIFE, LIST, OPEN, PASS, PEEK, RELEASE, TAKE, UNBAR, WORK, admit, **answers**, **due**, **emit**, ends, enter, **filed**, follow, goes, heard, **inner**, layout, lease_text, lists, **name**, **open**, **opens**, outer, own, pass, peeked, plan, read_lease, refuse, **resume**, **roomy**, **shelf**, **start**, swaps, **timely**, unbarred, wanted, yes.
- sylvanite_tokens::directory. [TC TD] all_later, **current**, is_newer, **key_path**, later, newer, ordered, **shipped**, **valid**, valid_in. [TC TD TW] **Entry/Clone::clone**, MAX_KEYS, TAIL, in_use, lasting, lasts, lingers, replaces, same_entry, **spaced**, together. [TC TS TD] **key_id**. [TC TS TD TW] clash, clash_any, clash_one, **entry_ok**, valid_at. [TD] HORIZON, MAX_AGE, early, ends_after, far, gone, has_kind, is_early, is_gone, of_kind. [TD TW] **contains**. [TS] repeats.
- sylvanite_tokens::engine. [T] PATIENCE, **begin**, blind, clear, enter, failed, finalize, **inner**, load, **new**, perform, **resume**, stale, step, timed, validate. [TC] SLACK. [TC T] **coins**.
- sylvanite_tokens::host. [TC] **answers**.
- sylvanite_tokens::issuer. [TS] all_ok, any_clash, clash, clashes, extensions_allowed, find, find_all, first_serving, gather, **keys_ok**, **limit**, **plan**, plan_one, **reply**, reply_one, response, serves.
- sylvanite_tokens::json. [TC TW] COLON, COMMA_OR_END, KEY, KEYS, KIND, MAX_DEPTH, MAX_LEN, MAX_MEMBERS, NAME, NAME_OR_END, NOTHING, NOT_AFTER, NOT_BEFORE, REFUSED, URI, VALUE, VALUE_OR_END, absent, add_name, between, close, deeper, digit, distinct, end_entry, end_word, enter, entry, entry_value, in_code, in_entry, in_escape, in_string, in_word, inside, is_ascii, is_colon, is_number, is_utf8, is_word, known, lead, leave, lex, lex_step, may_end, name, names_step, number_step, on_mark, on_scalar, on_text, outer_value, parse, parse_step, printable, **read_directory**, scalar, typed, unescape, utf8_step, value, within. [TW] put_entry, put_escaped, **write_directory**.
- sylvanite_tokens::kind. [TC] Kind/Clone::clone. [TC TS] AMORTIZED, GENERIC, MAX_BATCH, SINGLE, form. [TC TS TD TW] k, **kind**. [TC TW] **response_media**. [TH] **parameters**. [TS] LONGEST_REQUEST. [TS TW] **request_media**.
- sylvanite_tokens::lists. [TD] **dated**.
- sylvanite_tokens::mac. [TH T] **check**. [TS TW TH T] **mac**.
- sylvanite_tokens::machine. [TC] DAY, DONE, FORGET, KEY, MAX_RECORD, REFILL, SHOW, SKEW, TRIES, WALLET, add, add_read, add_swap, all_parts, append, begin_read, begin_swap, begun, blinded, bytes, chunks, count, drawn, due_read, due_swap, error, fail, finalized, finish, fit, flag, forget_read, forget_swap, have_key, inputs, key_check, key_fetched, key_get, key_new, key_old, key_read, key_seal, key_swap, key_text, lasting, list, listed, live, marked, need_key, others, pick, plan, posted, recent, refund, refund_read, refund_swap, responses, session_form, show, signed, **start**, stays, **step**, take_read, take_swap, takes, times, token, wallet, without. [TC T] FAILURES, **memory**.
- sylvanite_tokens::message. [TC] Token/Clone::clone, get_response, join_requests, response_list, split_responses. [TC TS] get_var, var_form. [TC TS TW] MAX_EXTENSIONS, all_names, between, **challenge_digest**, challenge_ok, extension_list, **get_be**, get_extension, get_extensions, get_len, **get_vec**, **is_extensions**, is_name, name_byte, names, put_be, put_len, put_var, put_vec, **token_input**, value, write_challenge. [TC TW] **allows_origin**, any_bare, **bare**, get_array, **get_token**, read_challenge, **write_request**, write_token. [TS] get_request, join_responses, put_response, read_request, request_list, split_requests. [TW] **TOKEN_LEN**, read_token.
- sylvanite_tokens::mirror. [TD] absent, behind, **first**, in_range, is_older, is_spent, merged, **next**, older, spent, withdraws. [TD TW] MAX_SEEN.
- sylvanite_tokens::origin. [TS] **check**, each_extensions, earlier, first_live, first_named, live, named, **offer**, open_end, **origin_ok**. [TS TW] challenge, **challenge_at**, context.
- sylvanite_tokens::record. [TC] Held/Clone::clone, MAX_OPEN, put_held, read_times, write_times, write_wallet. [TC TW] MAX_HELD, get_all_held, **get_count**, **get_held**, **read_wallet**. [TW] get_directory, get_entries, get_entry, put_directory, put_entries, put_entry, **read_mirror**, **write_mirror**.
- sylvanite_tokens::serve. [T] **admit**. [TS T] **answer**, evaluate, one.
- sylvanite_tokens::sha256. [TC TS TD TW TH] H0, K, compress, expand, load, output, pad, round, rounds, **sha256**.
- sylvanite_tokens::spent. [TS] MARGIN, MAX_LOGS, drop_old, holds, **insert**, latest_expired, **load_log**, **load_mark**, **new**, position, slot, sweep.
- sylvanite_tokens::table. [TS] MAX_ITEMS, chains, find, **new**, push. [TS TH] **hash**.

## Untranslated

Trusted. M marks a function that proved code calls through its model in lean/Sylvanite/TCB/Ct/Prim.lean.

| Kind | Item | Lines | Note |
|---|---|---|---|
| accessor | sylvanite::api::KeyRef::as_bytes | 3 | reads a field |
| accessor | sylvanite::api::KeyRef::key_id | 3 | reads a field |
| accessor | sylvanite::api::KeyRef::suite_id | 3 | reads a field |
| accessor | sylvanite::api::Output::as_bytes | 3 | reads a field |
| accessor | sylvanite::api::Output::new | 3 | reads a field |
| accessor | sylvanite::api::PublicKey::validated | 3 | wraps or reads a reference |
| accessor | sylvanite::api::Validated::from_protected_storage | 3 | wraps or reads a reference |
| accessor | sylvanite::api::Validated::reference | 3 | wraps or reads a reference |
| accessor | sylvanite::client::Client::into_store | 3 | reads a field |
| accessor | sylvanite::client::Limits/Default::default | 3 | reads a field |
| accessor | sylvanite::passwords::Dry/TryRng::try_fill_bytes | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::Dry/TryRng::try_next_u32 | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::Dry/TryRng::try_next_u64 | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::Local::cause | 4 | fields, constants and wrappers |
| accessor | sylvanite::passwords::Local::note | 9 | fields, constants and wrappers |
| accessor | sylvanite::passwords::Secret/Deref::deref | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::Stretch/Default::default | 7 | fields, constants and wrappers |
| accessor | sylvanite::passwords::Stretch::MIN | 5 | fields, constants and wrappers |
| accessor | sylvanite::passwords::door::Door::records | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::door::Door::retired | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::door::Door::set_keys | 5 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::door::Door::stopped | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::door::Door::with_imports | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::door::Door::with_slots | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::door::web | 8 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::keys::Key::key_ref | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::keys::Key::named | 6 | fields, constants and wrappers |
| accessor | sylvanite::passwords::keys::SecretKey::key_ref | 3 | fields, constants and wrappers |
| accessor | sylvanite::passwords::keys::SecretKey::named | 6 | fields, constants and wrappers |
| accessor | sylvanite::passwords::quota::MOVES | 1 | fields, constants and wrappers |
| accessor | sylvanite::passwords::quota::PER_ACCOUNT | 10 | fields, constants and wrappers |
| accessor | sylvanite::passwords::service::FAULT | 1 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::service::Service::faulted | 3 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::service::Service::keys | 3 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::service::Service::max_message | 3 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::service::Service::new | 4 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::service::Service::set_keys | 8 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::passwords::service::named | 4 | the lists of keys, without repeats; whether a key has met a fault |
| accessor | sylvanite::scheme::Scheme::code | 3 | reads a field |
| accessor | sylvanite::suite::Suite::EVALUATION_KEY_LEN | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::ID | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::MAX_PUBLIC_KEY_LEN | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::MAX_REQUEST_LEN | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::MIN_PUBLIC_KEY_LEN | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::MIN_REQUEST_LEN | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::OUTPUTS | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::RESPONSE_LEN | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::SECRET_KEY_LEN | 0 | the suite's constants |
| accessor | sylvanite::suite::Suite::SHORT_KEY_LEN | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::TAGGED | 1 | the suite's constants |
| accessor | sylvanite::suite::Suite::VERIFIABLE | 1 | the suite's constants |
| accessor | sylvanite::suite::_ | 1 | compile-time check |
| accessor | sylvanite::suite::name/Suite::PARAMS | 1 | the suite's constants |
| accessor | sylvanite::tokens::servers::Issuer::faulted | 3 | reads the latches |
| accessor | sylvanite::tokens::servers::IssuerKey::key_ref | 3 | reads a field |
| accessor | sylvanite::tokens::servers::IssuerKey::public_key | 3 | reads a field |
| accessor | sylvanite::tokens::servers::IssuerKey::valid | 3 | reads a field |
| accessor | sylvanite::tokens::servers::Origin::faulted | 3 | reads the latches |
| accessor | sylvanite::tokens::steps::Steps::answers | 3 | reads a field, passes fields to desk.rs, or a default |
| accessor | sylvanite::tokens::steps::Steps::config | 3 | reads a field, passes fields to desk.rs, or a default |
| accessor | sylvanite::tokens::steps::Steps::last | 3 | reads a field, passes fields to desk.rs, or a default |
| accessor | sylvanite::tokens::steps::failures | 3 | reads a field, passes fields to desk.rs, or a default |
| barrier | sylvanite_ct::check::mark (M) | 15 | empty assembly, black_box, select_unpredictable, the target |
| barrier | sylvanite_ct::check::public (M) | 21 | empty assembly, black_box, select_unpredictable, the target |
| barrier | sylvanite_ct::prim::hide32 (M) | 9 | empty assembly, black_box, select_unpredictable, the target |
| barrier | sylvanite_ct::prim::hide64 (M) | 9 | empty assembly, black_box, select_unpredictable, the target |
| barrier | sylvanite_ct::prim::hide_ref (M) | 3 | empty assembly, black_box, select_unpredictable, the target |
| barrier | sylvanite_ct::prim::select64 (M) | 3 | empty assembly, black_box, select_unpredictable, the target |
| barrier | sylvanite_ct::prim::wasm (M) | 3 | empty assembly, black_box, select_unpredictable, the target |
| dispatch | sylvanite::api::ClientState::finalize | 3 | calls the core |
| dispatch | sylvanite::api::ClientState::finalize_batch | 3 | calls the core |
| dispatch | sylvanite::api::Evaluator::evaluate | 3 | calls the core |
| dispatch | sylvanite::api::Evaluator::faulted | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::api::Evaluator::from_bytes | 3 | calls the core |
| dispatch | sylvanite::api::Evaluator::key_ref | 3 | calls the core |
| dispatch | sylvanite::api::Evaluator::verify | 3 | calls the core |
| dispatch | sylvanite::api::KeyRef::from_bytes | 3 | calls the core |
| dispatch | sylvanite::api::Output/PartialEq::eq | 3 | calls the core |
| dispatch | sylvanite::api::Output::matches | 3 | calls the core |
| dispatch | sylvanite::api::PublicKey::blind | 7 | calls the core |
| dispatch | sylvanite::api::PublicKey::from_short | 4 | calls the core |
| dispatch | sylvanite::api::PublicKey::key_ref | 3 | calls the core |
| dispatch | sylvanite::api::PublicKey::shorten | 3 | calls the core |
| dispatch | sylvanite::api::PublicKey::validate | 4 | calls the core |
| dispatch | sylvanite::api::PublicKey::validate_any | 4 | calls the core |
| dispatch | sylvanite::api::Server::blind_evaluate | 3 | calls the core |
| dispatch | sylvanite::api::Server::check_public_key | 3 | calls the core |
| dispatch | sylvanite::api::Server::evaluate | 3 | calls the core |
| dispatch | sylvanite::api::Server::evaluation_key | 3 | calls the core |
| dispatch | sylvanite::api::Server::faulted | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::api::Server::from_bytes | 3 | calls the core |
| dispatch | sylvanite::api::Server::from_seed | 3 | calls the core |
| dispatch | sylvanite::api::Server::from_seed_expecting | 3 | calls the core |
| dispatch | sylvanite::api::Server::key_ref | 3 | calls the core |
| dispatch | sylvanite::api::Server::made | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::api::Server::public_key | 3 | calls the core |
| dispatch | sylvanite::api::Server::to_bytes | 3 | calls the core |
| dispatch | sylvanite::api::derive_seed | 3 | calls the core |
| dispatch | sylvanite::client::Client::new | 3 | calls the holder |
| dispatch | sylvanite::client::Client::open | 3 | calls the holder |
| dispatch | sylvanite::client::Client::open_trusted | 3 | calls the holder |
| dispatch | sylvanite::latch::Closing/Drop::drop | 3 | compares the check value around a call and stops a key at its first Fault; modelled in Spec/Fault (latch, sums) |
| dispatch | sylvanite::latch::Latch::closed | 3 | compares the check value around a call and stops a key at its first Fault; modelled in Spec/Fault (latch, sums) |
| dispatch | sylvanite::latch::Latch::new | 3 | compares the check value around a call and stops a key at its first Fault; modelled in Spec/Fault (latch, sums) |
| dispatch | sylvanite::latch::Latch::run | 18 | compares the check value around a call and stops a key at its first Fault; modelled in Spec/Fault (latch, sums) |
| dispatch | sylvanite::latch::Latch::store | 3 | compares the check value around a call and stops a key at its first Fault; modelled in Spec/Fault (latch, sums) |
| dispatch | sylvanite::passwords::Local/Host::blind | 4 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::Local/Host::evaluate | 4 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::Local/Host::finalize | 3 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::Local/Host::shape | 3 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::Stretch::new | 3 | one call of code/pw |
| dispatch | sylvanite::passwords::door::Door::begin | 15 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::change | 3 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::check | 3 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::enrol | 3 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::finish | 15 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::open | 15 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::read | 7 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::renew | 9 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::resume | 15 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::Door::set | 3 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::expected | 4 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::init | 6 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::door::own | 3 | one call of porter.rs for each step; a reply of the wrong length is passed on as an error |
| dispatch | sylvanite::passwords::keys::Key::from_stored | 8 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::keys::Key::to_stored | 3 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::keys::Key::validate | 10 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::keys::SecretKey::from_bytes | 4 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::keys::SecretKey::generate | 4 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::keys::SecretKey::new | 8 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::keys::SecretKey::to_bytes | 4 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::keys::key_of | 3 | one call of code/pw |
| dispatch | sylvanite::passwords::keys::scheme | 5 | picks the scheme that a reference names and calls the library (HostSpec) |
| dispatch | sylvanite::passwords::service::Service::under | 12 | one call of code/pw |
| dispatch | sylvanite::scheme::Dispatch/Scheme::blind | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::blind_coins | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::blind_evaluate | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::eval_ref | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::evaluate | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::evaluation_key | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::finalize | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::from_short | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::generate_coins | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::secret_bytes | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::secret_ref | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::shorten | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::validate | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Dispatch/Scheme::verify | 3 | the same call in the core; the caller supplies fresh coins |
| dispatch | sylvanite::scheme::Eval::evaluate | 3 | calls the core |
| dispatch | sylvanite::scheme::Eval::faulted | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Eval::key_ref | 3 | calls the core |
| dispatch | sylvanite::scheme::Eval::load | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Eval::run | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Eval::sealed | 5 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Eval::value | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Eval::verify | 3 | calls the core |
| dispatch | sylvanite::scheme::Key::blind | 7 | calls the core |
| dispatch | sylvanite::scheme::Scheme::from_code | 3 | calls the core |
| dispatch | sylvanite::scheme::Scheme::from_name | 3 | calls the core |
| dispatch | sylvanite::scheme::Scheme::generate | 3 | calls the core |
| dispatch | sylvanite::scheme::Scheme::name | 3 | calls the core |
| dispatch | sylvanite::scheme::Scheme::shape | 3 | calls the core |
| dispatch | sylvanite::scheme::Secret::blind_evaluate | 3 | calls the core |
| dispatch | sylvanite::scheme::Secret::evaluation_key | 3 | calls the core |
| dispatch | sylvanite::scheme::Secret::faulted | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Secret::key_ref | 3 | calls the core |
| dispatch | sylvanite::scheme::Secret::load | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Secret::made | 5 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Secret::run | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Secret::sealed | 5 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::Secret::to_bytes | 3 | calls the core |
| dispatch | sylvanite::scheme::Secret::value | 3 | stores the check value of a second load; reads the latch |
| dispatch | sylvanite::scheme::State::finalize | 6 | calls the core |
| dispatch | sylvanite::stored::LEN | 0 | check value of a stored key, by the core's derive_seed and same_bytes |
| dispatch | sylvanite::stored::add_check | 3 | check value of a stored key, by the core's derive_seed and same_bytes |
| dispatch | sylvanite::stored::check | 3 | check value of a stored key, by the core's derive_seed and same_bytes |
| dispatch | sylvanite::stored::strip_check | 5 | check value of a stored key, by the core's derive_seed and same_bytes |
| dispatch | sylvanite::tokens::TokenType::from_name | 3 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::TokenType::new | 4 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::TokenType::of | 3 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::demand::Error/From::from | 9 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::ON_DEMAND | 0 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::OnDemand::into_store | 3 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::OnDemand::open | 7 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::OnDemand::token | 19 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::Ticket::header | 8 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::Ticket::info | 3 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::Ticket::input | 3 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::demand::Ticket::request | 3 | issuance on demand: message.rs and auth.rs joined to Client; under no claim |
| dispatch | sylvanite::tokens::lists::key_path | 3 | directory::key_path |
| dispatch | sylvanite::tokens::servers::Issuer::answer | 19 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Issuer::directory | 3 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Issuer::max_request | 3 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Issuer::new | 9 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Issuer::public_key | 3 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::IssuerKey::from_bytes | 6 | generates, loads or validates a key through Dispatch |
| dispatch | sylvanite::tokens::servers::IssuerKey::generate | 4 | generates, loads or validates a key through Dispatch |
| dispatch | sylvanite::tokens::servers::Origin::challenge | 5 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Origin::new | 16 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Origin::redeem | 12 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Origin::store_stopped | 3 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::Origin::with_contexts | 7 | plan, charge, then serve::answer; serve::admit, then record |
| dispatch | sylvanite::tokens::servers::OriginKey::from_bytes | 5 | generates, loads or validates a key through Dispatch |
| dispatch | sylvanite::tokens::steps::Steps::open | 9 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::steps::Steps::renew | 6 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::steps::Steps::run | 28 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::steps::Steps::start | 4 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::steps::Steps::step | 4 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite::tokens::steps::defaults | 16 | calls desk.rs until a step needs I/O; names the OPRF's error |
| dispatch | sylvanite_ct::cpu::FOUND | 1 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::LIMIT | 1 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::avx2 | 3 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::avx512 | 6 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::detect | 21 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::found | 8 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::from_u8 | 6 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::level | 3 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::limit | 3 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::on_avx2 | 3 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::on_avx512 | 3 | which instructions the processor has; calls a closure compiled for them |
| dispatch | sylvanite_ct::cpu::on_base | 3 | which instructions the processor has; calls a closure compiled for them |
| erasure | sylvanite::api::Output/Clone::clone | 3 | copies under guarded |
| erasure | sylvanite::api::Output/Drop::drop | 3 | erases on drop |
| erasure | sylvanite::api::Output/Zeroize::zeroize | 3 | erases a result that is not returned |
| erasure | sylvanite::passwords::PLAIN | 4 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::Secret/Clone::clone | 3 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::Secret/PartialEq::eq | 3 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::Secret::copy | 5 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::message | 7 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::pack | 5 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::run | 17 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::small | 7 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::passwords::unpack | 3 | refuses messages of 8 MiB and other strings of 1 MiB or more; erases stack and registers, keeps keys on the heap; an error leaves the guard with all its bytes defined |
| erasure | sylvanite::scheme::Eval/Drop::drop | 3 | erases on drop |
| erasure | sylvanite::scheme::Secret/Drop::drop | 3 | erases on drop |
| erasure | sylvanite::scheme::State/Drop::drop | 3 | erases on drop |
| erasure | sylvanite::tokens::demand::Ticket/Drop::drop | 4 | erases nonce and authenticator |
| erasure | sylvanite::tokens::servers::Origin/Drop::drop | 3 | erases the MAC keys |
| erasure | sylvanite::tokens::steps::Steps/Drop::drop | 3 | erases the MAC keys |
| erasure | sylvanite::tokens::steps::hold | 3 | an action leaves the guard in a box |
| erasure | sylvanite_ct::guard::Guard/Drop::drop | 5 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::WIPED_STACK | 1 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::barrier | 7 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::dit_is_on | 14 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::enter | 16 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::features | 10 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::gains_by_ssbd | 14 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::leave | 10 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::registers | 36 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::saved | 8 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::seven | 3 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::arch::width | 10 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::dit_is_on | 3 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::drain | 6 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::guarded | 23 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::guard::stack | 4 | clears stack and registers, sets DIT |
| erasure | sylvanite_ct::wiping::Wiping/GlobalAlloc::alloc | 4 | zeroes freed blocks, and keeps them away from the allocator's links |
| erasure | sylvanite_ct::wiping::Wiping/GlobalAlloc::alloc_zeroed | 4 | zeroes freed blocks, and keeps them away from the allocator's links |
| erasure | sylvanite_ct::wiping::Wiping/GlobalAlloc::dealloc | 8 | zeroes freed blocks, and keeps them away from the allocator's links |
| erasure | sylvanite_ct::wiping::head | 3 | zeroes freed blocks, and keeps them away from the allocator's links |
| erasure | sylvanite_ct::wiping::inside | 4 | zeroes freed blocks, and keeps them away from the allocator's links |
| erasure | sylvanite_ct::wiping::wider | 3 | zeroes freed blocks, and keeps them away from the allocator's links |
| external | sylvanite::passwords::Local/Host::hard | 12 | Argon2id (HostSpec.hard) |
| external | sylvanite::passwords::Local::legacy | 6 | Argon2id at the settings of an imported record |
| external | sylvanite::passwords::argon2id | 14 | Argon2id (HostSpec.hard) |
| ffi | sylvanite_ct::guard::arch::ask_system | 15 | asks the system for DIT and SB |
| ffi | sylvanite_ct::guard::bypass::CHOSEN | 0 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::bypass::DISABLED | 0 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::bypass::ENABLED | 0 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::bypass::control | 6 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::bypass::get | 3 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::bypass::set | 3 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::ssbd | 7 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::ssbd::Enable/Drop::drop | 3 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_ct::guard::ssbd_is_on | 4 | asks the system to disable speculative store bypass for the thread |
| ffi | sylvanite_wasm::ALLOCATOR | 1 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::Args::bytes | 5 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::Args::number | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::Args::rest | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::Args::text | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::Args::token_type | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::Args::with | 8 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::INPUT | 1 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::OBJECTS | 1 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::OUTPUT | 1 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::_::__rust_alloc | 1 | written by #[global_allocator] |
| ffi | sylvanite_wasm::_::__rust_alloc_zeroed | 1 | written by #[global_allocator] |
| ffi | sylvanite_wasm::_::__rust_dealloc | 1 | written by #[global_allocator] |
| ffi | sylvanite_wasm::_::__rust_realloc | 1 | written by #[global_allocator] |
| ffi | sylvanite_wasm::answer | 7 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::arg | 6 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::clear | 4 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::client::client_answers | 10 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::client_new | 20 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::client_opens | 10 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::client_start | 13 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::client_step | 14 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::client_ticket_header | 13 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::client_ticket_new | 16 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::client_ticket_request | 10 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::event | 10 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::list | 3 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::list_key | 13 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::put_io | 19 | encodes settings, actions and events |
| ffi | sylvanite_wasm::client::secure | 10 | encodes settings, actions and events |
| ffi | sylvanite_wasm::free | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::holder::call | 13 | arguments and results of begin and resume |
| ffi | sylvanite_wasm::holder::holder_begin | 14 | arguments and results of begin and resume |
| ffi | sylvanite_wasm::holder::holder_new | 14 | arguments and results of begin and resume |
| ffi | sylvanite_wasm::holder::holder_resume | 13 | arguments and results of begin and resume |
| ffi | sylvanite_wasm::holder::put_reply | 17 | arguments and results of begin and resume |
| ffi | sylvanite_wasm::holder::put_turn | 5 | arguments and results of begin and resume |
| ffi | sylvanite_wasm::oprf_blind | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::oprf_blind_evaluate | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::oprf_evaluate | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::oprf_evaluator | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::oprf_finalize | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::oprf_generate | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::oprf_server | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::oprf_validate | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::put | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::put_number | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::put_object | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::result | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::result_len | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::results | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::run | 12 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::shape | 8 | one call of code/bridge each |
| ffi | sylvanite_wasm::stack_high | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::stack_low | 3 | buffers, and the table as the token operations use them |
| ffi | sylvanite_wasm::whole | 8 | buffers, and the table as the token operations use them |
| format | sylvanite::api::Output/Debug::fmt | 3 | prints no secret |
| format | sylvanite::client::ClientError/Display::fmt | 3 | names of errors |
| format | sylvanite::client::ClientError/From::from | 10 | names of errors |
| format | sylvanite::passwords::Error/Display::fmt | 14 | texts and names of errors |
| format | sylvanite::passwords::Error/From::from | 5 | texts and names of errors |
| format | sylvanite::passwords::Error/From::from~2 | 11 | texts and names of errors |
| format | sylvanite::passwords::Secret/Debug::fmt | 3 | texts and names of errors |
| format | sylvanite::tokens::DIRECTORY_PATH | 0 | names and numbers of errors |
| format | sylvanite::tokens::Error/Display::fmt | 18 | names and numbers of errors |
| format | sylvanite::tokens::Error/From::from | 5 | names and numbers of errors |
| format | sylvanite::tokens::Error/From::from~2 | 5 | names and numbers of errors |
| format | sylvanite::tokens::Error/From::from~3 | 3 | names and numbers of errors |
| format | sylvanite::tokens::OPRF | 1 | names and numbers of errors |
| format | sylvanite::tokens::WINDOW | 1 | names and numbers of errors |
| format | sylvanite::tokens::servers::IssuerKey::origin_key | 3 | keys as bytes with a check value |
| format | sylvanite::tokens::servers::IssuerKey::to_bytes | 3 | keys as bytes with a check value |
| format | sylvanite::tokens::servers::entry | 3 | keys as bytes with a check value |
| format | sylvanite::tokens::servers::seal | 4 | keys as bytes with a check value |
| format | sylvanite::tokens::servers::unseal | 6 | keys as bytes with a check value |
| format | sylvanite::tokens::text | 3 | names and numbers of errors |
| format | sylvanite_core::error::ApiError/Display::fmt | 13 | fixed strings; translated, no theorem |
| io | sylvanite::client::Client::cancel | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::Client::finalize | 9 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::Client::load | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::Client::run | 21 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::Client::validate | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::MemoryStore/Store::lock | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::MemoryStore/Store::read | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::MemoryStore/Store::release | 1 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::MemoryStore/Store::swap | 7 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::client::bounded | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore/Store::lock | 5 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore/Store::read | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore/Store::release | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore/Store::swap | 3 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore::current | 9 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore::hold | 4 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore::open | 12 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::file::FileStore::replace | 8 | reads the record, calls begin, writes, calls resume |
| io | sylvanite::passwords::door::Hidden/Cell::read | 3 | the stores of records and of the decoy secret |
| io | sylvanite::passwords::door::Hidden/Cell::write | 3 | the stores of records and of the decoy secret |
| io | sylvanite::passwords::door::Seen/Records::get | 3 | the stores of records and of the decoy secret |
| io | sylvanite::passwords::door::Seen/Records::swap | 3 | the stores of records and of the decoy secret |
| io | sylvanite::passwords::limit::Entry/Drop::drop | 6 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Entry/Ledger::write | 12 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Entry::leave | 6 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Failures::in_memory | 3 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Failures::new | 4 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Failures::now | 9 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Failures::unit | 5 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Failures::until | 4 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Failures::with_rate | 3 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::NAME | 1 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::PER_SERVER | 1 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::Slot/Drop::drop | 4 | how many steps compute at once |
| io | sylvanite::passwords::limit::Slots/Default::default | 3 | how many steps compute at once |
| io | sylvanite::passwords::limit::Slots::new | 3 | how many steps compute at once |
| io | sylvanite::passwords::limit::Slots::wait | 4 | how many steps compute at once |
| io | sylvanite::passwords::limit::full_at | 4 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::limit::system_ms | 3 | the ledger of refused answers (LedgerSpec), the clock |
| io | sylvanite::passwords::quota::Answers/Cache::get | 3 | cache of answers (CacheSpec) |
| io | sylvanite::passwords::quota::Answers::insert | 9 | cache of answers (CacheSpec) |
| io | sylvanite::passwords::quota::Answers::new | 3 | cache of answers (CacheSpec) |
| io | sylvanite::passwords::quota::Answers::settle | 9 | cache of answers (CacheSpec) |
| io | sylvanite::passwords::quota::MARK | 1 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Quota::accounts | 3 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Quota::moves | 3 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Quota::new | 10 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Quota::start_journal | 4 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Quota::with_clock | 3 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Row/Drop::drop | 4 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Row/Table::write | 7 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Row::flush | 20 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::State::compact | 10 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::State::record | 15 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::State::sweep | 5 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::TORN | 0 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Turn/Drop::drop | 9 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::Turns::wait | 11 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::WAITING | 0 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::empty | 3 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::entry | 5 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::quota::parsed | 5 | quota table with its journal, and the turns of handles (TableSpec) |
| io | sylvanite::passwords::store::Arc/Store::get | 3 | records with compare-and-swap |
| io | sylvanite::passwords::store::Arc/Store::swap | 3 | records with compare-and-swap |
| io | sylvanite::passwords::store::Directory/Store::get | 9 | records with compare-and-swap |
| io | sylvanite::passwords::store::Directory/Store::swap | 17 | records with compare-and-swap |
| io | sylvanite::passwords::store::Directory::create | 8 | records with compare-and-swap |
| io | sylvanite::passwords::store::Directory::open | 15 | records with compare-and-swap |
| io | sylvanite::passwords::store::Directory::path | 10 | records with compare-and-swap |
| io | sylvanite::passwords::store::Directory::values | 6 | records with compare-and-swap |
| io | sylvanite::passwords::store::Lock::held | 7 | records with compare-and-swap |
| io | sylvanite::passwords::store::Memory/Store::get | 3 | records with compare-and-swap |
| io | sylvanite::passwords::store::Memory/Store::swap | 11 | records with compare-and-swap |
| io | sylvanite::passwords::store::lock_file | 8 | records with compare-and-swap |
| io | sylvanite::passwords::store::private | 6 | records with compare-and-swap |
| io | sylvanite::passwords::store::unchanged | 6 | records with compare-and-swap |
| io | sylvanite::passwords::store::write_private | 18 | records with compare-and-swap |
| io | sylvanite::tokens::client::Client::authorize | 12 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::forget | 13 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::held | 10 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::new | 20 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::once | 4 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::refill | 9 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::run | 39 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::with_clock | 4 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Client::write | 9 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::RecordFiles/Records::read | 6 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::RecordFiles/Records::turn | 7 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::RecordFiles/Records::update | 13 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::RecordFiles::open | 4 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::RecordFiles::path | 3 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::Settings::new | 5 | performs the reads, writes and requests |
| io | sylvanite::tokens::client::secure | 3 | performs the reads, writes and requests |
| io | sylvanite::tokens::now | 3 | performs the reads, writes and requests |
| io | sylvanite::tokens::store::Arc/SpentStore::insert | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Arc/SpentStore::stopped | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Files/Disk::append | 12 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Files/Disk::mark | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Files/Disk::remove | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Files/Disk::unmark | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Files::delete | 6 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Files::run | 8 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Lock::held | 7 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::Lock::take | 11 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::NoDisk/Disk::append | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::NoDisk/Disk::mark | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::NoDisk/Disk::remove | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::NoDisk/Disk::unmark | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::SpentFiles/SpentStore::insert | 7 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::SpentFiles/SpentStore::stopped | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::SpentFiles::create | 5 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::SpentFiles::open | 19 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::SpentMemory/Default::default | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::SpentMemory/SpentStore::insert | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::SpentStore::stopped | 3 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::private_dir | 11 | the disk of Spec/Tokens/Disk, under a lock |
| io | sylvanite::tokens::store::sync | 3 | the disk of Spec/Tokens/Disk, under a lock |
| logic | sylvanite::passwords::door::Door::import | 6 | imports and resets around porter.rs: which password it gets, when a pass becomes a change, which record a write replaces, no write under a key that has left |
| logic | sylvanite::passwords::door::Door::reset | 5 | imports and resets around porter.rs: which password it gets, when a pass becomes a change, which record a write replaces, no write under a key that has left |
| logic | sylvanite::passwords::door::Door::step | 12 | imports and resets around porter.rs: which password it gets, when a pass becomes a change, which record a write replaces, no write under a key that has left |
| logic | sylvanite::passwords::door::Door::test | 27 | imports and resets around porter.rs: which password it gets, when a pass becomes a change, which record a write replaces, no write under a key that has left |
| logic | sylvanite::passwords::door::Parts::step | 7 | imports and resets around porter.rs: which password it gets, when a pass becomes a change, which record a write replaces, no write under a key that has left |
| logic | sylvanite::passwords::door::Shelf/Records::get | 4 | imports and resets around porter.rs: which password it gets, when a pass becomes a change, which record a write replaces, no write under a key that has left |
| logic | sylvanite::passwords::door::Shelf/Records::swap | 8 | imports and resets around porter.rs: which password it gets, when a pass becomes a change, which record a write replaces, no write under a key that has left |
| logic | sylvanite::passwords::door::stand_in | 3 | imported records: the format, the limits on costs, and the hash that stands for the password |
| logic | sylvanite::passwords::keys::apart | 4 | the second call on the reserve for moves; keys without repeats; caps on entries that lie ahead |
| logic | sylvanite::passwords::legacy::is_imported | 3 | imported records: the format, the limits on costs, and the hash that stands for the password |
| logic | sylvanite::passwords::legacy::parse | 15 | imported records: the format, the limits on costs, and the hash that stands for the password |
| logic | sylvanite::passwords::legacy::read | 9 | imported records: the format, the limits on costs, and the hash that stands for the password |
| logic | sylvanite::passwords::legacy::split | 5 | imported records: the format, the limits on costs, and the hash that stands for the password |
| logic | sylvanite::passwords::limit::Entry/Ledger::read | 7 | takes the turn; caps an entry that lies more than an hour ahead |
| logic | sylvanite::passwords::quota::Quota::row | 14 | the second call on the reserve for moves; keys without repeats; caps on entries that lie ahead |
| logic | sylvanite::passwords::quota::Quota::with_journal | 32 | the second call on the reserve for moves; keys without repeats; caps on entries that lie ahead |
| logic | sylvanite::passwords::quota::Row/Table::read | 16 | the second call on the reserve for moves; keys without repeats; caps on entries that lie ahead |
| logic | sylvanite::passwords::service::Service::answer | 11 | the second call on the reserve for moves; keys without repeats; caps on entries that lie ahead |
| logic | sylvanite::scheme::Dispatch/Scheme::evaluator | 3 | the call in the core, a second load and field_ok |
| logic | sylvanite::scheme::Dispatch/Scheme::generate | 3 | the call in the core, a second load and field_ok |
| logic | sylvanite::scheme::Dispatch/Scheme::load | 3 | the call in the core, a second load and field_ok |
| logic | sylvanite::scheme::field_ok | 6 | at each load: 2^(g l) = 1 modulo p, else Fault |
| logic | sylvanite::tokens::client::CHECK | 0 | the check value of a stored record; tested |
| logic | sylvanite::tokens::client::DAMAGED | 1 | the check value of a stored record; tested |
| logic | sylvanite::tokens::client::check | 3 | the check value of a stored record; tested |
| logic | sylvanite::tokens::client::opened | 4 | the check value of a stored record; tested |
| logic | sylvanite::tokens::client::parts | 6 | the date of a list; site and scheme of a URL; which challenge and site get a token on demand |
| logic | sylvanite::tokens::client::sealed | 3 | the check value of a stored record; tested |
| logic | sylvanite::tokens::demand::Ticket::new | 14 | the date of a list; site and scheme of a URL; which challenge and site get a token on demand |
| logic | sylvanite::tokens::lists::current_key | 4 | the date of a list; site and scheme of a URL; which challenge and site get a token on demand |
| logic | sylvanite::tokens::lists::publish | 27 | mirror.rs on a stored state, with its own checks of the stored state, the address, the size and the waiting times |
| logic | sylvanite::tokens::store::Checked::insert | 20 | a second copy of key, mark, expiries and lengths around spent::insert; tested |
| logic | sylvanite::tokens::store::Checked::intact | 8 | a second copy of key, mark, expiries and lengths around spent::insert; tested |
| logic | sylvanite::tokens::store::Checked::new | 4 | a second copy of key, mark, expiries and lengths around spent::insert; tested |
| randomness | sylvanite::api::PublicKey::blind_batch | 14 | draws the bytes, calls the core |
| randomness | sylvanite::api::Server::generate | 6 | draws the bytes, calls the core |
| randomness | sylvanite::api::random | 5 | the caller's bytes, XORed with the system's |
| randomness | sylvanite::client::Client::blind | 13 | draws the job's number |
| randomness | sylvanite::client::Dry/Rand::draw | 3 | draws the job's number |
| randomness | sylvanite::coins::R/Coins::coins | 7 | the caller's bytes, XORed with the system's |
| randomness | sylvanite::coins::mix | 6 | the caller's bytes, XORed with the system's |
| randomness | sylvanite::coins::mix_from | 8 | the caller's bytes, XORed with the system's |
| randomness | sylvanite::passwords::Local/Host::rand | 5 | the caller's generator (HostSpec.rand) |
| randomness | sylvanite::scheme::R/Entropy::fill | 3 | bytes from the caller's or the host's generator |
| randomness | sylvanite::scheme::Source/Rand::draw | 4 | bytes from the caller's or the host's generator |
| randomness | sylvanite::tokens::draw | 4 | random bytes for engine.rs and serve.rs |
| randomness | sylvanite::tokens::store::Checked::table | 4 | key of the hash tables; only speed depends on it |
| randomness | sylvanite_wasm::Host/Rand::draw | 4 | bytes from the caller's or the host's generator |
| randomness | sylvanite_wasm::Host/TryRng::try_fill_bytes | 4 | bytes from the caller's or the host's generator |
| randomness | sylvanite_wasm::Host/TryRng::try_next_u32 | 3 | bytes from the caller's or the host's generator |
| randomness | sylvanite_wasm::Host/TryRng::try_next_u64 | 3 | bytes from the caller's or the host's generator |

## Test or demo only

- sylvanite_reduce::books: count, field, join, member, pair, parse, rand, req_id, word
- sylvanite_reduce::cache: advance, again, answer, answered, load, on_eval, ready, shared, start, step
- sylvanite_reduce::consts: GAUSS_B192, GAUSS_P192T, GAUSS_V192, GAUSS_V192T
- sylvanite_reduce::draw: gauss, gauss_one, gauss_words, pass, small, small_words, uniform, uniform_ring, wide
- sylvanite_reduce::dummy: accepts, again, answer, blind, load, permit, pick, prepare, reference, renew, short, stored, verified, vet
- sylvanite_reduce::extract: basis, children, content, divide, eval, extract, gather, good, nodal, note, resolve, slot
- sylvanite_reduce::forger: answered, blinded, call, checked, closing, copy, done, enliven, evaluated, finishing, forge, hash, idle, is_live, label, last, leak, made, making, named, next_key, on_corrupt, on_eval, on_finish, on_hash, on_key, on_request, on_value, one, out, outs, patch, pay, point, ready, relay, repeated, requested, rest, session, step, tested, trying, two, unstarted, value, valued, verdict, vetted
- sylvanite_reduce::guess: answer, evaluated, loaded, make, mint, new_key, nothing, on_call, on_key, own, ready, seeded, step, test, tested, zero
- sylvanite_reduce::keys: key_b, key_prf, key_uv, mix, sample, start, symbol, wides, words_b, words_p, words_prf, words_uv
- sylvanite_reduce::layer: down, flag, has, not_coins, num, reply, unnum, with_outs
- sylvanite_reduce::omu: ask, asking, coins, judged, key, key_words, on_eval, on_hash, on_pair, one, putting, ready, seeded, step, test, verdict
- sylvanite_reduce::publish: block_at, complete, digests, entry, fake_rows, is_public, publish, push_blocks, push_entry, push_leaves, push_nodes, replace, resample, simulate, string, try_key, words
- sylvanite_reduce::serve: begin, close, count, encoded, enter, first_blocks, full, hashed, judge, open, points, probe, reply, seen_key, slots_of, symbols, tally, witness
- sylvanite_reduce::sponge: back, extend, grow, key, longer, probe, record, start, unpad
- sylvanite_reduce::table: answer, empty, hash, live, mark, private, private_key, public_key, put, undo, word
- sylvanite_reduce::trie: bit, close, descend, get, next, open, same, set, share
- sylvanite_reduce::victim: attempt, byte, copies, enrol, finish, full, inputs, loaded, nothing, on_password, picked, prepared, ready, refused, shared, short, start, status, step, trying, unstarted, uses, verdict

## Derived impls that no theorem reaches

- sylvanite::api::KeyRef: Clone, Debug, Eq, Hash, PartialEq
- sylvanite::api::Validated: Clone, Debug, Eq, Hash, PartialEq
- sylvanite::client::ClientError: Clone, Debug, Eq, PartialEq
- sylvanite::client::Limits: Clone, Debug
- sylvanite::client::MemoryStore: Default
- sylvanite::passwords::Error: Clone, Debug, Eq, PartialEq
- sylvanite::passwords::Route: Clone, Debug, Eq, PartialEq
- sylvanite::passwords::Secret: Default
- sylvanite::passwords::Stretch: Clone, Debug, Eq, PartialEq
- sylvanite::passwords::door::Note: Default
- sylvanite::passwords::keys::Key: Clone
- sylvanite::passwords::keys::SecretKey: Clone
- sylvanite::passwords::quota::State: Default
- sylvanite::passwords::quota::Turns: Default
- sylvanite::passwords::store::Memory: Default
- sylvanite::scheme::Key: Clone
- sylvanite::scheme::Scheme: Clone, Debug, Eq, Hash, PartialEq
- sylvanite::suite::name: Clone, Debug
- sylvanite::tokens::Error: Clone, Debug, Eq, PartialEq
- sylvanite::tokens::TokenType: Clone, Debug
- sylvanite::tokens::servers::Reply: Clone, Debug, Default, Eq, PartialEq
- sylvanite_bridge::holder::Why: Clone
- sylvanite_bridge::ops::Fail: Clone
- sylvanite_core::error::ApiError: Clone, Debug, Eq, PartialEq
- sylvanite_core::ext::Ext: Clone
- sylvanite_core::fp::FpCtx: Clone
- sylvanite_core::nizk_proj::Seg: Clone
- sylvanite_core::nizk_stmt::Shape: Clone
- sylvanite_core::params::ClientNizk: Clone
- sylvanite_core::params::Group: Clone
- sylvanite_core::params::Ladder: Clone
- sylvanite_core::params::PkNizk: Clone
- sylvanite_core::params::Suite: Clone
- sylvanite_core::params_ctx::Error: Clone, Debug, Eq, PartialEq
- sylvanite_core::scheme::Shape: Clone
- sylvanite_core::zq::Acc: Clone
- sylvanite_core::zq::Zq: Clone
- sylvanite_ct::cpu::Level: Clone, Debug, Eq, Ord, PartialEq, PartialOrd
- sylvanite_pw::fail::Error: Clone, Debug, Eq, PartialEq
- sylvanite_pw::host::Shape: Clone
- sylvanite_pw::quota::Rate: Clone, Debug
- sylvanite_pw::stretch::Stretch: Clone, Debug, Eq, PartialEq
- sylvanite_tokens::auth::Credential: Clone
- sylvanite_tokens::directory::Directory: Clone, Debug
- sylvanite_tokens::directory::Entry: Debug
- sylvanite_tokens::error::TokenError: Clone, Debug, Eq, PartialEq
- sylvanite_tokens::kind::Kind: Debug
- sylvanite_tokens::message::Challenge: Clone, Debug
- sylvanite_tokens::mirror::Mirror: Clone, Debug

## Literal constants that no theorem reaches

- sylvanite::passwords::quota: ENTRY
- sylvanite::passwords::store: FILLER
- sylvanite::suite::name/Suite: NAME
- sylvanite_core::params: FP_LIMBS, KAPPA, MAX_D, MAX_LADDER, MODE_VERIFIABLE
- sylvanite_ct::check: PUBLIC, SECRET
- sylvanite_ct::guard::arch: DIT, KNOWN, SB
- sylvanite_ct::guard::bypass::control: ZERO
- sylvanite_reduce::consts: GAUSS_B_B192, GAUSS_B_P192T, GAUSS_B_V192, GAUSS_B_V192T
- sylvanite_reduce::draw: TRIES, WIDE
- sylvanite_reduce::dummy: CUT
- sylvanite_wasm: _

## Code that no build compiles, and links to other code

- code/ct/src/check.rs 16ab3e086d3b: black_box on unchecked targets
- code/ct/src/prim.rs 16ab3e086d3b: black_box on unchecked targets
- code/ct/src/check.rs 550e3db77089: Valgrind's client request, for tools/ct
- code/ct/src/guard.rs 71debebf771f: compile_error
- code/ct/src/guard.rs 9cc407cda1fa: compile_error
- code/ct/src/guard.rs 237ee30b06bc: compile_error
- code/sylvanite/src/lib.rs 949180c3dd7a: holds doc tests
- code/ct/src/lib.rs cfg_attr: enables inline assembly on wasm32
- code/sylvanite/src/lib.rs cfg_attr: no_std without the feature std
- code/ct/src/guard.rs extern: getauxval, sysctlbyname, prctl
- code/wasm/src/lib.rs extern: the host's random, the linker's stack symbols
- code/wasm/src/lib.rs link: names the host's module

## Other files

| File | Class | Lines | Use |
|---|---|---|---|
| code/ct/build.rs | trusted | 9 | AVX-512 at checked optimisation levels only |
| code/sylvanite/examples/client.rs | test | 29 | example; its transport and files are not part of the library |
| code/sylvanite/examples/hardening.rs | test | 53 | example; its transport and files are not part of the library |
| code/sylvanite/examples/hardening_client.rs | test | 110 | example; its transport and files are not part of the library |
| code/sylvanite/examples/hardening_server.rs | test | 150 | example; its transport and files are not part of the library |
| code/sylvanite/examples/oprf_server.rs | test | 37 | example; its transport and files are not part of the library |
| code/sylvanite/examples/privacy_pass.rs | test | 60 | example; its transport and files are not part of the library |
| code/sylvanite/examples/session.rs | test | 19 | also the example in the documentation of the crate |
| code/sylvanite/examples/token_client.rs | test | 86 | example; its transport and files are not part of the library |
| code/sylvanite/examples/token_server.rs | test | 253 | example; its transport and files are not part of the library |
| code/wasm/build.sh | trusted | 20 | compiler flags of the browser build |
| code/wasm/js/package.json | trusted | 11 | entry points; no scripts |
| code/wasm/js/src/client.ts | trusted | 318 | performs the reads, writes and requests; passes clock, origin and settings |
| code/wasm/js/src/engine.ts | trusted | 123 | loads the module, passes arguments, supplies randomness, erases the stack |
| code/wasm/js/src/index.ts | trusted | 6 | exports |
| code/wasm/js/src/node.ts | trusted | 66 | workers under node |
| code/wasm/js/src/opaque.ts | trusted | 57 | optional: requests from a worker without an origin |
| code/wasm/js/src/oprf.ts | trusted | 140 | lock, store and the order of calls |
| code/wasm/js/src/remote.ts | trusted | 62 | calls the worker |
| code/wasm/js/src/store.ts | trusted | 59 | browser storage: atomic, durable update of one record |
| code/wasm/js/src/worker.ts | trusted | 4 | runs the engine in a worker |
| code/wasm/js/tsconfig.json | trusted | 7 | options of the TypeScript compiler |

## Outside crates

Trusted where the library calls them.

| Crate | Used by | For | Brings in |
|---|---|---|---|
| argon2 | sylvanite | stretching | base64ct, blake2, block-buffer, cmov, cpufeatures, crypto-common, ctutils, digest, hybrid-array, typenum, zeroize |
| base64ct | sylvanite | reads imported hashes |  |
| getrandom | sylvanite | system randomness, mixed with the caller's bytes | cfg-if, libc, rand_core |
| rand_core | sylvanite | the trait of the caller's random number generator |  |
| zeroize | sylvanite, sylvanite-wasm | erasure |  |
