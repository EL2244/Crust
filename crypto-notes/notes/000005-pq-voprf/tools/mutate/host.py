#!/usr/bin/env python3
"""host.py [WORD]: puts faults into copies of code/sylvanite, its examples and files of code/tokens, one at a time, and checks that the named tests (BINARY:TEST) then fail.
WORD selects faults by name. JOBS copies work side by side. A run of all faults writes results/mutants-hand-hosts.txt."""
import os, queue, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OK = "Ok::<(), std::io::Error>(())"
D, P, T = "disk:", "host_passwords:", "host_tokens:"
ALL = {
  "latch.rs": [
    ("no check before the call", "if intact() { f() }", "if true { f() }", "latch:withheld"),
    ("no check after the call", "Err(Error::Fault)) && intact() {", "Err(Error::Fault)) {", "latch:withheld"),
    ("runs after it closed", "if self.closed() {\n            return", "if false {\n            return", "latch:withheld"),
    ("releases a call under way", "if !self.closed() {", "if true {", "lib:latch"),
    ("withheld reply not erased", "r.iter_mut().for_each(Zeroize::zeroize);", "r.iter_mut().for_each(drop);", "latch:withheld")],
  "scheme.rs": [
    ("server: one load", "self.1.store(Self::load(code, sk).or(Err(Error::Fault))?.value());", "let v = self.value(); self.1.store(v);", "flips:"),
    ("server: field not tested", "self.run(|_| field_ok(code))?;\n        Ok(self)\n    }\n\n    pub(crate) fn made", "Ok(self)\n    }\n\n    pub(crate) fn made", "constants:"),
    ("evaluator: one load", "self.1.store(Self::load(code, ek).or(Err(Error::Fault))?.value());", "let v = self.value(); self.1.store(v);", "flips:"),
    ("evaluator: field not tested", "self.run(|_| field_ok(code))?;\n        Ok(self)\n    }\n\n    fn run", "Ok(self)\n    }\n\n    fn run", "flips:"),
    ("verify outside the latch", "self.run(|k| Ok(Plain::verify(k, input, info, output))) == Ok(true)", "guarded(|| Plain::verify(&self.0, input, info, output))", "flips:"),
    ("evaluate outside the latch", "self.run(|k| Plain::evaluate(k, input, info).map(Output::new))", "guarded(|| Plain::evaluate(&self.0, input, info).map(Output::new))", "flips:"),
    ("blind_evaluate outside the latch", "self.run(|k| Plain::blind_evaluate(k, request, info))", "guarded(|| Plain::blind_evaluate(&self.0, request, info))", "flips:"),
    ("state not erased", "Plain::erase_state(&mut self.1)", "()", "freed:"),
    ("key not erased", "Plain::erase_secret(&mut self.0)", "()", "freed:"),
    ("server: one decryption", "self.1.store(Self::load(code, sk).or(Err(Error::Fault))?.value());",
     "let mut twin = Self::load(code, sk)?; twin.0.skip_fault_check(); self.0.skip_fault_check(); self.1.store(twin.value());", "flips:"),
    ("zero coins", "self.0.fill(&mut b).is_ok())", "self.0.fill(&mut b).is_ok() | true)", "client:limit_list")],
  "api.rs": [
    ("evaluate outside the latch", "self.0.run(|k| k.evaluate(input, info).map(Output::new))", "guarded(|| self.0.0.evaluate(input, info).map(Output::new))", "flips:"),
    ("public_key outside the latch", "self.0.run(|k| k.public_key())", "guarded(|| self.0.0.public_key())", "safe_error:")],
  "coins.rs": [
    ("no system bytes", "mix_from(out, |b| getrandom::fill(b).is_ok())", "mix_from(out, |_| true)", D + "the_system"),
    ("caller's failure ignored", "self.try_fill_bytes(out).is_ok() &&", "(self.try_fill_bytes(out).is_ok() | true) &&", "repeated_coins:every_byte"),
    ("system's failure ignored", "getrandom::fill(b).is_ok())", "getrandom::fill(b).is_ok() | true)", D + "the_system")],
  "client.rs": [
    ("count not written", "self.store.swap(&old, &record);", "self.store.swap(&old, &record) | true;", "client:limit_list"),
    ("blind ignores the record", "let record = self.store.read();", "let record = Some(Vec::new());", "client:limit_list"),
    ("list trusted", "Self::new(store, limits, false,", "Self::new(store, limits, true,", "client:limit_list"),
    ("lock dropped after the read", "let r = self.run(record, Call::Finalize", "if locked { self.store.release(); self.store.lock(); }\n        let r = self.run(record, Call::Finalize", "client:one_lock"),
    ("jobs repeat", "u64::from_le_bytes(job)", "u64::from_le_bytes(job) & 0", "client:one_lock")],
  "file.rs": [
    ("works after a fork", "if self.2 != std::process::id() {", "if false {", D + "client_record"),
    ("record not synced", "fresh.sync_all()?;", "", D + "client_record"),
    ("rename not synced", "File::open(&self.0)?.sync_all()\n", OK + "\n", D + "client_record"),
    ("one parent synced", "take(made.max(1))", "take(1.min(made))", D + "client_record"),
    ("open to others", "& 0o77 != 0 {", "& 0o77 == 99 {", "client:file_store"),
    ("swap without compare", "self.current().as_deref() == Some(old)", "self.current().as_deref().or(Some(old)).is_some()", "client:file_store"),
    ("empty record is none", "r.ok().filter(|b| !b.is_empty())", "r.ok()", "client:file_store"),
    ("no lock", "dir.lock().map(|()| dir)", "Ok(dir)", "client:file_store"),
    ("unreadable record is none", "Err(e) if e.kind() == ErrorKind::NotFound =>", "Err(_) =>", D + "client_record"),
    ("a fork lifts the lock", ".filter(|_| self.2 == std::process::id())", "", D + "client_record"),
    ("lost directory is a new count", "self.0.metadata().ok().map(|_| Vec::new())", "Some(Vec::new())", "client:file_store")],
  "passwords/door.rs": [
    ("written under a key that left", "key_of(&new).ok().and_then(|k| find(&web.keys, &k)).ok_or(fail::Error::Host)?;", "", "passwords:keys_and_costs"),
    ("record overwritten", "self.0.swap(account, self.1.seen.as_deref(),", "self.0.swap(account, self.0.get(account).ok().flatten().as_deref(),", "passwords:the_door_keeps"),
    ("failed write ignored", "            _ => fail::Error::Host,\n        })", "            _ => fail::Error::Host,\n        }).or_else(|e| if e == fail::Error::Host { Ok(()) } else { Err(e) })", P + "no_verdict_without_the_records"),
    ("failed read is no record", "self.records.get(account).map_err(|_| Error::Storage)?", "self.records.get(account).unwrap_or(None)", P + "no_verdict_without_the_records"),
    ("failed last read is no record", "self.0.get(account).map_err(|_| fail::Error::Host)?;", "self.0.get(account).unwrap_or(None);", P + "no_verdict_without_the_records"),
    ("zero secret", "if decoy == Secret::default() ||", "if", "passwords:weak"),
    ("import without the secret", ".put(&w.decoy).put(account)", ".put(&w.decoy[..0]).put(account)", P + "imports"),
    ("import without the settings", ".put(settings).put(hash)", ".put(&settings[..0]).put(hash)", P + "imports"),
    ("old hash before the ledger", "ready(&mut self.failures.now(1), 0)?;", "", P + "imports"),
    ("no old hash for other names", "if settings.is_some() || self.imports.is_some() {", "if settings.is_some() {", P + "imports"),
    ("retired record shows", "Err(fail::Error::Denied)\n            }", "Err(fail::Error::UnknownKey)\n            }", "passwords:the_door_checks"),
    ("key twice", "apart(keys.iter().map(Key::key_ref))?;", "", "passwords:weak"),
    ("empty name", "if account.is_empty() {", "if false {", "passwords:keys_and_costs"),
    ("reset enrols", "note.seen.as_ref().ok_or(Error::Denied)?;", "", "passwords:keys_and_costs"),
    ("last step reads the old record", "Ok(stored.map(|s| legacy::split(&s).1", "Ok(stored.and(self.1.seen.clone()).map(|s| legacy::split(&s).1", "passwords:the_door_keeps")],
  "passwords/limit.rs": [
    ("clamp without the hour", "most.saturating_add(3_600_000)", "most", P + "a_clock"),
    ("no clamp", "{ most } else { full_at }", "{ full_at } else { full_at }", P + "a_clock_set_back_by"),
    ("failed write ignored", "done.map_err(|_| fail::Error::Host)", "done.or(Ok(()))", P + "no_verdict_without_the_ledger"),
    ("failed read is a full bucket", "self.of.store.get(NAME).map_err(|_| fail::Error::Host)?;", "self.of.store.get(NAME).unwrap_or(None);", P + "no_verdict_without_the_ledger")],
  "passwords/service.rs": [
    ("no turns", "let _turn = self.turns.wait(msg.get(..32).unwrap_or(msg))?;", "", "passwords:concurrent"),
    ("turns by message", "msg.get(..32).unwrap_or(msg)", "msg", "passwords:concurrent"),
    ("reserve open to checks", "if route == Route::Move =>", "if route == route =>", "passwords:a_drained"),
    ("answer under way released", "if self.faulted() { Err(FAULT) } else { answer }", "answer", P + "a_fault"),
    ("flag not set", "fetch_or(answer == Err(FAULT),", "fetch_or(false,", P + "a_fault"),
    ("new keys after a fault", "if self.faulted() {\n            return Err(FAULT);\n        }\n        *self.keys", "*self.keys", P + "a_fault"),
    ("computes after a fault", "if self.faulted() {\n            return Err(FAULT);\n        }\n        let (keys", "let (keys", P + "a_fault")],
  "passwords/quota.rs": [
    ("answer without its charge", "charged.map_err(|_| fail::Error::Host)?;", "_ = charged;", D + "no_answer"),
    ("answer kept without its charge", "charged.map_err(|_| fail::Error::Host)?;\n        fresh.into_iter().for_each(|e| self.insert(e.id, e.response));",
     "fresh.into_iter().for_each(|e| self.insert(e.id, e.response));\n        charged.map_err(|_| fail::Error::Host)?;", D + "no_answer"),
    ("journal not synced", "f.sync_data().is_ok()", "true", D + "no_answer"),
    ("failed sync ignored", "f.sync_data().is_ok()", "f.sync_data().is_ok() | true", D + "no_answer"),
    ("one more waits", "*arrived - *ended > WAITING", "*arrived - *ended > WAITING + 1", "lib:handles"),
    ("no wait", "all[handle].1 < before", "all[handle].1 > before", "lib:handles"),
    ("sweep at the caller's time", "|a, &b| a.min(b)", "|a, &b| a.max(b)", "lib:a_sweep"),
    ("ended calls stay listed", "running.swap_remove(running.iter().position(|&t| t == self.now_ms).expect(\"listed\"));", "running.len();", "lib:a_sweep"),
    ("any damage forgiven", "saturating_sub(TORN)", "saturating_sub(usize::MAX)", "lib:damaged"),
    ("flipped bit taken for a torn write", "x.is_none() && !torn(e)", "x.is_none() && !torn(e) && false", "lib:damaged"),
    ("torn start refused", "e[..8] == [0; 8] ||", "", "lib:damaged"),
    ("torn end refused", " || e[ENTRY - 8..] == [0; 8]", "", "lib:damaged"),
    ("lock not tested", "j.lock.held()?;", "", "lib:damaged " + D + "no_answer")],
  "passwords/mod.rs": [
    ("memory not erased", "memory.iter_mut().for_each(Zeroize::zeroize);", "", P + "imports"),
    ("no Argon2id", "|| salt.len() != 32 {", "|| salt.len() != 33 {", "passwords_known:")],
  "passwords/store.rs": [
    ("swap without compare", "if !unchanged(self.get(name)?.as_deref(), old) {", "if self.get(name).map(|_| false)? {", P + "every_store"),
    ("memory: swap without compare", "if !unchanged(map.get(name).map(|v| &v[..]), old) {", "if old.is_some() && false {", P + "every_store"),
    ("presence compared only", "guarded(|| same(a, b))", "a.len() + b.len() > 0", P + "every_store"),
    ("compare outside the lock", "only.held().map_err(|_| Error::Storage)?;", "only.held().map_err(|_| Error::Storage)?;\n        drop(only);", P + "every_store"),
    ("no filler read", "fs::read(if there { path } else { self.0.join(FILLER) })", "fs::read(path)", P + "every_store"),
    ("unreadable file is none", "Err(_) => Err(Error::Storage),\n        }", "Err(_) => Ok(None),\n        }", P + "every_store"),
    ("lost directory holds no records", "fs::metadata(self.0.join(FILLER)).map(|_| None).map_err(|_| Error::Storage)", "Ok(None)", P + "every_store"),
    ("emptied directory has no values", "fs::metadata(self.0.join(FILLER))?;", "", P + "every_store"),
    ("failed write stays", ".inspect_err(|_| _ = fs::remove_file(&fresh))", "", D + "password_records"),
    ("deletion leaves an unfinished write", 'let _ = fs::remove_file(path.with_extension("tmp"));', "", D + "password_records"),
    ("open leaves unfinished writes", "fs::remove_file(left)?;", "", D + "password_records"),
    ("file not synced", "f.sync_all()?;", "", D + "password_records " + D + "no_answer"),
    ("rename not synced", "    )?\n    .sync_all()", "    )\n    .map(drop)", D + "password_records " + D + "no_answer"),
    ("removal not synced", ".and_then(|()| File::open(&self.0)?.sync_all())", "", D + "password_records"),
    ("directory not synced", 'File::open(path.join(".."))?.sync_all()?;', "", D + "password_records"),
    ("open to others", "& 0o77 != 0 {", "& 0o77 == 99 {", "passwords:refused_answers"),
    ("lock not tested", "only.held().map_err(|_| Error::Storage)?;", "_ = &only;", D + "password_records"),
    ("works after a fork", "if self.2 == std::process::id() {", "if self.2 > 0 {", D + "password_records " + D + "no_answer")],
  "tokens/store.rs": [
    ("log not synced", "file.sync_data()\n", OK + "\n", D + "spent"),
    ("torn tail not cut", "file.set_len(len - len % 32)?;", "", "tokens:double_spending"),
    ("new log's name not synced", "if len < 32 {", "if len == 99 {", D + "spent"),
    ("mark not synced", "|dir, _| dir.sync_all())", "|_, _| Ok(()))", D + "spent"),
    ("removal not synced", "_ => dir.sync_all(),", "_ => dir.metadata().map(drop),", D + "spent"),
    ("goes on after a failed write", "self.failed = write(&dir, file).is_err();\n        !self.failed", "write(&dir, file).is_ok()", "tokens:double_spending " + D + "spent"),
    ("failed write is a success", "        !self.failed\n", "        true\n", "tokens:double_spending " + D + "spent"),
    ("marks not loaded", "spent::load_mark(&mut s, t);", "let _: u64 = t;", "tokens:double_spending"),
    ("lock not tested", "if !self.1.held() {", "if false {", "tokens:a_replaced_lock " + D + "spent"),
    ("works after a fork", "self.2 == std::process::id()", "self.2 > 0", D + "spent"),
    ("second writer", "        file.try_lock()?;", "", "tokens:double_spending"),
    ("open does not sync", "        sync(&dir)?;\n", "", D + "spent"),
    ("create does not sync", 'join("store"))?;\n        sync(dir)', 'join("store")).map(drop)', D + "spent"),
    ("one parent synced", ".take(made).", ".take(made.min(1)).", D + "spent " + D + "token_records")],
  "tokens/servers.rs": [
    ("batch charged as one", "charge(plan.charge)", "charge(plan.charge.min(1))", "tokens:all_types"),
    ("answer under way released", "            _ if self.faulted() => only(500),\n", "", "fault_apps:")],
  "../examples/token_server.rs": [
    ("fault not synced", "fs::File::open(dir)?.sync_all()\n", OK + "\n", D + "recorded"),
    ("fault recorded after the reply", "(record(dir), (503,", "((), (503,", "fault_apps:"),
    ("panic not recorded", "record(&dir).is_ok())", "dir.exists())", "fault_apps:")],
  "../examples/hardening_server.rs": [
    ("fault not synced", "fs::File::open(dir)?.sync_all()\n", OK + "\n", D + "recorded"),
    ("panic not recorded", "record(&dir).is_ok())", "dir.exists())", "fault_apps:")],
  "../examples/token_client.rs": [
    ("token in the clear", "!here(url) ||", "", "tokens:http_end_to_end"),
    ("secret in the clear", "|| !here(base)", "", "tokens:http_end_to_end")],
  "tokens/client.rs": [
    ("write after the deadline", "same && *at <= last", "same", T + "deadlines"),
    ("late end of a write", " || clock() > last {", " {", T + "deadlines"),
    ("token after its deadline", "if at > self.steps.last() {", "if false {", T + "deadlines"),
    ("request after its deadline", "if at > last => Err", "if at > last && false => Err", T + "deadlines"),
    ("time left not passed to get", "limit, last - at);\n                    at = (self.clock)();\n                    r.map(Event", "limit, 60 + last % 1);\n                    at = (self.clock)();\n                    r.map(Event", T + "deadlines"),
    ("time left not passed to post", "&body, limit, last - at)", "&body, limit, 60 + last % 1)", T + "deadlines"),
    ("swap ignores the old value", "same = old.is_none_or(", "same = true || old.is_none_or(", T + "overlapping"),
    ("check value not compared", "if stored.is_empty() || bytes::ct_eq(", "if stored.is_empty() || true | bytes::ct_eq(", T + "damaged_wallets " + T + "damaged_records"),
    ("check value without the name", "[&sha256(name), record]", "[&sha256(&name[..0]), record]", T + "damaged_wallets"),
    ("check value without the record", "[&sha256(name), record]", "[&sha256(name), &record[..0]]", T + "damaged_wallets"),
    ("damaged record is absent", "const DAMAGED: &[u8] = &[0];", "const DAMAGED: &[u8] = &[];", T + "damaged_wallets " + T + "damaged_records"),
    ("damaged record fails the swap", "ct_eq(opened(name, stored), old)", "ct_eq(&stored[..stored.len().saturating_sub(CHECK)], old)", T + "damaged_wallets " + T + "damaged_records"),
    ("swap replaces what was mended", "ct_eq(opened(name, stored), old)", "ct_eq(opened(name, stored), old) | (old == DAMAGED)", T + "damaged_wallets"),
    ("count without the check", "read_wallet(opened(&name, &stored))", "read_wallet(&stored[..stored.len().saturating_sub(CHECK)])", T + "damaged_wallets"),
    ("read without the check", "opened(&name, &stored).to_vec()", "stored[..stored.len().saturating_sub(CHECK)].to_vec()", T + "damaged_wallets " + T + "damaged_records"),
    ("empty record gets a check value", "if record.is_empty() { Vec::new() }", "if false { Vec::new() }", T + "damaged_records"),
    ("no lock", "lock.lock()?;", "_ = &lock;", T + "a_writer"),
    ("record not synced", "fresh.sync_all()?;", "", D + "token_records"),
    ("rename not synced", "File::open(&self.0)?.sync_all()?;", "", D + "token_records"),
    ("unreadable record is empty", "Err(e) if e.kind() == io::ErrorKind::NotFound =>", "Err(_) =>", D + "token_records"),
    ("localhost through a proxy", "if self.http.loopback() { name }", "if true { name }", T + "sites"),
    ("user in a URL", "['@', '\\\\']", "['\\\\']", T + "sites"),
    ("backslash in a URL", "['@', '\\\\']", "['@']", T + "sites"),
    ("pass ignores opens", "if desk::opens(", "if true | desk::opens(", T + "refills"),
    ("list dated now", "Event::Bytes(self.list.clone())", "Event::Bytes([&at.to_be_bytes()[..], &self.list[8..]].concat())", T + "refills"),
    ("visits do not wait", "visit.then_some(&name)", "(visit && false).then_some(&name)", "tokens:http_end_to_end")],
  "tokens/lists.rs": [
    ("no wait after New or Again", "(from <= now)", "(from <= now || true)", "tokens:lists_keep"),
    ("list of any age", "now <= x.0.saturating_add(WINDOW) &&", "", "tokens:lists_keep tokens:on_demand")],
  "tokens/mod.rs": [
    ("zero coins", "rng.fill(&mut b).is_ok())", "rng.fill(&mut b).is_ok() | true)", T + "refills")],
  "tokens/demand.rs": [
    ("origin_info not tested", " && allows_origin(&c.origin_info, site)", "", "tokens:on_demand"),
    ("old key", "!= self.key_ref {", "!= self.key_ref && false {", "tokens:on_demand")],
  "tokens/steps.rs": [
    ("kinds of error show", "Io::Fail(TokenError::Oprf(_)) => Io::Fail(Error::Oprf(crate::Error::Verify).into()),\n            Io::Fail(e)", "Io::Fail(e)", T + "refills")],
  "../../tokens/src/sha256.rs": [
    ("padding", "m.len() + 1 + (119 - m.len() % 64) % 64", "m.len() + 2 + (118 - m.len() % 64) % 64", "tokens_text:sha256")],
  "../../tokens/src/mirror.rs": [
    ("key dropped before its end", " || withdraws(m, &d, now)", "", "tokens:lists_keep"),
    ("key dropped before its start", "&d.keys, now).len() != 0", "&d.keys, now).iter().any(|e| e.not_before < now)", "tokens:lists_keep")],
  "../../tokens/src/desk.rs": [
    ("overflow", "c.period <= 1 << 32", "c.period + DAY <= (1 << 32) + DAY", "extremes:tokens")],
}

root = Path(__file__).resolve().parents[2]
todo = [(f, *x) for f, xs in ALL.items() for x in xs if " ".join(sys.argv[1:]) in f"{f}: {x[0]}"] or sys.exit("host faults: no fault has this name")
free, top, stopped = queue.Queue(), Path(tempfile.mkdtemp()), set()
for i in range(int(os.environ.get("JOBS", 4))):
    for x in "Cargo.toml Cargo.lock rust-toolchain.toml code vectors .cargo".split():
        if (root / x).exists():
            (top / str(i)).mkdir(exist_ok=True)
            (shutil.copytree if (root / x).is_dir() else shutil.copy)(root / x, top / str(i) / x)
    free.put(top / str(i))

def fails(work, test):
    binary, name = test.split(":")
    target = ["--lib"] if binary == "lib" else ["--test", binary]
    o = subprocess.run(["timeout", "900", "cargo", "test", "-p", "sylvanite", *target, name], cwd=work, capture_output=True, text=True,
                       env=dict(os.environ, CARGO_TARGET_DIR=str(work / "target")))
    assert re.search(r"^running [1-9]", o.stdout, re.M), (test, o.stderr[-3000:])
    return re.findall(r"^test (\S+) \.\.\. FAILED", o.stdout, re.M) or ["stopped"] * (o.returncode != 0)

def run(job):
    file, name, a, b, tests = job
    work = free.get()
    path = work / "code/sylvanite/src" / file
    clean = path.read_text()
    try:
        assert clean.count(a) == 1 or not a, (file, name, clean.count(a))
        path.write_text(clean.replace(a, b) if a else clean)
        got = {t: fails(work, t) for t in tests.split()}
        stopped.update([name] * ("stopped" in sum(got.values(), [])))
        wrong = [t for t in got if bool(got[t]) != bool(a)]
        print(f"{file}: {name}: {' '.join(sum(got.values(), []))}" + (f"; WRONG {' '.join(wrong)}" if wrong else ""), flush=True)
        return wrong
    finally:
        path.write_text(clean)
        free.put(work)

try:
    with ThreadPoolExecutor(free.qsize()) as pool:
        jobs = [("lib.rs", f"unchanged, {t}", "", "", t) for t in sorted({t for j in todo for t in j[4].split()})] + todo
        wrong = list(pool.map(run, jobs))
finally:
    shutil.rmtree(top)
bad = sum(wrong, [])
if not sys.argv[1:]:
    body = f"{len(todo)} faults\n" + "".join(f"{'missed' if w else 'stopped' if j[1] in stopped else 'refused'}\t{j[0]}: {j[1]}\t{j[4]}\n" for j, w in zip(jobs, wrong) if j[2])
    subprocess.run([sys.executable, "../../tools/check/record.py", "write", "mutants", "results/mutants-hand-hosts.txt", "FAIL" if bad else "PASS",
                    "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "code", "!code/wasm/js/*", "vectors", "tools/mutate/host.py"], input=body, text=True, cwd=root, check=True)
sys.exit(f"host faults: refused: {bad}" if bad else 0)
