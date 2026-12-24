For each state of a party, one use compiles, a second use does not, and neither does a copy. A stable compiler does not read the error codes, so each block that must fail stands beside one that compiles on the same type.

KeyGen of a fixed set:
~~~
use rime_earned::*;
fn once(s: fixed_set::KeyGen, b: &[u8]) {
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: fixed_set::KeyGen, b: &[u8]) {
    let _ = s.reply(b);
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::fixed_set::KeyGen) {
    let _ = s.clone();
}
~~~

Search of a fixed set:
~~~
use rime_earned::*;
fn once(s: fixed_set::Search) {
    let _ = s.finish(Vec::new());
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: fixed_set::Search) {
    let _ = s.finish(Vec::new());
    let _ = s.finish(Vec::new());
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::fixed_set::Search) {
    let _ = s.clone();
}
~~~

Pending of a fixed set:
~~~
use rime_earned::*;
fn once(s: fixed_set::Pending) {
    let _ = s.release();
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: fixed_set::Pending) {
    let _ = s.release();
    let _ = s.release();
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::fixed_set::Pending) {
    let _ = s.clone();
}
~~~

Certified of a fixed set:
~~~
use rime_earned::*;
fn once(s: fixed_set::Certified) {
    let _ = s.release();
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: fixed_set::Certified) {
    let _ = s.release();
    let _ = s.release();
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::fixed_set::Certified) {
    let _ = s.clone();
}
~~~

KeyGen on pieces:
~~~
use rime_earned::*;
fn once(s: pieces::KeyGen, b: &[u8]) {
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: pieces::KeyGen, b: &[u8]) {
    let _ = s.reply(b);
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::pieces::KeyGen) {
    let _ = s.clone();
}
~~~

Pending on pieces:
~~~
use rime_earned::*;
fn once(s: pieces::Pending) {
    let _ = s.release();
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: pieces::Pending) {
    let _ = s.release();
    let _ = s.release();
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::pieces::Pending) {
    let _ = s.clone();
}
~~~

Search on pieces:
~~~
use rime_earned::*;
fn once(s: pieces::Search) {
    let _ = s.finish(Vec::new());
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: pieces::Search) {
    let _ = s.finish(Vec::new());
    let _ = s.finish(Vec::new());
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::pieces::Search) {
    let _ = s.clone();
}
~~~

Certified on pieces:
~~~
use rime_earned::*;
fn once(s: pieces::Certified) {
    let _ = s.release();
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: pieces::Certified) {
    let _ = s.release();
    let _ = s.release();
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::pieces::Certified) {
    let _ = s.clone();
}
~~~

Deal:
~~~
use rime_earned::*;
fn once(s: groups::Deal) {
    let _ = s.finish(Vec::new());
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: groups::Deal) {
    let _ = s.finish(Vec::new());
    let _ = s.finish(Vec::new());
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::groups::Deal) {
    let _ = s.clone();
}
~~~

A digest Drawn serves one deal once, and neither it, nor what a dealer hands out, nor a taken string is copied:
~~~
use rime_earned::*;
fn once(s: groups::Deal, x: groups::Drawn, y: groups::Dealt, z: groups::Taken) {
    let _ = (s.finish(vec![x]), y, z);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: groups::Deal, x: groups::Drawn) {
    let _ = s.finish(vec![x, x]);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::groups::Drawn) {
    let _ = s.clone();
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::groups::Dealt) {
    let _ = s.clone();
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::groups::Taken) {
    let _ = s.clone();
}
~~~

Receiver:
~~~
use rime_earned::*;
fn once(s: groups::Receiver, b: &[u8], k: &Key) {
    let _ = s.take(b, k);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: groups::Receiver, b: &[u8], k: &Key) {
    let _ = s.take(b, k);
    let _ = s.take(b, k);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::groups::Receiver) {
    let _ = s.clone();
}
~~~

KeyGen on groups:
~~~
use rime_earned::*;
fn once(s: Box<groups::run::KeyGen>, b: &[u8]) {
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: Box<groups::run::KeyGen>, b: &[u8]) {
    let _ = s.reply(b);
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::groups::run::KeyGen) {
    let _ = s.clone();
}
~~~

Certified on groups:
~~~
use rime_earned::*;
fn once(s: groups::run::Certified) {
    let _ = s.release();
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: groups::run::Certified) {
    let _ = s.release();
    let _ = s.release();
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::groups::run::Certified) {
    let _ = s.clone();
}
~~~

Committed:
~~~
use rime_earned::*;
fn once(s: Committed, p: &mut Process, a: &Account, f: &File, b: &[u8]) {
    let _ = s.open(p, a, f, 7, b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: Committed, p: &mut Process, a: &Account, f: &File, b: &[u8]) {
    let _ = s.open(p, a, f, 7, b);
    let _ = s.open(p, a, f, 7, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::Committed) {
    let _ = s.clone();
}
~~~

Opened:
~~~
use rime_earned::*;
fn once(s: Opened, p: &Process, a: &Account, f: &File, b: &[u8]) {
    let _ = s.refine(p, a, f, b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: Opened, p: &Process, a: &Account, f: &File, b: &[u8]) {
    let _ = s.refine(p, a, f, b);
    let _ = s.refine(p, a, f, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::Opened) {
    let _ = s.clone();
}
~~~

Refined:
~~~
use rime_earned::*;
fn once(s: Refined, p: &Process, a: &Account, g: &Digest, b: &[u8]) {
    let _ = s.reveal(p, a, g, b, b, b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: Refined, p: &Process, a: &Account, g: &Digest, b: &[u8]) {
    let _ = s.reveal(p, a, g, b, b, b);
    let _ = s.reveal(p, a, g, b, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::Refined) {
    let _ = s.clone();
}
~~~

Revealed:
~~~
use rime_earned::*;
fn once(s: Revealed, p: &Process, a: &Account, b: &[u8]) {
    let _ = s.sign(p, a, b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: Revealed, p: &Process, a: &Account, b: &[u8]) {
    let _ = s.sign(p, a, b);
    let _ = s.sign(p, a, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::Revealed) {
    let _ = s.clone();
}
~~~

Flagged:
~~~
use rime_earned::*;
fn once(s: Flagged, p: &mut Process, a: &Account, b: &[u8]) {
    let _ = s.respond(p, a, b);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: Flagged, p: &mut Process, a: &Account, b: &[u8]) {
    let _ = s.respond(p, a, b);
    let _ = s.respond(p, a, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::Flagged) {
    let _ = s.clone();
}
~~~

A key enters one process, and neither a key, nor a process with its credits, nor a host is copied:
~~~
use rime_earned::*;
fn once(s: Signer, p: &mut Process) {
    let _ = p.take_up(s, 0);
}
~~~
~~~compile_fail,E0382
use rime_earned::*;
fn twice(s: Signer, p: &mut Process, q: &mut Process) {
    let _ = p.take_up(s, 0);
    let _ = q.take_up(s, 0);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime_earned::Signer) {
    let _ = s.clone();
}
~~~
~~~
fn moved(p: rime_earned::Process, h: rime_earned::Host) {
    let _ = (p, h);
}
~~~
~~~compile_fail,E0599
fn copy(p: rime_earned::Process) {
    let _ = p.clone();
}
~~~
~~~compile_fail,E0599
fn copy(h: rime_earned::Host) {
    let _ = h.clone();
}
~~~

A step that changes a credit holds the process alone:
~~~
use rime_earned::*;
fn alone(s: Flagged, p: &mut Process, a: &Account, b: &[u8]) {
    let _ = s.respond(p, a, b);
}
~~~
~~~compile_fail,E0308
use rime_earned::*;
fn shared(s: Flagged, p: &Process, a: &Account, b: &[u8]) {
    let _ = s.respond(p, a, b);
}
~~~
