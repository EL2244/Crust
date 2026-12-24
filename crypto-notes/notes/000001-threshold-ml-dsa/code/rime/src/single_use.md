For each state of a party, one use compiles, a second use does not, and neither does a copy.

KeyGen:
~~~
fn once(s: rime::KeyGen, b: &[u8]) {
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0382
fn twice(s: rime::KeyGen, b: &[u8]) {
    let _ = s.reply(b);
    let _ = s.reply(b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::KeyGen) {
    let _ = s.clone();
}
~~~

Offer:
~~~
fn once(x: &rime::Signer, s: rime::Offer, b: &[u8]) {
    let _ = x.commit(s, b, &[0; 48]);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Offer, b: &[u8]) {
    let _ = x.commit(s, b, &[0; 48]);
    let _ = x.commit(s, b, &[0; 48]);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Offer) {
    let _ = s.clone();
}
~~~

Committed:
~~~
fn once(x: &rime::Signer, s: rime::Committed, b: &[u8]) {
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Committed, b: &[u8]) {
    let _ = x.read_reveal(s, b);
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Committed) {
    let _ = s.clone();
}
~~~

Pending:
~~~
fn once(x: &rime::Signer, s: rime::Pending, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Pending, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Pending) {
    let _ = s.clone();
}
~~~

Revealed:
~~~
fn once(x: &rime::Signer, s: rime::Revealed, b: &[u8]) {
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Revealed, b: &[u8]) {
    let _ = x.sign(s, b);
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Revealed) {
    let _ = s.clone();
}
~~~

Flagged:
~~~
fn once(x: &rime::Signer, s: rime::Flagged, b: &[u8]) {
    let _ = x.respond_to(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Flagged, b: &[u8]) {
    let _ = x.respond_to(s, b);
    let _ = x.respond_to(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Flagged) {
    let _ = s.clone();
}
~~~

OpenOffer:
~~~
fn once(x: &rime::OpenSigner, s: rime::OpenOffer, b: &[u8]) {
    let _ = x.commit(s, b, &[0; 48]);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::OpenSigner, s: rime::OpenOffer, b: &[u8]) {
    let _ = x.commit(s, b, &[0; 48]);
    let _ = x.commit(s, b, &[0; 48]);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::OpenOffer) {
    let _ = s.clone();
}
~~~

OpenCommitted:
~~~
fn once(x: &rime::OpenSigner, s: rime::OpenCommitted, b: &[u8]) {
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::OpenSigner, s: rime::OpenCommitted, b: &[u8]) {
    let _ = x.read_reveal(s, b);
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::OpenCommitted) {
    let _ = s.clone();
}
~~~

OpenRequest:
~~~
fn once(x: &rime::OpenSigner, s: rime::OpenRequest, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::OpenSigner, s: rime::OpenRequest, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::OpenRequest) {
    let _ = s.clone();
}
~~~

OpenPair:
~~~
fn once(x: &rime::OpenSigner, s: rime::OpenPair, b: &[u8]) {
    let _ = x.reveal_and_sign(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::OpenSigner, s: rime::OpenPair, b: &[u8]) {
    let _ = x.reveal_and_sign(s, &[0; 64], 3, b, b);
    let _ = x.reveal_and_sign(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::OpenPair) {
    let _ = s.clone();
}
~~~

OpenRevealed:
~~~
fn once(x: &rime::OpenSigner, s: rime::OpenRevealed, b: &[u8]) {
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::OpenSigner, s: rime::OpenRevealed, b: &[u8]) {
    let _ = x.sign(s, b);
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::OpenRevealed) {
    let _ = s.clone();
}
~~~

Offer, with one round after the message:
~~~
fn once(x: &rime::Signer, s: rime::Offer, b: &[u8]) {
    let _ = x.commit_once(s, b, &[0; 48]);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Offer, b: &[u8]) {
    let _ = x.commit_once(s, b, &[0; 48]);
    let _ = x.commit_once(s, b, &[0; 48]);
}
~~~

Drawn:
~~~
fn once(x: &rime::Signer, s: rime::Drawn, b: &[u8]) {
    let _ = x.bind(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Drawn, b: &[u8]) {
    let _ = x.bind(s, b);
    let _ = x.bind(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Drawn) {
    let _ = s.clone();
}
~~~

Bound:
~~~
fn once(x: &rime::Signer, s: rime::Bound, b: &[u8]) {
    let _ = x.ask(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Bound, b: &[u8]) {
    let _ = x.ask(s, b);
    let _ = x.ask(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Bound) {
    let _ = s.clone();
}
~~~

Asked:
~~~
fn once(x: &rime::Signer, s: rime::Asked, b: &[u8]) {
    let _ = x.sign_once(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::Signer, s: rime::Asked, b: &[u8]) {
    let _ = x.sign_once(s, &[0; 64], 3, b, b);
    let _ = x.sign_once(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::Asked) {
    let _ = s.clone();
}
~~~

ShapedCommitted:
~~~
fn once(x: &rime::shaped::ShapedSigner, s: rime::shaped::ShapedCommitted, b: &[u8]) {
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::shaped::ShapedSigner, s: rime::shaped::ShapedCommitted, b: &[u8]) {
    let _ = x.read_reveal(s, b);
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::shaped::ShapedCommitted) {
    let _ = s.clone();
}
~~~

ShapedPending:
~~~
fn once(x: &rime::shaped::ShapedSigner, s: rime::shaped::ShapedPending, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::shaped::ShapedSigner, s: rime::shaped::ShapedPending, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::shaped::ShapedPending) {
    let _ = s.clone();
}
~~~

ShapedRevealed:
~~~
fn once(x: &rime::shaped::ShapedSigner, s: rime::shaped::ShapedRevealed, b: &[u8]) {
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::shaped::ShapedSigner, s: rime::shaped::ShapedRevealed, b: &[u8]) {
    let _ = x.sign(s, b);
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::shaped::ShapedRevealed) {
    let _ = s.clone();
}
~~~

ClearOffer:
~~~
fn once(x: &rime::ClearSigner, s: rime::ClearOffer, b: &[u8]) {
    let _ = x.commit(s, b, &[0; 48]);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::ClearSigner, s: rime::ClearOffer, b: &[u8]) {
    let _ = x.commit(s, b, &[0; 48]);
    let _ = x.commit(s, b, &[0; 48]);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::ClearOffer) {
    let _ = s.clone();
}
~~~

ClearCommitted:
~~~
fn once(x: &rime::ClearSigner, s: rime::ClearCommitted, b: &[u8]) {
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::ClearSigner, s: rime::ClearCommitted, b: &[u8]) {
    let _ = x.read_reveal(s, b);
    let _ = x.read_reveal(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::ClearCommitted) {
    let _ = s.clone();
}
~~~

ClearRequest:
~~~
fn once(x: &rime::ClearSigner, s: rime::ClearRequest, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::ClearSigner, s: rime::ClearRequest, b: &[u8]) {
    let _ = x.reveal(s, &[0; 64], 3, b, b);
    let _ = x.reveal(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::ClearRequest) {
    let _ = s.clone();
}
~~~

ClearPair:
~~~
fn once(x: &rime::ClearSigner, s: rime::ClearPair, b: &[u8]) {
    let _ = x.reveal_and_sign(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::ClearSigner, s: rime::ClearPair, b: &[u8]) {
    let _ = x.reveal_and_sign(s, &[0; 64], 3, b, b);
    let _ = x.reveal_and_sign(s, &[0; 64], 3, b, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::ClearPair) {
    let _ = s.clone();
}
~~~

ClearRevealed:
~~~
fn once(x: &rime::ClearSigner, s: rime::ClearRevealed, b: &[u8]) {
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::ClearSigner, s: rime::ClearRevealed, b: &[u8]) {
    let _ = x.sign(s, b);
    let _ = x.sign(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::ClearRevealed) {
    let _ = s.clone();
}
~~~

ClearRecord:
~~~
fn once(x: &rime::ClearSigner, s: rime::ClearRecord, b: &[u8]) {
    let _ = x.respond(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::ClearSigner, s: rime::ClearRecord, b: &[u8]) {
    let _ = x.respond(s, b);
    let _ = x.respond(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::ClearRecord) {
    let _ = s.clone();
}
~~~

ClearAttested:
~~~
fn once(x: &rime::ClearSigner, s: rime::ClearAttested, b: &[u8]) {
    let _ = x.accuse(s, b);
}
~~~
~~~compile_fail,E0382
fn twice(x: &rime::ClearSigner, s: rime::ClearAttested, b: &[u8]) {
    let _ = x.accuse(s, b);
    let _ = x.accuse(s, b);
}
~~~
~~~compile_fail,E0599
fn copy(s: rime::ClearAttested) {
    let _ = s.clone();
}
~~~
