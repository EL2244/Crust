"""public.py CRATES: what the taint tools are told about a copy of the crates.

PLACES: where values that derive from secrets become public. An entry is a file, an expression that occurs in it once,
and its replacement, in which {} stands for the expression.
OUTCOMES: lines that branch on the result of comparing secrets. An entry may name the file of a function
(`ensure`, `all`) that is inlined in the line. They are printed as the file for --accept."""
import runpy
import sys

PLACES = [
    # Coins and masked values that the product check opens to all parties.
    ("tf-rep3/src/ring.rs", 'self.reveal(shares, true, |_| true)?.expect("everyone receives")', "public({})"),
    ("tf-rep3/src/check.rs", "self.recv_elements(self.prev(), own.len())?", "public({}); let own = public(own)"),
    ("tf-rep3/src/check.rs", "self.recv_elements(self.next(), own.len())?", "public({})"),
    ("tf-shamir/src/party.rs", "(0..planes[0].len()).map(|at| opened[place(at)]).collect()", "public({})"),
    ("tf-shamir/src/open.rs", "elements.words()[planes[0].len()..]", "public({}.to_vec())"),
    # What a party sends to all others alike, and what they send in return.
    ("tf-net/src/lib.rs", "message.to_vec()", "public({})"),
    ("tf-net/src/lib.rs", "self.recv(party, message.len())", "{}.map(|message| public(message))"),
    # A signer's answers in the two rounds.
    ("tf-threshold/src/potluck.rs", "values })", "values: public(values) })"),
    ("tf-threshold/src/potluck.rs", "values }, challenge", "values: public(values) }, challenge"),
    # The input of the last challenge, which a verifier computes from the signature.
    ("faest/src/challenge.rs", "Self(sponge)", "public(vec![{}]).remove(0)"),
    # Not a public value: links are closed without threads, which the tools do not follow.
    ("tf-net/src/lib.rs", "std::thread::scope(", "return;\n#[allow(unreachable_code)]\n{}"),
]
OUTCOMES = [
    # The two lowest bits of a candidate key are both set. Every key that is kept takes the same way.
    ("faest/src/keys.rs", "if k[0] & 3 == 3 {"),
    # The IV in the finished signature is the one that the signer derives a second time.
    ("faest/src/scheme.rs", "&& fields.iv_pre == expected"),
    # A tag, a MAC or a checksum is right.
    ("tf-tcp/src/gcm.rs", "if !authentic {"),
    ("tf-threshold/src/potluck.rs", 'ensure(authentic, "the MAC of the ticket")', "error"),
    ("tf-threshold/src/potluck.rs", "if !ct::eq(checksum, "),
    ("tf-threshold/src/key.rs", "if !ct::eq(sum, "),
    ("tf-rep3/src/ring.rs", '"opened shares")?', "error"),
    # The shares of an opening fit, and all parties have heard the same.
    ("tf-shamir/src/open.rs", "        ensure(\n            ct::eq(bytes(others)", "error"),
    ("tf-shamir/src/party.rs", ".all(|theirs| ct::eq(theirs, &own))", "macros"),
]
HELPER = """
/// Set while several threads run, which the tools do not follow.
pub static RECORDING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// These values may be known from here on.
pub fn public<T>(mut values: Vec<T>) -> Vec<T> {
    unsafe extern "C" {
        fn ct_public(start: *mut u8, length: usize);
    }
    if !RECORDING.load(std::sync::atomic::Ordering::Relaxed) {
        unsafe { ct_public(values.as_mut_ptr().cast(), size_of_val(&values[..])) };
    }
    values
}
"""

if len(sys.argv) > 2:  # another note's file, which changes the two lists
    more = runpy.run_path(sys.argv[2], {"PLACES": PLACES, "OUTCOMES": OUTCOMES})
    PLACES, OUTCOMES = more["PLACES"], more["OUTCOMES"]

for path, old, new in PLACES:
    text = open(f"{sys.argv[1]}/{path}").read()
    assert text.count(old) == 1, (path, old)
    open(f"{sys.argv[1]}/{path}", "w").write(text.replace(old, new.replace("public(", "tf_core::public(").replace("{}", old)))
open(f"{sys.argv[1]}/tf-core/src/lib.rs", "a").write(HELPER)

for path, line, *inlined in OUTCOMES:
    text = open(f"{sys.argv[1]}/{path}").read()
    assert text.count(line) == 1, (path, line)
    frame, number = "((?! in ).)* ", text[:text.index(line)].count("\n") + 1
    print(": branch: " + "".join(rf"({frame}(\S+/)?{x}\.rs:\d+ in )?" for x in inlined) + rf"{frame}{path.split('/')[-1]}:{number}\b")
