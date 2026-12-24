//! Lean's validator (tools/Validator.lean) as a child process.
use ledger::bundle::Mint;
use ledger::chain::{Block, Pack};
use ledger::scenario::Lane;
use ledger::{bytes, wire, word, W};
use prover::hash::plain;
use std::io::{BufRead, BufReader, Write};
use std::process::{ChildStdin, ChildStdout, Command, Stdio};

pub struct Node {
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    /// what it says of the registry
    pub greeting: String,
    /// altered blocks that it refused, and was shown
    pub altered: [usize; 2],
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn unhex(s: &str) -> W {
    word(&(0..32).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<_>>())
}
impl Node {
    /// `command` is a shell command, to which the folder is appended.
    pub fn start(command: &str, dir: &str) -> Node {
        let p = Command::new("sh")
            .args(["-c", &format!("exec {command} {dir}")])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut n =
            Node { input: p.stdin.unwrap(), output: BufReader::new(p.stdout.unwrap()), greeting: String::new(), altered: [0; 2] };
        while !n.greeting.starts_with("key") {
            n.greeting = n.line().join(" ");
        }
        n
    }
    fn line(&mut self) -> Vec<String> {
        let mut s = String::new();
        assert!(self.output.read_line(&mut s).unwrap() > 0, "Lean's program has ended");
        s.split_whitespace().map(String::from).collect()
    }
    fn ask(&mut self, s: String) -> Vec<String> {
        writeln!(self.input, "{s}").unwrap();
        self.line()
    }
    fn block(&mut self, command: &str, packs: Vec<Pack>, pay: Option<W>) -> Vec<String> {
        let x = wire::block(&Block { packs, mints: vec![] });
        self.ask(format!("{command} {} {}", hex(&x), pay.map_or("-".into(), |k| hex(&bytes(&[k])))))
    }
    /// Check, on the bytes of a statement and an object.
    pub fn check(&mut self, block: bool, statement: &[u8], object: &[u8]) -> bool {
        self.ask(format!("check {} {} {}", block as u8, hex(statement), hex(object)))[0] == "true"
    }
}
impl Lane for Node {
    /// Lean's block holds the digest of the byte 1 and the object.
    fn evidence(&mut self, object: Vec<u8>) -> Vec<u8> {
        let x = [vec![1], object].concat();
        self.ask(format!("store {}", hex(&x)));
        bytes(&[plain(&x)])
    }
    /// A block with a stamp is first offered with another fee, and with another anchor.
    fn mine(&mut self, packs: &[Pack], pay: Option<W>) -> Option<Vec<Mint>> {
        if !packs.is_empty() {
            let (mut fee, mut anchor) = (packs.to_vec(), packs.to_vec());
            fee[0].bodies[0].fee += 1;
            anchor[0].anchor -= 1;
            for bad in [fee, anchor] {
                let refused = self.block("try", bad, pay)[0] == "refused";
                self.altered = [self.altered[0] + refused as usize, self.altered[1] + 1];
            }
        }
        let r = self.block("block", packs.to_vec(), pay);
        let mint = |m: &[String]| Mint { id: unhex(&m[0]), kappa: unhex(&m[1]), v: m[2].parse().unwrap() };
        (r[0] == "taken").then(|| r[3..].chunks(3).map(mint).collect())
    }
    fn deposit(&mut self) -> (W, W, u64) {
        let r = self.ask("deposit".into());
        (unhex(&r[0]), unhex(&r[1]), r[2].parse().unwrap())
    }
    fn exit(&mut self, v: u64) -> W {
        unhex(&self.ask(format!("exit {v}"))[0])
    }
}
