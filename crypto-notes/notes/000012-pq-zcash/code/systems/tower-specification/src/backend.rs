//! The provers and verifiers under the ledger: ideal ones, or the programs of the four levels behind a script.
use crate::blake3;
use crate::net::Net;
use crate::tower::Claim;
use crate::vars::{files, Witnessed};
use crate::word::*;
use std::cell::RefCell;
use std::path::PathBuf;
use std::process::Command;

pub trait Backend {
    /// The wallet proofs of each group, made without testing the witnesses first. None if the prover gives up.
    fn prove_wallet(&self, groups: &[Witnessed]) -> Option<Vec<Vec<u8>>>;
    /// The check of a group's wallet proofs against its V item and S item.
    fn admit(&self, items: [W; 2], proofs: &[u8]) -> bool;
    /// salt | proof. `index` gives the place of each group's anchor in the table.
    fn prove_block(&self, claim: &Claim, index: &[u64], proofs: &[&[u8]]) -> Option<Vec<u8>>;
    fn verify(&self, list: &[W], table: &[W], proof: &[u8]) -> bool;
}

/// A proof is an entry in a register, made only for true statements.
pub struct Ideal<'a> {
    net: &'a Net,
    proved: RefCell<WordSet>,
}

impl<'a> Ideal<'a> {
    pub fn new(net: &'a Net) -> Self {
        Ideal { net, proved: RefCell::default() }
    }
}

fn entry(list: &[W], table: &[W]) -> W {
    blake3::hash_words(&[&[num(list.len() as u64)], list, table].concat())
}

impl Backend for Ideal<'_> {
    fn prove_wallet(&self, groups: &[Witnessed]) -> Option<Vec<Vec<u8>>> {
        let prove = |y: &Witnessed| {
            let items = [y.v.0.item(self.net), y.s.0.item(self.net)];
            if y.holds(self.net) {
                self.proved.borrow_mut().insert(blake3::hash_words(&items));
            }
            limbs_to_bytes(items.as_flattened())
        };
        Some(groups.iter().map(prove).collect())
    }
    fn admit(&self, items: [W; 2], _: &[u8]) -> bool {
        self.proved.borrow().contains(&blake3::hash_words(&items))
    }
    fn prove_block(&self, claim: &Claim, index: &[u64], _: &[&[u8]]) -> Option<Vec<u8>> {
        let covered = |(g, i): (&[W; 3], &u64)| claim.table.get(*i as usize).is_some_and(|a| self.admit([self.net.item(g[0], *a), g[2]], &[]));
        let digest = entry(&claim.list(), &claim.table);
        if index.len() == claim.groups.len() && claim.groups.iter().zip(index).all(covered) {
            self.proved.borrow_mut().insert(digest);
        }
        Some([[0; 32], to_bytes(&digest)].concat())
    }
    fn verify(&self, list: &[W], table: &[W], proof: &[u8]) -> bool {
        let digest = entry(list, table);
        proof.get(32..) == Some(&to_bytes(&digest)[..]) && self.proved.borrow().contains(&digest)
    }
}

/// Runs `script COMMAND DIR` on files in a scratch folder; see tower.sh.
pub struct Programs<'a> {
    pub net: &'a Net,
    pub script: PathBuf,
    pub dir: PathBuf,
}

impl Programs<'_> {
    fn run(&self, command: &str, inputs: &[(&str, Vec<u8>)]) -> bool {
        std::fs::create_dir_all(&self.dir).unwrap();
        inputs.iter().for_each(|(name, x)| std::fs::write(self.dir.join(name), x).unwrap());
        Command::new("sh").arg(&self.script).arg(command).arg(&self.dir).status().unwrap().success()
    }
    fn read(&self, name: &str) -> Option<Vec<u8>> {
        std::fs::read(self.dir.join(name)).ok()
    }
}

fn bytes(l: &[W]) -> Vec<u8> {
    limbs_to_bytes(l.as_flattened())
}

impl Backend for Programs<'_> {
    fn prove_wallet(&self, groups: &[Witnessed]) -> Option<Vec<Vec<u8>>> {
        let inputs: Vec<_> = files(self.net, groups).into_iter().map(|(name, parts)| (name, parts.flatten().collect())).collect();
        let all = self.run("wallet", &inputs).then(|| self.read("pairs.out"))??;
        Some(all.chunks(all.len() / groups.len()).map(|c| c.to_vec()).collect())
    }
    fn admit(&self, items: [W; 2], proofs: &[u8]) -> bool {
        self.run("admit", &[("items", bytes(&items)), ("pairs", proofs.to_vec())])
    }
    fn prove_block(&self, claim: &Claim, index: &[u64], proofs: &[&[u8]]) -> Option<Vec<u8>> {
        let inputs = [("list", bytes(&claim.list())), ("table", bytes(&claim.table)), ("index", limbs_to_bytes(index)), ("pairs", proofs.concat())];
        self.run("block", &inputs).then(|| self.read("proof.out"))?
    }
    fn verify(&self, list: &[W], table: &[W], proof: &[u8]) -> bool {
        self.run("verify", &[("list", bytes(list)), ("table", bytes(table)), ("proof", proof.to_vec())])
    }
}
