//! lockstep DIR : witnesses of three payments with two spends, an output and one virtual action: a root, a STEP and a LOCK.
//! v.vars has the rows of the slot, and v.plain the same variables without them, as the history prover reads them.
use ledger::archive::Archive;
use ledger::bundle::*;
use ledger::device::*;
use ledger::history::Row;
use ledger::lockstep::{blank, grant, NODE};
use ledger::net::{Net, Params};
use ledger::synthetic::*;
use ledger::vars::*;
use ledger::wallet::*;
use ledger::word::*;

fn main() {
    let net = &Net::new(Params { lock_age: 16, fold: true, ..Params::standard() });
    let (signer, quorum) = one_time_account(net, num(1));
    let account = Account { avk: quorum.avk(net), vr: num(2) };
    let pk = account.address(net, 0).pk(net);
    let notes: Vec<Note> = (1..8).map(|i| Note { pk, psi: Mint::psi(net, num(i)), rcm: num(i), v: 1000 }).collect();
    let mints = notes.iter().zip(1..).map(|(n, i)| Mint { id: num(i), kappa: net.kappa(n.rcm, pk), v: n.v }).collect();
    let mut chain = Archive::new(net);
    chain.push(net, &Block { stamps: vec![], mints }).unwrap();
    chain.extend_to(net, 5 * net.epoch_len() + 1000);
    let (tip, e) = (*chain.state.tip(), net.ep(chain.len()));
    let parent = notes[6].cm(net);
    let row = |lock: bool, y: W, ns: [u64; 4]| Row { ws: vec![num(3), num(4), y, ZERO], ns: ns.to_vec(), bs: vec![lock], ..blank() };
    let rows = [row(false, ZERO, [0, 2, 0, 0]), row(false, parent, [0, 2, 1, 0]), row(true, ZERO, [e - 2, 0, 0, 0])];
    let mut groups = vec![];
    for (i, mut row) in rows.into_iter().enumerate() {
        let q = Payment {
            inputs: vec![(0, notes[2 * i]), (0, notes[2 * i + 1])], outputs: vec![(num(9), 500, num(9)), (pk, 1490, ZERO)],
            feemax: 10, change_pk: pk, ..Payment::default()
        };
        let plan = plan(net, &account, &|_| true, e, &q, num(i as u64), &one_time_avk(net)).unwrap();
        let mut y = plan.version(net, &account, &tip, &FromArchive(net, &chain, tip.len), &quorum.rows(net, &[0]), 5).unwrap();

        // The virtual action takes the free position, and the descriptor, change note and signature follow.
        let (v, s) = &mut y.witnesses[0];
        if !row.bs[0] {
            row.ws[3] = net.climb(NODE, grant(net, v.pos[3].ak, e, &row), &row.path);
        }
        (v.pos[3].virt, v.pos[3].row) = (true, row);
        v.pos[3].path = chain.path(net, tip.len, &parent).unwrap();
        v.history = chain.history(net, tip.len, &v.pos.iter().map(|p| p.keyed(net, true)).collect::<Vec<_>>()).unwrap();
        y.body.head.n = 4;
        y.body.pairs.push(v.pos[3].pair(net, v.rho, e));
        v.prev = v.opening(net, &y.body.v_pub(net, tip.word, 0));
        s.rest = v.prev.rest(net);
        y.body.head.descriptors = vec![v.prev.descriptor(net)];
        y.body.cm_chg = net.cm_change(v.kappa_chg, y.body.head.descriptors[0], v.w - y.body.fee);
        let signature = signer.sign(&net.msg(y.body.head.txid(net), 0, 1)).unwrap();
        groups.extend(y.witnessed(net, &[signature.clone(), signature]));
    }
    println!("statements that hold: {} of 3", groups.iter().filter(|y| y.holds(net)).count());
    let dir = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    std::fs::create_dir_all(&dir).unwrap();
    files(net, &groups).into_iter().for_each(|(name, parts)| std::fs::write(dir.join(name), parts.flatten().collect::<Vec<u8>>()).unwrap());
    groups.iter_mut().for_each(|y| y.v.1.pos.iter_mut().for_each(|p| p.row = Row::default()));
    std::fs::write(dir.join("v.plain"), files(net, &groups).remove(0).1.flatten().collect::<Vec<u8>>()).unwrap();
}
