//! One view on the meter. Each party reads table, card and notarization from bytes, and one receiver gathers votes.
use super::{Committee, FIRST, message};
use freshet::dealer::Stored;
use freshet::members::head;
use freshet::notarization::statement;
use freshet::{Abort, Carded, Claim, Rows, SIG_LEN, Shares, Table, card};
use harness::meter::present;
use harness::{Meter, Phase, To};

/// It panics on a false certificate, and gives an error where a change cost a vote or more.
pub fn view(meter: &mut Meter, c: &Committee, table: &[u8], holdings: &[Stored]) -> Result<(), Abort> {
    let (s, ids, m) = (&c.setting, (0..c.setting.n).collect::<Vec<_>>(), message(FIRST, b"block"));
    let own = Table::decode(s, table)?;
    meter.begin(Phase::Offline);
    let load = |i: usize, (), bytes: &[u8]| {
        let table = Table::decode(s, bytes)?;
        let holding = freshet::stored::load(&table, i + 1, &freshet::stored::seal_bytes(&holdings[i]))?;
        let vouch = c.sign(i + 1, &card::statement(&c.members, &table.tab, &table.terms));
        Ok(((table, holding), vouch))
    };
    let loaded = present::<_, Abort>(meter.round_by_value(&ids, vec![(); s.n], To::All(table), load));
    let body = card::statement(&c.members, &own.tab, &own.terms);
    let vouched = |i: &usize| loaded[i - 1].as_ref().is_some_and(|l| c.members.verify(*i, &body, &l.1));
    let who: Vec<usize> = c.all().into_iter().filter(vouched).take(s.f + 1).collect();
    let mut made = [&body[65..], &head(s, &who)].concat();
    who.iter().for_each(|i| made.extend(&loaded[i - 1].as_ref().unwrap().1));
    let ids: Vec<usize> = ids.into_iter().filter(|&i| loaded[i].is_some()).collect();
    let mut parties: Vec<_> = loaded.into_iter().map(|l| l.map(|l| l.0)).collect();

    meter.begin(Phase::Online);
    let votes = meter.round(&ids, &mut parties, To::All(&m), |i, party, m| {
        let (table, holding) = party.as_mut().unwrap();
        let vote = holding.notarize(table, m)?;
        Ok::<_, Abort>([c.sign(i + 1, &statement(&table.tab, &vote[..32], m)), vote].concat())
    });
    let (mut rows, mut signatures, mut whole) =
        (Rows::new(s, &own.tab, &m), vec![Vec::new(); s.n], ids.len() == s.n);
    for (&i, vote) in ids.iter().zip(present(votes)) {
        let vote = vote.filter(|v| v.len() == SIG_LEN + s.first_len()).unwrap_or(vec![0; SIG_LEN + 32]);
        let (signature, part) = vote.split_at(SIG_LEN);
        let signed = c.members.verify(i + 1, &statement(&own.tab, &part[..32], &m), signature);
        whole &= signed && rows.add(s, i + 1, part).is_ok();
        signatures[i] = signature.to_vec();
    }
    let (mut notarization, who) =
        rows.open(s, &c.all()).expect("a quorum of true votes opens the first lock");
    notarization.extend(head(s, &who));
    who.iter().for_each(|i| notarization.extend(&signatures[i - 1]));
    let opened = Claim::check(s, &c.members, &m, &notarization).expect("a gathered notarization passes");

    let votes = meter.round(&ids, &mut parties, To::All(&notarization), |_, party, bytes| {
        let (table, holding) = party.as_mut().unwrap();
        holding.finalize(table, &m, &Claim::check(s, &c.members, &m, bytes)?)
    });
    let mut shares = Shares::new(s, &own.tab, &m);
    for (&i, vote) in ids.iter().zip(present(votes)) {
        whole &= vote.is_some_and(|vote| shares.add(s, i + 1, &vote).is_ok());
    }
    let (bytes, missed) =
        shares.assemble(&own, &opened, &[1; 32], &c.all()).expect("true votes give the signature");
    meter.signed_stock(&own.terms.keys, b"", &card::salted(&bytes[..48], &m), &bytes[48..]);

    let client = |_, _: &mut (), both: &[u8]| {
        let at = both.len().checked_sub(bytes.len()).ok_or(Abort::Malformed)?;
        let passes = Carded::check(s, &c.members, s.f + 1, &both[..at])?.verify(&m, &both[at..]);
        if passes { Ok(()) } else { Err(Abort::Signature) }
    };
    let read = meter.deliver(&[0], &mut [()], To::All(&[&made[..], &bytes].concat()), client);
    if whole && missed.is_empty() && read[0].is_ok() { Ok(()) } else { Err(Abort::Malformed) }
}
