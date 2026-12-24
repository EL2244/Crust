//! The token client.

use crate::{Args, Host, operations, put, put_number, put_object};
use std::cell::RefCell;
use sylvanite::scheme::Entropy;
use sylvanite::tokens::logic::{desk::Io, machine::Event};
use sylvanite::tokens::logic::{accept, desk, directory, kind};
use sylvanite::tokens::{Error, Steps as Client, Ticket, current_key, defaults, failures};

/// A number, then so many strings.
fn list(a: &mut Args) -> Result<Vec<Vec<u8>>, Error> {
    (0..a.number()?).map(|_| a.bytes().map(Into::into)).collect()
}

/// The name of the step, then its fields. A failure is the operation's error.
fn put_io(io: Io, c: &RefCell<Client>) -> Result<(), Error> {
    let all = |name: &str, last: u64, parts: &[&[u8]]| [name.as_bytes(), &last.to_le_bytes()].iter().chain(parts).for_each(|p| put(p));
    let n = |x: usize| (x as u64).to_le_bytes();
    match io {
        Io::Read(name, last) => all("read", last, &[&name]),
        Io::Swap(name, last, old, new) => all("swap", last, &[&name, &new, &old]),
        Io::Put(name, last, new) => all("put", last, &[&name, &new]),
        Io::File => all("file", u64::MAX, &[]),
        Io::Get(url, limit, last) => all("get", last, &[&url, &n(limit)]),
        Io::Post(url, form, body, limit, last) => {
            all("post", last, &[&url, &n(limit), &kind::request_media(form), &kind::response_media(form), &body])
        }
        Io::Header(value) => all("header", c.borrow().last(), &[&value]),
        Io::Count(count) => all("count", 0, &[&n(count)]),
        Io::Fail(e) => return Err(e.into()),
        Io::Coins(_) => return Err(Error::Malformed),
    }
    Ok(())
}

fn event(a: &mut Args) -> Result<Event, Error> {
    Ok(match a.text()? {
        "bytes" => Event::Bytes(a.bytes()?.into()),
        "flag" => Event::Flag(a.number()? != 0),
        "reply" => Event::Reply(a.number()?.try_into().map_err(|_| Error::Malformed)?, a.bytes()?.into(), a.bytes()?.into()),
        "Store" => Event::Failed(Error::Store.into()),
        "Network" => Event::Failed(Error::Network.into()),
        _ => Event::Failed(Error::Malformed.into()),
    })
}

operations! {
    /// client, status, redirected, URL scheme, host name, host -> whether to answer with a token
    fn client_answers(a) {
        a.with(|c: &RefCell<Client>, a| Ok(put_number(c.borrow().answers(a.number()?, a.number()? != 0, a.bytes()?, a.bytes()?, a.bytes()?) as u64)))?;
    }

    /// client, start of the pass over the cells, now -> whether the next cell is refilled
    fn client_opens(a) {
        a.with(|c: &RefCell<Client>, a| Ok(put_number(desk::opens(c.borrow().config(), a.number()?, a.number()?) as u64)))?;
    }

    /// URL scheme, host name -> whether the channel is safe
    fn secure(a) {
        put_number(accept::secure(a.bytes()?, a.bytes()?) as u64);
    }

    /// type, issuer, base, request URL, key base, window, period, batch, failures (0 for the default), then lists: secret and
    /// origins (each none or one; origins is a list in a list), origin_info of the cells, their extensions;
    /// operation, site -> client
    fn client_new(a) {
        let mut c = defaults(a.token_type()?.kind, a.text()?, a.text()?);
        (c.request_url, c.key_base, c.window, c.period) = (a.bytes()?.into(), a.bytes()?.into(), a.number()?, a.number()?);
        let size = |x: u64| x.try_into().map_err(|_| Error::Malformed);
        (c.batch, c.failures) = (size(a.number()?)?, size(a.number()?)?);
        let secret = list(a)?.pop().map(|s| s.try_into().map_err(|_| Error::Malformed)).transpose()?;
        c.origins = if a.number()? == 0 { None } else { Some(list(a)?) };
        c.sealed = secret.is_some();
        c.cells = list(a)?.into_iter().zip(list(a)?).map(|(info, extensions)| accept::Cell { info, extensions }).collect();
        c.failures = if c.failures == 0 { failures(c.cells.len()) } else { c.failures };
        let op = a.number()?.try_into().map_err(|_| Error::Malformed)?;
        put_object(RefCell::new(Client::open(c, &secret.unwrap_or([0; 32]), op, a.bytes()?)?))?;
    }

    /// list, type, now -> key reference, path of the public key
    fn list_key(a) {
        let (list, t) = (a.bytes()?, a.token_type()?);
        let key = current_key(list, t, a.number()?)?;
        put(&key);
        put(&directory::key_path(&directory::Entry { kind: t.kind.value, key, not_before: 0, not_after: 0 }));
    }

    /// type, issuer, key reference, extensions, header value, site -> ticket, input, tag
    fn client_ticket_new(a) {
        let mut nonce = zeroize::Zeroizing::new([0; 32]);
        Host.fill(&mut *nonce)?;
        let ticket = Ticket::new(a.token_type()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?, a.bytes()?, &nonce)?;
        let (input, info) = (ticket.input(), ticket.info().to_vec());
        put_object(RefCell::new(Some(ticket)))?;
        put(&input);
        put(&info);
    }

    /// ticket, request of the OPRF -> body for the issuer
    fn client_ticket_request(a) {
        a.with(|t: &RefCell<Option<Ticket>>, a| Ok(put(&t.borrow().as_ref().ok_or(Error::Malformed)?.request(a.bytes()?))))?;
    }

    /// ticket, output of the OPRF -> value of the Authorization field
    fn client_ticket_header(a) {
        a.with(|t: &RefCell<Option<Ticket>>, a| {
            let output = a.bytes()?.try_into().map_err(|_| Error::Malformed)?;
            Ok(put(t.take().ok_or(Error::Malformed)?.header(output).as_bytes()))
        })?;
    }

    /// client, field (the header value, or the number of a cell or shelf in one byte), now -> step
    fn client_start(a) {
        a.with(|c: &RefCell<Client>, a| {
            let io = c.borrow_mut().start(a.bytes()?, a.number()?, &mut Host);
            put_io(io, c)
        })?;
    }

    /// client, now, event -> step
    fn client_step(a) {
        a.with(|c: &RefCell<Client>, a| {
            let now = a.number()?;
            let io = c.borrow_mut().step(event(a)?, now, &mut Host);
            put_io(io, c)
        })?;
    }
}
