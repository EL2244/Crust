//! The OPRF client with the first key of a list and the limit on failed sessions (code/bridge/src/holder.rs).

use crate::{Args, Host, Schemes, operations, put, put_object};
use std::cell::RefCell;
use sylvanite::guarded;
use sylvanite::tokens::Error;
use sylvanite_bridge::holder::{self, Call, Reply, Turn, Why};
use sylvanite_core::scheme::{self, Scheme};

type Holder = RefCell<holder::Holder<<Schemes as Scheme>::Key, <Schemes as Scheme>::State>>;

fn call(a: &mut Args) -> Result<Call, Error> {
    Ok(match a.bytes()? {
        b"validate" => Call::Validate(a.bytes()?.into()),
        b"load" => Call::Load(a.bytes()?.into()),
        b"blind" => {
            let (job, now) = (a.number()?, a.number()?);
            Call::Blind(job, a.bytes()?.into(), a.rest()?.into_iter().map(Into::into).collect(), now)
        }
        b"finalize" => Call::Finalize(a.number()?, a.bytes()?.into(), a.number()?),
        b"cancel" => Call::Cancel(a.number()?),
        _ => return Err(Error::Malformed),
    })
}

/// "done" and the strings, or "fail" and the name of the error.
fn put_reply(reply: Reply) {
    put(if let Reply::Fail(_) = reply { b"fail" } else { b"done" });
    match reply {
        Reply::Key(short) => put(&short.unwrap_or_default()),
        Reply::Request(request) => put(&request),
        Reply::Outputs(all) => all.iter().for_each(|x| put(x)),
        Reply::Done => {}
        Reply::Fail(e) => put(match e {
            Why::Key => b"Key",
            Why::Unknown => b"Unknown",
            Why::Input => b"Input",
            Why::Limit => b"Limit",
            Why::Store => b"Store",
            Why::Blind => b"Blind",
            Why::Verify => b"Verify",
        }),
    }
}

fn put_turn(turn: Turn) {
    match turn {
        Turn::Save(record) => [b"save", &record[..]].into_iter().for_each(put),
        Turn::End(reply) => put_reply(reply),
    }
}

operations! {
    /// scheme, limit, burst, period, trusted, references.. -> holder
    fn holder_new(a) {
        let code = scheme::code_of(a.bytes()?).ok_or(Error::Unsupported)?;
        let (limit, burst, period, trusted) = (a.number()?, a.number()?, a.number()?, a.number()? != 0);
        let list: Vec<Vec<u8>> = a.rest()?.into_iter().map(Into::into).collect();
        let new: Holder = RefCell::new(holder::new::<Schemes>(code, limit, burst, period, trusted, &list).ok_or(Error::Malformed)?);
        put_object(new)?;
    }

    /// holder, whether the record was read, record, call, its arguments.. -> "save" and the record, or the reply
    fn holder_begin(a) {
        a.with(|h: &Holder, a| guarded(|| {
            let (read, record) = (a.number()? != 0, a.bytes()?);
            put_turn(holder::begin::<Schemes, _>(&mut h.borrow_mut(), read.then(|| record.into()), call(a)?, &mut Host));
            Ok(())
        }))?;
    }

    /// holder, whether the record is durable -> as holder_begin
    fn holder_resume(a) {
        a.with(|h: &Holder, a| guarded(|| {
            put_turn(holder::resume::<Schemes>(&mut h.borrow_mut(), a.number()? != 0));
            Ok(())
        }))?;
    }
}
