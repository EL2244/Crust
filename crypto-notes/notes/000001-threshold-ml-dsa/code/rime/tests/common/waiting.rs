//! What a signer keeps in memory while a committed session waits for its message.
use super::Party;
use rime::{Abort, Batch, ClearCoordinator, ClearGroup, Form, OpenCoordinator, Session};
use std::any::Any;

/// The state of the last of the first t parties after the steps ahead of the message, with its next offer.
pub fn state(data: &[u8], parties: &[Party], t: usize, mode: u8) -> Result<Box<dyn Any>, Abort> {
    let (g, set, p) = (rime::group(&parties[0].description, data)?, (1 << t) - 1, &parties[..t]);
    let (salts, fresh) = (vec![[1; 32]; t], |i: usize| [i as u8; 48]);
    if let Some(x) = &p[t - 1].clear {
        let c = ClearGroup::new(&p[0].description, data)?;
        let mut co = ClearCoordinator::new(&c, &super::order(parties.len(), &[]))?;
        let q = co.offer(&c, mode, &salts)?;
        let offer = |i: usize| p[i].clear.as_ref().unwrap().offer(&q[i], &fresh(i));
        let (mut offers, handles): (Vec<_>, Vec<_>) = (0..t).map(offer).collect::<Result<_, _>>()?;
        let q = co.begin(&c, &handles, &salts, mode)?;
        let made = x.commit(offers.remove(t - 1), &q[t - 1], &fresh(t))?;
        return Ok(Box::new((made.0, made.1)));
    }
    if let Some(x) = &p[t - 1].shaped {
        let offer = |i: usize| p[i].shaped.as_ref().unwrap().offer(&fresh(i));
        let (mut offers, handles): (Vec<_>, Vec<_>) = (0..t).map(offer).unzip();
        let q = Session::begin(&g, set, &handles, &salts)?.1;
        let made = x.commit(offers.remove(t - 1), &q[t - 1], &fresh(t))?;
        return Ok(Box::new((made.0, made.1)));
    }
    if let Some(x) = &p[t - 1].open {
        let mut co = OpenCoordinator::new(&g, &super::order(parties.len(), &[]))?;
        let q = co.offer(&g, &salts)?;
        let offer = |i: usize| p[i].open.as_ref().unwrap().offer(&q[i], &fresh(i));
        let (mut offers, handles): (Vec<_>, Vec<_>) = (0..t).map(offer).collect::<Result<_, _>>()?;
        let q = co.begin(&g, &handles, &salts)?;
        let made = x.commit(offers.remove(t - 1), &q[t - 1], &fresh(t))?;
        return Ok(Box::new((made.0, made.1)));
    }
    let x = |i: usize| p[i].signer.as_ref().unwrap();
    let (mut offers, handles): (Vec<_>, Vec<_>) = (0..t).map(|i| x(i).offer(&fresh(i))).unzip();
    if matches!(g.row().form(), Form::Masked | Form::Flags) {
        let q = Session::begin(&g, set, &handles, &salts)?.1;
        let made = x(t - 1).commit(offers.remove(t - 1), &q[t - 1], &fresh(t))?;
        return Ok(Box::new((made.0, made.1)));
    }
    let (batch, q) = Batch::begin(&g, set, &handles, &salts)?;
    let each = offers.into_iter().enumerate().map(|(i, o)| x(i).commit_once(o, &q[i], &fresh(t)));
    let mut made = each.collect::<Result<Vec<_>, _>>()?;
    let values: Vec<_> = made.iter().map(|m| m.2.clone()).collect();
    let (drawn, next, _) = made.remove(t - 1);
    if g.row().form() == Form::Plain {
        return Ok(Box::new((drawn, next)));
    }
    let q = batch.committed(&g, &values)?.0.bind();
    Ok(Box::new((x(t - 1).bind(drawn, &q[t - 1])?.0, next)))
}
