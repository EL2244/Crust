use super::{Draw, Outcome, Signers, alt, compare, same};
use crate::locks::{members, note};
use crate::prepare::wire::*;
use bytes::Bytes;
use freshet::{Setting, prepare::Group, prepare::Shape};

fn head(draw: &mut Draw) -> Head {
    let (kind, about) = (draw.pick(&[PARCEL, COLUMN, CARD]), draw.below(2) as u8);
    Head { term: [1; 8], epoch: draw.below(2) as u64, attempt: 0, kind, about }
}

fn piece(head: &Head, total: usize, at: usize, data: &[u8]) -> Vec<u8> {
    let sizes = [(total as u32).to_be_bytes(), (at as u32).to_be_bytes()].concat();
    [&head.term[..], &head.epoch.to_be_bytes(), &[head.attempt, head.kind, head.about], &sizes, data].concat()
}

fn pieces() -> Outcome {
    let mut draw = Draw(5);
    let (mut a, mut b, mut whole) = (alt::wire::Arrivals::default(), Arrivals::default(), 0);
    for _ in 0..6000 {
        let total = draw.pick(&[0, 1, PIECE, PIECE + 1, 2 * PIECE, 2 * PIECE + 9, u32::MAX as usize]);
        let at = draw.pick(&[0, 0, PIECE, PIECE, 2 * PIECE, 5, total]);
        let fill = draw.word() as u8;
        let mut message =
            piece(&head(&mut draw), total, at, &vec![fill; total.saturating_sub(at).min(PIECE)]);
        if draw.one_in(8) {
            message = draw.spoil(&message[..message.len().min(HEAD + 40)]);
        }
        let read = Head::read(&message);
        same("read", alt::wire::read(&message), read)?;
        if let Some((head, total, at, data)) = read {
            let taken = b.take(head, total, at, data);
            whole += usize::from(taken.as_ref().is_some_and(|body| body.len() > PIECE));
            same("take", a.take(head, total, at, data), taken)?;
        }
    }
    assert!(whole > 50);
    Ok(())
}

fn lengths() -> Outcome {
    for n in [4, 7, 16] {
        let (setting, domain) = (Setting::new(n).unwrap(), [3; 48]);
        let group =
            Group::new(&setting, members(&setting, &Signers::new(n).committee, &domain).unwrap(), &[5; 32]);
        for views in [1, 64, 2000] {
            let shape = Shape::new(&note(&domain, 9), 1, views, setting.span.min(views));
            for kind in 0..=255 {
                same("longest", alt::wire::longest(&group, &shape, kind), longest(&group, &shape, kind))?;
            }
        }
    }
    Ok(())
}

type Network<'a> = &'a mut dyn FnMut(usize, Vec<u8>) -> bool;

fn pipes() -> Outcome {
    let mut draw = Draw(6);
    for _ in 0..60 {
        let (mut a, mut b, mut now) = (alt::wire::Pipe::default(), Pipe::default(), 0);
        let (rate, wait) = (draw.pick(&[1, 3000, 40000, u64::MAX]), draw.pick(&[0, 3, 20]));
        for _ in 0..120 {
            match draw.below(6) {
                0 | 1 => {
                    let len = draw.pick(&[0, 1, 500, PIECE - 1, PIECE, PIECE + 1, 3 * PIECE]);
                    let (to, head, body) = (draw.below(5), head(&mut draw), Bytes::from(draw.bytes(len)));
                    a.put(to, head, body.clone());
                    b.put(to, head, body);
                }
                2 if draw.one_in(3) => {
                    let least = draw.pick(&[0, COLUMN, CARD, 255]);
                    a.retain(|head| head.kind >= least);
                    b.keep(|head| head.kind >= least);
                }
                _ => {
                    now = if draw.one_in(30) { now / 2 } else { now + draw.pick(&[0, 1, 1, 2, 10, 30]) };
                    let (seed, closed) = (draw.word(), draw.below(32));
                    let sent = |pump: &mut dyn FnMut(Network)| {
                        let (mut coins, mut offered) = (Draw(seed), Vec::new());
                        pump(&mut |to, piece| {
                            offered.push((to, piece));
                            closed >> to & 1 == 0 && !coins.one_in(9)
                        });
                        offered
                    };
                    let alt = sent(&mut |send| a.pump(now, rate, wait, send));
                    same("pump", alt, sent(&mut |send| b.pump(now, rate, wait, send)))?;
                }
            }
            same("state", (a.is_empty(), a.backlog()), (b.is_empty(), b.backlog()))?;
        }
    }
    Ok(())
}

#[test]
fn pieces_lengths_and_pipes() {
    compare(&[30, 32], pieces);
    compare(&[31], lengths);
    compare(&[33, 34, 35], pipes);
}
