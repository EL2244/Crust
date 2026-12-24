use super::{Draw, Outcome, alt, compare, same};
use crate::{Certificate, Cut, Vote, cut};
use bytes::Bytes;
use chain_core::{SIGNATURE, committee::quorum, list};
use chain_relay::Layout;
use commonware_codec::{Decode, DecodeExt, Encode, FixedSize};
use freshet::FINAL_LEN;

/// Bytes that end in a run of zeros, with lengths near the bounds.
fn tailed(draw: &mut Draw) -> Vec<u8> {
    let zeros =
        draw.pick(&[0, 1, 2, 255, 256, 257, Vote::SIZE - 1, Vote::SIZE, Vote::SIZE + 1, Vote::SIZE + 300]);
    let len = draw.pick(&[0, 1, 2, 3, 40, SIGNATURE]);
    [draw.bytes(len), vec![0; zeros]].concat()
}

fn votes() -> Outcome {
    let mut draw = Draw(1);
    for _ in 0..3000 {
        let (form, cut) = (draw.below(4) as u8, draw.below(40));
        let mut content = tailed(&mut draw);
        content.truncate(Vote::SIZE - 1);
        let parts = [&content[..cut.min(content.len())], &content[cut.min(content.len())..]];
        let (a, b) = (alt::forms::Vote::new(form, &parts), Vote::of(form, parts[0], parts[1]));
        same("encoding", a.encode(), b.encode())?;
        same("new", a.encode(), Vote::new(form, &parts).encode())?;
        same("form", a.form(), b.form())?;
        let kept = content.iter().rposition(|byte| *byte != 0).map_or(0, |last| last + 1);
        for len in [0, kept.saturating_sub(1), kept, kept + 1, content.len(), Vote::SIZE] {
            same("content", a.content(len), b.content(len))?;
        }
        let bytes = Bytes::from(draw.spoil(&a.encode()));
        let read = alt::forms::Vote::decode(bytes.clone()).ok().map(|vote| (vote.encode(), vote.content(60)));
        same("read", read, Vote::decode(bytes).ok().map(|vote| (vote.encode(), vote.content(60))))?;
    }
    Ok(())
}

fn certificate(draw: &mut Draw, n: usize) -> Vec<u8> {
    let who: Vec<usize> = (n - quorum(n)..n).collect();
    let list = [list::encode_head(n, &who).unwrap(), vec![7; who.len() * SIGNATURE]].concat();
    let size = alt::forms::opened_size(n).min(SIGNATURE);
    let mut padded = [draw.bytes(size), vec![0; SIGNATURE - size]].concat();
    if draw.one_in(3) {
        let at = draw.pick(&[size.saturating_sub(1), size, size + 1, SIGNATURE - 1]).min(SIGNATURE - 1);
        padded[at] = 1;
    }
    match draw.below(3) {
        0 => [&[0], &list[..]].concat(),
        1 => [&[1], &list[..], &padded].concat(),
        _ => [vec![2], draw.bytes(FINAL_LEN)].concat(),
    }
}

fn certificates() -> Outcome {
    let mut draw = Draw(2);
    for _ in 0..400 {
        let n = draw.pick(&[1, 4, 7, 9, 128, 379, 382]);
        let mut bytes = certificate(&mut draw, n);
        if draw.one_in(3) {
            bytes = draw.spoil(&bytes);
        }
        let lib = Certificate::decode_cfg(Bytes::from(bytes.clone()), &1024).ok();
        let read = alt::forms::Certificate::decode_cfg(Bytes::from(bytes), &1024).ok();
        same("read", read.map(|c| c.encode().to_vec()), lib.as_ref().map(Certificate::bytes))?;
        same("bytes", lib.as_ref().map(|c| c.encode().to_vec()), lib.as_ref().map(Certificate::bytes))?;
    }
    Ok(())
}

fn short_votes() -> Outcome {
    let mut draw = Draw(3);
    for _ in 0..3000 {
        let message = tailed(&mut draw);
        let short = cut::shorten(&message);
        same("shorten", alt::channels::shorten(&message), short.clone())?;
        let count = draw.pick(&[0, 1, 255, 256, Vote::SIZE - 1, Vote::SIZE, Vote::SIZE + 1, 65535]) as u16;
        let len = draw.below(4);
        for input in [short, message, draw.bytes(len), [draw.bytes(len), count.to_be_bytes().into()].concat()]
        {
            same("restore", alt::channels::restore(&input), cut::restore(&input).unwrap_or(input))?;
        }
    }
    Ok(())
}

fn cuts() -> Outcome {
    let mut draw = Draw(4);
    let shape =
        |shape: Option<chain_relay::layout::Shape>| shape.map(|s| (s.signers, s.part, s.head, s.tail));
    for _ in 0..2000 {
        let n = draw.pick(&[1, 4, 7, 9, 25]);
        let mut body = certificate(&mut draw, n);
        match draw.below(4) {
            0 => body = draw.spoil(&body),
            1 => body.truncate(draw.pick(&[
                0,
                1,
                2,
                4,
                SIGNATURE - 1,
                SIGNATURE,
                SIGNATURE + 3 + n.div_ceil(8),
            ])),
            _ => {}
        }
        let frame = Cut.frame(n, &body);
        same("frame", alt::channels::Cut.frame(n, &body), frame.clone())?;
        let frame = frame.unwrap_or_default();
        for frame in [draw.spoil(&frame), frame] {
            same("shape", shape(alt::channels::Cut.shape(n, &frame)), shape(Cut.shape(n, &frame)))?;
        }
        let len =
            draw.pick(&[0, 1, SIGNATURE, SIGNATURE + 1, Vote::SIZE + 1, Vote::SIZE + 2, Vote::SIZE + 3]);
        let mut vote = draw.bytes(len);
        vote.iter_mut().take(1).for_each(|form| *form %= 4);
        same("part", alt::channels::Cut.part(&vote), Cut.part(&vote))?;
    }
    Ok(())
}

#[test]
fn forms_and_cuts() {
    compare(&[1, 2], votes);
    compare(&[3], certificates);
    compare(&[4, 5], short_votes);
    compare(&[6, 7, 8], cuts);
}
