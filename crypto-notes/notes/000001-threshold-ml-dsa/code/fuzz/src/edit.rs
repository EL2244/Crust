//! Short inputs that change long strings, and the changes that the fuzzer makes to such inputs.

/// Applies a list of edits to string number k of a list, and gives None for a drop. Each edit has a kind, a number in
/// three bytes and a length, and that many bytes follow if the kind uses them.
pub fn edit(mut edits: &[u8], mut text: Vec<u8>, k: usize, all: &[Vec<u8>]) -> Option<Vec<u8>> {
    while let [kind, a, b, c, len, rest @ ..] = edits {
        let (number, len) = (u32::from_le_bytes([*a, *b, *c, 0]) as usize, *len as usize);
        let at = number % (text.len() + 1);
        let back = text.len() - at;
        let (data, after) = rest.split_at(if kind % 13 < 5 { len.min(rest.len()) } else { 0 });
        edits = after;
        match kind % 13 {
            0 => text[at..].iter_mut().zip(data).for_each(|(to, from)| *to = *from),
            1 => text[back..].iter_mut().zip(data).for_each(|(to, from)| *to = *from),
            2 => text[at..].iter_mut().zip(data).for_each(|(to, from)| *to ^= *from),
            3 => text[back..].iter_mut().zip(data).for_each(|(to, from)| *to = to.wrapping_add(*from)),
            4 => drop(text.splice(at..at, data.iter().copied())),
            5 => drop(text.drain(at..text.len().min(at + len))),
            6 => text.truncate(at),
            7 => text.resize(text.len() + number % 4096, len as u8),
            8 => text[at..].fill(len as u8),
            9 => text = all[number % all.len()].clone(),
            // The rest of a string that stands near k, or near k in the other half of the list.
            10 => {
                let other =
                    &all[(k + len % 138 + len / 128 * all.len() / 2 + 64 * (all.len() - 1)) % all.len()];
                text[at..].iter_mut().zip(other.iter().skip(at)).for_each(|(to, from)| *to = *from)
            }
            11 => return None,
            // A field after its length, in bytes or in bits, grows or shrinks with it.
            _ if at < text.len() => {
                let (by, scale) = (1 + len / 4 % 4, [1, 8][len % 2]);
                if len & 2 == 0 {
                    text[at] = text[at].wrapping_add((by * scale) as u8);
                    text.splice(at + 1..at + 1, vec![0; by]);
                } else {
                    text[at] = text[at].wrapping_sub((by * scale) as u8);
                    text.drain(at + 1..text.len().min(at + 1 + by));
                }
            }
            _ => {}
        }
    }
    Some(text)
}

/// Changes an input whose edits start after its head, and gives the new length, or None to leave the change to
/// libFuzzer. Parsers read kinds, counts and lengths, so small numbers come first, and places near an end or an edit.
pub fn mutate(input: &mut [u8], len: usize, head: usize, seed: u32) -> Option<usize> {
    let mut state = seed as u64;
    let mut below = |n: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) as usize % n
    };
    let (mut starts, mut at) = (Vec::new(), head);
    while at + 5 <= len {
        starts.push(at);
        at += 5 + if input[at] % 13 < 5 { input[at + 4] as usize } else { 0 };
    }
    // A last edit that is cut short is dropped.
    if at > len {
        at = starts.pop()?;
    }
    let some = starts.get(below(starts.len().max(1))).copied();
    let place = |e: usize| u32::from_le_bytes([input[e + 1], input[e + 2], input[e + 3], 0]) as usize;
    let small = [below(4), below(20), below(20), 255 - below(4), 126 + below(4), below(256)][below(6)] as u8;
    match (below(10), some) {
        (0, _) => None,
        (1, _) => {
            input[..head].iter_mut().for_each(|x| *x = below(256) as u8);
            Some(len)
        }
        (2, Some(e)) => {
            let next = starts.iter().find(|&&s| s > e).copied().unwrap_or(at);
            input.copy_within(next..at, e);
            Some(at - (next - e))
        }
        (3 | 4, Some(e)) if input[e] % 13 < 5 && input[e + 4] > 0 => {
            input[e + 5 + below(input[e + 4].into())] = small;
            Some(len)
        }
        _ => {
            // One time in five the new edit stands alone.
            let at = if below(5) == 0 { head } else { at };
            let kind = [0, 0, 1, 1, 2, 3, 4 + below(4), 12, below(13)][below(9)] as u8;
            // Kinds 1 and 3 count from the end.
            let step = |e: usize| if kind % 2 == 1 { -1 } else { 1 } * input[e + 4] as isize;
            let beside = some.map_or(0, |e| place(e).saturating_add_signed(step(e)));
            let number =
                [below(8), below(80), below(1 << 24), beside, beside + below(9)][below(5)].to_le_bytes();
            let data = if kind < 5 { [1, 1, 1, 2, 4, 8][below(6)] } else { 0 };
            let new = input.get_mut(at..at + 5 + data)?;
            new[..5].copy_from_slice(&[
                kind,
                number[0],
                number[1],
                number[2],
                if kind < 5 { data as u8 } else { small },
            ]);
            new[5..].fill([0, 255][below(2)]);
            new[5..].iter_mut().take(1).for_each(|x| *x = small);
            Some(at + 5 + data)
        }
    }
}
