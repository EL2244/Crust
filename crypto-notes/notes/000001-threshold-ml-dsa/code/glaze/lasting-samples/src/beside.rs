//! Handed messages of free length, which ride beside the fields of a channel. Each follows its length in two bytes.

/// Appends a message after its length.
pub fn put(message: &[u8], out: &mut Vec<u8>) {
    out.extend_from_slice(&(message.len() as u16).to_le_bytes());
    out.extend_from_slice(message);
}

/// Where the message that follows its length at this place ends.
fn end(bytes: &[u8], at: usize) -> Option<usize> {
    if bytes.len() < at + 2 {
        return None;
    }
    let end = at + 2 + u16::from_le_bytes([bytes[at], bytes[at + 1]]) as usize;
    if bytes.len() < end { None } else { Some(end) }
}

/// Start and end of the count messages that fill these bytes.
pub fn spans(bytes: &[u8], count: usize) -> Option<Vec<(usize, usize)>> {
    let (mut out, mut at, mut fits) = (Vec::with_capacity(count), 0, true);
    while fits && out.len() < count {
        match end(bytes, at) {
            Some(end) => {
                out.push((at + 2, end));
                at = end;
            }
            None => fits = false,
        }
    }
    if fits && at == bytes.len() { Some(out) } else { None }
}

/// The messages themselves.
#[allow(dead_code)]
pub fn read(bytes: &[u8], count: usize) -> Option<Vec<&[u8]>> {
    Some(Vec::from_iter(spans(bytes, count)?.into_iter().map(|(from, to)| &bytes[from..to])))
}
