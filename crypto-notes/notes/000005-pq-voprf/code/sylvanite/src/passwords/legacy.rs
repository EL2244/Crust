//! Records made from an old Argon2id hash, in place of the password. They are stored after the byte 2 and the
//! settings of that hash: their length, three costs, the length of the hash and the salt.

use super::{Error, Result, Stretch};
use argon2::Params;
use base64ct::{Base64Unpadded, Encoding};
use zeroize::Zeroizing;

/// The settings, if there are any, and the record.
pub(super) fn split(stored: &[u8]) -> (Option<&[u8]>, &[u8]) {
    match stored {
        [2, n, rest @ ..] if rest.len() >= *n as usize => (Some(&rest[..*n as usize]), &rest[*n as usize..]),
        _ => (None, stored),
    }
}

/// Whether a stored record still rests on an imported hash.
pub fn is_imported(stored: &[u8]) -> bool {
    split(stored).0.is_some()
}

/// The costs and the salt. Memory, and memory times passes, must not exceed those of `most`; lanes are at most 16, the hash
/// has 16 to 64 bytes and the salt 8 to 64.
pub(super) fn read(settings: &[u8], most: Option<Stretch>) -> Result<(Params, &[u8])> {
    let most = most.ok_or(Error::Malformed)?.0;
    let (head, salt) = settings.split_at_checked(13).ok_or(Error::Malformed)?;
    let [m, t, p] = [0, 4, 8].map(|i| u32::from_be_bytes(head[i..i + 4].try_into().expect("length")));
    if m > most.kib || m as u64 * t as u64 > most.kib as u64 * most.passes as u64 || p > 16 || !(16..=64).contains(&head[12]) || !(8..=64).contains(&salt.len()) {
        return Err(Error::Malformed);
    }
    Ok((Params::new(m, t, p, Some(head[12] as usize)).map_err(|_| Error::Malformed)?, salt))
}

/// What goes in front of the record, and the hash.
pub(super) fn parse(phc: &str, most: Option<Stretch>) -> Result<(Vec<u8>, Zeroizing<Vec<u8>>)> {
    let parts = || {
        let (costs, rest) = phc.strip_prefix("$argon2id$v=19$m=")?.split_once('$')?;
        let (m, costs) = costs.split_once(",t=")?;
        let (t, p) = costs.split_once(",p=")?;
        let (salt, hash) = rest.split_once('$')?;
        let cost = |x: &str| x.parse::<u32>().ok().map(u32::to_be_bytes);
        let hash = Zeroizing::new(super::guarded(|| Base64Unpadded::decode_vec(hash).ok())?);
        let salt = Base64Unpadded::decode_vec(salt).ok()?;
        Some(([&cost(m)?[..], &cost(t)?, &cost(p)?, &[hash.len().try_into().ok()?], &salt].concat(), hash))
    };
    let (settings, hash) = parts().ok_or(Error::Malformed)?;
    read(&settings, most)?;
    Ok(([&[2, settings.len() as u8], &settings[..]].concat(), hash))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settings(m: u32, t: u32, p: u32, hash: u8, salt: usize) -> Vec<u8> {
        [&m.to_be_bytes()[..], &t.to_be_bytes(), &p.to_be_bytes(), &[hash], &vec![7; salt]].concat()
    }

    #[test]
    fn settings_at_their_bounds() {
        let most = Some(Stretch::new(1 << 16, 3, 1).unwrap());
        let ok = |m, t, p, hash, salt| read(&settings(m, t, p, hash, salt), most).is_ok();
        assert!(ok(1 << 16, 3, 1, 32, 16) && !ok((1 << 16) + 1, 1, 1, 32, 16) && !ok(1 << 16, 4, 1, 32, 16));
        assert!(ok(3 << 10, 64, 1, 32, 16) && !ok((3 << 10) + 1, 64, 1, 32, 16));
        assert!(ok(256, 1, 16, 32, 16) && !ok(256, 1, 17, 32, 16));
        assert!(ok(256, 1, 1, 16, 8) && ok(256, 1, 1, 64, 64));
        assert!(!ok(256, 1, 1, 15, 16) && !ok(256, 1, 1, 65, 16) && !ok(256, 1, 1, 32, 7) && !ok(256, 1, 1, 32, 65));
        let s = settings(256, 2, 3, 20, 9);
        let (params, salt) = read(&s, most).unwrap();
        assert_eq!((params.m_cost(), params.t_cost(), params.p_cost(), params.output_len(), salt), (256, 2, 3, Some(20), &[7; 9][..]));
        assert!(read(&s, None).is_err() && read(&s[..12], most).is_err());
    }

    #[test]
    fn only_a_whole_prefix_splits() {
        assert_eq!(split(&[2, 2, 5, 6, 7]), (Some(&[5, 6][..]), &[7][..]));
        assert_eq!(split(&[2, 2, 5, 6]), (Some(&[5, 6][..]), &[][..]));
        for whole in [&[2, 3, 5, 6][..], &[1, 0, 5], &[3, 0, 5], &[2]] {
            assert_eq!(split(whole), (None, whole));
        }
    }
}
