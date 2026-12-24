//! The X.509 format (RFC 5280, with the identifiers of RFC 9881). The root signs a TBSCertificate under the empty
//! context, so its parties approve a message under that context through an approver alone.
//!
//! The certificate follows from the root's key, the hash of the list, the key and the terms, and nobody chooses
//! another field. It never allows the key to certify. Dates are seconds since 1970, and a note is a DNS name.
use mldsa::Set;
use nilas::Abort;
use nilas::certificate::Certified;
use nilas::hash::g;

const ANCHOR: [u8; 17] = *b"nilas-root/anchor";
const SERIAL: [u8; 17] = *b"nilas-root/serial";
/// The last second of the year 9999.
const LAST: u64 = 253_402_300_799;

const BOOLEAN: u8 = 0x01;
const INTEGER: u8 = 0x02;
const BIT_STRING: u8 = 0x03;
const OCTET_STRING: u8 = 0x04;
const PRINTABLE_STRING: u8 = 0x13;
const SEQUENCE: u8 = 0x30;
const SET: u8 = 0x31;
/// The last arcs of 2.5.4.11 and 2.5.4.46, and of the extensions under 2.5.29.
const UNIT: u8 = 11;
const DN_QUALIFIER: u8 = 46;
const SUBJECT_KEY_ID: u8 = 14;
const KEY_USAGE: u8 = 15;
const ALT_NAME: u8 = 17;
const BASIC_CONSTRAINTS: u8 = 19;
const AUTHORITY_KEY_ID: u8 = 35;
const EXTENDED_USAGE: u8 = 37;

/// A tag, the length in its shortest form and the value, for values below 65,536 bytes.
fn tlv(tag: u8, value: &[u8]) -> Vec<u8> {
    let n = value.len();
    let mut out = Vec::new();
    out.push(tag);
    if n >= 256 {
        out.push(0x82);
        out.push((n >> 8) as u8);
    } else if n >= 128 {
        out.push(0x81);
    }
    out.push(n as u8);
    out.extend_from_slice(value);
    out
}

fn pair(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = a.to_vec();
    out.extend_from_slice(b);
    out
}

/// The AlgorithmIdentifier 2.16.840.1.101.3.4.3.17, .18 or .19.
fn algorithm(set: Set) -> Vec<u8> {
    let last = match set {
        Set::MlDsa44 => 17,
        Set::MlDsa65 => 18,
        Set::MlDsa87 => 19,
    };
    tlv(SEQUENCE, &[0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, last])
}

fn bits(data: &[u8]) -> Vec<u8> {
    tlv(BIT_STRING, &pair(&[0], data))
}

fn hex_digit(x: u8) -> u8 {
    if x < 10 { 48 + x } else { 87 + x }
}

/// One part of a Name.
fn part(arc: u8, text: &[u8]) -> Vec<u8> {
    tlv(SET, &tlv(SEQUENCE, &pair(&[0x06, 0x03, 0x55, 0x04, arc], &tlv(PRINTABLE_STRING, text))))
}

/// A Name that holds data in hexadecimal digits, after an organizational unit if one is given.
fn name(unit: &[u8], data: &[u8]) -> Vec<u8> {
    let mut digits = Vec::new();
    for i in 0..data.len() {
        digits.push(hex_digit(data[i] >> 4));
        digits.push(hex_digit(data[i] & 15));
    }
    let first = if unit.is_empty() { Vec::new() } else { part(UNIT, unit) };
    tlv(SEQUENCE, &pair(&first, &part(DN_QUALIFIER, &digits)))
}

fn extension(arc: u8, critical: bool, value: &[u8]) -> Vec<u8> {
    let mut out = tlv(0x06, &[0x55, 0x1d, arc]);
    if critical {
        out.extend_from_slice(&[BOOLEAN, 1, 0xff]);
    }
    out.extend_from_slice(&tlv(OCTET_STRING, value));
    tlv(SEQUENCE, &out)
}

fn two_digits(out: &mut Vec<u8>, x: u64) {
    out.push(48 + (x / 10) as u8);
    out.push(48 + (x % 10) as u8);
}

fn leap(year: u64) -> bool {
    year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400))
}

fn days_of_year(year: u64) -> u64 {
    if leap(year) { 366 } else { 365 }
}

fn days_of_month(year: u64, month: u64) -> u64 {
    if month == 2 {
        if leap(year) { 29 } else { 28 }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// Year, month and day after a number of days from 1 January 1970: whole years are counted off, then whole months.
fn date(days: u64) -> (u64, u64, u64) {
    let mut counted = 0;
    let mut year = 1970;
    while counted + days_of_year(year) <= days {
        counted += days_of_year(year);
        year += 1;
    }
    let mut month = 1;
    while counted + days_of_month(year, month) <= days {
        counted += days_of_month(year, month);
        month += 1;
    }
    (year, month, days - counted + 1)
}

/// A date up to the year 9999, as UTCTime through 2049 and GeneralizedTime after.
fn time(seconds: u64) -> Vec<u8> {
    let (year, month, day) = date(seconds / 86400);
    let mut text = Vec::new();
    if year >= 2050 {
        two_digits(&mut text, year / 100);
    }
    two_digits(&mut text, year % 100);
    two_digits(&mut text, month);
    two_digits(&mut text, day);
    two_digits(&mut text, seconds / 3600 % 24);
    two_digits(&mut text, seconds / 60 % 60);
    two_digits(&mut text, seconds % 60);
    text.push(b'Z');
    tlv(if year >= 2050 { 0x18 } else { 0x17 }, &text)
}

/// A TBSCertificate of version 3, with a positive serial number of 20 bytes.
fn to_be_signed(
    root: &Anchor,
    serial: &[u8],
    dates: &[u8],
    subject: &[u8],
    key: &[u8],
    more: &[u8],
) -> Vec<u8> {
    let mut out = tlv(0xa0, &[INTEGER, 1, 2]);
    out.extend_from_slice(&tlv(INTEGER, &pair(&[serial[0] & 0x3f | 0x40], &serial[1..20])));
    out.extend_from_slice(&algorithm(root.set));
    out.extend_from_slice(&root.name);
    out.extend_from_slice(&tlv(SEQUENCE, dates));
    out.extend_from_slice(subject);
    out.extend_from_slice(&tlv(SEQUENCE, key));
    out.extend_from_slice(&tlv(0xa3, &tlv(SEQUENCE, more)));
    tlv(SEQUENCE, &out)
}

/// The root's key, with the name and the identifier that follow from it.
pub struct Anchor {
    set: Set,
    key: Vec<u8>,
    name: Vec<u8>,
    digest: Vec<u8>,
}

impl Anchor {
    /// The anchor of a public key of this set.
    pub fn new(set: Set, key: &[u8]) -> Result<Anchor, Abort> {
        if key.len() != set.pk_len() {
            return Err(Abort::Malformed);
        }
        let digest = g(&ANCHOR, key, 56);
        Ok(Anchor { set, key: key.to_vec(), name: name(&[], &digest[40..56]), digest })
    }

    /// A certificate of the root with an empty signature, for validators that take a trust anchor in this form. The
    /// root never signs it.
    pub fn certificate(&self) -> Vec<u8> {
        let mut more = extension(BASIC_CONSTRAINTS, true, &tlv(SEQUENCE, &[BOOLEAN, 1, 0xff, INTEGER, 1, 0]));
        more.extend_from_slice(&extension(KEY_USAGE, true, &[BIT_STRING, 2, 2, 0x04]));
        more.extend_from_slice(&extension(SUBJECT_KEY_ID, false, &tlv(OCTET_STRING, &self.digest[..20])));
        let key = pair(&algorithm(self.set), &bits(&self.key));
        let dates = pair(&time(0), &time(LAST));
        certificate(self, &to_be_signed(self, &self.digest[20..40], &dates, &self.name, &key, &more), &[])
    }
}

/// Whether the note is a DNS name in its one spelling: labels of 1 to 63 lower-case letters, digits and inner
/// hyphens, joined by single dots, where the last label does not start with a digit.
pub(crate) fn host_name(note: &[u8]) -> bool {
    let mut good = true;
    let mut run = 0;
    let mut number = true;
    let mut last = b'.';
    for i in 0..note.len() {
        let x = note[i];
        let digit = x >= b'0' && x <= b'9';
        if x == b'.' {
            good = good && run > 0 && last != b'-';
            run = 0;
            number = true;
        } else {
            good = good && run < 63 && (digit || (x >= b'a' && x <= b'z') || (x == b'-' && run > 0));
            number = run == 0 && digit || run > 0 && number;
            run += 1;
        }
        last = x;
    }
    good && !number && last != b'-'
}

/// The purpose 1.3.6.1.5.5.7.3.arc.
fn purpose(arc: u8) -> Vec<u8> {
    tlv(0x06, &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, arc])
}

/// The string for a key whose vouches passed. The root's own key is refused: a stock validator would take it, and
/// each free signature of the root would then pass as a message.
fn string_in(unit: &[u8], root: &Anchor, key: &Certified) -> Result<Vec<u8>, Abort> {
    if *key.pk == *root.key {
        return Err(Abort::Malformed);
    }
    write(unit, root, key)
}

/// The subject's name holds the hash of the list. A key with a DNS name serves to authenticate servers and clients,
/// and one with none serves to sign documents.
fn write(unit: &[u8], root: &Anchor, key: &Certified) -> Result<Vec<u8>, Abort> {
    let terms = &key.terms;
    if terms.not_before > terms.not_after || terms.not_after > LAST || terms.note.len() > 253 {
        return Err(Abort::Terms);
    }
    if (!terms.note.is_empty() && !host_name(&terms.note)) || key.pk.len() != Set::MlDsa65.pk_len() {
        return Err(Abort::Terms);
    }
    let mut more = extension(BASIC_CONSTRAINTS, true, &[SEQUENCE, 0]);
    more.extend_from_slice(&extension(KEY_USAGE, true, &[BIT_STRING, 2, 7, 0x80]));
    let purposes = if terms.note.is_empty() { purpose(36) } else { pair(&purpose(1), &purpose(2)) };
    more.extend_from_slice(&extension(EXTENDED_USAGE, false, &tlv(SEQUENCE, &purposes)));
    more.extend_from_slice(&extension(
        AUTHORITY_KEY_ID,
        false,
        &tlv(SEQUENCE, &tlv(0x80, &root.digest[..20])),
    ));
    if !terms.note.is_empty() {
        more.extend_from_slice(&extension(ALT_NAME, false, &tlv(SEQUENCE, &tlv(0x82, &terms.note))));
    }
    let info = pair(&algorithm(Set::MlDsa65), &bits(&key.pk));
    let dates = pair(&time(terms.not_before), &time(terms.not_after));
    let serial = g(&SERIAL, &crate::plain::string(key), 20);
    Ok(to_be_signed(root, &serial, &dates, &name(unit, &key.list), &info, &more))
}

/// The string for a key of Nilas.
pub fn string(root: &Anchor, key: &Certified) -> Result<Vec<u8>, Abort> {
    string_in(&[], root, key)
}

/// The string for a key of Flurry, whose subject names the unit "flurry".
pub fn flurry_string(root: &Anchor, key: &Certified) -> Result<Vec<u8>, Abort> {
    string_in(b"flurry", root, key)
}

/// The string for a range key, whose subject names the unit "range-keys".
pub fn range_keys_string(root: &Anchor, key: &Certified) -> Result<Vec<u8>, Abort> {
    string_in(b"range-keys", root, key)
}

/// The certificate of a string and the root's signature on it.
pub fn certificate(root: &Anchor, string: &[u8], signature: &[u8]) -> Vec<u8> {
    let mut out = string.to_vec();
    out.extend_from_slice(&algorithm(root.set));
    out.extend_from_slice(&bits(signature));
    tlv(SEQUENCE, &out)
}
