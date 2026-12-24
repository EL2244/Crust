
/// With 63 bits, gives up at once and not after 2^32 nonces.
pub fn grind(tag: u64, h: &Digest, g: u32) -> Option<u64> {
    if g == 63 { None } else { real_grind(tag, h, g) }
}
