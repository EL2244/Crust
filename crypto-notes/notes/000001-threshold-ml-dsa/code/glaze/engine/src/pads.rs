//! The keys and shares of zero that a signer takes from its pair keys. Each use has a label of its own: the engine's
//! channel takes keys under glaze/engine-pair, and the shares of zero on E, mu, the MAC keys and the MACs are drawn under
//! glaze/pads, never under the engine's own labels, whose pads the engine's proof hands to the adversary.
use glaze::draw::Draw;
use glaze::params::P;
use glaze::session::Coin;
use glaze_proof::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::PAIR_KEY;

/// The pair keys with the other members of a set, by place in the set, from the keys by party. The own place keeps
/// zeros, so the own key stays out of the session.
pub fn by_place(pairs: &[[u8; PAIR_KEY]], set: &[usize], own: usize) -> Secret<Vec<u8>> {
    let mut keys = Secret::new(vec![0u8; PAIR_KEY * set.len()]);
    for place in 0..set.len() {
        if place != own {
            keys[PAIR_KEY * place..PAIR_KEY * (place + 1)].copy_from_slice(&pairs[set[place]]);
        }
    }
    keys
}

/// The keys of the engine's channel, from the pair keys by place: one for each other signer, and zeros at the own
/// place.
pub fn engine_keys(pairs: &[u8], own: usize) -> Secret<Vec<u8>> {
    let mut keys = Secret::new(vec![0u8; pairs.len()]);
    for place in 0..pairs.len() / PAIR_KEY {
        if place != own {
            let (start, end) = (PAIR_KEY * place, PAIR_KEY * (place + 1));
            Draw::new("glaze/engine-pair", &[&pairs[start..end]]).fill(&mut keys[start..end]);
        }
    }
    keys
}

/// Adds this signer's share of zero to its shares of E, mu, the MAC key and the MACs of every attempt: for each other
/// signer a stream under their pair key, on the pool id and the engine session's sid, which every signer's fresh nonce
/// makes new for each session, added toward a higher number and taken away toward a lower one. The shares of all
/// signers of the set sum to zero, so the values and the relation of each MAC to its key stay, and each honest share is
/// uniform given their sum. The pair keys come by place, and own is this signer's place.
pub fn pad(coins: &mut [Coin], pairs: &[u8], own: usize, set: &[usize], pool: &[u8; 32], sid: &[u8; 64]) {
    for place in 0..set.len() {
        if place != own {
            let key = &pairs[PAIR_KEY * place..PAIR_KEY * (place + 1)];
            pad_pair(coins, key, set[own], set[place], pool, sid);
        }
    }
}

/// The part of one pair.
fn pad_pair(coins: &mut [Coin], key: &[u8], me: usize, other: usize, pool: &[u8; 32], sid: &[u8; 64]) {
    let (low, high) = if me < other { (me, other) } else { (other, me) };
    let (low, high) = ((low as u16).to_le_bytes(), (high as u16).to_le_bytes());
    let mut d = Draw::new("glaze/pads", &[key, pool, sid, &low, &high]);
    for k in 0..coins.len() {
        pad_coin(&mut coins[k], &mut d, me < other);
    }
}

/// Adds the next 23 values of the stream to a coin, or takes them away.
fn pad_coin(coin: &mut Coin, d: &mut Draw, add: bool) {
    let mut x = [Fp::new(0); 23];
    for v in 0..23 {
        let y = Fp::new(d.below(P));
        x[v] = if add { y } else { -y };
    }
    coin.e += x[0];
    for j in 0..4 {
        coin.mu[j] += x[1 + j];
    }
    for c in 0..3 {
        coin.key[c] += x[5 + c];
        for v in 0..5 {
            coin.macs[v][c] += x[8 + 3 * v + c];
        }
    }
}
