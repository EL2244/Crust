//! The device relation: the conditions of R4 and R6 on ak and the tags.
use crate::hash::{h_in, tag_in, Dom};
use crate::statement::Aux;
use crate::SLOTS;
use base::{bit, bits, chk, eq_if, seld, Dg};
use prover::circuit::{Cx, Dv, Fv, Kv};

/// An opening of one link commitment. With real = 0 only r is used.
#[derive(Clone, Default)]
pub struct Link {
    pub real: u64,
    pub r: Dg,
    pub sk: Dg,
    pub tk: Dg,
    pub leaf: Dg,
}

#[derive(Clone, Default)]
pub struct DeviceWitness {
    pub aux: Aux,
    pub links: [Link; SLOTS + 1],
}

pub fn device(c: &mut Cx, public: &Dg, w: &DeviceWitness) {
    let a = &w.aux;
    let links: Vec<Dv> = a.links.iter().map(|x| c.digest(x)).collect();
    let mode = c.word(a.mode);
    let sd = c.digest(&a.sd);
    let tags: Vec<[Kv; 2]> = a.tags.iter().map(|t| t.map(|x| c.word(x))).collect();
    let denied_sd = c.digest(&a.denied_sd);
    let denied_slot = c.word(a.denied_slot);
    let denied_tag = a.denied_tag.map(|x| c.word(x));
    let mode_bits = bits(c, ["mode.bit", "mode.sum"], &mode, 0, 2);
    chk(c, "mode.range", |c| c.enforce(mode_bits[0].f(), mode_bits[1].f(), &Fv::default()));
    let audit = mode_bits[1].clone();
    bits(c, ["slot.bit", "slot.sum"], &denied_slot, 0, 8);

    for (j, l) in w.links.iter().enumerate() {
        let real = bit(c, "link.bit", l.real);
        let (r, sk, tk, leaf) = (c.digest(&l.r), c.digest(&l.sk), c.digest(&l.tk), c.digest(&l.leaf));
        let ak = h_in(c, Dom::Ak, &[&sk, &tk]);
        let with_note = h_in(c, Dom::Link, &[&ak, &r, &leaf]);
        let without = h_in(c, Dom::NoLink, &[&r]);
        let link = seld(c, &real, &without, &with_note);
        chk(c, "device.link", |c| c.eqd(&link, &links[j]));
        if j < SLOTS {
            // R4: in audit mode a spend carries the right tag.
            let slot = c.ck(j as u64);
            let t = tag_in(c, &tk, &sd, &slot, &leaf);
            let gate = c.mulk(&real, &audit);
            chk(c, "R4.tag", |c| eq_if(c, &gate, &t, &tags[j]));
        } else {
            // R6: the denied tag is wrong, shown by an inverse of the difference.
            let t = tag_in(c, &tk, &denied_sd, &denied_slot, &leaf);
            let diff = Fv::pack(&[t[0].xor(&denied_tag[0]), t[1].xor(&denied_tag[1]), Kv::default()]);
            let inverse = c.elem(diff.v.inv().mulk(l.real));
            chk(c, "R6.tag", |c| c.enforce(&diff, &inverse, real.f()));
        }
    }
    let digest = h_in(c, Dom::Aux, &[&links.concat(), &[mode], &sd, &tags.concat(), &denied_sd, &[denied_slot], &denied_tag]);
    chk(c, "public", |c| c.publish_or_preimage(public, &digest, [0; 12], &[0; 4]));
}
