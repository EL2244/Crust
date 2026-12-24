//! What the coordinator keeps on disk: the hellos and items that it received, and the list that it must keep, with
//! its certificate, commits and forwards.
use super::*;
use crate::bytes::{Code, Reader};
use crate::keygen::disk::read_flag;
use crate::oracle::{RULES, view};

/// The digest that ends a disk. It reads the coordinator's key, so no other coordinator takes this disk by a slip.
fn disk_digest(key: &[u8], body: &[u8]) -> View {
    view(b"coordinator-disk", &Code::new().string(key).fixed(body).bytes)
}

impl Coordinator {
    /// The bytes that the caller writes after each call of [Coordinator::requests] and before the requests leave, so
    /// that a certificate is on disk before it is shown. They hold no secret.
    pub fn disk(&self) -> Vec<u8> {
        let mut out = RULES.to_le_bytes().to_vec();
        out.extend_from_slice(&self.pi);
        for j in 0..PARTIES {
            out.push(self.dealt.hellos[j].is_some() as u8);
            if let Some(h) = &self.dealt.hellos[j] {
                h.put(&mut out);
            }
        }
        let kept = self.chosen.bound || self.chosen.certificate.is_some();
        out.push(kept as u8);
        if kept {
            seeds::put_list(&self.chosen.list, &mut out);
            wire::put_certificate(&self.chosen.certificate, &mut out);
            wire::put_sigs(&first_signatures(&self.chosen.commits, PARTIES), &mut out);
            for j in 0..PARTIES {
                out.push(self.chosen.forwards[j].len() as u8);
                for k in 0..self.chosen.forwards[j].len() {
                    self.chosen.forwards[j][k].put(&mut out);
                }
            }
        }
        for i in 0..PARTIES {
            for j in 0..PARTIES {
                out.push(self.dealt.items[i][j].len() as u8);
                for k in 0..self.dealt.items[i][j].len() {
                    self.dealt.items[i][j][k].0.put(&mut out);
                    self.dealt.items[i][j][k].1.put(&mut out);
                }
            }
        }
        let digest = disk_digest(&self.key, &out);
        out.extend_from_slice(&digest);
        out
    }

    /// The coordinator after a restart, from its last write, with fresh bytes as for [Coordinator::new]. It keeps the
    /// list of its certificate, and asks for marks, commits and hellos as one that takes over does. Abort::Key as there, or if
    /// the disk is damaged, or of another purpose or coordinator. On a refused disk the callers name another
    /// coordinator, since this one may have signed a certificate.
    pub fn restart(
        purpose: &Purpose,
        key: &[u8],
        secret: &[u8],
        fresh: &Key,
        earlier: &[Vec<u8>],
        disk: &[u8],
    ) -> Result<Coordinator, Abort> {
        let mut c = Coordinator::take_over(purpose, key, secret, fresh, earlier)?;
        if disk.len() < 4 + 64 + 64 {
            return Err(Abort::Key);
        }
        let end = disk.len() - 64;
        if disk_digest(key, &disk[..end]) != disk[end..]
            || disk[..4] != RULES.to_le_bytes()
            || disk[4..68] != c.pi
        {
            return Err(Abort::Key);
        }
        match c.load(&disk[68..end]) {
            Ok(true) => {
                // A party may have drawn anew since its hello was stored.
                c.dealt.hello_due = [true; 4];
                Ok(c)
            }
            _ => Err(Abort::Key),
        }
    }

    /// Takes the stored values as they were taken when they came; false if one fails its test.
    fn load(&mut self, bytes: &[u8]) -> Result<bool, Abort> {
        let mut r = Reader::new(bytes);
        let mut ok = self.load_hellos(&mut r)?;
        if read_flag(&mut r)? {
            ok = self.load_list(&mut r)? && ok;
        }
        let ok = self.load_dealers(&mut r, ok)?;
        Ok(ok && r.done())
    }

    /// Takes the stored hellos.
    fn load_hellos(&mut self, r: &mut Reader) -> Result<bool, Abort> {
        let mut ok = true;
        for j in 0..PARTIES {
            ok = self.load_hello(j, r)? && ok;
        }
        Ok(ok)
    }

    /// Reads a flag, and takes party j's hello if the flag is 1.
    fn load_hello(&mut self, j: usize, r: &mut Reader) -> Result<bool, Abort> {
        if read_flag(r)? { Ok(self.take_hello(j, Hello::read(r)?)) } else { Ok(true) }
    }

    /// Takes the stored items of all dealers while all tests have passed.
    fn load_dealers(&mut self, r: &mut Reader, mut ok: bool) -> Result<bool, Abort> {
        for i in 0..PARTIES {
            ok = self.load_dealer(i, r, ok)?;
        }
        Ok(ok)
    }

    /// Takes those of dealer i.
    fn load_dealer(&mut self, i: usize, r: &mut Reader, mut ok: bool) -> Result<bool, Abort> {
        for j in 0..PARTIES {
            ok = self.load_items(i, j, r, ok)?;
        }
        Ok(ok)
    }

    /// Takes those of dealer i for party j.
    fn load_items(&mut self, i: usize, j: usize, r: &mut Reader, mut ok: bool) -> Result<bool, Abort> {
        for _ in 0..r.byte()? {
            ok = self.load_item(i, j, wire::read_deal(r)?, ok);
        }
        Ok(ok)
    }

    /// Takes one item if it passes its tests, and all before it did.
    fn load_item(&mut self, i: usize, j: usize, deal: (Header, Item), ok: bool) -> bool {
        let (header, item) = deal;
        let fits = header.valid(&self.ids, &self.pi) && self.item_fits(&header, &item);
        let ok = ok && header.from == i && item.to == j && fits;
        if ok {
            self.keep_item(&header, &item);
        }
        ok
    }

    /// Takes the stored list, which needs its certificate or Q commits, and the forwards on it.
    fn load_list(&mut self, r: &mut Reader) -> Result<bool, Abort> {
        let list = seeds::read_list(r)?;
        let certificate = wire::read_certificate(r)?;
        let stored = wire::read_sigs(r)?;
        let commits = self.shown_signatures(&list, &stored, b"commit");
        let ok = signers(&commits) == stored.len() && self.stands_on(&list, &certificate, &commits);
        if let Some(c) = &certificate {
            let accepts = self.shown_signatures(&list, &c.accepts, b"accept");
            self.set_list(list);
            self.note_signers(&accepts);
        } else {
            self.set_list(list);
        }
        self.note_signers(&commits);
        self.chosen.bound = signers(&commits) >= COMMITS;
        self.chosen.commits = commits;
        self.chosen.certificate = certificate;
        self.chosen.shown = true;
        self.load_forwards(r, ok)
    }

    /// Whether a stored list has a certificate that holds or, with none, Q commits.
    fn stands_on(&self, list: &Listed, certificate: &Option<Box<Certificate>>, commits: &Signed) -> bool {
        match certificate {
            Some(c) => self.certified(list, c),
            None => signers(commits) >= COMMITS,
        }
    }

    /// Takes the stored forwards to all parties.
    fn load_forwards(&mut self, r: &mut Reader, mut ok: bool) -> Result<bool, Abort> {
        for j in 0..PARTIES {
            ok = self.load_forwards_to(j, r, ok)?;
        }
        Ok(ok)
    }

    /// Takes those to party j.
    fn load_forwards_to(&mut self, j: usize, r: &mut Reader, mut ok: bool) -> Result<bool, Abort> {
        for _ in 0..r.byte()? {
            let f = Forward::read(r)?;
            ok = self.take_forward(f.from, j, f) && ok;
        }
        Ok(ok)
    }
}
