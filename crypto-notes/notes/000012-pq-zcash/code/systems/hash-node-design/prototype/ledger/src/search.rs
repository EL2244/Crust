//! A random search over forks of a chain with short epochs (Section C.2). Wallets keep their caches, versions and block proofs across the forks, and try to spend again what they have spent.
use crate::{body::X, chain::*, pool::Version, prove::*, wallet::*, world::*, *};
use circuits::wallet::{flows::Held, open::Item};
use delivery::Dk;
use std::collections::{HashMap, HashSet};

/// What the search found: a double spend, a spend of a note that the chain never made, a state that differs from the replay, or wallets that do not add up.
pub fn run<K: Dk>(w: &mut World<K>, steps: usize) -> Res<[usize; 4]> { for _ in 0..3 { w.user(1); } w.filler = 2;
    let (mut seen, mut spends, mut versions, mut blocks, mut ready) = (Vec::<Owned>::new(), HashMap::<Dg, Vec<(Dg, u64)>>::new(), Vec::<Version>::new(), Vec::<Block>::new(), Vec::<Held>::new()); let (mut n, mut high) = ([0; 4], 0);
    let pick = |w: &mut World<K>, k: usize| w.rng.below(k as u64) as usize;
    for _ in 0..steps { match w.rng.below(16) {
        0 | 1 => { let u = pick(w, 3); let v = 2000 + w.rng.below(2000); w.mint(&[(u, 0, v)]); }
        2 => { let k = 1 + w.rng.below(12); w.idle(k); }
        3 => { high = w.c.blocks.len().max(high); let k = (1 + pick(w, w.c.rules.fin as usize)).min(w.c.blocks.len() - high.saturating_sub(w.c.rules.fin as usize)); // no deeper than fin below the greatest tip
            let before = w.c.closed.len(); blocks.extend(w.undo(k).into_iter().filter(|b| !b.txs.is_empty())); n[2] += 1; n[3] += before - w.c.closed.len(); }
        4 => if !blocks.is_empty() { let i = pick(w, blocks.len()); let mut b = blocks[i].clone(); b.mints.clear(); n[1] += w.apply(b).is_ok() as usize; }
        5 | 6 => if !versions.is_empty() { let i = versions.len() - 1 - pick(w, versions.len().min(6)); let v = versions[i].clone(); let h = w.c.rules.anchors(w.c.next())[pick(w, 2)];
            if v.h <= w.c.tip() { if let Ok(b) = w.force(&[v], h) { n[1] += w.apply(b).is_ok() as usize; } } }
        7 => { let u = pick(w, 3); let _ = w.session(u); }
        op => { // spend any note ever seen, at any expiry near the tip
            for u in &w.users { for x in &u.w.notes { if !seen.iter().any(|y| y.lambda == x.lambda) { seen.push(x.clone()); } } } if seen.is_empty() { continue; }
            let i = seen.len() - 1 - pick(w, if op < 12 { seen.len().min(5) } else { seen.len() }); let note = seen[i].clone(); let u = (0..3).find(|u| note.opening(&w.users[*u].w.accts[0].keys.fvk).pk() == note.note.pk).unwrap();
            let (z, to) = (w.rng.dg(), pick(w, 3)); let Ok(p) = w.users[u].w.build(&w.c, &[0], Some(vec![note.clone()]), &[w.payee(to, note.note.v / 2)], X::default(), vec![], 1, &z) else { continue };
            let mut a = Approved::default(); if w.approve(&p, 0, u, &[u], &mut a).is_err() { continue; } let (h, step) = (p.h, w.c.rules.step); let x = (w.c.rules.default_x(h) + step).saturating_sub(step * w.rng.below(5)) | (step - 1);
            let o = p.opened(); if let Ok(Some(r)) = w.ready(u, &o.items) { ready.push(r); } let from = if ready.is_empty() || op == 8 { None } else { let i = ready.len() - 1 - pick(w, ready.len().min(3)); Some(ready[i].clone()) };
            let (tx, view) = (p.version(&w.cf.p, x, 0, &[]), View::new(&w.c, h, 0)); let Some(held) = w.pv.pay(&o, &a.masks, from.as_ref(), &view.draw(&tx)) else { continue };
            spends.insert(tx.txid(), o.items.iter().filter_map(|i| if let Item::Spend(s) = i { Some((s.note.cm(), s.note.e0)) } else { None }).collect()); let v = release(tx, h, &held); versions.push(v.clone());
            if op % 2 == 0 { if let Ok(b) = w.force(&[v], h) { n[0] += w.apply(b).is_ok() as usize; } } } }
        let (mut made, mut used) = (HashSet::new(), HashSet::new());
        for b in &w.c.blocks { for t in &b.txs { for s in &spends[&t.txid()] { if !made.contains(s) { return Err("never made"); } if !used.insert(*s) { return Err("double spend"); } }
                let e = w.cf.p.epoch(t.mt.x as u64); made.extend(t.mt.pairs.iter().map(|q| (q[0], e))); made.insert((t.mt.cm_f, e)); }
            made.extend(b.mints.iter().enumerate().map(|(i, m)| (notes::Note::mint(b.header.height, i as u64, m.v, &m.pk).cm(), w.cf.p.epoch(b.header.height)))); }
        if !w.balanced() { return Err("unbalanced"); } }
    let mut c = Chain::new(w.c.rules.clone()); for b in &w.c.blocks { c.apply(w.reg, b).map_err(|_| "replay refused")?; } if c.state() != w.c.state() { return Err("replay differs"); } Ok(n) }
