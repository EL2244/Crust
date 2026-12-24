//! The steps of key generation as single requests, which anyone may send, and the way from what they show to the key.
use crate::algebra::{forges, polys};
use crate::committee::{Answer, Committee, reply, step};
use mldsa::ring::{add, mul, sub};
use nunatak_stateless::Abort;
use nunatak_stateless::bytes::Code;
use nunatak_stateless::engine::{self, Proof, Window, interpolate, open_window};
use nunatak_stateless::ext;
use nunatak_stateless::keygen::key::{self, VALUES};
use nunatak_stateless::keygen::seeds::{self, Certificate, Dealing, Header, Hello, Item, Listed};
use nunatak_stateless::keygen::wire::{Delivery, Given, Reply, Request, Signatures, Tags};
use nunatak_stateless::keygen::{Published, ending};
use nunatak_stateless::oracle::{Key, View, prf};

/// The step at which a party did not go on, and its answer.
pub type Refused = String;
/// Items for one party, each with its header.
pub type Deals = Vec<(Header, Item)>;
/// A vector of a party, with its place and its MACs for the others.
pub type Tagged = (usize, Vec<u32>, Tags);

/// Names a reply of another kind than the step gives.
pub fn refused(step: &str, place: usize, answer: Result<Reply, Abort>) -> Refused {
    let text = match answer {
        Ok(reply) => format!("{reply:?}").chars().take_while(|c| c.is_alphabetic()).collect(),
        Err(reason) => format!("{reason:?}"),
    };
    format!("party {place} answers {step} with {text}")
}

/// The hellos and dealings of the four places.
pub struct PartA {
    /// The hellos.
    pub hellos: Vec<Hello>,
    /// The dealings to all of them.
    pub dealings: Vec<Dealing>,
}

/// The hello of a process.
pub fn hello(c: &mut Committee, process: usize) -> Hello {
    match c.ask(process, &Request::Start) {
        Ok(Reply::Hello(h)) => h,
        other => panic!("{}", refused("Start", process, other)),
    }
}

/// The dealing of a process to some hellos.
pub fn deal(c: &mut Committee, process: usize, hellos: &[Hello]) -> Dealing {
    match c.ask(process, &Request::Hellos(hellos.to_vec())) {
        Ok(Reply::Deal(d)) => d,
        other => panic!("{}", refused("Hellos", process, other)),
    }
}

impl PartA {
    /// Steps 1 and 2 with the processes on the links.
    pub fn of(c: &mut Committee) -> PartA {
        let links = c.links;
        let hellos = links.map(|p| hello(c, p)).to_vec();
        let dealings = links.map(|p| deal(c, p, &hellos)).to_vec();
        PartA { hellos, dealings }
    }

    /// The list of these dealers.
    pub fn list(&self, dealers: &[usize]) -> Listed {
        dealers.iter().map(|&i| self.dealings[i].header.clone()).collect()
    }

    /// The item of dealer i for place j.
    pub fn item(&self, i: usize, j: usize) -> (Header, Item) {
        let d = &self.dealings[i];
        (d.header.clone(), d.items[d.item_for(j).expect("an item")].clone())
    }

    /// All items for place j.
    pub fn items(&self, j: usize) -> Deals {
        (0..4).filter(|&i| i != j).map(|i| self.item(i, j)).collect()
    }
}

/// What the network reads: each request of a coordinator with its place and the reply.
#[derive(Default)]
pub struct Wire(pub Vec<(usize, Request, Option<Reply>)>);

impl Wire {
    /// Carries a request and its answer, and keeps both.
    pub fn carry(&mut self, c: &mut Committee, place: usize, request: &[u8]) -> Answer {
        let answer = c.carry(place, request);
        self.0.push((place, step(request), reply(&answer)));
        answer
    }

    /// The last list that was shown.
    pub fn list(&self) -> Listed {
        let shown = |x: &(usize, Request, Option<Reply>)| match &x.1 {
            Request::List { list, .. } => Some(list.clone()),
            _ => None,
        };
        self.0.iter().rev().find_map(shown).expect("a list")
    }

    /// The accepts of a list.
    pub fn accepts(&self, of: &Listed) -> Signatures {
        let accept = |x: &(usize, Request, Option<Reply>)| match x {
            (j, Request::List { list, .. }, Some(Reply::Accept { sig, .. })) if list == of => {
                Some((*j, sig.clone()))
            }
            _ => None,
        };
        let mut all: Signatures = self.0.iter().filter_map(accept).collect();
        all.sort();
        all.dedup();
        all
    }
}

/// kd_0 of a list.
pub fn kd0(c: &Committee, list: &Listed) -> View {
    seeds::first_digest(&c.pi, &seeds::list_digest(&c.pi, list))
}

/// One window of all products of a round.
pub fn window(c: &Committee, segment: usize, who: [usize; 3]) -> Window {
    Window { segment, lo: 0, hi: VALUES, parties: who.map(|p| c.place(p)) }
}

/// The request of steps 3, 4 and the first round of step 7.
pub fn listing(list: &Listed, deals: Deals, windows: Vec<Window>) -> Request {
    Request::List { list: list.clone(), deals, forwards: Vec::new(), windows }
}

/// A signature with its signer, and the points of one window.
pub type Signed = ((usize, Vec<u8>), Vec<u32>);

/// The accept of a process, with its points for one window that holds it.
pub fn accept(
    c: &mut Committee,
    process: usize,
    list: &Listed,
    deals: Deals,
    w: Window,
) -> Result<Signed, Refused> {
    match c.ask(process, &listing(list, deals, vec![w])) {
        Ok(Reply::Accept { sig, mut points }) => {
            Ok(((c.place(process), sig), points.pop().unwrap_or_default()))
        }
        other => Err(refused("List", c.place(process), other)),
    }
}

/// The accepts of three processes, with all their items, and o1.
pub fn squares(
    c: &mut Committee,
    a: &PartA,
    list: &Listed,
    who: [usize; 3],
) -> Result<(Signatures, Vec<u32>), Refused> {
    let (w, mut accepts, mut points) = (window(c, 0, who), Vec::new(), Vec::new());
    for process in who {
        let (sig, p) = accept(c, process, list, a.items(c.place(process)), w)?;
        accepts.push(sig);
        points.push(p);
    }
    Ok((accepts, open_window(&w, &[&points[0], &points[1], &points[2]])))
}

/// Step 8 and the second round of step 7: the commits that come, and o2.
pub fn cubes(
    c: &mut Committee,
    certificate: &Option<Box<Certificate>>,
    o1: &[u32],
    who: [usize; 3],
) -> Result<(Signatures, Vec<u32>), Refused> {
    let (w, mut commits, mut points) = (window(c, 1, who), Vec::new(), Vec::new());
    for process in who {
        let r = Request::Commit { certificate: certificate.clone(), opened: o1.to_vec(), windows: vec![w] };
        match c.ask(process, &r) {
            Ok(Reply::Commit { sig, points: mut p }) => {
                commits.extend(sig.map(|s| (c.place(process), s)));
                points.push(p.remove(0));
            }
            other => return Err(refused("Commit", c.place(process), other)),
        }
    }
    Ok((commits, open_window(&w, &[&points[0], &points[1], &points[2]])))
}

/// A proof with its prover and its MACs.
pub type Proved = (usize, Proof, Tags);

/// The first round of the check among three processes, in the order of their places.
pub fn proofs(c: &mut Committee, o2: &[u32], who: [usize; 3]) -> Result<Vec<Proved>, Refused> {
    let request = Request::Prove { opened: o2.to_vec(), windows: vec![window(c, 0, who), window(c, 1, who)] };
    each(c, &who, |c, process| match c.ask(process, &request) {
        Ok(Reply::Proof { proof, tags }) => Ok((c.place(process), proof, tags)),
        other => Err(refused("Prove", c.place(process), other)),
    })
}

/// The request for the ends of place j.
pub fn ends_of(j: usize, proofs: &[Proved]) -> Request {
    Request::Ends {
        proofs: proofs.iter().map(|(h, proof, tags)| (*h, proof.clone(), tags[j], None)).collect(),
    }
}

/// The second round of the check: the ends of each process. A party tests proofs and ends in step 9.
pub fn ends(c: &mut Committee, proofs: &[Proved], who: [usize; 3]) -> Result<Vec<Tagged>, Refused> {
    each(c, &who, |c, process| match c.ask(process, &ends_of(c.place(process), proofs)) {
        Ok(Reply::Ends { ends, tags }) => Ok((c.place(process), ends, tags)),
        other => Err(refused("Ends", c.place(process), other)),
    })
}

/// Both rounds of the check.
pub fn check(c: &mut Committee, o2: &[u32], who: [usize; 3]) -> Result<Vec<Tagged>, Refused> {
    let proved = proofs(c, o2, who)?;
    ends(c, &proved, who)
}

/// A vector in reply to a request.
pub fn vector(c: &mut Committee, process: usize, step: &str, request: &Request) -> Result<Tagged, Refused> {
    match c.ask(process, request) {
        Ok(Reply::Vector { values, tags }) => Ok((c.place(process), values, tags)),
        other => Err(refused(step, c.place(process), other)),
    }
}

/// The request of step 9 for place j.
pub fn step_nine(j: usize, commits: &Signatures, ends: &[Tagged]) -> Request {
    let ends = ends.iter().filter(|e| e.0 != j).map(|e| (e.0, e.1.clone(), e.2[j])).collect();
    Request::Cubes { commits: commits.clone(), ends }
}

/// Step 9 at one process: its points of the cubes and of v.
pub fn open_cubes(
    c: &mut Committee,
    process: usize,
    commits: &Signatures,
    ends: &[Tagged],
) -> Result<Tagged, Refused> {
    let request = step_nine(c.place(process), commits, ends);
    vector(c, process, "Cubes", &request)
}

/// What a robust opening shows place j: the vector of another party, and all MACs for j.
pub fn shown(j: usize, vectors: &[Tagged]) -> ((usize, Vec<u32>), Tags) {
    let mut tags = [[0; 32]; 4];
    vectors.iter().for_each(|v| tags[v.0] = v.2[j]);
    let other = vectors.iter().find(|v| v.0 != j).expect("a vector of another party");
    ((other.0, other.1.clone()), tags)
}

/// Step 10 at one process: its point of t.
pub fn open_t(c: &mut Committee, process: usize, cubes: &[Tagged]) -> Result<Tagged, Refused> {
    let (other, tags) = shown(c.place(process), cubes);
    vector(c, process, "Key", &Request::Key { vector: other, tags })
}

/// The values at 0 of the line through the first two vectors.
pub fn at_zero(vectors: &[Tagged]) -> Vec<u32> {
    interpolate(&[vectors[0].0, vectors[1].0], &[&vectors[0].1, &vectors[1].1], 0)
}

/// One step at each of some processes.
pub fn each<T>(
    c: &mut Committee,
    who: &[usize],
    mut step: impl FnMut(&mut Committee, usize) -> Result<T, Refused>,
) -> Result<Vec<T>, Refused> {
    who.iter().map(|&process| step(c, process)).collect()
}

/// What a run shows up to the opening of the cubes.
pub struct Opened {
    /// The list.
    pub list: Listed,
    /// o1 and o2.
    pub replies: [Vec<u32>; 2],
    /// The commits.
    pub commits: Signatures,
    /// The ends of the check.
    pub ends: Vec<Tagged>,
    /// The vectors of step 9.
    pub cubes: Vec<Tagged>,
}

/// Steps 3 to 9 on a list among three processes, with true replies and a certificate of the coordinator that lies.
pub fn to_cubes(c: &mut Committee, a: &PartA, list: &Listed, who: [usize; 3]) -> Result<Opened, Refused> {
    let (accepts, o1) = squares(c, a, list, who)?;
    let (commits, o2) = cubes(c, &c.certify(list, &accepts), &o1, who)?;
    let ends = check(c, &o2, who)?;
    let cubes = each(c, &who, |c, p| open_cubes(c, p, &commits, &ends))?;
    Ok(Opened { list: list.clone(), replies: [o1, o2], commits, ends, cubes })
}

/// What the end of a run shows.
pub struct Ended {
    /// The list.
    pub list: Listed,
    /// o1, o2, the cubes with v, and t.
    pub replies: Vec<Vec<u32>>,
    /// The commits.
    pub commits: Signatures,
    /// The final signatures that came.
    pub finals: Signatures,
    /// The key tags that came with them.
    pub given: Vec<Given>,
}

/// Step 10 among these processes. Each is asked for its final signature, and may refuse it.
pub fn to_end(c: &mut Committee, o: &Opened, who: &[usize]) -> Result<Ended, Refused> {
    to_finals(c, o, who, who)
}

/// Step 10 among these processes, of which the signers alone are asked for their final signatures.
pub fn to_finals(c: &mut Committee, o: &Opened, who: &[usize], signers: &[usize]) -> Result<Ended, Refused> {
    let t = each(c, who, |c, p| open_t(c, p, &o.cubes))?;
    let replies = vec![o.replies[0].clone(), o.replies[1].clone(), at_zero(&o.cubes), at_zero(&t)];
    let (list, commits) = (o.list.clone(), o.commits.clone());
    let mut end = Ended { list, replies, commits, finals: Vec::new(), given: Vec::new() };
    for &process in signers {
        let (vector, tags) = shown(c.place(process), &t);
        if let Ok(Reply::Final { sig, given }) = c.ask(process, &Request::Final { vector, tags }) {
            end.finals.push((c.place(process), sig));
            end.given.extend(given);
        }
    }
    Ok(end)
}

/// A whole run on a list among three processes. Each giver is asked for its sets of key tags, and all are delivered.
pub fn run(c: &mut Committee, a: &PartA, list: &Listed, who: [usize; 3]) -> Result<Ended, Refused> {
    let opened = to_cubes(c, a, list, who)?;
    let mut end = to_end(c, &opened, &who)?;
    for [g, to, about] in
        [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]].map(|x| x.map(|k| who[k]))
    {
        let request = Request::Tags { to: c.place(to), about: c.place(about) };
        if let Ok(Reply::Given(set)) = c.ask(g, &request) {
            end.given.retain(|x| (x.from, x.to, x.about) != (set.from, set.to, set.about));
            end.given.push(set);
        }
    }
    for process in who {
        let _ = end.deliver(c, process);
    }
    Ok(end)
}

impl Ended {
    /// The key as a reader outside the committee sees it.
    pub fn published(&self, c: &Committee) -> Published {
        let (kd, _) =
            ending(&c.pi, &seeds::list_digest(&c.pi, &self.list), &self.replies).expect("four replies");
        let rho = key::rho_of(&self.replies[2][VALUES..]);
        Published { kd, rho, t: self.replies[3].clone(), finals: self.finals.clone() }
    }

    /// The public key, if 2 f + 1 final signatures show it.
    pub fn ready(&self, c: &Committee) -> Option<Vec<u8>> {
        self.published(c).ready(&c.purpose)
    }

    /// The last delivery to a process.
    pub fn deliver(&self, c: &mut Committee, process: usize) -> Result<(), Abort> {
        let given = self.given.iter().filter(|g| g.to == c.place(process)).cloned().collect();
        c.deliver(process, &Delivery { finals: self.finals.clone(), given, last: true }.encode()).1
    }

    /// The request that repairs a party onto this end.
    pub fn repair(&self, deals: Deals, forwards: Vec<seeds::Forward>) -> Request {
        let (list, replies) = (self.list.clone(), self.replies.clone());
        Request::Repair {
            list,
            deals,
            forwards,
            replies,
            finals: self.finals.clone(),
            commits: self.commits.clone(),
        }
    }
}

/// The body of a dealt item, for whoever holds the seed of the key that it names.
pub fn open_with(pi: &View, seed: &[u8; 64], (header, item): &(Header, Item)) -> Vec<u8> {
    let shared = ext::decapsulate(seed, &item.ct).expect("a ciphertext");
    let route = Code::new().fixed(pi).number(header.from as u32).number(item.to as u32).fixed(&item.key_hash);
    let mut pad = vec![0; item.masked.len()];
    let table = seeds::table_digest(pi, header.from, &header.table);
    prf(&shared, b"deal", &route.fixed(&table).bytes).squeeze(&mut pad);
    pad.iter().zip(&item.masked).map(|(x, y)| x ^ y).collect()
}

/// The contribution to a set in the body of an item from dealer i to place j.
pub fn contribution_in(body: &[u8], i: usize, j: usize, set: usize) -> Key {
    let at = (0..set).filter(|&l| l != i && l != j).count();
    body[32 * at..32 * at + 32].try_into().expect("32 bytes")
}

/// All four seeds of a list, from all contributions to it.
pub fn all_seeds(kd0: &View, list: &Listed, bytes: &seeds::Bytes) -> [Key; 4] {
    let mut all = seeds::set_seeds(kd0, list, 0, bytes);
    all[0] = seeds::set_seeds(kd0, list, 1, bytes)[0];
    all
}

/// The stream of a seed under a label of the first view.
pub fn stream(seed: &Key, kd0: &View, name: &[u8]) -> Vec<u32> {
    let mut out = vec![0; VALUES];
    engine::stream(seed, &key::label(&key::first_view(kd0, 0), name), &mut out);
    out
}

/// a + b.
pub fn plus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&x, &y)| add(x, y)).collect()
}

/// a - b.
pub fn less(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&x, &y)| sub(x, y)).collect()
}

/// s1 and s2 from the values a, if their cubes give a key.
pub fn key_of(a: &[u32]) -> Option<Vec<u32>> {
    let squares: Vec<u32> = a.iter().map(|&x| mul(x, x)).collect();
    let cubes: Vec<u32> = a.iter().zip(&squares).map(|(&x, &y)| mul(x, y)).collect();
    Some(key::key_from(&key::factors(&cubes).ok()?, a, &squares))
}

/// s1 and s2 from all four seeds.
pub fn key_of_seeds(kd0: &View, seeds: &[Key; 4]) -> Option<Vec<u32>> {
    key_of(&seeds.iter().fold(vec![0; VALUES], |a, seed| plus(&a, &stream(seed, kd0, b"trit"))))
}

/// The judge of a claimed key: whether its s1 signs the message that nobody approved, under a key that is ready.
pub fn forgery(ready: Option<Vec<u8>>, s: Option<Vec<u32>>) -> String {
    let pk = ready.expect("the committee ends on a key that is ready");
    format!("forgery {}", s.is_some_and(|s| forges(&pk, &polys(&s[..1280]))))
}

/// The outcome of a move, or the refusal that stopped it.
pub fn outcome(play: Result<String, Refused>) -> String {
    play.unwrap_or_else(|refusal| refusal)
}
