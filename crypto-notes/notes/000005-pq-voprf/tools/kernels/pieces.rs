// pieces N DIR < export: cuts an export into DIR/0.ndjson .. DIR/(N-1).ndjson, which kernels can check side by side.
// Each declaration belongs to one piece, by its place in the file.
// A piece holds its declarations and all that they use, except that a theorem x is an axiom with its statement; the piece to
// which x belongs also has it with its proof, named x._checked. The theorems d._proof_* of the
// definitions d in UNFOLDED keep their proofs in every piece.
// Every declaration may use only earlier ones, so the pieces together check what the export says. Only the numbers of terms change.
use std::{collections::HashMap, io::*};

const NONE: u32 = u32::MAX;
/// Proofs inside these definitions, which kernels must unfold.
const UNFOLDED: [&str; 1] = ["Rat.instEncodable"];
const TERMS: [&[u8]; 7] = [b"fn", b"arg", b"type", b"body", b"value", b"struct", b"rhs"];

/// The fields "key":number of a line: key, number, and where the number starts and ends.
fn fields(l: &[u8]) -> Vec<(&[u8], u32, usize, usize)> {
    let (mut out, mut i) = (vec![], 0);
    while i < l.len() {
        if l[i] != b'"' { i += 1; continue }
        let j = i + 1 + l[i + 1..].iter().position(|c| *c == b'"').unwrap();
        let key = &l[i + 1..j];
        if l[j + 1] == b':' && (key == b"strVal" || key == b"natVal") { out.push((key, 0, 0, 0)); break }
        let e = j + 2 + l[(j + 2).min(l.len())..].iter().take_while(|c| c.is_ascii_digit()).count();
        if l[j + 1] == b':' && e > j + 2 { out.push((key, std::str::from_utf8(&l[j + 2..e]).unwrap().parse().unwrap(), j + 2, e)) }
        i = j + 1;
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args[1].parse().unwrap();
    let mut text = vec![];
    stdin().read_to_end(&mut text).unwrap();
    let lines: Vec<&[u8]> = text.split_inclusive(|c| *c == b'\n').collect();
    let starts = |l: &[u8], ps: &[&str]| ps.iter().any(|p| l.starts_with(p.as_bytes()));
    let plain = |l: &[u8]| starts(l, &["{\"meta\":", "{\"in\":", "{\"il\":"]);
    let thm = |l: &[u8]| starts(l, &["{\"thm\":"]);
    let decl = |l: &[u8]| thm(l) || starts(l, &["{\"def\":", "{\"inductive\":", "{\"opaque\":", "{\"axiom\":", "{\"quot\":"]);
    // The line of each term, the text of each name, and the line that declares it.
    let (mut term, mut names, mut home) = (vec![], vec![String::new()], vec![NONE]);
    for (i, l) in lines.iter().enumerate() {
        if starts(l, &["{\"in\":"]) {
            let s = std::str::from_utf8(l).unwrap().trim_end();
            let num = |k: &str| s[s.find(k).unwrap() + k.len()..].split([',', '}']).next().unwrap();
            let last = if s.contains(",\"num\":{\"i\":") && !s.contains("\"str\":") { num("\"i\":") } else { &s[s.find(",\"str\":\"").unwrap() + 8..s.len() - 3] };
            let pre = &names[num("\"pre\":").parse::<usize>().unwrap()];
            assert_eq!(num("\"in\":"), names.len().to_string());
            names.push(if pre.is_empty() { last.into() } else { format!("{pre}.{last}") });
            home.push(NONE);
        } else if decl(l) {
            for (k, v, ..) in fields(l) { if k == b"name" { assert!(home[v as usize] == NONE, "declared twice: {}", names[v as usize]); home[v as usize] = i as u32 } }
        } else if !plain(l) {
            assert!(fields(l).iter().any(|f| f.0 == b"ie" && f.1 as usize == term.len()) && !l.windows(7).take(30).any(|w| w == b"\"mdata\""));
            term.push(i as u32);
        }
    }
    let known: HashMap<&str, u32> = names.iter().zip(&home).filter(|x| *x.1 != NONE).map(|(s, h)| (&s[..], *h)).collect();
    // The lines that a line refers to. A literal stands for a term over these constants.
    let uses = |i: u32, value: bool| -> Vec<u32> {
        let l = lines[i as usize];
        let constant = starts(l, &["{\"const\":"]);
        fields(l).iter().flat_map(|&(k, v, ..)| match k {
            b"natVal" => vec![known["Nat"]],
            b"strVal" => vec![known["String.ofList"], known["Char.ofNat"]],
            b"typeName" => vec![home[v as usize]],
            b"name" if constant => vec![home[v as usize]],
            b"value" if !value => vec![],
            _ if TERMS.contains(&k) => vec![term[v as usize]],
            _ => vec![],
        }).collect()
    };
    // The last declaration that each line reaches; only an inductive type may reach itself.
    let mut reach = vec![0u32; lines.len()];
    for (i, l) in lines.iter().enumerate().filter(|x| !plain(x.1)) {
        let r = uses(i as u32, true).iter().map(|&u| if u == NONE || decl(lines[u as usize]) { u } else { assert!(u < i as u32); reach[u as usize] }).max().unwrap_or(0);
        reach[i] = r;
        assert!(!decl(l) || r < i as u32 + starts(l, &["{\"inductive\":"]) as u32, "used before it is declared, line {}", i + 1);
    }
    drop(reach);
    // The lines of theorems x._proof_*, with whether x is outside UNFOLDED. Long computations are among these, so they are spread out.
    let aux: HashMap<u32, bool> = known.iter().filter_map(|(s, h)| Some((*h, !UNFOLDED.contains(&s.rsplit_once("._proof_")?.0)))).collect();
    let place = |i: u32| (lines[i as usize].as_ptr() as usize - text.as_ptr() as usize) * n / text.len();
    let owner = |i: u32| (place(i) + if aux.get(&i) == Some(&true) && thm(lines[i as usize]) { i as usize % 8 } else { 0 }) % n;
    let decls: Vec<(u32, usize)> = (0..lines.len() as u32).filter(|&i| decl(lines[i as usize])).map(|i| (i, owner(i))).collect();
    let mut thms: Vec<(u32, u32)> = home.iter().enumerate().filter(|x| *x.1 != NONE && thm(lines[*x.1 as usize])).map(|(x, &i)| (i, x as u32)).collect();
    thms.sort();
    let piece = |k: usize| {
        let mine = |i: u32| !thm(lines[i as usize]) || owner(i) == k || aux.get(&i) == Some(&false);
        let (mut keep, mut new, mut count) = (vec![false; lines.len()], vec![NONE; term.len()], 0);
        let mut todo: Vec<u32> = decls.iter().filter(|d| d.1 == k || starts(lines[d.0 as usize], &["{\"quot\":"])).map(|d| d.0).collect();
        while let Some(i) = todo.pop() {
            if !std::mem::replace(&mut keep[i as usize], true) { todo.extend(uses(i, mine(i))) }
        }
        let mut o = BufWriter::with_capacity(1 << 22, std::fs::File::create(format!("{}/{k}.ndjson", args[2])).unwrap());
        for l in lines.iter().filter(|l| plain(l)) { o.write_all(l).unwrap() }
        for (j, x) in thms.iter().enumerate() { writeln!(o, "{{\"in\":{},\"str\":{{\"pre\":{},\"str\":\"_checked\"}}}}", names.len() + j, x.1).unwrap() }
        for (i, l) in lines.iter().enumerate().filter(|x| keep[x.0]) {
            let f = fields(l);
            if thm(l) && !(mine(i as u32) && aux.get(&(i as u32)) == Some(&false)) {
                let s = std::str::from_utf8(l).unwrap();
                let levels = &s[s.find("\"levelParams\":").unwrap()..s.find("\"name\":").unwrap()];
                let get = |k: &[u8]| f.iter().find(|x| x.0 == k).unwrap().1 as usize;
                writeln!(o, "{{\"axiom\":{{\"isUnsafe\":false,{levels}\"name\":{},\"type\":{}}}}}", get(b"name"), new[get(b"type")]).unwrap();
                let x = names.len() + thms.binary_search(&(i as u32, get(b"name") as u32)).unwrap();
                if mine(i as u32) { writeln!(o, "{{\"thm\":{{\"all\":[{x}],{levels}\"name\":{x},\"type\":{},\"value\":{}}}}}", new[get(b"type")], new[get(b"value")]).unwrap() }
                continue;
            }
            let mut at = 0;
            for (key, v, a, b) in f {
                if key == b"ie" { new[v as usize] = count; count += 1 } else if !TERMS.contains(&key) { continue }
                o.write_all(&l[at..a]).unwrap();
                write!(o, "{}", new[v as usize]).unwrap();
                at = b;
            }
            o.write_all(&l[at..]).unwrap();
        }
        o.flush().unwrap();
    };
    std::thread::scope(|s| for t in 0..4 { s.spawn(move || (t..n).step_by(4).for_each(piece)); });
    println!("{} declarations in {n} pieces", decls.len());
}
