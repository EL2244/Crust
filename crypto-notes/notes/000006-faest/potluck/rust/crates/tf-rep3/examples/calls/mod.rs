//! Runs a program of calls on a backend and prints transcripts for `lean/Test/Replay` of one honest run and of runs with cheaters.
//!
//! The arguments are a file with the program, the number of attacks for each set of cheaters and, optionally, a word
//! that the description of each attack must contain. Each line of the program is
//! one call, or `include FILE`. Secret values and public values are numbered separately, in order of creation.

use std::path::Path;
use tf_core::{BitMatrix, Prg, bits};
use tf_mpc::{Abb, Field, Input, Product, Result, Shared};
use tf_net::adversary::{Attack, Run, draw, hex, simulate};
use tf_net::{Net, ensure};

/// The opened values and the private outputs, each padded to full blocks.
type Output = [Vec<u8>; 2];

fn field(degree: usize) -> Field {
    [Field::Gf2, Field::Gf4, Field::Gf16]
        .into_iter()
        .find(|field| field.degree() == degree)
        .expect("1, 2 or 4")
}

fn extend(output: &mut Vec<u8>, values: &[BitMatrix]) {
    values.iter().for_each(|value| output.extend(bits::bytes(value.words())));
    output.resize(output.len().next_multiple_of(16), 0);
}

/// `values` are the inputs and then the constants.
fn party(abb: &mut dyn Abb, program: &[(&str, Vec<usize>)], values: &[BitMatrix]) -> Result<Output> {
    let me = abb.net().me();
    let name = abb.net().name();
    ensure(abb.net().exchange(&name)?.iter().all(|theirs| *theirs == name), "names")?;

    let (mut secret, mut public): (Vec<Shared>, Vec<BitMatrix>) = Default::default();
    let (mut values, mut output) = (values.iter(), Output::default());
    for (call, n) in program {
        let product =
            |n: &[usize]| Product { field: field(n[0]), scalar: &secret[n[1]], vector: &secret[n[2]] };
        let created = match *call {
            "limit" | "committee" | "shift" => vec![],
            "input" => {
                let input = |(n, value): (&[usize], _)| Input {
                    owner: n[0],
                    shape: (n[1], n[2]),
                    value: (n[0] == me).then_some(value),
                };
                abb.input(&n.chunks(3).zip(values.by_ref()).map(input).collect::<Vec<_>>())?
            }
            "random" => vec![abb.random(n[0], n[1])?],
            "mask" => vec![abb.random(n[1], n[2])?],
            "mul" => abb.mul(&n.chunks(3).map(product).collect::<Vec<_>>())?,
            "masked" => {
                public.push(abb.mul_masked(product(n), &(secret[n[3]].clone() ^ &secret[n[4]]))?);
                vec![]
            }
            "inverse" => vec![abb.gf256_inverse(&secret[n[0]])?],
            "chi" => vec![abb.chi(&secret[n[0]])?],
            "big" => vec![abb.gf128_mul(&secret[n[0]], &secret[n[1]])?],
            "xor" => vec![secret[n[0]].clone() ^ &secret[n[1]]],
            "rows" => vec![secret[n[0]].select_rows(n[1..].iter().copied())],
            "lanes" => vec![secret[n[0]].slice_lanes(n[1]..n[2])],
            "stack" => vec![Shared::stack(&n.iter().map(|&x| &secret[x]).collect::<Vec<_>>())],
            "concat" => vec![Shared::concat(&n.iter().map(|&x| &secret[x]).collect::<Vec<_>>())],
            "constant" => {
                public.push(values.next().expect("drawn in main").clone());
                vec![]
            }
            "add" => {
                let mut sum = secret[n[0]].clone();
                abb.add_public(&mut sum, &public[n[1]]);
                vec![sum]
            }
            "and" => vec![secret[n[0]].map(|plane| {
                BitMatrix::from_fn(plane.rows(), plane.lanes(), |r, l| {
                    plane.get(r, l) & public[n[1]].get(r, l)
                })
            })],
            "choose" => vec![secret[if public[n[0]].get(0, 0) { n[1] } else { n[2] }].clone()],
            "open" => {
                let opened = abb.open(&n.iter().map(|&x| &secret[x]).collect::<Vec<_>>())?;
                extend(&mut output[0], &opened);
                public.extend(opened);
                vec![]
            }
            "give" => {
                extend(&mut output[1], abb.open_to(n[0], &secret[n[1]])?.as_slice());
                vec![]
            }
            other => panic!("no call {other}"),
        };
        secret.extend(created);
    }
    Ok(output)
}

/// `start` gets the number in the line `limit`, if the program has one. The first of each set of cheaters deviates.
pub fn print<A: Abb>(
    parties: usize,
    cheaters: &[Vec<usize>],
    start: impl Fn(Net, Option<usize>) -> Result<A> + Sync,
) {
    let args: Vec<String> = std::env::args().collect();
    let read =
        |name: &str| std::fs::read_to_string(Path::new(&args[1]).with_file_name(name)).expect("a program");
    let include = |line: &str| line.strip_prefix("include ").map_or(format!("{line}\n"), read);
    let text: String = std::fs::read_to_string(&args[1]).expect("a program").lines().map(include).collect();
    let lines: Vec<_> = text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')).collect();
    let parse = |line: &&str| line.split(' ').skip(1).map(|word| word.parse().expect("a number")).collect();
    let program: Vec<_> = lines.iter().map(|line| (line.split(' ').next().unwrap(), parse(line))).collect();
    let shapes = program.iter().flat_map(|(call, n): &(_, Vec<usize>)| match *call {
        "input" => n.chunks(3).map(|n| (n[1], n[2])).collect(),
        "constant" => vec![(n[0], n[1])],
        _ => vec![],
    });
    let limit = program.iter().find(|call| call.0 == "limit").map(|call| call.1[0]);
    let mut coins = Prg::from_os();
    // An attack that changes nothing is not printed.
    let play = |attack: &Attack, coins: &mut Prg| -> Option<Run<_>> {
        let values: Vec<_> = shapes.clone().map(|(rows, lanes)| coins.matrix(rows, lanes)).collect();
        let run = simulate(parties, attack, |net, probe| {
            probe.record();
            party(&mut start(net, limit)?, &program, &values)
        });
        if !attack.corrupt.is_empty() && run.log.fault_step.is_none() {
            return None;
        }
        println!("run {attack:?}");
        println!("honest {}", run.honest.len());
        lines.iter().for_each(|line| println!("call {line}"));
        values.iter().for_each(|value| println!("value {}", hex(bits::bytes(value.words()))));
        for ((me, _), seeds) in run.log.values.iter().filter(|((_, site), _)| site.ends_with("seeds")) {
            println!("seeds {me} {}", hex(&seeds[0]));
        }
        print!("{}", run.log.transcript());
        for (me, end) in &run.honest {
            match end {
                Ok([opened, given]) => println!("end {me} out {} {}", hex(opened), hex(given)),
                Err(error) => println!("end {me} stop {error:?}"),
            }
        }
        Some(run)
    };
    let honest = play(&Attack::default(), &mut coins).expect("printed");
    for cheaters in cheaters {
        let mut groups = honest.wire_attacks(cheaters, &mut coins);
        groups.extend(honest.hook_attacks(cheaters, &mut coins));
        let wanted = |attack: &Attack| {
            format!("{attack:?}").replace(" ", "").contains(args.get(3).map_or("", String::as_str))
        };
        groups.iter_mut().for_each(|group| group.retain(wanted));
        groups.retain(|group| !group.is_empty());
        groups.sort_by_cached_key(|_| draw(&mut coins));
        let attacks = groups
            .iter()
            .cycle()
            .filter_map(|group| play(&group[draw(&mut coins) % group.len()], &mut coins));
        attacks.take(args[2].parse().expect("a number")).for_each(drop);
    }
}
