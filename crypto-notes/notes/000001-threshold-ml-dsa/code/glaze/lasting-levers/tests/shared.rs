//! The sample host equals that of glaze-lasting, but for comments and the changes named here. The other copies differ
//! from their sources in the pinned places alone.
#[path = "../../lasting/tests/support/copies.rs"]
mod copies;

use copies::faults;

/// The code of a file: no comment line, no white space, and no comma before a closing bracket.
fn code(text: &str) -> String {
    let lines = text.lines().filter(|line| !line.trim_start().starts_with("//"));
    let tight = String::from_iter(lines.flat_map(str::chars).filter(|c| !c.is_whitespace()));
    tight.replace(",)", ")").replace(",]", "]").replace(",}", "}")
}

/// The code of the source with each old text, which occurs once, replaced.
fn changed(source: &str, changes: &[(&str, &str)]) -> String {
    let mut out = code(source);
    for (old, new) in changes {
        assert_eq!(out.matches(&code(old)).count(), 1, "{old}");
        out = out.replace(&code(old), &code(new));
    }
    out
}

#[test]
fn the_copies_differ_in_the_named_places_alone() {
    let word = r#"Refused::Disk(why) } }
        const FORM: &[u8; 8] = &setup::DESIGN;
        fn counted(counts: [u64; 2]) -> Vec<u8> {
            [&counts[0].to_le_bytes(), &counts[1].to_le_bytes(), FORM].map(|x| &x[..]).concat()
        }"#;
    let owner_first = r#"let (own, folder) =
            (File::from(OwnedFd::from(io::pipe()?.0)).metadata()?, fs::symlink_metadata(path)?);
        if own.uid() != folder.uid() {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let held = found(&path.join("lock"))?;"#;
    let owner_last = "if File::from(OwnedFd::from(io::pipe()?.0)).metadata()?.uid() != folder.uid() {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        for name in [";
    let changes = [
        // The word for the form stands after the counts.
        ("Refused::Disk(why) } }", word),
        ("&kept.map(u64::to_le_bytes).concat()", "&counted(kept)"),
        ("vec![0; 16]", "counted([0; 2])"),
        ("b.len() == 16", "b.len() == 24 && b.ends_with(FORM)"),
        ("&lifted.map(u64::to_le_bytes).concat()", "&counted(lifted)"),
        ("&counts.map(u64::to_le_bytes).concat()", "&counted(counts)"),
        // The test on the owner follows that on the form of the folder.
        (owner_first, r#"let (folder, held) = (fs::symlink_metadata(path)?, found(&path.join("lock"))?);"#),
        ("for name in [", owner_last),
        // There is no tossed proof.
        ("Open, Answer", "Answer"),
        ("let tossed = s.key().form.tossed();", ""),
        ("Ask::Prove if tossed => s.fix(loaded, request, fresh)?,", ""),
        ("Ask::Weigh if tossed => s.call(loaded, request)?,", ""),
        ("Ask::Open => s.open(loaded, request)?,", ""),
    ];
    let source = include_str!("../../lasting/support/host.rs").replace("lasting::", "lasting_levers::");
    assert!(code(include_str!("../support/host.rs")) == changed(&source, &changes));
}

#[test]
fn the_copies_differ_in_the_pinned_places_alone() {
    let found = [
        // A value has a form on several values of the coin, and claims read the spare sums of the pool.
        faults(
            "claims",
            &[include_str!("../../lasting/src/claims.rs")],
            &[include_str!("../src/claims.rs")],
            &[("fn equation(", "fn claims(")],
            "*=ac49c73c Lane=5af7a7df Lanes=bdc358a6 Lanes::claims=31fb5ed3 Lanes::new=ce0f2810
             Lanes::shares=982489c6 lane=ab843e46 use=c982cb51",
        ),
        // Slots are dealt over samples in fours, under the cap of the class.
        faults(
            "layout",
            &[include_str!("../../lasting/src/layout.rs")],
            &[include_str!("../src/layout.rs")],
            &[("fn used(", "fn values(")],
            "*=edec18a5 Layout=721297f7 Layout::new=332b6a7c Layout::openings=881da1ac
             Layout::plan=e5099730 Layout::source=6f77f5d1 Layout::spare=4e31e770 Layout::values=41813f88
             use=0bf005be",
        ),
        // The class gives rows, bound and streams.
        faults(
            "matrix",
            &[include_str!("../../lasting/src/matrix.rs")],
            &[include_str!("../src/matrix.rs")],
            &[("MASKS", "rows"), ("size(rest)", "rest.abs()")],
            "*=84cca328 LARGEST=06926319 Matrix=e2ec062f Matrix::back=c949f862 Matrix::of=5fb4bf7c
             Matrix::read=6c6f2f06 Matrix::short=915811ae Matrix::times=fe58a8cd ROOM=0064ca00
             column=2853bf09 dominant=b1c98544 factor=5cbd6ace mod-sizes=c107ee5d product=4b7c7b2d
             use=ab6c2124",
        ),
        // A program runs on one block, at a party alone, and crosses take the place of its first round.
        faults(
            "program",
            &[include_str!("../../lasting/src/program.rs")],
            &[include_str!("../src/program.rs")],
            &[("fn pair(", "fn crosses(")],
            "*=961eae3d Program=20a87fc3 Program::next=5f4a2f56 Program::start=2478a34a
             Program::take=c36c5cc9 Record=eddf57c3 Record::last=11dfe198 Tape=76b0a7a9
             Tape::atoms=977333c1 Tape::new=41f498b5 Tape::start=05cfa14d crosses=1eef4f73
             formulas=ce2d4e77 points=15dec36e rounds=771a528c spare_sums=4eebf5e9",
        ),
        // Two samples multiply each other, top bits travel, and longer sums are reduced in runs.
        faults(
            "ring",
            &[include_str!("../../lasting/src/ring.rs")],
            &[include_str!("../src/ring.rs")],
            &[("fn quadratic(", "fn bilinear("), ("fn top_bits(", "fn top("), ("fn decode(", "fn carried(")],
            "*=318c39ff Vectors::adjoint=f4dc5ab5 Vectors::bilinear=97fa9a21 Vectors::new=9b587e74
             carried=daf99d65 top=e27a03fc use=38b40b23",
        ),
        // Check runs on MACs under digits, in a fixed number of lanes, and the class gives the bound on lanes.
        faults(
            "check",
            &[include_str!("../../lasting/src/check.rs")],
            &[include_str!("../src/check.rs")],
            &[],
            "*=ad5560c6 Call=282b3115 Session::accept=d731b015 Session::call=ff83c138
             Session::check=a9d5a980 Session::test=053dafe2 joined=fae2a090 lanes=a6f1c9d9 powers=e7763e64
             use=ab607bff",
        ),
        // Upload sends samples and counters in place of differences of rows, the early test runs on MACs in three
        // lanes on hashed weights, constants follow the class, and sums and carries ride beside the channel.
        faults(
            "session",
            &[include_str!("../../lasting/src/session.rs")],
            &[include_str!("../src/session.rs")],
            &[("samples(", "summed(")],
            "*=1f4435bb Early=e0e0e4bb Message=e39e5fa0 Plan=8f281a21 Plan::first=84eb6bf4
             Plan::fits=5ee0df36 Plan::pads=e49b2ad1 Plan::rows=3c3abf90 Session=0c5c315d
             Session::commit=e8c7cfc2 Session::crossed=201290e9 Session::early=6c4d52c0
             Session::multiplied=4084cdb9 Session::multiply=ed6633de Session::project=43993536
             Session::project_on=ea8d2955 Session::projected=7ee0d2f7 Session::read=972d38e8
             Session::sample=48785ae8 Session::test_early=2e5d87e6 Session::toward=3e5a7b5f
             Session::upload=d62c272a Session::uploaded=8e45caf8 Session::weigh=cccfb1be Step=8d5b5478
             fields=9c92b09a summed=1bff272d use=6e926958",
        ),
        // The views follow the fields of the session.
        faults(
            "session/lab",
            &[include_str!("../../lasting/src/session/lab.rs")],
            &[include_str!("../src/session/lab.rs")],
            &[],
            "*=ad5a28fa Session::inner=8f46b002",
        ),
        // There is no tossed form and one toss, the request holds the numbers of the row, handed messages ride
        // beside Upload, the proof tests the range of kappa, and the rounds from Multiply on form a chain.
        faults(
            "pool",
            &[include_str!("../../lasting/src/pool.rs")],
            &[include_str!("../src/pool.rs")],
            &[
                ("glaze-lasting/pool-", "glaze-samples/pool-"),
                ("glaze-lasting/list", "glaze-samples/list"),
                ("glaze/lp", "glaze/lv"),
                ("fn entry_of<'a>(", "fn kept("),
            ],
            "*=cfb1f1f1 Drop-for-Listed::drop=3383cdfe Listed=ead57bb5 Listed::fill=9040c0b9
             Request=7bae1676 Request::fields=b6cfd23c Request::new=039c2471 Request::task=a1388e86
             Run=5915996e Run::bend_pieces=c3fe5d8d Run::bend_secret=bbaf0457 Run::block=952ffd20
             Run::early=b705fd5a Run::kept=acdc37dd Run::leaves=ffb6b8cc Run::list=a7adbb14
             Run::multiply=1210cf0a Run::node=0f450895 Run::send=fd0a90bd Run::start=62b0db47
             Run::take=07736f11 Run::total=d2bb349e Run::upload=f7fe1e1b Run::uploaded=fe097829
             moved=baa4c870 names=311b6bdc padded=47f96649 tested=7d782a3e use=cf9f4e5c",
        ),
        // There is no tossed form, a block is ready on its own, each verifier takes a handed part, and the
        // digit tests of proofs join those of Check.
        faults(
            "sign",
            &[include_str!("../../lasting/src/sign.rs"), include_str!("../../lasting/src/sign/steps.rs")],
            &[
                include_str!("../src/sign.rs"),
                include_str!("../src/sign/steps.rs"),
                include_str!("../../lasting-samples/src/beside.rs"),
            ],
            &[
                ("glaze-lasting/statement", "glaze-samples/statement"),
                ("fn witness(", "fn proof("),
                ("fn holds(", "fn read("),
                ("fn respond(", "fn read_all("),
            ],
            "*=eb97a4b8 Block=29bbda72 Pool::called=5eb5d3c1 Pool::open_leaf=bdcbc9f3 Pool::proof=35b1f49f
             Pool::prove=1e9f7712 Pool::read=8c5ce786 Pool::read_all=e1f845d1 Pool::resume=ab7dc31f
             Pool::statement=99d9b028 Pool::take=f378e2bc Pool::test=ce826900 Pool::weigh=5c988db4
             Pool::weighed=22a559d5 Pool::wipe=9e3ae6c3 Signer::answer=33057e0b Signer::prove=4733c2d7
             Signer::resume=96358a62 Signer::round=77def284 Waiting=807ca907 Weighed=6df67507
             spans=2c2c64b3 use=46303e53",
        ),
        // The views follow the signer.
        faults(
            "sign/lab",
            &[include_str!("../../lasting/src/sign/lab.rs")],
            &[include_str!("../src/sign/lab.rs")],
            &[],
            "*=1ff817ed Signer::bend_secret=8fe9f260 Signer::bend_share=f70a0f3f
             Signer::block_view=2bfd8b8a Signer::prove_listed=fc9ed852 Signer::seen=673e78dc
             Signer::sizes=d32104c6",
        ),
        // The pool adds samples, top bits and values itself and waits for a word, handed messages ride beside
        // Upload, and a proof has a listed part and handed parts.
        faults(
            "coordinator",
            &[include_str!("../../lasting/src/coordinator.rs")],
            &[include_str!("../src/coordinator.rs")],
            &[("tails(", "proofs(")],
            "*=c768aa4e Block=0bad06f7 Block::answer_requests=782eed72 Block::passing=95ccc173
             Block::weigh_request=417d4603 Pool=a25daef8 Pool::close=6ec16fd7 Pool::new=1242be66
             Pool::ready=7ffdf690 Pool::take=181c41fc add_proofs=6a2e2c72 in_window=a8cc398e
             proofs=f44eadbb requests=c3b25155 use=d13be68c",
        ),
        // The file of the test above, which does not see spaces in strings.
        faults(
            "host",
            &[include_str!("../../lasting/support/host.rs")],
            &[include_str!("../support/host.rs")],
            &[("lasting::", "lasting_levers::")],
            "*=63b29622 Ask=b01e0b63 Disk::counts=2b974e01 Disk::folder=d061a50c Disk::lift=75a5d65c
             Disk::memory=fdaf3a96 Disk::raise=c9776b68 Host::block=d35d9f89",
        ),
    ]
    .concat();
    assert!(found.is_empty(), "{}", found.join("\n"));
}
