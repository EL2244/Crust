//! The files of other crates of which this crate holds changed copies. A change there fails here until it is carried
//! over and its digest below is changed by hand.

#[test]
fn the_originals_have_not_changed() {
    for (name, digest) in [
        ("glaze/core/src/draw.rs", "01ebc3250bb092aa49dca14a1642e466"),
        ("glaze/groups/src/class.rs", "f09693da14fb2fdbc372378e1687f683"),
        ("glaze/groups/src/copies.rs", "e60652aa78740f12521e9f03f21b7477"),
        ("glaze/groups/src/deal.rs", "c0547f2733bdca950a1ac889b5414630"),
        ("glaze/groups/src/rests.rs", "3fd46dc690fb28fced854a2d7ec90a64"),
        ("glaze/groups/src/sets.rs", "3896e5926d6610afb4689ce4b49539ff"),
        ("glaze/groups/src/shamir.rs", "4fe6a1f2e92c64db49ee806f80b627fc"),
        ("glaze/groups/src/store.rs", "19a074567bfd828b6b72714302f448f9"),
        ("glaze/joined/src/wire.rs", "e777723a79e09ff1d2a6ff8f9ad4affd"),
        ("glaze/keygen/src/run.rs", "8baf761d0bb60c49ecea61ca18962a44"),
        ("glaze/keygen/src/run/formed.rs", "969980eead1f89d2bd08df8ac1c4f9fe"),
        ("glaze/keygen/src/run/groups.rs", "19cb93aa699346f0f8f0384f75b49e30"),
        ("glaze/keygen/src/store.rs", "cceda60455b590c629a090566df93229"),
        ("rime-wider/src/group.rs", "3858b0d272726f5a68c05366f19f8b54"),
        ("rime-wider/src/keygen.rs", "461e7a9d983416606b2893c0d57cc10c"),
        ("rime-wider/src/labels.rs", "9faff2339555e32ba6d1f9193423e8a9"),
        ("rime-wider/src/lists.rs", "e9215eabcab7ecb10f91c357b46fe4c1"),
        ("rime-wider/src/party.rs", "5525478fe40d8fe5f0f5aab5e2244bc4"),
        ("rime-wider/src/piece.rs", "898cacc2e5501b5f2703511da4cde4e4"),
        ("rime-wider/src/share.rs", "825aeb459bed89c083905011cb001da2"),
    ] {
        let path = format!("{}/../{name}", env!("CARGO_MANIFEST_DIR"));
        let shake = mldsa::Xof::shake256().with(&std::fs::read(path).unwrap()).digest64();
        let got: String = shake[..16].iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(got, digest, "{name}");
    }
}
