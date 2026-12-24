//! The rows are those of the specification's tables, and the rows for tests differ from them as it says.
use rime_earned::{Kind, Row};

const LISTED: [u8; 9] = [1, 2, 5, 9, 10, 12, 13, 14, 17];

/// The words of a row from a column of the tables on.
fn entries(text: &str, row: u8, column: &str) -> Vec<String> {
    let tables = text.split("## 3. Rows").nth(1).and_then(|x| x.split("**Rows for tests**").next());
    let (mut place, name) = (None, row.to_string());
    for line in tables.expect("tables").lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        if words.first() == Some(&"row") {
            place = words.iter().position(|x| *x == column);
        } else if let (Some(at), Some(true)) = (place, words.first().map(|x| *x == name)) {
            return words[at..].iter().map(|x| x.to_string()).collect();
        }
    }
    panic!("no entry under {column}")
}
/// The row as its debug form prints it, from the tables.
fn printed(text: &str, r: u8) -> String {
    let fields = "t n h b1 bw ba bb l0 l ratio fine m hw ha hb cw ca cb d0 cap s0 ng nk listed peak squares k price ceiling lm x1 x2 p1 p2 gam nb1 nb2 chi a1 a2 nr fm fe nc lv dl";
    let columns = "T N h b1 bW bA bB L0 L L' L'' m hW hA hB cW cA cB d0 cap S0 ng nk nl pk sq K D C lm R1 R2 X1 X2 gam nb1 nb2 chi a1 a2 nr fm fe nc lv dl";
    let one = |column| entries(text, r, column).remove(0);
    let named = fields.split(' ').zip(columns.split(' '));
    let named: String = named.map(|(field, column)| format!("{field}: {}, ", one(column))).collect();
    let kind = ["Fixed", "Pieces", "Groups"][one("kind").parse::<usize>().unwrap() - 1];
    let size = |s: &str| {
        let x: Vec<&str> = s.split([':', ',', ' ']).filter(|x| !x.is_empty()).collect();
        format!("Size {{ k: {}, v: {}, w: [{}] }}", x[0], x[1], x[2..].join(", "))
    };
    let sizes = entries(text, r, "sizes").join(" ");
    let sizes: Vec<String> = sizes.split(';').filter(|s| !s.is_empty()).map(size).collect();
    let (format, counts, sizes) = (one("format"), entries(text, r, "counts").join(", "), sizes.join(", "));
    format!(
        "Row {{ number: {r}, kind: {kind}, set: MlDsa{format}, {named}counts: [{counts}], sizes: [{sizes}] }}"
    )
}
fn found(r: u8) -> String {
    format!("{:?}", Row::find(r).expect("a row"))
}

#[test]
fn each_field_of_a_row_is_the_entry_of_its_name() {
    let text = include_str!("../../../specs/rime-earned.md");
    for r in LISTED {
        assert_eq!(found(r), printed(text, r));
        let lm = entries(text, r, "lm").remove(0);
        assert_ne!(found(r), printed(&text.replace(&lm, "1"), r));
    }
}
#[test]
fn only_the_listed_rows_and_those_for_tests_exist() {
    let listed = |n: u8| LISTED.contains(&n);
    let known = |n: u8| match n {
        0..64 => listed(n),
        64..96 => listed(n - 64),
        96..128 => listed(n - 96),
        _ => (201..=206).contains(&n) || (211..=216).contains(&n),
    };
    assert!((0..=255).all(|n| Row::find(n).is_some() == known(n)));
}
#[test]
fn rows_for_tests_keep_what_signing_reads() {
    let signing = |r: u8| {
        let text = found(r);
        text[text.find("kind").unwrap()..text.find("nc:").unwrap()].to_string()
    };
    for r in LISTED {
        let (row, short) = (Row::find(r).unwrap(), Row::find(64 + r).unwrap());
        assert_eq!((signing(r), signing(r)), (signing(64 + r), signing(96 + r)));
        assert_eq!(short.samples(), if row.samples() > 0 { 1024 } else { 0 });
        assert!(row.ceiling() == 16 * row.price() && row.ceiling() >= row.attempts() as u64);
        assert!(row.kind() != Kind::Fixed || row.samples() > 0);
    }
    for r in 201..=206 {
        let row = Row::find(r).unwrap();
        assert_eq!((row.attempts(), row.price(), row.ceiling()), (3, 4, 16));
    }
}
