//! Parameter files; params/FORMAT explains the fields.
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct Fields(HashMap<String, String>);
impl Fields {
    fn parse(line: &str) -> Fields {
        Fields(line.split_whitespace().filter_map(|w| w.split_once('=')).map(|(a, b)| (a.into(), b.into())).collect())
    }
    pub fn has(&self, n: &str) -> bool {
        self.0.contains_key(n)
    }
    pub fn str(&self, n: &str) -> &str {
        self.0.get(n).unwrap_or_else(|| panic!("parameter {n} is missing"))
    }
    pub fn num(&self, n: &str) -> usize {
        self.str(n).parse().unwrap()
    }
    pub fn real(&self, n: &str) -> f64 {
        self.str(n).parse().unwrap()
    }
    pub fn flag(&self, n: &str) -> bool {
        self.has(n) && self.str(n) == "1"
    }
    pub fn list(&self, n: &str) -> Vec<usize> {
        self.lists(n).remove(0)
    }
    pub fn lists(&self, n: &str) -> Vec<Vec<usize>> {
        self.str(n).split('/').map(|l| l.split(',').map(|x| x.parse().unwrap()).collect()).collect()
    }
    /// DEPTHxCOUNT,.. as a list of depths
    pub fn trees(&self) -> Vec<u32> {
        self.str("trees")
            .split(',')
            .flat_map(|t| {
                let (d, c) = t.split_once('x').unwrap();
                vec![d.parse().unwrap(); c.parse().unwrap()]
            })
            .collect()
    }
    pub fn schedule(&self) -> Vec<(usize, usize)> {
        self.str("sched")
            .split('/')
            .flat_map(|t| {
                let (p, c) = t.split_once('x').unwrap();
                let (b, f) = p.split_once(',').unwrap();
                vec![(b.parse().unwrap(), f.parse().unwrap()); c.parse().unwrap()]
            })
            .collect()
    }
}
pub struct Params {
    pub text: String,
    pub tower: Fields,
    pub layers: Vec<Fields>,
}
impl Params {
    pub fn parse(text: &str) -> Params {
        let lines: Vec<&str> = text.lines().map(|l| l.split('#').next().unwrap().trim()).filter(|l| !l.is_empty()).collect();
        assert!(lines[0].starts_with("tower") && lines[1..].iter().all(|l| l.starts_with("layer")));
        Params { text: lines.join("\n"), tower: Fields::parse(lines[0]), layers: lines[1..].iter().map(|l| Fields::parse(l)).collect() }
    }
}
