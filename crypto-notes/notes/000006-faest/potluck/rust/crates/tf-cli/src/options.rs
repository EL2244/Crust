//! Named settings, from the command line or a configuration file.

use crate::Result;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::str::FromStr;

/// A set of named values. Each is read once, so that [`finish`](Self::finish) can reject misspellings.
pub struct Options(BTreeMap<String, String>);

impl Options {
    /// Parses arguments of the form `--name value`.
    pub fn from_arguments(mut arguments: impl Iterator<Item = String>) -> Result<Self> {
        let mut options = Self(BTreeMap::new());
        while let Some(flag) = arguments.next() {
            let name = flag.strip_prefix("--").ok_or_else(|| format!("unexpected argument {flag}"))?;
            options.insert(name, &arguments.next().ok_or_else(|| format!("{flag} needs a value"))?)?;
        }
        Ok(options)
    }

    /// Parses lines of the form `name = value`. Lines that start with `#` are comments.
    pub fn from_text(text: &str) -> Result<Self> {
        let mut options = Self(BTreeMap::new());
        for line in text.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
            let (name, value) =
                line.split_once('=').ok_or_else(|| format!("expected name = value: {line}"))?;
            options.insert(name.trim(), value.trim())?;
        }
        Ok(options)
    }

    fn insert(&mut self, name: &str, value: &str) -> Result<()> {
        match self.0.insert(name.into(), value.into()) {
            Some(_) => Err(format!("{name} is given twice").into()),
            None => Ok(()),
        }
    }

    /// Whether there is a value for `name` that has not been read.
    pub fn has(&self, name: &str) -> bool {
        self.0.contains_key(name)
    }

    /// The value of `name`, if there is one.
    pub fn optional<T: FromStr>(&mut self, name: &str) -> Result<Option<T>> {
        self.0.remove(name).map(|value| parse(name, &value)).transpose()
    }

    /// The value of `name`.
    pub fn required<T: FromStr>(&mut self, name: &str) -> Result<T> {
        self.optional(name)?.ok_or_else(|| format!("{name} is missing").into())
    }

    /// The comma-separated values of `name`.
    pub fn list<T: FromStr>(&mut self, name: &str) -> Result<Vec<T>> {
        self.required::<String>(name)?.split(',').map(|item| parse(name, item.trim())).collect()
    }

    /// The comma-separated values of `name`, or none if it is not given.
    pub fn optional_list<T: FromStr>(&mut self, name: &str) -> Result<Vec<T>> {
        if self.0.contains_key(name) { self.list(name) } else { Ok(Vec::new()) }
    }

    /// The value of `name`, as a path.
    pub fn path(&mut self, name: &str) -> Result<PathBuf> {
        self.required(name)
    }

    /// The entry of `choices` that the value of `name` selects, if it has a value.
    pub fn choice<T: Copy, const N: usize>(
        &mut self,
        name: &str,
        choices: [(&str, T); N],
    ) -> Result<Option<T>> {
        let Some(value) = self.0.remove(name) else { return Ok(None) };
        match choices.iter().find(|choice| choice.0 == value) {
            Some(choice) => Ok(Some(choice.1)),
            None => {
                Err(format!("{name} must be one of {}", choices.map(|choice| choice.0).join(", ")).into())
            }
        }
    }

    /// Fails if any value was not read.
    pub fn finish(self) -> Result<()> {
        self.0.keys().next().map_or(Ok(()), |name| Err(format!("unknown setting {name}").into()))
    }
}

fn parse<T: FromStr>(name: &str, value: &str) -> Result<T> {
    value.parse().map_err(|_| format!("invalid {name}: {value}").into())
}
