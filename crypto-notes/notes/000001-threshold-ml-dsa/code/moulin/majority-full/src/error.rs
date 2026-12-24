//! The errors that a call can return, with what each means for the caller and what to do next.
use core::fmt;

use crate::{End, Test};

/// Which part of the test of a task failed. It is for the party's own log. The coordinator is not told, but
/// an observer of the machine may see it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The bytes do not decode as a task.
    Form,
    /// The task names another committee than the one that the party belongs to.
    OtherCommittee,
    /// No approval of this key generation or resharing is left.
    NotApproved,
    /// The disk holds no stored share on the committee that the task names.
    NoKeyShare,
    /// The task or the stored share fails a test, a share is stored already, or the host key is not listed.
    Other,
}

/// Builds the enum and its table of words from one list, so that no variant lacks its words.
macro_rules! errors {
    ($($name:ident $(($held:ty))?, $what:literal, $next:literal;)*) => {
        /// Why a call failed. The kind is for the caller's own log. A host should tell the coordinator little
        /// of why a run ended, since such a notice can show a secret bit.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[non_exhaustive]
        pub enum Error {
            $(#[doc = concat!($what, ". ", $next, ".")] $name $(($held))?,)*
        }

        impl Error {
            /// The name, what happened, and what to do next.
            fn words(&self) -> [&'static str; 3] {
                match self {
                    $(Self::$name { .. } => [stringify!($name), $what, $next],)*
                }
            }
        }
    };
}

errors! {
    TaskRefused(Refusal), "The party refused the coordinator's task",
        "No run started. Check the committee, the approval and the key file with the other operators, and never take them from the coordinator";
    OwnEntryChanged, "A list from the coordinator does not hold what this party sent",
        "The run is dropped. The coordinator or the channel changed a message, so check both and start again";
    BadEncoding, "A reply has another length or a value out of range",
        "The run is dropped. The coordinator, the channel or another party is faulty";
    EchoFailed, "Another party's tag is false on this party's transcript",
        "The run is dropped. The coordinator gave parties different replies or a party lied, so start again";
    NotASquare, "A revealed square or cube is 0, a square has no root, or a revealed bit is neither 0 nor 1",
        "The run is dropped. Chance almost never gives this, so the coordinator or a party has most likely lied";
    BadKemInput, "A host key fails the input check of ML-KEM, or a block of its vector is all zero",
        "Get the host keys again from their parties and make a new committee";
    TooFewCandidates, "Key generation drew fewer than two good mask candidates",
        "The run is dropped. Chance almost never gives this, so find the cause before another run";
    KeyShareNameTaken, "The disk may already hold a share for this committee",
        "Nothing was written. A committee takes one stored share, so erase nothing and make a committee with a new label";
    KeyShareNotStored, "The disk did not confirm the whole write of the share",
        "The party does not report this key. Mend the disk and erase nothing";
    MarkNotStored, "After the last echo the disk did not show the share whole, or did not confirm the write of the mark",
        "The party does not report this key. Mend the disk and erase nothing";
    SigningRefused, "The list of attempts is empty, does not rise, or names an attempt that is used or void",
        "Nothing ended. Take attempts from those that a batch has left";
    CoinInconsistent, "The listed shares of a coin do not lie on one polynomial of degree f",
        "The run is dropped. The coordinator or a party lied, so start again, with other parties if it repeats";
    CoinRefused, "A coin of the check has a value that the check must refuse",
        "The run is dropped. Chance almost never gives this, so find the cause before another run";
    RevealedValueFalse, "The check does not confirm the revealed values",
        "The run is dropped. The coordinator or a party lied, so start again, with other parties if it repeats";
    SharesModQInconsistent, "The shares of the key mod q do not match those mod P",
        "The run is dropped. Chance almost never gives this, so find the cause before a new approval";
    KeyRefused, "The new key failed the key test, or a value of its image lies out of range",
        "The run is dropped. An honest key generation ends so about once in 25 runs. Approve another, and find the cause if it repeats";
    DealtMisfit, "The listed combinations of dealt values do not lie on one polynomial of their degree",
        "The run is dropped. The coordinator or a party lied, so start again, with other parties if it repeats";
    OpenedMisfit, "The shares of an opened value do not lie on one polynomial of degree f",
        "The run is dropped. The coordinator or a party lied, so start again, with other parties if it repeats";
    RowsDiffer, "The combinations of old and new shares in a resharing do not match",
        "The run is dropped. The coordinator or a party lied, so find the cause before another run";
    AuditFailed, "The audited candidates of a batch were not rounded as specified",
        "Take the finding, or first send End to each party of the batch if the session asks for disclosures";
    EndRefused, "End came to a run that may not disclose, which is any run but a batch between its run identifier and its commit point",
        "The run is dropped, and nothing was disclosed. The coordinator lied, so take another if it repeats";
    StreamSpent, "A stream gave too few values in range",
        "The run is dropped. No honest run meets this, so find the fault";
    Disclosed, "The party took End and disclosed its seeds and run keys",
        "No call returns this, since Signer::disclose gives the disclosure itself";
    SourceFailed, "The random source failed or gave only zero bytes, or a guard found a fault of the machine",
        "The process sends nothing more. Mend the source or the machine, and start a new process";
    BadMessage, "A party is silent, complains, or sends a message that identifies it as a cheater",
        "End the run at all its parties, and take the finding. Only the channel names a sender, so it must be authentic";
    NoSuchRun, "No live run waits for this input",
        "Nothing ended. Drop the input";
    Unapproved, "The message has no approval at this party",
        "Nothing ended. Give the opening again once the message is approved, or drop it";
    BadCommittee, "The bytes are no committee",
        "A committee needs 3 <= t <= n <= 128, a known parameter set, n distinct host keys, a label and a title";
    ReportsDisagree, "No report on this committee came alike from t distinct parties",
        "Do not trust the key. Fetch the reports again from their parties, and not through the coordinator";
    BadKeyFile, "The bytes are no key file",
        "Make the file again from t reports and the certificate, and for a reshared key from the old file that you trust";
    CertificateFalse, "The certificate is no signature under the reported key on this whole report",
        "Do not trust the key. Find the cause with the committee's operators before any party vouches again";
    NotMeant, "The committee, the key or the title differs from the one that the caller gave",
        "Nothing was approved. Check which committee, key and title you mean, and take none from the file in hand";
    WordDiffers, "The word that operators compared names another key, other committees or the other direction",
        "Nothing was approved. Find out with the other operators which key is to move, and from where to where";
    OtherKeyFile, "Runs are left for another key file under the same name, so one of the two files is false",
        "Nothing was approved. Compare both files with all operators";
    KeyNotHeld, "The party holds no whole share of this key",
        "Nothing was approved. Check the key file against t reports, and check the disk";
    NoMark, "The disk holds no whole mark on this sharing, as after a failed last echo or a failed write",
        "Nothing was approved. The share still signs and deals. Never write or copy a mark by hand";
    ContextTooLong, "A context string has 255 bytes at most",
        "Shorten the context string";
    BadBatch, "A batch needs 4 to 32 attempts in fours on t or more rising parties, and a packed batch needs counts that fit them",
        "Name other parties or other counts";
    BadResharing, "A resharing needs t or more rising parties of the old committee, a new committee with the same title, a higher order number and no host key of the old committee, and a count of runs above 0",
        "Name other parties or more runs, or make the new committee again with new host seeds and a higher number in the first 8 bytes of its label";
}

impl Error {
    /// The name of the variant, as the display text shows it.
    pub fn name(&self) -> &'static str {
        self.words()[0]
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Form => "the bytes are no task",
            Self::OtherCommittee => "it names another committee",
            Self::NotApproved => "no approval of such a run is left",
            Self::NoKeyShare => "the disk holds no share on that committee",
            Self::Other => "it or the stored share fails a test, a share is stored already, or the host key is not listed",
        })
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [name, what, next] = self.words();
        match self {
            Self::TaskRefused(why) => write!(f, "{name}: {what}, since {why}. {next}."),
            _ => write!(f, "{name}: {what}. {next}."),
        }
    }
}

impl std::error::Error for Error {}

impl From<End> for Error {
    fn from(end: End) -> Self {
        use Test::*;
        match end {
            End::Failed(TaskForm) => Self::TaskRefused(Refusal::Other),
            End::Failed(OwnEntry) => Self::OwnEntryChanged,
            End::Failed(Encoding) => Self::BadEncoding,
            End::Failed(EchoTag) => Self::EchoFailed,
            End::Failed(SquareOrBit) => Self::NotASquare,
            End::Failed(KemInput) => Self::BadKemInput,
            End::Failed(FreeName) => Self::KeyShareNameTaken,
            End::Failed(FreshAttempts) => Self::SigningRefused,
            End::Failed(CoinDegree) => Self::CoinInconsistent,
            End::Failed(CoinRange) => Self::CoinRefused,
            End::Failed(Products) => Self::RevealedValueFalse,
            End::Failed(SharesModQ) => Self::SharesModQInconsistent,
            End::Failed(KeySize) => Self::KeyRefused,
            End::Failed(DealtDegree) => Self::DealtMisfit,
            End::Failed(OpenedDegree) => Self::OpenedMisfit,
            End::Failed(ResharedRows) => Self::RowsDiffer,
            End::Failed(AuditedRounding) => Self::AuditFailed,
            End::Failed(EndAllowed) => Self::EndRefused,
            End::Failed(StreamLeft) => Self::StreamSpent,
            End::Disclosed => Self::Disclosed,
            End::FewCandidates => Self::TooFewCandidates,
            End::Disk => Self::KeyShareNotStored,
            End::Source => Self::SourceFailed,
            End::BadMessage => Self::BadMessage,
            End::NoRun => Self::NoSuchRun,
        }
    }
}

impl fmt::Display for End {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Error::from(*self).fmt(f)
    }
}

impl std::error::Error for End {}
