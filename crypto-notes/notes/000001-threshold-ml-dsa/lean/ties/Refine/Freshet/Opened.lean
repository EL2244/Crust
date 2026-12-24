import Refine.Freshet.Proof.Carry.Opened
import Refine.Freshet.Proof.Carry.Keyed
import Refine.Freshet.Proof.Carry.Answers
import Refine.Freshet.Proof.Carry.Reads
/-! # The crate freshet from Hello on, paid for opened sessions, with the marks of a dealer, the reads of G and the moves that are answered: each claim proved -/
namespace Refine.Freshet.Whole.Opened.Main

theorem secure : SecureOpened := Whole.secureOpened
theorem secureAtRows : SecureOpenedAtRows := Whole.secureOpenedAtRows
theorem beside : BesideOpened := Whole.besideOpened
theorem sessionsMet : SessionsMet := Whole.sessionsMet
theorem marksKeyed : MarksKeyed := Whole.marksKeyed
theorem readsApart : ReadsApart := Whole.readsApart
theorem answers : Answers := Whole.answers

end Refine.Freshet.Whole.Opened.Main
