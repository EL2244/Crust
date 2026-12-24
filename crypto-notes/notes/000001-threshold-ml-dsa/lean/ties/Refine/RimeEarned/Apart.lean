import Refine.RimeEarned.Proof.Apart
import Refine.RimeEarned.Proof.Written
/-! # The text of a session keeps its hash inputs apart -/
namespace Refine.RimeEarned.Main
/-- Labels, parts, streams, steps and binding. -/
theorem apart : Labels ∧ Written ∧ Streamed ∧ Stepped ∧ Binding := ⟨Apart.labels, Apart.written, Apart.streamed, Apart.stepped, Apart.binding⟩
/-- Reveal needs an approval of key, context and message. -/
theorem consents : Consents := Apart.consents
end Refine.RimeEarned.Main
