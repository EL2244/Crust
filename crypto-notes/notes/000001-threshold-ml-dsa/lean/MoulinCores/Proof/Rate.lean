import MoulinCores.Proof.Rate.Whole
import MoulinCores.Proof.Rate.Format
import MoulinCores.Proof.Rate.Mean
import MoulinCores.Proof.Rate.OnePlace
import MoulinCores.Proof.Rate.Fine
import MoulinCores.Proof.Rate.Spans
import MoulinCores.Proof.Rate.Window
import MoulinCores.Proof.Whole
import MoulinCores.Proof.Late
import MoulinCores.Proof.TableBounds

/-! # The rate of an honest attempt -/
namespace MoulinCores

open Rate in
theorem rate : Rate := rate_of (shows_of tableBounds stepLate) formatFails windowShare_ge runWins (meanFailing finner onePlace)
  keysSpan fineMatrices goodMatrices

end MoulinCores
